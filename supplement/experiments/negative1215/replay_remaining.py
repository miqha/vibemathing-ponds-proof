"""Rebuild the 21 formulas used to prove existence at 2 min(r) <= max(r)."""
import gzip, hashlib, json, pathlib, subprocess, sys, tempfile
import fivetrace, lazy
import trace as four
here=fivetrace.here

def sources():
    for chapter,count in [('four',7),('five',9),('full',3)]:
        names=(here/(chapter+'.lst')).read_text(encoding='ascii').splitlines()
        if len(set(names))!=count or len(names)!=count:raise ValueError((chapter,names))
        for name in names:
            key=name.split('.')[0].split('_')
            if chapter=='four':formula=four.formula(key)
            else:formula=fivetrace.formula(key[1:],int(key[0][4:]))
            yield name,formula
    for case,flags in [(4,'aepmltufDL'),(3,'aepmltufDLPgw')]:
        yield f'lazy{case}_{flags}.trace.gz',lazy.make(case,flags)

def verify(name,formula):
    with tempfile.TemporaryDirectory(dir=here) as path:
        src=pathlib.Path(path)/'input.smt2'
        src.write_text(formula)
        trace=here/name
        cmd=[sys.executable,'-B',str(fivetrace.rank/'proof-replay.py'),'--source',str(src),'--trace',str(trace)]
        res=json.loads(subprocess.run(cmd,check=True,stdout=subprocess.PIPE,text=True).stdout)
        if (res['verdict']!='PASS' or hashlib.sha256(src.read_bytes()).hexdigest()!=res['source_sha256']
            or hashlib.sha256(trace.read_bytes()).hexdigest()!=res['trace_sha256']
            or res['input_assertions']!=formula.count('(assert ')):
            raise ValueError(name)
        print(name,json.dumps(res,sort_keys=True),flush=True)
        return res

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    batch=list(sources())
    if len(batch)!=21:raise ValueError('incomplete batch')
    if sys.argv[1:]==['--list']:
        for name,formula in batch:print(name,formula.count('(assert '))
    else:
        results=[verify(*pair) for pair in batch]
        print('PASS',len(results),'certificates,',sum(r['stream_checked'] for r in results),'RUP clauses')
