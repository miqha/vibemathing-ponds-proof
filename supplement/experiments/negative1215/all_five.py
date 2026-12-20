"""Reconstruct and check all 103 traces for five full menus. Requires Python and C++17."""
import argparse, collections, concurrent.futures, hashlib, json, pathlib, subprocess, sys, tempfile
import three_direct, replay_remaining, duel_replay, dual_replay, combined_replay

here=replay_remaining.here
rank=replay_remaining.fivetrace.rank

def sources():
    yield 'three',three_direct.name,three_direct.source()
    for i,(name,formula) in enumerate(replay_remaining.sources()):
        phase='four' if i<7 else 'five' if i<16 else 'full' if i<19 else 'remaining'
        yield phase,name,formula
    for name,formula in duel_replay.sources():yield 'duel',name,formula
    for name,formula in dual_replay.sources():yield 'dualtarget',name,formula
    for key,name,formula in combined_replay.cases():yield 'combined',name,formula

expected={'three':1,'four':7,'five':9,'full':3,'remaining':2,'duel':22,'dualtarget':20,'combined':39}

def check(item,exe):
    phase,name,formula=item
    trace=here/name
    with tempfile.TemporaryDirectory() as path:
        src=pathlib.Path(path)/'input.smt2'
        src.write_text(formula,encoding='utf-8')
        cmd=[sys.executable,'-B',str(rank/'proof-replay.py'),'--source',str(src),
             '--trace',str(trace),'--rup',str(exe)]
        res=json.loads(subprocess.run(cmd,check=True,stdout=subprocess.PIPE,text=True).stdout)
        if (res['verdict']!='PASS' or hashlib.sha256(formula.encode()).hexdigest()!=res['source_sha256']
            or hashlib.sha256(trace.read_bytes()).hexdigest()!=res['trace_sha256']
            or res['input_assertions']!=formula.count('(assert ')):
            raise ValueError(name)
        return phase,name,res

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--jobs',type=int,default=2)
    arg.add_argument('--list',action='store_true',help='show the exact source list without replay')
    opt=arg.parse_args()
    if opt.jobs<1:arg.error('--jobs must be positive')
    phases=collections.Counter()
    steps=collections.Counter()
    names=set()
    def report(future):
        phase,name,res=future.result()
        steps[phase]+=res['stream_checked']
        print(phase,name,json.dumps(res,sort_keys=True),flush=True)
    with tempfile.TemporaryDirectory() as directory:
        exe=pathlib.Path(directory)/'proof-rup'
        if not opt.list:
            subprocess.run(['c++','-std=c++17','-O2',str(rank/'proof-rup.cpp'),'-o',str(exe)],check=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=opt.jobs) as pool:
            todo=collections.deque()
            for item in sources():
                phase,name,formula=item
                if name in names:raise ValueError('repeated certificate '+name)
                names.add(name)
                phases[phase]+=1
                if opt.list:
                    print(phase,name,formula.count('(assert '),hashlib.sha256(formula.encode()).hexdigest())
                    continue
                todo.append(pool.submit(check,item,exe))
                if len(todo)>=2*opt.jobs:report(todo.popleft())
            while todo:report(todo.popleft())
    if phases!=expected or len(names)!=103:raise ValueError(('incomplete coverage',phases))
    if opt.list:
        print('LIST',len(names),dict(phases))
    else:
        for phase in expected:print(phase,phases[phase],steps[phase])
        print('PASS',len(names),'certificates,',sum(steps.values()),'RUP clauses')

if __name__=='__main__':main()
