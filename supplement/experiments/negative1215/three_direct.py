"""Three full menus and arbitrary positive backgrounds. No smaller games as assumptions."""
import sys, subprocess, gzip, tempfile, pathlib
from replay_remaining import verify, here, four

name='three_direct.trace.gz'
def source():
    lines=four.formula(['ABC']*3).splitlines()
    assert lines.pop()=='(check-sat)'
    # Last nine single-deletion clauses and nine fixed-player clauses are unnecessary.
    dropped=lines[-18:]
    assert len(dropped)==18 and all(x.startswith('(assert (or (and ') for x in dropped)
    lines=lines[:-18]
    assert all(x.startswith('(assert (or (> (- (+ ') for x in lines[-27:])
    return '\n'.join(lines+['(check-sat)'])+'\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    formula=source()
    print(name,formula.count('(assert '),'assertions',flush=True)
    if sys.argv[1:]==['generate']:
        trace=here/name
        assert not trace.exists()
        with tempfile.TemporaryDirectory(dir=here) as folder:
            out=pathlib.Path(folder)/'trace.smt2'
            command=['z3','-in','-T:90','memory_max_size=820','sat.euf=true','solver.proof.log='+str(out)]
            res=subprocess.run(command,input=formula,capture_output=True,text=True,check=True)
            print(res.stdout.strip(),flush=True)
            if res.stdout.strip()!='unsat':raise ValueError('no certificate')
            trace.write_bytes(gzip.compress(out.read_bytes(),compresslevel=5,mtime=0))
    verify(name,formula)
