"""Small log-sum relaxations with optional branch assumptions and exact replay."""
from fivetrace import *
from fractions import Fraction as F
import re,time

def make(index,options):
    mode=(index<<17)+128+(0 if 'q' in options else 256)
    if 'a' in options:mode|=1
    if 'e' in options or 'E' in options:mode|=16+64
    if 'E' in options:mode|=1024
    if 'p' in options:mode|=4
    if 'm' in options:mode|=1<<20
    if 'm' in options and 'l' in options:mode|=1<<23
    if 't' in options:mode|=1<<24
    if 'b' in options:mode|=1<<21
    if 'c' in options:mode|=1<<22
    if 'D' in options:mode|=512
    if 'd' in options:mode|=32768
    if 's' in options:mode|=2
    if 'r' in options or 'H' in options or 'L' in options:mode|=1<<30
    if 'H' in options:mode|=1<<31
    if 'L' in options:mode|=1<<32
    if 'Y' in options:mode|=1<<33
    if 'N' in options:mode|=1<<34
    if 'z' in options:mode|=1<<35
    if 'w' in options:mode|=1<<36
    if 'P' in options:mode|=1<<37
    if 'g' in options:mode|=1<<38
    if 'Q' in options:mode|=1<<39
    if 'X' in options:mode|=1<<40
    if 'J' in options:mode|=1<<41
    if 'M' in options:mode|=1<<42
    if 'W' in options:mode|=1<<43
    if 'O' in options:mode|=1<<44
    if 'I' in options:mode|=1<<45
    if 'K' in options:mode|=1<<46
    if 'G' in options:mode|=1<<47
    if 'T' in options or 'U' in options:mode|=1<<49
    if 'U' in options:mode|=1<<50
    data=formula(['ABC']*5,mode).splitlines()
    assert data.pop()=='(check-sat)'
    n=90 if 'D' in options else 30 if 'd' in options else 0
    if 'f' not in options:
        data=data[:-n-15]+(data[-n:] if n else [])
    def y(j,I):
        if I=={0}:return '0.0'
        return f'x_{"ABC".index(j)}_{sum(1<<(i+1) for i in I)}_0'
    if 'u' in options:
        data.append(f'(assert (< {y("B",{1})} (+ {y("A",{1})} {y("A",{1})})))')
        K={2,3} if index==3 else {2}
        data.append(f'(assert (< {y("B",K)} (+ (- t1 t0) {y("A",{1})})))')
    if 'v' in options:
        assert 'Y' in options and index in (3,4)
        data.append(f'(assert (< {y("C",{1})} (+ {y("A",{1})} {y("A",{1})})))')
        K={4} if index==3 else {3,4}
        data.append(f'(assert (< {y("C",K)} (- {y("A",{1})} t0)))')
    return '\n'.join(data+['(check-sat)'])+'\n'

def solve(index,options,timeout,check=False):
    key=f'lazy{index}_{options}'
    src=make(index,options)
    trace=here/(key+'.trace.gz')
    print(key,src.count('(assert '),'assertions',flush=True)
    with tempfile.TemporaryDirectory(dir=here) as folder:
        folder=pathlib.Path(folder)
        source=folder/'input.smt2'
        source.write_text(src)
        if not check:
            raw=folder/'trace.smt2'
            command=['z3','-in','-T:'+str(timeout),'memory_max_size=820','sat.euf=true','solver.proof.log='+str(raw)]
            start=time.monotonic()
            res=subprocess.run(command,input=src+'(get-model)\n',capture_output=True,text=True)
            print(res.stdout.splitlines()[0:1],res.stderr[:300],'time',round(time.monotonic()-start,1),flush=True)
            if res.stdout.startswith('sat\n'):
                (here/(key+'.model')).write_text('ABC_ABC_ABC_ABC_ABC '+key+'\n'+res.stdout)
            if not res.stdout.startswith('unsat\n'):return
            trace.write_bytes(gzip.compress(raw.read_bytes(),compresslevel=5,mtime=0))
            print('size',raw.stat().st_size,trace.stat().st_size,flush=True)
        subprocess.run([sys.executable,'-B',str(rank/'proof-replay.py'),'--source',str(source),'--trace',str(trace)],check=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    arg=sys.argv[1]
    for key in sys.argv[2:]:
        solve(int(key[0]),key[1:],arg,arg=='check')
