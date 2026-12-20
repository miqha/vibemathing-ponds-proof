"""Logarithmic necessary conditions for X and singletons Y, Z with Z a minimum in two columns."""
from pathlib import Path
import tempfile, hashlib, gzip, json, shutil
from itertools import product, permutations
import sys,subprocess
def formula(t):
    assert t in (2,3)
    names=set()
    rules=[]
    def var(kind,j,*p):
        name=f'x_{"adlpuvwx".index(kind)}_{j}_{3*p[0]+p[1] if p else 0}'
        names.add(name)
        return name
    def add(expr):rules.append('(assert '+expr+')')
    def gt(a,b):return f'(> {a} {b})'
    def ge(a,b):return f'(>= {a} {b})'
    def sub(a,b):return f'(- {a} {b})'
    def case(*options):add('(or '+' '.join(options)+')')
    def p(i):return var('p',0,*i)
    def x(i,j):return var('x',j,*i)
    def A(i,j):return var('l',j,*i)
    def a(j):return var('a',j)
    def b(i,j):return 2*int(i[0]==j)+int(i[1]==j)
    def C(P,j,m):return var('dwvu'[m],j,*P)
    def wt(j,z):return a(j) if z==2 else '0.0'
    def price(P,j,z):return sub(C(P,j,b(P,j)|z),wt(j,z))
    grid=list(product(range(3),repeat=2))
    for j in range(3):add(gt(a(j),'0.0') if j<t else gt('0.0',a(j)))
    for P in grid:
        add(f'(= (+ {x(P,0)} {x(P,1)} {x(P,2)}) 0.0)')
        for j in range(3):
            add(gt(p(P),sub(C(P,j,b(P,j)),A(P,j))))
            if j<2:add(gt(A(P,j),'0.0'))
            for z in [1,2]:
                add(gt(C(P,j,z),C(P,j,0)))
                add(gt(C(P,j,3),C(P,j,z)))
            r=sub(C(P,j,2),C(P,j,1))
            for u,v in [(a(j),r),(r,'0.0')]:add(gt(u,v) if j<t else gt(v,u))
        case(*(gt(price(P,P[k],z),price(P,j,z)) for k,z in enumerate([2,1]) for j in range(3) if j!=P[k]))
    for P,Q in permutations(grid,2):
        for j in range(3):
            no=ge(x(P,j),x(Q,j))
            lt=gt(x(P,j),x(Q,j))
            case(lt,ge(A(P,j),A(Q,j)))
            case(no,gt(sub(C(Q,j,b(P,j)),A(Q,j)),p(P)))
            for m in range(4):case(lt,ge(C(Q,j,m),C(P,j,m)))
            case(no,ge(x(Q,j),f'(+ {x(P,j)} 1.0)'))
            for z in [1,2]:
                if b(P,j)&z and (b(P,j)-z)&b(Q,j)==b(P,j)-z:
                    case(gt(p(Q),p(P)),gt(wt(j,z),A(Q,j)),ge(f'(+ {x(P,j)} 1.0)',x(Q,j)))
            for z in [1,2]:
                small=gt(wt(j,z),A(Q,j))
                large=gt(A(Q,j),wt(j,z))
                for m in [0,3-z]:
                    case(no,small,ge(C(Q,j,m),C(P,j,m+z)))
                    case(no,large,ge(sub(C(Q,j,m),A(Q,j)),sub(C(P,j,m+z),wt(j,z))))
                if not b(P,j)&z:
                    case(no,small,gt(price(P,j,z),p(P)))
                    case(no,large,gt(sub(C(P,j,b(P,j)+z),A(Q,j)),p(P)))
    return '\n'.join(['(set-logic QF_LRA)',*(f'(declare-const {n} Real)' for n in sorted(names)),*rules,'(check-sat)'])+'\n'

here=Path(__file__).resolve().parent
rank=here.parents[1]/'archive/before-2026-12-14/problems/three-resource-sharing/experiments/rank-extension'

def certify(t,task):
    s=formula(t)
    assert s.count('(assert ')==4152
    trace=here/f'two-min-{t}.trace.gz'
    with tempfile.TemporaryDirectory(dir=here) as folder:
        source=Path(folder)/'input.smt2'
        source.write_text(s)
        if task=='generate':
            proof=Path(folder)/'proof'
            options=['z3','-in','-T:150','memory_max_size=900','sat.euf=true','solver.proof.log='+str(proof)]
            r=subprocess.run(options,input=s,capture_output=True,text=True,check=True)
            print('case',t,r.stdout.strip(),'bytes',proof.stat().st_size,flush=True)
            if r.stdout.strip()!='unsat':raise RuntimeError(r.stdout+r.stderr)
            with trace.open('xb') as f, gzip.GzipFile(fileobj=f, mode='wb',compresslevel=5,mtime=0,filename='') as g, proof.open('rb') as src:
                shutil.copyfileobj(src,g)
            return
        if task!='replay':raise ValueError(task)
        args=[sys.executable,'-B',str(here/'replay-grid.py'),'--source',str(source),'--trace',str(trace)]
        res=json.loads(subprocess.run(args,check=True,stdout=subprocess.PIPE,text=True).stdout)
        assert res['verdict']=='PASS' and res['input_assertions']==4152
        assert res['source_sha256']==hashlib.sha256(s.encode()).hexdigest()
        assert res['trace_sha256']==hashlib.sha256(trace.read_bytes()).hexdigest()
        print('case',t,json.dumps(res,sort_keys=True),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    task=sys.argv[1]
    cases=list(map(int,sys.argv[2:])) or [2,3]
    for t in cases:certify(t,task)
