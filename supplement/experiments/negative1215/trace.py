"""Generate and validate the smaller log-sum formula through the archived RUP checker."""
import sys,itertools,pathlib,tempfile,gzip,subprocess
from itertools import product,combinations

here=pathlib.Path(__file__).resolve().parent
rank=here.parents[1]/'archive/before-2026-12-14/problems/three-resource-sharing/experiments/rank-extension'

def formula(menu):
    names=set()
    def p(j):
        if j=='C': return '0.0'
        names.add('t'+str('AB'.index(j)))
        return 't'+str('AB'.index(j))
    def y(j,I):
        if I=={-1}: return '0.0'
        assert I
        name='x_'+str('ABC'.index(j))+'_'+str(sum(1<<(i+1) for i in I))+'_0'
        names.add(name)
        return name
    def d(j,S,T):return f'(- {y(j,S)} {y(j,T)})'
    rules=[]
    def add(expr):rules.append(f'(assert {expr})')
    def contract(x,z):
        add(f'(or (< {x} 0.0) (> {z} 0.0))')
        add(f'(or (> {x} 0.0) (< {z} 0.0))')
        add(f'(or (< {x} 0.0) (> {x} {z}))')
        add(f'(or (> {x} 0.0) (< {x} {z}))')
    if menu.count("AC")==menu.count("BC"):
        add(f'(> {p("A")} {p("B")})')
        if menu.count("AB")==menu.count("BC"):add(f'(> {p("B")} {p("C")})')
    for i,k in combinations(range(len(menu)),2):
        if menu[i]==menu[k]:
            j=menu[i][0]
            add(f'(> {y(j,{i})} {y(j,{k})})')
    def key(S):return sum(1<<(i+1) for i in S)
    for j in 'ABC':
        actors=[i for i,m in enumerate(menu) if j in m]
        sets=sorted([set(x)|{-1} for n in range(len(actors)+1) for x in combinations(actors,n)],key=key)
        for t in sets:
            rest=sorted(set(actors)-t)
            for i in rest:add(f'(> {y(j,t|{i})} {y(j,t)})')
            for i,k in combinations(rest,2):
                add(f'(> (+ {y(j,t|{i})} {y(j,t|{k})}) (+ {y(j,t)} {y(j,t|{i,k})}))')
                contract(d(j,{i},{k}),d(j,t|{i},t|{k}))
        for U,V in combinations(sets,2):
            if U<V:continue
            for b in sorted((U&V)-{-1}):
                contract(d(j,U-{b},V-{b}),d(j,U,V))
    dropped={}
    fixed={}
    for act in product(*menu):
        def earn(i,j):
            people={-1,i}|{q for q,b in enumerate(act) if b==j}
            return f'(+ {p(j)} {d(j,{i},people)})'
        gains={(i,k):f'(- {earn(i,k)} {earn(i,j)})' for i,j in enumerate(act) for k in menu[i] if k!=j}
        def anywin(items):return '(or '+' '.join(f'(> {g} 0.0)' for g in items)+')'
        add(anywin(gains.values()))
        for h,m in enumerate(menu):
            if m=='ABC':
                for k in m:
                    if k==act[h]:continue
                    stable=[f'(< {g} 0.0)' for c,g in gains.items() if c!=(h,k)]
                    dropped.setdefault((h,k),[]).append('(and '+' '.join(stable)+f' (> {gains[h,k]} 0.0))')
            stable=[f'(< {g} 0.0)' for (i,k),g in gains.items() if i!=h]
            win=anywin(g for (i,k),g in gains.items() if i==h)
            fixed.setdefault((h,act[h]),[]).append('(and '+' '.join(stable)+f' {win})')
    for alternatives in [*dropped.values(),*fixed.values()]:
        add('(or '+' '.join(alternatives)+')')
    return '\n'.join(['(set-logic QF_LRA)',*(f'(declare-const {n} Real)' for n in sorted(names)),*rules,'(check-sat)'])+'\n'

def run(menu,generate=False):
    if not __debug__: raise RuntimeError('Assertions required')
    assert set(menu)<={'ABC','AB','AC','BC'} and len(menu)==4
    trace=here/('_'.join(menu)+'.trace.gz')
    with tempfile.TemporaryDirectory(dir=here) as folder:
        folder=pathlib.Path(folder)
        source=folder/'input.smt2'
        source.write_text(formula(menu))
        print(menu,source.read_text().count('(assert '),'assertions',flush=True)
        if generate:
            raw=folder/'trace.smt2'
            command=['z3','-in','-T:150','memory_max_size=820','sat.euf=true','solver.proof.log='+str(raw)]
            res=subprocess.run(command,input=source.read_text(),capture_output=True,text=True)
            print(res.stdout[:300],res.stderr[:300],flush=True)
            if res.returncode or res.stdout.strip()!='unsat':raise ValueError('no certificate')
            trace.write_bytes(gzip.compress(raw.read_bytes(),compresslevel=5,mtime=0))
            print('size',raw.stat().st_size,trace.stat().st_size,flush=True)
        subprocess.run([sys.executable,'-B',str(rank/'proof-replay.py'),'--source',str(source),'--trace',str(trace)],check=True)
if __name__=='__main__':run(sys.argv[2:],sys.argv[1]=='generate')
