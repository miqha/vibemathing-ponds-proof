"""No full equilibrium and none after forbidding action C to 0 at top prize A.
Suppose 0 wants B in every answer at A and wants A in every answer at B.
Only used profiles with h's action A or B."""
import lazy
from lazy import *

def make(index,o):
    assert o.startswith("duel") and index in (3,4)
    start={3:'AABBC',4:'AABCC'}[index]
    names={'t0','t1'}
    rules=[]
    def add(expr):rules.append('(assert '+expr+')')
    def conj(items):return '(and '+' '.join(items)+')'
    def disj(items):return '(or '+' '.join(items)+')'
    def neg(t):return '(not '+t+')'
    def p(j):return dict(A='t0',B='t1',C='0.0')[j]
    def y(j,I):
        if I=={0}:return '0.0'
        assert I
        name=f'x_{"ABC".index(j)}_{sum(1<<(i+1) for i in I)}_0'
        names.add(name)
        return name
    def d(j,U,V):return f'(- {y(j,U)} {y(j,V)})'
    def contract(x,z):
        add(f'(or (<= {x} 0.0) (> {z} 0.0))')
        add(f'(or (> {x} 0.0) (<= {z} 0.0))')
        add(f'(or (<= {x} 0.0) (> {x} {z}))')
        add(f'(or (> {x} 0.0) (<= {x} {z}))')
    for j in 'BC':
        add(f'(< {p(j)} t0)')
        add(f'(< t0 (+ {p(j)} 1.0))')
    for i in range(1,5):
        add(f'(< {y("A",{i})} 0.0)')
        for k in range(i+1,5):
            if start[i]==start[k]:add(f'(> {y("A",{i})} {y("A",{k})})')
    if 'b' in o:add('(> t1 0.0)')
    if 'c' in o:add('(< t1 0.0)')
    if 'H' in o:
        for i in (2,3,4):
            add(f'(< {y("A",{i})} {y("A",{1})})')
    anchor=[]
    if '-' in o:
        anchor=o.split('-')[1]
        assert len(anchor)==3
        for i,k in enumerate(anchor,2):
            assert k in 'AB'
            x='B' if k=='A' else 'A'
            add(f'(> {y(k,{i})} {y(x,{i})})')
    elastic=[]
    for j in 'ABC':
        actors=set(range(1 if j=='C' else 0,5))
        for l in range(1,5):
            for U in (set(a) for a in combinations(sorted(actors),l)):
                for q in sorted(actors-U):add(f'(> {y(j,U|{q})} {y(j,U)})')
                for i,q in combinations(sorted(actors-U),2):
                    add(f'(> (+ {y(j,U|{i})} {y(j,U|{q})}) (+ {y(j,U)} {y(j,U|{i,q})}))')
                    contract(d(j,{i},{q}),d(j,U|{i},U|{q}))
                if 'E' in o and l<=1:
                    for i in sorted(actors-U):
                        elastic.append((j,i,U,d(j,{i},U),d(j,U|{i},U)))
        if 'P' in o:
            for i,h in combinations(sorted(actors),2):
                v=y(j,{i,h})
                a,b=y(j,{i}),y(j,{h})
                add(f'(> (+ {v} {v}) (+ {a} {b} 2.0))')
                add(f'(or (< {v} (+ {a} 1.0)) (< {v} (+ {b} 1.0)))')
        if 'X' in o:
            for i,h in combinations(sorted(actors),2):
                for q in sorted(actors-{i,h}):
                    for z in sorted(actors-{i,h,q}):
                        contract(d(j,{i,h},{q}),d(j,{z,i,h},{z,q}))
    for (j,i,U,x,z),(k,h,V,a,b) in combinations(elastic,2):
        if i!=h or j==k:continue
        contract(f'(- {x} {a})',f'(- {z} {b})')
    eqs=[]
    fixed={}
    dropped={}
    arr={}
    uncond=[]
    for act in map(''.join,product('AB-' if 'U' in o else 'AB','ABC','ABC','ABC','ABC')):
        if not set('ABC')<=set(act):continue
        def earn(i,k):return f'(+ {p(k)} {d(k,{i},{i}|{q for q,j in enumerate(act) if j==k})})'
        def cmp(i,j,k):return f'(< {earn(i,j)} {earn(i,k)})' if j<k else neg(f'(< {earn(i,k)} {earn(i,j)})')
        gains={(i,k):cmp(i,j,k) for i,j in enumerate(act) if i for k in 'ABC' if j!=k}
        anywin=disj(gains.values())
        if act[0]=='-':
            uncond.append(neg(anywin))
            continue
        if act==start:
            for g in gains.values():add(neg(g))
        x=act[0]
        u='B' if x=='A' else 'A'
        gain=cmp(0,x,u)
        add(disj((anywin,gain)))
        groups={j:{q for q,v in enumerate(act) if j==v} for j in 'ABC'}
        if x=='A':
            if len(groups[x])!=2:
                add(anywin)
            else:
                partner=next(iter(groups[x]-{0}))
                a=y('A',{partner})
                b=y('B',{partner})
                if partner!=1 and 'M' in o:
                    add(disj((anywin,f'(> {a} {y("A",{1})})')))
                add(disj((anywin,f'(< {b} (+ {a} {a}))')))
                add(disj((anywin,f'(< {y("B",groups["B"])} (+ {a} (- t1 t0)))')))
                if 'S' in o:
                    add(disj((anywin,f'(< {y("B",groups["B"])} (+ {a} (- t1 t0) (- t1 t0)))')))
        else:
            if 'H' in o:
                add(disj((anywin,f'(< {y("A",groups["A"])} {y("A",{1})})'))) if len(groups['B'])==1 else None
                if len(groups['B'])!=1 or act[1]!='C':
                    if 'I' in o:add(anywin)
                else:
                    eqs.append(neg(anywin))
            else:
                eqs.append(neg(anywin))
            for i in sorted(groups['B']-{0}):
                a=y('A',{i})
                b=y('B',{i})
                add(disj((anywin,f'(> {b} {a})')))
                if 'S' in o:
                    add(disj((anywin,f'(< {y("A",groups["A"])} (+ {y("B",groups["B"])} (- t0 t1)))')))
        gains[0,u]=gain
        if 'W' in o:
            for (i,k),g in gains.items():
                j=act[i]
                if len(groups[j])>1:continue
                if j=='A':add(neg(g))
                else:add(disj((neg(g),f'(> {y(k,{i})} {y(k,groups[k])})')))
        if 'R' in o:
            for (i,k),g in gains.items():
                j=act[i]
                if 'A' not in (j,k):continue
                if len(groups[j])<2:continue
                t=k if j=='A' else j
                a,b=[d(q,{i},groups[q]-{i}) for q in ('A',t)]
                add(disj((neg(g) if j=='A' else g,f'(> {b} (+ {a} (- t0 {p(t)})))')))
        if 'F' in o:
            for i in range(1,5):
                fixed.setdefault((i,act[i]),[]).append(conj(neg(g) for (q,k),g in gains.items() if q!=i))
        if 'D' in o:
            for u in gains:
                if u[0]:dropped.setdefault(u,[]).append(conj(neg(g) for k,g in gains.items() if k!=u))
        if 'T' in o:
            for (i,k),g in gains.items():
                if act[i]<k:arr[i,k,act]=g
    add(disj(eqs))
    if uncond:add(disj(uncond))
    for (i,k,act),g in arr.items():
        j=act[i]
        for h,b in enumerate(act):
            if i==h or b==j:continue
            for z in ('AB' if not h else 'ABC'):
                if b==z or (k!=b and z!=j):continue
                nxt=act[:h]+z+act[h+1:]
                if (i,k,nxt) in arr:add(disj((neg(g),arr[i,k,nxt])))
        if i and j=='A' and k=='B':
            nxt=act[:i]+'B'+act[i+1:]
            if (i,'C',nxt) not in arr:continue
            a,b=arr[i,'C',act],arr[i,'C',nxt]
            add(disj((neg(g),neg(b),a)))
            add(disj((g,b,neg(a))))
    for group in (*fixed.values(),*dropped.values()):add(disj(group))
    return '\n'.join(['(set-logic QF_LRA)',*(f'(declare-const {n} Real)' for n in sorted(names)),*rules,'(check-sat)'])+'\n'

if __name__=='__main__':
    lazy.make=make
    for k in sys.argv[2:]:lazy.solve(int(k[0]),k[1:],sys.argv[1],sys.argv[1]=='check')
