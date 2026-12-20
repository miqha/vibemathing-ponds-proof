"""Two profiles, each of which has only one profitable move (by player 0).
A top player targets B from first profile AABBC/AABCC.
In the next profile an A or B top player targets C."""
from lazy import *
import lazy

def pins(idx, letter):
    p={3:'AABBC',4:'AABCC'}[idx]
    for q in map(''.join,product(letter,'ABC','ABC','ABC','ABC')):
        if len(set(q))!=3:continue
        if letter=='A':
            if q.count('A')!=2:continue
            if not any(x!='B' and y=='B' for x,y in zip(p,q)):continue
            if q[1]=='A' and not any(x=='B' and y=='C' for x,y in zip(p,q)):continue
        i,j=(2,3) if idx==3 else (3,4)
        if q[i]>q[j]:continue
        yield q

def make(index,o):
    s,pin=o.split('_')
    assert s.startswith('tot') and pin in pins(index,pin[0])
    opts='apmtuHN'+('fD' if 'D' in s else '')
    for k in 'egwbc':
        if k in s:opts+=k
    src=lazy.make(index,opts)
    rules=[]
    def add(expr):rules.append('(assert '+expr+')')
    def conj(items):return '(and '+' '.join(items)+')'
    def disj(items):return '(or '+' '.join(items)+')'
    def neg(t):return '(not '+t+')'
    def p(j):return dict(A='t0',B='t1',C='0.0')[j]
    def y(j,I):
        if I=={0}:return '0.0'
        assert I
        return f'x_{"ABC".index(j)}_{sum(1<<(i+1) for i in I)}_0'
    def d(j,U,V):return f'(- {y(j,U)} {y(j,V)})'
    i,j=(2,3) if index==3 else (3,4)
    if pin[i]!=pin[j]:
        expr=f'(assert (> {y("A",{i})} {y("A",{j})}))\n'
        assert src.count(expr)==1
        src=src.replace(expr,'')
    for act in map(''.join, product('ABC',repeat=5)):
        if len(set(act))!=3:continue
        def earn(i,k):return f'(+ {p(k)} {d(k,{i},{i}|{q for q,j in enumerate(act) if j==k})})'
        def cmp(i,j,k):return f'(< {earn(i,j)} {earn(i,k)})' if j<k else neg(f'(< {earn(i,k)} {earn(i,j)})')
        gains={(i,k):cmp(i,j,k) for i,j in enumerate(act) for k in 'ABC' if j!=k}
        anywin=disj(g for (i,k),g in gains.items() if i)
        if act==pin:
            for (i,k),g in gains.items():
                add(g if i==0 and k=='C' else neg(g))
        if act[0]=='A' and act.count('A')==2:
            i=act.index('A',1)
            a=y('A',{i})
            if pin[0]=='B':
                add(disj((anywin,gains[0,'B'])))
            if i!=1:
                add(disj((anywin,conj((gains[0,'B'],gains[0,'C'])),f'(> {a} {y("A",{1})})')))
            for k in 'BC':
                z=y(k,{q for q,w in enumerate(act) if w==k})
                r=f'(- {p(k)} t0)'
                add(disj((anywin,neg(gains[0,k]),f'(< {y(k,{i})} (+ {a} {a}))')))
                add(disj((anywin,neg(gains[0,k]),f'(< {z} (+ {a} {r} {r}))')))
    return src.replace('(check-sat)','\n'.join(rules)+'\n(check-sat)')

if __name__=='__main__':
    old=lazy.make
    def new(index,options):
        lazy.make=old
        try:return make(index,options)
        finally:lazy.make=new
    lazy.make=new
    for k in sys.argv[2:]:
        idx=int(k[0])
        if sys.argv[1]=='list':print(idx,k[-1],list(pins(idx,k[-1])))
        else:lazy.solve(idx,k[1:],sys.argv[1],sys.argv[1]=='check')
