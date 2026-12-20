"""split Duel certificates according to occupancy in one conditioned B answer."""
import duel
from lazy import *
import lazy

def pins(idx):
    p={3:'AABBC',4:'AABCC'}[idx]
    for q in map(''.join,product('B','AC','ABC','ABC','ABC')):
        if len(set(q))!=3 or q.count('B')==1:continue
        if q[1]=='A':
            if not any(x=='C' and y=='B' for x,y in zip(p,q)):continue
            if not any(x=='B' and y=='C' for x,y in zip(p,q)):continue
        i,j=(2,3) if idx==3 else (3,4)
        if q[i]>q[j]:continue
        yield q

def make(index,o):
    s,pin=o.split('_')
    assert pin in pins(index)
    src=duel.make(index,s)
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
    def earn(i,k):return f'(+ {p(k)} {d(k,{i},{i}|{q for q,j in enumerate(pin) if j==k})})'
    def cmp(i,j,k):return f'(< {earn(i,j)} {earn(i,k)})' if j<k else neg(f'(< {earn(i,k)} {earn(i,j)})')
    i,j=(2,3) if index==3 else (3,4)
    if pin[i]!=pin[j]:
        expr=f'(assert (> {y("A",{i})} {y("A",{j})}))\n'
        assert src.count(expr)==1
        src=src.replace(expr,'')
    for i,j in enumerate(pin):
        if i:
            for k in 'ABC':
                if j!=k:add(neg(cmp(i,j,k)))
    return src.replace('(check-sat)','\n'.join(rules)+'\n(check-sat)')

if __name__=='__main__':
    lazy.make=make
    for k in sys.argv[2:]:
        idx=int(k[0])
        if '_' in k:
            lazy.solve(idx,k[1:],sys.argv[1],sys.argv[1]=='check')
        elif sys.argv[1]=='list':print(idx,list(pins(idx)))
        else:
            for q in pins(idx):lazy.solve(idx,k[1:]+'_'+q,sys.argv[1],sys.argv[1]=='check')
