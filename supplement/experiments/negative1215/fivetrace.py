"""Generate and validate the smaller log-sum formula through the archived RUP checker."""
import sys,itertools,pathlib,tempfile,gzip,subprocess
from itertools import product,combinations

here=pathlib.Path(__file__).resolve().parent
rank=here.parents[1]/'archive/before-2026-12-14/problems/three-resource-sharing/experiments/rank-extension'

def formula(menu,mode=1):
    names=set()
    def p(j):
        if j=='C': return '0.0'
        names.add('t'+str('AB'.index(j)))
        return 't'+str('AB'.index(j))
    def y(j,I):
        if I=={0}: return '0.0'
        assert I
        name='x_'+str('ABC'.index(j))+'_'+str(sum(1<<(i+1) for i in I))+'_0'
        names.add(name)
        return name
    def d(j,S,T):return f'(- {y(j,S)} {y(j,T)})'
    rules=[]
    def add(expr):
        if mode&65536:
            expr=expr.replace(' 1.6)',' 8.0)').replace(' 1.0)',' 5.0)').replace(' 2.0)',' 10.0)')
        rules.append(f'(assert {expr})')
    def contract(x,z):
        if mode&128:
            add(f'(or (<= {x} 0.0) (> {z} 0.0))')
            add(f'(or (> {x} 0.0) (<= {z} 0.0))')
            add(f'(or (<= {x} 0.0) (> {x} {z}))')
            add(f'(or (> {x} 0.0) (<= {x} {z}))')
            return
        add(f'(or (< {x} 0.0) (> {z} 0.0))')
        add(f'(or (> {x} 0.0) (< {z} 0.0))')
        add(f'(or (< {x} 0.0) (> {x} {z}))')
        add(f'(or (> {x} 0.0) (< {x} {z}))')
    case=(mode>>17)&7
    split=bool(mode&16384) or bool(case)
    if split:
        assert menu==['ABC']*5
        initial=('AAABC','AAABC','AAABB','AABBC','AABCC','AABBB')[case]
        for i in [1,2,3,4]:add(f'(< {y("A",{i})} 0.0)')
        for i,k in combinations(range(1,5),2):
            if initial[i]==initial[k]:add(f'(> {y("A",{i})} {y("A",{k})})')
        if not case:
            add(f'(> {p("A")} (+ {p("B")} 1.0))')
            add(f'(> {p("A")} 1.0)')
            add(f'(< {y("A",{0,1,2})} 1.6)')
            add(f'(> {y("B",{0})} (+ {y("B",{3})} 1.0))')
        else:
            add(f'(> {p("A")} {p("B")})')
            add(f'(> {p("A")} 0.0)')
            if initial[2]=='A':
                add(f'(< {y("A",{0,1,2})} 1.6)')
            else:
                add(f'(< {y("A",{0,1})} 1.0)')
                add(f'(< {y("B",{q for q,b in enumerate(initial) if b=="B"})} 0.0)')
    elif menu.count("AC")==menu.count("BC"):
        add(f'(> {p("A")} {p("B")})')
        if menu.count("AB")==menu.count("BC"):add(f'(> {p("B")} {p("C")})')
    elif menu.count("AB")==menu.count("AC"):add(f'(> {p("B")} {p("C")})')
    if mode&2048:add(f'(> {p("A")} {p("B")})')
    if mode&4096:
        add(f'(> {p("B")} {p("A")})')
        add(f'(> {p("A")} {p("C")})')
    if mode&8192:add(f'(> {p("C")} {p("A")})')
    if mode&(1<<21):add(f'(> {p("B")} {p("C")})')
    if mode&(1<<22):add(f'(> {p("C")} {p("B")})')
    prune=bool(mode&(1<<30))
    high=bool(mode&(1<<31))
    low=bool(mode&(1<<32))
    partial_high=bool(mode&(1<<48))
    if partial_high:
        assert high and prune and not low and menu[:4]==['ABC']*4
        assert menu[4] in ['AB','AC','BC'] and not split
        absent=next(j for j in 'ABC' if j not in menu[4])
        add(f'(> {p("B")} 0.0)')
    if prune:
        assert (case in (3,4) or partial_high) and not mode&(1<<26)
        if partial_high:add(f'(> {p("A")} {p("B")})')
        add(f'(< {p("A")} (+ {p("B")} 1.0))')
        if high:add(f'(< {p("A")} 1.0)')
        if low:add(f'(> {p("A")} 1.0)')
        if low:add(f'(> {p("B")} {p("C")})')
    if mode&(1<<40):
        assert high and prune and case in (3,4) and not mode&(1<<25)
        names.update(('t2','t3'))
        for k,r in zip('BC',('t2','t3')):
            q=f'(- {p("A")} {p(k)})'
            add(f'(< (+ {r} 2.0) (+ {q} {q}))')
        add('(or (< t1 0.0) (> (- t3 t2) (+ t1 t1)))')
        add('(or (> t1 0.0) (< (- t3 t2) (+ t1 t1)))')
    for i,k in combinations(range(len(menu)),2):
        if not split and menu[i]==menu[k]:
            j=menu[i][0]
            add(f'(> {y(j,{i})} {y(j,{k})})')
    def key(S):return sum(1<<(i+1) for i in S)
    elasticity=[]
    for j in 'ABC':
        actors=[i for i,m in enumerate(menu) if j in m]
        sets=sorted([set(x) for n in range(1,len(actors)+1) for x in combinations(actors,n)],key=key)
        if mode&16:
            for a,b in combinations(sets,2):
                if a&b:continue
                if not mode&32 and len(a|b)>(3 if mode&1024 else 2):continue
                for X,Y in [(a,b),(b,a)]:
                    if mode&1024 and len(X)>1:continue
                    elasticity.append((d(j,X,Y),d(j,X|Y,Y),j,X,Y))
        if mode&4:
            for a,b in combinations(sets,2):
                if a&b:continue
                if not mode&8 and len(a|b)>2:continue
                c=y(j,a|b)
                u=y(j,a)
                v=y(j,b)
                add(f'(> (+ {c} {c}) (+ {u} {v} 2.0))')
                add(f'(or (< {c} (+ {u} 1.0)) (< {c} (+ {v} 1.0)))')
        for t in sets:
            rest=sorted(set(actors)-t)
            for i in rest:add(f'(> {y(j,t|{i})} {y(j,t)})')
            for i,k in combinations(rest,2):
                add(f'(> (+ {y(j,t|{i})} {y(j,t|{k})}) (+ {y(j,t)} {y(j,t|{i,k})}))')
                if mode&1:contract(d(j,{i},{k}),d(j,t|{i},t|{k}))
        for U,V in combinations(sets,2) if mode&2 else []:
            if U<V or not U&V:continue
            for b in sorted((U&V)-{-1}):
                contract(d(j,U-{b},V-{b}),d(j,U,V))
    for (x,z,j,X,Y),(a,b,k,U,V) in combinations(elasticity,2):
        if j==k:continue
        if mode&64 and X!=U:continue
        if mode&1024 and len(Y|V)>1 and Y&V:continue
        contract(f'(- {x} {a})',f'(- {z} {b})')
    dropped={}
    fixed={}
    arrows={}
    doubles={}
    triples={}
    nearby={}
    nearby_specs=[]
    if mode&(1<<42) or mode&(1<<43):
        assert high and prune and case in (3,4) and not mode&(1<<25)
        if mode&(1<<42):
            nearby_specs.extend([('B',False,'(- t0 1.0)',''),('C',False,'(- t0 1.0)',''),
                                 ('A',True,'1.0','(< t1 0.0)'),('A',True,'(+ t1 1.0)','(> t1 0.0)')])
        if mode&(1<<43):
            nearby_specs.extend([('B',True,'1.0',''),('C',True,'(+ t1 1.0)',''),
                                 ('A',False,'(- t1 1.0)','(< t1 0.0)'),('A',False,'(- 0.0 1.0)','(> t1 0.0)')])
    inverse=bool(mode&(1<<25))
    pure_inverse=bool(mode&(1<<26))
    def ext(j,i,q):
        name=f'x_{3+"ABC".index(j)}_{i}_{q}' if i!=q else f't{3+"ABC".index(j)}'
        names.add(name)
        return name
    def cost(i,j):
        people=sorted({i}|{q for q,b in enumerate(act) if b==j})
        parts=[ext(j,i,q) for q in people]
        return parts[0] if len(parts)==1 else '(+ '+' '.join(parts)+')'
    if pure_inverse:
        assert inverse and case in (3,4) and not mode&((1<<24)|(1<<23)|(1<<22)|(1<<21))
        rules.clear()
        names.clear()
        add(f'(< {ext("A",0,0)} {ext("B",0,0)})')
        add(f'(< {ext("A",0,0)} {ext("C",0,0)})')
        for i,k in combinations(range(5),2):
            if i==0 or initial[i]==initial[k]:
                add(f'(> {ext("A",0,i)} {ext("A",0,k)})')
        terms=' '.join(ext('B',0,q) for q,b in enumerate(initial) if b=='B')
        if initial.count('B')>1:terms='(+ '+terms+')'
        add(f'(< {terms} {ext("B",0,0)})')
        for j in 'ABC':
            for q,h in combinations(range(5),2):
                add(f'(> (+ {ext(j,q,h)} {ext(j,h,q)}) (+ {ext(j,0,0)} {ext(j,0,0)}))')
            if mode&(1<<27):
                for (i,k),(q,h) in product(combinations(range(5),2),repeat=2):
                    s=f'(< {ext(j,0,i)} {ext(j,0,k)})'
                    t=f'(< {ext(j,0,h)} {ext(j,0,q)})'
                    v=f'(> (+ {ext(j,i,q)} {ext(j,k,h)}) (+ {ext(j,k,q)} {ext(j,i,h)}))'
                    add(f'(or (not {s}) (not {t}) {v})')
                    add(f'(or {s} {t} {v})')
                    add(f'(or {s} (not {t}) (not {v}))')
                    add(f'(or (not {s}) {t} (not {v}))')
            if mode&(1<<28):
                for (i,q),(k,h) in combinations(product(range(5),repeat=2),2):
                    if q==k or i==k or q==h:continue
                    u=f'(< {ext(j,i,q)} {ext(j,k,h)})'
                    v=f'(< {ext(j,i,k)} {ext(j,q,h)})'
                    add(f'(or (not {u}) {v})')
                    add(f'(or {u} (not {v}))')
    if inverse:
        assert mode&128 and menu==['ABC']*5
        for j in 'ABC':
            add(f'(> {ext(j,0,0)} 0.0)')
            for i in range(5):
                for q in range(5):
                    if i==q:continue
                    add(f'(> {ext(j,i,q)} 0.0)')
                for q,h in combinations(range(5),2):
                    u=f'(< {ext(j,0,q)} {ext(j,0,h)})' if pure_inverse else f'(< {y(j,{q})} {y(j,{h})})'
                    v=f'(< {ext(j,i,q)} {ext(j,i,h)})'
                    add(f'(or (not {u}) {v})')
                    add(f'(or {u} (not {v}))')
                    if pure_inverse:
                        z=f'(< {ext(j,h,i)} {ext(j,q,i)})'
                        add(f'(or (not {u}) {z})')
                        add(f'(or {u} (not {z}))')
    for act in product(*menu):
        if prune and ('A' not in act or 'B' not in act or (high and 'C' not in act)):continue
        def earn(i,j):
            if pure_inverse:return f'(- {cost(i,j)})'
            people={i}|{q for q,b in enumerate(act) if b==j}
            return f'(+ {p(j)} {d(j,{i},people)})'
        gains={(i,k):f'(- {earn(i,k)} {earn(i,j)})' for i,j in enumerate(act) for k in menu[i] if k!=j}
        if mode&128:
            for (i,k) in gains:
                gains[i,k]=f'(< {earn(i,act[i])} {earn(i,k)})' if act[i]<k else f'(not (< {earn(i,k)} {earn(i,act[i])}))'
        def good(g):return g if mode&128 else f'(> {g} 0.0)'
        def bad(g):return f'(not {g})' if mode&128 else f'(< {g} 0.0)'
        def anywin(items):return '(or '+' '.join(good(g) for g in items)+')'
        add(anywin(gains.values()))
        if mode&(1<<45) and act[0]!='C':
            add(anywin(g for (i,k),g in gains.items() if (i,k)!=(0,'C')))
        if mode&(1<<46):
            assert high and prune
            if act[0]!='C':
                sole=[bad(g) for (i,k),g in gains.items() if (i,k)!=(0,'C')]
                sole.append(good(gains[0,'C']))
                dropped.setdefault((0,'C'),[]).append('(and '+' '.join(sole)+')')
        # Group estimate with m=2, see the five-player proof.
        if mode&(1<<47):
            assert high and prune
            pairs=[('A','B'),('A','C')]
            if mode&(1<<21):pairs.append(('B','C'))
            if mode&(1<<22):pairs.append(('C','B'))
            for j,k in pairs:
                total=y(j,{i for i,v in enumerate(act) if v==j})
                gap=f'(- {p(j)} {p(k)})'
                for i,q in combinations([i for i,v in enumerate(act) if v==k],2):
                    if j not in menu[i] or j not in menu[q]:continue
                    lhs=f'(+ {y(j,{i})} {y(j,{q})} {gap} {gap} {gap})'
                    add(f'(or {good(gains[i,j])} {good(gains[q,j])} (<= {lhs} (+ {total} {total})))')
        for spec in nearby_specs:
            changed,raising,newprize,unless=spec
            alternatives=nearby.setdefault(spec,[])
            direction=[g for (i,k),g in gains.items() if (act[i] if raising else k)==changed]
            conditions=[anywin(direction)]
            def alternate(i,k):
                if k!=changed:return earn(i,k)
                return f'(+ {newprize} {d(k,{i},{i}|{q for q,b in enumerate(act) if b==k})})'
            for (i,k),g in gains.items():
                if changed not in (act[i],k):conditions.append(bad(g))
                else:conditions.append(f'(<= {alternate(i,k)} {alternate(i,act[i])})')
            alternatives.append('(and '+' '.join(conditions)+')')
        if mode&(1<<40):
            for (i,k),g in gains.items():
                j=act[i]
                if 'A' not in (j,k):continue
                b=k if j=='A' else j
                weaker=good(g) if j=='A' else bad(g)
                rivals=lambda t:{q for q,z in enumerate(act) if z==t and q!=i}
                if not rivals('A'):continue
                t='t2' if b=='B' else 't3'
                u=d('A',rivals('A'),{i})
                add(f'(or (not {weaker}) (> {u} {t}))')
                if not rivals(b):
                    add(f'(or {weaker} (< {u} {t}))')
                    continue
                v=f'(+ (- {p("A")} {p(b)}) {d(b,rivals(b),{i})})'
                add(f'(or (not {weaker}) (> (+ {u} {u}) (+ {t} {v} 2.0)))')
                add(f'(or {weaker} (< {u} (+ {t} 1.0)) (< {u} (+ {v} 1.0)))')
        if mode&(1<<37):
            assert split and case==3 and low and mode&(1<<23)
            if act[0]==act[1]=='A' and act.count('A')==2 and act.count('B')==1:
                add(anywin(g for (i,k),g in gains.items() if i!=0))
        if mode&(1<<39):
            assert split and case==3 and low and mode&(1<<20)
            if act[0]=='A' and act.count('A')==2:
                others=anywin(g for (i,k),g in gains.items() if i!=0)
                if act.count('B')==1:add(others)
                if act.count('B')==2:
                    partner=act.index('A',1)
                    E=y('B',{q for q,j in enumerate(act) if j=='B'})
                    x=y("A",{partner})
                    add(f'(or {others} {good(gains[0,"B"])})')
                    add(f'(or {others} (< {E} (+ (- t1 t0) {x})))')
                    add(f'(or {others} (< {y("B",{partner})} (+ {x} {x})))')
        if mode&(1<<38) or mode&(1<<41):
            for (i,k),g in gains.items():
                j=act[i]
                if 'A' not in (j,k) or act.count(j)==1 or act.count(k)==0:continue
                b=k if j=='A' else j
                weaker=good(g) if j=='A' else bad(g)
                rivals=lambda t:{q for q,z in enumerate(act) if z==t and q!=i}
                x=d(b,{i},rivals(b))
                z=d('A',{i},rivals('A'))
                if mode&(1<<38):
                    add(f'(or (not {weaker}) (> {x} (+ {z} (- {p("A")} {p(b)}))))')
                if mode&(1<<41):
                    delta=f'(- {p("A")} {p(b)})'
                    add(f'(or (not {weaker}) (< {z} 0.0) (> {x} (+ {z} {delta} {delta})))')
        if mode&(1<<44):
            assert high and (bool(mode&(1<<21))!=bool(mode&(1<<22)))
            hi,lo=('B','C') if mode&(1<<21) else ('C','B')
            for (i,k),g in gains.items():
                j=act[i]
                if 'A' in (j,k):continue
                weaker=good(g) if j==hi else bad(g)
                rivals=lambda t:{q for q,z in enumerate(act) if z==t and q!=i}
                if not rivals(hi):
                    add(f'(not {weaker})')
                elif rivals(lo):
                    x=d(lo,{i},rivals(lo))
                    z=d(hi,{i},rivals(hi))
                    add(f'(or (not {weaker}) (> {x} (+ {z} (- {p(hi)} {p(lo)}))))')
        if mode&(1<<49):
            assert high and prune
            for (i,k),g in gains.items():
                j=act[i]
                people={q for q,b in enumerate(act) if b==k}
                for q,b in enumerate(act):
                    if i==q or b!=j or k not in menu[q]:continue
                    a=d(j,{i},{q})
                    c=d(k,{i},{q})
                    trigger=f'{bad(g)} {good(gains[q,k])}'
                    add(f'(or {trigger} (< {a} 0.0) (< {a} {c}))')
                    if mode&(1<<50):
                        l=y(k,people)
                        twice=f'(+ {a} {a})'
                        mean=f'(+ {y(k,{i})} {y(k,{q})})'
                        add(f'(or {trigger} (> {c} 0.0) (< (+ {l} {l}) {mean}) (< {twice} {c}))')
                        add(f'(or {trigger} (< {c} 0.0) (> (+ {l} {l}) {mean}) (< {twice} {c}))')
        if mode&(1<<35):
            for (i,k),g in gains.items():
                j=act[i]
                if act.count(j)!=2 or 'A' not in (j,k):continue
                q=next(q for q,r in enumerate(act) if r==j and q!=i)
                u=d(j,{i},{q})
                v=d(k,{i},{q})
                same=f'(> {u} 0.0)' if j=='A' else f'(< {u} 0.0)'
                add(f'(or {bad(g)} {good(gains[q,k])} (not {same}) (> {v} (+ {u} {u})))')
        if mode&(1<<36):
            for (i,k),g in gains.items():
                j=act[i]
                if act.count(j)!=1 or not act.count(k):continue
                if j=='A':
                    add(bad(g))
                elif j=='B' or (j=='C' and high):
                    target={q for q,b in enumerate(act) if b==k}
                    add(f'(or {bad(g)} (> {y(k,{i})} {y(k,target)}))')
        if inverse and not pure_inverse:
            for (i,k),g in gains.items():
                if act[i]>=k:continue
                v=f'(< {cost(i,k)} {cost(i,act[i])})'
                add(f'(or (not {g}) {v})')
                add(f'(or {g} (not {v}))')
        if split:
            if act[0]=='A' and mode&(1<<20):
                assert case in (3,4)
                other=anywin(g for (i,k),g in gains.items() if i!=0)
                if act.count('A')!=2 or len(set(act))!=3:
                    add(other)
                elif mode&(1<<23):
                    partner=act.index('A',1)
                    if partner!=1:add(f'(or {other} (> {y("A",{partner})} {y("A",{1})}))')
            if mode&(1<<24) and act[0]=='A' and act.count('A')==2:
                for k in 'BC':
                    foes={q for q,b in enumerate(act) if b==k}
                    if foes:add(f'(or {bad(gains[0,k])} (< {y(k,foes)} 0.0))')
            if act==tuple(initial):
                add(good(gains[0,'B']))
                if mode&(1<<33):add(good(gains[0,'C']))
                if mode&(1<<34):add(bad(gains[0,'C']))
                for (i,k),g in gains.items():
                    if i!=0:add(bad(g))
                add(f'(> {earn(0,"B")} {earn(0,"C")})')
            for i in (1,2):
                if not case and act[0]=='B' and act[i]=='A':
                    add(bad(gains[i,'B']))
        if mode&512 or mode&32768:
            for u,v in combinations([a for a in gains if menu[a[0]]=='ABC'],2):
                if u[0]==v[0]:continue
                if mode&32768 and u[1]!=v[1]:continue
                if partial_high and u[1]==v[1]==absent:continue
                stable=[bad(g) for c,g in gains.items() if c!=u and c!=v]
                doubles.setdefault((u,v),[]).append('(and '+' '.join(stable)+' '+anywin([gains[u],gains[v]])+')')
        if mode&(1<<29):
            for u,v,w in combinations([a for a in gains if menu[a[0]]=='ABC'],3):
                if len({u[0],v[0],w[0]})!=3 or len({u[1],v[1],w[1]})!=2:continue
                stable=[bad(g) for c,g in gains.items() if c not in (u,v,w)]
                triples.setdefault((u,v,w),[]).append('(and '+' '.join(stable)+' '+anywin([gains[u],gains[v],gains[w]])+')')
        if mode&256:
            for (i,k),g in gains.items():
                if act[i]<k: arrows[(i,k,act)]=good(g)
        for h,m in enumerate(menu):
            if m=='ABC' and not split:
                for k in m:
                    if k==act[h]:continue
                    stable=[bad(g) for c,g in gains.items() if c!=(h,k)]
                    dropped.setdefault((h,k),[]).append('(and '+' '.join(stable)+f' {good(gains[h,k])})')
            stable=[bad(g) for (i,k),g in gains.items() if i!=h]
            win=anywin(g for (i,k),g in gains.items() if i==h)
            fixed.setdefault((h,act[h]),[]).append('(and '+' '.join(stable)+f' {win})')
    if mode&256:
        for (i,k,act),g in arrows.items():
            j=act[i]
            for h,m in enumerate(menu):
                if i==h or act[h]==j:continue
                for new in m:
                    if new==act[h] or (act[h]!=k and new!=j):continue
                    nxt=act[:h]+(new,)+act[h+1:]
                    if (i,k,nxt) in arrows:add(f'(or (not {g}) {arrows[i,k,nxt]})')
            if menu[i]=='ABC' and j=='A' and k=='B':
                nxt=act[:i]+('B',)+act[i+1:]
                h=arrows[i,'C',act]
                if (i,'C',nxt) not in arrows:continue
                t=arrows[i,'C',nxt]
                add(f'(or (not {g}) (not {t}) {h})')
                add(f'(or {g} {t} (not {h}))')
    for spec,alternatives in nearby.items():
        prefix=spec[-1]+' ' if spec[-1] else ''
        add('(or '+prefix+' '.join(alternatives)+')')
    for alternatives in [*dropped.values(),*fixed.values(),*doubles.values(),*triples.values()]:
        add('(or '+' '.join(alternatives)+')')
    return '\n'.join(['(set-logic QF_LRA)',*(f'(declare-const {n} Real)' for n in sorted(names)),*rules,'(check-sat)'])+'\n'

def run(menu,mode,generate=False):
    if not __debug__: raise RuntimeError('Assertions required')
    assert set(menu)<={'ABC','AB','AC','BC'} and len(menu)==5
    trace=here/('five'+str(mode)+'_'+'_'.join(menu)+'.trace.gz')
    with tempfile.TemporaryDirectory(dir=here) as folder:
        folder=pathlib.Path(folder)
        source=folder/'input.smt2'
        source.write_text(formula(menu,mode))
        print(menu,source.read_text().count('(assert '),'assertions',flush=True)
        if generate:
            raw=folder/'trace.smt2'
            command=['z3','-in','-T:480','memory_max_size=820','sat.euf=true','solver.proof.log='+str(raw)]
            res=subprocess.run(command,input=source.read_text(),capture_output=True,text=True)
            print(res.stdout[:300],res.stderr[:300],flush=True)
            if res.returncode or res.stdout.strip()!='unsat':raise ValueError('no certificate')
            trace.write_bytes(gzip.compress(raw.read_bytes(),compresslevel=5,mtime=0))
            print('size',raw.stat().st_size,trace.stat().st_size,flush=True)
        subprocess.run([sys.executable,'-B',str(rank/'proof-replay.py'),'--source',str(source),'--trace',str(trace)],check=True)

if __name__=='__main__':
    if sys.argv[1] in ('check','generate'):
        for item in sys.argv[2:]:
            mode,*menu=item.split('_')
            run(menu,int(mode),sys.argv[1]=='generate')
        sys.exit()
    mode=int(sys.argv[1])
    samples=sys.argv[2:]
    for key in samples:
        menu=key.split('_')
        assert len(menu)==5 and menu[0]=='ABC'
        data=formula(menu,mode)
        print(key,mode,data.count('(assert '),flush=True)
        res=subprocess.run(['z3','-in','-T:150','memory_max_size=820','sat.euf=true','-st'],input=data,capture_output=True,text=True)
        print(res.stdout,res.stderr[:300],flush=True)
