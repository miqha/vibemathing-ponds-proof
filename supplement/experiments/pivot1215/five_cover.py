"""Independent enumeration of the menu and joint response orbits in all_five.py --list."""
import itertools as it
import sys
from pathlib import Path
from collections import Counter

def ensure(b):
    if not b: raise ValueError('Coverage mismatch')

def check_menu(phase,n,m):
    def kind(menus):
        return (menus.count('ABC'),*sorted(menus.count(x) for x in ('AB','AC','BC')))
    target={kind(list(menus)) for menus in it.product(('AB','AC','BC','ABC'),repeat=n)
            if 1<=menus.count('ABC')<=m}
    actual=[kind(t.removesuffix('.trace.gz').split('_')[-n:]) for t in groups[phase]]
    ensure(Counter(actual)==Counter(list(target)))
    print(phase,'menu orbits',len(target))

def canonical(p,q):
    # 0 fixed, 1 the initial partner. Only relative numbering of 2,3,4 is arbitrary.
    a,b=zip(*sorted(zip(p[2:],q[2:])))
    return p[:2]+''.join(a), q[:2]+''.join(b)

def check_pairs(phase):
    raw=0
    target=set()
    for sequence in it.product('ABC',repeat=7):
        p='AA'+''.join(sequence[:3])
        q=('A' if phase=='dualtarget' else 'B')+''.join(sequence[3:])
        if len(set(p))!=3 or p.count('A')!=2 or len(set(q))!=3:continue
        incoming={(a,b) for a,b in zip(p[1:],q[1:]) if a!=b}
        if phase=='duel':
            if q.count('B')<2 or q[1]=='B': continue
            if q[1]=='A' and not {('C','B'),('B','C')}<=incoming:continue
        if phase=='dualtarget':
            if q.count('A')!=2 or not any(b=='B' for a,b in incoming):continue
            if q[1]=='A' and ('B','C') not in incoming:continue
        if phase=='combined':
            if q[1]=='B':
                if q.count('A')<2:continue
            elif not any(a=='C' for a,b in incoming):continue
        target.add(canonical(p,q))
        raw+=1
    actual=[]
    for f in groups[phase]:
        head,tail=f.removeprefix('rev_').removesuffix('.trace.gz').split('_',1)
        p={'lazy3':'AABBC','lazy4':'AABCC'}[head]
        if tail.endswith('HI'):
            ensure(phase=='duel')
            actual.append((p,'isolated'))
        else:
            actual.append((p,tail.split('_')[-1]))
    if phase=='duel':target.update({(p,'isolated') for p in ('AABBC','AABCC')})
    ensure(Counter(actual)==Counter(list(target)))
    print(phase,'ordered pairs',raw,'certificates (including two separate isolated branches for duel)',len(target),Counter(p for p,q in actual))

if __name__=='__main__':
    data=Path(sys.argv[1]).read_text().splitlines()
    groups={}
    for line in data:
        if '.trace.gz ' in line:
            phase,name,*rest=line.split()
            groups.setdefault(phase,[]).append(name)
    ensure(len({name for names in groups.values() for name in names})==sum(map(len,groups.values()))==103)
    ensure(groups['three']==['three_direct.trace.gz'])
    check_menu('four',4,4)
    check_menu('five',5,3)
    ensure({(int(f.split('_')[0][4:])>>17)&7 for f in groups['full']}=={1,2,5})
    ensure({f.split('_')[0] for f in groups['remaining']}=={'lazy3','lazy4'})
    for phase in ('duel','dualtarget','combined'):check_pairs(phase)
    print('PASS 103 identifiers')
