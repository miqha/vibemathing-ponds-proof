"""A best reply B at P, profitable at every A-response, and only C at Q.
The minimum partner is taken among A-responses with B best for player 0."""
import sys
import dualtarget, dualb, lazy

raw_make=lazy.make

def pins(idx):
    return [q for q in dualtarget.pins(idx,'B') if dualb.allowed(idx,q)]

def make(index,o):
    s,pin=o.split('_')
    assert index in (3,4) and s.startswith('com') and pin in pins(index)
    assert set(s[3:])<=set('Defdgw')
    def start(index,opts):
        assert opts.startswith('apmtuHN') and opts.count('N')==1
        modes=opts.replace('N','')
        for k in 'fd':
            if k in s:modes+=k
        assert 'D' not in modes or 'd' not in modes
        return raw_make(index,modes)
    original=lazy.make
    lazy.make=start
    try:return dualtarget.make(index,'tot'+s[3:]+'_'+pin)
    finally:lazy.make=original

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    lazy.make=make
    for k in sys.argv[2:]:
        idx=int(k[0])
        lazy.solve(idx,k[1:],sys.argv[1],sys.argv[1]=='check')
