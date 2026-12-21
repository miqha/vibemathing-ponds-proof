"""Collect branch decisions from check.py. The independent replay trusts none."""
import collections
import importlib.util
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run Python without -O or -OO.")
source=Path(__file__).with_name('check.py')
out=Path(sys.argv[1])
out.mkdir(parents=True,exist_ok=True)
spec=importlib.util.spec_from_file_location('checked',source)
c=importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
trace=[]

class Counting(collections.Counter):
    def __setitem__(self,k,v):
        trace.append(k)
        super().__setitem__(k,v)

ordinary=c.extend
def traced(lo,hi,stack):
    [(a,b)]=stack
    trace.append([a,b])
    return ordinary(lo,hi,stack)

lo,hi=c.extend([0]*c.n,[0]*c.n,c.start.copy())
assert lo is not None
c.count=Counting()
c.extend=traced
c.visit(lo,hi,c.profiles)
print('Trace length',len(trace),'counters',dict(c.count),flush=True)
(out/'trace.json').write_text(json.dumps(trace,separators=(',',':'))+'\n')
# Save finite object definitions separately for checking by the independent reader.
obj=dict(P=[[j,i,S,v] for (j,i,S),v in c.P.items()], n=c.n,
         start=c.start, rules=[[a,b,sorted(q)] for (a,b),q in c.rules.items()],
         profiles=c.profiles,identities=c.identities,ratios=c.ratios)
(out/'objects.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
