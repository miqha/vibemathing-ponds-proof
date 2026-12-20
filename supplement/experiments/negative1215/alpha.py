"""Rename real variables simultaneously in the source and proof to reorder elimination."""
import re, hashlib
import combined

real=r'\b(?:t[0-9]+|x_[0-9]+_[0-9]+_[0-9]+)\b'

def rename(formula,mode):
    ordered=sorted(set(re.findall(real,formula)))
    assert len(ordered)==formula.count('(declare-const ')
    names=sorted(ordered,reverse=True) if mode=='rev' else sorted(ordered,key=lambda x:hashlib.sha256((mode+x).encode()).hexdigest())
    mapping=dict(zip(ordered,names))
    assert set(mapping)==set(mapping.values())
    def change(text):
        return re.sub(real,lambda m:mapping[m[0]],text)
    return change

def original(key):
    assert key[1:4]=='com'
    return f'lazy{key[0]}_{key[1:]}.trace.gz',combined.make(int(key[0]),key[1:])

def alpha(key,mode):
    name,formula=original(key)
    return mode+'_'+name,rename(formula,mode)(formula)
