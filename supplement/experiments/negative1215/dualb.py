"""Structural filters on a second answer with player 0 stationed at B."""
from dualtarget import pins

def allowed(idx,pin):
    old={3:'AABBC',4:'AABCC'}[idx]
    if pin[1]=='B' and pin.count('A')<2:return False
    if pin[1]!='B' and all(pin[i]=='C' for i in range(5) if old[i]=='C'):return False
    return True

if __name__=='__main__':
    for idx in (3,4):
        accepted=[q for q in pins(idx,'B') if allowed(idx,q)]
        print(idx,len(accepted),accepted)
