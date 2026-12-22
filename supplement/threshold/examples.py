"""Recompute exact deviation margins and the uniform interval certificate."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run Python without -O or -OO.")

N, J = range(5), range(4)
players, sites = "xyzvh", "ABCD"
base = Path(__file__).with_name("witnesses")
if sys.argv[1:] == ["--write"]:
    base.mkdir(exist_ok=True)
elif sys.argv[1:]:
    raise SystemExit("Optional argument --write regenerates witness tables.")

def family(t, scale=200):
    # Multiplying all weights by scale gives t = scale * e.
    q = scale
    return ((40*q,t,100*q,t), (t,11*q,q,t), (t,60*q,t,300*q),
            (9*q,t,t,q), (10*q,10*q,t,t))

rewards = (1000,1200,809,1020)
games = [
    ("main", (4,5,3,4), ((10,1,200,1), (1,8,9,1), (1,30,1,300),
                          (3,1,1,3), (4,7,1,1)), Fraction(25,1919), "CBBDA"),
    ("square", rewards, family(1,1000), Fraction(100,101), "ACBDA"),
    ("I", (47,58,35,43), ((15,1,76,1), (1,10,7,1), (1,26,1,76),
                           (5,1,1,2), (7,9,1,1)), Fraction(5,1826), "ACBDA"),
    ("II", (63,80,47,60), ((33,1,99,1), (1,18,10,1), (1,49,1,99),
                            (11,1,1,2), (16,16,1,1)), Fraction(1,4), "CBDAB"),
]

def profiles():
    return product(J, repeat=5)

def word(s):
    return "".join(sites[j] for j in s)

def compare_csv(name, records):
    output = base/(name+".csv")
    data = ("\n".join(records)+"\n").encode("ascii")
    if sys.argv[1:]:
        output.write_bytes(data)
    if output.read_bytes()!=data:
        raise ValueError(f"{output.name} differs from the exact enumeration")

def table(name, r, w, expected, argmin):
    assert len(w)==5 and all(len(row)==4 for row in (r,*w))
    assert all(type(v) is int and v>0 for row in (r,*w) for v in row)
    def payoff(s, i):
        j = s[i]
        load = sum(w[h][j] for h in N if s[h]==j)
        return Fraction(r[j]*w[i][j],load)
    u = {s: [payoff(s,i) for i in N] for s in profiles()}
    records = ["profile,player,target,before,after,best_gain"]
    moves = ["profile,player,source,target,before,after,gain"]
    best = {}
    count = 0
    for s,now in u.items():
        gains = []
        for i,j in enumerate(s):
            for k in J:
                if k==j:
                    continue
                new = u[s[:i]+(k,)+s[i+1:]][i]
                gains.append((new-now[i],i,k,new))
                if name=="main":
                    moves.append(f"{word(s)},{players[i]},{sites[j]},{sites[k]},"
                                 f"{now[i]},{new},{new-now[i]}")
                count += 1
        g,i,k,new = max(gains)
        best[word(s)] = g
        records.append(f"{word(s)},{players[i]},{sites[k]},{now[i]},{new},{g}")
    assert len(best)==1024 and count==15360
    assert min(best.values())==expected>0
    assert [s for s,g in best.items() if g==expected]==[argmin]
    compare_csv(name, records)
    if name=="main":
        assert len(moves)==count+1
        compare_csv("main-all", moves)
    print(name, "profiles", len(best), "moves", count, "minimum", expected, "at", argmin)

def numerator(s,i,k,t):
    # P(t) is a polynomial even at t=0, where a payoff might be undefined.
    w, j = family(t), s[i]
    a = sum(w[h][j] for h in N if s[h]==j)
    b = w[i][k] + sum(w[h][k] for h in N if s[h]==k)
    return rewards[k]*w[i][k]*a - rewards[j]*w[i][j]*b

def interval():
    counts = []
    for s in profiles():
        good = 0
        for i,j in enumerate(s):
            for k in J:
                if j==k:
                    continue
                a,b,c = (numerator(s,i,k,t) for t in (0,1,2))
                # P(t) = a(1-t)^2 + (a+4b-c)t(1-t)/2 + b t^2.
                good += int(a>=0 and a+4*b>=c and b>0)
        counts.append(good)
    assert len(counts)==1024 and min(counts)>=1
    print("0 < e <= 1/200", "profiles",len(counts),"certified moves",sum(counts),
          "minimum per profile",min(counts))

if __name__=="__main__":
    for game in games:
        table(*game)
    interval()
