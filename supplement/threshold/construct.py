"""Build the positive integer instance in Section 6.1 for any n >= 5 and m >= 4."""
from fractions import Fraction
import argparse
import json

def construct(n, m):
    if n < 5 or m < 4:
        raise ValueError("Expected n >= 5 players and m >= 4 resources.")
    rewards = [1000,1200,809,1020]
    rows = [[40000,1,100000,1], [1,11000,1000,1], [1,60000,1,300000],
            [9000,1,1,1000], [10000,10000,1,1]]
    R = max(rewards)
    Q = max(map(sum,zip(*rows)))
    assert (R,Q) == (1200,301003)
    k = n-5
    # Multiply all four columns by 2 R k Q^2 to clear the new denominator.
    if k:
        scale = 2*R*k*Q**2
        rows = [[w*scale for w in row] for row in rows] + [[1]*4 for _ in range(k)]
    if m>4:
        d = Fraction(rewards[0]*min(row[0] for row in rows),sum(row[0] for row in rows))
        extra = d/2
        rewards = [v*extra.denominator for v in rewards] + [extra.numerator]*(m-4)
        for row in rows:
            row.extend([1]*(m-4))
    return {"players":n,"resources":m,"rewards":rewards,"weights":rows}

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int,help="number of players")
    parser.add_argument("m",type=int,help="number of resources")
    args=parser.parse_args()
    print(json.dumps(construct(args.n,args.m),indent=2))
