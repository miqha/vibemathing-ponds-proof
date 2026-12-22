"""Verify the main counterexample and both CSV files using integers only."""
import csv
from math import gcd
from pathlib import Path

PLAYERS, SITES = "xyzvh", "ABCD"
REWARDS = (4, 5, 3, 4)
WEIGHTS = ((10, 1, 200, 1), (1, 8, 9, 1), (1, 30, 1, 300),
           (3, 1, 1, 3), (4, 7, 1, 1))
DATA = Path(__file__).resolve().parent / "witnesses"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compare(a, b):
    # All denominators are positive. This is the numerator of a - b.
    return a[0] * b[1] - b[0] * a[1]


def display(pair):
    n, d = pair
    g = gcd(n, d)
    return str(n // g) if g == d else f"{n // g}/{d // g}"


def enumerate_moves():
    moves, best = set(), {}
    positive = ties = negative = 0
    minimum, where = None, []
    for code in range(4**5):
        # Five base-four digits, least significant digit first.
        s = [(code // 4**i) % 4 for i in range(5)]
        profile = "".join(SITES[a] for a in s)
        load = [0] * 4
        for i, a in enumerate(s):
            load[a] += WEIGHTS[i][a]
        peak, choices = None, set()
        for i, a in enumerate(s):
            before = (REWARDS[a] * WEIGHTS[i][a], load[a])
            for b in range(4):
                if b == a:
                    continue
                w = WEIGHTS[i][b]
                after = (REWARDS[b] * w, load[b] + w)
                gain = (compare(after, before), before[1] * after[1])
                positive += gain[0] > 0
                ties += gain[0] == 0
                negative += gain[0] < 0
                fields = (SITES[b], display(before), display(after), display(gain))
                moves.add((profile, PLAYERS[i], SITES[a], *fields))
                if peak is None or compare(gain, peak) > 0:
                    peak, choices = gain, set()
                if compare(gain, peak) == 0:
                    choices.add((PLAYERS[i], *fields))
        require(peak[0] > 0, f"Pure equilibrium at {profile}")
        best[profile] = choices
        if minimum is None or compare(peak, minimum) < 0:
            minimum, where = peak, []
        if compare(peak, minimum) == 0:
            where.append(profile)
    require(len(moves) == 15360 and len(best) == 1024, "Incomplete enumeration")
    require((positive, ties, negative) == (7501, 358, 7501), "Unexpected signs")
    require(display(minimum) == "25/1919" and where == ["CBBDA"], "Unexpected minimum")
    require(best["CBBDA"] == {("z", "D", "75/19", "400/101", "25/1919")},
            "Unexpected best move at CBBDA")
    print(f"main: {len(best)} profiles, {len(moves)} moves, 0 pure equilibria")
    print(f"gains: {positive} positive, {ties} zero, {negative} negative")
    print(f"minimum best gain {display(minimum)} only at {where[0]} (z: B -> D)")
    return moves, best


def rows(name, header):
    with (DATA / name).open(encoding="ascii", newline="") as stream:
        reader = csv.reader(stream, strict=True)
        require(next(reader, None) == header.split(","), f"{name}: wrong header")
        for row in reader:
            yield tuple(row)


def check():
    moves, best = enumerate_moves()
    for row in rows("main-all.csv", "profile,player,source,target,before,after,gain"):
        require(row in moves, f"main-all.csv: invalid or repeated row {row}")
        moves.remove(row)
    require(not moves, f"main-all.csv: {len(moves)} missing moves")
    for row in rows("main.csv", "profile,player,target,before,after,best_gain"):
        require(row and row[1:] in best.get(row[0], ()), f"main.csv: invalid or repeated row {row}")
        del best[row[0]]  # Any one maximizer is acceptable, exactly once per profile.
    require(not best, f"main.csv: {len(best)} missing profiles")
    print("PASS main-all.csv and main.csv")


if __name__ == "__main__":
    check()
