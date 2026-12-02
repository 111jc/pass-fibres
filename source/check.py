"""Independent finite tests. Python 3.10+; only the standard library is used."""
from itertools import combinations
import json


def powerset(seq):
    seq = tuple(seq)
    for size in range(len(seq) + 1):
        yield from combinations(seq, size)


def mex(values):
    value = 0
    while value in values:
        value += 1
    return value


def literal(moves, stop, expected_pass=None):
    """Traverse the actual two-layer game graph. Stop early on a pass-word mismatch."""
    plain, shared = [], []
    for n in range(stop):
        lower_g, lower_h = set(), set()
        for s in moves:
            if s > n:   # callers supply increasing positive moves
                break
            lower_g.add(plain[n - s])
            lower_h.add(shared[n - s])
        g = mex(lower_g)
        if lower_g:
            lower_h.add(g)
        h = mex(lower_h)
        if expected_pass is not None and h != expected_pass[n]:
            return None
        plain.append(g)
        shared.append(h)
    return plain, shared


def expected_words(d, e, extra):
    a = 2*d + e
    fixed = [0]*a + [1]*a + [2]*d + [0]*d + [2]*e + [3]*d + [1]*d + [3]*e
    extra = set(extra)
    code = [4 if extra.intersection(range(a+j+1, a+j+e+1)) else 2 for j in range(d-e)]
    pre = [0]*a + [2]*a + [1]*a + [4]*d + [2]*d + [0]*d + [3]*e + [1]*d + [3]*d
    tail = [2]*d + [0]*a + [1]*(d+e) + [2]*(2*d) + [0]*d + [3]*e + [1]*(2*d)
    return fixed + code, pre, tail


def validate_families():
    cases = heaps = params = 0
    for d in range(1, 11):
        for e in range(d+1):
            params += 1
            a, b = 2*d+e, 3*d+e
            found = set()
            for extra in powerset(range(a+1, b)):
                moves = tuple(sorted((a, b, 2*b) + extra))
                period, pre, tail = expected_words(d, e, extra)
                assert len(period) == len(tail) == 3*b
                assert len(pre) == 3*b + a
                stop = len(pre) + 3*len(tail) + max(moves)
                g, h = literal(moves, stop)
                assert g == (period * (1+stop//len(period)))[:stop], (moves, "ordinary")
                assert h == (pre + tail*(1+stop//len(tail)))[:stop], (moves, "pass")
                if e == 1:
                    found.add(tuple(g[:3*b]))
                cases += 1
                heaps += stop
            if e == 1:
                assert len(found) == 2**(d-1)
    return {"parameter_pairs": params, "family_rules": cases, "heap_pairs": heaps}


def invert_without_anchors(d, e):
    a, b = 2*d+e, 3*d+e
    stop = 5*3*b
    target = literal((a,b,2*b), stop)[1]
    found = []
    for moves in powerset(range(1,2*b+1)):
        if literal(moves, stop, target) is not None:
            found.append(moves)
    expected = {tuple(sorted((a,b,2*b)+extra)) for extra in powerset(range(a+1,b))}
    assert set(found) == expected
    return {"d": d, "e": e, "examined": 2**(2*b), "heap_prefix_length": stop,
            "matching_rules": found}


def eight_rule_table():
    rows = []
    for extra in powerset((10,11,12)):
        moves = tuple(sorted((9,13,26)+extra))
        g, h = literal(moves, 39)
        rows.append({"extra": extra,"ordinary_at_36_37_38":g[36:39],
                     "pass_at_36_37_38":h[36:39]})
    return rows


if __name__ == "__main__":
    report = {"forward": validate_families(),
              "unrestricted_bounded_inverse": [invert_without_anchors(2,1), invert_without_anchors(3,1)],
              "example": eight_rule_table()}
    print(json.dumps(report, ensure_ascii=False, indent=2))

