"""Verify the forward word formulas by interval arithmetic on all endpoint orderings.
Uses no Lean code, search heuristics, optimization packages, or subset enumeration.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

W = -1  # A cell whose value is either 2 or 4.


@dataclass(frozen=True)
class Run:
    value: int
    lo: int
    hi: int
    block: int
    index: int


def runs(block, start, pairs):
    out = []
    for j, (value, width) in enumerate(pairs):
        out.append(Run(value, start, start+width, block, j))
        start += width
    return out


def tables(d, e):
    a, b, u = 2*d+e, 3*d+e, d-e
    p, start = 3*b, 3*b+a
    g_spec = [(0,a),(1,a),(2,d),(0,d),(2,e),(3,d),(1,d),(3,e),(W,u)]
    i_spec = [(0,a),(2,a),(1,a),(4,d),(2,d),(0,d),(3,e),(1,d),(3,d)]
    h_spec = [(2,d),(0,a),(1,d+e),(2,2*d),(0,d),(3,e),(1,2*d)]
    g = [r for q in range(3) for r in runs(q, q*p, g_spec)]
    h = runs(-1, 0, i_spec) + [r for q in range(2) for r in runs(q, start+q*p, h_spec)]
    return g, h


def endpoints(d, e):
    a, b = 2*d+e, 3*d+e
    g, h = tables(d, e)
    return [0, 3*(3*b), a] + [x+s for r in g+h for x in (r.lo,r.hi)
                               for s in (0,a,b,2*b)]


def representatives():
    # At d=1 all endpoints are affine functions of t=e/d.
    functions = sorted(set(zip(endpoints(1,0), endpoints(1,1))))
    cuts = {Fraction(0),Fraction(1)}
    for (x0,x1),(y0,y1) in combinations(functions,2):
        delta = (x1-x0)-(y1-y0)
        if delta:
            t = Fraction(y0-x0,delta)
            if 0<t<1:
                cuts.add(t)
    cuts = sorted(cuts)
    inside = [Fraction(x.numerator+y.numerator,x.denominator+y.denominator)
              for x,y in zip(cuts,cuts[1:])]
    rays = sorted(cuts+inside)
    return len(functions),len(cuts),[(t.denominator,t.numerator) for t in rays]


def overlaps(I, J):
    return max(I[0],J[0]) < min(I[1],J[1])


def covered(I, pieces):
    cursor = I[0]
    for lo,hi in sorted(pieces):
        if lo <= cursor:
            cursor = max(cursor,hi)
    return cursor >= I[1]


def verify(d, e):
    a, b = 2*d+e, 3*d+e
    horizon = 9*b
    G,H = tables(d,e)
    G = [r for r in G if r.lo<r.hi]
    H = [r for r in H if r.lo<r.hi]
    for ordinary,target,source in [(True,G,G),(False,H,H)]:
        for t in target:
            I = (t.lo,min(t.hi,horizon))
            if I[0] >= I[1]:
                continue
            guaranteed = (0,1,3) if t.value==W else range(t.value)
            for k in guaranteed:
                pieces = [(s+r.lo,s+r.hi) for r in source if r.value==k
                          for s in (a,b,2*b)]
                if not ordinary:
                    pieces += [(max(a,r.lo),r.hi) for r in G if r.value==k
                               and max(a,r.lo)<r.hi]
                assert covered(I,pieces), (d,e,t,"missing forced lower option",k)

            for r in source:
                touches = overlaps(I,(r.lo+a,r.hi+b)) or overlaps(I,(r.lo+2*b,r.hi+2*b))
                if not touches:
                    continue
                source_values = (2,4) if r.value==W else (r.value,)
                if t.value==W:
                    assert 4 not in source_values
                    if 2 in source_values:
                        assert r.block==t.block and r.index==4 and r.value==2
                else:
                    assert t.value not in source_values, (d,e,t,r)
            if not ordinary:
                for r in G:
                    if overlaps(I,(max(a,r.lo),r.hi)):
                        assert t.value not in ((2,4) if r.value==W else (r.value,)), (d,e,t,r)


if __name__=="__main__":
    functions, boundaries, rays = representatives()
    for d,e in rays:
        verify(d,e)
    print(f"Distinct affine endpoint functions: {functions}")
    print(f"Boundary ratios (including 0 and 1): {boundaries}")
    print(f"Open cells: {boundaries-1}")
    print(f"Exact boundary and interior representatives checked: {len(rays)}")
    print(f"Largest denominator among representatives: {max(d for d,e in rays)}")

