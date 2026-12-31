"""Upper certificates for CYCLIC strategies at gamma=1/5, standard library only.

Run python certificate.py to recompute both bounds. Add --save to write the
report beside this script. Neither the optimizer nor its output is an input.

Selected triple eigenvalues are A=3-B-V, B (constant mode), and V, with
A >= V by conjugation. The real link from the constant mode to the omitted
letter is U >= 0. The full Gram spectrum is A, V and the eigenvalues of
[[B,U],[U,1]]. The score S(B,V,U) before imposing the leakage constraint
is concave: the optimal binary biases are root fidelities of affine Gram
matrices and the minimum exclusion loss for fixed labels is convex. It is
even in U. The supporting planes used below are at positive definite centers.

For mean leakage we bound S - price*(q-e) on each pure cyclic component,
where q is its minimum mean cost. Thus any mixture with average q <= e
obeys the same upper bound, also with varying omitted labels. For caps we
bound each cyclic component satisfying the separate population constraints.
No reduction of arbitrary strategies to cyclic ones is assumed or proved.
"""
import argparse
from itertools import product
import json
from math import isqrt
from pathlib import Path


# Every endpoint is an integer in units of 10^(-34). Python integers have
# arbitrary precision. Rounding is outward, including for negative numbers.
PLACES = 34
SCALE = 10**PLACES


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


class I:
    """Closed interval with scaled integer endpoints."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi, "bad endpoints")
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        y = as_interval(other)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if type(other) is int:
            a, b = self.lo*other, self.hi*other
            return I(min(a, b), max(a, b))
        z = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return I(min(z)//SCALE, -((-max(z))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = as_interval(other)
        require(y.lo > 0, "division requires a strictly positive denominator")
        return self * I(SCALE**2//y.hi, -((-SCALE**2)//y.lo))

    def __rtruediv__(self, other):
        return as_interval(other) / self

    def positive_part(self):
        return I(max(0, self.lo), max(0, self.hi))


def exact(n, d=1):
    z, r = divmod(n*SCALE, d)
    require(r == 0, "input is not exactly representable")
    return I(z, z)


def as_interval(x):
    if isinstance(x, I):
        return x
    return exact(x)


def sqrt(x):
    x = as_interval(x)
    require(x.lo >= 0, "square root of negative interval")
    a, b = isqrt(x.lo*SCALE), isqrt(x.hi*SCALE)
    return I(a, b + (b*b < x.hi*SCALE))


def decimal(n):
    """Exact decimal rendering of a scaled integer."""
    a, b = divmod(abs(n), SCALE)
    s = f"{a}.{b:0{PLACES}d}".rstrip("0").rstrip(".")
    return ("-" if n < 0 else "") + s


MEAN = exact(27489, 10**7)
CAP = exact(27809, 10**7)
PRICE = exact(1413396, 10**6)
TARGET = exact(78867510, 10**8)
R0 = (1+1/sqrt(3))/2
STAR = (2-sqrt(3))/4
E = exact(268, 1000)  # strictly larger than 4*STAR
BMIN, BMAX = exact(33, 100), exact(24, 10)


def outside(cap, e):
    """Handle large costs and unbalanced Fourier weights without subdivision."""
    require(TARGET.hi < R0.lo and (4*STAR).hi < E.lo, "threshold comparison")
    slope = 2/sqrt(3)  # R'(0), a global upper tangent to R
    if cap:
        require(e.hi < STAR.lo, "separate caps imply q <= e < e_*")
        base = R0+slope*e
        large = None
    else:
        require(PRICE.lo > slope.hi, "price must exceed R'(0)")
        base = R0+PRICE*e
        large = (base+(slope-PRICE)*STAR).hi
        require(large < TARGET.lo, "large-q region not covered")

    # With 4q <= 4*STAR < E < 1 and A >= V, one has V <= 4q:
    # otherwise A,V and the larger block eigenvalue all exceed 4q.
    # If B < BMIN or B > BMAX, then max(A,B) >= 2.4, so the two
    # other square roots sum to at most sqrt(2*(3-2.4)).
    require((3-BMIN-E).lo >= BMAX.hi, "outer mode bound")
    f = sqrt(BMAX)-sqrt(2*(3-BMAX))
    require(f.lo > 0, "outer loss must be positive")
    outer = (base-f*f/15).hi
    require(outer < TARGET.lo, "outer B region not covered")
    # In the retained range V is the smallest triple mode, even on the
    # enlarged mean boxes. For feasible mean tuples the other small
    # eigenvalue is necessarily the lower block eigenvalue h.
    require(E.hi < min(BMIN.lo, (3-BMAX-E).lo), "mode ordering")
    if cap:
        # V <= 3e by considering the triple alone. Write t = 3e-V.
        # For 0 < w <= 3 give the omitted state weight w. The sum of
        # the two smallest weighted eigenvalues is at most (3+w)e.
        # As A and the larger block eigenvalue exceed this, the smaller
        # block eigenvalue is <= t+we. Use w=sqrt((B-t)t/(e(1-e))) <= 3
        # (take w -> 0 if t=0). The block determinant after subtracting
        # t+we gives U >= sqrt((1-e)(B-t)) - sqrt(e*t).
        require((6*e).hi < min(BMIN.lo, (3-BMAX-E).lo), "weighted ordering")
        require((3*BMAX).hi < (9*(1-e)).lo, "weight bound")
        require(((1-e)*(BMIN-3*e)-3*e*e).lo > 0, "positive link bound")
    return outer, large


def binary_root(c, det, k):
    """Enclose T = c + sqrt(4*det+k^2/T) at an interior center.

    The residual T-c-sqrt(...) is strictly increasing on T>0. The root
    increases with each parameter c, det, k^2. Bisect on the scaled integer
    lattice using the exact sign of the cleared cubic for T >= max(0,c).
    """
    k2 = k*k
    require(det.lo > 0 and k2.lo >= 0, "center must have positive determinant")

    def bracket(C, D, K2):
        def above(t):
            return t*(t-C)**2 > 4*D*t*SCALE + K2*SCALE**2
        lo, hi = max(0, C), 8*SCALE
        require(lo < hi and not above(lo) and above(hi), "failed to bracket root")
        while hi-lo > 1:
            m = (lo+hi)//2
            if above(m):
                hi = m
            else:
                lo = m
        return lo, hi

    return I(bracket(c.lo, det.lo, k2.lo)[0], bracket(c.hi, det.hi, k2.hi)[1])


def tangent(B, V, U):
    """Score and ambient supporting gradient at the center, all enclosed."""
    A = 3-B-V
    require(min(A.lo, B.lo, V.lo, U.lo, (B-U*U).lo) > 0, "singular center")
    x, y2, r2 = (B-1)/2, (A-V)*(A-V)/12, U*U/3
    c = 2-x*x-y2-r2
    k = 2*(x*x+y2-r2)+2*x*(r2-x*x+3*y2)
    det = A*V*(B-U*U)
    T = binary_root(c, det, k)
    d = T-c
    factor = 1/(8*sqrt(T)*(1+k*k/(2*d*T*T)))
    a, b, v = sqrt(A), sqrt(B), sqrt(V)
    # The squared positive parts are differentiable across either boundary.
    f = (a-b-v).positive_part()
    g = (b-a-v).positive_part()
    score = exact(1, 2)+sqrt(T)/4-(f*f+g*g)/15

    def derivative(db, dv, du):
        da, dx = -db-dv, exact(db, 2)
        dy2, dr2 = (A-V)*(da-dv)/6, 2*U*du/3
        dc = -2*x*dx-dy2-dr2
        dk = (2*(2*x*dx+dy2-dr2)+2*dx*(r2-x*x+3*y2)
              +2*x*(dr2-2*x*dx+3*dy2))
        ddet = (da*V+A*dv)*(B-U*U)+A*V*(db-2*U*du)
        # Differentiate the unsquared equation for T.
        binary = factor*(dc+(2*ddet+k*dk/T)/d)
        return binary-((f-g)*(da/a-db/b)-(f+g)*dv/v)/15

    return score, derivative(1, 0, 0), derivative(0, 1, 0), derivative(0, 0, 1)


def box_bound(cap, e, edges, center):
    """Return the largest outward-rounded corner value of a convex majorant."""
    B, V = center[:2]
    if cap:
        U = sqrt((1-e)*(B+V-3*e))-sqrt(e*(3*e-V))
    else:
        h = center[2]
        U = sqrt((1-h)*(B-h))
    score, gb, gv, gu = tangent(B, V, U)
    require(gu.hi < 0, "link slope must be negative")
    offset = score-gb*B-gv*V-gu*U
    if cap:
        # Replace the convex function -sqrt(e(3e-v)) by its tangent from
        # below. After multiplication by gu<0 the result is an upper bound,
        # convex in b,v because the remaining square root is concave.
        linear = sqrt(e/(3*e-V))/2
        const = sqrt(e*(3*e-V))
        def value(b, v):
            link = sqrt((1-e)*(b+v-3*e))-const+linear*(v-V)
            return (offset+gb*b+gv*v+gu*link).hi
    else:
        # The geometric mean sqrt((1-h)(b-h)) is concave in b,h.
        # Here 4q = v+h. The upper bound includes the price before averaging.
        def value(b, v, h):
            link = sqrt((1-h)*(b-h))
            return (offset+gb*b+gv*v+gu*link+PRICE*(e-(v+h)/4)).hi
    return max(value(*point) for point in product(*edges))


def certify(cap):
    e = CAP if cap else MEAN
    outer, large = outside(cap, e)
    zero = exact(0)
    edges = ((BMIN, BMAX), (zero, 3*e)) if cap else ((BMIN, BMAX), (zero, E), (zero, E))
    stack = [(edges, 0)]
    checked = discarded = leaves = deepest = 0
    worst = None
    while stack:
        edges, depth = stack.pop()
        if not cap and (edges[1][0]+edges[2][0]).lo > E.hi:
            # This subbox is strictly outside V+h <= 4*STAR < E.
            discarded += 1
            continue
        center = tuple((l+r)/2 for l, r in edges)
        require(all(x.lo == x.hi for x in center), "inexact dyadic midpoint")
        checked += 1
        deepest = max(deepest, depth)
        upper = box_bound(cap, e, edges, center)
        if upper < TARGET.lo:
            worst = upper if worst is None else max(worst, upper)
            leaves += 1
            continue
        require(depth < 24 and checked < 100000, "unresolved box")
        halves = [((l, m), (m, r)) for (l, r), m in zip(edges, center)]
        stack.extend((child, depth+1) for child in product(*halves))
    require(worst is not None, "empty cover")
    branching = 2**len(edges)
    require(checked+discarded == 1+branching*(checked-leaves), "incomplete tree")
    upper = max(x for x in (worst, outer, large) if x is not None)
    require(upper < TARGET.lo < R0.lo, "certificate failed")
    return {"budget": decimal(e.lo), "price": None if cap else decimal(PRICE.lo),
            "boxes_evaluated": checked, "terminal_upper_bounds": leaves,
            "boxes_outside_domain": discarded, "max_depth_root_zero": deepest,
            "outer_B_upper": decimal(outer),
            "large_q_upper": None if cap else decimal(large),
            "covered_boxes_upper": decimal(worst), "score_upper": decimal(upper),
            "margin_lower": decimal(R0.lo-upper)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true", help="regenerate certificate.json")
    args = parser.parse_args()
    result = {"scope": "Cyclic components only, including mixtures subject to each budget rule",
              "gamma": "1/5", "fixed_point_places": PLACES,
              "R0_lower": decimal(R0.lo), "strict_target": decimal(TARGET.lo),
              "mean": certify(False), "cap": certify(True)}
    report = json.dumps(result, indent=2)
    if args.save:
        Path(__file__).with_suffix(".json").write_text(report+"\n", encoding="utf-8")
    print(report)


if __name__ == "__main__":
    main()
