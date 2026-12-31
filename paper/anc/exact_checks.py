"""Reproduce algebra in the mean-leakage paper using Python's standard library.

Run python exact_checks.py to print the report. The --save option also writes
exact_checks.json beside this script. No inputs, external packages or network
access are needed. All equalities use integers or fractions.Fraction.

We check polynomials by interpolation. If the degree in each variable is at
most n, equality on a full product of n+1 distinct points per variable suffices
by repeated univariate interpolation. The grids need not be physical states.
The checks concern identities and Taylor coefficients. The inequalities and
existence and global optimality arguments are in the paper.
"""
import argparse
from fractions import Fraction as F
from itertools import permutations, product
import json
from pathlib import Path


GRID = range(-2, 3)


def check(name, actual, expected, point=None):
    if actual != expected:
        raise ArithmeticError(f"{name} at {point}: got {actual}, expected {expected}")


def four_column():
    # Clear pq before evaluating the metric. Here x=t_i-q and r=R_i.
    # The two slack formulas leave a term linear in x before averaging.
    # All these polynomials have degree at most four in each variable.
    for point in product(GRID, repeat=5):
        q, a, b, x, r = point
        p, d, t = 1-q, 1-2*q, q+x
        A, H = q*a+p*b, q*a*a+p*b*b
        check("variance", H, A*A+p*q*(a-b)**2, point)
        metric = 2*q*(1-t)**2 + 2*p*t*t + 8*p*q*t*(1-t)
        check("pq times pure metric", metric,
              p*q*(2+8*p*q)+8*d*p*q*x+2*d*d*x*x, point)
        plus = A+2*a*b-(d+a-b)*x
        minus = A-2*a*b+(d-a+b)*x
        check("upper slack", plus,
              (p+a)*(2*(q+b)*r-t)+(q+b)*(2*(p+a)*(1-r)-(1-t)), point)
        check("lower slack", minus,
              (p-a)*(t-2*(q-b)*r)+(q-b)*(1-t-2*(p-a)*(1-r)), point)
        slope = 4*d*a*b-2*(a-b)*A+d*(a-b)**2
        check("slack product", plus*minus+(a-b)**2*t*(1-t)+4*a*a*b*b,
              H-d*d*x*x+slope*x, point)

    # B0 times d^2 has degree at most 5 in q before cancellation.
    for point in product(range(6), GRID, GRID):
        q, a, b = point
        p, d, m = 1-q, 1-2*q, a*a+b*b
        eigen = [F(v, 2) for v in (p+a, p-a, q+b, q-b)]
        trace2 = sum(v**2 for v in eigen)
        A0 = trace2-F(1, 4)
        B0 = sum(v**3 for v in eigen)-trace2/4
        check("second moment", 4*A0, d*d+2*m, point)
        check("third moment", 8*B0, d*d+(6*p-1)*a*a+(6*q-1)*b*b, point)
        bracket = (5-6*p)*a*a+(5-6*q)*b*b
        check("moment bound numerator", 16*A0**2-8*d*d*B0,
              d*d*bracket+4*m*m, point)
        diff = -a*a+F(19, 5)*b*b-m*F(1, 2)+3*(a-b)**2
        check("small-q square completion", 10*diff, 15*(a-2*b)**2+3*b*b, point)
        check("small-q remainder", d*d*m*F(1, 2)+4*m*m-(16*d*d+2*m)*m*F(1, 32),
              F(63, 16)*m*m, point)
        # For the three partitions, 16 tr(G^2) = 4+4 sum_j u_j.
        check("pair sum", 4*trace2-1, d*d+2*m, point)
        check("sum of three residuals", 12*p*q+(d*d+2*m)-(1+8*p*q), 2*m, point)
        for v, split, sign in zip(eigen, (a, a, b, b), (1, -1, -1, 1)):
            check("pair polynomial eigenvalue", 4*v*v-2*v+p*q,
                  split**2+sign*d*split, point)
    return {"slack_grid": 5**5, "spectral_grid": 6*5**2,
            "small_q_remainder_over_m_squared": "63/16"}


def stability():
    # z_j=v_j-C. Use C^2=1-2D^2/3 explicitly, leaving C*sum(z_j)
    # as an independent variable W. This avoids any unevaluated roots.
    for point in product(range(3), repeat=5):
        d, D, W, norm2, zj2 = point
        C2 = 1-F(2, 3)*D*D
        delta = 3-2*d*d-(3*C2+2*W+norm2)
        T = delta+2*(d-D)**2+norm2
        check("tuple deficit", T, -2*W-4*D*(d-D), point)
        # Cancel the common 2C z_j on both sides of the centering identity.
        check("centering", zj2+d*d-D*D,
              -F(2, 3)*W+zj2-(norm2+delta)/3+F(1, 3)*(d*d-D*D), point)
        check("target squared overlap", C2-1+D*D, F(1, 3)*D*D, point)
    # Rational upper bounds on the positive square roots certify the roundings.
    s2, s3, s32, s45 = F(99, 70), F(7, 4), F(17, 3), F(7)
    for n, bound in ((2, s2), (3, s3), (32, s32), (45, s45)):
        check(f"sqrt({n}) upper bound", bound > 0 and bound**2 > n, True)
    check("pair constant", 8+2*s2 < 11, True)
    check("coefficient of D sqrt(T)", 11*s32+s2/3 < 63, True)
    check("coefficient of T", F(2, 3)+F(1, 6)+44 < 45, True)
    check("final additive constant", 63*s3+s45+s32 < 128, True)
    # sqrt(1-u D^2) = 1 - (u/2) D^2 - (u^2/8) D^4 + O(D^6).
    u = (F(1), F(1, 2), F(1, 2))
    check("square and tetrahedron, order 2", sum(u)/3, F(2, 3))
    fourth = 6*(sum(v*v for v in u)/3-F(2, 3)**2)/8
    check("square deficit, order 4", fourth, F(1, 24))
    check("sharp prefactor", F(1, 3)/fourth, 8)
    return {"centering_grid": 3**5, "square_deficit_D4": str(fourth),
            "sharp_prefactor": 8, "rounded_bounds": [11, 63, 45, 128]}


def invariants(x, y2, r2):
    """Coefficients of det(zI-HJ0) = z^4-c z^2-k z+a0."""
    c = 2-x*x-y2-r2
    k = 2*(x*x+y2-r2)+2*x*(r2-x*x+3*y2)
    a0 = ((1-x)**2-3*y2)*(1+2*x-3*r2)
    return c, k, a0


def characteristic():
    # The invertible formal substitution u=i*y makes all entries integral
    # on our grid. Each indeterminate has degree at most 4 in the determinant.
    terms = []
    for perm in permutations(range(4)):
        inversions = sum(perm[i] > perm[j] for i in range(4) for j in range(i+1, 4))
        terms.append(((-1)**inversions, *perm))
    for point in product(GRID, repeat=4):
        x, u, r, z = point
        v, w = x+u, x-u
        # zI-H diag(1,1,-1,-1), with the fourth links real.
        M = ((z-1, -v, w, r), (-w, z-1, v, r),
             (-v, -w, z+1, r), (-r, -r, r, z+1))
        det = sum(sign*M[0][i]*M[1][j]*M[2][k]*M[3][l]
                  for sign, i, j, k, l in terms)
        c, k, a0 = invariants(x, -u*u, r*r)
        check("characteristic polynomial", det, z**4-c*z*z-k*z+a0, point)
    return {"determinant_grid": 5**4, "permutations": len(terms)}


def taylor(values):
    """Return coefficients of 1,s,s^2 for a quartic given at s=-2,...,2."""
    a, b, c, d, e = values
    return c, (a-8*b+8*d-e)/12, (-a+16*b-30*c+16*d-e)/24


def directional_coefficients(point):
    # Write x=sX, Y=sZ, h_q=1/2+sH and tau=sT. Every input to taylor()
    # below is a polynomial of degree <=4 in s. h_q is affine in q.
    X, Z, H, T = point
    rows = []
    for s in map(F, GRID):
        x, Y, h, tau = s*X, s*Z, F(1, 2)+s*H, s*T
        y = h+Y
        r2 = (h-Y)**2-x*x/3
        R2_scaled = ((1-tau)*x-2*tau)**2/3+r2*(1-tau)*(1+3*tau)
        rows.append((*invariants(x, y*y, r2), R2_scaled))
    c, k, a, R = map(taylor, zip(*rows))
    check("contact invariants", (c[0], k[0], a[0], R[0]),
          (F(3, 2), 0, F(1, 16), F(1, 4)), point)
    check("linear k", k[1], 2*X+4*Z, point)
    # P_+^2 = c + sqrt(4a0+k^2/P_+^2). The contact value is 2.
    # For sqrt(1/4+u*s+v*s^2) the next coefficients are u, v-u^2.
    P1 = c[1]+4*a[1]
    P2 = c[2]+4*a[2]+k[1]**2/2-(4*a[1])**2
    check("P_+^2 linear part", P1, -8*H, point)
    # 4C(q)^2 = 4-8h_q^2. Its linear part cancels the one in P_+^2.
    Q16 = -8*H*H-P2  # 16 times the binary deficit divided by sqrt(2)
    check("mean quadratic", Q16, F(38, 3)*X*X+40*X*Z+36*Z*Z, point)
    if H == 0:
        check("a0 linear part", a[1], 0, point)
        check("a0 quadratic", a[2], -F(7, 2)*X*X-12*X*Z-F(21, 2)*Z*Z, point)
    # (q_tau-q)/sqrt(3) = [2h-(1-tau)y-sqrt(R_tau^2/3)]/4.
    L1 = (H-Z+F(T, 2)-R[1])/4
    L2 = (T*(H+Z)-R[2]+R[1]**2)/4
    check("weighted cost linear part", L1, 0, point)
    check("weighted cost quadratic", L2, T*(F(X, 3)+F(Z, 2))-F(T*T, 12), point)
    return a[2], P2, Q16, L2


def complete_square(coeffs, expected, name):
    # The input polynomial is 16 times the deficit divided by sqrt(2).
    xx, xY, YY = coeffs
    b = xx/16
    ell = xY/(2*xx)
    alpha = YY/16-b*ell*ell
    check(name+" completed square", (b, ell, alpha), expected)
    # Set g=gamma/sqrt(2), y=Y/(kappa delta), kappa^2=4/3. Clear
    # (alpha+3g)^2. Both polynomial identities have degree at most three.
    for g in range(4):
        den, num = alpha+3*g, -3*g
        check(name+" stationarity", alpha*num+3*g*(den+num), 0, g)
        check(name+" optimized coefficient", F(4, 3)*(alpha*num**2+3*g*(den+num)**2),
              4*g*alpha*den, g)
        if name == "mean":
            check("omitted population", 2*(F(1, 2)-ell/3)*num, F(3*g, 19), g)
    return {"quadratic_times_16_over_sqrt2": list(map(str, coeffs)),
            "b_over_sqrt2": str(b), "l": str(ell), "alpha_over_sqrt2": str(alpha)}


def cyclic():
    # Linear and quadratic coefficients have degree <=2 in each direction.
    data = {p: directional_coefficients(p) for p in product((-1, 0, 1), repeat=4)}
    def forms(X, Z):
        a2, P2, Q16, L0 = data[X, Z, 0, 0]
        Lp, Lm = data[X, Z, 0, 1][3], data[X, Z, 0, -1][3]
        linear, quad = (Lp-Lm)/2, (Lp+Lm)/2-L0
        stationary = -linear/(2*quad)
        check("weight optimizer", stationary, 2*X+3*Z, (X, Z))
        addition = L0+linear*stationary+quad*stationary**2
        # R'(e_*) sqrt(3)=sqrt(2), so the added deficit/sqrt(2) is J^2.
        check("cap increment", addition, 3*(F(X, 3)+F(Z, 2))**2, (X, Z))
        return a2, P2, Q16, Q16+16*addition

    # Recover each homogeneous form from its values along three directions.
    a, P, mean, cap = [(u, w-u-v, v) for u, v, w in
                       zip(forms(1, 0), forms(0, 1), forms(1, 1))]
    return {"direction_grid": len(data), "monomials": ["x^2", "xY", "Y^2"],
            "at_fixed_q": {"a0_quadratic": list(map(str, a)),
                           "P_plus_squared_quadratic": list(map(str, P))},
            "mean": complete_square(mean, (F(19, 24), F(30, 19), F(21, 76)), "mean"),
            "cap": complete_square(cap, (F(9, 8), F(14, 9), F(5, 18)), "cap")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", action="store_true",
                        help="also write exact_checks.json next to this script")
    args = parser.parse_args()
    result = {"four_column": four_column(), "stability": stability(),
              "characteristic": characteristic(), "cyclic": cyclic(), "status": "passed"}
    report = json.dumps(result, indent=2)
    if args.save:
        Path(__file__).with_suffix(".json").write_text(report+"\n", encoding="utf-8")
    print(report)


if __name__ == "__main__":
    main()
