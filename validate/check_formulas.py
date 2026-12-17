"""Check the formulas in Theorems 2-5 and in their proofs with SymPy.

    python -m validate.check_formulas

Every formula is checked as "derived expression minus the paper's expression is
zero". A line starts with
    EXACT    SymPy simplified the difference to zero,
    NUMERIC  it did not, but the difference is zero at many exact test points,
             computed with 40 digits,
    WRONG    the difference is not zero.

Names follow the paper. Psi^T, Psi^1, Psi^2 are the payoffs of the TO, the ESA
and the ICT agency; t is tau, t1 is tau_1 and r is the transfer.
"""
import itertools
import random

import sympy as sp

p1, p2, c1, c2, d1, d2, t, t1, r = sp.symbols("phi1 phi2 c1 c2 d1 d2 tau tau1 r", positive=True)
C = c1 + c2                          # both budgets together
P = (c1 - r) * (c2 + r)              # d1 * d2 after a transfer ESA -> ICT

DIGITS = 40
NUMERIC_ZERO = 1e-25
results = []                         # one verdict per formula


def report(where, what, verdict):
    results.append(verdict)
    print(f"{verdict:8s} {where}  {what}")


def random_points(count=40):
    """Yield random exact values for all symbols, with tau_1 < tau and r < c1, c2."""
    rnd = random.Random(1)
    for _ in range(count):
        point = {x: sp.Rational(rnd.randint(1, 50), rnd.randint(1, 9)) for x in (p1, p2, c1, c2, d1, d2, t)}
        point[t1] = point[t] * sp.Rational(rnd.randint(1, 9), 10)
        point[r] = min(point[c1], point[c2]) * sp.Rational(rnd.randint(1, 9), 10)
        yield point


def zero_at(expr, points):
    return all(abs(sp.N(expr.subs(point), DIGITS)) < NUMERIC_ZERO for point in points)


def check(where, what, difference):
    """Report whether ``difference`` is zero."""
    if sp.simplify(difference) == 0:
        report(where, what, "EXACT")
    else:
        report(where, what, "NUMERIC" if zero_at(difference, random_points()) else "WRONG")


def theorem_2():
    """The TO is the weakest player and attacks one layer only."""
    psi_t = p1 * t1 / (2 * d1) + p2 * (t - t1) / (2 * d2)
    check("Thm 2", "dPsi^T/dtau1", sp.diff(psi_t, t1) - (p1 / (2 * d1) - p2 / (2 * d2)))
    cap = (p2 * c1 - p1 * c2) / (p1 + p2)
    check("Thm 2", "cap solves phi1/(c1-r) = phi2/(c2+r)", p1 / (c1 - cap) - p2 / (c2 + cap))
    cap_ict = (p1 * c2 - p2 * c1) / (p1 + p2)
    check("Thm 2", "d1 = c1 + cap', d2 = c2 - cap' is the tie point", p1 / (c1 + cap_ict) - p2 / (c2 - cap_ict))


def theorem_3():
    """The TO is stronger than the agency on both layers."""
    # Stage 2
    psi_t = p1 - p1 * d1 / (2 * t1) + p2 - p2 * d2 / (2 * (t - t1))
    check("Thm 3", "dPsi^T/dtau1",
          sp.diff(psi_t, t1) - (p1 * d1 / (2 * t1**2) - p2 * d2 / (2 * (t - t1)**2)))
    check("Thm 3", "d2Psi^T/dtau1^2",
          sp.diff(psi_t, t1, 2) + p1 * d1 * t1 / t1**4 + p2 * d2 * (t - t1) / (t - t1)**4)
    best = t / (1 + sp.sqrt(p2 * d2 / (p1 * d1)))
    check("Thm 3", "tau1* is stationary", sp.diff(psi_t, t1).subs(t1, best))

    # Stage 1, transfer ESA -> ICT
    psi_1 = p1 * (c1 - r) / (2 * t) * (1 + sp.sqrt(p2 * (c2 + r) / (p1 * (c1 - r))))
    slope = -p1 / (2 * t) + sp.sqrt(p1 * p2) / (4 * t) * (c1 - c2 - 2 * r) / (sp.sqrt(c1 - r) * sp.sqrt(c2 + r))
    check("Thm 3", "dPsi^1/dr", sp.diff(psi_1, r) - slope)
    check("Thm 3", "d2Psi^1/dr^2",
          sp.diff(psi_1, r, 2) + sp.sqrt(p1 * p2) * C**2 / (8 * t * P**sp.Rational(3, 2)))
    squared = sp.expand(p2 * (c1 - c2 - 2 * r)**2 - 4 * p1 * P)      # slope = 0, squared
    quadratic = r**2 - (c1 - c2) * r + p2 * (c1 - c2)**2 / (4 * (p1 + p2)) - p1 * c1 * c2 / (p1 + p2)
    check("Thm 3", "quadratic for r", squared - 4 * (p1 + p2) * quadratic)
    for sign, name in ((-1, "-"), (1, "+")):
        root = (c1 - c2) / 2 + sign * C / 2 * sp.sqrt(p1 / (p1 + p2))
        check("Thm 3", f"'{name}' root solves the quadratic", quadratic.subs(r, root))
        # Squaring can add a root, so see whether the slope itself vanishes there.
        example = {p1: 1, p2: 1, c1: 1000, c2: 100, t: 4000}
        value = sp.N(slope.subs(r, root).subs(example))
        print(f"           example: the slope there is {value:.4g}, so the root is "
              + ("valid" if abs(value) < 1e-9 else "not valid (it was added by squaring)"))
    check("Thm 3", "sign of dPsi^1/dr at r = 0 is that of (c1-c2)/(2 sqrt(c1 c2)) - sqrt(phi1/phi2)",
          slope.subs(r, 0)
          - sp.sqrt(p1 * p2) / (2 * t) * ((c1 - c2) / (2 * sp.sqrt(c1 * c2)) - sp.sqrt(p1 / p2)))

    # Stage 1, transfer ICT -> ESA
    psi_2 = sp.sqrt(p1 * p2) / (2 * t) * sp.sqrt((c2 - r) * (c1 + r)) + p2 / (2 * t) * (c2 - r)
    check("Thm 3", "Psi^2 for the opposite transfer",
          psi_2 - p2 * (c2 - r) / (2 * (t - t / (1 + sp.sqrt(p2 * (c2 - r) / (p1 * (c1 + r)))))))
    check("Thm 3", "dPsi^2/dr for the opposite transfer",
          sp.diff(psi_2, r) + p2 / (2 * t)
          + sp.sqrt(p1 * p2) / (4 * t) * (c1 - c2 + 2 * r) / sp.sqrt((c2 - r) * (c1 + r)))


def theorem_4():
    """The TO is weaker on layer 1 and stronger on layer 2."""
    # Stage 2
    psi_t = p1 * t1 / (2 * d1) + p2 - p2 * d2 / (2 * (t - t1))
    check("Thm 4", "dPsi^T/dtau1", sp.diff(psi_t, t1) - (p1 / (2 * d1) - p2 * d2 / (2 * (t - t1)**2)))
    check("Thm 4", "tau1* is stationary", sp.diff(psi_t, t1).subs(t1, t - sp.sqrt(p2 * d1 * d2 / p1)))
    check("Thm 4", "d2Psi^T/dtau1^2", sp.diff(psi_t, t1, 2) + p2 * d2 * (t - t1) / (t - t1)**4)

    # Stage 1, transfer ESA -> ICT
    psi_1 = p1 - p1 * (t - sp.sqrt(p2 * P / p1)) / (2 * (c1 - r))
    slope = (-p1 * t / (2 * (c1 - r)**2)
             + sp.sqrt(p1 * p2) / 4 * C / (sp.sqrt(c2 + r) * (c1 - r)**sp.Rational(3, 2)))
    check("Thm 4", "dPsi^1/dr", sp.diff(psi_1, r) - slope)
    xi = p2 * C**2 / (4 * p1 * t**2)
    best = (xi * c1 - c2) / (1 + xi)
    check("Thm 4", "r* satisfies (c2+r)/(c1-r) = xi", (c2 + best) / (c1 - best) - xi)
    check("Thm 4", "dPsi^1/dr vanishes where (c2+r)/(c1-r) = xi",
          slope - p1 * t / (2 * (c1 - r)**2) * (sp.sqrt(xi) * sp.sqrt((c1 - r) / (c2 + r)) - 1))
    psi_2 = sp.sqrt(p1 * p2) / 2 * sp.sqrt((c2 + r) / (c1 - r))
    check("Thm 4", "Psi^2", psi_2 - p2 * (c2 + r) / (2 * sp.sqrt(p2 * P / p1)))
    check("Thm 4", "dPsi^2/dr",
          sp.diff(psi_2, r) - sp.sqrt(p1 * p2) / 4 * C / (sp.sqrt(c2 + r) * (c1 - r)**sp.Rational(3, 2)))

    # Stage 1, transfer ICT -> ESA
    psi_2 = sp.sqrt(p1 * p2) / 2 * sp.sqrt((c2 - r) / (c1 + r))
    check("Thm 4", "dPsi^2/dr for the opposite transfer",
          sp.diff(psi_2, r) + sp.sqrt(p1 * p2) / 4 * C / (sp.sqrt(c2 - r) * (c1 + r)**sp.Rational(3, 2)))


def theorem_5():
    """Identities in the proof, in its units: y = d1/C, s = tau/C, gamma = phi2/phi1.

    SymPy does not simplify these reliably, so they are checked numerically only.
    """
    y, gamma, u, z, s = sp.symbols("y gamma u z s", positive=True)
    points = [{gamma: a, s: b, z: c} for a, b, c in itertools.product(
        (sp.Rational(1, 7), 1, 3, 11), (sp.Rational(2, 3), 2, 5), (sp.Rational(1, 5), 1, 4))]

    def check_numeric(what, difference):
        report("Thm 5", what, "NUMERIC" if zero_at(difference, points) else "WRONG")

    h = sp.sqrt(gamma * y * (1 - y))                      # delta / C
    y_b = (1 + 1 / sp.sqrt(1 + gamma)) / 2
    check_numeric("h + y peaks at y_B ...", sp.diff(h + y, y).subs(y, y_b))
    check_numeric("... with height M = (1 + sqrt(1+gamma))/2", (h + y).subs(y, y_b) - (1 + sp.sqrt(1 + gamma)) / 2)
    check_numeric("h + y = 1 at the tie point", (h + y).subs(y, 1 / (1 + gamma)) - 1)

    middle = s * u - sp.sqrt(gamma * (u - 1))             # (s - h)/y with u = 1/y, Step 5 (F3)
    low = 1 + gamma / (4 * s**2)                          # 1 + xi
    check_numeric("middle line s u - sqrt(gamma (u-1)) is lowest at u = 1 + xi", sp.diff(middle, u).subs(u, low))
    check_numeric("middle line at its lowest = s - gamma/(4s)", middle.subs(u, low) - (s - gamma / (4 * s)))

    # As in the proof, z = sqrt(xi), so s = sqrt(gamma) / (2z) and y_C = 1 / (1 + z^2).
    y_c, h_c, s_c = 1 / (1 + z**2), sp.sqrt(gamma) * z / (1 + z**2), sp.sqrt(gamma) / (2 * z)
    check_numeric("at y_C: h + y - s has the sign of sqrt(gamma) z^2 + 2z - sqrt(gamma)",
                  (h_c + y_c - s_c) * 2 * z * (1 + z**2) - (sp.sqrt(gamma) * z**2 + 2 * z - sp.sqrt(gamma)))


def main():
    for theorem in (theorem_2, theorem_3, theorem_4, theorem_5):
        theorem()
    wrong = results.count("WRONG")
    print(f"\n{len(results)} formulas: {results.count('EXACT')} exact, "
          f"{results.count('NUMERIC')} numeric, {wrong} wrong")
    print("PASS" if wrong == 0 else "FAIL")
    return 0 if wrong == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
