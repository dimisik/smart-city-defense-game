"""Prove the steps behind Theorem 5 (and Theorems 2-4) with the Z3 solver.

    python -m validate.check_z3

For every claim, Z3 searches for a counterexample over ALL real numbers.
    PROVED   there is none
    WRONG    there is one; it is printed
    UNKNOWN  Z3 gave up
    LEAN     Z3 gave up, but lean/Scdg/Split.lean proves the claim
    EMPTY    the assumptions contradict each other, so the proof means nothing
The run passes if every claim is PROVED or LEAN.

Starting point (assumed, not proved): the many-target payoffs of Eq. 11.

Units in stage 1: phi1 = 1 and C = c1 + c2 = 1. Everything then depends on
    g = sqrt(phi2/phi1),  s = tau/C,  m = sqrt(d2/d1),
which removes the square roots:
    y = d1 = 1/N,  d2 = m^2/N,  h = delta = g m/N,  where N = 1 + m^2
    phi1/d1 < phi2/d2  <=>  m < g                  (y > kappa in the paper)
    P = g m - s N:   s <= h  <=>  P >= 0,    s <= h + y  <=>  P >= -1
A transfer ESA -> ICT raises m. m0 is the value of m before the transfer, and n
is a second value that m is compared with.

How payoffs are written: a fraction is a pair (numerator, positive denominator),
so that comparing two of them needs no division. A payoff is a list of pieces
(condition, fraction).
"""
import time

from z3 import And, Not, Or, Real, Reals, SolverFor, sat, unsat

TIMEOUT_MS = 30_000

g, s, m, n, m0, t, a, f = Reals("g s m n m0 t a f")
POSITIVE = [g > 0, s > 0]

failed = []                          # claims that are neither PROVED nor LEAN


# ----------------------------------------------------------------------------
# Tools
# ----------------------------------------------------------------------------
def new_solver(assumptions):
    solver = SolverFor("QF_NRA")     # real numbers with products, no quantifiers
    solver.set("timeout", TIMEOUT_MS)
    solver.add(*assumptions)
    return solver


def prove(name, assumptions, claim, in_lean=False):
    """Try to prove that ``assumptions`` imply ``claim``, and print the verdict.

    ``in_lean`` says that the Lean file proves the claim as well.
    """
    start, extra = time.time(), ""
    solver = new_solver(assumptions)
    if solver.check() == unsat:
        verdict = "EMPTY"
    else:
        solver.add(Not(claim))
        answer = solver.check()
        verdict = "PROVED" if answer == unsat else "WRONG" if answer == sat else "UNKNOWN"
        if answer == sat:
            extra = f"  counterexample: {solver.model()}"
    if verdict == "UNKNOWN" and in_lean:
        verdict = "LEAN"
    if verdict not in ("PROVED", "LEAN"):
        failed.append((verdict, name))
    print(f"{verdict:8s} {time.time() - start:6.1f}s  {name}{extra}", flush=True)


def less_equal(u, v):
    return u[0] * v[1] <= v[0] * u[1]


def less(u, v):
    return u[0] * v[1] < v[0] * u[1]


def equal(u, v):
    return u[0] * v[1] == v[0] * u[1]


def add(u, v):
    return u[0] * v[1] + v[0] * u[1], u[1] * v[1]


def compare(name, assumptions, left, right, relation, through_half=(), in_lean=False):
    """Prove ``relation(left, right)`` for every pair of pieces of two payoffs.

    Pairs that cannot occur together are skipped. For the pairs listed in
    ``through_half`` (numbered from 1) the stronger claim left < 1/2 <= right is
    proved instead. It is much easier for Z3, and it implies left < right.
    """
    half = (1, 2)
    for i, (condition_l, value_l) in enumerate(left, 1):
        for j, (condition_r, value_r) in enumerate(right, 1):
            case = assumptions + [condition_l, condition_r]
            if new_solver(case).check() == unsat:
                continue
            if (i, j) in through_half:
                claim = And(less(value_l, half), less_equal(half, value_r))
            else:
                claim = relation(value_l, value_r)
            prove(f"{name} [{i},{j}]", case, claim, in_lean)


# ----------------------------------------------------------------------------
# Stage 1 payoffs after the TO's best split, in the units above
# ----------------------------------------------------------------------------
def N(x):
    return 1 + x * x


def P(x):
    return g * x - s * N(x)


def donor_side(x):
    """True while 0 < m < g, that is, layer 2 is the more attractive one."""
    return And(x > 0, x < g)


def esa_payoff(x):
    """ESA payoff / phi1 when x <= g (layer 2 is the more attractive one)."""
    return [(P(x) >= 0, (1, 1)),
            (And(P(x) < 0, P(x) >= -1), (2 + P(x), 2)),
            (P(x) < -1, (1 + g * x, 2 * s * N(x)))]


def ict_payoff(x):
    """ICT payoff / phi1 when x <= g."""
    return [(And(P(x) >= 0, s * N(x) <= x * x), (g * g * (2 * x * x - s * N(x)), 2 * x * x)),
            (And(P(x) >= 0, s * N(x) > x * x), (g * g * x * x, 2 * s * N(x))),
            (And(P(x) < 0, P(x) >= -1), (g * x, 2)),
            (P(x) < -1, (g * g * x * x + g * x, 2 * s * N(x)))]


def esa_payoff_past_tie(x):
    """ESA payoff / phi1 when x >= g (now layer 1 is the more attractive one)."""
    q = x - g * s * N(x)
    return [(And(q >= 0, s * N(x) <= 1), (2 - s * N(x), 2)),
            (And(q >= 0, s * N(x) > 1), (1, 2 * s * N(x))),
            (And(q < 0, q >= -g * x * x), (g, 2 * x)),
            (q < -g * x * x, (1 + g * x, 2 * s * N(x)))]


# ----------------------------------------------------------------------------
# The proofs, in the order of the paper's appendix
# ----------------------------------------------------------------------------
def stage_2():
    """The TO's best split. Units: d1 = 1 and phi1 = 1.

    Then delta = sigma = e and d2 = e^2 / phi2.
    """
    print("--- Stage 2 (step 1): the TO's best split")
    phi2, e, tau, x1, x2 = Reals("phi2 delta tau x1 x2")
    # e <= phi2 means phi1/d1 <= phi2/d2; t and tau - t are the split of a rival plan.
    base = [phi2 > 0, e > 0, tau > 0, e <= phi2, t >= 0, t <= tau]

    def payoff_1(x):
        return [(x <= 1, (x, 2)), (x > 1, (2 * x - 1, 2 * x))]

    def payoff_2(x):
        return [(x * phi2 <= e * e, (phi2 * phi2 * x, 2 * e * e)),
                (x * phi2 > e * e, (2 * phi2 * x - e * e, 2 * x))]

    def payoff(on_1, on_2):
        return [(And(c1, c2), add(v1, v2)) for c1, v1 in payoff_1(on_1) for c2, v2 in payoff_2(on_2)]

    for name, split in (
            ("tau <= delta", [tau <= e, x1 == 0, x2 == tau]),
            ("delta < tau <= delta + d1", [tau > e, tau <= e + 1, x1 == tau - e, x2 == e]),
            ("tau > delta + d1", [tau > e + 1, x1 * (1 + e) == tau, x2 * (1 + e) == e * tau])):
        compare(f"tie: no split beats the formula, {name}", base + split + [e == phi2],
                payoff(t, tau - t), payoff(x1, x2), less_equal, in_lean=True)
        compare(f"no tie: the formula is the only best split, {name}", base + split + [e < phi2, t != x1],
                payoff(t, tau - t), payoff(x1, x2), less, in_lean=True)
    compare("tie, tau < d1 + d2: all splits with tau_i <= d_i pay the same",
            [phi2 > 0, e == phi2, tau > 0, tau < 1 + phi2,
             t >= 0, t <= 1, t <= tau, tau - t <= phi2, n >= 0, n <= 1, n <= tau, tau - n <= phi2],
            payoff(t, tau - t), payoff(n, tau - n), equal)


def step_2():
    """The payoffs above follow from Eq. 11 and the TO's best split."""
    print("--- Stage 1, step 2: payoffs after the TO's best split")
    y, d2, tau1 = Reals("y d2 tau1")

    def eq_11(phi, d, tau):
        return [(tau <= d, (phi * (2 * d - tau), 2 * d)), (tau > d, (phi * d, 2 * tau))]

    base = POSITIVE + [donor_side(m), y * N(m) == 1, d2 * N(m) == m * m]
    h = g * m * y
    compare("Psi^1, s <= h", base + [s <= h], eq_11(1, y, 0), esa_payoff(m)[:1], equal)
    compare("Psi^2, s <= h", base + [s <= h], eq_11(g * g, d2, s), ict_payoff(m)[:2], equal)
    between = base + [s > h, s <= h + y]
    compare("Psi^1, h < s <= h+y", between, eq_11(1, y, s - h), esa_payoff(m)[1:2], equal)
    compare("Psi^2, h < s <= h+y", between, eq_11(g * g, d2, h), ict_payoff(m)[2:3], equal)
    above = base + [s > h + y, tau1 * (1 + g * m) == s]
    compare("Psi^1, s > h+y", above, eq_11(1, y, tau1), esa_payoff(m)[2:], equal)
    compare("Psi^2, s > h+y", above, eq_11(g * g, d2, s - tau1), ict_payoff(m)[3:], equal)


def step_3():
    print("--- Stage 1, step 3: the receiver gains from a transfer; jump at the tie point")
    compare("Psi^2 strictly increasing", POSITIVE + [donor_side(m), n > m, n <= g],
            ict_payoff(m), ict_payoff(n), less)
    compare("Psi^1 jumps up at y = kappa (or is continuous, s >= 1)", POSITIVE,
            esa_payoff_past_tie(g), esa_payoff(g), less_equal)
    compare("the jump is strict when s < 1", POSITIVE + [s < 1],
            esa_payoff_past_tie(g), esa_payoff(g), less)
    compare("Psi^1 strictly increasing in d1 while y < kappa", POSITIVE + [m >= g, n > m],
            esa_payoff_past_tie(n), esa_payoff_past_tie(m), less)


def step_5():
    """Step 4 of the proof needs no algebra beyond steps 2 and 3."""
    print("--- Stage 1, step 5: the donor's best transfer")
    # Why 1/2: in pair [3,2] the left payoff has P < -1, which puts it below 1/2,
    # and the right payoff has P >= -1, which puts it at 1/2 or above.
    half = [(3, 2)]

    case_1 = POSITIVE + [a > 0, a < 1, g * (1 - a * a) == 2 * a, s * (1 - a * a) >= 1]   # a = m at y_B; s >= M
    compare("(i) best is y_B", case_1 + [m0 > 0, m0 <= a, m >= m0, m <= g, m != a],
            esa_payoff(m), esa_payoff(a), less, half)
    compare("(i) best is r = 0 if y0 <= y_B", case_1 + [m0 > a, m > m0, m <= g],
            esa_payoff(m), esa_payoff(m0), less)

    case_2 = POSITIVE + [2 * s > 1, 2 * s > g, 4 * s * s - 4 * s < g * g, 2 * s * a == g]   # a = m at y_C
    compare("(ii) best is y_C", case_2 + [m0 > 0, m0 <= a, m >= m0, m <= g, m != a],
            esa_payoff(m), esa_payoff(a), less, half)
    compare("(ii) best is r = 0 if y0 <= y_C", case_2 + [m0 > a, m > m0, m <= g],
            esa_payoff(m), esa_payoff(m0), less, half)

    in_case_3 = [g <= 1, 2 * s <= 1, s * N(g) >= g * g]
    compare("(iii) best is r = rbar", POSITIVE + in_case_3 + [donor_side(m)],
            esa_payoff(m), esa_payoff(g), less)

    case_4 = POSITIVE + [Or(2 * s <= 1, 2 * s <= g), Not(And(*in_case_3))]
    prove("(iv) points with Psi^1 = phi1 exist (2s < 1)", case_4 + [2 * s < 1], P(g) > 0)
    prove("(iv) points with Psi^1 = phi1 exist (2s >= 1)", case_4 + [2 * s >= 1, 2 * s * a == g],
          And(P(a) >= 0, a <= g, Or(a < g, P(g) > 0)))
    compare("(iv) outside them Psi^1 < phi1", POSITIVE + [donor_side(m)],
            esa_payoff(m)[1:], [(True, (1, 1))], less)
    compare("(iv) if they need a negative transfer, best is r = 0",
            case_4 + [f > 0, f < m0, P(f) >= 0, P(m0) < 0, m > m0, m <= g],
            esa_payoff(m), esa_payoff(m0), less, half)

    compare("ESA never gains by going past the tie point", POSITIVE + [m > g],
            esa_payoff_past_tie(m), esa_payoff(g), less)


def transfers_in_paper_symbols():
    print("--- The transfers of Theorem 5 in the paper's own symbols")
    c1, c2, p1, p2, tau, w, r, xi, delta = Reals("c1 c2 phi1 phi2 tau w r xi delta")
    base = [c1 > 0, c2 > 0, p1 > 0, p2 > 0, tau > 0]
    C = c1 + c2
    prove("(i) r gives y_B = (1+sqrt(kappa))/2",
          base + [w > 0, w * w * (p1 + p2) == p1, r == (c1 - c2) / 2 - C / 2 * w],     # w = sqrt(kappa)
          2 * (c1 - r) == C * (1 + w))
    prove("(ii) r gives y_C = 1/(1+xi)",
          base + [xi * 4 * p1 * tau * tau == p2 * C * C, r * (1 + xi) == xi * c1 - c2],
          (c1 - r) * (1 + xi) == C)
    prove("(iii) rbar is the tie point",
          base + [r * (p1 + p2) == p2 * c1 - p1 * c2], p1 * (c2 + r) == p2 * (c1 - r))
    prove("(iv) the condition on r means tau <= delta",
          base + [r < c1, r > -c2, delta > 0, delta * delta * p1 == p2 * (c1 - r) * (c2 + r)],
          (p2 * (c1 - r) * (c2 + r) >= p1 * tau * tau) == (tau <= delta))


def theorems_2_to_4():
    print("--- Theorems 2, 3 and 4 agree with Theorem 5")
    conditions_3 = [s > 1, P(m) < -1, m * (1 + g * m) < g * s * N(m)]
    at_y_b = POSITIVE + [a > 0, a < 1, g * (1 - a * a) == 2 * a]
    prove("Thm 3: its conditions at its transfer imply (i)",
          at_y_b + [m == a] + conditions_3, s * (1 - a * a) >= 1)
    prove("Thm 3: its transfer is positive <=> y0 > y_B",
          at_y_b + [m0 > 0], (g * (1 - m0 * m0) > 2 * m0) == (m0 < a))
    compare("Thm 3: no transfer is best when it says 0",
            at_y_b + [m0 >= a, m0 < g, n > m0, n <= g, m == m0] + conditions_3,
            esa_payoff(n), esa_payoff(m0), less)

    conditions_4 = [P(m) < 0, P(m) > -1, m < g]
    prove("Thm 4: its conditions at its transfer imply (ii)", POSITIVE + [2 * s * m == g] + conditions_4,
          And(2 * s > 1, 2 * s > g, 4 * s * s - 4 * s < g * g))
    compare("Thm 4: no transfer is best when it says 0",
            POSITIVE + [m0 > 0, 2 * s * m0 >= g, m == m0, n > m0, n <= g] + conditions_4,
            esa_payoff(n), esa_payoff(m0), less, [(3, 2)])

    prove("Thm 2: if tau < d1 and tau < d2 after the transfer, the ESA is safe (iv)",
          POSITIVE + [donor_side(m), s * N(m) < 1, s * N(m) < m * m], P(m) >= 0)


def main():
    for section in (stage_2, step_2, step_3, step_5, transfers_in_paper_symbols, theorems_2_to_4):
        section()
    print("\nPASS" if not failed else f"\nFAIL: {failed}")
    return 0 if not failed else 1


if __name__ == "__main__":
    raise SystemExit(main())
