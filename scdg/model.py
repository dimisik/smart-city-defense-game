"""The Smart City Defense Game (SCDG): payoffs, best responses and equilibrium.

Players
    ESA  Emergency Service Agency, defends layer 1 (physical)
    ICT  ICT agency, defends layer 2 (cyber-social)
    TO   Terrorist Organization, attacks both layers

Order of play
    Stage 1  The agencies exchange budget: d1 = c1 - r and d2 = c2 + r.
             The net transfer r is positive for ESA -> ICT and negative for
             ICT -> ESA.
    Stage 2  The TO observes d1 and d2 and splits its budget:
             tau = tau1 + tau2.
    Stage 3  One Colonel Blotto game is played on each layer.

Notation (the same as in the paper)
    c1, c2      agency budgets before the transfer
    d1, d2      agency budgets after the transfer
    tau         TO budget
    phi1, phi2  layer values: (number of targets) * (value of one target)

The game is solved backwards, so the stages appear below in the order 3, 2, 1.
Unless a function name says ``exact``, payoffs are the many-target ones of
Eq. 11, which the paper uses to derive its theorems.
"""
import math
from dataclasses import dataclass

# Two layers count as equally attractive to the TO if phi1/d1 and phi2/d2 differ
# by less than this relative amount. Exact ties do occur: the largest transfer
# of Theorem 2 leads to one, up to rounding.
TIE_TOLERANCE = 1e-9

# An agency left with less than this share of its budget counts as having none.
EMPTY_BUDGET = 1e-12


# ----------------------------------------------------------------------------
# Stage 3: Colonel Blotto payoffs
# ----------------------------------------------------------------------------
def payoff_exact(n, v, d, tau):
    """Return an agency's payoff on a layer with finitely many targets (Eq. 9).

    Args:
        n: number of targets, at least 3.
        v: value of one target.
        d: agency budget on this layer.
        tau: TO budget on this layer.
    """
    phi = n * v
    if d <= 0 and tau <= 0:
        return phi / 2                       # every target is tied
    if d > tau:                              # the game is constant-sum
        return phi - _weaker_side_payoff(n, phi, tau, d)
    return _weaker_side_payoff(n, phi, d, tau)


def _weaker_side_payoff(n, phi, weak, strong):
    """Return the payoff of the side with the smaller budget (Eq. 9)."""
    ratio = weak / strong
    if ratio < 1 / n:
        return 0.0
    if ratio < 1 / (n - 1):
        beta = ratio / (1 - (n - 1) * ratio)
        # Rounding can push an exact integer slightly up, and the ceiling would
        # then return the next one. The small shift prevents this.
        beta = math.ceil(beta - 1e-9 * max(1.0, beta))
        return phi * (2 * beta - 2) / (beta * n * n)
    if ratio < 2 / n:
        return phi * (2 / n - 2 / (n * n * ratio))
    return phi * ratio / 2


def payoff_agency(phi, d, tau):
    """Return an agency's payoff on a layer with very many targets (Eq. 11)."""
    if tau <= 0:
        return phi if d > 0 else phi / 2
    if d < tau:
        return phi * d / (2 * tau)
    return phi * (1 - tau / (2 * d))


def payoff_to(phi, d, tau):
    """Return the TO's payoff on a layer with very many targets (Eq. 11)."""
    return phi - payoff_agency(phi, d, tau)


# ----------------------------------------------------------------------------
# Stage 2: how the TO splits its budget
# ----------------------------------------------------------------------------
def to_best_response(phi1, phi2, d1, d2, tau, tie_layer=2):
    """Return the TO's best split ``(tau1, tau2)`` for any budgets (Theorem 5).

    Call the layer with the larger phi/d the "hot" one: its targets are the
    cheapest to win. If layer 2 is hot, then with
    delta = sqrt(phi2 * d1 * d2 / phi1) and sigma = delta / d1:

        tau <= delta                everything goes to layer 2
        delta < tau <= delta + d1   delta goes to layer 2, the rest to layer 1
        tau > delta + d1            tau1 = tau / (1 + sigma)

    Args:
        tie_layer: the layer (1 or 2) treated as hot when both are equally
            attractive. Several splits are then best if tau < d1 + d2.
    """
    # A layer without defense is won with an arbitrarily small budget, so the
    # rest of the money is free for the other layer.
    if d1 <= 0:
        return 0.0, tau
    if d2 <= 0:
        return tau, 0.0

    # Compare phi1/d1 with phi2/d2 without dividing.
    heat1, heat2 = phi1 * d2, phi2 * d1
    if abs(heat1 - heat2) <= TIE_TOLERANCE * max(heat1, heat2):
        hot = tie_layer
    else:
        hot = 2 if heat2 > heat1 else 1

    if hot == 1:                             # swap the layers and swap back
        tau2, tau1 = _split_if_layer_2_is_hot(phi2, phi1, d2, d1, tau)
        return tau1, tau2
    return _split_if_layer_2_is_hot(phi1, phi2, d1, d2, tau)


def _split_if_layer_2_is_hot(phi1, phi2, d1, d2, tau):
    """Return the TO's best split when phi1/d1 <= phi2/d2 (Theorem 5)."""
    delta = math.sqrt(phi2 * d1 * d2 / phi1)
    if tau <= delta:
        return 0.0, tau
    if tau <= delta + d1:
        return tau - delta, delta
    sigma = math.sqrt(phi2 * d2 / (phi1 * d1))
    tau1 = tau / (1 + sigma)
    return tau1, tau - tau1


# ----------------------------------------------------------------------------
# Stage 1: the transfer between the agencies
# ----------------------------------------------------------------------------
def stage1_payoffs(phi1, phi2, c1, c2, tau, r, tie_layer=2):
    """Return ``(ESA payoff, ICT payoff)`` after the net transfer ``r``.

    The TO answers with its best split; ``tie_layer`` is passed on to
    ``to_best_response``. Expects -c2 <= r <= c1.
    """
    d1, d2 = c1 - r, c2 + r
    tau1, tau2 = to_best_response(phi1, phi2, d1, d2, tau, tie_layer)
    # An agency that gave everything away loses its whole layer, even though
    # the TO's share there is only "arbitrarily small" (zero in this code).
    if d1 <= EMPTY_BUDGET * c1:
        return 0.0, payoff_agency(phi2, d2, tau2)
    if d2 <= EMPTY_BUDGET * c2:
        return payoff_agency(phi1, d1, tau1), 0.0
    return payoff_agency(phi1, d1, tau1), payoff_agency(phi2, d2, tau2)


@dataclass(frozen=True)
class Equilibrium:
    """The equilibrium transfers of one game.

    Attributes:
        case: which part of the solution applies:
            "Thm3"  strong TO, case (i) of Theorem 5
            "Thm4"  TO in between, case (ii)
            "cap"   the best transfer is the largest one allowed, case (iii)
            "flat"  all transfers from ``low`` to ``high`` are equally good,
                    case (iv), which includes Theorem 2; if no transfer
                    protects the donor completely, low = high = 0
            "none"  phi1/c1 equals phi2/c2, so there is no transfer
        donor: 1 if the ESA gives, 2 if the ICT agency gives, 0 if nobody does.
            It is the agency with the smaller phi/c. It may still give 0.
        low, high: smallest and largest equilibrium transfer, never negative.
            They differ only in the case "flat".
        high_needs_tie_break: True if ``high`` makes both layers equally
            attractive to the TO. It is then an equilibrium only if the TO
            attacks the receiver's layer first.
    """
    case: str
    donor: int
    low: float
    high: float
    high_needs_tie_break: bool = False

    @property
    def net_transfer(self):
        """Largest equilibrium transfer with its sign: > 0 means ESA -> ICT."""
        return -self.high if self.donor == 2 else self.high

    @property
    def tie_layer(self):
        """The layer the TO must attack first in a tie: the receiver's layer.

        If nobody gives, the TO may attack either layer first; layer 1 is
        returned. Pass it on to compare payoffs under the same choice.
        """
        return 2 if self.donor == 1 else 1


def spne(phi1, phi2, c1, c2, tau):
    """Return the ``Equilibrium`` of the game, for any budgets (Theorem 5).

    Raises:
        ValueError: if an argument is not a positive finite number.
    """
    for name, value in (("phi1", phi1), ("phi2", phi2), ("c1", c1), ("c2", c2), ("tau", tau)):
        if not (math.isfinite(value) and value > 0):
            raise ValueError(f"{name} must be a positive finite number, got {value}")

    heat1, heat2 = phi1 * c2, phi2 * c1      # compare phi1/c1 with phi2/c2
    if abs(heat1 - heat2) <= TIE_TOLERANCE * max(heat1, heat2):
        return Equilibrium("none", donor=0, low=0.0, high=0.0)
    if heat1 > heat2:                        # the ICT agency gives: swap the roles
        eq = _spne_if_esa_gives(phi2, phi1, c2, c1, tau)
        return Equilibrium(eq.case, 2, eq.low, eq.high, eq.high_needs_tie_break)
    return _spne_if_esa_gives(phi1, phi2, c1, c2, tau)


def _spne_if_esa_gives(phi1, phi2, c1, c2, tau):
    """Return the equilibrium when phi1/c1 < phi2/c2 (Theorem 5)."""
    total = c1 + c2                          # C in the paper
    cap = (phi2 * c1 - phi1 * c2) / (phi1 + phi2)      # largest transfer, r-bar
    strong = total / 2 * (1 + math.sqrt((phi1 + phi2) / phi1))
    middle = total / 2 * max(1.0, math.sqrt(phi2 / phi1))

    if tau >= strong:                        # case (i)
        r = (c1 - c2) / 2 - total / 2 * math.sqrt(phi1 / (phi1 + phi2))
        r = max(0.0, r)
        return Equilibrium("Thm3", donor=1, low=r, high=r)

    if tau > middle:                         # case (ii)
        xi = phi2 * total * total / (4 * phi1 * tau * tau)
        r = max(0.0, (xi * c1 - c2) / (1 + xi))
        return Equilibrium("Thm4", donor=1, low=r, high=r)

    if phi2 <= phi1 and tau >= phi2 * total / (phi1 + phi2):      # case (iii)
        return Equilibrium("cap", donor=1, low=cap, high=cap, high_needs_tie_break=True)

    # Case (iv). The TO leaves the donor alone iff tau <= delta, that is
    #     (c1 - r) * (c2 + r) >= phi1 * tau^2 / phi2,
    # which holds on an interval centered at (c1 - c2) / 2. The equilibrium
    # transfers are the part of that interval between 0 and the cap.
    center = (c1 - c2) / 2
    half_width = math.sqrt(max(0.0, total * total / 4 - phi1 * tau * tau / phi2))
    low, high = max(0.0, center - half_width), center + half_width
    if high >= cap:
        return Equilibrium("flat", donor=1, low=low, high=cap, high_needs_tie_break=True)
    if high >= 0:
        return Equilibrium("flat", donor=1, low=low, high=high)
    return Equilibrium("flat", donor=1, low=0.0, high=0.0)   # only r < 0 would help


# ----------------------------------------------------------------------------
# Transfers used for comparison and in the checks
# ----------------------------------------------------------------------------
def thm3_transfer(phi1, phi2, c1, c2):
    """Return the ESA -> ICT transfer of Theorem 3 (its conditions are not checked)."""
    if (c1 - c2) / (2 * math.sqrt(c1 * c2)) > math.sqrt(phi1 / phi2):
        return (c1 - c2) / 2 - (c1 + c2) / 2 * math.sqrt(phi1 / (phi1 + phi2))
    return 0.0


def thm4_transfer(phi1, phi2, c1, c2, tau):
    """Return the ESA -> ICT transfer of Theorem 4 (its conditions are not checked)."""
    xi = phi2 * (c1 + c2) ** 2 / (4 * phi1 * tau * tau)
    if (c1 + c2) / (2 * tau) > math.sqrt(phi1 * c2 / (phi2 * c1)):
        return (xi * c1 - c2) / (1 + xi)
    return 0.0


def city_optimal_transfer(phi1, phi2, c1, c2):
    """Return the net transfer that maximizes the agencies' joint payoff.

    It makes the budgets proportional to the layer values. This is usually not
    an equilibrium, because the donor would be better off giving less.
    """
    return (phi2 * c1 - phi1 * c2) / (phi1 + phi2)
