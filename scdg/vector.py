"""NumPy versions of two functions of ``scdg.model``, for many budgets at once.

They return the same numbers as the scalar versions. The figures use them to
average over thousands of random transfers.
"""
import numpy as np

from scdg.model import TIE_TOLERANCE


def payoff_exact(n, v, d, tau):
    """Return agency payoffs (Eq. 9) for arrays of budgets ``d`` and ``tau``."""
    d, tau = np.broadcast_arrays(np.asarray(d, float), np.asarray(tau, float))
    phi = n * v
    weak, strong = np.minimum(d, tau), np.maximum(d, tau)
    ratio = np.divide(weak, strong, out=np.ones_like(weak), where=strong > 0)

    # np.select evaluates every branch for every element, so branches that do
    # not apply may divide by zero. Their values are never used.
    with np.errstate(divide="ignore", invalid="ignore"):
        beta = ratio / (1 - (n - 1) * ratio)
        beta = np.ceil(beta - 1e-9 * np.maximum(1, beta))   # see model.py
        weaker_side = phi * np.select(
            [ratio < 1 / n, ratio < 1 / (n - 1), ratio < 2 / n],
            [0 * ratio, (2 * beta - 2) / (beta * n * n), 2 / n - 2 / (n * n * ratio)],
            default=ratio / 2)
    return np.where(d > tau, phi - weaker_side, weaker_side)


def best_response(phi1, phi2, d1, d2, tau, tie_layer=2):
    """Return the TO's best splits ``(tau1, tau2)`` for arrays ``d1, d2 > 0``.

    See ``scdg.model.to_best_response`` for the formula and ``tie_layer``.
    """
    d1, d2 = np.broadcast_arrays(np.asarray(d1, float), np.asarray(d2, float))
    heat1, heat2 = phi1 * d2, phi2 * d1
    tie = np.abs(heat1 - heat2) <= TIE_TOLERANCE * np.maximum(heat1, heat2)
    layer2_hot = np.where(tie, tie_layer == 2, heat2 > heat1)

    # Rename the layers "cold" and "hot", split, and rename them back.
    phi_cold, phi_hot = np.where(layer2_hot, phi1, phi2), np.where(layer2_hot, phi2, phi1)
    d_cold, d_hot = np.where(layer2_hot, d1, d2), np.where(layer2_hot, d2, d1)
    delta = np.sqrt(phi_hot * d_cold * d_hot / phi_cold)
    with np.errstate(divide="ignore", invalid="ignore"):    # unused branches, as above
        sigma = np.sqrt(phi_hot * d_hot / (phi_cold * d_cold))
        tau_cold = np.select([tau <= delta, tau <= delta + d_cold],
                             [0 * d_cold, tau - delta],
                             default=tau / (1 + sigma))
    tau_hot = tau - tau_cold
    return np.where(layer2_hot, tau_cold, tau_hot), np.where(layer2_hot, tau_hot, tau_cold)
