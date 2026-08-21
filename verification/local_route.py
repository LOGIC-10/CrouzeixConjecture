"""Numerical certificate audit for ``crouzeix_theorem_proof.tex``.

This script evaluates the proof's boundary kernel, Fourier moments, SOS
decomposition, singular-vector identities, and beta recurrence on the exact
same examples used by the Jin and Lorist--Schwenninger audit scripts.

Floating-point agreement is a falsification test, not a proof.
"""

from __future__ import annotations

import argparse
import json
from typing import Any

import numpy as np

from shared_examples import Example, build_examples


def _blaschke_polynomials(example: Example) -> tuple[np.poly1d, np.poly1d]:
    numerator = np.poly1d([1.0 + 0.0j])
    denominator = np.poly1d([1.0 + 0.0j])
    for zero in example.blaschke_zeros:
        numerator = np.polymul(numerator, np.poly1d([1.0, -zero]))
        denominator = np.polymul(
            denominator, np.poly1d([-np.conj(zero), 1.0])
        )
    numerator = np.poly1d(example.phase * numerator.c)
    return numerator, np.poly1d(denominator)


def audit_example(
    example: Example, samples: int = 2_048, max_power: int = 6
) -> dict[str, Any]:
    a = example.A
    n = a.shape[0]
    ident = np.eye(n, dtype=np.complex128)
    radius = example.domain_radius
    center = example.domain_center
    f_matrix = example.eval_matrix()
    numerator, denominator = _blaschke_polynomials(example)
    num_derivative = np.polyder(numerator)
    den_derivative = np.polyder(denominator)

    def blaschke(w: complex | np.ndarray) -> complex | np.ndarray:
        return np.polyval(numerator, w) / np.polyval(denominator, w)

    def blaschke_derivative(w: complex) -> complex:
        den = np.polyval(denominator, w)
        return complex(
            (
                np.polyval(num_derivative, w) * den
                - np.polyval(numerator, w) * np.polyval(den_derivative, w)
            )
            / den**2
        )

    angles = 2.0 * np.pi * np.arange(samples) / samples
    alphas = np.exp(1j * angles)
    h_values: list[np.ndarray] = []
    r_values: list[np.ndarray] = []
    e_values: list[np.ndarray] = []
    min_h_eigenvalue = float("inf")
    min_q_eigenvalue = float("inf")
    min_kappa = float("inf")
    sos_residual = 0.0

    for alpha in alphas:
        # ``np.poly1d`` drops leading zero coefficients, so monomial
        # Blaschke products can have numerator and denominator arrays of
        # different lengths.  Polynomial subtraction must align degrees.
        roots = np.roots(np.polysub(numerator, alpha * denominator))
        k_alpha = np.zeros((n, n), dtype=np.complex128)
        for root in roots:
            w = complex(root / abs(root))
            kappa_unit = float(np.real(w * blaschke_derivative(w) / blaschke(w)))
            min_kappa = min(min_kappa, kappa_unit / radius)
            zeta = center + radius * w
            normal = w
            kappa = kappa_unit / radius
            k_alpha += normal / kappa * np.linalg.inv(zeta * ident - a)

        h_alpha = (k_alpha + k_alpha.conj().T) / 2.0
        p_alpha = np.linalg.inv(ident - np.conj(alpha) * f_matrix)
        r_alpha = p_alpha - k_alpha
        c_alpha = alpha * ident - f_matrix
        e_alpha = ident - (
            np.conj(alpha) * f_matrix + alpha * f_matrix.conj().T
        ) / 2.0
        q_alpha = c_alpha.conj().T @ h_alpha @ c_alpha
        remainder = c_alpha.conj().T @ (
            (r_alpha + r_alpha.conj().T) / 2.0
        ) @ c_alpha
        sos_residual = max(
            sos_residual, float(np.linalg.norm(e_alpha - q_alpha - remainder, 2))
        )
        min_h_eigenvalue = min(
            min_h_eigenvalue, float(np.linalg.eigvalsh(h_alpha)[0])
        )
        min_q_eigenvalue = min(
            min_q_eigenvalue, float(np.linalg.eigvalsh(q_alpha)[0])
        )
        h_values.append(h_alpha)
        r_values.append(r_alpha)
        e_values.append(e_alpha)

    h_array = np.asarray(h_values)
    r_array = np.asarray(r_values)
    e_array = np.asarray(e_values)
    mass_residual = float(np.linalg.norm(np.mean(h_array, axis=0) - ident, 2))

    boundary_w = alphas
    boundary_z = center + radius * boundary_w
    boundary_b = np.asarray(blaschke(boundary_w))
    boundary_resolvents = np.asarray(
        [np.linalg.inv(zeta * ident - a) for zeta in boundary_z]
    )
    g: dict[int, np.ndarray] = {}
    moment_residual = 0.0
    r_positive_residual = 0.0
    r_negative_residual = 0.0
    symmetrized_norm_max = 0.0
    for power in range(1, max_power + 1):
        weights = radius * boundary_w * np.conj(boundary_b) ** power
        g[power] = np.mean(weights[:, None, None] * boundary_resolvents, axis=0)
        moment = np.mean(alphas[:, None, None] ** power * h_array, axis=0)
        target = (
            np.linalg.matrix_power(f_matrix, power) + g[power].conj().T
        ) / 2.0
        moment_residual = max(
            moment_residual, float(np.linalg.norm(moment - target, 2))
        )
        positive = np.mean(alphas[:, None, None] ** power * r_array, axis=0)
        negative = np.mean(
            np.conj(alphas)[:, None, None] ** power * r_array, axis=0
        )
        r_positive_residual = max(
            r_positive_residual, float(np.linalg.norm(positive, 2))
        )
        r_negative_residual = max(
            r_negative_residual,
            float(np.linalg.norm(negative + g[power], 2)),
        )
        symmetrized_norm_max = max(
            symmetrized_norm_max,
            float(
                np.linalg.norm(
                    np.linalg.matrix_power(f_matrix, power) + g[power].conj().T,
                    2,
                )
            ),
        )

    left_vectors, singular_values, right_adjoint = np.linalg.svd(f_matrix)
    lam = float(singular_values[0])
    y = left_vectors[:, 0]
    x = right_adjoint.conj().T[:, 0]
    singular_residual = max(
        float(np.linalg.norm(f_matrix @ x - lam * y)),
        float(np.linalg.norm(f_matrix.conj().T @ y - lam * x)),
    )
    beta = {
        power: float(
            np.real(
                x.conj()
                @ np.linalg.matrix_power(f_matrix, power)
                @ g[power]
                @ x
            )
        )
        for power in range(1, max_power + 1)
    }

    e_average_residual = 0.0
    three_pairing_residual = 0.0
    beta_form_residual = 0.0
    recurrence_min_slack = float("inf")
    d = lam - 1.0
    for order in range(1, max_power):
        v_values: list[np.ndarray] = []
        w_values: list[np.ndarray] = []
        for alpha in alphas:
            v = x.copy()
            for j in range(1, order + 1):
                v += (
                    np.conj(alpha) ** j
                    * np.linalg.matrix_power(f_matrix, j - 1)
                    @ y
                )
            v_values.append(v)
            w_values.append((alpha * ident - f_matrix) @ v)

        e_average = float(
            np.mean(
                [
                    np.real(v.conj() @ e_alpha @ v)
                    for v, e_alpha in zip(v_values, e_array)
                ]
            )
        )
        e_average_residual = max(e_average_residual, abs(e_average - (2.0 - lam)))
        integrated_r = np.mean(
            [
                w.conj() @ r_alpha @ w
                for w, r_alpha in zip(w_values, r_array)
            ]
        )
        f_power_y = np.linalg.matrix_power(f_matrix, order) @ y
        three_target = (
            d * (x.conj() @ g[1] @ y)
            + x.conj() @ g[order + 1] @ f_power_y
            - d * (y.conj() @ g[order] @ f_power_y)
        )
        three_pairing_residual = max(
            three_pairing_residual, float(abs(integrated_r - three_target))
        )
        beta_target = (
            d / lam * beta[1]
            + beta[order + 1] / lam
            - d * beta[order]
        )
        beta_form_residual = max(
            beta_form_residual, float(abs(np.real(integrated_r) - beta_target))
        )
        recurrence_rhs = (
            -lam * (lam - 2.0)
            - d * beta[1]
            + lam * d * beta[order]
        )
        recurrence_min_slack = min(
            recurrence_min_slack, float(recurrence_rhs - beta[order + 1])
        )

    common = example.summary(samples=max(samples, 4_096))
    return {
        **common,
        "route": "local_boundary_kernel_beta_recurrence",
        "route_value": lam,
        "route_residuals": {
            "minimum_kappa": min_kappa,
            "minimum_H_eigenvalue": min_h_eigenvalue,
            "minimum_Q_eigenvalue": min_q_eigenvalue,
            "mass_identity": mass_residual,
            "moment_identity": moment_residual,
            "R_nonnegative_modes": r_positive_residual,
            "R_negative_modes": r_negative_residual,
            "SOS_identity": sos_residual,
            "singular_pair": singular_residual,
            "E_average": e_average_residual,
            "three_pairing": three_pairing_residual,
            "beta_pairing": beta_form_residual,
            "recurrence_min_slack": recurrence_min_slack,
            "symmetrized_norm_max": symmetrized_norm_max,
            "max_companion_norm": max(float(np.linalg.norm(value, 2)) for value in g.values()),
        },
        "beta": beta,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=2_048)
    parser.add_argument("--max-power", type=int, default=6)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--name", action="append", default=[])
    args = parser.parse_args()
    selected = set(args.name)
    results = [
        audit_example(item, samples=args.samples, max_power=args.max_power)
        for item in build_examples()
        if not selected or item.name in selected
    ]
    if args.json:
        print(json.dumps(results, indent=2, sort_keys=True))
        return
    for result in results:
        residuals = result["route_residuals"]
        print(
            f"{result['name']}: value={result['route_value']:.12f}, "
            f"W-ratio={result['ratio']:.12f}, "
            f"max-id-residual={max(residuals[key] for key in ('mass_identity', 'moment_identity', 'SOS_identity', 'E_average', 'three_pairing')):.3e}, "
            f"min-H={residuals['minimum_H_eigenvalue']:.3e}"
        )


if __name__ == "__main__":
    main()
