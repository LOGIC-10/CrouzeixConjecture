#!/usr/bin/env python3
"""Numerical audit of the Shanmu Jin v4 completion/sampling route.

This is a floating-point audit, not a proof of Crouzeix's conjecture.
It implements the disk specialization of the two genuinely distinctive
parts of Jin's v4 manuscript:

* the positive double-layer/Cayley completion (Section 4), and
* the scaled-conjugate-eigenvalue sampling and two-Gramian certificate
  in the positive-real completion theorem (Section 3).

Primary source inspected:
  https://github.com/jinshanmu/CrouzeixConjecture
  preprint/the_numerical_range_is_a_2_spectral_set_v4.tex
  repository commit f9d5c8d39bece41ceedf6346ef50ad1fb393260e
  source SHA-256 27f77d75a02faa39a613e18a6b52f3548195b73ceee4996ced38f54319a00315

The exact Jordan extremizers do not have simple spectrum.  In those cases
the manuscript itself reaches the matrix by a simple-spectrum limit.  This
audit mirrors that step with a deterministic, norm-controlled perturbation,
reports the perturbation distance and the convergence of ||f(B_eps)||, and
runs the full completion certificate on the smallest perturbation.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Callable

import numpy as np
from numpy.typing import NDArray


ComplexArray = NDArray[np.complex128]
RealArray = NDArray[np.float64]
TAU = 0.5
ROUTE_NAME = "shanmu_jin_v4_completion"
SOURCE_COMMIT = "f9d5c8d39bece41ceedf6346ef50ad1fb393260e"
SOURCE_SHA256 = "27f77d75a02faa39a613e18a6b52f3548195b73ceee4996ced38f54319a00315"


def _hermitian(a: ComplexArray) -> ComplexArray:
    return (a + a.conj().T) / 2.0


def _min_eig(a: ComplexArray) -> float:
    return float(np.linalg.eigvalsh(_hermitian(a))[0])


def _opnorm(a: ComplexArray) -> float:
    return float(np.linalg.norm(a, 2))


def _rel(residual: ComplexArray, reference: ComplexArray | None = None) -> float:
    denominator = 1.0 if reference is None else max(1.0, _opnorm(reference))
    return _opnorm(residual) / denominator


def _off_diagonal(a: ComplexArray) -> ComplexArray:
    return a - np.diag(np.diag(a))


def _finite_or_none(value: float) -> float | None:
    return float(value) if np.isfinite(value) else None


def _field(example: Any, key: str, default: Any = None) -> Any:
    if isinstance(example, dict):
        return example.get(key, default)
    return getattr(example, key, default)


def _make_evaluators(
    example: Any,
) -> tuple[Callable[[complex | ComplexArray], complex | ComplexArray], Callable[[ComplexArray], ComplexArray]]:
    scalar_method = _field(example, "eval_scalar")
    matrix_method = _field(example, "eval_matrix")
    if callable(scalar_method) and callable(matrix_method):
        return scalar_method, lambda a: np.asarray(matrix_method(a), dtype=np.complex128)

    center = complex(_field(example, "domain_center", 0.0 + 0.0j))
    radius = float(_field(example, "domain_radius"))
    phase = complex(_field(example, "phase", 1.0 + 0.0j))
    zeros = tuple(complex(z) for z in _field(example, "blaschke_zeros", ()))
    coeffs = _field(example, "coeffs")

    if zeros:
        def scalar(z: complex | ComplexArray) -> complex | ComplexArray:
            w = (np.asarray(z) - center) / radius
            value = np.ones_like(w, dtype=np.complex128) * phase
            for zero in zeros:
                value *= (w - zero) / (1.0 - np.conj(zero) * w)
            return complex(value) if np.ndim(value) == 0 else value

        def matrix(a: ComplexArray) -> ComplexArray:
            ident = np.eye(a.shape[0], dtype=np.complex128)
            w = (a - center * ident) / radius
            value = phase * ident
            for zero in zeros:
                value = value @ (w - zero * ident) @ np.linalg.inv(
                    ident - np.conj(zero) * w
                )
            return value

        return scalar, matrix

    if coeffs is None:
        raise ValueError("example supplies neither evaluators, Blaschke zeros, nor coefficients")
    ascending = np.asarray(coeffs, dtype=np.complex128)

    def polynomial_scalar(z: complex | ComplexArray) -> complex | ComplexArray:
        value = np.polynomial.polynomial.polyval(z, ascending)
        return complex(value) if np.ndim(value) == 0 else value

    def polynomial_matrix(a: ComplexArray) -> ComplexArray:
        ident = np.eye(a.shape[0], dtype=np.complex128)
        value = np.zeros_like(a)
        for coefficient in ascending[::-1]:
            value = value @ a + coefficient * ident
        return value

    return polynomial_scalar, polynomial_matrix


def _load_examples() -> tuple[list[Any], Callable[[ComplexArray, int], tuple[float, float]]]:
    script_dir = Path(__file__).resolve().parent
    if str(script_dir) not in sys.path:
        sys.path.insert(0, str(script_dir))
    from shared_examples import build_examples, numerical_radius_data

    return list(build_examples()), numerical_radius_data


def _eigen_data(a: ComplexArray) -> tuple[ComplexArray, ComplexArray, float, float]:
    eigenvalues, eigenvectors = np.linalg.eig(a)
    order = np.lexsort((eigenvalues.imag, eigenvalues.real))
    eigenvalues = eigenvalues[order]
    eigenvectors = eigenvectors[:, order]
    eigenvectors /= np.linalg.norm(eigenvectors, axis=0, keepdims=True)
    gaps = [
        abs(eigenvalues[i] - eigenvalues[j])
        for i in range(len(eigenvalues))
        for j in range(i)
    ]
    minimum_gap = float(min(gaps)) if gaps else float("inf")
    condition = float(np.linalg.cond(eigenvectors))
    return eigenvalues, eigenvectors, minimum_gap, condition


def _splitting_direction(n: int) -> ComplexArray:
    """A deterministic small cyclic perturbation, normalized in operator norm."""

    direction = np.zeros((n, n), dtype=np.complex128)
    direction[-1, 0] = 1.0
    diagonal = np.linspace(-1.0, 1.0, n)
    direction[np.diag_indices(n)] = 0.037 * (1.0 + 0.23j) * diagonal
    return direction / _opnorm(direction)


def _choose_auxiliary(
    a: ComplexArray,
    center: complex,
    radius: float,
    radius_data: Callable[[ComplexArray, int], tuple[float, float]],
) -> tuple[ComplexArray, list[dict[str, float]], dict[str, float]]:
    """Choose the simple-spectrum B used by Jin's completion theorem."""

    _, _, original_gap, original_condition = _eigen_data(a)
    scale = max(1.0, _opnorm(a), radius)
    already_stable = original_gap > 1e-9 * scale and original_condition < 1e5
    if already_stable:
        return a.copy(), [], {
            "auxiliary_perturbation_norm": 0.0,
            "original_eigenbasis_condition": _finite_or_none(original_condition),
            "original_minimum_eigenvalue_gap": original_gap,
        }

    ident = np.eye(a.shape[0], dtype=np.complex128)
    _, radius_upper = radius_data(a - center * ident, 16_384)
    strict_slack = radius - radius_upper
    if strict_slack <= 0.0:
        raise ValueError(
            f"outer disk has no resolved strict collar (radius-upper={strict_slack:.3e})"
        )

    base_amplitude = min(1e-4 * radius, 0.05 * strict_slack)
    direction = _splitting_direction(a.shape[0])
    stages: list[dict[str, float]] = []
    chosen = a.copy()
    for multiplier in (4.0, 2.0, 1.0):
        amplitude = multiplier * base_amplitude
        b = a + amplitude * direction
        _, _, gap, condition = _eigen_data(b)
        stages.append(
            {
                "perturbation_norm": _opnorm(b - a),
                "minimum_eigenvalue_gap": gap,
                "eigenbasis_condition": condition,
            }
        )
        if multiplier == 1.0:
            chosen = b

    return chosen, stages, {
        "auxiliary_perturbation_norm": _opnorm(chosen - a),
        "original_eigenbasis_condition": _finite_or_none(original_condition),
        "original_minimum_eigenvalue_gap": original_gap,
        "resolved_disk_slack": strict_slack,
    }


def _disk_layer(
    b: ComplexArray,
    center: complex,
    radius: float,
    quadrature: int,
) -> dict[str, ComplexArray | RealArray | float]:
    n = b.shape[0]
    ident = np.eye(n, dtype=np.complex128)
    angles = 2.0 * np.pi * np.arange(quadrature) / quadrature
    normals = np.exp(1j * angles)
    boundary = center + radius * normals
    resolvents = np.linalg.inv(boundary[:, None, None] * ident[None, :, :] - b)
    first_layer = (
        radius
        / (2.0 * np.pi)
        * normals[:, None, None]
        * resolvents
    )
    second_layer = (
        radius
        / (2.0 * np.pi)
        * np.conj(normals)[:, None, None]
        * resolvents.conj().transpose(0, 2, 1)
    )
    density = first_layer + second_layer
    step = 2.0 * np.pi / quadrature
    return {
        "boundary": boundary,
        "first_layer": first_layer,
        "density": density,
        "step": step,
    }


def _audit_certificate(example: Any, quadrature: int) -> dict[str, Any]:
    name = str(_field(example, "name"))
    a = np.asarray(_field(example, "A"), dtype=np.complex128)
    center = complex(_field(example, "domain_center", 0.0 + 0.0j))
    radius = float(_field(example, "domain_radius"))
    scalar_f, matrix_f = _make_evaluators(example)
    examples_module = sys.modules["shared_examples"]
    radius_data = getattr(examples_module, "numerical_radius_data")

    target = matrix_f(a)
    matrix_norm = _opnorm(target)
    boundary_sup_method = _field(example, "boundary_sup")
    if callable(boundary_sup_method):
        boundary_sup = float(boundary_sup_method(samples=8_192))
    else:
        boundary_sup = float(_field(example, "boundary_sup", 1.0))

    b, limit_stages, auxiliary_meta = _choose_auxiliary(
        a, center, radius, radius_data
    )
    for stage, multiplier in zip(limit_stages, (4.0, 2.0, 1.0)):
        if auxiliary_meta["auxiliary_perturbation_norm"] > 0.0:
            direction = (b - a) / auxiliary_meta["auxiliary_perturbation_norm"]
            stage_b = a + stage["perturbation_norm"] * direction
            stage_norm = _opnorm(matrix_f(stage_b))
            stage["function_norm"] = stage_norm
            stage["target_norm_gap"] = abs(stage_norm - matrix_norm)

    beta, s, eigen_gap, eigen_condition = _eigen_data(b)
    sinv = np.linalg.inv(s)
    lambdas = np.asarray(scalar_f(beta), dtype=np.complex128)
    t_diagonal = s @ np.diag(lambdas) @ sinv
    t_direct = matrix_f(b)
    n = b.shape[0]
    ident = np.eye(n, dtype=np.complex128)
    g = _hermitian(s.conj().T @ s)

    layer = _disk_layer(b, center, radius, quadrature)
    boundary = np.asarray(layer["boundary"])
    first_layer = np.asarray(layer["first_layer"])
    density = np.asarray(layer["density"])
    step = float(layer["step"])
    boundary_values = np.asarray(scalar_f(boundary), dtype=np.complex128)

    def integrate(values: ComplexArray) -> ComplexArray:
        return step * np.einsum("k,kij->ij", values, density, optimize=True)

    def phi(values: ComplexArray) -> ComplexArray:
        return 0.5 * integrate(values)

    def h_of(w: complex) -> ComplexArray:
        cayley = (1.0 + w * boundary_values) / (1.0 - w * boundary_values)
        return phi(cayley)

    def companion(w: complex) -> ComplexArray:
        cayley = (1.0 + w * boundary_values) / (1.0 - w * boundary_values)
        return step * np.einsum(
            "k,kij->ij", np.conj(cayley), first_layer, optimize=True
        )

    mass = step * np.sum(density, axis=0)
    density_minimum = min(_min_eig(item) for item in density)
    first_moment = step * np.einsum(
        "k,kij->ij", boundary_values, first_layer, optimize=True
    )
    second_moment = step * np.einsum(
        "k,kij->ij", boundary_values**2, first_layer, optimize=True
    )

    h_test_points = (
        0.0 + 0.0j,
        0.23 * np.exp(0.41j),
        0.61 * np.exp(-0.77j),
        0.83 * np.exp(1.13j),
    )
    h_real_minimum = float("inf")
    h_zero_residual = _rel(h_of(0.0) - ident, ident)
    companion_identity_residual = 0.0
    adjoint_algebra_residual = 0.0
    completion_nontriviality = 0.0
    s_star = s.conj().T
    s_star_inverse = np.linalg.inv(s_star)
    for w in h_test_points:
        h_value = h_of(w)
        h_real_minimum = min(h_real_minimum, _min_eig(h_value))
        inverse = np.linalg.inv(ident - w * t_diagonal)
        cayley_matrix = (ident + w * t_diagonal) @ inverse
        c_value = companion(w)
        companion_identity_residual = max(
            companion_identity_residual,
            _rel(2.0 * h_value - cayley_matrix - c_value.conj().T, h_value),
        )
        defect = h_value - inverse
        theta = s_star @ defect @ s_star_inverse
        adjoint_algebra_residual = max(
            adjoint_algebra_residual,
            _rel(_off_diagonal(theta), theta),
        )
        if abs(w) > 0.0:
            completion_nontriviality = max(completion_nontriviality, _opnorm(defect))

    lambda_outer = np.conj(lambdas)[:, None] * lambdas[None, :]
    p = g / (1.0 - TAU**2 * lambda_outer)
    q = g / (1.0 - TAU * lambda_outer)
    p = _hermitian(p)
    q = _hermitian(q)
    y = _hermitian(q - p)

    # Jin's compensating origin vector cancels every unknown diagonal
    # correction Psi at once.  The operator form tests all u simultaneously.
    v_operator = -np.linalg.solve(g, p)
    cancellation = g @ v_operator + p
    cancellation_residual = _rel(cancellation, p)

    sample_points = np.concatenate(
        (np.asarray([0.0 + 0.0j]), TAU * np.conj(lambdas))
    )
    h_tilde = [s_star @ h_of(complex(w)) @ s for w in sample_points]
    block_kernel = np.zeros(((n + 1) * n, (n + 1) * n), dtype=np.complex128)
    for i, wi in enumerate(sample_points):
        for j, wj in enumerate(sample_points):
            block = (h_tilde[i] + h_tilde[j].conj().T) / (
                1.0 - wi * np.conj(wj)
            )
            block_kernel[i * n : (i + 1) * n, j * n : (j + 1) * n] = block

    graph = np.zeros(((n + 1) * n, n), dtype=np.complex128)
    graph[:n, :] = v_operator
    for i in range(n):
        graph[(i + 1) * n + i, i] = 1.0
    sampled_graph = _hermitian(graph.conj().T @ block_kernel @ graph)

    m_block = 2.0 * p + 4.0 * TAU / (1.0 - TAU) * y
    r_zero = 2.0 * (1.0 - TAU) * g + 2.0 * TAU * q
    pre_gramian = _hermitian(
        m_block
        - r_zero @ np.linalg.solve(g, p)
        - p @ np.linalg.solve(g, r_zero)
        + 2.0 * p @ np.linalg.solve(g, p)
    )
    sampled_graph_match = _rel(sampled_graph - pre_gramian, pre_gramian)

    g_eigenvalues, g_eigenvectors = np.linalg.eigh(g)
    if g_eigenvalues[0] <= 0.0:
        raise np.linalg.LinAlgError("computed eigenbasis Gram matrix is not positive")
    g_half = (
        g_eigenvectors
        @ np.diag(np.sqrt(g_eigenvalues))
        @ g_eigenvectors.conj().T
    )
    g_inverse_half = (
        g_eigenvectors
        @ np.diag(1.0 / np.sqrt(g_eigenvalues))
        @ g_eigenvectors.conj().T
    )
    t_balanced = g_half @ np.diag(lambdas) @ g_inverse_half
    p_hat = _hermitian(g_inverse_half @ p @ g_inverse_half)
    q_hat = _hermitian(g_inverse_half @ q @ g_inverse_half)
    y_hat = _hermitian(q_hat - p_hat)

    p_series = ident.copy()
    q_series = ident.copy()
    power = ident.copy()
    for k in range(1, 121):
        power = power @ t_balanced
        square = power.conj().T @ power
        p_series += TAU ** (2 * k) * square
        q_series += TAU**k * square

    p_series_residual = _rel(p_series - p_hat, p_hat)
    q_series_residual = _rel(q_series - q_hat, q_hat)

    ordered_gramian = _hermitian(
        y_hat - (1.0 - TAU) / TAU * (p_hat - ident)
    )
    yhat_inequality = _hermitian(
        2.0 / (1.0 - TAU) * y_hat
        - y_hat @ p_hat
        - p_hat @ y_hat
        + (1.0 - 2.0 * TAU) / TAU * (p_hat @ p_hat - p_hat)
    )
    first_term_defect = _hermitian(
        p_hat - ident - TAU**2 * t_balanced.conj().T @ t_balanced
    )

    # Evaluate the unknown-diagonal correction at the manuscript's sampled
    # points and explicitly verify that its quadratic contribution vanishes.
    rng = np.random.default_rng(20260821 + n)
    u = rng.normal(size=n) + 1j * rng.normal(size=n)
    u /= np.linalg.norm(u)
    v = v_operator @ u
    parenthesis = g @ v + p @ u
    psi_samples = np.zeros(n, dtype=np.complex128)
    for i, wi in enumerate(sample_points[1:]):
        h_value = h_of(complex(wi))
        defect = h_value - np.linalg.inv(ident - wi * t_diagonal)
        theta = s_star @ defect @ s_star_inverse
        psi_samples[i] = theta[i, i]  # tau=1/2, hence Theta(0)=0.
    theta_contribution = 2.0 * float(
        np.real(np.sum(np.conj(u) * psi_samples * parenthesis))
    )

    auxiliary_norm = _opnorm(t_direct)
    residuals = {
        "disk_boundary_modulus_residual": float(
            np.max(np.abs(np.abs(boundary_values) - 1.0))
        ),
        "double_layer_mass_relative": _rel(mass - 2.0 * ident, 2.0 * ident),
        "double_layer_density_min_eigenvalue": density_minimum,
        "cauchy_first_moment_relative": _rel(first_moment - t_direct, t_direct),
        "cauchy_second_moment_relative": _rel(
            second_moment - t_direct @ t_direct, t_direct @ t_direct
        ),
        "H_zero_relative": h_zero_residual,
        "H_real_part_min_eigenvalue": h_real_minimum,
        "cayley_companion_identity_relative": companion_identity_residual,
        "adjoint_algebra_off_diagonal_relative": adjoint_algebra_residual,
        "completion_defect_norm_nontriviality": completion_nontriviality,
        "diagonal_functional_calculus_relative": _rel(t_diagonal - t_direct, t_direct),
        "sampling_cancellation_relative": cancellation_residual,
        "theta_contribution_absolute": abs(theta_contribution),
        "sampled_graph_match_relative": sampled_graph_match,
        "sampled_graph_min_eigenvalue": _min_eig(sampled_graph),
        "P_gramian_series_relative": p_series_residual,
        "Q_gramian_series_relative": q_series_residual,
        "ordered_gramian_min_eigenvalue": _min_eig(ordered_gramian),
        "Yhat_inequality_min_eigenvalue": _min_eig(yhat_inequality),
        "P_lower_bound_min_eigenvalue": _min_eig(p_hat - ident),
        "P_upper_bound_min_eigenvalue": _min_eig(2.0 * ident - p_hat),
        "first_nonconstant_term_min_eigenvalue": _min_eig(first_term_defect),
        "theorem_norm_margin": 2.0 - auxiliary_norm,
        "target_limit_gap": abs(auxiliary_norm - matrix_norm),
    }

    tolerance = 2e-7 * max(1.0, eigen_condition / 1e3)
    passed = bool(
        residuals["double_layer_mass_relative"] < 2e-8
        and residuals["cauchy_first_moment_relative"] < 2e-8
        and residuals["cauchy_second_moment_relative"] < 2e-8
        and residuals["cayley_companion_identity_relative"] < 5e-8
        and residuals["adjoint_algebra_off_diagonal_relative"] < tolerance
        and residuals["sampling_cancellation_relative"] < tolerance
        and residuals["sampled_graph_match_relative"] < 5.0 * tolerance
        and residuals["double_layer_density_min_eigenvalue"] > -tolerance
        and residuals["H_real_part_min_eigenvalue"] > -tolerance
        and residuals["sampled_graph_min_eigenvalue"] > -5.0 * tolerance
        and residuals["ordered_gramian_min_eigenvalue"] > -tolerance
        and residuals["Yhat_inequality_min_eigenvalue"] > -5.0 * tolerance
        and residuals["P_lower_bound_min_eigenvalue"] > -tolerance
        and residuals["P_upper_bound_min_eigenvalue"] > -5.0 * tolerance
        and residuals["first_nonconstant_term_min_eigenvalue"] > -5.0 * tolerance
        and auxiliary_norm <= 2.0 + tolerance
    )

    result = {
        "name": name,
        "boundary_sup": boundary_sup,
        "matrix_norm": matrix_norm,
        "ratio": matrix_norm / boundary_sup,
        "domain_sup": 1.0,
        "domain_normalized_norm": matrix_norm,
        "auxiliary_domain_normalized_norm": auxiliary_norm,
        "auxiliary_eigenbasis_condition": eigen_condition,
        "auxiliary_minimum_eigenvalue_gap": eigen_gap,
        "auxiliary_metadata": auxiliary_meta,
        "simple_spectrum_limit": limit_stages,
        "route_residuals": residuals,
        "passed": passed,
    }
    return result


def _compact_print(report: dict[str, Any]) -> None:
    print("Shanmu Jin v4 positive-real completion route")
    print(f"source commit: {report['source']['commit']}")
    print(
        "Checks: disk double layer -> Cayley completion -> adjoint-algebra "
        "defect -> scaled eigenvalue samples -> ordered Gramians"
    )
    for item in report["examples"]:
        r = item["route_residuals"]
        status = "PASS" if item["passed"] else "FAIL"
        print(
            f"{status:4s}  {item['name']:<36s} "
            f"ratio={item['ratio']:.12f}  "
            f"||f(A)||={item['matrix_norm']:.12f}  "
            f"||f(B)||={item['auxiliary_domain_normalized_norm']:.12f}  "
            f"mass={r['double_layer_mass_relative']:.2e}  "
            f"alg={r['adjoint_algebra_off_diagonal_relative']:.2e}  "
            f"graph={r['sampled_graph_match_relative']:.2e}  "
            f"Ymin={r['Yhat_inequality_min_eigenvalue']:.2e}"
        )
    print(
        f"overall={'PASS' if report['passed'] else 'FAIL'}; "
        "PASS means all finite floating-point certificates met their stated tolerances."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--quadrature",
        type=int,
        default=4096,
        help="number of periodic trapezoidal nodes on the disk boundary",
    )
    parser.add_argument(
        "--example",
        action="append",
        default=[],
        help="run only a named example (repeatable)",
    )
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    args = parser.parse_args()
    if args.quadrature < 256:
        parser.error("--quadrature must be at least 256")

    examples, _ = _load_examples()
    if args.example:
        requested = set(args.example)
        examples = [item for item in examples if str(_field(item, "name")) in requested]
        missing = requested - {str(_field(item, "name")) for item in examples}
        if missing:
            parser.error(f"unknown example(s): {', '.join(sorted(missing))}")

    results = [_audit_certificate(example, args.quadrature) for example in examples]
    report = {
        "route": ROUTE_NAME,
        "source": {
            "url": "https://github.com/jinshanmu/CrouzeixConjecture",
            "file": "preprint/the_numerical_range_is_a_2_spectral_set_v4.tex",
            "commit": SOURCE_COMMIT,
            "sha256": SOURCE_SHA256,
        },
        "quadrature_nodes": args.quadrature,
        "examples": results,
        "passed": all(item["passed"] for item in results),
        "scope": {
            "tested": [
                "disk double-layer density positivity and mass two",
                "first two Cauchy moments",
                "Cayley H positive real part and companion identity",
                "adjoint-algebra diagonal defect in the auxiliary eigenbasis",
                "origin-sample cancellation and sampled Herglotz graph",
                "two Gramian series, their order, and the final norm margin",
                "simple-spectrum convergence for ill-conditioned/Jordan examples",
            ],
            "not_tested": [
                "universal quantification over all matrices and holomorphic functions",
                "the analytic limiting and outer-approximation theorems",
                "exact arithmetic or Lean/kernel-level formal verification",
                "logical independence from shared input examples and final direct norms",
            ],
        },
    }
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, allow_nan=False))
    else:
        _compact_print(report)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
