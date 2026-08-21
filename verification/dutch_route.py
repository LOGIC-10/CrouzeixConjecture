#!/usr/bin/env python3
"""Numerical audit of Lorist--Schwenninger, arXiv:2608.03841v2.

The script specializes the double-layer construction in Theorem 3 to the
circular domains supplied by ``shared_examples.py``.  It then audits the
hypotheses and every scalar identity used in Lemma 1, including equations
(3) and (4) of the paper.

This is a floating-point stress test, not a proof.  In particular, the
boundary integrals are periodic trapezoidal quadratures and only finitely
many powers are tested.
"""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable, Iterable, Optional

import numpy as np
from numpy.typing import NDArray


ComplexArray = NDArray[np.complex128]
RealArray = NDArray[np.float64]


LIMITATIONS = [
    "Finite periodic trapezoidal quadrature cannot certify the boundary integrals exactly.",
    "Only the requested finite range of powers is tested; uniform boundedness for all n remains analytic.",
    "The audit is specialized to circular outer domains and does not test arbitrary smooth convex domains.",
    "Numerical-range boundary suprema used in the displayed Crouzeix ratio are sampled diagnostics, not certificates.",
    "Residuals are measured in double-precision floating point and can be affected by nearly singular resolvents.",
]


def _field(obj: Any, name: str, default: Any = None) -> Any:
    if isinstance(obj, dict):
        return obj.get(name, default)
    return getattr(obj, name, default)


def _complex_array(value: Any) -> ComplexArray:
    return np.asarray(value, dtype=np.complex128)


def _matrix_norm(value: ComplexArray) -> float:
    return float(np.linalg.norm(value, 2))


def _vector_norm_sq(value: ComplexArray) -> float:
    return float(np.vdot(value, value).real)


def _relative_residual(error: float, *scales: float) -> float:
    return float(error / (1.0 + sum(abs(float(scale)) for scale in scales)))


def _encode_complex_array(value: ComplexArray) -> list[Any]:
    array = np.asarray(value, dtype=np.complex128)
    return np.stack((array.real, array.imag), axis=-1).tolist()


def _call_scalar_function(example: Any, points: ComplexArray) -> ComplexArray:
    evaluator = _field(example, "eval_scalar")
    if evaluator is None:
        coeffs = _field(example, "coeffs")
        if coeffs is None:
            raise ValueError("example has neither eval_scalar nor polynomial coeffs")
        return np.polynomial.polynomial.polyval(points, _complex_array(coeffs))
    try:
        values = evaluator(points)
        array = np.asarray(values, dtype=np.complex128)
        if array.shape == points.shape:
            return array
    except (TypeError, ValueError):
        pass
    return np.asarray([evaluator(complex(point)) for point in points], dtype=np.complex128)


def _call_matrix_function(example: Any, matrix: ComplexArray) -> ComplexArray:
    evaluator = _field(example, "eval_matrix")
    if evaluator is not None:
        try:
            return _complex_array(evaluator(matrix))
        except TypeError:
            return _complex_array(evaluator())
    coeffs = _field(example, "coeffs")
    if coeffs is None:
        raise ValueError("example has neither eval_matrix nor polynomial coeffs")
    ident = np.eye(matrix.shape[0], dtype=np.complex128)
    result = np.zeros_like(matrix)
    for coefficient in reversed(_complex_array(coeffs)):
        result = result @ matrix + coefficient * ident
    return result


def _boundary_supremum(example: Any, samples: int) -> float:
    method = _field(example, "boundary_sup")
    if callable(method):
        try:
            return float(method(samples=samples))
        except TypeError:
            return float(method())
    exact = _field(example, "exact_boundary_sup")
    if exact is not None:
        return float(exact)
    return float(_field(example, "boundary_sup", 1.0))


@dataclass
class CircularDoubleLayer:
    """Quadrature data for the operator-valued double layer on one circle."""

    center: complex
    radius: float
    points: ComplexArray
    normals: ComplexArray
    function_values: ComplexArray
    resolvents: ComplexArray
    densities: ComplexArray
    density_roots: ComplexArray
    ds_weight: float
    min_density_eigenvalue: float
    density_clipping_norm: float

    @classmethod
    def build(
        cls,
        matrix: ComplexArray,
        center: complex,
        radius: float,
        evaluator: Callable[[ComplexArray], ComplexArray],
        quadrature_points: int,
    ) -> "CircularDoubleLayer":
        if radius <= 0.0:
            raise ValueError("domain_radius must be positive")
        if quadrature_points < 16:
            raise ValueError("at least 16 quadrature points are required")

        dimension = matrix.shape[0]
        ident = np.eye(dimension, dtype=np.complex128)
        angles = 2.0 * np.pi * np.arange(quadrature_points) / quadrature_points
        normals = np.exp(1j * angles)
        points = center + radius * normals
        function_values = evaluator(points)
        resolvents = np.empty(
            (quadrature_points, dimension, dimension), dtype=np.complex128
        )
        densities = np.empty_like(resolvents)
        density_roots = np.empty_like(resolvents)
        min_eigenvalue = np.inf
        clipping_sq = 0.0

        for index, (normal, point) in enumerate(zip(normals, points)):
            resolvent = np.linalg.solve(point * ident - matrix, ident)
            layer = normal * resolvent
            density = (layer + layer.conj().T) / (2.0 * np.pi)
            density = (density + density.conj().T) / 2.0
            eigenvalues, eigenvectors = np.linalg.eigh(density)
            min_eigenvalue = min(min_eigenvalue, float(eigenvalues[0]))
            clipped = np.maximum(eigenvalues, 0.0)
            clipping_sq += float(np.sum(np.minimum(eigenvalues, 0.0) ** 2))
            positive_density = (eigenvectors * clipped) @ eigenvectors.conj().T
            root = (eigenvectors * np.sqrt(clipped)) @ eigenvectors.conj().T
            resolvents[index] = resolvent
            densities[index] = positive_density
            density_roots[index] = root

        return cls(
            center=center,
            radius=radius,
            points=points,
            normals=normals,
            function_values=np.asarray(function_values, dtype=np.complex128),
            resolvents=resolvents,
            densities=densities,
            density_roots=density_roots,
            ds_weight=2.0 * np.pi * radius / quadrature_points,
            min_density_eigenvalue=float(min_eigenvalue),
            density_clipping_norm=float(np.sqrt(clipping_sq)),
        )

    def v_star_v(self) -> ComplexArray:
        return 0.5 * self.ds_weight * np.sum(self.densities, axis=0)

    def phi(self, power: int) -> ComplexArray:
        weights = self.function_values**power
        return 0.5 * self.ds_weight * np.sum(
            weights[:, None, None] * self.densities, axis=0
        )

    def v_star_q_star_power_v(self, power: int) -> ComplexArray:
        weights = np.conj(self.function_values) ** power
        return 0.5 * self.ds_weight * np.sum(
            weights[:, None, None] * self.densities, axis=0
        )

    def alpha_at_matrix(self, power: int) -> ComplexArray:
        """Cauchy transform of conjugate f^power, evaluated at A."""

        weights = (
            np.conj(self.function_values) ** power * self.normals
        )
        return self.radius / len(self.points) * np.sum(
            weights[:, None, None] * self.resolvents, axis=0
        )

    def v_blocks(self, vector: ComplexArray) -> ComplexArray:
        factor = np.sqrt(self.ds_weight / 2.0)
        return factor * np.einsum("kij,j->ki", self.density_roots, vector)

    def v_star_q_star_power_blocks(
        self, blocks: ComplexArray, power: int
    ) -> ComplexArray:
        factor = np.sqrt(self.ds_weight / 2.0)
        weighted = (np.conj(self.function_values) ** power)[:, None] * blocks
        return factor * np.sum(
            np.einsum("kij,kj->ki", self.density_roots, weighted), axis=0
        )


def _numerical_radius_upper_diagnostic(
    matrix: ComplexArray, center: complex, samples: int = 4096
) -> tuple[float, float]:
    shifted = matrix - center * np.eye(matrix.shape[0], dtype=np.complex128)
    maximum = -np.inf
    for angle in 2.0 * np.pi * np.arange(samples) / samples:
        rotated = np.exp(-1j * angle) * shifted
        hermitian = (rotated + rotated.conj().T) / 2.0
        maximum = max(maximum, float(np.linalg.eigvalsh(hermitian)[-1]))
    lipschitz_upper = maximum + _matrix_norm(shifted) * np.pi / samples
    return float(maximum), float(lipschitz_upper)


def audit_example(
    example: Any,
    powers: int = 12,
    quadrature_points: int = 2048,
    boundary_samples: int = 8192,
    include_arrays: bool = False,
) -> dict[str, Any]:
    """Audit one shared example and return a JSON-serializable record."""

    if powers < 2:
        raise ValueError("powers must be at least 2")
    name = str(_field(example, "name", "unnamed"))
    matrix = _complex_array(_field(example, "A"))
    if matrix.ndim != 2 or matrix.shape[0] != matrix.shape[1]:
        raise ValueError(f"{name}: A must be square")
    center = complex(_field(example, "domain_center", 0.0 + 0.0j))
    radius = float(_field(example, "domain_radius"))
    scalar_evaluator = lambda points: _call_scalar_function(example, points)
    double_layer = CircularDoubleLayer.build(
        matrix,
        center,
        radius,
        scalar_evaluator,
        quadrature_points,
    )

    t_matrix = _call_matrix_function(example, matrix)
    singular_u, singular_values, singular_vh = np.linalg.svd(t_matrix)
    del singular_u
    kappa = float(singular_values[0])
    x = singular_vh.conj().T[:, 0]
    dimension = matrix.shape[0]
    ident = np.eye(dimension, dtype=np.complex128)
    top_singular_error = _matrix_norm(
        (t_matrix.conj().T @ t_matrix - kappa**2 * ident)
        @ np.outer(x, x.conj())
    )

    t_powers = [ident]
    t_star_powers = [ident]
    for _ in range(powers + 1):
        t_powers.append(t_powers[-1] @ t_matrix)
        t_star_powers.append(t_star_powers[-1] @ t_matrix.conj().T)

    e_matrices: list[ComplexArray] = []
    alpha_matrices: list[ComplexArray] = []
    m_values: list[float] = []
    e_norms: list[float] = []
    t_power_norms: list[float] = []
    commutator_residuals: list[float] = []
    identity_residuals: list[float] = []
    phi_identity_residuals: list[float] = []

    for power in range(1, powers + 2):
        t_star_power = t_star_powers[power]
        moment = double_layer.v_star_q_star_power_v(power)
        e_matrix = 2.0 * moment - t_star_power
        alpha_matrix = double_layer.alpha_at_matrix(power)
        phi_form = 2.0 * double_layer.phi(power).conj().T - t_star_power
        e_matrices.append(e_matrix)
        alpha_matrices.append(alpha_matrix)
        e_norm = _matrix_norm(e_matrix)
        alpha_norm = _matrix_norm(alpha_matrix)
        commutator = e_matrix @ t_matrix - t_matrix @ e_matrix
        identity_error = _matrix_norm(e_matrix - alpha_matrix)
        phi_error = _matrix_norm(e_matrix - phi_form)
        e_norms.append(e_norm)
        t_power_norms.append(_matrix_norm(t_powers[power]))
        commutator_residuals.append(
            _relative_residual(
                _matrix_norm(commutator), e_norm * kappa
            )
        )
        identity_residuals.append(
            _relative_residual(identity_error, e_norm, alpha_norm)
        )
        phi_identity_residuals.append(
            _relative_residual(phi_error, e_norm, _matrix_norm(phi_form))
        )
        m_value = float(
            np.vdot(x, e_matrix @ t_powers[power] @ x).real
        )
        m_values.append(m_value)

    vx_blocks = double_layer.v_blocks(x)
    vtx_blocks = double_layer.v_blocks(t_matrix @ x)
    u_blocks = (
        np.conj(double_layer.function_values)[:, None] * vtx_blocks
        - kappa * vx_blocks
    )
    u_norm_sq = _vector_norm_sq(u_blocks)
    u_norm = float(np.sqrt(max(u_norm_sq, 0.0)))
    u_block_norms = np.linalg.norm(u_blocks, axis=1)

    delta_identity_residuals: list[float] = []
    square_completion_residuals: list[float] = []
    local_lower_bound_slacks: list[float] = []
    vterm_contraction_slacks: list[float] = []
    deltas: list[float] = []

    lemma_applicable = bool(kappa > 1.0 + 100.0 * np.finfo(float).eps)
    if lemma_applicable:
        coefficient = kappa * (kappa - 1.0)
        for index in range(powers):
            power = index + 1
            lhs = kappa * m_values[index] - m_values[index + 1]
            t_star_n_x = t_star_powers[power] @ x
            vterm = double_layer.v_star_q_star_power_blocks(u_blocks, power)
            rhs = (
                coefficient * _vector_norm_sq(t_star_n_x)
                - 2.0 * float(np.vdot(t_star_n_x, vterm).real)
            )
            completed = (
                coefficient
                * _vector_norm_sq(t_star_n_x - vterm / coefficient)
                - _vector_norm_sq(vterm) / coefficient
            )
            deltas.append(float(lhs))
            delta_identity_residuals.append(
                _relative_residual(abs(lhs - rhs), lhs, rhs)
            )
            square_completion_residuals.append(
                _relative_residual(abs(rhs - completed), rhs, completed)
            )
            local_lower_bound_slacks.append(
                float(lhs + u_norm_sq / coefficient)
            )
            vterm_contraction_slacks.append(
                float(u_norm_sq - _vector_norm_sq(vterm))
            )

    factor = np.sqrt(double_layer.ds_weight / 2.0)
    q_star_vtx_blocks = (
        np.conj(double_layer.function_values)[:, None] * vtx_blocks
    )
    v_star_q_star_vtx = factor * np.sum(
        np.einsum(
            "kij,kj->ki", double_layer.density_roots, q_star_vtx_blocks
        ),
        axis=0,
    )
    q_star_vtx_norm_sq = _vector_norm_sq(q_star_vtx_blocks)
    cross_term = float(np.vdot(x, v_star_q_star_vtx).real)
    u_expansion_rhs = float(
        q_star_vtx_norm_sq + kappa**2 - 2.0 * kappa * cross_term
    )
    m1_cross_rhs = float(2.0 * cross_term - kappa**2)
    equation4_rhs = float(2.0 * kappa**2 - kappa * m_values[0] - kappa**3)

    equation3: Optional[dict[str, Any]] = None
    equation4: Optional[dict[str, Any]] = None
    combined: Optional[dict[str, Any]] = None
    if lemma_applicable:
        weights = np.array(
            [kappa ** (-power + 1) for power in range(1, powers + 1)],
            dtype=float,
        )
        finite_sum = float(np.dot(weights, np.asarray(deltas)))
        telescope_closed_form = float(
            kappa * m_values[0]
            - kappa ** (-powers + 1) * m_values[powers]
        )
        finite_lower_bound = float(
            -u_norm_sq
            / (kappa * (kappa - 1.0))
            * np.sum(weights)
        )
        infinite_lower_bound = float(-u_norm_sq / (kappa - 1.0) ** 2)
        equation3 = {
            "kappa_m1": float(kappa * m_values[0]),
            "claimed_lower_bound": infinite_lower_bound,
            "inequality_slack": float(
                kappa * m_values[0] - infinite_lower_bound
            ),
            "finite_telescoping_sum": finite_sum,
            "finite_closed_form": telescope_closed_form,
            "finite_identity_residual": _relative_residual(
                abs(finite_sum - telescope_closed_form),
                finite_sum,
                telescope_closed_form,
            ),
            "finite_lower_bound": finite_lower_bound,
            "finite_lower_bound_slack": float(finite_sum - finite_lower_bound),
            "discarded_tail": float(
                kappa ** (-powers + 1) * m_values[powers]
            ),
        }
        equation4 = {
            "u_norm_squared": u_norm_sq,
            "exact_expansion_rhs": u_expansion_rhs,
            "exact_expansion_residual": _relative_residual(
                abs(u_norm_sq - u_expansion_rhs),
                u_norm_sq,
                u_expansion_rhs,
            ),
            "q_star_vtx_norm_squared": q_star_vtx_norm_sq,
            "contraction_slack": float(kappa**2 - q_star_vtx_norm_sq),
            "m1_cross_identity_rhs": m1_cross_rhs,
            "m1_cross_identity_residual": _relative_residual(
                abs(m_values[0] - m1_cross_rhs),
                m_values[0],
                m1_cross_rhs,
            ),
            "claimed_upper_bound": equation4_rhs,
            "inequality_slack": float(equation4_rhs - u_norm_sq),
        }
        combined_lhs = float(
            u_norm_sq * (1.0 - 1.0 / (kappa - 1.0) ** 2)
        )
        combined_rhs = float(kappa**2 * (2.0 - kappa))
        combined = {
            "lhs": combined_lhs,
            "rhs": combined_rhs,
            "inequality_slack": float(combined_rhs - combined_lhs),
        }

    v_star_v = double_layer.v_star_v()
    isometry_residual = _relative_residual(
        _matrix_norm(v_star_v - ident), _matrix_norm(v_star_v), 1.0
    )
    circle_sup = float(np.max(np.abs(double_layer.function_values)))
    circle_inf = float(np.min(np.abs(double_layer.function_values)))
    sampled_radius, radius_upper = _numerical_radius_upper_diagnostic(
        matrix, center
    )
    spectral_radius_from_center = float(
        np.max(np.abs(np.linalg.eigvals(matrix) - center))
    )
    boundary_sup = _boundary_supremum(example, boundary_samples)
    ratio = float(kappa / boundary_sup) if boundary_sup > 0.0 else float("inf")

    warnings: list[str] = []
    if double_layer.min_density_eigenvalue < -1e-9:
        warnings.append(
            "double-layer density has a materially negative eigenvalue; the supplied disk may not contain W(A)"
        )
    if circle_sup > 1.0 + 1e-9:
        warnings.append("sampled multiplication operator Q is not contractive")
    if spectral_radius_from_center >= radius:
        warnings.append("the circle meets or crosses the spectrum, invalidating the contour calculation")
    if sampled_radius > radius + 1e-9:
        warnings.append(
            "the sampled numerical radius exceeds the supplied domain radius"
        )

    u_summary: dict[str, Any] = {
        "shape": list(u_blocks.shape),
        "norm": u_norm,
        "norm_squared": u_norm_sq,
        "max_block_norm": float(np.max(u_block_norms)),
        "mean_block_norm": float(np.mean(u_block_norms)),
        "first_blocks": _encode_complex_array(u_blocks[: min(4, len(u_blocks))]),
    }
    if include_arrays:
        u_summary["all_blocks"] = _encode_complex_array(u_blocks)

    route_residuals: dict[str, Any] = {
        "paper": "Lorist--Schwenninger, arXiv:2608.03841v2",
        "quadrature_points": quadrature_points,
        "powers_tested": powers,
        "domain_center": [center.real, center.imag],
        "domain_radius": radius,
        "sampled_domain_boundary_modulus_min": circle_inf,
        "sampled_domain_boundary_modulus_max": circle_sup,
        "q_contraction_violation": max(0.0, circle_sup - 1.0),
        "sampled_numerical_radius": sampled_radius,
        "grid_lipschitz_numerical_radius_upper": radius_upper,
        "sampled_domain_margin": float(radius - sampled_radius),
        "spectral_margin": float(radius - spectral_radius_from_center),
        "min_double_layer_density_eigenvalue": double_layer.min_density_eigenvalue,
        "density_clipping_norm": double_layer.density_clipping_norm,
        "isometry_residual": isometry_residual,
        "top_singular_vector_residual": top_singular_error,
        "normalized_fA_norm": kappa,
        "E_n": [
            {
                "n": index + 1,
                "matrix": _encode_complex_array(e_matrix),
                "norm": e_norms[index],
                "commutator_residual": commutator_residuals[index],
                "cauchy_transform_identity_residual": identity_residuals[index],
                "phi_moment_identity_residual": phi_identity_residuals[index],
            }
            for index, e_matrix in enumerate(e_matrices)
        ],
        "m_n": [
            {"n": index + 1, "value": value}
            for index, value in enumerate(m_values)
        ],
        "u": u_summary,
        "E_norm_max": float(max(e_norms)),
        "m_abs_max": float(max(abs(value) for value in m_values)),
        "T_power_norm_max": float(max(t_power_norms)),
        "max_commutator_residual": float(max(commutator_residuals)),
        "max_cauchy_transform_identity_residual": float(
            max(identity_residuals)
        ),
        "max_phi_moment_identity_residual": float(
            max(phi_identity_residuals)
        ),
        "delta_identity_residuals": delta_identity_residuals,
        "square_completion_residuals": square_completion_residuals,
        "local_lower_bound_slacks": local_lower_bound_slacks,
        "vterm_contraction_slacks": vterm_contraction_slacks,
        "max_delta_identity_residual": (
            float(max(delta_identity_residuals))
            if delta_identity_residuals
            else None
        ),
        "max_square_completion_residual": (
            float(max(square_completion_residuals))
            if square_completion_residuals
            else None
        ),
        "min_local_lower_bound_slack": (
            float(min(local_lower_bound_slacks))
            if local_lower_bound_slacks
            else None
        ),
        "equation_3": equation3,
        "equation_4": equation4,
        "combined_3_4": combined,
        "lemma_nontrivial_case_kappa_gt_1": lemma_applicable,
        "warnings": warnings,
    }
    if include_arrays:
        route_residuals["alpha_f_n_at_A"] = [
            _encode_complex_array(value) for value in alpha_matrices
        ]
        route_residuals["T_power_norms"] = t_power_norms

    return {
        "name": name,
        "boundary_sup": boundary_sup,
        "matrix_norm": kappa,
        "ratio": ratio,
        "domain_sup": 1.0,
        "domain_normalized_norm": kappa,
        "route_residuals": route_residuals,
    }


def _fallback_examples() -> list[Any]:
    """Small fallback used only when shared_examples.py is unavailable."""

    class FallbackExample:
        def __init__(
            self, name: str, matrix: ComplexArray, radius: float, zeros: Iterable[complex]
        ) -> None:
            self.name = name
            self.A = matrix
            self.domain_radius = radius
            self.domain_center = 0.0 + 0.0j
            self.blaschke_zeros = tuple(zeros)

        def eval_scalar(self, value: Any) -> Any:
            w = np.asarray(value, dtype=np.complex128) / self.domain_radius
            result = np.ones_like(w, dtype=np.complex128)
            for zero in self.blaschke_zeros:
                result *= (w - zero) / (1.0 - np.conj(zero) * w)
            return result

        def eval_matrix(self, value: Optional[ComplexArray] = None) -> ComplexArray:
            matrix = self.A if value is None else value
            ident = np.eye(matrix.shape[0], dtype=np.complex128)
            w = matrix / self.domain_radius
            result = ident.copy()
            for zero in self.blaschke_zeros:
                result = result @ (w - zero * ident) @ np.linalg.inv(
                    ident - np.conj(zero) * w
                )
            return result

        def boundary_sup(self, samples: int = 8192) -> float:
            del samples
            if all(abs(zero) == 0.0 for zero in self.blaschke_zeros):
                return float(self.domain_radius ** (-len(self.blaschke_zeros)))
            return 1.0

    j2 = np.array([[0.0, 2.0], [0.0, 0.0]], dtype=np.complex128)
    return [
        FallbackExample("fallback_J2", j2, 1.001, (0.0 + 0.0j,)),
        FallbackExample(
            "fallback_J2_nonzero_blaschke",
            j2,
            1.002,
            (0.035 + 0.020j,),
        ),
    ]


def load_examples() -> tuple[list[Any], bool]:
    script_directory = Path(__file__).resolve().parent
    if str(script_directory) not in sys.path:
        sys.path.insert(0, str(script_directory))
    try:
        from shared_examples import build_examples

        return list(build_examples()), True
    except (ImportError, ModuleNotFoundError):
        return _fallback_examples(), False


def _human_report(payload: dict[str, Any]) -> None:
    print("Lorist--Schwenninger v2 numerical audit")
    print(
        f"quadrature={payload['settings']['quadrature_points']}, "
        f"powers={payload['settings']['powers']}"
    )
    for record in payload["examples"]:
        residuals = record["route_residuals"]
        equation3 = residuals["equation_3"]
        equation4 = residuals["equation_4"]
        print(
            f"\n{record['name']}: ratio={record['ratio']:.12g}, "
            f"||f(A)||={record['matrix_norm']:.12g}, "
            f"sup_W|f|={record['boundary_sup']:.12g}"
        )
        print(
            "  max residuals: "
            f"identity={residuals['max_cauchy_transform_identity_residual']:.3e}, "
            f"commutator={residuals['max_commutator_residual']:.3e}, "
            f"delta={residuals['max_delta_identity_residual']:.3e}, "
            f"square={residuals['max_square_completion_residual']:.3e}"
        )
        print(
            f"  E_n max={residuals['E_norm_max']:.6g}, "
            f"|m_n| max={residuals['m_abs_max']:.6g}, "
            f"||u||={residuals['u']['norm']:.6g}"
        )
        if equation3 is not None and equation4 is not None:
            print(
                f"  (3) slack={equation3['inequality_slack']:.6e}, "
                f"tail={equation3['discarded_tail']:.3e}; "
                f"(4) slack={equation4['inequality_slack']:.6e}"
            )
        if residuals["warnings"]:
            for warning in residuals["warnings"]:
                print(f"  warning: {warning}")
    print("\nLimitations:")
    for limitation in payload["limitations"]:
        print(f"  - {limitation}")


def main(argv: Optional[list[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--powers", type=int, default=12)
    parser.add_argument("--quadrature", type=int, default=2048)
    parser.add_argument("--boundary-samples", type=int, default=8192)
    parser.add_argument(
        "--example",
        action="append",
        default=[],
        help="case-insensitive substring filter; may be repeated",
    )
    parser.add_argument("--json", action="store_true", help="emit JSON")
    parser.add_argument(
        "--include-arrays",
        action="store_true",
        help="include every u block and alpha(f^n)(A) matrix in JSON",
    )
    args = parser.parse_args(argv)

    examples, used_shared_examples = load_examples()
    if args.example:
        filters = [value.lower() for value in args.example]
        examples = [
            example
            for example in examples
            if any(
                token in str(_field(example, "name", "")).lower()
                for token in filters
            )
        ]
    if not examples:
        parser.error("no examples matched")

    records = [
        audit_example(
            example,
            powers=args.powers,
            quadrature_points=args.quadrature,
            boundary_samples=args.boundary_samples,
            include_arrays=args.include_arrays,
        )
        for example in examples
    ]
    payload = {
        "route": "lorist_schwenninger_v2_2_dilation",
        "shared_examples_loaded": used_shared_examples,
        "settings": {
            "powers": args.powers,
            "quadrature_points": args.quadrature,
            "boundary_samples": args.boundary_samples,
        },
        "examples": records,
        "limitations": LIMITATIONS,
    }
    if args.json:
        print(json.dumps(payload, indent=2, sort_keys=True, allow_nan=False))
    else:
        _human_report(payload)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
