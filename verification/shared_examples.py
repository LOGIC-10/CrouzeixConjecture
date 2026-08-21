"""Shared numerical examples for the three Crouzeix proof routes.

Every example uses a circular outer domain

    Omega = {z : |z - domain_center| < domain_radius}

and a finite Blaschke product composed with the affine Riemann map from
Omega to the unit disk.  Consequently ``domain_sup`` is exactly one.
The sampled ``W(A)`` supremum is used only as a diagnostic; none of the
certificate checks treats a floating-point sample as a proof.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Iterable, Optional, Sequence

import numpy as np
from numpy.typing import NDArray
from scipy.optimize import minimize_scalar


ComplexArray = NDArray[np.complex128]


def _as_complex_matrix(a: Sequence[Sequence[complex]]) -> ComplexArray:
    return np.asarray(a, dtype=np.complex128)


def numerical_radius_data(
    a: ComplexArray, samples: int = 16_384
) -> tuple[float, float]:
    """Return an accurate estimate and a certified grid/Lipschitz upper bound.

    For h(theta) = lambda_max(Re(exp(-i theta) A)), the Lipschitz constant is
    at most ||A||.  A uniform grid therefore gives the stated rigorous upper
    bound up to the floating-point eigensolver itself.
    """

    two_pi = 2.0 * np.pi
    theta = two_pi * np.arange(samples) / samples

    def support(t: float) -> float:
        herm = (np.exp(-1j * t) * a + np.exp(1j * t) * a.conj().T) / 2.0
        return float(np.linalg.eigvalsh(herm)[-1])

    values = np.fromiter((support(float(t)) for t in theta), dtype=float)
    k = int(np.argmax(values))
    step = two_pi / samples
    t0 = float(theta[k])
    refined = minimize_scalar(
        lambda t: -support(float(t % two_pi)),
        bounds=(t0 - step, t0 + step),
        method="bounded",
        options={"xatol": 1e-14},
    )
    estimate = max(float(values[k]), float(-refined.fun))
    upper = float(values[k] + np.linalg.norm(a, 2) * np.pi / samples)
    return estimate, upper


def numerical_range_boundary(a: ComplexArray, samples: int = 8_192) -> ComplexArray:
    """Sample exposed boundary points x* A x using supporting directions."""

    points = np.empty(samples, dtype=np.complex128)
    for k, theta in enumerate(2.0 * np.pi * np.arange(samples) / samples):
        herm = (np.exp(-1j * theta) * a + np.exp(1j * theta) * a.conj().T) / 2.0
        _, vecs = np.linalg.eigh(herm)
        x = vecs[:, -1]
        points[k] = x.conj() @ a @ x
    return points


@dataclass(frozen=True)
class Example:
    name: str
    A: ComplexArray
    domain_radius: float
    blaschke_zeros: tuple[complex, ...]
    phase: complex = 1.0 + 0.0j
    domain_center: complex = 0.0 + 0.0j
    notes: str = ""
    exact_boundary_sup: Optional[float] = None

    @property
    def degree(self) -> int:
        return len(self.blaschke_zeros)

    @property
    def domain_sup(self) -> float:
        return 1.0

    @property
    def coeffs(self) -> Optional[ComplexArray]:
        """Ascending polynomial coefficients for the monomial cases."""

        if any(abs(zero) > 0.0 for zero in self.blaschke_zeros):
            return None
        coeffs = np.zeros(self.degree + 1, dtype=np.complex128)
        coeffs[-1] = self.phase / self.domain_radius**self.degree
        return coeffs

    def eval_scalar(self, z: complex | ComplexArray) -> complex | ComplexArray:
        w = (np.asarray(z) - self.domain_center) / self.domain_radius
        value = np.ones_like(w, dtype=np.complex128) * self.phase
        for zero in self.blaschke_zeros:
            value *= (w - zero) / (1.0 - np.conj(zero) * w)
        if np.ndim(value) == 0:
            return complex(value)
        return value

    def eval_matrix(self, a: Optional[ComplexArray] = None) -> ComplexArray:
        matrix = self.A if a is None else np.asarray(a, dtype=np.complex128)
        ident = np.eye(matrix.shape[0], dtype=np.complex128)
        w = (matrix - self.domain_center * ident) / self.domain_radius
        value = self.phase * ident
        for zero in self.blaschke_zeros:
            value = value @ (w - zero * ident) @ np.linalg.inv(
                ident - np.conj(zero) * w
            )
        return value

    def boundary_sup(self, samples: int = 8_192) -> float:
        if self.exact_boundary_sup is not None:
            return float(self.exact_boundary_sup)
        boundary = numerical_range_boundary(self.A, samples=samples)
        return float(np.max(np.abs(self.eval_scalar(boundary))))

    def summary(self, samples: int = 8_192) -> dict[str, float | str]:
        matrix_norm = float(np.linalg.norm(self.eval_matrix(), 2))
        boundary_sup = self.boundary_sup(samples=samples)
        return {
            "name": self.name,
            "boundary_sup": boundary_sup,
            "domain_sup": 1.0,
            "matrix_norm": matrix_norm,
            "ratio": matrix_norm / boundary_sup,
            "domain_normalized_norm": matrix_norm,
        }


def _jordan_shift(n: int) -> ComplexArray:
    j = np.zeros((n, n), dtype=np.complex128)
    j[np.arange(n - 1), np.arange(1, n)] = 1.0
    return j


def _strict_outer_radius(a: ComplexArray, collar: float = 1e-3) -> float:
    _, upper = numerical_radius_data(a)
    return upper + collar


def build_examples() -> list[Example]:
    """Construct exact extremizers, inner collars, and near-extremal perturbations."""

    j2 = _jordan_shift(2)
    j3 = _jordan_shift(3)
    a2 = 2.0 * j2
    a3 = np.sqrt(2.0) * j3

    examples: list[Example] = []
    for collar in (1e-1, 1e-2, 1e-3):
        radius = 1.0 + collar
        examples.append(
            Example(
                name=f"J2_exact_collar_{collar:.0e}",
                A=a2,
                domain_radius=radius,
                blaschke_zeros=(0.0 + 0.0j,),
                exact_boundary_sup=1.0 / radius,
                notes="Exact sharp J2 example; W(A) is the closed unit disk.",
            )
        )
        examples.append(
            Example(
                name=f"J3_square_collar_{collar:.0e}",
                A=a3,
                domain_radius=radius,
                blaschke_zeros=(0.0 + 0.0j, 0.0 + 0.0j),
                exact_boundary_sup=1.0 / radius**2,
                notes="Exact sharp sqrt(2) J3 example with f(z)=(z/R)^2.",
            )
        )

    # Nonzero Blaschke zeros make the conjugate-Cauchy companions and defects
    # nontrivial while remaining close to the exact disk extremizers.
    examples.extend(
        [
            Example(
                name="J2_blaschke_nonzero",
                A=a2,
                domain_radius=1.002,
                blaschke_zeros=(0.035 + 0.020j,),
                notes="Near-sharp rational inner function with nonzero companion.",
            ),
            Example(
                name="J3_blaschke_nonzero",
                A=a3,
                domain_radius=1.002,
                blaschke_zeros=(0.025 - 0.015j, -0.018 + 0.022j),
                notes="Degree-two rational inner function with nonzero companion.",
            ),
        ]
    )

    # Upper-triangular perturbations have simple spectrum and exercise Jin's
    # auxiliary eigenbasis without moving far from the exact extremizers.
    eps = 2e-3
    p2 = a2.copy()
    p2[np.diag_indices(2)] = eps * np.array([0.35 + 0.20j, -0.25 + 0.10j])
    p3 = a3.copy()
    p3[np.diag_indices(3)] = eps * np.array(
        [0.30 + 0.10j, -0.20 + 0.25j, 0.40 - 0.18j]
    )
    examples.extend(
        [
            Example(
                name="J2_simple_spectrum_perturbation",
                A=p2,
                domain_radius=_strict_outer_radius(p2, collar=1e-3),
                blaschke_zeros=(0.030 + 0.018j,),
                notes="Simple-spectrum near-extremizer for all three certificates.",
            ),
            Example(
                name="J3_simple_spectrum_perturbation",
                A=p3,
                domain_radius=_strict_outer_radius(p3, collar=1e-3),
                blaschke_zeros=(0.020 - 0.012j, -0.015 + 0.019j),
                notes="Simple-spectrum degree-two near-extremizer.",
            ),
        ]
    )
    return examples


def example_names(examples: Iterable[Example]) -> list[str]:
    return [example.name for example in examples]


if __name__ == "__main__":
    for item in build_examples():
        print(item.summary())
