"""Run the three Crouzeix proof-route certificates on one shared batch.

The three routes have different algebraic completion mechanisms, but they are
not statistically or logically independent experiments: they evaluate the
same matrices/functions and all use the double-layer/Cauchy analytic backbone.
Agreement is therefore strong evidence against route-specific sign, index, and
algebra errors, not a replacement for proof or Lean kernel verification.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any

import dutch_route
import local_route
import shanmu_route
from shared_examples import build_examples


def _local_pass(record: dict[str, Any], tolerance: float) -> bool:
    residuals = record["route_residuals"]
    identities = [
        "mass_identity",
        "moment_identity",
        "R_nonnegative_modes",
        "R_negative_modes",
        "SOS_identity",
        "singular_pair",
        "E_average",
        "three_pairing",
        "beta_pairing",
    ]
    return bool(
        max(float(residuals[key]) for key in identities) <= tolerance
        and float(residuals["minimum_H_eigenvalue"]) >= -tolerance
        and float(residuals["minimum_Q_eigenvalue"]) >= -tolerance
        and float(residuals["recurrence_min_slack"]) >= -tolerance
        and float(residuals["symmetrized_norm_max"]) <= 2.0 + tolerance
    )


def _dutch_pass(record: dict[str, Any], tolerance: float) -> bool:
    residuals = record["route_residuals"]
    identity_keys = [
        "isometry_residual",
        "top_singular_vector_residual",
        "max_commutator_residual",
        "max_cauchy_transform_identity_residual",
        "max_phi_moment_identity_residual",
        "max_delta_identity_residual",
        "max_square_completion_residual",
    ]
    values = [
        float(residuals[key])
        for key in identity_keys
        if residuals.get(key) is not None
    ]
    equation3 = residuals.get("equation_3")
    equation4 = residuals.get("equation_4")
    inequalities_ok = True
    if equation3 is not None:
        inequalities_ok &= float(equation3["inequality_slack"]) >= -tolerance
    if equation4 is not None:
        inequalities_ok &= float(equation4["inequality_slack"]) >= -tolerance
    return bool(
        max(values) <= tolerance
        and float(residuals["min_double_layer_density_eigenvalue"]) >= -tolerance
        and not residuals["warnings"]
        and inequalities_ok
    )


def _identity_max_local(record: dict[str, Any]) -> float:
    r = record["route_residuals"]
    return max(
        float(r[key])
        for key in (
            "mass_identity",
            "moment_identity",
            "R_nonnegative_modes",
            "R_negative_modes",
            "SOS_identity",
            "E_average",
            "three_pairing",
            "beta_pairing",
        )
    )


def _identity_max_shanmu(record: dict[str, Any]) -> float:
    r = record["route_residuals"]
    return max(
        float(r[key])
        for key in (
            "double_layer_mass_relative",
            "cauchy_first_moment_relative",
            "cauchy_second_moment_relative",
            "cayley_companion_identity_relative",
            "adjoint_algebra_off_diagonal_relative",
            "diagonal_functional_calculus_relative",
            "sampling_cancellation_relative",
            "sampled_graph_match_relative",
            "P_gramian_series_relative",
            "Q_gramian_series_relative",
        )
    )


def _identity_max_dutch(record: dict[str, Any]) -> float:
    r = record["route_residuals"]
    return max(
        float(value)
        for value in (
            r["isometry_residual"],
            r["top_singular_vector_residual"],
            r["max_commutator_residual"],
            r["max_cauchy_transform_identity_residual"],
            r["max_phi_moment_identity_residual"],
            r["max_delta_identity_residual"],
            r["max_square_completion_residual"],
        )
        if value is not None
    )


def run_crosscheck(
    quadrature: int = 2_048,
    powers: int = 8,
    boundary_samples: int = 4_096,
    tolerance: float = 1e-9,
) -> dict[str, Any]:
    records: list[dict[str, Any]] = []
    for example in build_examples():
        local = local_route.audit_example(
            example, samples=quadrature, max_power=max(powers, 4)
        )
        shanmu = shanmu_route._audit_certificate(example, quadrature)
        dutch = dutch_route.audit_example(
            example,
            powers=powers,
            quadrature_points=quadrature,
            boundary_samples=boundary_samples,
        )
        direct_values = [
            float(local["matrix_norm"]),
            float(shanmu["matrix_norm"]),
            float(dutch["matrix_norm"]),
        ]
        values_with_auxiliary = direct_values + [
            float(shanmu["auxiliary_domain_normalized_norm"])
        ]
        passes = {
            "local": _local_pass(local, tolerance),
            "shanmu": bool(shanmu["passed"]),
            "dutch": _dutch_pass(dutch, tolerance),
        }
        records.append(
            {
                "name": example.name,
                "boundary_sup": float(local["boundary_sup"]),
                "crouzeix_ratio": float(local["ratio"]),
                "domain_normalized_norm": float(local["matrix_norm"]),
                "route_values": {
                    "local": direct_values[0],
                    "shanmu_target": direct_values[1],
                    "shanmu_auxiliary": values_with_auxiliary[-1],
                    "dutch": direct_values[2],
                },
                "direct_value_spread": max(direct_values) - min(direct_values),
                "value_spread_including_shanmu_auxiliary": (
                    max(values_with_auxiliary) - min(values_with_auxiliary)
                ),
                "max_identity_residuals": {
                    "local": _identity_max_local(local),
                    "shanmu": _identity_max_shanmu(shanmu),
                    "dutch": _identity_max_dutch(dutch),
                },
                "route_pass": passes,
                "passed": all(passes.values()),
            }
        )
    return {
        "status": "PASS" if all(record["passed"] for record in records) else "FAIL",
        "settings": {
            "quadrature": quadrature,
            "powers": powers,
            "boundary_samples": boundary_samples,
            "tolerance": tolerance,
        },
        "sources": {
            "local": {
                "file": "../paper/crouzeix_theorem_proof.tex",
                "sha256": "9ea8adcda6fd3c57161457c69edea68794ac1560a85cfd8e1e2280c9e015b7d9",
            },
            "shanmu": {
                "repository_commit": shanmu_route.SOURCE_COMMIT,
                "tex_sha256": shanmu_route.SOURCE_SHA256,
            },
            "dutch": {
                "paper": "Lorist--Schwenninger, arXiv:2608.03841v2",
            },
        },
        "examples": records,
        "interpretation": {
            "supports": (
                "Agreement of three different algebraic completion certificates "
                "on the same exact and near-extremal data."
            ),
            "does_not_prove": (
                "Universal quantification, all powers, exact integrals, outer-domain "
                "limits, or logical independence of the shared double-layer input."
            ),
        },
    }


def _print_table(report: dict[str, Any]) -> None:
    print("Three-route Crouzeix numerical cross-check")
    print(
        f"status={report['status']}; quadrature={report['settings']['quadrature']}; "
        f"powers={report['settings']['powers']}"
    )
    print(
        "name                                      ratio        local         shanmu-aux    dutch         max spread    residuals (L/S/D)"
    )
    for item in report["examples"]:
        values = item["route_values"]
        residuals = item["max_identity_residuals"]
        print(
            f"{item['name']:<40s} "
            f"{item['crouzeix_ratio']:>11.9f}  "
            f"{values['local']:>12.9f}  "
            f"{values['shanmu_auxiliary']:>12.9f}  "
            f"{values['dutch']:>12.9f}  "
            f"{item['value_spread_including_shanmu_auxiliary']:>10.2e}  "
            f"{residuals['local']:.1e}/{residuals['shanmu']:.1e}/{residuals['dutch']:.1e}"
        )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--quadrature", type=int, default=2_048)
    parser.add_argument("--powers", type=int, default=8)
    parser.add_argument("--boundary-samples", type=int, default=4_096)
    parser.add_argument("--tolerance", type=float, default=1e-9)
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = run_crosscheck(
        quadrature=args.quadrature,
        powers=args.powers,
        boundary_samples=args.boundary_samples,
        tolerance=args.tolerance,
    )
    serialized = json.dumps(report, indent=2, sort_keys=True, allow_nan=False)
    if args.output is not None:
        args.output.write_text(serialized + "\n", encoding="utf-8")
    if args.json:
        print(serialized)
    else:
        _print_table(report)
    raise SystemExit(0 if report["status"] == "PASS" else 1)


if __name__ == "__main__":
    main()
