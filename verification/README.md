# Three-route numerical cross-check

This directory runs three different algebraic completion mechanisms for the
Crouzeix bound on one shared batch of exact and near-extremal examples:

1. `local_route.py`: the boundary-kernel, SOS, and beta-recurrence candidate
   proof in `../paper/crouzeix_theorem_proof.tex`.
2. `shanmu_route.py`: Shanmu Jin's v4 positive-real completion and ordered
   Gramian route, pinned to repository commit
   `f9d5c8d39bece41ceedf6346ef50ad1fb393260e`.
3. `dutch_route.py`: Lorist--Schwenninger's 2-dilation perturbation lemma from
   arXiv:2608.03841v2.

## Reproduce

From the top level of this release, after installing `requirements.txt` into
a virtual environment:

```bash
.venv/bin/python verification/run_crosscheck.py \
  --quadrature 2048 \
  --powers 8 \
  --boundary-samples 4096 \
  --output verification/reproduced_results.json
```

The recorded run passed all 10 cases.  Six exact Jordan/shift cases had
Crouzeix ratio `2.000000000`; four nonzero-Blaschke or simple-spectrum
perturbations had ratios between `1.997257463` and `1.999810115`.

The largest route-value spread was `1.48e-7`, caused by the explicit
simple-spectrum auxiliary perturbation required by Jin's route.  On examples
where no such target-changing perturbation was needed, the three direct values
agreed to floating-point precision.  Route-specific identity residuals were
between roughly `1e-15` and `2.2e-10`, with every positivity and inequality
check inside its stated tolerance.

## Interpretation

This is stronger than comparing the same final matrix norm: each script checks
the internal certificates specific to its proof route.  It is still not three
logically independent proofs in an experimental sense.  All three routes share
the same matrices/functions and a double-layer/Cauchy analytic backbone.
Finite quadrature, finitely many powers, sampled numerical ranges, and
double-precision arithmetic cannot certify universal quantifiers or analytic
limit arguments.  The JSON report states these limitations explicitly.

The manuscript and the cited proof routes should be treated as research
claims under active scrutiny; the manuscript in this release has not been
peer reviewed.
