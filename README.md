# Crouzeix conjecture candidate proof and numerical cross-checks

**Formal author and corresponding author:** Qinyu Luo, ByteDance  
**AI research collaborator:** GPT-5.6 Sol Ultra (OpenAI)  
**Correspondence:** qinyuluo123@gmail.com

This directory is a self-contained research release containing:

- a candidate proof of the finite-dimensional Crouzeix conjecture, in TeX
  and PDF form; and
- scripts and a recorded result for a three-route numerical cross-check.

The repository deliberately uses the phrase **candidate proof**. Public
release provides a timestamp, source, and reproducibility record; it does not
replace expert peer review.

## Status and scope

The manuscript is a **candidate proof**. It has **not been peer reviewed**,
and this release should not be described as an accepted or independently
certified proof.

The numerical cross-check evaluates three algebraically different routes on
the same collection of examples:

1. the manuscript's boundary-kernel, sum-of-squares, and beta-recurrence
   route;
2. the positive-real completion and ordered-Gramian route from the public
   `jinshanmu/CrouzeixConjecture` repository at commit
   `f9d5c8d39bece41ceedf6346ef50ad1fb393260e`; and
3. the 2-dilation perturbation route of Lorist--Schwenninger,
   arXiv:2608.03841v2.

The recorded run used 2,048 periodic quadrature nodes, powers through 8,
4,096 numerical-range boundary samples, and tolerance `1e-9`. All 10 tested
cases passed: six exact Jordan/shift collar cases and four nonzero-Blaschke or
simple-spectrum perturbation cases. The exact cases had sampled Crouzeix
ratio `2` to displayed precision; the remaining ratios were approximately
`1.99726` to `1.99981`. Full per-case values and residuals are in
`verification/three_route_results.json`.

These computations are falsification tests, not proofs. They use circular
outer domains, finite quadrature, finitely many powers, sampled numerical
ranges, and double-precision arithmetic. They do not verify universal
quantifiers, exact contour integrals, all powers, analytic continuation, or
outer-domain limits. The three routes also share the same test data and a
double-layer/Cauchy analytic backbone, so their agreement is not three
logically independent experimental proofs.

## Contents

- `paper/crouzeix_theorem_proof.tex`: candidate proof source.
- `paper/crouzeix_theorem_proof.pdf`: compiled manuscript.
- `verification/`: all numerical cross-check scripts and the recorded JSON
  result.
- `requirements.txt`: Python packages pinned to the versions used for the
  recorded run.

No Lean formalization is included in this release.

## Related work and provenance

The theorem is the finite-dimensional scalar form of
[Crouzeix's conjecture](https://doi.org/10.1007/s00020-002-1188-6).
The previously peer-reviewed universal constant is `1 + sqrt(2)`, due to
[Crouzeix and Palencia](https://doi.org/10.1137/17M1116672). Two
contemporaneous 2026 preprints claiming the sharp constant `2` are:

- Shanmu Jin, *The Numerical Range Is a 2-Spectral Set*,
  [Preprints 2026, 202607.1919 v4](https://doi.org/10.20944/preprints202607.1919.v4);
- Emiel Lorist and Felix L. Schwenninger,
  [arXiv:2608.03841v2](https://arxiv.org/abs/2608.03841).

The numerical scripts in this repository were written to compare checkable
finite-dimensional consequences of the manuscript with mechanisms in those
two public works. Agreement is reported as cross-evidence, not as a claim of
logical independence or priority.

GPT-5.6 Sol Ultra (OpenAI), accessed through Codex, made substantial
non-author contributions through adversarial line-by-line proof auditing;
algebraic, Fourier-sign, boundary, and extremal-case checks; construction and
execution of the numerical cross-checks; literature and provenance
verification; and English-language release preparation. Current
Preprints.org/MDPI authorship rules do not permit an AI system to be entered
in formal author metadata because it cannot approve the submitted version or
assume accountability. Qinyu Luo reviewed the outputs, made the final
decisions, and accepts full responsibility for the manuscript.

## Reproduce the numerical cross-check

Python 3.11 was used for the recorded run.

```bash
python3 -m venv .venv
.venv/bin/python -m pip install --upgrade pip
.venv/bin/python -m pip install -r requirements.txt
.venv/bin/python verification/run_crosscheck.py \
  --quadrature 2048 \
  --powers 8 \
  --boundary-samples 4096 \
  --output verification/reproduced_results.json
```

Floating-point details can vary slightly by platform and BLAS/LAPACK
implementation. Compare the reproduced report structurally and against the
stated tolerance rather than requiring byte-for-byte JSON identity.

For a quick syntax and result-file check:

```bash
.venv/bin/python -m py_compile verification/*.py
.venv/bin/python -m json.tool verification/three_route_results.json >/dev/null
```

## Rebuild the paper

A standard LaTeX installation with `pdflatex` and the AMS packages is
sufficient.

```bash
cd paper
pdflatex -interaction=nonstopmode -halt-on-error crouzeix_theorem_proof.tex
pdflatex -interaction=nonstopmode -halt-on-error crouzeix_theorem_proof.tex
```
