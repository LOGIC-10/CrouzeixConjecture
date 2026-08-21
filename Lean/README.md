# Lean 4 formalization of the finite-dimensional scalar Crouzeix theorem

This repository contains a kernel-checked Lean 4 formalization of the proof
route in Qinyu Luo's manuscript *The Sharp Numerical-Range Spectral-Set
Inequality*. The formal target is the sharp constant-`2` polynomial inequality
for complex finite matrices, together with its reduced-rational consequence
when the poles avoid the numerical range.

The frozen, 651-line TeX source is `../paper/crouzeix_theorem_proof.tex` in
the public repository layout and
`../PublicRelease/paper/crouzeix_theorem_proof.tex` in the development
workspace, with SHA-256

```text
9ea8adcda6fd3c57161457c69edea68794ac1560a85cfd8e1e2280c9e015b7d9
```

The source-to-declaration correspondence is recorded in
[`FORMALIZATION_MAP.md`](FORMALIZATION_MAP.md).

## Verified result

The Luo-specific dependency chain ends at
[`CrouzeixFormalization/LuoEndpoint.lean`](CrouzeixFormalization/LuoEndpoint.lean):

```lean
CrouzeixFormalization.luoCrouzeixEndpoint :
  CrouzeixFormalization.CrouzeixEndpoint
```

Here `CrouzeixEndpoint` is the conjunction of:

- for every `n > 0`, every `A : Matrix (Fin n) (Fin n) ℂ`, and every scalar
  polynomial `p`,
  `‖p(A)‖₂ ≤ 2 · sup {‖p(z)‖ | z ∈ W(A)}`; and
- the corresponding statement for `RatFunc ℂ`, using the canonical reduced
  numerator and denominator, under the hypothesis that the reduced denominator
  has no zero on `W(A)`.

The public wrappers in
[`CrouzeixFormalization/FinalTheorems.lean`](CrouzeixFormalization/FinalTheorems.lean)
are `crouzeixPolynomialBound`, `crouzeixRationalBound`, and
`crouzeixEndpoint`; they now use `luoCrouzeixEndpoint`. The two-dimensional
Jordan example is checked separately by `crouzeixConstantTwoAttained`.

The completed Luo chain includes the concrete finite-Blaschke boundary map,
measurable sheets and sheetwise area formula, the arclength-correct coarea
identity, the conformal-circle positive and negative moments, the literal
matrix fiber kernel, the Cayley/SOS/Fourier recurrence, both branches of the
total Schur dichotomy, finite trigonometric support regularization, conformal
stage normalization, and the final analytic-convex outer limit. No analytic
interface hypothesis remains in the exported endpoint theorem.

## Separate pinned endpoint cross-check

[`CrouzeixFormalization/IndependentEndpointBridge.lean`](CrouzeixFormalization/IndependentEndpointBridge.lean)
also exports

```lean
CrouzeixFormalization.independentCrouzeixEndpoint :
  CrouzeixFormalization.CrouzeixEndpoint
```

from the pinned public project
`jinshanmu/CrouzeixConjecture@f9d5c8d39bece41ceedf6346ef50ad1fb393260e`.
The bridge proves agreement of the concrete matrix, numerical-range,
polynomial, rational, pole-free, and supremum conventions.

The two endpoint proofs are kept logically separate: the Luo endpoint does not
import or invoke the pinned project's endpoint theorems or any constant-`2`
estimate. It is not, however, independent of all code in that package. A
transitive dependency audit identifies 168 foundational declarations reused
from the pinned package, including numerical-range convexity, simple-spectrum
approximation and diagonalization, spectrum containment, radial-contour and
Cauchy normalization, a double-layer inner-conjugation identity, and compact
integrability results. These are supporting declarations, not the independent
endpoint theorem. The vendored RMT4 development supplies the Riemann mapping
theorem used for proper convex domains.

## Scope

The checked theorem is exactly the scalar, finite-dimensional statement
defined in
[`CrouzeixFormalization/MatrixFoundations.lean`](CrouzeixFormalization/MatrixFoundations.lean).
It does not claim an infinite-dimensional operator theorem, a matrix-valued or
completely bounded version, or results for a different notion of rational
functional calculus. The supremum definitions are shown to be attained on the
compact numerical range, matching the manuscript's maxima.

## Reproduce

Fetch the pinned dependencies and Mathlib cache once:

```sh
lake update
lake exe cache get
```

Then run the full build, the explicit axiom report, and the repository's
placeholder/trust-escape scan:

```sh
lake build CrouzeixFormalization
lake env lean AxiomAudit.lean
sh verify.sh
```

The Lake script `lake verify` runs the same `verify.sh` check.

Pinned revisions:

- Lean `v4.28.0` (compiler commit
  `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`)
- Mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`
- pinned endpoint/supporting package
  `f9d5c8d39bece41ceedf6346ef50ad1fb393260e`
- vendored RMT4 upstream revision
  `69a9efe77e912647d651aa7368856955b24dca2f`

The exact transitive package revisions are locked in
[`lake-manifest.json`](lake-manifest.json).

## Trust boundary

The Lean kernel checks the proof terms against the definitions in this
repository and the pinned dependencies. `#print axioms` for
`luoCrouzeixEndpoint` reports exactly:

```text
propext, Classical.choice, Quot.sound
```

The same standard Lean/Mathlib trio is reported for the audited endpoint
chain. The verification script rejects `sorry`, `admit`, custom `axiom`,
`unsafe`, and `native_decide` in project Lean sources.

This is a kernel theorem, not a substitute for checking whether the chosen
formal definitions and the source map faithfully express every intended
informal convention. The manuscript hash, explicit theorem statement, module
map, dependency pins, and axiom report make that remaining review boundary
visible and reproducible.
