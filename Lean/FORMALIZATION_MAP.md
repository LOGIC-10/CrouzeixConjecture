# Formalization map

## Frozen source and target

- Manuscript: `../paper/crouzeix_theorem_proof.tex` in the public repository
  layout (`../PublicRelease/paper/crouzeix_theorem_proof.tex` in the
  development workspace)
- Title: *The Sharp Numerical-Range Spectral-Set Inequality*
- Length: 651 lines
- SHA-256: `9ea8adcda6fd3c57161457c69edea68794ac1560a85cfd8e1e2280c9e015b7d9`
- Lean: `v4.28.0`, compiler commit
  `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`
- Mathlib: `8f9d9cff6bd728b17a24e163c9402775d9e6a365`
- pinned `jinshanmu/CrouzeixConjecture` package:
  `f9d5c8d39bece41ceedf6346ef50ad1fb393260e`
- vendored RMT4 upstream revision:
  `69a9efe77e912647d651aa7368856955b24dca2f`

[`Spec.lean`](CrouzeixFormalization/Spec.lean) records the manuscript title,
author, and hash. [`MatrixFoundations.lean`](CrouzeixFormalization/MatrixFoundations.lean)
defines the exact formal target:

```lean
CrouzeixFormalization.CrouzeixEndpoint
```

All mathematical rows below are kernel checked. In particular, the endpoint
contains no unresolved analytic callback or separately assumed interface.
Abstract interfaces appearing in intermediate modules are discharged by the
concrete modules listed in the same row or a later row.

## Manuscript-to-Lean correspondence

| Manuscript portion | Formal content | Lean modules and checked endpoint declarations |
|---|---|---|
| Lines 1--44 | TeX setup, title/author metadata, date, and abstract | The title, formal author, and source hash are recorded by [`Spec`](CrouzeixFormalization/Spec.lean). The abstract's mathematical target is defined by [`MatrixFoundations`](CrouzeixFormalization/MatrixFoundations.lean); TeX presentation and publication metadata are not mathematical Lean declarations. |
| Lines 45--66 | Statement of the finite-dimensional scalar polynomial and rational theorem | [`MatrixFoundations`](CrouzeixFormalization/MatrixFoundations.lean) defines `PolynomialCrouzeixEndpoint` and `CrouzeixEndpoint`; [`LuoEndpoint`](CrouzeixFormalization/LuoEndpoint.lean) proves `luoPolynomialCrouzeixEndpoint`, `luoRationalCrouzeixEndpoint`, and `luoCrouzeixEndpoint`. |
| Lines 68--76 | Reduction to a regular convex carrier and a fixed-domain analytic estimate | [`CarrierConformalStage`](CrouzeixFormalization/CarrierConformalStage.lean) constructs the captured conformal stage; [`ConformalSchurBound`](CrouzeixFormalization/ConformalSchurBound.lean) proves its universal Schur estimate; [`OuterEndpointAssembly`](CrouzeixFormalization/OuterEndpointAssembly.lean) connects that estimate to the endpoint. |
| Lines 78--102 | Boundary orientation, outward normal, arclength, and conjugate Cauchy transform | [`SupportingGeometry`](CrouzeixFormalization/SupportingGeometry.lean), [`ConformalInnerDomain`](CrouzeixFormalization/ConformalInnerDomain.lean), [`ConformalContourCalculus`](CrouzeixFormalization/ConformalContourCalculus.lean), and [`ConformalFiberMoments`](CrouzeixFormalization/ConformalFiberMoments.lean) provide the genuine conformal-circle parametrization, tangent/normal identities, Bochner contour calculus, and conjugate companion. |
| Lines 103--122 | Conformal map, finite Blaschke products, positive angular derivative, covering, and simple boundary fibers | [`FiniteBlaschke`](CrouzeixFormalization/FiniteBlaschke.lean) proves the factor/product boundary algebra and positive weight; [`BlaschkeFiberPolynomial`](CrouzeixFormalization/BlaschkeFiberPolynomial.lean) polynomializes each fiber and proves exact cardinality, simplicity, and exhaustiveness; [`BlaschkeCircleCovering`](CrouzeixFormalization/BlaschkeCircleCovering.lean) proves the global circle covering facts; [`MeasurableBlaschkeSheets`](CrouzeixFormalization/MeasurableBlaschkeSheets.lean) constructs explicit measurable sheets from the increasing angular lift. |
| Lines 124--147 | Literal finite-fiber resolvent kernel and positivity of its Hermitian real part | [`AccretiveKernel`](CrouzeixFormalization/AccretiveKernel.lean) proves inverse-accretive positivity; [`BoundaryFiberKernel`](CrouzeixFormalization/BoundaryFiberKernel.lean) defines the weighted fiber kernel; [`ConcreteMatrixFiberPresentation`](CrouzeixFormalization/ConcreteMatrixFiberPresentation.lean) identifies it with the literal matrix sum; [`ConformalFiberMoments`](CrouzeixFormalization/ConformalFiberMoments.lean) supplies the concrete conformal supporting geometry. |
| Lines 149--176 | Sheetwise change of variables/coarea and exact positive and negative kernel moments | [`MeasurableBlaschkeSheets`](CrouzeixFormalization/MeasurableBlaschkeSheets.lean) proves `finiteBlaschkeMeasurableFiberEnumeration_sheetwiseAreaFormula`; [`ConcreteFiberChangeOfVariables`](CrouzeixFormalization/ConcreteFiberChangeOfVariables.lean) instantiates the reciprocal-Jacobian fiber sum; [`ArcLengthFiberChangeOfVariables`](CrouzeixFormalization/ArcLengthFiberChangeOfVariables.lean) inserts the required speed `ds/dt`; [`ConformalFiberMoments`](CrouzeixFormalization/ConformalFiberMoments.lean) proves the conformal Cauchy moments and `conformalFiniteBlaschkeFiberChangeOfVariables`. |
| Lines 178--200 | Normalized positive kernel, operator Cauchy--Schwarz, symmetrized estimate, and scalar companion bound | [`BoundaryKernelFoundations`](CrouzeixFormalization/BoundaryKernelFoundations.lean) proves the abstract positive-kernel inequalities; [`BoundaryFiberKernel`](CrouzeixFormalization/BoundaryFiberKernel.lean) and [`ConformalFiberMoments`](CrouzeixFormalization/ConformalFiberMoments.lean) discharge the moments concretely; [`ScalarCompanionBound`](CrouzeixFormalization/ScalarCompanionBound.lean) proves the uniform scalar bound `|g_m| ≤ 3`. |
| Lines 202--231 | Cayley kernel, cancellation of apparent boundary poles, and the exact remainder Fourier coefficients | [`CayleyCircleMoments`](CrouzeixFormalization/CayleyCircleMoments.lean) proves the resolvent Fourier expansion and exact moments from the spectral radius; [`RemainderFourier`](CrouzeixFormalization/RemainderFourier.lean) proves the nonpositive/positive coefficient identities and the nine-to-three-mode cancellation; [`ConformalFiberMoments`](CrouzeixFormalization/ConformalFiberMoments.lean) identifies the concrete conjugate Cauchy companion. |
| Lines 233--248 | Cayley congruence and noncommutative sum-of-squares decomposition | [`SOSAlgebra`](CrouzeixFormalization/SOSAlgebra.lean) proves the matrix identities; [`ConcreteSOSAssembly`](CrouzeixFormalization/ConcreteSOSAssembly.lean) transports the literal matrix certificate to the continuous-operator model; [`ConcreteFixedDomainAssembly`](CrouzeixFormalization/ConcreteFixedDomainAssembly.lean) combines it with the concrete Cayley family. |
| Lines 250--278 | Top singular pair and state/cross identities | [`SingularPair`](CrouzeixFormalization/SingularPair.lean) proves the algebraic identities; [`SingularPairExistence`](CrouzeixFormalization/SingularPairExistence.lean) obtains a norm-attaining pair in finite dimension. |
| Lines 280--301 | Definition and uniform boundedness of the beta sequence using a fixed contour calculus | [`RadialFunctionalCalculusBounds`](CrouzeixFormalization/RadialFunctionalCalculusBounds.lean) and [`ConformalContourCalculus`](CrouzeixFormalization/ConformalContourCalculus.lean) prove a finite coarse calculus bound independent of the Crouzeix endpoint; [`ScalarCompanionBound`](CrouzeixFormalization/ScalarCompanionBound.lean), [`BetaRecurrence`](CrouzeixFormalization/BetaRecurrence.lean), and [`FixedDomainAssembly`](CrouzeixFormalization/FixedDomainAssembly.lean) apply it to the beta states. |
| Lines 303--316 | Initial beta inequality | [`BetaRecurrence`](CrouzeixFormalization/BetaRecurrence.lean) and [`RecurrenceAssembly`](CrouzeixFormalization/RecurrenceAssembly.lean) derive the initial estimate from the symmetrized moment bound and the singular-pair identities. |
| Lines 317--342 | Telescoping vector and exact circle/Fourier means | [`Telescoping`](CrouzeixFormalization/Telescoping.lean) proves the telescoping identity; [`CircleFourier`](CrouzeixFormalization/CircleFourier.lean) proves the exact Parseval/Haar means. |
| Lines 344--375 | Positive remainder comparison, three surviving Fourier pairings, and boxed recurrence | [`RemainderFourier`](CrouzeixFormalization/RemainderFourier.lean), [`RecurrenceAssembly`](CrouzeixFormalization/RecurrenceAssembly.lean), [`ConcreteSOSAssembly`](CrouzeixFormalization/ConcreteSOSAssembly.lean), and [`ConcreteFixedDomainAssembly`](CrouzeixFormalization/ConcreteFixedDomainAssembly.lean) derive the displayed recurrence from the literal kernel and SOS data. |
| Lines 377--406 | Affine-recurrence contradiction and the constant-`2` finite-Blaschke estimate | [`Recurrence`](CrouzeixFormalization/Recurrence.lean) proves the bounded-recurrence contradiction; [`ConformalFiberMoments`](CrouzeixFormalization/ConformalFiberMoments.lean) assembles the concrete finite-Blaschke bound; [`FiniteBlaschkeSpectralRadius`](CrouzeixFormalization/FiniteBlaschkeSpectralRadius.lean) proves the required strict spectral-radius hypothesis internally and exports `norm_conformalScaledFiniteBlaschke_innerContourEval_le_two_of_pos`. |
| Lines 408--439 | Schur recursion, reversal, finite termination, finite-Blaschke identification, and local uniform approximation | [`SchurApproximation`](CrouzeixFormalization/SchurApproximation.lean) and [`SchurFunctionalCalculus`](CrouzeixFormalization/SchurFunctionalCalculus.lean) formalize the recursion and approximation; [`SchurTotalDichotomy`](CrouzeixFormalization/SchurTotalDichotomy.lean) closes the infinite/terminating alternative; [`SchurFiniteBlaschkeIdentification`](CrouzeixFormalization/SchurFiniteBlaschkeIdentification.lean) proves that reverse approximants are actual finite Blaschke products. |
| Lines 441--450 | Passage from finite Blaschke products to arbitrary scalar Schur functions on a fixed conformal stage | [`FiniteBlaschkeRadiusSelection`](CrouzeixFormalization/FiniteBlaschkeRadiusSelection.lean), [`ScaledSchurConvergence`](CrouzeixFormalization/ScaledSchurConvergence.lean), [`SchurConformalReduction`](CrouzeixFormalization/SchurConformalReduction.lean), [`ScaledSchurConformalReduction`](CrouzeixFormalization/ScaledSchurConformalReduction.lean), and [`SchurBlaschkeSequence`](CrouzeixFormalization/SchurBlaschkeSequence.lean) control zero-enclosing radial rescaling and contour limits; [`ConformalSchurBound`](CrouzeixFormalization/ConformalSchurBound.lean) proves `norm_conformalSchurPullback_eval_le_two`, including infinite, positive-degree terminating, and unimodular-constant branches. |
| Lines 452--483 | Toeplitz--Hausdorff geometry and analytic, strictly positively curved outer approximation | [`NumericalRangeTopology`](CrouzeixFormalization/NumericalRangeTopology.lean) proves compactness, nonemptiness, maxima, and spectrum inclusion; [`NumericalRangeConvexity`](CrouzeixFormalization/NumericalRangeConvexity.lean) supplies convexity; [`OuterApproximation`](CrouzeixFormalization/OuterApproximation.lean), [`RegularConvexGeometry`](CrouzeixFormalization/RegularConvexGeometry.lean), and [`AnalyticConvexExhaustion`](CrouzeixFormalization/AnalyticConvexExhaustion.lean) set up the geometric exhaustion; [`FiniteTrigSupportRegularization`](CrouzeixFormalization/FiniteTrigSupportRegularization.lean) proves the formerly isolated smoothing theorem and exports `hasAnalyticPositiveCurvatureExhaustions_unconditional`. |
| Lines 452--483, conformal carrier construction | Riemann map, convex inner disks, regular conformal circles, and compact capture | [`ConvexRiemannMap`](CrouzeixFormalization/ConvexRiemannMap.lean) applies the vendored RMT4 theorem to proper open convex domains; [`ConvexDiskScaling`](CrouzeixFormalization/ConvexDiskScaling.lean) normalizes the biholomorphism and proves convex scaled images; [`ConformalInnerDomain`](CrouzeixFormalization/ConformalInnerDomain.lean), [`ConformalInnerCapture`](CrouzeixFormalization/ConformalInnerCapture.lean), and [`CarrierConformalStage`](CrouzeixFormalization/CarrierConformalStage.lean) construct each captured stage and its boundary data. |
| Lines 485--503 | Polynomial normalization, pole-free rational normalization, Hausdorff/supremum limits, and the final endpoint | [`RationalFunctionalCalculus`](CrouzeixFormalization/RationalFunctionalCalculus.lean) proves denominator invertibility; [`ConformalStageNormalization`](CrouzeixFormalization/ConformalStageNormalization.lean) identifies normalized polynomial and reduced-rational contour evaluation; [`OuterLimitEndpoint`](CrouzeixFormalization/OuterLimitEndpoint.lean) passes stage bounds to `W(A)`; [`OuterEndpointAssembly`](CrouzeixFormalization/OuterEndpointAssembly.lean) assembles both endpoint halves; [`LuoEndpoint`](CrouzeixFormalization/LuoEndpoint.lean) exports `luoCrouzeixEndpoint`. |
| Lines 506--514 | Sharpness at the `2 × 2` nilpotent Jordan matrix | [`Sharpness`](CrouzeixFormalization/Sharpness.lean) proves `jordanSharpnessRatio`; [`FinalTheorems`](CrouzeixFormalization/FinalTheorems.lean) exports `crouzeixConstantTwoAttained`. |
| Lines 516--651 | Author/AI statements, acknowledgments, availability, funding, conflicts, and bibliography | These are frozen publication metadata rather than propositions in the theorem proof. Their identity is protected by the manuscript hash in [`Spec`](CrouzeixFormalization/Spec.lean); they are not represented as mathematical Lean declarations. |

## Endpoint dependency chains

### Luo route

The endpoint connector is:

```lean
CrouzeixFormalization.luoConformalStageSchurBound
CrouzeixFormalization.luoPolynomialCrouzeixEndpoint
CrouzeixFormalization.luoRationalCrouzeixEndpoint
CrouzeixFormalization.luoCrouzeixEndpoint
```

These declarations are in [`LuoEndpoint.lean`](CrouzeixFormalization/LuoEndpoint.lean).
The route does not import or invoke `CrouzeixConjecture.FinalTheorems`,
`CrouzeixConjecture.crouzeixConjecture`,
`CrouzeixConjecture.crouzeixRationalBound`, or this project's
`independentCrouzeixEndpoint`.

The Luo route is endpoint-independent, not infrastructure-independent. Its
transitive environment reuses 168 foundational declarations from the pinned
`CrouzeixConjecture` package. They cover numerical-range convexity,
simple-spectrum approximation/diagonalization/containment, radial contours,
Cauchy normalization, the double-layer inner-conjugation identity, spectrum
inclusion, and compact integrability. All are checked at the pinned commit;
none is the pinned constant-`2` endpoint estimate.

### Pinned independent route

[`IndependentEndpointBridge.lean`](CrouzeixFormalization/IndependentEndpointBridge.lean)
imports `CrouzeixConjecture.FinalTheorems` at immutable commit
`f9d5c8d39bece41ceedf6346ef50ad1fb393260e`, proves agreement of the two
projects' concrete conventions, and exports:

```lean
CrouzeixFormalization.independentPolynomialCrouzeixEndpoint
CrouzeixFormalization.independentRationalCrouzeixEndpoint
CrouzeixFormalization.independentCrouzeixEndpoint
```

[`FinalTheorems.lean`](CrouzeixFormalization/FinalTheorems.lean) makes the Luo
endpoint the public `crouzeixEndpoint` and retains the independent endpoint as
a separate cross-check. `luoAndIndependentEndpointsAgree` is proof
irrelevance for two inhabitants of the same proposition; it does not collapse
their distinct dependency chains or by itself compare intermediate lemmas.

## Scope and trust audit

The formal theorem is scalar-valued and finite-dimensional. It covers complex
polynomials and Mathlib reduced rational functions with the stated pole-free
hypothesis. It does not assert an infinite-dimensional, operator-valued, or
completely bounded analogue.

The Lean kernel checks the declarations against this source tree, Mathlib, the
pinned supporting package, and vendored RMT4. For
`luoCrouzeixEndpoint`, `#print axioms` reports exactly:

```text
propext, Classical.choice, Quot.sound
```

No custom axiom is present. [`verify.sh`](verify.sh) builds the project, runs
[`AxiomAudit.lean`](AxiomAudit.lean), and rejects `sorry`, `admit`, custom
`axiom`, `unsafe`, and `native_decide` in project Lean sources.

Reproduction commands:

```sh
lake update
lake exe cache get
lake build CrouzeixFormalization
lake env lean AxiomAudit.lean
sh verify.sh
```

The kernel result establishes the formal proposition under the displayed
definitions and dependencies. Fidelity of those definitions and this line map
to the intended informal manuscript remains an explicit, human-auditable
boundary rather than a claim made by the kernel itself.
