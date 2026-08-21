import CrouzeixFormalization.ConformalStageNormalization
import CrouzeixFormalization.FiniteTrigSupportRegularization
import CrouzeixFormalization.OuterLimitEndpoint

/-!
# Assembly of the conformal-stage estimate at the outer endpoint

This file performs the final geometric and limiting passage in the Luo route.
Its sole analytic input is the sharp Schur estimate on one concrete conformal
inner stage.  The finite-trigonometric regularization theorem constructs an
unconditional real-analytic, positively curved outer exhaustion of each
finite-dimensional numerical range.  The normalization theorems turn the
stagewise Schur estimate into polynomial and rational carrier estimates, and
the outer-limit theorems pass those estimates to the numerical range.

No endpoint estimate is imported or assumed here.  In particular, the
argument does not use the independent endpoint bridge.
-/

noncomputable section

open Complex Metric Set
open scoped Matrix Matrix.Norms.L2Operator Polynomial Topology

namespace CrouzeixFormalization

/-- The polynomial endpoint follows from the sharp Schur estimate on every
concrete conformal inner stage.  The callback is exactly the fixed-stage
statement: it receives the normalized biholomorphism, its certified circle,
the matrix-inclusion hypothesis, and an arbitrary Schur function. -/
theorem polynomialCrouzeixEndpoint_of_conformalStageSchurBound
    (hschur :
      ∀ {K : Set ℂ} (E : ConvexMetricExhaustion K) (j : ℕ)
        (S : ConvexMetricConformalStage E j) {n : ℕ}, 0 < n →
          ∀ (A : CMatrix n),
            numericalRange A ⊆
                conformalInnerDomain S.biholomorph S.radius →
            ∀ f : ℂ → ℂ, IsSchurFunction f →
              ‖S.biholomorph.conformalContourMatrixEval S.radius
                (conformalSchurPullback S.biholomorph f) A‖ ≤ 2) :
    PolynomialCrouzeixEndpoint := by
  intro n hn A p
  let K : Set ℂ := numericalRange A
  have hK : IsCompact K := numericalRange_isCompact A
  have hne : K.Nonempty := numericalRange_nonempty hn A
  have hconvex : Convex ℝ K := numericalRange_convex A
  obtain ⟨R⟩ :=
    hasAnalyticPositiveCurvatureExhaustions_unconditional
      K hK hne hconvex
  let E : ConvexMetricExhaustion K := R.toConvexMetricExhaustion
  apply polynomial_bound_of_convexMetricExhaustion hn A p E
  intro j
  let S : ConvexMetricConformalStage E j := E.conformalStage hK hne j
  apply polynomial_bound_of_conformalStage_schur_bound
    E j hn S A S.captures
  intro f hf
  exact hschur E j S hn A S.captures f hf

/-- The reduced-rational endpoint follows from the same fixed-stage Schur
estimate.  The outer-limit theorem proves that the finite reduced pole set is
avoided by all sufficiently late carriers, so pole-freeness is not added to
the Schur callback. -/
theorem rationalCrouzeixEndpoint_of_conformalStageSchurBound
    (hschur :
      ∀ {K : Set ℂ} (E : ConvexMetricExhaustion K) (j : ℕ)
        (S : ConvexMetricConformalStage E j) {n : ℕ}, 0 < n →
          ∀ (A : CMatrix n),
            numericalRange A ⊆
                conformalInnerDomain S.biholomorph S.radius →
            ∀ f : ℂ → ℂ, IsSchurFunction f →
              ‖S.biholomorph.conformalContourMatrixEval S.radius
                (conformalSchurPullback S.biholomorph f) A‖ ≤ 2) :
    ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (r : RatFunc ℂ),
      polesOffNumericalRange A r →
        ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r := by
  intro n hn A r hpoles
  let K : Set ℂ := numericalRange A
  have hK : IsCompact K := numericalRange_isCompact A
  have hne : K.Nonempty := numericalRange_nonempty hn A
  have hconvex : Convex ℝ K := numericalRange_convex A
  obtain ⟨R⟩ :=
    hasAnalyticPositiveCurvatureExhaustions_unconditional
      K hK hne hconvex
  let E : ConvexMetricExhaustion K := R.toConvexMetricExhaustion
  apply rational_bound_of_convexMetricExhaustion hn A r hpoles E
  intro j hfree
  let S : ConvexMetricConformalStage E j := E.conformalStage hK hne j
  apply rational_bound_of_conformalStage_schur_bound
    E j hn S A S.captures _ r hfree hpoles
  intro f hf
  exact hschur E j S hn A S.captures f hf

/-- Complete polynomial-plus-rational endpoint obtained from one universal
fixed-stage Schur bound.  This theorem is the final outer-exhaustion connector
for the Luo-specific route. -/
theorem crouzeixEndpoint_of_conformalStageSchurBound
    (hschur :
      ∀ {K : Set ℂ} (E : ConvexMetricExhaustion K) (j : ℕ)
        (S : ConvexMetricConformalStage E j) {n : ℕ}, 0 < n →
          ∀ (A : CMatrix n),
            numericalRange A ⊆
                conformalInnerDomain S.biholomorph S.radius →
            ∀ f : ℂ → ℂ, IsSchurFunction f →
              ‖S.biholomorph.conformalContourMatrixEval S.radius
                (conformalSchurPullback S.biholomorph f) A‖ ≤ 2) :
    CrouzeixEndpoint := by
  exact ⟨
    polynomialCrouzeixEndpoint_of_conformalStageSchurBound hschur,
    rationalCrouzeixEndpoint_of_conformalStageSchurBound hschur⟩

end CrouzeixFormalization
