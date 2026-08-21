import CrouzeixFormalization.ConformalSchurBound
import CrouzeixFormalization.OuterEndpointAssembly

/-!
# The endpoint obtained from Luo's Blaschke--Fourier proof

This module closes the last connector in the Luo-specific formalization.  The
fixed-stage Schur estimate is proved in `ConformalSchurBound` from the
finite-Blaschke fibre kernel, its exact change-of-variables and Cauchy moments,
the noncommutative SOS/recurrence argument, and the complete Schur dichotomy.
`OuterEndpointAssembly` then normalizes polynomial and reduced rational
functions on unconditional analytic convex outer exhaustions and passes the
constant-two estimates to the numerical range.

The declarations below do not import or invoke the independent endpoint.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Polynomial

namespace CrouzeixFormalization

/-- The universal conformal-stage Schur estimate in the positive-dimension
form expected by the outer-endpoint assembly. -/
theorem luoConformalStageSchurBound :
    ∀ {K : Set ℂ} (E : ConvexMetricExhaustion K) (j : ℕ)
      (S : ConvexMetricConformalStage E j) {n : ℕ}, 0 < n →
        ∀ (A : CMatrix n),
          numericalRange A ⊆
              conformalInnerDomain S.biholomorph S.radius →
          ∀ f : ℂ → ℂ, IsSchurFunction f →
            ‖S.biholomorph.conformalContourMatrixEval S.radius
              (conformalSchurPullback S.biholomorph f) A‖ ≤ 2 := by
  intro K E j S n hn A hWA f hf
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact norm_conformalSchurPullback_eval_le_two S A hWA hf

/-- Crouzeix's sharp finite-dimensional scalar polynomial inequality proved
through Luo's Blaschke--Fourier--recurrence route. -/
theorem luoPolynomialCrouzeixEndpoint : PolynomialCrouzeixEndpoint :=
  polynomialCrouzeixEndpoint_of_conformalStageSchurBound
    luoConformalStageSchurBound

/-- The reduced-rational spectral-set consequence of the same Luo route. -/
theorem luoRationalCrouzeixEndpoint :
    ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (r : RatFunc ℂ),
      polesOffNumericalRange A r →
        ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r :=
  rationalCrouzeixEndpoint_of_conformalStageSchurBound
    luoConformalStageSchurBound

/-- The complete polynomial-plus-rational endpoint obtained through the
formalized Luo proof route, without invoking the pinned independent endpoint.
The lower-level infrastructure reused from the pinned package is documented in
`README.md` and `FORMALIZATION_MAP.md`. -/
theorem luoCrouzeixEndpoint : CrouzeixEndpoint :=
  crouzeixEndpoint_of_conformalStageSchurBound
    luoConformalStageSchurBound

end CrouzeixFormalization
