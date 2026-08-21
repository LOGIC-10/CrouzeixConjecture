import CrouzeixFormalization.CarrierConformalStage
import CrouzeixFormalization.SchurConformalReduction
import CrouzeixFormalization.RationalFunctionalCalculus
import Mathlib.Tactic

/-!
# Normalizing scalar functions on a conformal carrier

This module turns a constant-two estimate for arbitrary scalar Schur
functions on one conformal stage into the corresponding polynomial and
rational estimates on the ambient compact carrier.  The normalization uses
`compactNormSup + epsilon`, so the zero-supremum case is included without a
separate identity-theorem argument.
-/

noncomputable section

open Complex MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator Polynomial Topology

namespace CrouzeixFormalization

variable {U : Set ℂ} {center : ℂ}

namespace NormalizedDiskBiholomorph

variable (e : NormalizedDiskBiholomorph U center)

/-- A conformal contour integral depends only on the scalar values along its
actual boundary curve. -/
theorem conformalContourMatrixEval_congr_boundary
    {n : ℕ} {r : ℝ} (f g : ℂ → ℂ) (A : CMatrix n)
    (hfg : ∀ t : ℝ,
      f (conformalCirclePoint e r t) =
        g (conformalCirclePoint e r t)) :
    e.conformalContourMatrixEval r f A =
      e.conformalContourMatrixEval r g A := by
  unfold conformalContourMatrixEval
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [conformalContourIntegrand, hfg]

/-- Complex scalar multiplication passes through the conformal matrix
integral. -/
theorem conformalContourMatrixEval_const_mul
    {n : ℕ} {r : ℝ} (c : ℂ) (f : ℂ → ℂ) (A : CMatrix n) :
    e.conformalContourMatrixEval r (fun z ↦ c * f z) A =
      c • e.conformalContourMatrixEval r f A := by
  unfold conformalContourMatrixEval
  rw [← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [conformalContourIntegrand, smul_smul]

end NormalizedDiskBiholomorph

variable {K : Set ℂ} (E : ConvexMetricExhaustion K) (j : ℕ)

/-- Polynomial pullback normalized by the attained carrier supremum plus a
strictly positive epsilon. -/
def normalizedPolynomialSchur
    (S : ConvexMetricConformalStage E j) (p : ℂ[X])
    (epsilon : ℝ) (w : ℂ) : ℂ :=
  (((compactNormSup (E.carrier j) (fun z ↦ p.eval z) + epsilon : ℝ) : ℂ)⁻¹) *
    p.eval (S.biholomorph.psi w)

/-- The normalized polynomial pullback belongs to the Schur class. -/
theorem normalizedPolynomialSchur_isSchur
    (S : ConvexMetricConformalStage E j) (p : ℂ[X])
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsSchurFunction (normalizedPolynomialSchur E j S p epsilon) := by
  let M : ℝ := compactNormSup (E.carrier j) (fun z ↦ p.eval z)
  obtain ⟨z, hz, hM, hmax⟩ := compactNormSup_attained
    (E.compact j) (E.nonempty j) p.continuous.continuousOn
  have hMnonneg : 0 ≤ M := by
    dsimp only [M]
    rw [hM]
    exact norm_nonneg _
  have hscale : 0 < M + epsilon := add_pos_of_nonneg_of_pos hMnonneg hepsilon
  constructor
  · have hpoly : DifferentiableOn ℂ
        (fun w ↦ p.eval (S.biholomorph.psi w)) (ball 0 1) :=
      p.differentiable.differentiableOn.comp
        S.biholomorph.psi_differentiableOn S.biholomorph.psi_mapsTo
    simpa only [normalizedPolynomialSchur, M] using
      hpoly.const_mul ((((M + epsilon : ℝ) : ℂ))⁻¹)
  · intro w hw
    rw [mem_closedBall_zero_iff]
    have hpsi : S.biholomorph.psi w ∈ E.carrier j :=
      interior_subset (S.biholomorph.psi_mapsTo hw)
    have hp : ‖p.eval (S.biholomorph.psi w)‖ ≤ M := by
      dsimp only [M]
      rw [hM]
      exact hmax _ hpsi
    rw [normalizedPolynomialSchur, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
    rw [inv_mul_le_one₀ hscale]
    exact hp.trans (le_add_of_nonneg_right hepsilon.le)

/-- Evaluation of the normalized polynomial pullback is exactly the scalar
multiple of the ordinary polynomial matrix calculus. -/
theorem conformalContourMatrixEval_normalizedPolynomialSchur
    {n : ℕ} (hn : 0 < n)
    (S : ConvexMetricConformalStage E j) (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius)
    (p : ℂ[X]) (epsilon : ℝ) :
    S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph
          (normalizedPolynomialSchur E j S p epsilon)) A =
      (((compactNormSup (E.carrier j) (fun z ↦ p.eval z) + epsilon : ℝ) : ℂ)⁻¹) •
        polynomialEval A p := by
  let c : ℂ :=
    (((compactNormSup (E.carrier j) (fun z ↦ p.eval z) + epsilon : ℝ) : ℂ)⁻¹)
  calc
    S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph
          (normalizedPolynomialSchur E j S p epsilon)) A =
        S.biholomorph.conformalContourMatrixEval S.radius
          (fun z ↦ c * p.eval z) A := by
      apply S.biholomorph.conformalContourMatrixEval_congr_boundary
      intro t
      rw [S.biholomorph.conformalSchurPullback_conformalCirclePoint
        S.boundaryData]
      simp only [normalizedPolynomialSchur, c, conformalCirclePoint]
    _ = c • S.biholomorph.conformalContourMatrixEval S.radius
          (fun z ↦ p.eval z) A :=
      S.biholomorph.conformalContourMatrixEval_const_mul c _ A
    _ = c • polynomialEval A p := by
      rw [S.biholomorph.conformalContourMatrixEval_polynomial
        hn S.boundaryData A hWA p]

/-- A constant-two Schur estimate on one conformal stage implies the exact
constant-two polynomial estimate on its compact carrier. -/
theorem polynomial_bound_of_conformalStage_schur_bound
    {n : ℕ} (hn : 0 < n)
    (S : ConvexMetricConformalStage E j) (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius)
    (hschur : ∀ f : ℂ → ℂ, IsSchurFunction f →
      ‖S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph f) A‖ ≤ 2)
    (p : ℂ[X]) :
    ‖polynomialEval A p‖ ≤
      2 * compactNormSup (E.carrier j) (fun z ↦ p.eval z) := by
  let M : ℝ := compactNormSup (E.carrier j) (fun z ↦ p.eval z)
  obtain ⟨z, hz, hM, -⟩ := compactNormSup_attained
    (E.compact j) (E.nonempty j) p.continuous.continuousOn
  have hMnonneg : 0 ≤ M := by
    dsimp only [M]
    rw [hM]
    exact norm_nonneg _
  apply le_of_forall_pos_le_add
  intro delta hdelta
  let epsilon : ℝ := delta / 2
  have hepsilon : 0 < epsilon := div_pos hdelta (by norm_num)
  have hscale : 0 < M + epsilon := add_pos_of_nonneg_of_pos hMnonneg hepsilon
  have hs := hschur (normalizedPolynomialSchur E j S p epsilon)
    (normalizedPolynomialSchur_isSchur E j S p hepsilon)
  rw [conformalContourMatrixEval_normalizedPolynomialSchur
    E j hn S A hWA p epsilon] at hs
  have hnormscale :
      ‖((((M + epsilon : ℝ) : ℂ))⁻¹) • polynomialEval A p‖ =
        (M + epsilon)⁻¹ * ‖polynomialEval A p‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hscale]
  rw [hnormscale] at hs
  have hmain : ‖polynomialEval A p‖ ≤ 2 * (M + epsilon) := by
    exact (inv_mul_le_iff₀' hscale).mp (by simpa [mul_comm] using hs)
  dsimp only [epsilon] at hmain
  change ‖polynomialEval A p‖ ≤ 2 * M + delta
  linarith

/-! ## Rational functions -/

/-- Rational pullback normalized by the attained carrier supremum plus a
strictly positive epsilon. -/
def normalizedRationalSchur
    (S : ConvexMetricConformalStage E j) (rfun : RatFunc ℂ)
    (epsilon : ℝ) (w : ℂ) : ℂ :=
  (((compactNormSup (E.carrier j)
      (fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun) + epsilon : ℝ) : ℂ)⁻¹) *
    RatFunc.eval (RingHom.id ℂ) (S.biholomorph.psi w) rfun

/-- The scalar reduced quotient is holomorphic on any set on which its
denominator is nonzero. -/
theorem differentiableOn_rationalScalarEval_of_denominator_ne
    (rfun : RatFunc ℂ) {V : Set ℂ}
    (hden : ∀ z ∈ V, rfun.denom.eval z ≠ 0) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ RatFunc.eval (RingHom.id ℂ) z rfun) V := by
  simpa only [RatFunc.eval] using
    rfun.num.differentiable.differentiableOn.div
      rfun.denom.differentiable.differentiableOn hden

/-- The normalized pole-free rational pullback belongs to the Schur class. -/
theorem normalizedRationalSchur_isSchur
    (S : ConvexMetricConformalStage E j) (rfun : RatFunc ℂ)
    (hfree : ∀ z ∈ E.carrier j, rfun.denom.eval z ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    IsSchurFunction (normalizedRationalSchur E j S rfun epsilon) := by
  let f : ℂ → ℂ := fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun
  let M : ℝ := compactNormSup (E.carrier j) f
  have hfContinuous : ContinuousOn f (E.carrier j) := by
    simpa only [f, RatFunc.eval] using
      rfun.num.continuous.continuousOn.div
        rfun.denom.continuous.continuousOn hfree
  obtain ⟨z, hz, hM, hmax⟩ := compactNormSup_attained
    (E.compact j) (E.nonempty j) hfContinuous
  have hMnonneg : 0 ≤ M := by
    dsimp only [M]
    rw [hM]
    exact norm_nonneg _
  have hscale : 0 < M + epsilon := add_pos_of_nonneg_of_pos hMnonneg hepsilon
  constructor
  · have hrat : DifferentiableOn ℂ f (interior (E.carrier j)) :=
      differentiableOn_rationalScalarEval_of_denominator_ne rfun
        (fun z hz ↦ hfree z (interior_subset hz))
    have hpull : DifferentiableOn ℂ
        (fun w ↦ f (S.biholomorph.psi w)) (ball 0 1) :=
      hrat.comp S.biholomorph.psi_differentiableOn
        S.biholomorph.psi_mapsTo
    simpa only [normalizedRationalSchur, f, M] using
      hpull.const_mul ((((M + epsilon : ℝ) : ℂ))⁻¹)
  · intro w hw
    rw [mem_closedBall_zero_iff]
    have hpsi : S.biholomorph.psi w ∈ E.carrier j :=
      interior_subset (S.biholomorph.psi_mapsTo hw)
    have hfBound : ‖f (S.biholomorph.psi w)‖ ≤ M := by
      dsimp only [M]
      rw [hM]
      exact hmax _ hpsi
    let d : ℂ := (((M + epsilon : ℝ) : ℂ)⁻¹)
    change ‖d * f (S.biholomorph.psi w)‖ ≤ 1
    dsimp only [d]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hscale, inv_mul_le_one₀ hscale]
    exact hfBound.trans (le_add_of_nonneg_right hepsilon.le)

/-- The conformal contour calculus agrees with the reduced rational matrix
calculus whenever the scalar denominator is pole-free on the chart. -/
theorem NormalizedDiskBiholomorph.conformalContourMatrixEval_rational
    {n : ℕ} (hn : 0 < n)
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (rfun : RatFunc ℂ)
    (hden : ∀ z ∈ U, rfun.denom.eval z ≠ 0)
    (hpoles : polesOffNumericalRange A rfun) :
    e.conformalContourMatrixEval r
        (fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun) A =
      rationalEval A rfun := by
  let f : ℂ → ℂ := fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun
  have hf : DifferentiableOn ℂ f U :=
    differentiableOn_rationalScalarEval_of_denominator_ne rfun hden
  apply rationalEval_eq_of_mul_denominator_eq A hn rfun hpoles
  calc
    e.conformalContourMatrixEval r f A * polynomialEval A rfun.denom =
        e.conformalContourMatrixEval r f A *
          e.conformalContourMatrixEval r
            (fun z ↦ rfun.denom.eval z) A := by
      rw [e.conformalContourMatrixEval_polynomial
        hn B A hWA rfun.denom]
    _ = e.conformalContourMatrixEval r
          (fun z ↦ f z * rfun.denom.eval z) A := by
      rw [e.conformalContourMatrixEval_mul hn B hf
        rfun.denom.differentiable.differentiableOn A hWA]
    _ = e.conformalContourMatrixEval r
          (fun z ↦ rfun.num.eval z) A := by
      apply e.conformalContourMatrixEval_congr_boundary
      intro t
      have hpoint : conformalCirclePoint e r t ∈ U := by
        exact e.psi_mapsTo
          (circleMap_mem_unitDisk B.radius_pos B.radius_lt_one t)
      have hne := hden _ hpoint
      dsimp only [f]
      simp only [RatFunc.eval, Polynomial.eval₂_id]
      field_simp [hne]
    _ = polynomialEval A rfun.num :=
      e.conformalContourMatrixEval_polynomial hn B A hWA rfun.num

/-- Evaluation of the normalized rational pullback is exactly the scalar
multiple of reduced rational matrix evaluation. -/
theorem conformalContourMatrixEval_normalizedRationalSchur
    {n : ℕ} (hn : 0 < n)
    (S : ConvexMetricConformalStage E j) (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius)
    (rfun : RatFunc ℂ)
    (hfree : ∀ z ∈ E.carrier j, rfun.denom.eval z ≠ 0)
    (hpoles : polesOffNumericalRange A rfun) (epsilon : ℝ) :
    S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph
          (normalizedRationalSchur E j S rfun epsilon)) A =
      (((compactNormSup (E.carrier j)
        (fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun) + epsilon : ℝ) : ℂ)⁻¹) •
        rationalEval A rfun := by
  let c : ℂ := (((compactNormSup (E.carrier j)
    (fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun) + epsilon : ℝ) : ℂ)⁻¹)
  let f : ℂ → ℂ := fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun
  have hdenInterior : ∀ z ∈ interior (E.carrier j),
      rfun.denom.eval z ≠ 0 := fun z hz ↦ hfree z (interior_subset hz)
  calc
    S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph
          (normalizedRationalSchur E j S rfun epsilon)) A =
        S.biholomorph.conformalContourMatrixEval S.radius
          (fun z ↦ c * f z) A := by
      apply S.biholomorph.conformalContourMatrixEval_congr_boundary
      intro t
      rw [S.biholomorph.conformalSchurPullback_conformalCirclePoint
        S.boundaryData]
      simp only [normalizedRationalSchur, c, f, conformalCirclePoint]
    _ = c • S.biholomorph.conformalContourMatrixEval S.radius f A :=
      S.biholomorph.conformalContourMatrixEval_const_mul c f A
    _ = c • rationalEval A rfun := by
      rw [S.biholomorph.conformalContourMatrixEval_rational hn
        S.boundaryData A hWA rfun hdenInterior hpoles]

/-- A constant-two Schur estimate on one conformal stage implies the exact
constant-two rational estimate on every pole-free compact carrier. -/
theorem rational_bound_of_conformalStage_schur_bound
    {n : ℕ} (hn : 0 < n)
    (S : ConvexMetricConformalStage E j) (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius)
    (hschur : ∀ f : ℂ → ℂ, IsSchurFunction f →
      ‖S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph f) A‖ ≤ 2)
    (rfun : RatFunc ℂ)
    (hfree : ∀ z ∈ E.carrier j, rfun.denom.eval z ≠ 0)
    (hpoles : polesOffNumericalRange A rfun) :
    ‖rationalEval A rfun‖ ≤
      2 * compactNormSup (E.carrier j)
        (fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun) := by
  let f : ℂ → ℂ := fun z ↦ RatFunc.eval (RingHom.id ℂ) z rfun
  let M : ℝ := compactNormSup (E.carrier j) f
  have hfContinuous : ContinuousOn f (E.carrier j) := by
    simpa only [f, RatFunc.eval] using
      rfun.num.continuous.continuousOn.div
        rfun.denom.continuous.continuousOn hfree
  obtain ⟨z, hz, hM, -⟩ := compactNormSup_attained
    (E.compact j) (E.nonempty j) hfContinuous
  have hMnonneg : 0 ≤ M := by
    dsimp only [M]
    rw [hM]
    exact norm_nonneg _
  apply le_of_forall_pos_le_add
  intro delta hdelta
  let epsilon : ℝ := delta / 2
  have hepsilon : 0 < epsilon := div_pos hdelta (by norm_num)
  have hscale : 0 < M + epsilon := add_pos_of_nonneg_of_pos hMnonneg hepsilon
  have hs := hschur (normalizedRationalSchur E j S rfun epsilon)
    (normalizedRationalSchur_isSchur E j S rfun hfree hepsilon)
  rw [conformalContourMatrixEval_normalizedRationalSchur
    E j hn S A hWA rfun hfree hpoles epsilon] at hs
  have hnormscale :
      ‖((((M + epsilon : ℝ) : ℂ))⁻¹) • rationalEval A rfun‖ =
        (M + epsilon)⁻¹ * ‖rationalEval A rfun‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hscale]
  rw [hnormscale] at hs
  have hmain : ‖rationalEval A rfun‖ ≤ 2 * (M + epsilon) := by
    exact (inv_mul_le_iff₀' hscale).mp (by simpa [mul_comm] using hs)
  dsimp only [epsilon] at hmain
  change ‖rationalEval A rfun‖ ≤ 2 * M + delta
  linarith

end CrouzeixFormalization
