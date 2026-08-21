import CrouzeixFormalization.ConformalFiberMoments

/-!
# Spectral-radius control for nonconstant finite Blaschke products

A nonconstant finite Blaschke product maps the open disk strictly into the
open disk.  On a conformal circle strictly inside the circle on which the
product is scaled, compactness therefore gives a uniform scalar bound
strictly below one.  Preservation of powers by the localized conformal
calculus and the elementary fixed-contour estimate then force one positive
power of the matrix evaluation to have norm below one.  The spectral-radius
power inequality finishes the argument.
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {U : Set ℂ} {center : ℂ}

/-- An admissible Blaschke factor is strictly contractive in the open disk. -/
theorem norm_blaschkeFactor_lt_one_of_mem_unitDisk
    {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blaschkeFactor a z‖ < 1 := by
  have hzNorm : ‖z‖ < 1 := by
    simpa only [mem_ball_zero_iff] using hz
  have hden : 1 - star a * z ≠ 0 :=
    blaschke_denominator_ne_zero ha hzNorm.le
  rw [blaschkeFactor, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hden)).mpr
    (norm_sub_lt_norm_one_sub_star_mul ha hzNorm)

/-- A positive-degree finite Blaschke product is strictly contractive in the
open disk. -/
theorem norm_finiteBlaschke_lt_one_of_mem_unitDisk
    {q : ℕ} (hq : 0 < q) (c : Circle) (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖finiteBlaschke c a z‖ < 1 := by
  rw [finiteBlaschke, norm_mul, Circle.norm_coe, one_mul, norm_prod]
  letI : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
  let i : Fin q := Classical.arbitrary (Fin q)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg _)
    (norm_blaschkeFactor_lt_one_of_mem_unitDisk (ha i) hz)
    (Finset.prod_le_one
      (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦
        (norm_blaschkeFactor_lt_one_of_mem_unitDisk (ha j) hz).le))

/-- A positive-degree scaled finite Blaschke product is strictly contractive
throughout its conformal inner domain. -/
theorem norm_conformalScaledFiniteBlaschke_lt_one
    {q : ℕ} (hq : 0 < q)
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    {w : ℂ} (hw : w ∈ conformalInnerDomain e r) :
    ‖conformalScaledFiniteBlaschke e r c a w‖ < 1 := by
  rcases hw with ⟨z, hz, rfl⟩
  have hzUnit : z ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball B.radius_lt_one.le hz
  have hscaled : z / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos B.radius_pos]
    exact (div_lt_one B.radius_pos).mpr
      (by simpa only [mem_ball_zero_iff] using hz)
  unfold conformalScaledFiniteBlaschke
  rw [e.phi_psi hzUnit]
  exact norm_finiteBlaschke_lt_one_of_mem_unitDisk hq c a
    (fun i ↦ (haRadius i).trans B.radius_lt_one) hscaled

/-- If one positive power of a finite matrix has norm below one, then the
real spectral radius of the matrix is below one. -/
theorem realSpectralRadius_lt_one_of_norm_pow_lt_one
    {n k : ℕ} [NeZero n] (F : CMatrix n) (hk : 0 < k)
    (hnorm : ‖F ^ k‖ < 1) :
    realSpectralRadius F < 1 := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  have hk0 : k ≠ 0 := Nat.ne_of_gt hk
  have hnormENN : (‖F ^ k‖₊ : ℝ≥0∞) < 1 := by
    exact_mod_cast hnorm
  have hsrPow : spectralRadius ℂ F ^ k < 1 :=
    (spectrum.spectralRadius_pow_le F k hk0).trans_lt
      ((spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) (F ^ k)).trans_lt
        hnormENN)
  have hsr : spectralRadius ℂ F < 1 := by
    by_contra hnot
    have hone : (1 : ℝ≥0∞) ≤ spectralRadius ℂ F := le_of_not_gt hnot
    have honePow : (1 : ℝ≥0∞) ^ k ≤ spectralRadius ℂ F ^ k :=
      pow_le_pow_left' hone k
    exact (not_lt_of_ge (by simpa using honePow)) hsrPow
  have hfinite : spectralRadius ℂ F ≠ ∞ :=
    spectralRadius_ne_top_matrix (NeZero.pos n) F
  rw [realSpectralRadius, ← ENNReal.toReal_one,
    ENNReal.toReal_lt_toReal hfinite ENNReal.one_ne_top]
  exact hsr

/-- On an inner contour, a positive-degree scaled finite Blaschke evaluation
has a positive power whose matrix norm is strictly below one. -/
theorem exists_norm_pow_conformalScaledFiniteBlaschke_innerContourEval_lt_one
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ) (hq : 0 < q)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    ∃ k : ℕ, 0 < k ∧
      ‖e.conformalContourMatrixEval s
          (conformalScaledFiniteBlaschke e r c a) A ^ k‖ < 1 := by
  let f : ℂ → ℂ := conformalScaledFiniteBlaschke e r c a
  have hfU : DifferentiableOn ℂ f U :=
    differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius
  have hinnerSubset : conformalInnerDomain e r ⊆ U :=
    subset_closure.trans (e.closure_conformalInnerDomain_subset B)
  have hfInner : DifferentiableOn ℂ f (conformalInnerDomain e r) :=
    hfU.mono hinnerSubset
  have hpointOuter (t : ℝ) :
      conformalCirclePoint e s t ∈ conformalInnerDomain e r := by
    refine ⟨circleMap 0 s t, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos Bs.radius_pos]
    exact hsr
  have hscalarContinuous : Continuous (fun t : ℝ ↦
      f (conformalCirclePoint e s t)) :=
    hfInner.continuousOn.comp_continuous
      Bs.point_contDiff.continuous hpointOuter
  have hnormContinuous : Continuous (fun t : ℝ ↦
      ‖f (conformalCirclePoint e s t)‖) :=
    hscalarContinuous.norm
  obtain ⟨t₀, ht₀, ht₀max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr contourPeriod_nonneg) hnormContinuous.continuousOn
  let M : ℝ := ‖f (conformalCirclePoint e s t₀)‖
  have hMnonneg : 0 ≤ M := norm_nonneg _
  have hMlt : M < 1 := by
    exact norm_conformalScaledFiniteBlaschke_lt_one hq e B c a haRadius
      (hpointOuter t₀)
  have hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖f (conformalCirclePoint e s t)‖ ≤ M := by
    intro t ht
    exact ht₀max ht
  let C : ℝ := e.conformalCalculusConstant s A
  have htend : Tendsto (fun k : ℕ ↦ M ^ k * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hMnonneg hMlt).mul_const C
  have heventuallySmall : ∀ᶠ k : ℕ in atTop, M ^ k * C < 1 :=
    htend.eventually_lt_const zero_lt_one
  have heventuallyPos : ∀ᶠ k : ℕ in atTop, 0 < k :=
    eventually_atTop.2 ⟨1, fun k hk ↦ Nat.zero_lt_of_lt hk⟩
  obtain ⟨k, hkSmall, hkPos⟩ :=
    (heventuallySmall.and heventuallyPos).exists
  refine ⟨k, hkPos, ?_⟩
  have hclosureSubset : closure (conformalInnerDomain e s) ⊆
      conformalInnerDomain e r := by
    rw [Bs.closure_eq_image]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedBall_subset_ball hsr hz, rfl⟩
  have hpowContinuous : ContinuousOn (fun z ↦ f z ^ k)
      (closure (conformalInnerDomain e s)) :=
    (hfInner.continuousOn.mono hclosureSubset).pow k
  have hpowBoundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖f (conformalCirclePoint e s t) ^ k‖ ≤ M ^ k := by
    intro t ht
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hboundary t ht) k
  have hEvalBound :
      ‖e.conformalContourMatrixEval s (fun z ↦ f z ^ k) A‖ ≤
        M ^ k * C := by
    exact e.norm_conformalContourMatrixEval_le Bs A hWA
      (fun z ↦ f z ^ k) hpowContinuous (M ^ k) hpowBoundary
  have hpowEval :
      e.conformalContourMatrixEval s (fun z ↦ f z ^ k) A =
        e.conformalContourMatrixEval s f A ^ k :=
    conformalContourMatrixEval_pow_of_inner
      e Bs hsr B.radius_lt_one hfInner A hWA k
  rw [← hpowEval]
  exact hEvalBound.trans_lt hkSmall

/-- The inner-contour evaluation of a positive-degree scaled finite Blaschke
product has real spectral radius strictly below one. -/
theorem realSpectralRadius_conformalScaledFiniteBlaschke_innerContourEval_lt_one
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ) (hq : 0 < q)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    realSpectralRadius
      (e.conformalContourMatrixEval s
        (conformalScaledFiniteBlaschke e r c a) A) < 1 := by
  obtain ⟨k, hk, hnorm⟩ :=
    exists_norm_pow_conformalScaledFiniteBlaschke_innerContourEval_lt_one
      e Bs B hsr c a hq haRadius A hWA
  exact realSpectralRadius_lt_one_of_norm_pow_lt_one _ hk hnorm

/-- Fully concrete inner-contour bound for a positive-degree scaled finite
Blaschke product.  In particular, the former spectral-radius hypothesis is
now a theorem rather than an input. -/
theorem norm_conformalScaledFiniteBlaschke_innerContourEval_le_two_of_pos
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ) (hq : 0 < q)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    ‖e.conformalContourMatrixEval s
      (conformalScaledFiniteBlaschke e r c a) A‖ ≤ 2 := by
  exact norm_conformalScaledFiniteBlaschke_innerContourEval_le_two
    e Bs B hsr c a hq haRadius A hWA
      (realSpectralRadius_conformalScaledFiniteBlaschke_innerContourEval_lt_one
        e Bs B hsr c a hq haRadius A hWA)

end CrouzeixFormalization
