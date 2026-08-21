import CrouzeixFormalization.CircleFourier
import CrouzeixFormalization.MatrixFoundations
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Tactic

/-!
# Cauchy calculus on Euclidean circles

This file records the exact normalizations used when a Cauchy integral is
turned into a coefficient extractor.  The statements are first proved for an
arbitrary complex Banach space and are then specialized to complex matrices.

The matrix results are deliberately finite-dimensional, but the coefficient
extraction lemmas are Banach-space-valued.  Thus every integral below is a
Bochner integral, rather than an entrywise abbreviation.
-/

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Polynomial
open Filter MeasureTheory Metric Polynomial

namespace CrouzeixFormalization

/-- The Cauchy normalization `(2πi)⁻¹ ∮`. -/
def normalizedCircleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ → E) (c : ℂ) (R : ℝ) : E :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ z in C(c, R), f z

/-- A continuous function on a Euclidean circle is circle-integrable. -/
theorem circleIntegrable_of_continuousOn
    {E : Type*} [NormedAddCommGroup E]
    {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (sphere c R)) : CircleIntegrable f c R :=
  hf.circleIntegrable hR

/-- The normalized vector-valued Cauchy formula on a disk. -/
theorem normalizedCircleIntegral_cauchy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℂ → E} {c w : ℂ} {R : ℝ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    normalizedCircleIntegral (fun z => (z - w)⁻¹ • f z) c R = f w := by
  exact hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

/-- Cauchy's formula for a scalar polynomial. -/
theorem normalizedCircleIntegral_polynomial
    (p : ℂ[X]) {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    normalizedCircleIntegral (fun z => (z - w)⁻¹ * p.eval z) c R = p.eval w := by
  apply normalizedCircleIntegral_cauchy
  · have hp : Differentiable ℂ (fun z : ℂ => p.eval z) := p.differentiable
    exact ⟨hp.differentiableOn, hp.continuous.continuousOn⟩
  · exact hw

/-- Exact Laurent moment on any nondegenerate circle centered at zero. -/
theorem normalizedCircleIntegral_zpow (m : ℤ) {R : ℝ} (hR : 0 < R) :
    normalizedCircleIntegral (fun z : ℂ => z ^ m) 0 R =
      if m = -1 then 1 else 0 := by
  by_cases hm : m = -1
  · subst m
    simp only [normalizedCircleIntegral]
    simp_rw [zpow_neg_one]
    have hi := circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne'
    simp only [sub_zero] at hi
    rw [hi]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (2 * (Real.pi : ℂ) * Complex.I) = 1
    exact inv_mul_cancel₀ <|
      mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  · simp only [normalizedCircleIntegral]
    rw [show (∮ z in C((0 : ℂ), R), z ^ m) = 0 by
      simpa only [sub_zero] using circleIntegral.integral_sub_zpow_of_ne hm 0 0 R]
    simp [hm]

/-- Circle integrability of a Laurent monomial with a Banach-space coefficient. -/
theorem circleIntegrable_zpow_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℤ) (a : E) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (fun z : ℂ => z ^ m • a) 0 R := by
  apply ContinuousOn.circleIntegrable hR.le
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hz0 : z ≠ 0 := by
    intro hz0
    subst z
    have hzero : (0 : ℝ) = R := by
      simpa [Metric.mem_sphere] using hz
    exact hR.ne' hzero.symm
  exact (ContinuousAt.zpow₀ continuousAt_id m (Or.inl hz0)).smul continuousAt_const

/-- A Laurent mode extracts precisely one coefficient. -/
theorem normalizedCircleIntegral_zpow_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (j k : ℕ) (a : E) {R : ℝ} (hR : 0 < R) :
    normalizedCircleIntegral
        (fun z : ℂ => z ^ ((j : ℤ) - (k : ℤ) - 1) • a) 0 R =
      if j = k then a else 0 := by
  rw [normalizedCircleIntegral, circleIntegral.integral_smul_const]
  rw [show (∮ z in C((0 : ℂ), R), z ^ ((j : ℤ) - (k : ℤ) - 1)) =
      if j = k then 2 * (Real.pi : ℂ) * Complex.I else 0 by
    by_cases hjk : j = k
    · subst k
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne'
    · have hexp : (j : ℤ) - (k : ℤ) - 1 ≠ -1 := by
        omega
      rw [show (∮ z in C((0 : ℂ), R), z ^ ((j : ℤ) - (k : ℤ) - 1)) = 0 by
        simpa only [sub_zero] using
          circleIntegral.integral_sub_zpow_of_ne hexp 0 0 R]
      simp [hjk]]
  have htwoPiI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  by_cases hjk : j = k
  · simp only [hjk, if_true]
    exact inv_smul_smul₀ htwoPiI a
  · simp [hjk]

/-- A finite Laurent sum that implements coefficient extraction. -/
def cauchyCoefficientIntegrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N k : ℕ) (a : ℕ → E) (z : ℂ) : E :=
  ∑ j ∈ Finset.range N, z ^ ((j : ℤ) - (k : ℤ) - 1) • a j

/-- The finite Laurent coefficient extractor is circle-integrable. -/
theorem circleIntegrable_cauchyCoefficientIntegrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N k : ℕ) (a : ℕ → E) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (cauchyCoefficientIntegrand N k a) 0 R := by
  apply CircleIntegrable.fun_sum (Finset.range N)
  intro j hj
  exact circleIntegrable_zpow_smul _ _ hR

/-- Exact coefficient extraction for a finite Banach-space-valued polynomial. -/
theorem normalizedCircleIntegral_cauchyCoefficientIntegrand
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (N k : ℕ) (a : ℕ → E) {R : ℝ} (hR : 0 < R) :
    normalizedCircleIntegral (cauchyCoefficientIntegrand N k a) 0 R =
      if k < N then a k else 0 := by
  change normalizedCircleIntegral
      (fun z : ℂ => ∑ j ∈ Finset.range N,
        z ^ ((j : ℤ) - (k : ℤ) - 1) • a j) 0 R = _
  rw [normalizedCircleIntegral, circleIntegral.integral_fun_sum]
  · simp only [Finset.smul_sum]
    change (∑ j ∈ Finset.range N,
      normalizedCircleIntegral
        (fun z : ℂ => z ^ ((j : ℤ) - (k : ℤ) - 1) • a j) 0 R) = _
    simp_rw [normalizedCircleIntegral_zpow_smul _ _ _ hR]
    simp [Finset.sum_ite_eq', Finset.mem_range]
  · intro j hj
    exact circleIntegrable_zpow_smul _ _ hR

/-! ## Conjugate Fourier companion -/

/-- A finite Banach-space-valued polynomial in the positive circle modes. -/
def circlePositivePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (a : ℕ → E) (α : Circle) : E :=
  ∑ j ∈ Finset.range N, (α : ℂ) ^ j • a j

@[fun_prop] theorem continuous_circlePositivePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (a : ℕ → E) : Continuous (circlePositivePolynomial N a) := by
  unfold circlePositivePolynomial
  fun_prop

/-- The Haar/complex-conjugate version of Cauchy coefficient extraction. -/
theorem integral_circleConj_smul_circlePositivePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (N k : ℕ) (a : ℕ → E) :
    ∫ α : Circle, circleConj α ^ k • circlePositivePolynomial N a α ∂circleHaar =
      if k < N then a k else 0 := by
  have hfun :
      (fun α : Circle => circleConj α ^ k • circlePositivePolynomial N a α) =
        fun α => ∑ j ∈ Finset.range N,
          (circleConj α ^ k * (α : ℂ) ^ j) • a j := by
    funext α
    simp [circlePositivePolynomial, Finset.smul_sum, smul_smul]
  rw [hfun, integral_finset_sum]
  · simp_rw [integral_smul_const, integral_circleConj_pow_mul_pow]
    simp [Finset.mem_range]
  · intro j hj
    apply Continuous.integrable_circleHaar
    fun_prop [circleConj]

/-! ## Finite matrix-valued Cauchy products -/

/-- Factoring a nonzero scalar out of the resolvent gives the usual Neumann
variable `z⁻¹ • a`.  This algebraic identity does not use finite
dimensionality. -/
theorem resolvent_eq_inv_smul_inverse_one_sub
    {B : Type*} [Ring B] [Algebra ℂ B]
    (a : B) {z : ℂ} (hz : z ≠ 0) :
    resolvent a z = z⁻¹ • Ring.inverse (1 - z⁻¹ • a) := by
  have hfactor :
      algebraMap ℂ B z - a =
        algebraMap ℂ B z * (1 - z⁻¹ • a) := by
    rw [mul_sub, mul_one, Algebra.smul_def, ← mul_assoc, ← map_mul]
    simp [hz]
  have hcomm : Commute (algebraMap ℂ B z) (1 - z⁻¹ • a) :=
    Algebra.commutes z _
  have hu : IsUnit (algebraMap ℂ B z) :=
    (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ B)
  have hinv : Ring.inverse (algebraMap ℂ B z) = algebraMap ℂ B z⁻¹ := by
    rw [← mul_one (Ring.inverse (algebraMap ℂ B z))]
    apply (Ring.inverse_mul_eq_iff_eq_mul _ _ _ hu).2
    rw [← map_mul]
    simp [hz]
  rw [resolvent, hfactor, Ring.mul_inverse_rev' hcomm, hinv]
  exact (Algebra.commutes z⁻¹ (Ring.inverse (1 - z⁻¹ • a))).symm.trans
    (Algebra.smul_def z⁻¹ (Ring.inverse (1 - z⁻¹ • a))).symm

/-- Ring equivalences preserve the total ring inverse (including at
nonunits). -/
theorem ringEquiv_map_ringInverse
    {B C : Type*} [Ring B] [Ring C] (e : B ≃+* C) (x : B) :
    e (Ring.inverse x) = Ring.inverse (e x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    simp only [Ring.inverse_unit]
    rw [show e (↑u : B) = ↑(Units.map e.toMonoidHom u) by rfl,
      Ring.inverse_unit]
    rfl
  · have hex : ¬IsUnit (e x) := by
      intro he
      apply hx
      simpa using he.map e.symm
    rw [Ring.inverse_non_unit x hx, Ring.inverse_non_unit (e x) hex, map_zero]

/-- The concrete matrix/operator equivalence intertwines resolvents. -/
@[simp] theorem matrixOperator_resolvent
    {n : ℕ} (A : CMatrix n) (z : ℂ) :
    matrixOperator (resolvent A z) = resolvent (matrixOperator A) z := by
  unfold matrixOperator resolvent
  let e := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toRingEquiv
  change e (Ring.inverse (algebraMap ℂ (CMatrix n) z - A)) =
    Ring.inverse (algebraMap ℂ (CVector n →L[ℂ] CVector n) z - e A)
  rw [ringEquiv_map_ringInverse e]
  rw [e.map_sub]
  exact congrArg Ring.inverse <| congrArg (fun x => x - e A) <|
    AlgHomClass.commutes (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) z

/-- The first `N` terms in the Laurent expansion of the resolvent at infinity. -/
def truncatedResolventSeries {n : ℕ} (A : CMatrix n) (N : ℕ) (z : ℂ) : CMatrix n :=
  ∑ k ∈ Finset.range N, z ^ (-(k : ℤ) - 1) • A ^ k

theorem inv_mul_inv_pow_eq_zpow (z : ℂ) (k : ℕ) :
    z⁻¹ * (z⁻¹) ^ k = z ^ (-(k : ℤ) - 1) := by
  rw [show -(k : ℤ) - 1 = Int.negSucc k by omega, zpow_negSucc, pow_succ,
    mul_inv_rev, inv_pow]

/-- The Laurent truncation is the scalar multiple of the ordinary finite
geometric sum in the Neumann variable. -/
theorem truncatedResolventSeries_eq_inv_smul_geometric
    {n : ℕ} [NeZero n] (A : CMatrix n) (N : ℕ) (z : ℂ) :
    truncatedResolventSeries A N z =
      z⁻¹ • ∑ k ∈ Finset.range N, (z⁻¹ • A) ^ k := by
  rw [truncatedResolventSeries, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_pow, smul_smul, inv_mul_inv_pow_eq_zpow]

/-- Finite Neumann expansion of the matrix resolvent, including its exact
remainder. -/
theorem resolvent_eq_truncatedResolventSeries_add_remainder
    {n : ℕ} [NeZero n] (A : CMatrix n) (N : ℕ) {z : ℂ}
    (hAz : ‖A‖ < ‖z‖) :
    resolvent A z = truncatedResolventSeries A N z +
      z⁻¹ • ((z⁻¹ • A) ^ N * Ring.inverse (1 - z⁻¹ • A)) := by
  have hz : z ≠ 0 := by
    exact norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg A) hAz)
  have hx : ‖z⁻¹ • A‖ < 1 := by
    rw [norm_smul, norm_inv]
    exact (inv_mul_lt_one₀ (norm_pos_iff.mpr hz)).2 hAz
  have hneumann := NormedRing.inverse_one_sub_nth_order' N hx
  calc
    resolvent A z = z⁻¹ • Ring.inverse (1 - z⁻¹ • A) :=
      resolvent_eq_inv_smul_inverse_one_sub A hz
    _ = z⁻¹ • ((∑ k ∈ Finset.range N, (z⁻¹ • A) ^ k) +
        (z⁻¹ • A) ^ N * Ring.inverse (1 - z⁻¹ • A)) :=
      congrArg (fun y : CMatrix n => z⁻¹ • y) hneumann
    _ = truncatedResolventSeries A N z +
        z⁻¹ • ((z⁻¹ • A) ^ N * Ring.inverse (1 - z⁻¹ • A)) := by
      rw [smul_add, ← truncatedResolventSeries_eq_inv_smul_geometric A N z]

/-- The finite product obtained by multiplying a degree-`< N` scalar
polynomial by the first `N` Laurent terms of the resolvent.  It is written as
a double sum so that every coefficient extraction is explicit. -/
def truncatedPolynomialResolventProduct {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) (N : ℕ) (z : ℂ) : CMatrix n :=
  ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
    z ^ ((j : ℤ) - (k : ℤ) - 1) •
      (algebraMap ℂ (CMatrix n) (p.coeff j) * A ^ k)

theorem zpow_mul_zpow_resolvent_exponent
    {z : ℂ} (hz : z ≠ 0) (j k : ℕ) :
    z ^ j * z ^ (-(k : ℤ) - 1) = z ^ ((j : ℤ) - (k : ℤ) - 1) := by
  rw [← zpow_natCast, ← zpow_add₀ hz]
  congr 1
  omega

/-- An explicit coefficient bound for a polynomial on `|z| = R`. -/
def polynomialRadiusBound (p : ℂ[X]) (R : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j‖ * R ^ j

theorem polynomialRadiusBound_nonneg (p : ℂ[X]) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ polynomialRadiusBound p R := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

theorem norm_polynomial_eval_le_radiusBound
    (p : ℂ[X]) {z : ℂ} {R : ℝ} (hz : ‖z‖ = R) :
    ‖p.eval z‖ ≤ polynomialRadiusBound p R := by
  rw [Polynomial.eval_eq_sum_range]
  calc
    ‖∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * z ^ j‖ ≤
        ∑ j ∈ Finset.range (p.natDegree + 1), ‖p.coeff j * z ^ j‖ :=
      norm_sum_le _ _
    _ = polynomialRadiusBound p R := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [norm_mul, norm_pow, hz]

/-- The Neumann inverse has the standard geometric-series bound, uniformly
on a circle lying strictly outside the matrix norm. -/
theorem norm_inverse_one_sub_inv_smul_le
    {n : ℕ} [NeZero n] (A : CMatrix n) {z : ℂ} {R : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R) (hz : z ∈ sphere 0 R) :
    ‖Ring.inverse (1 - z⁻¹ • A)‖ ≤ (1 - ‖A‖ / R)⁻¹ := by
  have hznorm : ‖z‖ = R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hznorm.symm ▸ hR)
  have hxnorm : ‖z⁻¹ • A‖ = ‖A‖ / R := by
    rw [norm_smul, norm_inv, hznorm, div_eq_mul_inv]
    ring
  have hq : ‖A‖ / R < 1 := (div_lt_one hR).2 hAR
  have hx : ‖z⁻¹ • A‖ < 1 := hxnorm.trans_lt hq
  rw [← geom_series_eq_inverse (z⁻¹ • A) hx]
  have hbound := tsum_geometric_le_of_norm_lt_one (z⁻¹ • A) hx
  simpa [hxnorm] using hbound

/-- Uniform geometric remainder estimate for the Laurent resolvent
truncation on `|z| = R`. -/
theorem norm_resolvent_sub_truncatedResolventSeries_le
    {n : ℕ} [NeZero n] (A : CMatrix n) (N : ℕ) {z : ℂ} {R : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R) (hz : z ∈ sphere 0 R) :
    ‖resolvent A z - truncatedResolventSeries A N z‖ ≤
      R⁻¹ * ((‖A‖ / R) ^ N * (1 - ‖A‖ / R)⁻¹) := by
  have hznorm : ‖z‖ = R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hAz : ‖A‖ < ‖z‖ := hznorm ▸ hAR
  have hxnorm : ‖z⁻¹ • A‖ = ‖A‖ / R := by
    rw [norm_smul, norm_inv, hznorm, div_eq_mul_inv]
    ring
  rw [resolvent_eq_truncatedResolventSeries_add_remainder A N hAz]
  simp only [add_sub_cancel_left, norm_smul, norm_inv, hznorm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hR.le)
  calc
    ‖(z⁻¹ • A) ^ N * Ring.inverse (1 - z⁻¹ • A)‖ ≤
        ‖(z⁻¹ • A) ^ N‖ * ‖Ring.inverse (1 - z⁻¹ • A)‖ :=
      norm_mul_le _ _
    _ ≤ (‖A‖ / R) ^ N * ‖Ring.inverse (1 - z⁻¹ • A)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_pow_le _ _).trans_eq (congrArg (· ^ N) hxnorm)
    _ ≤ (‖A‖ / R) ^ N * (1 - ‖A‖ / R)⁻¹ := by
      apply mul_le_mul_of_nonneg_left
        (norm_inverse_one_sub_inv_smul_le A hR hAR hz)
        (pow_nonneg (div_nonneg (norm_nonneg A) hR.le) N)

/-- On a nonzero point, the explicit double sum really is the product of
`p(z)` with the finite Laurent resolvent series. -/
theorem truncatedPolynomialResolventProduct_eq
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) (N : ℕ)
    (hp : p.natDegree < N) {z : ℂ} (hz : z ≠ 0) :
    truncatedPolynomialResolventProduct A p N z =
      p.eval z • truncatedResolventSeries A N z := by
  rw [truncatedPolynomialResolventProduct, truncatedResolventSeries,
    Polynomial.eval_eq_sum_range' hp, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_smul]
  simp only [Algebra.smul_def]
  rw [← mul_assoc, ← map_mul]
  have hs : z ^ ((j : ℤ) - (k : ℤ) - 1) * p.coeff j =
      p.coeff j * z ^ j * z ^ (-(k : ℤ) - 1) := by
    rw [mul_assoc, zpow_mul_zpow_resolvent_exponent hz]
    ring
  rw [hs]

/-- The matrix-valued Cauchy integrand `p(z) (zI-A)⁻¹`. -/
def matrixCauchyResolventIntegrand {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) (z : ℂ) : CMatrix n :=
  p.eval z • resolvent A z

/-- The matrix-valued Cauchy integrand is Bochner-integrable on every circle
whose radius is strictly larger than `‖A‖`. -/
theorem circleIntegrable_matrixCauchyResolventIntegrand
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) {R : ℝ}
    (hAR : ‖A‖ < R) :
    CircleIntegrable (matrixCauchyResolventIntegrand A p) 0 R := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg A) hAR
  apply ContinuousOn.circleIntegrable hR.le
  intro z hz
  have hznorm : ‖z‖ = R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hzres : z ∈ resolventSet ℂ A :=
    spectrum.mem_resolventSet_of_norm_lt (hznorm ▸ hAR)
  apply ContinuousAt.continuousWithinAt
  exact (p.differentiable z).continuousAt.smul
    (spectrum.hasDerivAt_resolvent hzres).continuousAt

/-- Pointwise geometric estimate comparing the genuine matrix Cauchy
integrand with its explicit finite Laurent product. -/
theorem norm_matrixCauchyResolventIntegrand_sub_truncated_le
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) (N : ℕ)
    (hp : p.natDegree < N) {z : ℂ} {R : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R) (hz : z ∈ sphere 0 R) :
    ‖matrixCauchyResolventIntegrand A p z -
        truncatedPolynomialResolventProduct A p N z‖ ≤
      polynomialRadiusBound p R *
        (R⁻¹ * ((‖A‖ / R) ^ N * (1 - ‖A‖ / R)⁻¹)) := by
  have hznorm : ‖z‖ = R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp (hznorm.symm ▸ hR)
  rw [matrixCauchyResolventIntegrand,
    truncatedPolynomialResolventProduct_eq A p N hp hz0, ← smul_sub, norm_smul]
  exact mul_le_mul
    (norm_polynomial_eval_le_radiusBound p hznorm)
    (norm_resolvent_sub_truncatedResolventSeries_le A N hR hAR hz)
    (norm_nonneg _) (polynomialRadiusBound_nonneg p hR.le)

/-- Bochner circle-integrability of the finite matrix Cauchy product. -/
theorem circleIntegrable_truncatedPolynomialResolventProduct
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) (N : ℕ) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (truncatedPolynomialResolventProduct A p N) 0 R := by
  unfold truncatedPolynomialResolventProduct
  apply CircleIntegrable.fun_sum (Finset.range N)
  intro k hk
  apply CircleIntegrable.fun_sum (Finset.range N)
  intro j hj
  exact circleIntegrable_zpow_smul _ _ hR

/-- Exact evaluation of a polynomial in a matrix from the finite Cauchy
product.  This is already an operator-valued Bochner integral identity. -/
theorem normalizedCircleIntegral_truncatedPolynomialResolventProduct
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) (N : ℕ)
    (hp : p.natDegree < N) {R : ℝ} (hR : 0 < R) :
    normalizedCircleIntegral (truncatedPolynomialResolventProduct A p N) 0 R =
      polynomialEval A p := by
  unfold truncatedPolynomialResolventProduct
  rw [normalizedCircleIntegral, circleIntegral.integral_fun_sum]
  · simp only [Finset.smul_sum]
    change (∑ k ∈ Finset.range N,
      normalizedCircleIntegral
        (cauchyCoefficientIntegrand N k
          (fun j => algebraMap ℂ (CMatrix n) (p.coeff j) * A ^ k)) 0 R) = _
    have hsum :
        (∑ k ∈ Finset.range N,
          normalizedCircleIntegral
            (cauchyCoefficientIntegrand N k
              (fun j => algebraMap ℂ (CMatrix n) (p.coeff j) * A ^ k)) 0 R) =
          ∑ k ∈ Finset.range N,
            algebraMap ℂ (CMatrix n) (p.coeff k) * A ^ k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [normalizedCircleIntegral_cauchyCoefficientIntegrand N k _ hR]
      simp [Finset.mem_range.mp hk]
    rw [hsum]
    rw [polynomialEval, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℂ (CMatrix n)) hp A]
  · intro k hk
    apply CircleIntegrable.fun_sum (Finset.range N)
    intro j hj
    exact circleIntegrable_zpow_smul _ _ hR

/-- A convenient `N`-independent prefactor for the Cauchy/Neumann error. -/
def circleCauchyErrorPrefactor {n : ℕ} [NeZero n]
    (A : CMatrix n) (p : ℂ[X]) (R : ℝ) : ℝ :=
  ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ *
    (2 * Real.pi * R *
      (polynomialRadiusBound p R * (R⁻¹ * (1 - ‖A‖ / R)⁻¹)))

/-- Quantitative Bochner-integral error between the genuine resolvent
integral and polynomial evaluation. -/
theorem norm_normalizedCircleIntegral_matrixCauchy_sub_polynomialEval_le
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) (N : ℕ)
    (hp : p.natDegree < N) {R : ℝ} (hAR : ‖A‖ < R) :
    ‖normalizedCircleIntegral (matrixCauchyResolventIntegrand A p) 0 R -
        polynomialEval A p‖ ≤
      circleCauchyErrorPrefactor A p R * (‖A‖ / R) ^ N := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg A) hAR
  have hactual := circleIntegrable_matrixCauchyResolventIntegrand A p hAR
  have htruncated :=
    circleIntegrable_truncatedPolynomialResolventProduct A p N hR
  have hraw :
      ‖∮ z in C((0 : ℂ), R),
          matrixCauchyResolventIntegrand A p z -
            truncatedPolynomialResolventProduct A p N z‖ ≤
        2 * Real.pi * R *
          (polynomialRadiusBound p R *
            (R⁻¹ * ((‖A‖ / R) ^ N * (1 - ‖A‖ / R)⁻¹))) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hR.le
    intro z hz
    exact norm_matrixCauchyResolventIntegrand_sub_truncated_le
      A p N hp hR hAR hz
  rw [← normalizedCircleIntegral_truncatedPolynomialResolventProduct A p N hp hR]
  rw [normalizedCircleIntegral, normalizedCircleIntegral, ← smul_sub,
    ← circleIntegral.integral_sub hactual htruncated, norm_smul]
  have hmul := mul_le_mul_of_nonneg_left hraw
    (norm_nonneg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹))
  unfold circleCauchyErrorPrefactor
  convert hmul using 1
  ring

/-- The genuine matrix resolvent realizes polynomial functional calculus on
every circle `|z| = R` with `‖A‖ < R`:

`(2πi)⁻¹ ∮ p(z) (zI-A)⁻¹ dz = p(A)`.
-/
theorem normalizedCircleIntegral_matrixCauchyResolventIntegrand
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) {R : ℝ}
    (hAR : ‖A‖ < R) :
    normalizedCircleIntegral (matrixCauchyResolventIntegrand A p) 0 R =
      polynomialEval A p := by
  let q : ℝ := ‖A‖ / R
  let K : ℝ := circleCauchyErrorPrefactor A p R
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg A) hAR
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg A) hR.le
  have hq1 : q < 1 := (div_lt_one hR).2 hAR
  have hbound : ∀ m : ℕ,
      ‖normalizedCircleIntegral (matrixCauchyResolventIntegrand A p) 0 R -
          polynomialEval A p‖ ≤ K * q ^ (p.natDegree + 1 + m) := by
    intro m
    exact norm_normalizedCircleIntegral_matrixCauchy_sub_polynomialEval_le
      A p (p.natDegree + 1 + m) (by omega) hAR
  have hpow : Tendsto (fun m : ℕ => q ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto (fun m : ℕ => K * q ^ (p.natDegree + 1 + m))
      atTop (nhds 0) := by
    convert hpow.const_mul (K * q ^ (p.natDegree + 1)) using 1
    · funext m
      rw [pow_add]
      ring
    · simp
  have hnormzero :
      ‖normalizedCircleIntegral (matrixCauchyResolventIntegrand A p) 0 R -
          polynomialEval A p‖ = 0 := by
    apply le_antisymm
    · exact ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
    · exact norm_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp hnormzero)

/-! ## Operator-valued form -/

/-- The matrix-to-operator equivalence, regarded as a continuous linear map.
Its norm bound is exactly one because the transported matrix norm was chosen
for this purpose. -/
noncomputable def matrixOperatorCLM {n : ℕ} [NeZero n] :
    CMatrix n →L[ℂ] (CVector n →L[ℂ] CVector n) :=
  LinearMap.mkContinuous
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap
    1 fun A => by
      change ‖matrixOperator A‖ ≤ 1 * ‖A‖
      rw [one_mul, norm_matrixOperator]

@[simp] theorem matrixOperatorCLM_apply
    {n : ℕ} [NeZero n] (A : CMatrix n) :
    matrixOperatorCLM A = matrixOperator A := rfl

/-- Continuous linear maps commute with the normalized circle integral.  This
specialization packages the matrix-to-operator passage used below. -/
theorem matrixOperator_normalizedCircleIntegral
    {n : ℕ} [NeZero n] {f : ℂ → CMatrix n} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) :
    matrixOperator (normalizedCircleIntegral f c R) =
      normalizedCircleIntegral (fun z => matrixOperator (f z)) c R := by
  let L := matrixOperatorCLM (n := n)
  change L ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(c, R), f z)) =
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      (∮ z in C(c, R), L (f z))
  rw [map_smul]
  congr 1
  unfold circleIntegral
  rw [← L.intervalIntegral_comp_comm hf.out]
  congr 1
  funext θ
  exact L.map_smul_of_tower _ _

/-- The operator-valued Cauchy integrand associated to the concrete matrix
operator. -/
def operatorCauchyResolventIntegrand {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) (z : ℂ) : CVector n →L[ℂ] CVector n :=
  p.eval z • resolvent (matrixOperator A) z

theorem operatorCauchyResolventIntegrand_eq_matrixOperator
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) (z : ℂ) :
    operatorCauchyResolventIntegrand A p z =
      matrixOperator (matrixCauchyResolventIntegrand A p z) := by
  simp [operatorCauchyResolventIntegrand, matrixCauchyResolventIntegrand,
    ← matrixOperator_resolvent]
  exact (map_smul (matrixOperatorCLM (n := n)) (p.eval z) (resolvent A z)).symm

/-- Operator-valued polynomial functional calculus obtained from the same
Bochner Cauchy integral. -/
theorem normalizedCircleIntegral_operatorCauchyResolventIntegrand
    {n : ℕ} [NeZero n] (A : CMatrix n) (p : ℂ[X]) {R : ℝ}
    (hAR : ‖A‖ < R) :
    normalizedCircleIntegral (operatorCauchyResolventIntegrand A p) 0 R =
      aeval (matrixOperator A) p := by
  have hi := circleIntegrable_matrixCauchyResolventIntegrand A p hAR
  rw [show operatorCauchyResolventIntegrand A p =
      fun z => matrixOperator (matrixCauchyResolventIntegrand A p z) by
    funext z
    exact operatorCauchyResolventIntegrand_eq_matrixOperator A p z]
  rw [← matrixOperator_normalizedCircleIntegral hi,
    normalizedCircleIntegral_matrixCauchyResolventIntegrand A p hAR,
    matrixOperator_polynomialEval]

/-- The matrix-power specialization of coefficient extraction. -/
theorem normalizedCircleIntegral_matrixPowers
    {n : ℕ} [NeZero n] (A : CMatrix n) (N k : ℕ) {R : ℝ} (hR : 0 < R) :
    normalizedCircleIntegral
        (cauchyCoefficientIntegrand N k (fun j => A ^ j)) 0 R =
      if k < N then A ^ k else 0 :=
  normalizedCircleIntegral_cauchyCoefficientIntegrand N k (fun j => A ^ j) hR

/-- The conjugate-Haar companion for matrix powers. -/
theorem integral_circleConj_smul_matrixPowerPolynomial
    {n : ℕ} [NeZero n] (A : CMatrix n) (N k : ℕ) :
    ∫ α : Circle,
        circleConj α ^ k • circlePositivePolynomial N (fun j => A ^ j) α
        ∂circleHaar =
      if k < N then A ^ k else 0 :=
  integral_circleConj_smul_circlePositivePolynomial N k (fun j => A ^ j)

/-!
## Deliberate scope boundary

The exact identities above are proved for Euclidean circles.  Extending the
last two functional-calculus formulas verbatim to an arbitrary positively
oriented analytic Jordan curve requires a Banach-algebra-valued Cauchy
integral theorem for a regular Jordan parametrization, with winding number
one on the enclosed spectrum.  Mathlib's `circleIntegral` API supplies the
needed Bochner and Cauchy theorems on circles, but at the pinned revision it
does not expose that Jordan-curve theorem in a form that can be instantiated
with `z ↦ p(z) • resolvent A z`.  No such extension is assumed in this file.
-/

end CrouzeixFormalization
