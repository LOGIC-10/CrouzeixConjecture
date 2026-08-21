import CrouzeixFormalization.CauchyCircleCalculus
import CrouzeixFormalization.CircleFourier
import CrouzeixFormalization.RationalSeriesBridge
import CrouzeixFormalization.SOSAlgebra
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cayley resolvents and their exact circle moments

For a finite complex matrix `F` with spectral radius strictly smaller than
one, the Cayley family

`P_α = α (α I - F)⁻¹`

has the norm-convergent Fourier expansion

`P_α = ∑ k, conj(α)^k F^k`.

This file proves the expansion from Gelfand's formula (so no hypothesis
`‖F‖ < 1` is imposed), proves Bochner integrability of the literal inverse
appearing in `cayleyResolvent`, and computes its positive and negative Haar
moments exactly.  The same statements are then transported to the concrete
continuous-operator model.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace CrouzeixFormalization

/-- The geometric Fourier series associated with the Cayley resolvent. -/
def cayleyGeometricSeries {n : ℕ} (F : CMatrix n) (α : Circle) : CMatrix n :=
  ∑' k : ℕ, circleConj α ^ k • F ^ k

/-- A spectral-radius bound by one gives absolute summability of all matrix
powers. -/
theorem summable_norm_matrix_pow_of_realSpectralRadius_lt_one
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Summable (fun k : ℕ ↦ ‖F ^ k‖) := by
  simpa using
    (summable_norm_pow_div_of_spectralRadius_lt hn F (R := 1) zero_lt_one hspec)

/-- Every circle fibre of the Cayley geometric series is absolutely
summable. -/
theorem summable_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (α : Circle) :
    Summable (fun k : ℕ ↦ circleConj α ^ k • F ^ k) := by
  apply Summable.of_norm
  refine (summable_norm_matrix_pow_of_realSpectralRadius_lt_one hn F hspec).congr ?_
  intro k
  rw [norm_smul]
  have hmode : ‖circleConj α ^ k‖ = 1 := by
    rw [norm_pow, circleConj_eq_conj, norm_star, Circle.norm_coe, one_pow]
  rw [hmode, one_mul]

/-- The geometric series depends continuously on the circle parameter. -/
theorem continuous_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Continuous (cayleyGeometricSeries F) := by
  apply continuous_tsum
  · intro k
    fun_prop [circleConj]
  · exact summable_norm_matrix_pow_of_realSpectralRadius_lt_one hn F hspec
  · intro k α
    rw [norm_smul]
    have hmode : ‖circleConj α ^ k‖ = 1 := by
      rw [norm_pow, circleConj_eq_conj, norm_star, Circle.norm_coe, one_pow]
    rw [hmode, one_mul]

/-- Hence the series is Bochner integrable for normalized Haar measure. -/
theorem integrable_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Integrable (cayleyGeometricSeries F) circleHaar :=
  CrouzeixFormalization.Continuous.integrable_circleHaar
    (continuous_cayleyGeometricSeries hn F hspec)

/-- The norm-convergent geometric series is the nonsingular inverse of
`I - conj(α) F`.  This uses summability of powers, not a norm bound on `F`. -/
theorem inverse_one_sub_circleConj_smul_eq_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (α : Circle) :
    (1 - circleConj α • F)⁻¹ = cayleyGeometricSeries F α := by
  let x : CMatrix n := circleConj α • F
  have hx : Summable (fun k : ℕ ↦ x ^ k) := by
    simpa only [x, smul_pow] using
      summable_cayleyGeometricSeries hn F hspec α
  let S : CMatrix n := ∑' k : ℕ, x ^ k
  have hright : (1 - x) * S = 1 := by
    simpa only [S] using hx.one_sub_mul_tsum_pow
  have hunit : IsUnit (1 - x) :=
    isUnit_iff_exists_inv.mpr ⟨S, hright⟩
  have hdet : IsUnit (1 - x).det :=
    (Matrix.isUnit_iff_isUnit_det (1 - x)).mp hunit
  have hinverse : (1 - x)⁻¹ = S := by
    calc
      (1 - x)⁻¹ = (1 - x)⁻¹ * 1 := by rw [Matrix.mul_one]
      _ = (1 - x)⁻¹ * ((1 - x) * S) := by rw [hright]
      _ = ((1 - x)⁻¹ * (1 - x)) * S := by rw [Matrix.mul_assoc]
      _ = S := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  simpa only [x, S, smul_pow, cayleyGeometricSeries] using hinverse

/-- On the unit circle, the literal Cayley resolvent agrees with its
spectral-radius-convergent geometric series. -/
theorem cayleyResolvent_eq_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (α : Circle) :
    cayleyResolvent F α = cayleyGeometricSeries F α := by
  have hinv : (α : ℂ)⁻¹ = circleConj α := by
    rfl
  rw [cayleyResolvent, cayleyDifference, Matrix.nonsing_inv_eq_ringInverse]
  change algebraMap ℂ (CMatrix n) (α : ℂ) * resolvent F (α : ℂ) = _
  rw [resolvent_eq_inv_smul_inverse_one_sub F α.coe_ne_zero,
    Algebra.smul_def, hinv]
  rw [← Matrix.mul_assoc, ← map_mul]
  rw [circle_mul_circleConj, map_one, Matrix.one_mul]
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using
    inverse_one_sub_circleConj_smul_eq_cayleyGeometricSeries hn F hspec α

/-- The literal matrix-valued Cayley family is continuous. -/
theorem continuous_cayleyResolvent
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Continuous (cayleyResolvent F) := by
  rw [show cayleyResolvent F = cayleyGeometricSeries F by
    funext α
    exact cayleyResolvent_eq_cayleyGeometricSeries hn F hspec α]
  exact continuous_cayleyGeometricSeries hn F hspec

/-- The literal matrix-valued Cayley family is Bochner integrable. -/
theorem integrable_cayleyResolvent
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Integrable (cayleyResolvent F) circleHaar :=
  CrouzeixFormalization.Continuous.integrable_circleHaar
    (continuous_cayleyResolvent hn F hspec)

/-! ## Exact matrix-valued Haar moments -/

/-- The `k`-th summand after multiplication by the positive mode `α^m`. -/
def positiveCayleyMomentTerm {n : ℕ} (F : CMatrix n) (m k : ℕ)
    (α : Circle) : CMatrix n :=
  (α : ℂ) ^ m • (circleConj α ^ k • F ^ k)

/-- The `k`-th summand after multiplication by the negative mode
`conj(α)^m`. -/
def negativeCayleyMomentTerm {n : ℕ} (F : CMatrix n) (m k : ℕ)
    (α : Circle) : CMatrix n :=
  circleConj α ^ m • (circleConj α ^ k • F ^ k)

theorem continuous_positiveCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) :
    Continuous (positiveCayleyMomentTerm F m k) := by
  change Continuous (fun α : Circle ↦
    (α : ℂ) ^ m • (circleConj α ^ k • F ^ k))
  fun_prop [circleConj]

theorem continuous_negativeCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) :
    Continuous (negativeCayleyMomentTerm F m k) := by
  change Continuous (fun α : Circle ↦
    circleConj α ^ m • (circleConj α ^ k • F ^ k))
  fun_prop [circleConj]

theorem integrable_positiveCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) :
    Integrable (positiveCayleyMomentTerm F m k) circleHaar :=
  CrouzeixFormalization.Continuous.integrable_circleHaar
    (continuous_positiveCayleyMomentTerm F m k)

theorem integrable_negativeCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) :
    Integrable (negativeCayleyMomentTerm F m k) circleHaar :=
  CrouzeixFormalization.Continuous.integrable_circleHaar
    (continuous_negativeCayleyMomentTerm F m k)

/-- Every positive weighted summand has the same norm as its matrix
coefficient. -/
@[simp] theorem norm_positiveCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) (α : Circle) :
    ‖positiveCayleyMomentTerm F m k α‖ = ‖F ^ k‖ := by
  rw [positiveCayleyMomentTerm, norm_smul, norm_smul]
  have hpos : ‖(α : ℂ) ^ m‖ = 1 := by
    rw [norm_pow, Circle.norm_coe, one_pow]
  have hneg : ‖circleConj α ^ k‖ = 1 := by
    rw [norm_pow, circleConj_eq_conj, norm_star, Circle.norm_coe, one_pow]
  rw [hpos, hneg, one_mul, one_mul]

/-- Every negative weighted summand has the same norm as its matrix
coefficient. -/
@[simp] theorem norm_negativeCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) (α : Circle) :
    ‖negativeCayleyMomentTerm F m k α‖ = ‖F ^ k‖ := by
  rw [negativeCayleyMomentTerm, norm_smul, norm_smul]
  have hm : ‖circleConj α ^ m‖ = 1 := by
    rw [norm_pow, circleConj_eq_conj, norm_star, Circle.norm_coe, one_pow]
  have hk : ‖circleConj α ^ k‖ = 1 := by
    rw [norm_pow, circleConj_eq_conj, norm_star, Circle.norm_coe, one_pow]
  rw [hm, hk, one_mul, one_mul]

/-- The integral of the `k`-th positive weighted summand is the Kronecker
coefficient selecting `k = m`. -/
theorem integral_positiveCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) (m k : ℕ) :
    ∫ α : Circle, positiveCayleyMomentTerm F m k α ∂circleHaar =
      if k = m then F ^ k else 0 := by
  have hfun : positiveCayleyMomentTerm F m k =
      fun α : Circle ↦ (circleConj α ^ k * (α : ℂ) ^ m) • F ^ k := by
    funext α
    simp only [positiveCayleyMomentTerm, smul_smul]
    rw [mul_comm]
  rw [hfun, integral_smul_const, integral_circleConj_pow_mul_pow]
  split <;> simp_all

/-- Every genuinely negative weighted summand has zero Haar mean. -/
theorem integral_negativeCayleyMomentTerm {n : ℕ}
    (F : CMatrix n) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∫ α : Circle, negativeCayleyMomentTerm F m k α ∂circleHaar = 0 := by
  have hfun : negativeCayleyMomentTerm F m k =
      fun α : Circle ↦ circleConj α ^ (m + k) • F ^ k := by
    funext α
    simp only [negativeCayleyMomentTerm, smul_smul, pow_add]
  rw [hfun, integral_smul_const, integral_circleConj_pow]
  have hmk : m + k ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le hm (Nat.le_add_right m k))
  rw [if_neg hmk, zero_smul]

/-- Absolute summability required to interchange the positive weighted
series with its Bochner integral. -/
theorem summable_integral_norm_positiveCayleyMomentTerm
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦
      ∫ α : Circle, ‖positiveCayleyMomentTerm F m k α‖ ∂circleHaar) := by
  refine (summable_norm_matrix_pow_of_realSpectralRadius_lt_one hn F hspec).congr ?_
  intro k
  simp

/-- Absolute summability required to interchange the negative weighted
series with its Bochner integral. -/
theorem summable_integral_norm_negativeCayleyMomentTerm
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    Summable (fun k : ℕ ↦
      ∫ α : Circle, ‖negativeCayleyMomentTerm F m k α‖ ∂circleHaar) := by
  refine (summable_norm_matrix_pow_of_realSpectralRadius_lt_one hn F hspec).congr ?_
  intro k
  simp

/-- Positive circle moments of the geometric series recover the exact
matrix powers. -/
theorem integral_pow_smul_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    ∫ α : Circle, (α : ℂ) ^ m • cayleyGeometricSeries F α ∂circleHaar =
      F ^ m := by
  have hfun :
      (fun α : Circle ↦ (α : ℂ) ^ m • cayleyGeometricSeries F α) =
        fun α : Circle ↦ ∑' k : ℕ, positiveCayleyMomentTerm F m k α := by
    funext α
    exact (Summable.tsum_const_smul ((α : ℂ) ^ m)
      (summable_cayleyGeometricSeries hn F hspec α)).symm
  rw [hfun, ← integral_tsum_of_summable_integral_norm
    (fun k ↦ integrable_positiveCayleyMomentTerm F m k)
    (summable_integral_norm_positiveCayleyMomentTerm hn F hspec m)]
  simp_rw [integral_positiveCayleyMomentTerm]
  exact tsum_ite_eq m (fun k ↦ F ^ k)

/-- All strictly negative circle moments of the geometric series vanish. -/
theorem integral_circleConj_pow_smul_cayleyGeometricSeries
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) {m : ℕ} (hm : 0 < m) :
    ∫ α : Circle, circleConj α ^ m • cayleyGeometricSeries F α
        ∂circleHaar = 0 := by
  have hfun :
      (fun α : Circle ↦ circleConj α ^ m • cayleyGeometricSeries F α) =
        fun α : Circle ↦ ∑' k : ℕ, negativeCayleyMomentTerm F m k α := by
    funext α
    exact (Summable.tsum_const_smul (circleConj α ^ m)
      (summable_cayleyGeometricSeries hn F hspec α)).symm
  rw [hfun, ← integral_tsum_of_summable_integral_norm
    (fun k ↦ integrable_negativeCayleyMomentTerm F m k)
    (summable_integral_norm_negativeCayleyMomentTerm hn F hspec m)]
  simp [integral_negativeCayleyMomentTerm F hm]

/-- Exact positive moments for the literal Cayley inverse family. -/
theorem integral_pow_smul_cayleyResolvent
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    ∫ α : Circle, (α : ℂ) ^ m • cayleyResolvent F α ∂circleHaar =
      F ^ m := by
  rw [show cayleyResolvent F = cayleyGeometricSeries F by
    funext α
    exact cayleyResolvent_eq_cayleyGeometricSeries hn F hspec α]
  exact integral_pow_smul_cayleyGeometricSeries hn F hspec m

/-- Exact negative moments for the literal Cayley inverse family. -/
theorem integral_circleConj_pow_smul_cayleyResolvent
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) {m : ℕ} (hm : 0 < m) :
    ∫ α : Circle, circleConj α ^ m • cayleyResolvent F α
        ∂circleHaar = 0 := by
  rw [show cayleyResolvent F = cayleyGeometricSeries F by
    funext α
    exact cayleyResolvent_eq_cayleyGeometricSeries hn F hspec α]
  exact integral_circleConj_pow_smul_cayleyGeometricSeries hn F hspec hm

/-- Positive-mode multiples of the Cayley family are themselves Bochner
integrable. -/
theorem integrable_pow_smul_cayleyResolvent
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    Integrable (fun α : Circle ↦ (α : ℂ) ^ m • cayleyResolvent F α)
      circleHaar := by
  apply CrouzeixFormalization.Continuous.integrable_circleHaar
  exact (by fun_prop : Continuous (fun α : Circle ↦ (α : ℂ) ^ m)).smul
    (continuous_cayleyResolvent hn F hspec)

/-- Negative-mode multiples of the Cayley family are themselves Bochner
integrable. -/
theorem integrable_circleConj_pow_smul_cayleyResolvent
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    Integrable (fun α : Circle ↦ circleConj α ^ m • cayleyResolvent F α)
      circleHaar := by
  apply CrouzeixFormalization.Continuous.integrable_circleHaar
  exact (by fun_prop [circleConj] :
    Continuous (fun α : Circle ↦ circleConj α ^ m)).smul
      (continuous_cayleyResolvent hn F hspec)

/-! ## Transport to the concrete continuous-operator model

We use `matrixOperatorCLM` from `CauchyCircleCalculus`; its norm bound is
exactly one for the transported matrix operator norm. -/

/-- The actual continuous-operator Cayley family corresponding to a
matrix `F`. -/
def cayleyResolventOperator {n : ℕ} (F : CMatrix n) (α : Circle) :
    CVector n →L[ℂ] CVector n :=
  matrixOperator (cayleyResolvent F α)

/-- The operator Cayley family is continuous. -/
theorem continuous_cayleyResolventOperator
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Continuous (cayleyResolventOperator F) := by
  letI : NeZero n := ⟨hn.ne'⟩
  exact (matrixOperatorCLM (n := n)).continuous.comp
    (continuous_cayleyResolvent hn F hspec)

/-- The operator Cayley family is Bochner integrable. -/
theorem integrable_cayleyResolventOperator
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) :
    Integrable (cayleyResolventOperator F) circleHaar :=
  CrouzeixFormalization.Continuous.integrable_circleHaar
    (continuous_cayleyResolventOperator hn F hspec)

/-- Exact positive moments after transporting the Cayley family to
continuous operators. -/
theorem integral_pow_smul_cayleyResolventOperator
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (m : ℕ) :
    ∫ α : Circle, (α : ℂ) ^ m • cayleyResolventOperator F α ∂circleHaar =
      (matrixOperator F) ^ m := by
  letI : NeZero n := ⟨hn.ne'⟩
  calc
    ∫ α : Circle, (α : ℂ) ^ m • cayleyResolventOperator F α ∂circleHaar =
        ∫ α : Circle,
          matrixOperatorCLM ((α : ℂ) ^ m • cayleyResolvent F α) ∂circleHaar := by
            congr 1
            funext α
            simp [cayleyResolventOperator]
    _ = matrixOperatorCLM
        (∫ α : Circle, (α : ℂ) ^ m • cayleyResolvent F α ∂circleHaar) :=
      matrixOperatorCLM.integral_comp_comm
        (integrable_pow_smul_cayleyResolvent hn F hspec m)
    _ = matrixOperatorCLM (F ^ m) := by
      rw [integral_pow_smul_cayleyResolvent hn F hspec m]
    _ = (matrixOperator F) ^ m := by
      rw [matrixOperatorCLM_apply]
      exact map_pow (Matrix.toEuclideanCLM (n := Fin n)) F m

/-- Exact negative moments after transporting the Cayley family to
continuous operators. -/
theorem integral_circleConj_pow_smul_cayleyResolventOperator
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) {m : ℕ} (hm : 0 < m) :
    ∫ α : Circle,
        circleConj α ^ m • cayleyResolventOperator F α ∂circleHaar = 0 := by
  letI : NeZero n := ⟨hn.ne'⟩
  calc
    ∫ α : Circle,
        circleConj α ^ m • cayleyResolventOperator F α ∂circleHaar =
        ∫ α : Circle,
          matrixOperatorCLM (circleConj α ^ m • cayleyResolvent F α)
            ∂circleHaar := by
              congr 1
              funext α
              simp [cayleyResolventOperator]
    _ = matrixOperatorCLM
        (∫ α : Circle, circleConj α ^ m • cayleyResolvent F α
          ∂circleHaar) :=
      matrixOperatorCLM.integral_comp_comm
        (integrable_circleConj_pow_smul_cayleyResolvent hn F hspec m)
    _ = matrixOperatorCLM 0 := by
      rw [integral_circleConj_pow_smul_cayleyResolvent hn F hspec hm]
    _ = 0 := by
      rw [matrixOperatorCLM_apply]
      exact map_zero (Matrix.toEuclideanCLM (n := Fin n))

end CrouzeixFormalization
