import CrouzeixFormalization.Telescoping
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic

/-!
# Finite Fourier averaging on the complex unit circle

This file transports the normalized Haar probability measure on
`AddCircle (2 * π)` to `Circle`, proves exact orthogonality of the circle
characters, and applies the resulting finite Parseval identities to the
telescoping vectors used in the sharp numerical-range argument.
-/

noncomputable section

open scoped ComplexConjugate Real
open MeasureTheory

namespace CrouzeixFormalization

instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

instance : MeasurableSpace Circle := borel Circle

instance : BorelSpace Circle := ⟨rfl⟩

@[simp] theorem homeomorphCircle'_apply (t : AddCircle (2 * Real.pi)) :
    AddCircle.homeomorphCircle' t = AddCircle.toCircle t := by
  induction t using QuotientAddGroup.induction_on with
  | _ x =>
      rw [AddCircle.homeomorphCircle'_apply_mk, AddCircle.toCircle_apply_mk,
        div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul]

/-- The normalized Haar probability measure on the complex unit circle.

It is the pushforward of Mathlib's normalized Haar probability measure on
`AddCircle (2 * π)` through the canonical homeomorphism with `Circle`.
-/
def circleHaar : Measure Circle :=
  Measure.map AddCircle.homeomorphCircle' AddCircle.haarAddCircle

instance : IsProbabilityMeasure circleHaar :=
  Measure.isProbabilityMeasure_map
    AddCircle.homeomorphCircle'.continuous.measurable.aemeasurable

/-- Integration against `circleHaar` is integration on `AddCircle (2π)`
after applying the canonical circle parametrization. -/
theorem integral_circleHaar_eq_addCircle
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : Circle → G) :
    ∫ α, f α ∂circleHaar =
      ∫ t : AddCircle (2 * Real.pi), f (AddCircle.toCircle t) ∂AddCircle.haarAddCircle := by
  rw [circleHaar]
  simpa only [homeomorphCircle'_apply] using
    AddCircle.homeomorphCircle'.isClosedEmbedding.integral_map
      (μ := AddCircle.haarAddCircle) f

/-- The integer character `α ↦ α^n` on the complex unit circle. -/
def circleChar (n : ℤ) (α : Circle) : ℂ := (α : ℂ) ^ n

@[simp] theorem circleChar_zero (α : Circle) : circleChar 0 α = 1 := by
  simp [circleChar]

@[simp] theorem circleChar_add (m n : ℤ) (α : Circle) :
    circleChar (m + n) α = circleChar m α * circleChar n α := by
  simp [circleChar, zpow_add₀ α.coe_ne_zero]

theorem circleChar_comp_toCircle (n : ℤ) (t : AddCircle (2 * Real.pi)) :
    circleChar n (AddCircle.toCircle t) = fourier n t := by
  rw [circleChar, ← Circle.coe_zpow, ← AddCircle.toCircle_zsmul]
  rfl

/-- Every nontrivial circle character has Haar mean zero. -/
theorem integral_circleChar_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ α, circleChar n α ∂circleHaar = 0 := by
  have htwo_pi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [integral_circleHaar_eq_addCircle]
  simp_rw [circleChar_comp_toCircle]
  convert integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
    (fourier_add_half_inv_index hn htwo_pi)

/-- Complete character-mean formula for normalized Haar measure. -/
theorem integral_circleChar (n : ℤ) :
    ∫ α, circleChar n α ∂circleHaar = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [circleChar]
  · simp [hn, integral_circleChar_eq_zero hn]

/-- Positive powers are the nonnegative integer characters. -/
theorem circleChar_natCast (k : ℕ) (α : Circle) :
    circleChar (k : ℤ) α = (α : ℂ) ^ k := by
  simp [circleChar]

/-- Negative powers are powers of complex conjugation on the circle. -/
theorem circleChar_neg_natCast (k : ℕ) (α : Circle) :
    circleChar (-(k : ℤ)) α = circleConj α ^ k := by
  simp [circleChar, circleConj]

/-- Haar mean of a nonnegative power. -/
theorem integral_circle_pow (k : ℕ) :
    ∫ α : Circle, (α : ℂ) ^ k ∂circleHaar = if k = 0 then 1 else 0 := by
  simpa only [circleChar_natCast, Int.natCast_eq_zero] using
    integral_circleChar (k : ℤ)

/-- Haar mean of a conjugate power. -/
theorem integral_circleConj_pow (k : ℕ) :
    ∫ α : Circle, circleConj α ^ k ∂circleHaar = if k = 0 then 1 else 0 := by
  simpa only [circleChar_neg_natCast, neg_eq_zero, Int.natCast_eq_zero] using
    integral_circleChar (-(k : ℤ))

/-- Product of a conjugate mode and a positive mode is the corresponding
integer character. -/
theorem circleConj_pow_mul_pow_eq_char (j k : ℕ) (α : Circle) :
    circleConj α ^ j * (α : ℂ) ^ k =
      circleChar ((k : ℤ) - (j : ℤ)) α := by
  simp [circleChar, circleConj, zpow_sub₀ α.coe_ne_zero]
  ring

/-- Orthogonality of nonnegative conjugate/positive Fourier modes. -/
theorem integral_circleConj_pow_mul_pow (j k : ℕ) :
    ∫ α : Circle, circleConj α ^ j * (α : ℂ) ^ k ∂circleHaar =
      if j = k then 1 else 0 := by
  simp_rw [circleConj_pow_mul_pow_eq_char]
  rw [integral_circleChar]
  simp [sub_eq_zero, eq_comm]

/-- A continuous function on the compact circle is integrable against its
normalized Haar measure. -/
theorem Continuous.integrable_circleHaar
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : Circle → G} (hf : Continuous f) : Integrable f circleHaar := by
  simpa only [integrableOn_univ] using
    hf.continuousOn.integrableOn_compact (μ := circleHaar) isCompact_univ

@[fun_prop] theorem continuous_circleConj : Continuous circleConj := by
  unfold circleConj
  fun_prop

/-- The vector-valued conjugate Fourier mode `α ↦ conj(α)^j u`. -/
def circleMode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : ℕ) (u : E) (α : Circle) : E := circleConj α ^ j • u

@[fun_prop] theorem continuous_circleMode
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : ℕ) (u : E) : Continuous (circleMode j u) := by
  unfold circleMode
  fun_prop

/-- Exact Hilbert-space orthogonality of two vector-valued circle modes. -/
theorem integral_inner_circleMode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j k : ℕ) (u v : E) :
    ∫ α : Circle, inner ℂ (circleMode j u α) (circleMode k v α) ∂circleHaar =
      if j = k then inner ℂ u v else 0 := by
  have hpoint :
      (fun α : Circle => inner ℂ (circleMode j u α) (circleMode k v α)) =
        fun α => (circleConj α ^ k * (α : ℂ) ^ j) * inner ℂ u v := by
    funext α
    simp only [circleMode, inner_smul_left, inner_smul_right, map_pow,
      circleConj_eq_conj, starRingEnd_apply]
    rw [star_star]
    ring
  rw [hpoint, integral_mul_const, integral_circleConj_pow_mul_pow]
  by_cases h : j = k
  · subst k
    simp
  · have hk : k ≠ j := Ne.symm h
    simp [h, hk]

theorem integrable_inner_circleMode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j k : ℕ) (u v : E) :
    Integrable
      (fun α : Circle => inner ℂ (circleMode j u α) (circleMode k v α))
      circleHaar := by
  apply Continuous.integrable_circleHaar
  fun_prop [circleMode]

/-- A finite vector-valued trigonometric polynomial in conjugate modes. -/
def circlePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (u : ℕ → E) (α : Circle) : E :=
  ∑ j ∈ Finset.range N, circleMode j (u j) α

@[fun_prop] theorem continuous_circlePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : ℕ) (u : ℕ → E) : Continuous (circlePolynomial N u) := by
  unfold circlePolynomial
  fun_prop [circleMode]

/-- Finite vector-valued Parseval identity, in polarized inner-product form. -/
theorem integral_inner_circlePolynomial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : ℕ) (u v : ℕ → E) :
    ∫ α : Circle, inner ℂ (circlePolynomial N u α) (circlePolynomial N v α) ∂circleHaar =
      ∑ j ∈ Finset.range N, inner ℂ (u j) (v j) := by
  classical
  simp only [circlePolynomial, sum_inner, inner_sum]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_finset_sum]
    · simp only [integral_inner_circleMode]
      simp [hj]
    · intro k hk
      exact integrable_inner_circleMode k j (u k) (v j)
  · intro j hj
    exact integrable_finset_sum (Finset.range N) fun k hk =>
      integrable_inner_circleMode k j (u k) (v j)

/-- Finite vector-valued Parseval identity for mean squared norm. -/
theorem integral_norm_sq_circlePolynomial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (N : ℕ) (u : ℕ → E) :
    ∫ α : Circle, ‖circlePolynomial N u α‖ ^ 2 ∂circleHaar =
      ∑ j ∈ Finset.range N, ‖u j‖ ^ 2 := by
  have hint : Integrable
      (fun α : Circle =>
        inner ℂ (circlePolynomial N u α) (circlePolynomial N u α)) circleHaar := by
    apply Continuous.integrable_circleHaar
    fun_prop
  calc
    ∫ α : Circle, ‖circlePolynomial N u α‖ ^ 2 ∂circleHaar =
        ∫ α : Circle,
          Complex.re (inner ℂ (circlePolynomial N u α) (circlePolynomial N u α))
            ∂circleHaar := by
              congr 1
              funext α
              exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = Complex.re
        (∫ α : Circle,
          inner ℂ (circlePolynomial N u α) (circlePolynomial N u α) ∂circleHaar) :=
      integral_re hint
    _ = Complex.re (∑ j ∈ Finset.range N, inner ℂ (u j) (u j)) := by
      rw [integral_inner_circlePolynomial]
    _ = ∑ j ∈ Finset.range N, ‖u j‖ ^ 2 := by
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (u j)

/-- Coefficients of the telescoping vector, including its constant term. -/
def telescopingCoefficient
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E →L[ℂ] E) (x y : E) : ℕ → E
  | 0 => x
  | j + 1 => (F ^ j) y

@[simp] theorem telescopingCoefficient_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E →L[ℂ] E) (x y : E) :
    telescopingCoefficient F x y 0 = x := rfl

@[simp] theorem telescopingCoefficient_succ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E →L[ℂ] E) (x y : E) (j : ℕ) :
    telescopingCoefficient F x y (j + 1) = (F ^ j) y := rfl

/-- The recursive telescoping vector is exactly a finite circle polynomial. -/
theorem telescopingVector_eq_circlePolynomial
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : E →L[ℂ] E) (x y : E) (N : ℕ) (α : Circle) :
    telescopingVector F x y N α =
      circlePolynomial (N + 1) (telescopingCoefficient F x y) α := by
  induction N with
  | zero =>
      simp [circlePolynomial, circleMode]
  | succ N ih =>
      rw [telescopingVector_succ, ih]
      simp [circlePolynomial, Finset.sum_range_succ, circleMode]

/-- The first exact mean identity for the manuscript telescoping vector. -/
theorem integral_norm_sq_telescopingVector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] E) (x y : E) (hx : ‖x‖ = 1) (N : ℕ) :
    ∫ α : Circle, ‖telescopingVector F x y N α‖ ^ 2 ∂circleHaar =
      1 + ∑ k ∈ Finset.range N, ‖(F ^ k) y‖ ^ 2 := by
  simp_rw [telescopingVector_eq_circlePolynomial]
  rw [integral_norm_sq_circlePolynomial, Finset.sum_range_succ']
  simp [hx, add_comm]

/-- Multiplication by one extra conjugate character selects adjacent modes. -/
theorem integral_circleConj_mul_inner_circleMode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j k : ℕ) (u v : E) :
    ∫ α : Circle,
        circleConj α * inner ℂ (circleMode j u α) (circleMode k v α)
          ∂circleHaar =
      if j = k + 1 then inner ℂ u v else 0 := by
  have hpoint :
      (fun α : Circle =>
        circleConj α * inner ℂ (circleMode j u α) (circleMode k v α)) =
        fun α =>
          (circleConj α ^ (k + 1) * (α : ℂ) ^ j) * inner ℂ u v := by
    funext α
    simp only [circleMode, inner_smul_left, inner_smul_right, map_pow,
      circleConj_eq_conj, starRingEnd_apply]
    rw [star_star, pow_succ]
    ring
  rw [hpoint, integral_mul_const, integral_circleConj_pow_mul_pow]
  by_cases h : j = k + 1
  · subst j
    simp
  · have hk : k + 1 ≠ j := Ne.symm h
    simp [h, hk]

theorem integrable_circleConj_mul_inner_circleMode
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (j k : ℕ) (u v : E) :
    Integrable
      (fun α : Circle =>
        circleConj α * inner ℂ (circleMode j u α) (circleMode k v α))
      circleHaar := by
  apply Continuous.integrable_circleHaar
  fun_prop

/-- A continuous linear map acts coefficientwise on a circle polynomial. -/
theorem map_circlePolynomial
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E →L[ℂ] E) (N : ℕ) (u : ℕ → E) (α : Circle) :
    F (circlePolynomial N u α) =
      circlePolynomial N (fun j => F (u j)) α := by
  simp [circlePolynomial, circleMode]

/-- The finite double sum selected by one extra conjugate character is the
sum over adjacent Fourier coefficients. -/
theorem sum_adjacent_modes (N : ℕ) (g : ℕ → ℕ → ℂ) :
    (∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if j = k + 1 then g j k else 0) =
      ∑ k ∈ Finset.range N, g (k + 1) k := by
  classical
  rw [Finset.sum_comm, Finset.sum_range_succ]
  have hlast :
      (∑ j ∈ Finset.range (N + 1), if j = N + 1 then g j N else 0) = 0 := by
    simp [Finset.sum_ite_eq']
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k + 1 < N + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hk)
  simp [Finset.sum_ite_eq', hklt]

/-- The exact adjacent-mode identity for a circle polynomial and its image
under a continuous linear map. -/
theorem integral_circleConj_mul_inner_circlePolynomial_map
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : E →L[ℂ] E) (N : ℕ) (u : ℕ → E) :
    ∫ α : Circle,
        circleConj α *
          inner ℂ (circlePolynomial (N + 1) u α)
            (F (circlePolynomial (N + 1) u α)) ∂circleHaar =
      ∑ k ∈ Finset.range N, inner ℂ (u (k + 1)) (F (u k)) := by
  classical
  simp_rw [map_circlePolynomial]
  have hpoint :
      (fun α : Circle =>
        circleConj α *
          inner ℂ (circlePolynomial (N + 1) u α)
            (circlePolynomial (N + 1) (fun j => F (u j)) α)) =
        fun α =>
          ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            circleConj α *
              inner ℂ (circleMode j (u j) α) (circleMode k (F (u k)) α) := by
    funext α
    simp only [circlePolynomial, sum_inner, inner_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hpoint, integral_finset_sum]
  · calc
      (∑ j ∈ Finset.range (N + 1),
          ∫ α : Circle,
            ∑ k ∈ Finset.range (N + 1),
              circleConj α *
                inner ℂ (circleMode j (u j) α) (circleMode k (F (u k)) α)
              ∂circleHaar) =
          ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
            ∫ α : Circle,
              circleConj α *
                inner ℂ (circleMode j (u j) α) (circleMode k (F (u k)) α)
              ∂circleHaar := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [integral_finset_sum]
                intro k hk
                exact integrable_circleConj_mul_inner_circleMode j k (u j) (F (u k))
      _ = ∑ k ∈ Finset.range N, inner ℂ (u (k + 1)) (F (u k)) := by
        simp only [integral_circleConj_mul_inner_circleMode]
        exact sum_adjacent_modes N (fun j k => inner ℂ (u j) (F (u k)))
  · intro j hj
    exact integrable_finset_sum (Finset.range (N + 1)) fun k hk =>
      integrable_circleConj_mul_inner_circleMode j k (u j) (F (u k))

/-- The first adjacent coefficient pairing is the singular value. -/
theorem inner_telescopingCoefficient_first
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : E →L[ℂ] E} (s : SingularPairData F) :
    inner ℂ (telescopingCoefficient F s.x s.y 1)
      (F (telescopingCoefficient F s.x s.y 0)) = (s.lam : ℂ) := by
  simp only [telescopingCoefficient_succ, pow_zero, ContinuousLinearMap.one_apply,
    telescopingCoefficient_zero, s.map_x]
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, s.norm_y]
  norm_num

/-- Every later adjacent coefficient pairing is the squared norm of the
corresponding iterate. -/
theorem inner_telescopingCoefficient_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : E →L[ℂ] E) (x y : E) (k : ℕ) :
    inner ℂ (telescopingCoefficient F x y (k + 1 + 1))
      (F (telescopingCoefficient F x y (k + 1))) =
        ((‖(F ^ (k + 1)) y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [telescopingCoefficient_succ]
  rw [pow_succ', ContinuousLinearMap.mul_apply, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- The second exact mean identity for the manuscript telescoping vector.
For `v_{N+1}`, the extra factor `conj α` keeps precisely the adjacent
Fourier modes, giving `λ` followed by the iterate energies. -/
theorem integral_circleConj_inner_telescopingVector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : E →L[ℂ] E} (s : SingularPairData F) (N : ℕ) :
    ∫ α : Circle,
        circleConj α *
          inner ℂ (telescopingVector F s.x s.y (N + 1) α)
            (F (telescopingVector F s.x s.y (N + 1) α)) ∂circleHaar =
      (s.lam : ℂ) +
        ∑ k ∈ Finset.range N, ((‖(F ^ (k + 1)) s.y‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [telescopingVector_eq_circlePolynomial]
  rw [integral_circleConj_mul_inner_circlePolynomial_map,
    Finset.sum_range_succ', inner_telescopingCoefficient_first]
  rw [add_comm _ (s.lam : ℂ)]
  apply congrArg ((s.lam : ℂ) + ·)
  apply Finset.sum_congr rfl
  intro k hk
  exact inner_telescopingCoefficient_succ F s.x s.y k

/-- Reindexed form of the first mean identity, aligned with the adjacent-mode
identity for `v_{N+1}`. -/
theorem integral_norm_sq_telescopingVector_succ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : E →L[ℂ] E} (s : SingularPairData F) (N : ℕ) :
    ∫ α : Circle, ‖telescopingVector F s.x s.y (N + 1) α‖ ^ 2 ∂circleHaar =
      2 + ∑ k ∈ Finset.range N, ‖(F ^ (k + 1)) s.y‖ ^ 2 := by
  rw [integral_norm_sq_telescopingVector F s.x s.y s.norm_x,
    Finset.sum_range_succ']
  simp only [pow_zero, ContinuousLinearMap.one_apply, s.norm_y, one_pow]
  ring

/-- Subtracting the two exact means cancels every iterate energy and leaves
the manuscript constant `2 - λ`. -/
theorem telescoping_mean_gap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : E →L[ℂ] E} (s : SingularPairData F) (N : ℕ) :
    ((∫ α : Circle, ‖telescopingVector F s.x s.y (N + 1) α‖ ^ 2
        ∂circleHaar : ℝ) : ℂ) -
      (∫ α : Circle,
        circleConj α *
          inner ℂ (telescopingVector F s.x s.y (N + 1) α)
            (F (telescopingVector F s.x s.y (N + 1) α)) ∂circleHaar) =
      ((2 - s.lam : ℝ) : ℂ) := by
  rw [integral_norm_sq_telescopingVector_succ s N,
    integral_circleConj_inner_telescopingVector s N]
  push_cast
  ring

end CrouzeixFormalization
