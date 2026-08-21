import CrouzeixFormalization.CircleFourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Fourier cancellation for the remainder operator

This file isolates the algebraic Fourier step in the remainder estimate.  The
analytic construction of the operator-valued family `R` is deliberately kept
outside: the theorems below take its positive and negative Fourier
coefficients as separate hypotheses.
-/

noncomputable section

open scoped ComplexConjugate
open MeasureTheory

namespace CrouzeixFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The self-adjoint real part of a bounded operator. -/
def operatorRePart (T : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (T + T.adjoint)

/-- The three Fourier modes used after telescoping the singular-vector sum. -/
def singularGap {F : E →L[ℂ] E} (s : SingularPairData F) : ℂ :=
  ((s.lam - 1 : ℝ) : ℂ)

/-- The vector carried by the highest conjugate Fourier mode. -/
def remainderTail (F : E →L[ℂ] E) (s : SingularPairData F) (N : ℕ) : E :=
  (F ^ N) s.y

/-- The three Fourier modes used after telescoping the singular-vector sum. -/
def remainderThreeMode (F : E →L[ℂ] E) (s : SingularPairData F)
    (N : ℕ) (α : Circle) : E :=
  (α : ℂ) • s.x - singularGap s • s.y -
    circleConj α ^ N • remainderTail F s N

omit [CompleteSpace E] in
/-- A circle monomial times an integrable operator-valued family is integrable. -/
theorem integrable_circle_pow_smul_operator
    {R : Circle → (E →L[ℂ] E)}
    (hR : Integrable R circleHaar) (m : ℕ) :
    Integrable (fun α : Circle ↦ ((α : ℂ) ^ m) • R α) circleHaar := by
  have hmeas : AEStronglyMeasurable (fun α : Circle ↦ (α : ℂ) ^ m) circleHaar :=
    (by fun_prop : Continuous (fun α : Circle ↦ (α : ℂ) ^ m)).aestronglyMeasurable
  have hbound : ∀ᵐ α : Circle ∂circleHaar, ‖(α : ℂ) ^ m‖ ≤ 1 := by
    apply ae_of_all
    intro α
    rw [norm_pow, Circle.norm_coe, one_pow]
  simpa only [Pi.smul_apply] using hR.bdd_smul 1 hmeas hbound

omit [CompleteSpace E] in
/-- A conjugate circle monomial times an integrable operator family is integrable. -/
theorem integrable_circleConj_pow_smul_operator
    {R : Circle → (E →L[ℂ] E)}
    (hR : Integrable R circleHaar) (m : ℕ) :
    Integrable (fun α : Circle ↦ circleConj α ^ m • R α) circleHaar := by
  have hmeas : AEStronglyMeasurable (fun α : Circle ↦ circleConj α ^ m) circleHaar :=
    (by fun_prop : Continuous (fun α : Circle ↦ circleConj α ^ m)).aestronglyMeasurable
  have hbound : ∀ᵐ α : Circle ∂circleHaar, ‖circleConj α ^ m‖ ≤ 1 := by
    apply ae_of_all
    intro α
    rw [norm_pow, circleConj_eq_conj, norm_star, Circle.norm_coe, one_pow]
  simpa only [Pi.smul_apply] using hR.bdd_smul 1 hmeas hbound

/-- Integration commutes with applying an operator and pairing with a vector. -/
theorem integral_weighted_operator_pairing
    {R : Circle → (E →L[ℂ] E)} {a : Circle → ℂ}
    (haR : Integrable (fun α : Circle ↦ a α • R α) circleHaar)
    (u v : E) :
    ∫ α : Circle, a α * inner ℂ u (R α v) ∂circleHaar =
      inner ℂ u ((∫ α : Circle, a α • R α ∂circleHaar) v) := by
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)
  have h := L.integral_comp_comm haR
  simpa [L, inner_smul_right] using h

omit [CompleteSpace E] in
/-- Positive-mode scalar pairings are integrable. -/
theorem integrable_positive_operator_pairing
    {R : Circle → (E →L[ℂ] E)}
    (hR : Integrable R circleHaar) (m : ℕ) (u v : E) :
    Integrable (fun α : Circle ↦
      (α : ℂ) ^ m * inner ℂ u (R α v)) circleHaar := by
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)
  have h := L.integrable_comp (integrable_circle_pow_smul_operator hR m)
  simpa [L, inner_smul_right] using h

omit [CompleteSpace E] in
/-- Negative-mode scalar pairings are integrable. -/
theorem integrable_negative_operator_pairing
    {R : Circle → (E →L[ℂ] E)}
    (hR : Integrable R circleHaar) (m : ℕ) (u v : E) :
    Integrable (fun α : Circle ↦
      circleConj α ^ m * inner ℂ u (R α v)) circleHaar := by
  let L : (E →L[ℂ] E) →L[ℂ] ℂ :=
    (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)
  have h := L.integrable_comp (integrable_circleConj_pow_smul_operator hR m)
  simpa [L, inner_smul_right] using h

/-- The positive coefficient identities annihilate every vector pairing. -/
theorem integral_positive_operator_pairing_eq_zero
    {R : Circle → (E →L[ℂ] E)}
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (m : ℕ) (u v : E) :
    ∫ α : Circle, (α : ℂ) ^ m * inner ℂ u (R α v) ∂circleHaar = 0 := by
  rw [integral_weighted_operator_pairing
    (integrable_circle_pow_smul_operator hR m), hpositive m]
  simp

/-- The negative coefficient identities give the corresponding `G_m` pairing. -/
theorem integral_negative_operator_pairing_eq_neg
    {R : Circle → (E →L[ℂ] E)} {G : ℕ → (E →L[ℂ] E)}
    (hR : Integrable R circleHaar)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (m : ℕ) (hm : 1 ≤ m) (u v : E) :
    ∫ α : Circle, circleConj α ^ m * inner ℂ u (R α v) ∂circleHaar =
      -inner ℂ u (G m v) := by
  rw [integral_weighted_operator_pairing
    (integrable_circleConj_pow_smul_operator hR m), hnegative m hm]
  simp

/-- Bochner integration distributes over the alternating nine-term expansion. -/
theorem integral_nine_terms
    {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : Circle → ℂ}
    (h₀ : Integrable f₀ circleHaar) (h₁ : Integrable f₁ circleHaar)
    (h₂ : Integrable f₂ circleHaar) (h₃ : Integrable f₃ circleHaar)
    (h₄ : Integrable f₄ circleHaar) (h₅ : Integrable f₅ circleHaar)
    (h₆ : Integrable f₆ circleHaar) (h₇ : Integrable f₇ circleHaar)
    (h₈ : Integrable f₈ circleHaar) :
    ∫ α : Circle,
      f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α - f₆ α + f₇ α + f₈ α
        ∂circleHaar =
      (∫ α : Circle, f₀ α ∂circleHaar) - (∫ α : Circle, f₁ α ∂circleHaar)
      - (∫ α : Circle, f₂ α ∂circleHaar) - (∫ α : Circle, f₃ α ∂circleHaar)
      + (∫ α : Circle, f₄ α ∂circleHaar) + (∫ α : Circle, f₅ α ∂circleHaar)
      - (∫ α : Circle, f₆ α ∂circleHaar) + (∫ α : Circle, f₇ α ∂circleHaar)
      + (∫ α : Circle, f₈ α ∂circleHaar) := by
  have h₀₁ := h₀.sub h₁
  have h₀₁₂ := h₀₁.sub h₂
  have h₀₁₂₃ := h₀₁₂.sub h₃
  have h₀₁₂₃₄ := h₀₁₂₃.add h₄
  have h₀₁₂₃₄₅ := h₀₁₂₃₄.add h₅
  have h₀₁₂₃₄₅₆ := h₀₁₂₃₄₅.sub h₆
  have h₀₁₂₃₄₅₆₇ := h₀₁₂₃₄₅₆.add h₇
  have e₀₁ : ∫ α : Circle, f₀ α - f₁ α ∂circleHaar =
      (∫ α : Circle, f₀ α ∂circleHaar) - (∫ α : Circle, f₁ α ∂circleHaar) := by
    simpa only [Pi.sub_apply] using integral_sub h₀ h₁
  have e₀₁₂ : ∫ α : Circle, f₀ α - f₁ α - f₂ α ∂circleHaar =
      (∫ α : Circle, f₀ α - f₁ α ∂circleHaar) -
        (∫ α : Circle, f₂ α ∂circleHaar) := by
    simpa only [Pi.sub_apply] using integral_sub h₀₁ h₂
  have e₀₁₂₃ : ∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α ∂circleHaar =
      (∫ α : Circle, f₀ α - f₁ α - f₂ α ∂circleHaar) -
        (∫ α : Circle, f₃ α ∂circleHaar) := by
    simpa only [Pi.sub_apply] using integral_sub h₀₁₂ h₃
  have e₀₁₂₃₄ :
      ∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α ∂circleHaar =
        (∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α ∂circleHaar) +
          (∫ α : Circle, f₄ α ∂circleHaar) := by
    simpa only [Pi.add_apply] using integral_add h₀₁₂₃ h₄
  have e₀₁₂₃₄₅ :
      ∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α ∂circleHaar =
        (∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α ∂circleHaar) +
          (∫ α : Circle, f₅ α ∂circleHaar) := by
    simpa only [Pi.add_apply] using integral_add h₀₁₂₃₄ h₅
  have e₀₁₂₃₄₅₆ :
      ∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α - f₆ α ∂circleHaar =
        (∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α ∂circleHaar) -
          (∫ α : Circle, f₆ α ∂circleHaar) := by
    simpa only [Pi.sub_apply] using integral_sub h₀₁₂₃₄₅ h₆
  have e₀₁₂₃₄₅₆₇ :
      ∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α - f₆ α + f₇ α ∂circleHaar =
        (∫ α : Circle, f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α - f₆ α ∂circleHaar) +
          (∫ α : Circle, f₇ α ∂circleHaar) := by
    simpa only [Pi.add_apply] using integral_add h₀₁₂₃₄₅₆ h₇
  have e₀₁₂₃₄₅₆₇₈ :
      ∫ α : Circle,
        f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α - f₆ α + f₇ α + f₈ α
          ∂circleHaar =
        (∫ α : Circle,
          f₀ α - f₁ α - f₂ α - f₃ α + f₄ α + f₅ α - f₆ α + f₇ α
            ∂circleHaar) + (∫ α : Circle, f₈ α ∂circleHaar) := by
    simpa only [Pi.add_apply] using integral_add h₀₁₂₃₄₅₆₇ h₈
  rw [e₀₁₂₃₄₅₆₇₈, e₀₁₂₃₄₅₆₇, e₀₁₂₃₄₅₆, e₀₁₂₃₄₅,
    e₀₁₂₃₄, e₀₁₂₃, e₀₁₂, e₀₁]

/-- Pointwise expansion of the three-mode quadratic form into its nine Fourier pairings. -/
theorem remainderThreeMode_pairing_expand
    (R : Circle → (E →L[ℂ] E)) (F : E →L[ℂ] E)
    (s : SingularPairData F) (N : ℕ) (α : Circle) :
    inner ℂ (remainderThreeMode F s N α)
        (R α (remainderThreeMode F s N α)) =
      inner ℂ s.x (R α s.x)
      - singularGap s * (circleConj α * inner ℂ s.x (R α s.y))
      - circleConj α ^ (N + 1) *
          inner ℂ s.x (R α (remainderTail F s N))
      - singularGap s * ((α : ℂ) * inner ℂ s.y (R α s.x))
      + singularGap s ^ 2 * inner ℂ s.y (R α s.y)
      + singularGap s * (circleConj α ^ N *
          inner ℂ s.y (R α (remainderTail F s N)))
      - (α : ℂ) ^ (N + 1) *
          inner ℂ (remainderTail F s N) (R α s.x)
      + singularGap s * ((α : ℂ) ^ N *
          inner ℂ (remainderTail F s N) (R α s.y))
      + inner ℂ (remainderTail F s N) (R α (remainderTail F s N)) := by
  have hunit : (α : ℂ) * star (α : ℂ) = 1 := by
    simpa [circleConj_eq_conj] using circle_mul_circleConj α
  have hunitN : (α : ℂ) ^ N * star (α : ℂ) ^ N = 1 := by
    rw [← mul_pow, hunit, one_pow]
  have hlam : star (s.lam : ℂ) = (s.lam : ℂ) := by simp
  simp only [remainderThreeMode, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [circleConj_eq_conj, map_pow, star_star, map_sub, map_one, singularGap,
    Complex.ofReal_sub, Complex.ofReal_one, starRingEnd_apply]
  rw [hlam]
  ring_nf at hunit hunitN ⊢
  linear_combination
    (inner ℂ s.x (R α s.x)) * hunit +
      (inner ℂ (remainderTail F s N) (R α (remainderTail F s N))) * hunitN

/-- Integrability of `R` already implies integrability of the three-mode
quadratic pairing; no extra analytic hypothesis is needed for taking real
parts after the Fourier computation. -/
theorem integrable_remainderThreeMode_pairing
    {R : Circle → (E →L[ℂ] E)} (hR : Integrable R circleHaar)
    (F : E →L[ℂ] E) (s : SingularPairData F) (N : ℕ) :
    Integrable (fun α : Circle ↦
      inner ℂ (remainderThreeMode F s N α)
        (R α (remainderThreeMode F s N α))) circleHaar := by
  let d : ℂ := singularGap s
  let z : E := remainderTail F s N
  have h₀ : Integrable (fun α : Circle ↦ inner ℂ s.x (R α s.x)) circleHaar := by
    simpa using integrable_positive_operator_pairing hR 0 s.x s.x
  have h₁ : Integrable (fun α : Circle ↦
      d * (circleConj α * inner ℂ s.x (R α s.y))) circleHaar := by
    simpa using (integrable_negative_operator_pairing hR 1 s.x s.y).const_mul d
  have h₂ : Integrable (fun α : Circle ↦
      circleConj α ^ (N + 1) * inner ℂ s.x (R α z)) circleHaar :=
    integrable_negative_operator_pairing hR (N + 1) s.x z
  have h₃ : Integrable (fun α : Circle ↦
      d * ((α : ℂ) * inner ℂ s.y (R α s.x))) circleHaar := by
    simpa using (integrable_positive_operator_pairing hR 1 s.y s.x).const_mul d
  have h₄ : Integrable (fun α : Circle ↦
      d ^ 2 * inner ℂ s.y (R α s.y)) circleHaar := by
    simpa using (integrable_positive_operator_pairing hR 0 s.y s.y).const_mul (d ^ 2)
  have h₅ : Integrable (fun α : Circle ↦
      d * (circleConj α ^ N * inner ℂ s.y (R α z))) circleHaar :=
    (integrable_negative_operator_pairing hR N s.y z).const_mul d
  have h₆ : Integrable (fun α : Circle ↦
      (α : ℂ) ^ (N + 1) * inner ℂ z (R α s.x)) circleHaar :=
    integrable_positive_operator_pairing hR (N + 1) z s.x
  have h₇ : Integrable (fun α : Circle ↦
      d * ((α : ℂ) ^ N * inner ℂ z (R α s.y))) circleHaar := by
    simpa using (integrable_positive_operator_pairing hR N z s.y).const_mul d
  have h₈ : Integrable (fun α : Circle ↦ inner ℂ z (R α z)) circleHaar := by
    simpa using integrable_positive_operator_pairing hR 0 z z
  have hexpanded : Integrable (fun α : Circle ↦
      inner ℂ s.x (R α s.x)
      - d * (circleConj α * inner ℂ s.x (R α s.y))
      - circleConj α ^ (N + 1) * inner ℂ s.x (R α z)
      - d * ((α : ℂ) * inner ℂ s.y (R α s.x))
      + d ^ 2 * inner ℂ s.y (R α s.y)
      + d * (circleConj α ^ N * inner ℂ s.y (R α z))
      - (α : ℂ) ^ (N + 1) * inner ℂ z (R α s.x)
      + d * ((α : ℂ) ^ N * inner ℂ z (R α s.y))
      + inner ℂ z (R α z)) circleHaar := by
    simpa only [Pi.add_apply, Pi.sub_apply] using
      (((((((h₀.sub h₁).sub h₂).sub h₃).add h₄).add h₅).sub h₆).add h₇).add h₈
  apply hexpanded.congr
  exact ae_of_all _ fun α ↦ by
    simpa [d, z] using (remainderThreeMode_pairing_expand R F s N α).symm

/-- Exactly three of the nine Fourier pairings survive integration. -/
theorem remainderThreeMode_integral
    (R : Circle → (E →L[ℂ] E)) (G : ℕ → (E →L[ℂ] E))
    (F : E →L[ℂ] E) (s : SingularPairData F) (N : ℕ) (hN : 1 ≤ N)
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m) :
    ∫ α : Circle,
        inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α)) ∂circleHaar =
      singularGap s * inner ℂ s.x (G 1 s.y)
      + inner ℂ s.x (G (N + 1) (remainderTail F s N))
      - singularGap s * inner ℂ s.y (G N (remainderTail F s N)) := by
  let d : ℂ := singularGap s
  let z : E := remainderTail F s N
  have hN1 : 1 ≤ N + 1 := Nat.le_add_left 1 N

  have hp0xx : Integrable (fun α : Circle ↦ inner ℂ s.x (R α s.x)) circleHaar := by
    simpa using integrable_positive_operator_pairing hR 0 s.x s.x
  have hn1xy : Integrable (fun α : Circle ↦
      circleConj α * inner ℂ s.x (R α s.y)) circleHaar := by
    simpa using integrable_negative_operator_pairing hR 1 s.x s.y
  have hnN1xz : Integrable (fun α : Circle ↦
      circleConj α ^ (N + 1) * inner ℂ s.x (R α z)) circleHaar :=
    integrable_negative_operator_pairing hR (N + 1) s.x z
  have hp1yx : Integrable (fun α : Circle ↦
      (α : ℂ) * inner ℂ s.y (R α s.x)) circleHaar := by
    simpa using integrable_positive_operator_pairing hR 1 s.y s.x
  have hp0yy : Integrable (fun α : Circle ↦ inner ℂ s.y (R α s.y)) circleHaar := by
    simpa using integrable_positive_operator_pairing hR 0 s.y s.y
  have hnNyz : Integrable (fun α : Circle ↦
      circleConj α ^ N * inner ℂ s.y (R α z)) circleHaar :=
    integrable_negative_operator_pairing hR N s.y z
  have hpN1zx : Integrable (fun α : Circle ↦
      (α : ℂ) ^ (N + 1) * inner ℂ z (R α s.x)) circleHaar :=
    integrable_positive_operator_pairing hR (N + 1) z s.x
  have hpNzy : Integrable (fun α : Circle ↦
      (α : ℂ) ^ N * inner ℂ z (R α s.y)) circleHaar :=
    integrable_positive_operator_pairing hR N z s.y
  have hp0zz : Integrable (fun α : Circle ↦ inner ℂ z (R α z)) circleHaar := by
    simpa using integrable_positive_operator_pairing hR 0 z z

  have h0 : Integrable (fun α : Circle ↦ inner ℂ s.x (R α s.x)) circleHaar := hp0xx
  have h1 : Integrable (fun α : Circle ↦
      d * (circleConj α * inner ℂ s.x (R α s.y))) circleHaar := hn1xy.const_mul d
  have h2 : Integrable (fun α : Circle ↦
      circleConj α ^ (N + 1) * inner ℂ s.x (R α z)) circleHaar := hnN1xz
  have h3 : Integrable (fun α : Circle ↦
      d * ((α : ℂ) * inner ℂ s.y (R α s.x))) circleHaar := hp1yx.const_mul d
  have h4 : Integrable (fun α : Circle ↦
      d ^ 2 * inner ℂ s.y (R α s.y)) circleHaar := hp0yy.const_mul (d ^ 2)
  have h5 : Integrable (fun α : Circle ↦
      d * (circleConj α ^ N * inner ℂ s.y (R α z))) circleHaar := hnNyz.const_mul d
  have h6 : Integrable (fun α : Circle ↦
      (α : ℂ) ^ (N + 1) * inner ℂ z (R α s.x)) circleHaar := hpN1zx
  have h7 : Integrable (fun α : Circle ↦
      d * ((α : ℂ) ^ N * inner ℂ z (R α s.y))) circleHaar := hpNzy.const_mul d
  have h8 : Integrable (fun α : Circle ↦ inner ℂ z (R α z)) circleHaar := hp0zz

  have e0 : ∫ α : Circle, inner ℂ s.x (R α s.x) ∂circleHaar = 0 := by
    simpa using integral_positive_operator_pairing_eq_zero hR hpositive 0 s.x s.x
  have e1 : ∫ α : Circle,
      circleConj α * inner ℂ s.x (R α s.y) ∂circleHaar =
        -inner ℂ s.x (G 1 s.y) := by
    simpa using integral_negative_operator_pairing_eq_neg hR hnegative 1 (by omega) s.x s.y
  have e2 : ∫ α : Circle,
      circleConj α ^ (N + 1) * inner ℂ s.x (R α z) ∂circleHaar =
        -inner ℂ s.x (G (N + 1) z) :=
    integral_negative_operator_pairing_eq_neg hR hnegative (N + 1) hN1 s.x z
  have e3 : ∫ α : Circle,
      (α : ℂ) * inner ℂ s.y (R α s.x) ∂circleHaar = 0 := by
    simpa using integral_positive_operator_pairing_eq_zero hR hpositive 1 s.y s.x
  have e4 : ∫ α : Circle, inner ℂ s.y (R α s.y) ∂circleHaar = 0 := by
    simpa using integral_positive_operator_pairing_eq_zero hR hpositive 0 s.y s.y
  have e5 : ∫ α : Circle,
      circleConj α ^ N * inner ℂ s.y (R α z) ∂circleHaar =
        -inner ℂ s.y (G N z) :=
    integral_negative_operator_pairing_eq_neg hR hnegative N hN s.y z
  have e6 : ∫ α : Circle,
      (α : ℂ) ^ (N + 1) * inner ℂ z (R α s.x) ∂circleHaar = 0 :=
    integral_positive_operator_pairing_eq_zero hR hpositive (N + 1) z s.x
  have e7 : ∫ α : Circle,
      (α : ℂ) ^ N * inner ℂ z (R α s.y) ∂circleHaar = 0 :=
    integral_positive_operator_pairing_eq_zero hR hpositive N z s.y
  have e8 : ∫ α : Circle, inner ℂ z (R α z) ∂circleHaar = 0 := by
    simpa using integral_positive_operator_pairing_eq_zero hR hpositive 0 z z

  calc
    ∫ α : Circle,
        inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α)) ∂circleHaar =
        ∫ α : Circle,
          inner ℂ s.x (R α s.x)
          - d * (circleConj α * inner ℂ s.x (R α s.y))
          - circleConj α ^ (N + 1) * inner ℂ s.x (R α z)
          - d * ((α : ℂ) * inner ℂ s.y (R α s.x))
          + d ^ 2 * inner ℂ s.y (R α s.y)
          + d * (circleConj α ^ N * inner ℂ s.y (R α z))
          - (α : ℂ) ^ (N + 1) * inner ℂ z (R α s.x)
          + d * ((α : ℂ) ^ N * inner ℂ z (R α s.y))
          + inner ℂ z (R α z) ∂circleHaar := by
            apply integral_congr_ae
            exact ae_of_all _ fun α ↦ by
              simpa [d, z] using remainderThreeMode_pairing_expand R F s N α
    _ = 0 - d * (-inner ℂ s.x (G 1 s.y))
          - (-inner ℂ s.x (G (N + 1) z)) - d * 0 + d ^ 2 * 0
          + d * (-inner ℂ s.y (G N z)) - 0 + d * 0 + 0 := by
            have hdistributed := integral_nine_terms h0 h1 h2 h3 h4 h5 h6 h7 h8
            rw [integral_const_mul, integral_const_mul, integral_const_mul,
              integral_const_mul, integral_const_mul, e0, e1, e2, e3, e4,
              e5, e6, e7, e8] at hdistributed
            exact hdistributed
    _ = singularGap s * inner ℂ s.x (G 1 s.y)
          + inner ℂ s.x (G (N + 1) (remainderTail F s N))
          - singularGap s * inner ℂ s.y (G N (remainderTail F s N)) := by
            simp only [d, z]
            ring

omit [CompleteSpace E] in
/-- Applying a power before `F` is the same as applying `F` after that power. -/
theorem operator_pow_apply_map (F : E →L[ℂ] E) (N : ℕ) (v : E) :
    (F ^ N) (F v) = F ((F ^ N) v) := by
  calc
    (F ^ N) (F v) = (F ^ (N + 1)) v := by
      rw [pow_succ, ContinuousLinearMap.mul_apply]
    _ = F ((F ^ N) v) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply]

omit [CompleteSpace E] in
/-- Commutation with `F` propagates to every power of `F`, pointwise. -/
theorem operator_commute_pow_apply
    {F K : E →L[ℂ] E} (hcomm : K.comp F = F.comp K)
    (N : ℕ) (v : E) :
    K ((F ^ N) v) = (F ^ N) (K v) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have happ : K (F ((F ^ N) v)) = F (K ((F ^ N) v)) :=
        congrArg (fun T : E →L[ℂ] E ↦ T ((F ^ N) v)) hcomm
      simp only [pow_succ', ContinuousLinearMap.mul_apply]
      rw [happ, ih]

omit [CompleteSpace E] in
/-- `K ∘ F^N` still commutes with `F` when `K` does. -/
theorem operator_comp_pow_commutes
    {F K : E →L[ℂ] E} (hcomm : K.comp F = F.comp K) (N : ℕ) :
    (K.comp (F ^ N)).comp F = F.comp (K.comp (F ^ N)) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  rw [operator_pow_apply_map]
  exact congrArg (fun T : E →L[ℂ] E ↦ T ((F ^ N) v)) hcomm

/-- The operator moment `⟨x, F^m G_m x⟩` whose real part is `β_m`. -/
def remainderMoment (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E)) (m : ℕ) : ℂ :=
  inner ℂ s.x ((F ^ m) (G m s.x))

/-- The real moment `β_m = Re ⟨x, F^m G_m x⟩`. -/
def remainderBeta (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E)) (m : ℕ) : ℝ :=
  (remainderMoment F s G m).re

/-- The first surviving pairing is the first moment divided by `λ`. -/
theorem remainder_first_pairing
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) :
    inner ℂ s.x (G 1 s.y) =
      (s.lam : ℂ)⁻¹ * remainderMoment F s G 1 := by
  simpa [remainderMoment] using s.cross_identity (hcomm 1)

/-- The high-mode surviving pairing is the `(N+1)`-st moment divided by `λ`. -/
theorem remainder_high_pairing
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) (N : ℕ) :
    inner ℂ s.x (G (N + 1) (remainderTail F s N)) =
      (s.lam : ℂ)⁻¹ * remainderMoment F s G (N + 1) := by
  have hcross := s.cross_identity (operator_comp_pow_commutes (hcomm (N + 1)) N)
  have hpow := operator_commute_pow_apply (hcomm (N + 1)) N s.x
  simpa only [remainderTail, ContinuousLinearMap.comp_apply, remainderMoment,
    hpow, pow_succ', ContinuousLinearMap.mul_apply] using hcross

/-- The last surviving pairing is exactly the `N`-th moment. -/
theorem remainder_tail_pairing
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) (N : ℕ) :
    inner ℂ s.y (G N (remainderTail F s N)) =
      remainderMoment F s G N := by
  have hstate := s.state_identity (operator_comp_pow_commutes (hcomm N) N)
  have hpow := operator_commute_pow_apply (hcomm N) N s.x
  simpa only [remainderTail, ContinuousLinearMap.comp_apply, remainderMoment,
    hpow] using hstate

/-- Singular-pair algebra converts the three surviving terms to moments. -/
theorem remainder_three_pairings_eq_moments
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) (N : ℕ) :
    singularGap s * inner ℂ s.x (G 1 s.y)
      + inner ℂ s.x (G (N + 1) (remainderTail F s N))
      - singularGap s * inner ℂ s.y (G N (remainderTail F s N)) =
    singularGap s * ((s.lam : ℂ)⁻¹ * remainderMoment F s G 1)
      + (s.lam : ℂ)⁻¹ * remainderMoment F s G (N + 1)
      - singularGap s * remainderMoment F s G N := by
  rw [remainder_first_pairing F s G hcomm,
    remainder_high_pairing F s G hcomm N,
    remainder_tail_pairing F s G hcomm N]

/-- The real part of the surviving terms is the manuscript's three-`β` expression. -/
theorem re_remainder_three_pairings
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) (N : ℕ) :
    (singularGap s * inner ℂ s.x (G 1 s.y)
      + inner ℂ s.x (G (N + 1) (remainderTail F s N))
      - singularGap s * inner ℂ s.y (G N (remainderTail F s N))).re =
    (s.lam - 1) / s.lam * remainderBeta F s G 1
      + 1 / s.lam * remainderBeta F s G (N + 1)
      - (s.lam - 1) * remainderBeta F s G N := by
  rw [remainder_three_pairings_eq_moments F s G hcomm N]
  simp only [singularGap, ← Complex.ofReal_inv, Complex.add_re, Complex.sub_re,
    Complex.re_ofReal_mul, remainderBeta]
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- Quadratic forms of the operator real part are scalar real parts. -/
theorem inner_operatorRePart (T : E →L[ℂ] E) (u : E) :
    inner ℂ u (operatorRePart T u) = (inner ℂ u (T u)).re := by
  let z : ℂ := inner ℂ u (T u)
  have hadjoint : inner ℂ u (T.adjoint u) = starRingEnd ℂ z := by
    calc
      inner ℂ u (T.adjoint u) = inner ℂ (T u) u :=
        ContinuousLinearMap.adjoint_inner_right T u u
      _ = starRingEnd ℂ z := (inner_conj_symm (T u) u).symm
  calc
    inner ℂ u (operatorRePart T u)
        = (2 : ℂ)⁻¹ * (z + starRingEnd ℂ z) := by
            change inner ℂ u ((2 : ℂ)⁻¹ • (T u + T.adjoint u)) = _
            rw [inner_smul_right, inner_add_right, hadjoint]
    _ = z.re := by
      rw [Complex.re_eq_add_conj]
      simp [div_eq_mul_inv, mul_comm]

/-- The integral of the operator real-part quadratic form is the real part of
the original complex integral. -/
theorem integral_inner_operatorRePart_eq_re_integral
    {T : Circle → (E →L[ℂ] E)} {w : Circle → E}
    (hpair : Integrable (fun α : Circle ↦ inner ℂ (w α) (T α (w α))) circleHaar) :
    ∫ α : Circle, inner ℂ (w α) (operatorRePart (T α) (w α)) ∂circleHaar =
      ((∫ α : Circle, inner ℂ (w α) (T α (w α)) ∂circleHaar).re : ℂ) := by
  have hre : ∫ α : Circle, (inner ℂ (w α) (T α (w α))).re ∂circleHaar =
      (∫ α : Circle, inner ℂ (w α) (T α (w α)) ∂circleHaar).re := by
    simpa using integral_re hpair
  simp_rw [inner_operatorRePart]
  calc
    ∫ α : Circle, ((inner ℂ (w α) (T α (w α))).re : ℂ) ∂circleHaar =
        ((show ℝ from ∫ α : Circle,
          (inner ℂ (w α) (T α (w α))).re ∂circleHaar) : ℂ) :=
      integral_complex_ofReal
    _ = ((∫ α : Circle, inner ℂ (w α) (T α (w α)) ∂circleHaar).re : ℂ) := by
      exact congrArg (fun r : ℝ ↦ (r : ℂ)) hre

/-- Full real-valued remainder identity after Fourier cancellation and the
singular-pair reductions. -/
theorem remainderThreeMode_real_integral
    (R : Circle → (E →L[ℂ] E)) (G : ℕ → (E →L[ℂ] E))
    (F : E →L[ℂ] E) (s : SingularPairData F) (N : ℕ) (hN : 1 ≤ N)
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) :
    ∫ α : Circle,
      (inner ℂ (remainderThreeMode F s N α)
        (R α (remainderThreeMode F s N α))).re ∂circleHaar =
      (s.lam - 1) / s.lam * remainderBeta F s G 1
        + 1 / s.lam * remainderBeta F s G (N + 1)
        - (s.lam - 1) * remainderBeta F s G N := by
  have hpair := integrable_remainderThreeMode_pairing hR F s N
  have hre : ∫ α : Circle,
      (inner ℂ (remainderThreeMode F s N α)
        (R α (remainderThreeMode F s N α))).re ∂circleHaar =
      (∫ α : Circle, inner ℂ (remainderThreeMode F s N α)
        (R α (remainderThreeMode F s N α)) ∂circleHaar).re := by
    simpa using integral_re hpair
  calc
    ∫ α : Circle,
      (inner ℂ (remainderThreeMode F s N α)
        (R α (remainderThreeMode F s N α))).re ∂circleHaar =
        (∫ α : Circle, inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α)) ∂circleHaar).re := hre
    _ = (singularGap s * inner ℂ s.x (G 1 s.y)
          + inner ℂ s.x (G (N + 1) (remainderTail F s N))
          - singularGap s * inner ℂ s.y (G N (remainderTail F s N))).re := by
        rw [remainderThreeMode_integral R G F s N hN hR hpositive hnegative]
    _ = (s.lam - 1) / s.lam * remainderBeta F s G 1
          + 1 / s.lam * remainderBeta F s G (N + 1)
          - (s.lam - 1) * remainderBeta F s G N :=
      re_remainder_three_pairings F s G hcomm N

/-- Equivalent complex-valued statement for the quadratic form of
`operatorRePart R`, with the real three-`β` value embedded in `ℂ`. -/
theorem remainderThreeMode_operatorRePart_integral
    (R : Circle → (E →L[ℂ] E)) (G : ℕ → (E →L[ℂ] E))
    (F : E →L[ℂ] E) (s : SingularPairData F) (N : ℕ) (hN : 1 ≤ N)
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) :
    ∫ α : Circle,
      inner ℂ (remainderThreeMode F s N α)
        (operatorRePart (R α) (remainderThreeMode F s N α)) ∂circleHaar =
      (((s.lam - 1) / s.lam * remainderBeta F s G 1
        + 1 / s.lam * remainderBeta F s G (N + 1)
        - (s.lam - 1) * remainderBeta F s G N : ℝ) : ℂ) := by
  have hpair := integrable_remainderThreeMode_pairing hR F s N
  rw [integral_inner_operatorRePart_eq_re_integral hpair,
    remainderThreeMode_integral R G F s N hN hR hpositive hnegative,
    re_remainder_three_pairings F s G hcomm N]

end CrouzeixFormalization
