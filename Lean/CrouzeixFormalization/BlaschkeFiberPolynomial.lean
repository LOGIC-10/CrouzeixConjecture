import CrouzeixFormalization.FiniteBlaschke
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.EquivFin

/-!
# Polynomial fibres of a finite Blaschke product

For a finite Blaschke product

`B(z) = c * ∏ i, (z - a i) / (1 - conj (a i) * z)`

and a unimodular value `alpha`, the equation `B(z) = alpha` is polynomialized
as `P(z) - alpha * Q(z) = 0`.  This file proves that, for a nonconstant
admissible product, this fibre polynomial has degree exactly the number of
zeros, all of its roots lie on the unit circle, and all roots are simple.
Consequently every boundary fibre has exactly that many distinct points.

The resulting enumeration is pointwise in `alpha`.  Continuously choosing the
roots as local sheets, and the associated sheetwise change-of-variables
formula, remain a topological covering-space obligation; no such assertion is
encoded as an assumption here.
-/

noncomputable section

open Filter Polynomial
open scoped ComplexConjugate Topology

namespace CrouzeixFormalization

/-- The numerator polynomial of a finite Blaschke product. -/
def finiteBlaschkeNumeratorPolynomial {d : ℕ} (c : Circle)
    (a : Fin d → ℂ) : ℂ[X] :=
  C (c : ℂ) * ∏ i, (X - C (a i))

/-- The reduced product denominator of a finite Blaschke product. -/
def finiteBlaschkeDenominatorPolynomial {d : ℕ}
    (a : Fin d → ℂ) : ℂ[X] :=
  ∏ i, (C 1 - C (star (a i)) * X)

/-- The polynomial whose zero set is the `alpha`-fibre of a finite Blaschke
product on the closed unit disk. -/
def finiteBlaschkeFiberPolynomial {d : ℕ} (c alpha : Circle)
    (a : Fin d → ℂ) : ℂ[X] :=
  finiteBlaschkeNumeratorPolynomial c a -
    C (alpha : ℂ) * finiteBlaschkeDenominatorPolynomial a

@[simp] theorem eval_finiteBlaschkeNumeratorPolynomial {d : ℕ}
    (c : Circle) (a : Fin d → ℂ) (z : ℂ) :
    (finiteBlaschkeNumeratorPolynomial c a).eval z =
      (c : ℂ) * ∏ i, (z - a i) := by
  simp [finiteBlaschkeNumeratorPolynomial, eval_prod]

@[simp] theorem eval_finiteBlaschkeDenominatorPolynomial {d : ℕ}
    (a : Fin d → ℂ) (z : ℂ) :
    (finiteBlaschkeDenominatorPolynomial a).eval z =
      ∏ i, (1 - star (a i) * z) := by
  simp [finiteBlaschkeDenominatorPolynomial, eval_prod]

@[simp] theorem eval_finiteBlaschkeFiberPolynomial {d : ℕ}
    (c alpha : Circle) (a : Fin d → ℂ) (z : ℂ) :
    (finiteBlaschkeFiberPolynomial c alpha a).eval z =
      (c : ℂ) * ∏ i, (z - a i) -
        (alpha : ℂ) * ∏ i, (1 - star (a i) * z) := by
  simp [finiteBlaschkeFiberPolynomial]

/-- The polynomial denominator has no zero on the closed unit disk. -/
theorem finiteBlaschkeDenominatorPolynomial_eval_ne_zero {d : ℕ}
    (a : Fin d → ℂ) (ha : BlaschkeZeros a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (finiteBlaschkeDenominatorPolynomial a).eval z ≠ 0 := by
  rw [eval_finiteBlaschkeDenominatorPolynomial]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    blaschke_denominator_ne_zero (ha i) hz

/-- Wherever the product denominator is nonzero, clearing it gives the fibre
polynomial exactly. -/
theorem eval_finiteBlaschkeFiberPolynomial_eq_denominator_mul_sub_of_ne
    {d : ℕ} (c alpha : Circle) (a : Fin d → ℂ) {z : ℂ}
    (hden : (finiteBlaschkeDenominatorPolynomial a).eval z ≠ 0) :
    (finiteBlaschkeFiberPolynomial c alpha a).eval z =
      (finiteBlaschkeDenominatorPolynomial a).eval z *
        (finiteBlaschke c a z - (alpha : ℂ)) := by
  rw [eval_finiteBlaschkeFiberPolynomial,
    eval_finiteBlaschkeDenominatorPolynomial]
  unfold finiteBlaschke blaschkeFactor
  rw [Finset.prod_div_distrib]
  have hden' : ∏ i, (1 - z * star (a i)) ≠ 0 := by
    rw [eval_finiteBlaschkeDenominatorPolynomial] at hden
    simpa only [mul_comm] using hden
  field_simp [hden']

/-- On the closed disk the denominator hypothesis needed to clear the
fibre equation follows from admissibility. -/
theorem eval_finiteBlaschkeFiberPolynomial_eq_denominator_mul_sub
    {d : ℕ} (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (finiteBlaschkeFiberPolynomial c alpha a).eval z =
      (finiteBlaschkeDenominatorPolynomial a).eval z *
        (finiteBlaschke c a z - (alpha : ℂ)) :=
  eval_finiteBlaschkeFiberPolynomial_eq_denominator_mul_sub_of_ne
    c alpha a (finiteBlaschkeDenominatorPolynomial_eval_ne_zero a ha hz)

/-! ## Degree and leading coefficient -/

theorem natDegree_finiteBlaschkeNumeratorPolynomial {d : ℕ}
    (c : Circle) (a : Fin d → ℂ) :
    (finiteBlaschkeNumeratorPolynomial c a).natDegree = d := by
  rw [finiteBlaschkeNumeratorPolynomial,
    natDegree_mul (C_ne_zero.mpr (Circle.coe_ne_zero c))]
  · simp only [natDegree_C, zero_add]
    rw [natDegree_prod_of_monic]
    · simp
    · intro i hi
      exact monic_X_sub_C _
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (a i)

theorem natDegree_finiteBlaschkeDenominatorPolynomial_le {d : ℕ}
    (a : Fin d → ℂ) :
    (finiteBlaschkeDenominatorPolynomial a).natDegree ≤ d := by
  rw [finiteBlaschkeDenominatorPolynomial]
  calc
    (∏ i, (C 1 - C (star (a i)) * X : ℂ[X])).natDegree ≤
        ∑ i : Fin d, (C 1 - C (star (a i)) * X : ℂ[X]).natDegree :=
      natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ ↦ by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      simpa only [pow_one] using
        (natDegree_C_mul_X_pow_le (star (a i)) 1)
    _ = d := by simp

theorem coeff_nat_finiteBlaschkeNumeratorPolynomial {d : ℕ}
    (c : Circle) (a : Fin d → ℂ) :
    (finiteBlaschkeNumeratorPolynomial c a).coeff d = (c : ℂ) := by
  rw [finiteBlaschkeNumeratorPolynomial, coeff_C_mul]
  have hcoeff := coeff_prod_of_natDegree_le
    (s := Finset.univ) (f := fun i : Fin d ↦ X - C (a i)) 1 (by
      intro i hi
      simp)
  simpa using hcoeff

theorem coeff_nat_finiteBlaschkeDenominatorPolynomial {d : ℕ}
    (a : Fin d → ℂ) :
    (finiteBlaschkeDenominatorPolynomial a).coeff d =
      ∏ i, (-star (a i)) := by
  rw [finiteBlaschkeDenominatorPolynomial]
  have hcoeff := coeff_prod_of_natDegree_le
    (s := Finset.univ)
    (f := fun i : Fin d ↦ C 1 - C (star (a i)) * X) 1 (by
      intro i hi
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      simpa only [pow_one] using
        (natDegree_C_mul_X_pow_le (star (a i)) 1))
  have hlinear : ∀ i : Fin d,
      (C 1 - C (star (a i)) * X : ℂ[X]).coeff 1 = -star (a i) := by
    intro i
    rw [coeff_sub, coeff_C, coeff_C_mul_X]
    norm_num
  simpa only [Finset.card_univ, Fintype.card_fin, mul_one, hlinear] using hcoeff

@[simp] theorem coeff_nat_finiteBlaschkeFiberPolynomial {d : ℕ}
    (c alpha : Circle) (a : Fin d → ℂ) :
    (finiteBlaschkeFiberPolynomial c alpha a).coeff d =
      (c : ℂ) - (alpha : ℂ) * ∏ i, (-star (a i)) := by
  simp [finiteBlaschkeFiberPolynomial,
    coeff_nat_finiteBlaschkeNumeratorPolynomial,
    coeff_nat_finiteBlaschkeDenominatorPolynomial]

private theorem norm_prod_neg_star_lt_one {d : ℕ} [NeZero d]
    (a : Fin d → ℂ) (ha : BlaschkeZeros a) :
    ‖∏ i, (-star (a i))‖ < 1 := by
  rw [norm_prod]
  by_cases hzero : ∃ i : Fin d, ‖-star (a i)‖ = 0
  · obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]
    norm_num
  · have hlt := Finset.prod_lt_prod_of_nonempty
      (s := Finset.univ) (f := fun i : Fin d ↦ ‖-star (a i)‖)
      (g := fun _i : Fin d ↦ (1 : ℝ))
      (fun i _ ↦
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (not_exists.mp hzero i)))
      (fun i _ ↦ by simpa using ha i) Finset.univ_nonempty
    simpa using hlt

theorem coeff_nat_finiteBlaschkeFiberPolynomial_ne_zero {d : ℕ}
    [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberPolynomial c alpha a).coeff d ≠ 0 := by
  rw [coeff_nat_finiteBlaschkeFiberPolynomial]
  intro hzero
  have heq : (c : ℂ) = (alpha : ℂ) * ∏ i, (-star (a i)) :=
    sub_eq_zero.mp hzero
  have hnorm := congrArg norm heq
  rw [Circle.norm_coe, norm_mul, Circle.norm_coe, one_mul] at hnorm
  exact (norm_prod_neg_star_lt_one a ha).ne hnorm.symm

theorem natDegree_finiteBlaschkeFiberPolynomial_le {d : ℕ}
    (c alpha : Circle) (a : Fin d → ℂ) :
    (finiteBlaschkeFiberPolynomial c alpha a).natDegree ≤ d := by
  unfold finiteBlaschkeFiberPolynomial
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_finiteBlaschkeNumeratorPolynomial c a).le
  · calc
      (C (alpha : ℂ) * finiteBlaschkeDenominatorPolynomial a).natDegree ≤
          (C (alpha : ℂ)).natDegree +
            (finiteBlaschkeDenominatorPolynomial a).natDegree := natDegree_mul_le
      _ ≤ d := by
        simpa using natDegree_finiteBlaschkeDenominatorPolynomial_le a

/-- For a nonconstant admissible product, every fibre polynomial has exactly
the Blaschke degree. -/
theorem natDegree_finiteBlaschkeFiberPolynomial {d : ℕ} [NeZero d]
    (c alpha : Circle) (a : Fin d → ℂ) (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberPolynomial c alpha a).natDegree = d :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_finiteBlaschkeFiberPolynomial_le c alpha a)
    (coeff_nat_finiteBlaschkeFiberPolynomial_ne_zero c alpha a ha)

/-- Exact leading coefficient of a nonconstant admissible fibre polynomial. -/
theorem leadingCoeff_finiteBlaschkeFiberPolynomial {d : ℕ} [NeZero d]
    (c alpha : Circle) (a : Fin d → ℂ) (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberPolynomial c alpha a).leadingCoeff =
      (c : ℂ) - (alpha : ℂ) * ∏ i, (-star (a i)) := by
  rw [leadingCoeff, natDegree_finiteBlaschkeFiberPolynomial c alpha a ha,
    coeff_nat_finiteBlaschkeFiberPolynomial]

/-- The exact leading coefficient cannot vanish. -/
theorem leadingCoeff_finiteBlaschkeFiberPolynomial_ne_zero
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberPolynomial c alpha a).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_finiteBlaschkeFiberPolynomial c alpha a ha]
  simpa only [coeff_nat_finiteBlaschkeFiberPolynomial] using
    (coeff_nat_finiteBlaschkeFiberPolynomial_ne_zero c alpha a ha)

/-- In particular, a nonconstant admissible fibre polynomial is nonzero. -/
theorem finiteBlaschkeFiberPolynomial_ne_zero {d : ℕ} [NeZero d]
    (c alpha : Circle) (a : Fin d → ℂ) (ha : BlaschkeZeros a) :
    finiteBlaschkeFiberPolynomial c alpha a ≠ 0 := by
  intro hzero
  have hcoeff := coeff_nat_finiteBlaschkeFiberPolynomial_ne_zero c alpha a ha
  rw [hzero, coeff_zero] at hcoeff
  exact hcoeff rfl

/-! ## Location of the fibre roots -/

/-- The norm-square comparison underlying both the disk and exterior
estimates for a Blaschke factor. -/
theorem normSq_sub_sub_normSq_one_sub_star_mul (a z : ℂ) :
    Complex.normSq (z - a) - Complex.normSq (1 - star a * z) =
      (Complex.normSq z - 1) * (1 - Complex.normSq a) := by
  rw [RCLike.star_def]
  rw [Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_conj]
  simp only [Complex.normSq_one, one_mul]
  simp only [map_mul, Complex.conj_conj]
  have hre : (a * (starRingEnd ℂ) z).re =
      (z * (starRingEnd ℂ) a).re := by
    change (a * conj z).re = (z * conj a).re
    rw [← Complex.conj_re (z * conj a)]
    congr 1
    simp [mul_comm]
  rw [hre]
  ring

/-- Inside the disk, the numerator of an admissible factor has strictly
smaller norm than its denominator. -/
theorem norm_sub_lt_norm_one_sub_star_mul {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖z - a‖ < ‖1 - star a * z‖ := by
  have hid := normSq_sub_sub_normSq_one_sub_star_mul a z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hid
  have haSq : 0 < 1 - ‖a‖ ^ 2 := by
    calc
      0 < (1 - ‖a‖) * (1 + ‖a‖) :=
        mul_pos (sub_pos.mpr ha) (by positivity)
      _ = 1 - ‖a‖ ^ 2 := by ring
  have hzSq : ‖z‖ ^ 2 - 1 < 0 := by
    have : 0 < 1 - ‖z‖ ^ 2 := by
      calc
        0 < (1 - ‖z‖) * (1 + ‖z‖) :=
          mul_pos (sub_pos.mpr hz) (by positivity)
        _ = 1 - ‖z‖ ^ 2 := by ring
    linarith
  have hright : (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) < 0 :=
    mul_neg_of_neg_of_pos hzSq haSq
  have hsq : ‖z - a‖ ^ 2 < ‖1 - star a * z‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

/-- Outside the closed disk, the numerator of an admissible factor has
strictly larger norm than its denominator. -/
theorem norm_one_sub_star_mul_lt_norm_sub {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : 1 < ‖z‖) :
    ‖1 - star a * z‖ < ‖z - a‖ := by
  have hid := normSq_sub_sub_normSq_one_sub_star_mul a z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hid
  have haSq : 0 < 1 - ‖a‖ ^ 2 := by
    calc
      0 < (1 - ‖a‖) * (1 + ‖a‖) :=
        mul_pos (sub_pos.mpr ha) (by positivity)
      _ = 1 - ‖a‖ ^ 2 := by ring
  have hzSq : 0 < ‖z‖ ^ 2 - 1 := by
    calc
      0 < (‖z‖ - 1) * (‖z‖ + 1) :=
        mul_pos (sub_pos.mpr hz) (by positivity)
      _ = ‖z‖ ^ 2 - 1 := by ring
  have hright : 0 < (‖z‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) :=
    mul_pos hzSq haSq
  have hsq : ‖1 - star a * z‖ ^ 2 < ‖z - a‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

/-- A finite product of pointwise strictly larger nonnegative factors is
strictly larger, including the case where one of the smaller factors is
zero. -/
private theorem prod_lt_prod_of_nonempty_of_nonneg_of_lt {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  by_cases hzero : ∃ i ∈ s, f i = 0
  · obtain ⟨i, hi, hfi⟩ := hzero
    rw [Finset.prod_eq_zero hi hfi]
    exact Finset.prod_pos fun j hj ↦ (hf j hj).trans_lt (hfg j hj)
  · apply Finset.prod_lt_prod
    · intro i hi
      exact lt_of_le_of_ne (hf i hi)
        (Ne.symm fun h ↦ hzero ⟨i, hi, h⟩)
    · intro i hi
      exact (hfg i hi).le
    · obtain ⟨i, hi⟩ := hs
      exact ⟨i, hi, hfg i hi⟩

/-- A root of the fibre polynomial forces equality of the products of the
factor numerator and denominator norms. -/
theorem norm_products_eq_of_finiteBlaschkeFiberPolynomial_isRoot
    {d : ℕ} (c alpha : Circle) (a : Fin d → ℂ) {z : ℂ}
    (hz : (finiteBlaschkeFiberPolynomial c alpha a).IsRoot z) :
    ∏ i, ‖z - a i‖ = ∏ i, ‖1 - star (a i) * z‖ := by
  change (finiteBlaschkeFiberPolynomial c alpha a).eval z = 0 at hz
  rw [eval_finiteBlaschkeFiberPolynomial] at hz
  have heq : (c : ℂ) * ∏ i, (z - a i) =
      (alpha : ℂ) * ∏ i, (1 - star (a i) * z) := sub_eq_zero.mp hz
  have hnorm := congrArg norm heq
  simpa only [norm_mul, Circle.norm_coe, one_mul, norm_prod] using hnorm

/-- Every complex root of a nonconstant admissible fibre polynomial lies on
the unit circle. -/
theorem norm_eq_one_of_finiteBlaschkeFiberPolynomial_isRoot
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ}
    (hzroot : (finiteBlaschkeFiberPolynomial c alpha a).IsRoot z) :
    ‖z‖ = 1 := by
  have heq := norm_products_eq_of_finiteBlaschkeFiberPolynomial_isRoot
    c alpha a hzroot
  have hnot_lt : ¬ ‖z‖ < 1 := by
    intro hz
    have hprod : ∏ i, ‖z - a i‖ < ∏ i, ‖1 - star (a i) * z‖ := by
      simpa using prod_lt_prod_of_nonempty_of_nonneg_of_lt
        (Finset.univ : Finset (Fin d)) Finset.univ_nonempty
        (fun i ↦ ‖z - a i‖) (fun i ↦ ‖1 - star (a i) * z‖)
        (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ norm_sub_lt_norm_one_sub_star_mul (ha i) hz)
    exact hprod.ne heq
  have hnot_gt : ¬ 1 < ‖z‖ := by
    intro hz
    have hprod : ∏ i, ‖1 - star (a i) * z‖ < ∏ i, ‖z - a i‖ := by
      simpa using prod_lt_prod_of_nonempty_of_nonneg_of_lt
        (Finset.univ : Finset (Fin d)) Finset.univ_nonempty
        (fun i ↦ ‖1 - star (a i) * z‖) (fun i ↦ ‖z - a i‖)
        (fun _ _ ↦ norm_nonneg _)
        (fun i _ ↦ norm_one_sub_star_mul_lt_norm_sub (ha i) hz)
    exact hprod.ne heq.symm
  exact le_antisymm (le_of_not_gt hnot_gt) (le_of_not_gt hnot_lt)

/-- A fibre-polynomial root is an actual boundary fibre point of the rational
Blaschke product. -/
theorem finiteBlaschke_eq_of_finiteBlaschkeFiberPolynomial_isRoot
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ}
    (hzroot : (finiteBlaschkeFiberPolynomial c alpha a).IsRoot z) :
    finiteBlaschke c a z = (alpha : ℂ) := by
  have hnorm := norm_eq_one_of_finiteBlaschkeFiberPolynomial_isRoot
    c alpha a ha hzroot
  have heval := eval_finiteBlaschkeFiberPolynomial_eq_denominator_mul_sub
    c alpha a ha hnorm.le
  change (finiteBlaschkeFiberPolynomial c alpha a).eval z = 0 at hzroot
  rw [hzroot] at heval
  have hden := finiteBlaschkeDenominatorPolynomial_eval_ne_zero a ha hnorm.le
  exact sub_eq_zero.mp ((mul_eq_zero.mp heval.symm).resolve_left hden)

/-- On the unit circle, polynomial-fibre membership is exactly the original
finite-Blaschke fibre equation. -/
theorem finiteBlaschkeFiberPolynomial_isRoot_iff
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (z : Circle) :
    (finiteBlaschkeFiberPolynomial c alpha a).IsRoot (z : ℂ) ↔
      finiteBlaschke c a (z : ℂ) = (alpha : ℂ) := by
  constructor
  · exact finiteBlaschke_eq_of_finiteBlaschkeFiberPolynomial_isRoot
      c alpha a ha
  · intro hz
    change (finiteBlaschkeFiberPolynomial c alpha a).eval (z : ℂ) = 0
    rw [eval_finiteBlaschkeFiberPolynomial_eq_denominator_mul_sub
      c alpha a ha (by simp : ‖(z : ℂ)‖ ≤ 1), hz, sub_self, mul_zero]

/-! ## Simplicity and exact cardinality -/

/-- The positive logarithmic derivative makes the boundary derivative of a
nonconstant finite Blaschke product nonzero. -/
theorem finiteBlaschke_deriv_ne_zero_circle {d : ℕ} [NeZero d]
    (c : Circle) (a : Fin d → ℂ) (ha : BlaschkeZeros a) (z : Circle) :
    deriv (finiteBlaschke c a) (z : ℂ) ≠ 0 := by
  intro hzero
  have hid := finiteBlaschke_derivative_circle c a ha z
  rw [hzero, zero_mul] at hid
  have hweight : (finiteBlaschkeWeight a (z : ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast (finiteBlaschkeWeight_pos a ha z).ne'
  have hB : finiteBlaschke c a (z : ℂ) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by
      rw [norm_finiteBlaschke_circle c a ha z]
      exact one_ne_zero)
  exact (mul_ne_zero hweight hB) hid.symm

/-- At a boundary fibre root, differentiating the cleared-denominator
identity leaves `Q(z) * B'(z)`: the derivative of `Q` is multiplied by the
vanishing factor `B(z) - alpha`. -/
theorem derivative_eval_finiteBlaschkeFiberPolynomial_at_circle_root
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (z : Circle)
    (hzroot : (finiteBlaschkeFiberPolynomial c alpha a).IsRoot (z : ℂ)) :
    (finiteBlaschkeFiberPolynomial c alpha a).derivative.eval (z : ℂ) =
      (finiteBlaschkeDenominatorPolynomial a).eval (z : ℂ) *
        deriv (finiteBlaschke c a) (z : ℂ) := by
  have hB : finiteBlaschke c a (z : ℂ) = (alpha : ℂ) :=
    (finiteBlaschkeFiberPolynomial_isRoot_iff c alpha a ha z).mp hzroot
  have hden := finiteBlaschkeDenominatorPolynomial_eval_ne_zero a ha
    (by simp : ‖(z : ℂ)‖ ≤ 1)
  have hden_eventually : ∀ᶠ w : ℂ in 𝓝 (z : ℂ),
      (finiteBlaschkeDenominatorPolynomial a).eval w ≠ 0 :=
    (finiteBlaschkeDenominatorPolynomial a).differentiableAt.continuousAt.eventually_ne hden
  have heq :
      (fun w : ℂ ↦ (finiteBlaschkeFiberPolynomial c alpha a).eval w) =ᶠ[
        𝓝 (z : ℂ)]
      (fun w : ℂ ↦ (finiteBlaschkeDenominatorPolynomial a).eval w *
        (finiteBlaschke c a w - (alpha : ℂ))) :=
    hden_eventually.mono fun w hw ↦
      eval_finiteBlaschkeFiberPolynomial_eq_denominator_mul_sub_of_ne
        c alpha a hw
  have hfinite := hasDerivAt_finiteBlaschke c a ha
    (by simp : ‖(z : ℂ)‖ ≤ 1)
  have hfinite' : HasDerivAt (finiteBlaschke c a)
      (deriv (finiteBlaschke c a) (z : ℂ)) (z : ℂ) :=
    hfinite.congr_deriv hfinite.deriv.symm
  have hright : HasDerivAt
      (fun w : ℂ ↦ (finiteBlaschkeDenominatorPolynomial a).eval w *
        (finiteBlaschke c a w - (alpha : ℂ)))
      ((finiteBlaschkeDenominatorPolynomial a).derivative.eval (z : ℂ) *
          (finiteBlaschke c a (z : ℂ) - (alpha : ℂ)) +
        (finiteBlaschkeDenominatorPolynomial a).eval (z : ℂ) *
          deriv (finiteBlaschke c a) (z : ℂ)) (z : ℂ) :=
    ((finiteBlaschkeDenominatorPolynomial a).hasDerivAt (z : ℂ)).mul
      (hfinite'.sub_const (alpha : ℂ))
  have hright' := hright.congr_of_eventuallyEq heq
  have hunique :=
    ((finiteBlaschkeFiberPolynomial c alpha a).hasDerivAt (z : ℂ)).unique hright'
  simpa only [hB, sub_self, mul_zero, zero_add] using hunique

/-- Every fibre root is simple: its formal polynomial derivative is nonzero
at that root. -/
theorem derivative_eval_finiteBlaschkeFiberPolynomial_ne_zero
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ}
    (hzroot : (finiteBlaschkeFiberPolynomial c alpha a).IsRoot z) :
    (finiteBlaschkeFiberPolynomial c alpha a).derivative.eval z ≠ 0 := by
  let zc : Circle :=
    ⟨z, mem_sphere_zero_iff_norm.mpr
      (norm_eq_one_of_finiteBlaschkeFiberPolynomial_isRoot
        c alpha a ha hzroot)⟩
  have hderiv := derivative_eval_finiteBlaschkeFiberPolynomial_at_circle_root
    c alpha a ha zc (by simpa [zc] using hzroot)
  rw [hderiv]
  exact mul_ne_zero
    (finiteBlaschkeDenominatorPolynomial_eval_ne_zero a ha
      (norm_eq_one_of_finiteBlaschkeFiberPolynomial_isRoot
        c alpha a ha hzroot).le)
    (finiteBlaschke_deriv_ne_zero_circle c a ha zc)

/-- The multiset of fibre roots has no repetitions. -/
theorem finiteBlaschkeFiberPolynomial_roots_nodup
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberPolynomial c alpha a).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [count_roots]
  apply Nat.le_of_not_gt
  intro hmult
  have hboth := (one_lt_rootMultiplicity_iff_isRoot
    (finiteBlaschkeFiberPolynomial_ne_zero c alpha a ha)).mp hmult
  exact (derivative_eval_finiteBlaschkeFiberPolynomial_ne_zero
    c alpha a ha hboth.1) hboth.2

/-- Algebraic closedness of `ℂ` and the exact degree give exactly `d` roots,
counted with multiplicity. -/
theorem card_finiteBlaschkeFiberPolynomial_roots
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberPolynomial c alpha a).roots.card = d := by
  calc
    (finiteBlaschkeFiberPolynomial c alpha a).roots.card =
        (finiteBlaschkeFiberPolynomial c alpha a).natDegree :=
      (IsAlgClosed.splits
        (finiteBlaschkeFiberPolynomial c alpha a)).natDegree_eq_card_roots.symm
    _ = d := natDegree_finiteBlaschkeFiberPolynomial c alpha a ha

/-- The finite set of distinct roots of a fibre polynomial. -/
noncomputable def finiteBlaschkeFiberRootFinset {d : ℕ}
    (c alpha : Circle) (a : Fin d → ℂ) : Finset ℂ :=
  (finiteBlaschkeFiberPolynomial c alpha a).roots.toFinset

/-- There are exactly `d` distinct fibre roots. -/
theorem card_finiteBlaschkeFiberRootFinset
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    (finiteBlaschkeFiberRootFinset c alpha a).card = d := by
  rw [finiteBlaschkeFiberRootFinset,
    Multiset.toFinset_card_of_nodup
      (finiteBlaschkeFiberPolynomial_roots_nodup c alpha a ha)]
  exact card_finiteBlaschkeFiberPolynomial_roots c alpha a ha

/-- A canonical (choice-dependent) equivalence between the distinct fibre
roots and `Fin d`.  It is deliberately only pointwise in `alpha`. -/
noncomputable def finiteBlaschkeFiberRootEquiv
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    finiteBlaschkeFiberRootFinset c alpha a ≃ Fin d :=
  Finset.equivFinOfCardEq (card_finiteBlaschkeFiberRootFinset c alpha a ha)

/-- The root selected by the pointwise finite equivalence. -/
noncomputable def finiteBlaschkeFiberRoot
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (j : Fin d) : ℂ :=
  ((finiteBlaschkeFiberRootEquiv c alpha a ha).symm j : ℂ)

theorem finiteBlaschkeFiberRoot_isRoot
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (j : Fin d) :
    (finiteBlaschkeFiberPolynomial c alpha a).IsRoot
      (finiteBlaschkeFiberRoot c alpha a ha j) := by
  apply (mem_roots (finiteBlaschkeFiberPolynomial_ne_zero c alpha a ha)).mp
  exact Multiset.mem_toFinset.mp
    ((finiteBlaschkeFiberRootEquiv c alpha a ha).symm j).property

theorem norm_finiteBlaschkeFiberRoot
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (j : Fin d) :
    ‖finiteBlaschkeFiberRoot c alpha a ha j‖ = 1 :=
  norm_eq_one_of_finiteBlaschkeFiberPolynomial_isRoot c alpha a ha
    (finiteBlaschkeFiberRoot_isRoot c alpha a ha j)

/-- The selected root, now bundled as a unit-circle point. -/
noncomputable def finiteBlaschkeFiberRootCircle
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (j : Fin d) : Circle :=
  ⟨finiteBlaschkeFiberRoot c alpha a ha j,
    mem_sphere_zero_iff_norm.mpr
      (norm_finiteBlaschkeFiberRoot c alpha a ha j)⟩

theorem finiteBlaschke_finiteBlaschkeFiberRootCircle
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (j : Fin d) :
    finiteBlaschke c a (finiteBlaschkeFiberRootCircle c alpha a ha j : ℂ) =
      (alpha : ℂ) :=
  finiteBlaschke_eq_of_finiteBlaschkeFiberPolynomial_isRoot c alpha a ha
    (finiteBlaschkeFiberRoot_isRoot c alpha a ha j)

theorem finiteBlaschkeFiberRoot_injective
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) :
    Function.Injective (finiteBlaschkeFiberRoot c alpha a ha) := by
  intro i j hij
  apply (finiteBlaschkeFiberRootEquiv c alpha a ha).symm.injective
  exact Subtype.ext hij

/-- The pointwise enumeration exhausts every circle point in the fibre. -/
theorem finiteBlaschkeFiberRoot_exhaustive
    {d : ℕ} [NeZero d] (c alpha : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (z : Circle)
    (hz : finiteBlaschke c a (z : ℂ) = (alpha : ℂ)) :
    ∃ j : Fin d, finiteBlaschkeFiberRoot c alpha a ha j = (z : ℂ) := by
  have hzroot : (finiteBlaschkeFiberPolynomial c alpha a).IsRoot (z : ℂ) :=
    (finiteBlaschkeFiberPolynomial_isRoot_iff c alpha a ha z).mpr hz
  have hzmem : (z : ℂ) ∈ finiteBlaschkeFiberRootFinset c alpha a := by
    rw [finiteBlaschkeFiberRootFinset, Multiset.mem_toFinset]
    exact (mem_roots (finiteBlaschkeFiberPolynomial_ne_zero c alpha a ha)).mpr hzroot
  let rz : finiteBlaschkeFiberRootFinset c alpha a := ⟨(z : ℂ), hzmem⟩
  refine ⟨finiteBlaschkeFiberRootEquiv c alpha a ha rz, ?_⟩
  change (((finiteBlaschkeFiberRootEquiv c alpha a ha).symm
    (finiteBlaschkeFiberRootEquiv c alpha a ha rz) :
      finiteBlaschkeFiberRootFinset c alpha a) : ℂ) = (z : ℂ)
  simp [rz]

/-!
## Exact remaining covering/change-of-variables bridge

The algebraic fibre theorem above supplies `d` distinct points over every
`alpha`, while `finiteBlaschke_deriv_ne_zero_circle` supplies the local
noncriticality.  What remains is genuinely topological and measure-theoretic:

1. bundle `finiteBlaschke` as a continuous map `Circle → Circle` and use the
   nonzero derivative to construct continuous local inverse sheets;
2. combine compactness with the constant fibre cardinality proved above to
   show that this map is a degree-`d` covering (global continuous labelling is
   neither required nor generally available because of monodromy);
3. identify the real angular Jacobian of every local sheet with
   `finiteBlaschkeWeight a z`, and patch the local substitutions to prove the
   normalized-Haar formula

   `∫ z, g z = ∫ alpha, ∑ z ∈ B⁻¹{alpha},
      g z / finiteBlaschkeWeight a z`.

No part of this covering or change-of-variables assertion is assumed by the
definitions in this file.
-/

end CrouzeixFormalization
