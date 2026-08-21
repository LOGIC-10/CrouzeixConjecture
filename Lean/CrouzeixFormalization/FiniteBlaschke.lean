import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Finite Blaschke products: boundary algebra

This module develops from first principles the disk-automorphism factors used
in manuscript lines 103--122.  It proves pole-freeness on the closed disk,
unimodularity on the unit circle, and the strictly positive Poisson weight
that is the boundary angular derivative of a factor.  The global covering and
sheetwise change-of-variables theorem is kept in a later module.
-/

noncomputable section

open scoped ComplexConjugate

namespace CrouzeixFormalization

/-- The elementary Blaschke factor with zero `a`. -/
def blaschkeFactor (a z : ℂ) : ℂ :=
  (z - a) / (1 - star a * z)

/-- A finite Blaschke product, encoded by its unimodular leading constant and
finite list of zeros. -/
def finiteBlaschke {d : ℕ} (c : Circle) (a : Fin d → ℂ) (z : ℂ) : ℂ :=
  (c : ℂ) * ∏ i, blaschkeFactor (a i) z

/-- Admissible zeros lie in the open unit disk. -/
def BlaschkeZeros {d : ℕ} (a : Fin d → ℂ) : Prop :=
  ∀ i, ‖a i‖ < 1

/-- The positive boundary angular-derivative density of a single factor. -/
def blaschkeWeight (a z : ℂ) : ℝ :=
  (1 - ‖a‖ ^ 2) / ‖z - a‖ ^ 2

/-- The total angular-derivative density of a finite Blaschke product. -/
def finiteBlaschkeWeight {d : ℕ} (a : Fin d → ℂ) (z : ℂ) : ℝ :=
  ∑ i, blaschkeWeight (a i) z

theorem blaschke_denominator_ne_zero {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro hzero
  have hprod : star a * z = 1 := (sub_eq_zero.mp hzero).symm
  have hnorm : ‖a‖ * ‖z‖ = 1 := by
    have := congrArg norm hprod
    simpa [norm_mul] using this
  have hlt : ‖a‖ * ‖z‖ < 1 := by
    calc
      ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hz (norm_nonneg a)
      _ < 1 := by simpa using ha
  linarith

theorem circle_sub_norm_eq_denominator_norm (a : ℂ) (z : Circle) :
    ‖(z : ℂ) - a‖ = ‖1 - star a * (z : ℂ)‖ := by
  have hfactor : (z : ℂ) - a =
      (z : ℂ) * (1 - star (z : ℂ) * a) := by
    rw [mul_sub, mul_one, ← mul_assoc]
    have hzunit : (z : ℂ) * star (z : ℂ) = 1 := by
      rw [mul_comm]
      rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
      simp
    rw [hzunit, one_mul]
  have hconj : star (1 - star (z : ℂ) * a) =
      1 - star a * (z : ℂ) := by
    simp
    ring
  calc
    ‖(z : ℂ) - a‖ =
        ‖(z : ℂ) * (1 - star (z : ℂ) * a)‖ := by rw [hfactor]
    _ = ‖1 - star (z : ℂ) * a‖ := by simp
    _ = ‖star (1 - star (z : ℂ) * a)‖ := norm_star _ |>.symm
    _ = ‖1 - star a * (z : ℂ)‖ := by rw [hconj]

/-- A Blaschke factor is unimodular on the circle. -/
theorem norm_blaschkeFactor_circle {a : ℂ} (ha : ‖a‖ < 1) (z : Circle) :
    ‖blaschkeFactor a (z : ℂ)‖ = 1 := by
  have hden := blaschke_denominator_ne_zero ha (by simp : ‖(z : ℂ)‖ ≤ 1)
  rw [blaschkeFactor, norm_div, circle_sub_norm_eq_denominator_norm]
  exact div_self (norm_ne_zero_iff.mpr hden)

/-- Every finite Blaschke product is unimodular on the circle. -/
theorem norm_finiteBlaschke_circle {d : ℕ} (c : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (z : Circle) :
    ‖finiteBlaschke c a (z : ℂ)‖ = 1 := by
  rw [finiteBlaschke, norm_mul]
  simp only [Circle.norm_coe, one_mul, norm_prod]
  apply Finset.prod_eq_one
  intro i hi
  exact norm_blaschkeFactor_circle (ha i) z

/-- A circle point cannot equal an admissible Blaschke zero. -/
theorem circle_ne_blaschke_zero {a : ℂ} (ha : ‖a‖ < 1) (z : Circle) :
    (z : ℂ) ≠ a := by
  intro h
  have : ‖a‖ = 1 := by rw [← h]; simp
  linarith

/-- The factor weight is strictly positive on the unit circle. -/
theorem blaschkeWeight_pos {a : ℂ} (ha : ‖a‖ < 1) (z : Circle) :
    0 < blaschkeWeight a (z : ℂ) := by
  have hnum : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hne := circle_ne_blaschke_zero ha z
  have hden : 0 < ‖(z : ℂ) - a‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact div_pos hnum hden

/-- Derivative of a single factor away from its denominator zero. -/
theorem hasDerivAt_blaschkeFactor {a z : ℂ}
    (hden : 1 - star a * z ≠ 0) :
    HasDerivAt (blaschkeFactor a)
      ((1 - star a * a) / (1 - star a * z) ^ 2) z := by
  unfold blaschkeFactor
  have hn : HasDerivAt (fun w : ℂ => w - a) 1 z :=
    (hasDerivAt_id z).sub_const a
  have hd : HasDerivAt (fun w : ℂ => 1 - star a * w) (-star a) z := by
    convert (hasDerivAt_const z 1).sub
      ((hasDerivAt_const z (star a)).mul (hasDerivAt_id z)) using 1
    all_goals ring
  convert hn.div hd hden using 1
  field_simp [hden]
  ring

/-- Exact boundary logarithmic-derivative identity for one factor. -/
theorem blaschkeFactor_derivative_circle {a : ℂ} (ha : ‖a‖ < 1)
    (z : Circle) :
    deriv (blaschkeFactor a) (z : ℂ) * (z : ℂ) =
      (blaschkeWeight a (z : ℂ) : ℂ) *
        blaschkeFactor a (z : ℂ) := by
  have hden := blaschke_denominator_ne_zero ha (by simp : ‖(z : ℂ)‖ ≤ 1)
  rw [(hasDerivAt_blaschkeFactor hden).deriv]
  unfold blaschkeWeight blaschkeFactor
  have hza : (z : ℂ) - a ≠ 0 := sub_ne_zero.mpr (circle_ne_blaschke_zero ha z)
  have hnorma : ((‖a‖ ^ 2 : ℝ) : ℂ) = star a * a := by
    rw [RCLike.star_def, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
  have hnormza : ((‖(z : ℂ) - a‖ ^ 2 : ℝ) : ℂ) =
      star ((z : ℂ) - a) * ((z : ℂ) - a) := by
    rw [RCLike.star_def, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self]
  have hzstar : star (z : ℂ) * (z : ℂ) = 1 := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self]
    simp
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hnorma, hnormza]
  have hstarza : star ((z : ℂ) - a) ≠ 0 := star_ne_zero.mpr hza
  field_simp [hden, hza, hstarza]
  rw [star_sub]
  ring_nf at hzstar ⊢
  rw [hzstar]
  ring

/-- A Blaschke factor has no zero on the unit circle. -/
theorem blaschkeFactor_ne_zero_circle {a : ℂ} (ha : ‖a‖ < 1)
    (z : Circle) :
    blaschkeFactor a (z : ℂ) ≠ 0 := by
  exact norm_ne_zero_iff.mp (by rw [norm_blaschkeFactor_circle ha z]; exact one_ne_zero)

/-- The total boundary weight is nonnegative. -/
theorem finiteBlaschkeWeight_nonneg {d : ℕ} (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (z : Circle) :
    0 ≤ finiteBlaschkeWeight a (z : ℂ) := by
  exact Finset.sum_nonneg fun i _ => (blaschkeWeight_pos (ha i) z).le

/-- A nonconstant finite Blaschke product has strictly positive boundary
angular derivative. -/
theorem finiteBlaschkeWeight_pos {d : ℕ} [NeZero d] (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) (z : Circle) :
    0 < finiteBlaschkeWeight a (z : ℂ) := by
  unfold finiteBlaschkeWeight
  exact Finset.sum_pos' (fun i _ => (blaschkeWeight_pos (ha i) z).le)
    ⟨0, Finset.mem_univ _, blaschkeWeight_pos (ha 0) z⟩

/-- Product-rule derivative formula for a finite Blaschke product. -/
theorem hasDerivAt_finiteBlaschke {d : ℕ} (c : Circle) (a : Fin d → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasDerivAt (finiteBlaschke c a)
      ((c : ℂ) * ∑ i, (∏ j ∈ Finset.univ.erase i, blaschkeFactor (a j) z) *
        ((1 - star (a i) * a i) / (1 - star (a i) * z) ^ 2)) z := by
  have hfac : ∀ i : Fin d, HasDerivAt (blaschkeFactor (a i))
      ((1 - star (a i) * a i) / (1 - star (a i) * z) ^ 2) z := fun i =>
    hasDerivAt_blaschkeFactor (blaschke_denominator_ne_zero (ha i) hz)
  have hprod := HasDerivAt.fun_finset_prod
    (u := Finset.univ) (f := fun i => blaschkeFactor (a i))
    (f' := fun i => (1 - star (a i) * a i) /
      (1 - star (a i) * z) ^ 2) (fun i _ => hfac i)
  unfold finiteBlaschke
  exact hprod.const_mul (c : ℂ)

/-- Exact logarithmic-derivative identity for the whole finite product on the
unit circle. -/
theorem finiteBlaschke_derivative_circle {d : ℕ} (c : Circle)
    (a : Fin d → ℂ) (ha : BlaschkeZeros a) (z : Circle) :
    deriv (finiteBlaschke c a) (z : ℂ) * (z : ℂ) =
      (finiteBlaschkeWeight a (z : ℂ) : ℂ) *
        finiteBlaschke c a (z : ℂ) := by
  have hderiv := (hasDerivAt_finiteBlaschke c a ha
    (by simp : ‖(z : ℂ)‖ ≤ 1)).deriv
  rw [hderiv]
  unfold finiteBlaschkeWeight finiteBlaschke
  simp only [Complex.ofReal_sum]
  calc
    ((c : ℂ) * ∑ i, (∏ j ∈ Finset.univ.erase i,
        blaschkeFactor (a j) (z : ℂ)) *
          ((1 - star (a i) * a i) /
            (1 - star (a i) * (z : ℂ)) ^ 2)) * (z : ℂ) =
        ∑ i, (c : ℂ) * (((∏ j ∈ Finset.univ.erase i,
          blaschkeFactor (a j) (z : ℂ)) *
            ((1 - star (a i) * a i) /
              (1 - star (a i) * (z : ℂ)) ^ 2)) * (z : ℂ)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∑ i, (c : ℂ) * ((blaschkeWeight (a i) (z : ℂ) : ℂ) *
        ∏ j, blaschkeFactor (a j) (z : ℂ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      have hfactor := blaschkeFactor_derivative_circle (ha i) z
      have hdeni := blaschke_denominator_ne_zero (ha i)
        (by simp : ‖(z : ℂ)‖ ≤ 1)
      rw [(hasDerivAt_blaschkeFactor hdeni).deriv] at hfactor
      calc
        ((∏ j ∈ Finset.univ.erase i, blaschkeFactor (a j) (z : ℂ)) *
              ((1 - star (a i) * a i) /
                (1 - star (a i) * (z : ℂ)) ^ 2)) * (z : ℂ) =
            (∏ j ∈ Finset.univ.erase i, blaschkeFactor (a j) (z : ℂ)) *
              (((1 - star (a i) * a i) /
                (1 - star (a i) * (z : ℂ)) ^ 2) * (z : ℂ)) := by ring
        _ =
            (∏ j ∈ Finset.univ.erase i, blaschkeFactor (a j) (z : ℂ)) *
              ((blaschkeWeight (a i) (z : ℂ) : ℂ) *
                blaschkeFactor (a i) (z : ℂ)) := by rw [hfactor]
        _ = (blaschkeWeight (a i) (z : ℂ) : ℂ) *
              ((∏ j ∈ Finset.univ.erase i,
                blaschkeFactor (a j) (z : ℂ)) *
                  blaschkeFactor (a i) (z : ℂ)) := by ring
        _ = (blaschkeWeight (a i) (z : ℂ) : ℂ) *
              ∏ j, blaschkeFactor (a j) (z : ℂ) := by
            rw [Finset.prod_erase_mul Finset.univ
              (fun j => blaschkeFactor (a j) (z : ℂ)) (Finset.mem_univ i)]
    _ = (∑ i, (blaschkeWeight (a i) (z : ℂ) : ℂ)) *
        ((c : ℂ) * ∏ j, blaschkeFactor (a j) (z : ℂ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring

end CrouzeixFormalization
