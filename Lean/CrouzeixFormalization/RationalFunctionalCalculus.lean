import CrouzeixFormalization.NumericalRangeTopology
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Rational functional calculus for finite complex matrices

The reduced denominator of a rational function with no pole on the numerical
range is invertible at the matrix.  Consequently the quotient used in
`MatrixFoundations` is characterized by the usual denominator equations.  On
the scalar numerical range, the reduced quotient is continuous and attains
its supremum.
-/

namespace CrouzeixFormalization

open Polynomial
open scoped Matrix Matrix.Norms.L2Operator Polynomial

/-- Polynomial evaluations at the same matrix commute. -/
theorem polynomialEval_comm {n : ℕ} (A : CMatrix n) (p q : ℂ[X]) :
    polynomialEval A p * polynomialEval A q =
      polynomialEval A q * polynomialEval A p := by
  rw [← polynomialEval_mul, mul_comm, polynomialEval_mul]

/-- If the reduced denominator of `r` has no zero on `W(A)`, then its matrix
evaluation is a unit.  The proof combines spectral inclusion for the
numerical range with polynomial spectral mapping. -/
theorem denominatorEval_isUnit {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    IsUnit (polynomialEval A r.denom) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  apply spectrum.isUnit_of_zero_notMem ℂ
  intro hzero
  rw [polynomialEval, spectrum.map_polynomial_aeval] at hzero
  obtain ⟨z, hzspec, hzzero⟩ := hzero
  exact hr z (spectrum_subset_numericalRange A hzspec) (by simpa using hzzero)

/-- The evaluated denominator times its nonsingular inverse is the identity. -/
theorem denominatorEval_mul_inv {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    polynomialEval A r.denom * (polynomialEval A r.denom)⁻¹ = 1 := by
  have hunit := denominatorEval_isUnit hn A r hr
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- The nonsingular inverse times the evaluated denominator is the identity. -/
theorem denominatorEval_inv_mul {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    (polynomialEval A r.denom)⁻¹ * polynomialEval A r.denom = 1 := by
  have hunit := denominatorEval_isUnit hn A r hr
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit)

/-- `rationalEval A r` satisfies the right denominator equation. -/
theorem rationalEval_mul_denominator {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    rationalEval A r * polynomialEval A r.denom = polynomialEval A r.num := by
  rw [rationalEval, Matrix.mul_assoc, denominatorEval_inv_mul hn A r hr,
    Matrix.mul_one]

/-- `rationalEval A r` also satisfies the left denominator equation. -/
theorem denominator_mul_rationalEval {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    polynomialEval A r.denom * rationalEval A r = polynomialEval A r.num := by
  rw [rationalEval, ← Matrix.mul_assoc, polynomialEval_comm A r.denom r.num,
    Matrix.mul_assoc, denominatorEval_mul_inv hn A r hr, Matrix.mul_one]

/-- The right denominator equation uniquely characterizes rational matrix
evaluation when there are no poles on the numerical range. -/
theorem rationalEval_eq_of_mul_denominator_eq {n : ℕ} (A : CMatrix n)
    (hn : 0 < n) (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) (B : CMatrix n)
    (hB : B * polynomialEval A r.denom = polynomialEval A r.num) :
    B = rationalEval A r := by
  calc
    B = B * (polynomialEval A r.denom * (polynomialEval A r.denom)⁻¹) := by
      rw [denominatorEval_mul_inv hn A r hr, Matrix.mul_one]
    _ = (B * polynomialEval A r.denom) * (polynomialEval A r.denom)⁻¹ := by
      rw [Matrix.mul_assoc]
    _ = rationalEval A r := by rw [hB, rationalEval]

/-- Thus the usual right-quotient equation is equivalent to equality with
`rationalEval`. -/
theorem eq_rationalEval_iff_mul_denominator_eq {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (r : RatFunc ℂ) (hr : polesOffNumericalRange A r)
    (B : CMatrix n) :
    B = rationalEval A r ↔
      B * polynomialEval A r.denom = polynomialEval A r.num := by
  constructor
  · rintro rfl
    exact rationalEval_mul_denominator hn A r hr
  · exact rationalEval_eq_of_mul_denominator_eq A hn r hr B

/-- The scalar reduced rational quotient is continuous on `W(A)` whenever
its denominator has no zero there. -/
theorem continuousOn_rationalScalarEval {n : ℕ} (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    ContinuousOn (fun z : ℂ => RatFunc.eval (RingHom.id ℂ) z r)
      (numericalRange A) := by
  simpa [RatFunc.eval] using
    r.num.continuous.continuousOn.div r.denom.continuous.continuousOn hr

/-- The modulus of the scalar reduced rational quotient is continuous on the
numerical range. -/
theorem continuousOn_norm_rationalScalarEval {n : ℕ} (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    ContinuousOn (fun z : ℂ => ‖RatFunc.eval (RingHom.id ℂ) z r‖)
      (numericalRange A) :=
  (continuousOn_rationalScalarEval A r hr).norm

/-- A rational function without poles on `W(A)` attains the supremum used in
`rationalSupOnNumericalRange`. -/
theorem exists_rational_maximizer {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    ∃ z ∈ numericalRange A,
      rationalSupOnNumericalRange A r =
          ‖RatFunc.eval (RingHom.id ℂ) z r‖ ∧
        ∀ w ∈ numericalRange A,
          ‖RatFunc.eval (RingHom.id ℂ) w r‖ ≤
            ‖RatFunc.eval (RingHom.id ℂ) z r‖ := by
  simpa [rationalSupOnNumericalRange] using
    (numericalRange_isCompact A).exists_sSup_image_eq_and_ge
      (numericalRange_nonempty hn A)
      (continuousOn_norm_rationalScalarEval A r hr)

/-- Equivalently, a unit vector realizes the maximum of the rational modulus
on the numerical range. -/
theorem exists_unitVector_rational_maximizer {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (r : RatFunc ℂ) (hr : polesOffNumericalRange A r) :
    ∃ x : CVector n, ‖x‖ = 1 ∧
      rationalSupOnNumericalRange A r =
          ‖RatFunc.eval (RingHom.id ℂ) (matrixQuadraticForm A x) r‖ ∧
        ∀ y : CVector n, ‖y‖ = 1 →
          ‖RatFunc.eval (RingHom.id ℂ) (matrixQuadraticForm A y) r‖ ≤
            ‖RatFunc.eval (RingHom.id ℂ) (matrixQuadraticForm A x) r‖ := by
  obtain ⟨z, hz, hsup, hmax⟩ := exists_rational_maximizer hn A r hr
  obtain ⟨x, hx, hxz⟩ := hz
  refine ⟨x, hx, ?_, ?_⟩
  · simpa [hxz] using hsup
  · intro y hy
    simpa [hxz] using hmax (matrixQuadraticForm A y) ⟨y, hy, rfl⟩

/-- Rational matrix evaluation extends polynomial matrix evaluation. -/
@[simp] theorem rationalEval_algebraMap {n : ℕ} (A : CMatrix n) (p : ℂ[X]) :
    rationalEval A (algebraMap ℂ[X] (RatFunc ℂ) p) = polynomialEval A p := by
  simp [rationalEval]

/-- A polynomial, viewed as a rational function, has no poles. -/
@[simp] theorem polesOffNumericalRange_algebraMap {n : ℕ} (A : CMatrix n)
    (p : ℂ[X]) :
    polesOffNumericalRange A (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  simp [polesOffNumericalRange]

/-- The rational supremum agrees with the polynomial supremum on embedded
polynomials. -/
@[simp] theorem rationalSupOnNumericalRange_algebraMap {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) :
    rationalSupOnNumericalRange A (algebraMap ℂ[X] (RatFunc ℂ) p) =
      polynomialSupOnNumericalRange A p := by
  simp [rationalSupOnNumericalRange, polynomialSupOnNumericalRange]

/-- Precise approximation hypothesis sufficient to pass a polynomial
Crouzeix bound to one fixed rational function.  It separates the elementary
finite-dimensional functional calculus proved here from the external complex
approximation theorem needed for a general rational endpoint. -/
def HasPolynomialNumericalRangeApproximation {n : ℕ}
    (A : CMatrix n) (r : RatFunc ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : ℂ[X],
    ‖polynomialEval A p - rationalEval A r‖ ≤ ε ∧
      polynomialSupOnNumericalRange A p ≤
        rationalSupOnNumericalRange A r + ε

/-- The polynomial endpoint implies the rational endpoint for every rational
function admitting the preceding simultaneous scalar/operator
approximation. -/
theorem rationalBound_of_polynomialApproximation
    (hpoly : PolynomialCrouzeixEndpoint) {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (r : RatFunc ℂ)
    (happrox : HasPolynomialNumericalRangeApproximation A r) :
    ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have heps : 0 < δ / 3 := div_pos hδ (by norm_num)
  obtain ⟨p, hop, hsup⟩ := happrox (δ / 3) heps
  have htriangle :
      ‖rationalEval A r‖ ≤
        ‖polynomialEval A p‖ +
          ‖polynomialEval A p - rationalEval A r‖ := by
    calc
      ‖rationalEval A r‖ =
          ‖polynomialEval A p -
            (polynomialEval A p - rationalEval A r)‖ := by
              congr 1
              abel
      _ ≤ ‖polynomialEval A p‖ +
          ‖polynomialEval A p - rationalEval A r‖ := norm_sub_le _ _
  calc
    ‖rationalEval A r‖ ≤
        ‖polynomialEval A p‖ +
          ‖polynomialEval A p - rationalEval A r‖ := htriangle
    _ ≤ 2 * polynomialSupOnNumericalRange A p + δ / 3 :=
      add_le_add (hpoly n hn A p) hop
    _ ≤ 2 * (rationalSupOnNumericalRange A r + δ / 3) + δ / 3 := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hsup (by norm_num)) le_rfl
    _ = 2 * rationalSupOnNumericalRange A r + δ := by ring

/-- Embedded polynomials satisfy the simultaneous approximation property
exactly (with zero error). -/
theorem hasPolynomialNumericalRangeApproximation_algebraMap {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) :
    HasPolynomialNumericalRangeApproximation A
      (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  intro ε hε
  refine ⟨p, ?_, ?_⟩
  · simp [hε.le]
  · simp [hε.le]

/-- As a consistency check, the polynomial Crouzeix endpoint gives the
rational statement on the polynomial subalgebra. -/
theorem rationalBound_algebraMap (hpoly : PolynomialCrouzeixEndpoint)
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℂ[X]) :
    ‖rationalEval A (algebraMap ℂ[X] (RatFunc ℂ) p)‖ ≤
      2 * rationalSupOnNumericalRange A
        (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  exact rationalBound_of_polynomialApproximation hpoly hn A _
    (hasPolynomialNumericalRangeApproximation_algebraMap A p)

end CrouzeixFormalization
