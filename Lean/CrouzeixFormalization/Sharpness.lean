import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic

/-!
# Sharpness of the constant two

This file formalizes the standard two-dimensional sharpness example for the
Crouzeix inequality.  On `EuclideanSpace ℂ (Fin 2)` we use the nilpotent
Jordan block

```
       0  1
  J =
       0  0.
```

For the identity polynomial `p(z) = z`, one has `p(J) = J`, the operator norm
of `J` is one, and its numerical radius is exactly one half.  Consequently the
quotient is exactly two, so no smaller universal constant can work.

The numerical-radius equality is proved as an exact supremum statement: every
unit vector gives a numerical value of modulus at most `1 / 2`, and a concrete
unit vector attains that bound.
-/

noncomputable section

open scoped ComplexConjugate Matrix.Norms.L2Operator
open WithLp

namespace CrouzeixFormalization

/-- The two-dimensional complex Euclidean space used in the sharpness example. -/
abbrev E2 := EuclideanSpace Complex (Fin 2)

/-- The nilpotent two-by-two Jordan block. -/
def jordanMatrix : Matrix (Fin 2) (Fin 2) Complex :=
  !![0, 1; 0, 0]

/-- The Jordan block as a continuous linear operator on complex Euclidean space. -/
def jordanOperator : E2 →L[Complex] E2 :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := Complex) jordanMatrix

/-- The identity polynomial used in the sharpness example. -/
def identityPolynomial : Polynomial Complex := Polynomial.X

/-- Evaluating the identity polynomial at the Jordan block returns the block. -/
theorem identityPolynomial_aeval :
    Polynomial.aeval jordanMatrix identityPolynomial = jordanMatrix := by
  simp [identityPolynomial]

/-- Coordinate formula for the action of the Jordan block. -/
theorem jordanOperator_apply (x : E2) :
    jordanOperator x = EuclideanSpace.single 0 (x 1) := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [jordanOperator, jordanMatrix, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, EuclideanSpace.single_apply]

/-- The Jordan block has operator norm exactly one. -/
theorem jordanOperator_norm : ‖jordanOperator‖ = 1 := by
  apply le_antisymm
  · refine jordanOperator.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [jordanOperator_apply, EuclideanSpace.norm_single, one_mul]
    exact PiLp.norm_apply_le x 1
  · let e₁ : E2 := EuclideanSpace.single 1 1
    have h := jordanOperator.le_opNorm e₁
    simpa [e₁, jordanOperator_apply, EuclideanSpace.norm_single] using h

/-- Equivalently, the Jordan matrix has L² operator norm exactly one. -/
theorem jordanMatrix_norm : ‖jordanMatrix‖ = 1 := by
  simpa [jordanOperator, Matrix.cstar_norm_def] using jordanOperator_norm

/-- Thus the identity polynomial evaluated at the matrix also has norm one. -/
theorem identityPolynomial_aeval_norm :
    ‖Polynomial.aeval jordanMatrix identityPolynomial‖ = 1 := by
  rw [identityPolynomial_aeval, jordanMatrix_norm]

/-- The numerical value `⟨x, Jx⟩` of the Jordan block at `x`. -/
def jordanNumericalValue (x : E2) : Complex :=
  inner Complex x (jordanOperator x)

/-- Explicit coordinate formula for the numerical value. -/
theorem jordanNumericalValue_formula (x : E2) :
    jordanNumericalValue x = star (x 0) * x 1 := by
  rw [jordanNumericalValue, jordanOperator_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, EuclideanSpace.single_apply, mul_comm]

/-- Every unit vector gives a numerical value of modulus at most one half. -/
theorem jordanNumericalValue_norm_le_half (x : E2) (hx : ‖x‖ = 1) :
    ‖jordanNumericalValue x‖ ≤ (1 / 2 : ℝ) := by
  rw [jordanNumericalValue_formula, norm_mul, norm_star]
  have hsq := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two] at hsq
  rw [hx] at hsq
  norm_num at hsq ⊢
  nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]

/-- A concrete unit vector attaining the boundary of the numerical range. -/
def extremalVector : E2 :=
  toLp 2 ![((Real.sqrt 2 / 2 : ℝ) : Complex), ((Real.sqrt 2 / 2 : ℝ) : Complex)]

@[simp] theorem extremalVector_apply_zero :
    extremalVector 0 = ((Real.sqrt 2 / 2 : ℝ) : Complex) := by
  simp [extremalVector]

@[simp] theorem extremalVector_apply_one :
    extremalVector 1 = ((Real.sqrt 2 / 2 : ℝ) : Complex) := by
  simp [extremalVector]

/-- The extremal vector has Euclidean norm one. -/
theorem extremalVector_norm : ‖extremalVector‖ = 1 := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hsq := EuclideanSpace.norm_sq_eq extremalVector
  simp only [Fin.sum_univ_two, extremalVector_apply_zero, extremalVector_apply_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hsq
  have hnorm_nonneg : 0 ≤ ‖extremalVector‖ := norm_nonneg _
  nlinarith

/-- The extremal vector attains numerical modulus exactly one half. -/
theorem extremalVector_attains_half :
    ‖jordanNumericalValue extremalVector‖ = (1 / 2 : ℝ) := by
  rw [jordanNumericalValue_formula, norm_mul, norm_star]
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
  simp only [extremalVector_apply_zero, extremalVector_apply_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  nlinarith

/-- The set of moduli of numerical values on unit vectors. -/
def numericalModuli (T : E2 →L[Complex] E2) : Set ℝ :=
  {r | ∃ x : E2, ‖x‖ = 1 ∧ r = ‖inner Complex x (T x)‖}

/-- The numerical radius, defined as the supremum over unit vectors. -/
def numericalRadius (T : E2 →L[Complex] E2) : ℝ :=
  sSup (numericalModuli T)

/-- One half is the greatest numerical modulus of the Jordan block. -/
theorem jordanNumericalModuli_isGreatest :
    IsGreatest (numericalModuli jordanOperator) (1 / 2 : ℝ) := by
  constructor
  · exact ⟨extremalVector, extremalVector_norm, extremalVector_attains_half.symm⟩
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact jordanNumericalValue_norm_le_half x hx

/-- The numerical radius of the nilpotent Jordan block is exactly one half. -/
theorem jordanNumericalRadius :
    numericalRadius jordanOperator = (1 / 2 : ℝ) := by
  exact jordanNumericalModuli_isGreatest.csSup_eq

/-- For `p(z) = z`, the sharpness quotient is exactly two. -/
theorem jordanSharpnessRatio :
    ‖jordanOperator‖ / numericalRadius jordanOperator = (2 : ℝ) := by
  rw [jordanOperator_norm, jordanNumericalRadius]
  norm_num

/-- The Jordan example violates every proposed constant strictly below two. -/
theorem jordan_refutes_constant_lt_two {C : ℝ} (hC : C < 2) :
    ¬ ‖jordanOperator‖ ≤ C * numericalRadius jordanOperator := by
  rw [jordanOperator_norm, jordanNumericalRadius]
  norm_num
  linarith

/-- Hence any constant valid for all operators must be at least two. -/
theorem universal_numerical_radius_constant_ge_two {C : ℝ}
    (hUniversal : ∀ T : E2 →L[Complex] E2, ‖T‖ ≤ C * numericalRadius T) :
    2 ≤ C := by
  by_contra h
  exact jordan_refutes_constant_lt_two (lt_of_not_ge h) (hUniversal jordanOperator)

end CrouzeixFormalization
