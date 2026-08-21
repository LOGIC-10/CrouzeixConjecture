import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Finite-dimensional matrix foundations for the Crouzeix endpoint

This module fixes the concrete finite-dimensional model used throughout the
formalization.  Vectors carry the Euclidean (`ℓ²`) norm, matrices carry the
transported `ℓ²` operator norm, and matrix functional calculus is evaluation
of a scalar polynomial in the matrix algebra.

The final two declarations are *propositions*: they record, without asserting,
the polynomial and rational endpoint claimed in the frozen manuscript.  This
lets later modules prove exactly the public theorem without adding an
unproved assumption.
-/

namespace CrouzeixFormalization

open Polynomial
open scoped Matrix Matrix.Norms.L2Operator Polynomial

/-- Complex `n × n` matrices. -/
abbrev CMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Complex column vectors with their Euclidean (`ℓ²`) norm and inner product. -/
abbrev CVector (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- The continuous linear operator represented by a complex matrix. -/
noncomputable def matrixOperator {n : ℕ} (A : CMatrix n) :
    CVector n →L[ℂ] CVector n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A

/-- Matrix action on a Euclidean vector. -/
noncomputable def matrixAction {n : ℕ} (A : CMatrix n) (x : CVector n) : CVector n :=
  matrixOperator A x

/-- In coordinates, `matrixAction` is ordinary matrix-vector multiplication. -/
@[simp] theorem matrixAction_toLp {n : ℕ} (A : CMatrix n) (x : Fin n → ℂ) :
    matrixAction A (WithLp.toLp 2 x) = WithLp.toLp 2 (A *ᵥ x) := by
  simp [matrixAction, matrixOperator]

/-- The matrix adjoint, represented concretely by conjugate transpose. -/
def matrixAdjoint {n : ℕ} (A : CMatrix n) : CMatrix n := Aᴴ

/-- The scalar quadratic form `x ↦ xᴴ A x` from the manuscript. -/
noncomputable def matrixQuadraticForm {n : ℕ} (A : CMatrix n) (x : CVector n) : ℂ :=
  inner ℂ x (matrixAction A x)

/-- The numerical range `W(A) = {xᴴ A x | ‖x‖₂ = 1}`. -/
def numericalRange {n : ℕ} (A : CMatrix n) : Set ℂ :=
  {z | ∃ x : CVector n, ‖x‖ = 1 ∧ matrixQuadraticForm A x = z}

@[simp] theorem mem_numericalRange_iff {n : ℕ} {A : CMatrix n} {z : ℂ} :
    z ∈ numericalRange A ↔
      ∃ x : CVector n, ‖x‖ = 1 ∧ matrixQuadraticForm A x = z :=
  Iff.rfl

/-- The matrix norm in this module is definitionally the Euclidean operator norm. -/
@[simp] theorem norm_matrixOperator {n : ℕ} (A : CMatrix n) :
    ‖matrixOperator A‖ = ‖A‖ := by
  exact Matrix.l2_opNorm_toEuclideanCLM A

/-- The concrete matrix-to-operator bridge loses no information. -/
theorem matrixOperator_injective {n : ℕ} :
    Function.Injective (matrixOperator : CMatrix n → CVector n →L[ℂ] CVector n) := by
  intro A B h
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective h

/-- Conjugate transpose represents the Hilbert-space adjoint. -/
@[simp] theorem matrixOperator_adjoint {n : ℕ} (A : CMatrix n) :
    matrixOperator (matrixAdjoint A) = (matrixOperator A).adjoint := by
  simpa [matrixOperator, matrixAdjoint, ← ContinuousLinearMap.star_eq_adjoint] using
    (map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A)

/-- Polynomial evaluation `p(A)` in the complex matrix algebra. -/
noncomputable def polynomialEval {n : ℕ} (A : CMatrix n) (p : ℂ[X]) : CMatrix n :=
  aeval A p

@[simp] theorem polynomialEval_zero {n : ℕ} (A : CMatrix n) :
    polynomialEval A 0 = 0 := by
  simp [polynomialEval]

@[simp] theorem polynomialEval_one {n : ℕ} (A : CMatrix n) :
    polynomialEval A 1 = 1 := by
  simp [polynomialEval]

@[simp] theorem polynomialEval_X {n : ℕ} (A : CMatrix n) :
    polynomialEval A Polynomial.X = A := by
  simp [polynomialEval]

@[simp] theorem polynomialEval_C {n : ℕ} (A : CMatrix n) (c : ℂ) :
    polynomialEval A (Polynomial.C c) = algebraMap ℂ (CMatrix n) c := by
  simp [polynomialEval]

@[simp] theorem polynomialEval_add {n : ℕ} (A : CMatrix n) (p q : ℂ[X]) :
    polynomialEval A (p + q) = polynomialEval A p + polynomialEval A q := by
  simp [polynomialEval]

@[simp] theorem polynomialEval_mul {n : ℕ} (A : CMatrix n) (p q : ℂ[X]) :
    polynomialEval A (p * q) = polynomialEval A p * polynomialEval A q := by
  simp [polynomialEval]

/-- Polynomial functional calculus commutes with the matrix-to-operator bridge. -/
@[simp] theorem matrixOperator_polynomialEval {n : ℕ} (A : CMatrix n) (p : ℂ[X]) :
    matrixOperator (polynomialEval A p) = aeval (matrixOperator A) p := by
  simpa [matrixOperator, polynomialEval] using
    (Polynomial.aeval_algHom_apply
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAlgEquiv.toAlgHom A p).symm

/-- Supremum of `|p|` on `W(A)`.  Compactness, proved in a later module, turns
this supremum into the literal maximum appearing in the manuscript. -/
noncomputable def polynomialSupOnNumericalRange {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) : ℝ :=
  sSup ((fun z : ℂ => ‖p.eval z‖) '' numericalRange A)

/-- The reduced denominator of `r` has no zero on `W(A)`; equivalently, all
poles of the rational function lie off the numerical range. -/
def polesOffNumericalRange {n : ℕ} (A : CMatrix n) (r : RatFunc ℂ) : Prop :=
  ∀ z ∈ numericalRange A, r.denom.eval z ≠ 0

/-- Rational matrix evaluation using the reduced numerator and denominator.
Under `r.PolesOffNumericalRange A`, later spectral-inclusion results show that
the denominator matrix is invertible, so this is the usual `r(A)`. -/
noncomputable def rationalEval {n : ℕ} (A : CMatrix n) (r : RatFunc ℂ) : CMatrix n :=
  polynomialEval A r.num * (polynomialEval A r.denom)⁻¹

/-- Supremum of `|r|` on `W(A)`, using reduced rational evaluation. -/
noncomputable def rationalSupOnNumericalRange {n : ℕ}
    (A : CMatrix n) (r : RatFunc ℂ) : ℝ :=
  sSup ((fun z : ℂ => ‖RatFunc.eval (RingHom.id ℂ) z r‖) '' numericalRange A)

/-- The polynomial part of the finite-dimensional scalar Crouzeix endpoint
claimed in the manuscript.  It is deliberately a target proposition, not an
asserted theorem. -/
def PolynomialCrouzeixEndpoint : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (p : ℂ[X]),
    ‖polynomialEval A p‖ ≤ 2 * polynomialSupOnNumericalRange A p

/-- The complete finite-dimensional scalar endpoint claimed in the manuscript:
the polynomial inequality and the same inequality for every rational function
whose poles lie off the numerical range.  It is a target proposition only and
is not asserted in this foundational module. -/
def CrouzeixEndpoint : Prop :=
  PolynomialCrouzeixEndpoint ∧
    ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (r : RatFunc ℂ),
      polesOffNumericalRange A r →
        ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r

end CrouzeixFormalization
