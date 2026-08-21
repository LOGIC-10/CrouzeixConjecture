import CrouzeixFormalization.MatrixFoundations
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-!
# Accretive matrices and inverse real parts

This module isolates the finite-dimensional accretive-matrix argument used by
the boundary-kernel proof.  In particular, it proves the exact inverse
real-part congruence and turns a strict supporting-half-plane inequality on
unit vectors into invertibility and positivity of the rotated resolvent.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace CrouzeixFormalization

/-- Hermitian real part of a square complex matrix. -/
def accretiveRePart {n : ℕ} (T : CMatrix n) : CMatrix n :=
  (2 : ℂ)⁻¹ • (T + Tᴴ)

/-- A matrix is accretive when its Hermitian real part is positive semidefinite. -/
def MatrixAccretive {n : ℕ} (T : CMatrix n) : Prop :=
  (accretiveRePart T).PosSemidef

/-- A matrix is strictly accretive when its Hermitian real part is positive definite. -/
def MatrixStrictlyAccretive {n : ℕ} (T : CMatrix n) : Prop :=
  (accretiveRePart T).PosDef

/-- The shifted matrix `ζI - A`. -/
def shiftedMatrix {n : ℕ} (A : CMatrix n) (ζ : ℂ) : CMatrix n :=
  algebraMap ℂ (CMatrix n) ζ - A

/-- The rotation of `ζI-A` whose quadratic forms face the supporting half-plane. -/
def supportingAccretiveMatrix {n : ℕ} (A : CMatrix n) (normal ζ : ℂ) : CMatrix n :=
  star normal • shiftedMatrix A ζ

/-- The strict supporting-half-plane inequality, stated exactly on Euclidean
unit vectors.  The intended use has `‖normal‖ = 1`. -/
def StrictSupportingHalfPlane {n : ℕ} (A : CMatrix n) (normal ζ : ℂ) : Prop :=
  ∀ x : CVector n, ‖x‖ = 1 →
    0 < Complex.re (star normal * (ζ - matrixQuadraticForm A x))

@[simp]
theorem matrixRePart_isHermitian {n : ℕ} (T : CMatrix n) :
    (accretiveRePart T).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp [accretiveRePart]
  module

@[simp]
theorem matrixQuadraticForm_smul {n : ℕ} (T : CMatrix n) (c : ℂ) (x : CVector n) :
    matrixQuadraticForm T (c • x) = star c * c * matrixQuadraticForm T x := by
  simp [matrixQuadraticForm, matrixAction, matrixOperator, inner_smul_left,
    inner_smul_right, mul_assoc]
  ring

@[simp]
theorem matrixAction_algebraMap {n : ℕ} (ζ : ℂ) (x : CVector n) :
    matrixAction (algebraMap ℂ (CMatrix n) ζ) x = ζ • x := by
  apply WithLp.ofLp_injective (p := 2)
  simp [matrixAction, matrixOperator, Matrix.algebraMap_eq_diagonal,
    Pi.algebraMap_def]

@[simp]
theorem matrixAction_add {n : ℕ} (S T : CMatrix n) (x : CVector n) :
    matrixAction (S + T) x = matrixAction S x + matrixAction T x := by
  simp [matrixAction, matrixOperator]

@[simp]
theorem matrixAction_sub {n : ℕ} (S T : CMatrix n) (x : CVector n) :
    matrixAction (S - T) x = matrixAction S x - matrixAction T x := by
  simp [matrixAction, matrixOperator]

@[simp]
theorem matrixAction_smul {n : ℕ} (c : ℂ) (T : CMatrix n) (x : CVector n) :
    matrixAction (c • T) x = c • matrixAction T x := by
  simp [matrixAction, matrixOperator]

@[simp]
theorem matrixQuadraticForm_toLp {n : ℕ} (T : CMatrix n) (x : Fin n → ℂ) :
    matrixQuadraticForm T (WithLp.toLp 2 x) = star x ⬝ᵥ (T *ᵥ x) := by
  simp [matrixQuadraticForm, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

/-- The quadratic form of the Hermitian real part is the real part of the
original quadratic form, embedded back into `ℂ`. -/
theorem matrixQuadraticForm_rePart {n : ℕ} (T : CMatrix n) (x : CVector n) :
    matrixQuadraticForm (accretiveRePart T) x =
      (Complex.re (matrixQuadraticForm T x) : ℂ) := by
  have hadjoint : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Tᴴ =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T).adjoint := by
    simpa [matrixAdjoint] using matrixOperator_adjoint T
  change inner ℂ x (matrixOperator (accretiveRePart T) x) =
    (Complex.re (inner ℂ x (matrixOperator T x)) : ℂ)
  simp only [accretiveRePart, matrixOperator, map_smul, map_add,
    ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, inner_smul_right, inner_add_right]
  rw [hadjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) T x) x]
  rw [Complex.re_eq_add_conj]
  ring

/-- On a unit vector, the rotated shifted matrix has precisely the supporting
half-plane quadratic form. -/
theorem matrixQuadraticForm_supportingAccretiveMatrix {n : ℕ}
    (A : CMatrix n) (normal ζ : ℂ) (x : CVector n) (hx : ‖x‖ = 1) :
    matrixQuadraticForm (supportingAccretiveMatrix A normal ζ) x =
      star normal * (ζ - matrixQuadraticForm A x) := by
  unfold supportingAccretiveMatrix shiftedMatrix
  rw [matrixQuadraticForm, matrixAction_smul, matrixAction_sub,
    matrixAction_algebraMap]
  simp [matrixQuadraticForm, inner_sub_right, inner_smul_right, hx]

/-- Exact real-part identity for an invertible matrix:
`Re(T⁻¹) = T⁻ᴴ Re(T) T⁻¹`. -/
theorem accretiveRePart_nonsing_inv {n : ℕ} (T : CMatrix n)
    (hdet : IsUnit T.det) :
    accretiveRePart T⁻¹ = (T⁻¹)ᴴ * accretiveRePart T * T⁻¹ := by
  have hright : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
  have hleftStar : (T⁻¹)ᴴ * Tᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hright]
    simp
  simp [accretiveRePart, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    hright, hleftStar, add_comm]

/-- Accretivity is preserved by inverse congruence. -/
theorem MatrixAccretive.nonsing_inv {n : ℕ} {T : CMatrix n}
    (hT : MatrixAccretive T) (hdet : IsUnit T.det) :
    MatrixAccretive T⁻¹ := by
  rw [MatrixAccretive, accretiveRePart_nonsing_inv T hdet]
  exact hT.conjTranspose_mul_mul_same T⁻¹

/-- Strict accretivity is preserved by inverse congruence. -/
theorem MatrixStrictlyAccretive.nonsing_inv {n : ℕ} {T : CMatrix n}
    (hT : MatrixStrictlyAccretive T) (hdet : IsUnit T.det) :
    MatrixStrictlyAccretive T⁻¹ := by
  rw [MatrixStrictlyAccretive, accretiveRePart_nonsing_inv T hdet]
  apply hT.conjTranspose_mul_mul_same
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    (Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det T).mpr hdet))

/-- Positivity of the real quadratic form on the unit sphere is exactly the
normalization input needed for strict accretivity. -/
theorem strictlyAccretive_of_unit_re_quadratic_pos {n : ℕ} {T : CMatrix n}
    (hunit : ∀ x : CVector n, ‖x‖ = 1 →
      0 < Complex.re (matrixQuadraticForm T x)) :
    MatrixStrictlyAccretive T := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (matrixRePart_isHermitian T) ?_
  intro x hx
  let v : CVector n := WithLp.toLp 2 x
  have hv : v ≠ 0 := by
    intro hv0
    apply hx
    apply WithLp.toLp_injective (p := 2)
    simpa [v] using hv0
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : CVector n := ((‖v‖ : ℂ)⁻¹) • v
  have hunorm : ‖u‖ = 1 := by
    simp [u, norm_smul, hvnorm.ne']
  have hu := hunit u hunorm
  have hv_eq : v = (‖v‖ : ℂ) • u := by
    simp [u, hvnorm.ne']
  have hvre : 0 < Complex.re (matrixQuadraticForm T v) := by
    rw [hv_eq, matrixQuadraticForm_smul]
    simpa [Complex.mul_re] using mul_pos (mul_pos hvnorm hvnorm) hu
  have hvpos : 0 < matrixQuadraticForm (accretiveRePart T) v := by
    rw [matrixQuadraticForm_rePart]
    exact_mod_cast hvre
  simpa [v] using hvpos

/-- A strictly accretive square matrix has trivial kernel, hence is a unit. -/
theorem MatrixStrictlyAccretive.isUnit {n : ℕ} {T : CMatrix n}
    (hT : MatrixStrictlyAccretive T) : IsUnit T := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  let d := x - y
  have hd : d ≠ 0 := by
    simpa [d, sub_eq_zero] using hne
  have hTd : T *ᵥ d = 0 := by
    simp [d, Matrix.mulVec_sub, hxy]
  have hpositive := hT.dotProduct_mulVec_pos hd
  have hTqzero : matrixQuadraticForm T (WithLp.toLp 2 d) = 0 := by
    simp [hTd]
  have hrepositive :
      0 < matrixQuadraticForm (accretiveRePart T) (WithLp.toLp 2 d) := by
    simpa using hpositive
  rw [matrixQuadraticForm_rePart, hTqzero] at hrepositive
  simp at hrepositive

/-- A strict supporting-half-plane inequality produces a strictly accretive
rotated shift. -/
theorem supportingAccretiveMatrix_strictlyAccretive {n : ℕ}
    (A : CMatrix n) (normal ζ : ℂ)
    (hsupport : StrictSupportingHalfPlane A normal ζ) :
    MatrixStrictlyAccretive (supportingAccretiveMatrix A normal ζ) := by
  apply strictlyAccretive_of_unit_re_quadratic_pos
  intro x hx
  rw [matrixQuadraticForm_supportingAccretiveMatrix A normal ζ x hx]
  exact hsupport x hx

/-- Consequently, the rotated shifted matrix is invertible. -/
theorem supportingAccretiveMatrix_isUnit {n : ℕ}
    (A : CMatrix n) (normal ζ : ℂ)
    (hsupport : StrictSupportingHalfPlane A normal ζ) :
    IsUnit (supportingAccretiveMatrix A normal ζ) :=
  (supportingAccretiveMatrix_strictlyAccretive A normal ζ hsupport).isUnit

/-- If the normal has unit modulus, inversion removes its conjugate rotation:
`(conj(normal) • D)⁻¹ = normal • D⁻¹`. -/
theorem supportingAccretiveMatrix_nonsing_inv {n : ℕ}
    (A : CMatrix n) (normal ζ : ℂ) (hnormal : ‖normal‖ = 1)
    (hunit : IsUnit (supportingAccretiveMatrix A normal ζ)) :
    (supportingAccretiveMatrix A normal ζ)⁻¹ =
      normal • (shiftedMatrix A ζ)⁻¹ := by
  let D := shiftedMatrix A ζ
  have hTinjective :
      Function.Injective (supportingAccretiveMatrix A normal ζ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hDinjective : Function.Injective D.mulVec := by
    intro x y hxy
    apply hTinjective
    simpa only [supportingAccretiveMatrix, D, Matrix.smul_mulVec] using
      congrArg (fun v => star normal • v) hxy
  have hDunit : IsUnit D := Matrix.mulVec_injective_iff_isUnit.mp hDinjective
  have hDdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hDunit
  have hconjmul : star normal * normal = 1 := by
    simpa [hnormal] using Complex.conj_mul' normal
  have hmulconj : normal * star normal = 1 := by
    rw [mul_comm, hconjmul]
  apply Matrix.inv_eq_right_inv
  simp [supportingAccretiveMatrix, D, Matrix.mul_nonsing_inv D hDdet,
    smul_smul]
  change (normal * star normal) • (1 : CMatrix n) = 1
  rw [hmulconj, one_smul]

/-- The supporting-half-plane hypothesis implies positivity of the Hermitian
real part of the rotated resolvent.  This is the finite-matrix kernel step in
the manuscript. -/
theorem rotatedResolvent_strictlyAccretive {n : ℕ}
    (A : CMatrix n) (normal ζ : ℂ) (hnormal : ‖normal‖ = 1)
    (hsupport : StrictSupportingHalfPlane A normal ζ) :
    MatrixStrictlyAccretive (normal • (shiftedMatrix A ζ)⁻¹) := by
  have hTpos := supportingAccretiveMatrix_strictlyAccretive A normal ζ hsupport
  have hTunit := hTpos.isUnit
  have hTdet :=
    (Matrix.isUnit_iff_isUnit_det (supportingAccretiveMatrix A normal ζ)).mp hTunit
  have hInvPos := hTpos.nonsing_inv hTdet
  rw [supportingAccretiveMatrix_nonsing_inv A normal ζ hnormal hTunit] at hInvPos
  exact hInvPos

/-- Positive definiteness in particular yields the positive-semidefinite
real-part statement used for operator-valued positive kernels. -/
theorem rotatedResolvent_accretive {n : ℕ}
    (A : CMatrix n) (normal ζ : ℂ) (hnormal : ‖normal‖ = 1)
    (hsupport : StrictSupportingHalfPlane A normal ζ) :
    MatrixAccretive (normal • (shiftedMatrix A ζ)⁻¹) :=
  (rotatedResolvent_strictlyAccretive A normal ζ hnormal hsupport).posSemidef

end CrouzeixFormalization
