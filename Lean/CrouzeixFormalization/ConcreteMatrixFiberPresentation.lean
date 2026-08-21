import CrouzeixFormalization.ConcreteFixedDomainAssembly
import CrouzeixFormalization.ConcreteFiberChangeOfVariables

/-!
# Literal matrix presentation of the finite Blaschke fiber kernel

The recurrence assembly consumes both an operator-valued fiber kernel and a
matrix whose Hermitian real part occurs in the pointwise SOS identity.  For
the concrete finite-Blaschke resolvent data these are the same finite sum.
This module proves that identification and derives matrix positivity from the
already proved operator positivity.
-/

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace CrouzeixFormalization

variable {n q : ℕ} [NeZero q]

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration

/-- The literal matrix finite-fiber resolvent sum. -/
noncomputable def finiteBlaschkeMatrixKernel
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) : CMatrix n :=
  let D := finiteBlaschkeMatrixResolventData c a ha (cover c a ha)
    A spectralPoint normal hsupport
  ∑ j : Fin q,
    (((fiberWeight D ((cover c a ha).sheet alpha j) : ℝ) : ℂ) •
      ((normal ((cover c a ha).sheet alpha j) : ℂ) •
        (shiftedMatrix A
          (spectralPoint ((cover c a ha).sheet alpha j)))⁻¹))

/-- Applying the literal matrix sum gives exactly the operator fiber kernel. -/
theorem matrixOperator_finiteBlaschkeMatrixKernel
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) :
    matrixOperator
        (finiteBlaschkeMatrixKernel c a ha A spectralPoint normal
          hsupport alpha) =
      fiberKernel
        (finiteBlaschkeMatrixResolventData c a ha (cover c a ha)
          A spectralPoint normal hsupport) alpha := by
  classical
  simp [finiteBlaschkeMatrixKernel, fiberKernel,
    finiteBlaschkeMatrixResolventData, matrixFiberResolventData,
    matrixOperator, smul_smul]

/-- Positivity of the Hermitian real part of the literal matrix kernel. -/
theorem finiteBlaschkeMatrixKernel_positive_rePart
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) :
    (matrixRePart
      (finiteBlaschkeMatrixKernel c a ha A spectralPoint normal
        hsupport alpha)).PosSemidef := by
  let D := finiteBlaschkeMatrixResolventData c a ha (cover c a ha)
    A spectralPoint normal hsupport
  have hp : (fiberHermitianKernel D alpha).IsPositive :=
    fiberHermitianKernel_isPositive D alpha
  have hop : matrixOperator
      (finiteBlaschkeMatrixKernel c a ha A spectralPoint normal
        hsupport alpha) = fiberKernel D alpha := by
    exact matrixOperator_finiteBlaschkeMatrixKernel
      c a ha A spectralPoint normal hsupport alpha
  rw [fiberHermitianKernel, ← hop, operatorRePart_matrixOperator] at hp
  have hmatrix : (accretiveRePart
      (finiteBlaschkeMatrixKernel c a ha A spectralPoint normal
        hsupport alpha)).PosSemidef :=
    (matrixOperator_isPositive_iff _).mp hp
  simpa [matrixRePart, accretiveRePart] using hmatrix

/-- The concrete matrix fiber kernel supplies the lossless presentation
needed by the SOS/recurrence assembly. -/
noncomputable def finiteBlaschkeMatrixFiberKernelPresentation
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z)) :
    MatrixFiberKernelPresentation
      (finiteBlaschkeMatrixResolventData c a ha (cover c a ha)
        A spectralPoint normal hsupport) where
  matrixKernel := finiteBlaschkeMatrixKernel
    c a ha A spectralPoint normal hsupport
  operator_eq := matrixOperator_finiteBlaschkeMatrixKernel
    c a ha A spectralPoint normal hsupport
  positive_rePart := finiteBlaschkeMatrixKernel_positive_rePart
    c a ha A spectralPoint normal hsupport

end CrouzeixFormalization
