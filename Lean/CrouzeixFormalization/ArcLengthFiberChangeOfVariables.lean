import CrouzeixFormalization.ConcreteFiberChangeOfVariables
import CrouzeixFormalization.ConcreteFixedDomainAssembly

/-!
# Arc-length-correct finite-Blaschke fiber change of variables

For a general boundary parametrization `zeta(t)`, normalized Haar measure on
the source circle corresponds to `dt / (2*pi)`, while the Cauchy boundary
measure contains `ds = rho(t) dt`, where `rho = ‖zeta'(t)‖`.  Thus the
physical angular derivative is `kappa_B / rho`, and the source Cauchy
integrand contains the factor `rho`.  This module keeps that factor explicit.

The unit-speed specialization is recovered by `rho = 1`; no unit-speed
assumption is silently made for conformal-circle parametrizations.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

namespace CrouzeixFormalization

universe u

section OperatorKernel

variable {q : ℕ} [NeZero q]
variable (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration c a ha

/-- Source Cauchy integrand including the speed `ds/dt`. -/
def arcLengthFiberSourceIntegrand
    (rho : Circle → ℝ) (D : FiberResolventData cover E)
    (z : Circle) : E →L[ℂ] E :=
  (rho z : ℂ) • fiberSourceIntegrand c a ha D z

/-- With physical derivative `kappa_B/rho`, the finite fiber kernel is the
reciprocal-`kappa_B` fiber sum of the arc-length source integrand. -/
theorem fiberKernel_eq_arcLengthReciprocalFiberSum
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (D : FiberResolventData cover E)
    (hkappa : ∀ z : Circle,
      D.kappa z = finiteBlaschkeWeight a (z : ℂ) / rho z)
    (alpha : Circle) :
    fiberKernel D alpha =
      finiteBlaschkeReciprocalFiberSum c a ha cover
        (arcLengthFiberSourceIntegrand c a ha rho D) alpha := by
  classical
  unfold fiberKernel finiteBlaschkeReciprocalFiberSum fiberWeight
  apply Finset.sum_congr rfl
  intro j hj
  set z := (finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j
  have hB : finiteBlaschkeWeight a (z : ℂ) ≠ 0 :=
    (finiteBlaschkeWeight_pos a ha z).ne'
  have hr : rho z ≠ 0 := (hrho z).ne'
  have hscalar :
      (D.kappa z)⁻¹ =
        (finiteBlaschkeWeight a (z : ℂ))⁻¹ * rho z := by
    rw [hkappa]
    field_simp
  simp only [arcLengthFiberSourceIntegrand, fiberSourceIntegrand]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rw [hscalar]
  push_cast
  simp only [smul_smul]
  congr 1
  ac_rfl

/-- Minimal source-side Cauchy moments with the indispensable arc-length
speed included in the integrand. -/
structure FiniteBlaschkeArcLengthSourceMomentData
    (rho : Circle → ℝ) (D : FiberResolventData cover E)
    (F : E →L[ℂ] E) (G : ℕ → (E →L[ℂ] E)) : Prop where
  integrableSource :
    Integrable (arcLengthFiberSourceIntegrand c a ha rho D) circleHaar
  positiveSourceMoment : ∀ m : ℕ,
    ∫ z : Circle,
      ((finiteBlaschkeCircleMap c a ha z : Circle) : ℂ) ^ m •
        arcLengthFiberSourceIntegrand c a ha rho D z
          ∂circleHaar = F ^ m
  negativeSourceMoment : ∀ m : ℕ, 1 ≤ m →
    ∫ z : Circle,
      circleConj (finiteBlaschkeCircleMap c a ha z) ^ m •
        arcLengthFiberSourceIntegrand c a ha rho D z
          ∂circleHaar = G m

/-- Concrete sheetwise coarea upgrades the arc-length source moments to the
complete operator fiber moment package. -/
theorem fiberChangeOfVariables_of_arcLengthSourceMoments
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (D : FiberResolventData cover E)
    (hkappa : ∀ z : Circle,
      D.kappa z = finiteBlaschkeWeight a (z : ℂ) / rho z)
    (F : E →L[ℂ] E) (G : ℕ → (E →L[ℂ] E))
    (M : FiniteBlaschkeArcLengthSourceMomentData c a ha rho D F G) :
    FiberChangeOfVariables D F G := by
  have hkernel : fiberKernel D =
      finiteBlaschkeReciprocalFiberSum c a ha cover
        (arcLengthFiberSourceIntegrand c a ha rho D) := by
    funext alpha
    exact fiberKernel_eq_arcLengthReciprocalFiberSum
      c a ha rho hrho D hkappa alpha
  constructor
  · rw [hkernel]
    exact (finiteBlaschkeMeasurableFiberEnumeration_sheetwiseAreaFormula
      (G := E →L[ℂ] E) c a ha _ M.integrableSource).1
  · intro m
    rw [hkernel]
    have hweighted := integrable_weightedFiberSum_and_integral_eq_source
      c a ha (arcLengthFiberSourceIntegrand c a ha rho D)
      M.integrableSource (fun alpha : Circle ↦ (alpha : ℂ) ^ m)
      (by fun_prop) 1 (by intro alpha; simp)
    exact hweighted.2.trans (M.positiveSourceMoment m)
  · intro m hm
    rw [hkernel]
    have hweighted := integrable_weightedFiberSum_and_integral_eq_source
      c a ha (arcLengthFiberSourceIntegrand c a ha rho D)
      M.integrableSource (fun alpha : Circle ↦ circleConj alpha ^ m)
      (by fun_prop) 1 (by intro alpha; simp [circleConj])
    exact hweighted.2.trans (M.negativeSourceMoment m hm)

end OperatorKernel

section MatrixKernel

variable {n q : ℕ} [NeZero q]
variable (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration c a ha

/-- Concrete matrix resolvent data with the physical angular derivative
`kappa_B/rho`. -/
noncomputable def finiteBlaschkeArcLengthMatrixResolventData
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z)) :
    FiberResolventData cover (CVector n) :=
  matrixFiberResolventData cover A spectralPoint normal
    (fun z ↦ finiteBlaschkeWeight a (z : ℂ) / rho z)
    (fun z ↦ div_pos (finiteBlaschkeWeight_pos a ha z) (hrho z))
    hsupport

/-- The literal matrix sum corresponding to the arc-length-correct kernel. -/
noncomputable def finiteBlaschkeArcLengthMatrixKernel
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) : CMatrix n :=
  let D := finiteBlaschkeArcLengthMatrixResolventData
    c a ha rho hrho A spectralPoint normal hsupport
  ∑ j : Fin q,
    (((fiberWeight D
        ((finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j) : ℝ) : ℂ) •
      ((normal
          ((finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j) : ℂ) •
        (shiftedMatrix A
          (spectralPoint
            ((finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j)))⁻¹))

theorem matrixOperator_finiteBlaschkeArcLengthMatrixKernel
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) :
    matrixOperator
      (finiteBlaschkeArcLengthMatrixKernel c a ha rho hrho A
        spectralPoint normal hsupport alpha) =
      fiberKernel
        (finiteBlaschkeArcLengthMatrixResolventData c a ha rho hrho A
          spectralPoint normal hsupport) alpha := by
  classical
  simp [finiteBlaschkeArcLengthMatrixKernel, fiberKernel,
    finiteBlaschkeArcLengthMatrixResolventData, matrixFiberResolventData,
    matrixOperator, smul_smul]

theorem finiteBlaschkeArcLengthMatrixKernel_positive_rePart
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) :
    (matrixRePart
      (finiteBlaschkeArcLengthMatrixKernel c a ha rho hrho A
        spectralPoint normal hsupport alpha)).PosSemidef := by
  let D := finiteBlaschkeArcLengthMatrixResolventData
    c a ha rho hrho A spectralPoint normal hsupport
  have hp : (fiberHermitianKernel D alpha).IsPositive :=
    fiberHermitianKernel_isPositive D alpha
  have hop : matrixOperator
      (finiteBlaschkeArcLengthMatrixKernel c a ha rho hrho A
        spectralPoint normal hsupport alpha) = fiberKernel D alpha :=
    matrixOperator_finiteBlaschkeArcLengthMatrixKernel
      c a ha rho hrho A spectralPoint normal hsupport alpha
  rw [fiberHermitianKernel, ← hop, operatorRePart_matrixOperator] at hp
  have hmatrix := (matrixOperator_isPositive_iff _).mp hp
  simpa [matrixRePart, accretiveRePart] using hmatrix

/-- Arc-length-correct literal matrix presentation for the SOS assembly. -/
noncomputable def finiteBlaschkeArcLengthMatrixFiberKernelPresentation
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z)) :
    MatrixFiberKernelPresentation
      (finiteBlaschkeArcLengthMatrixResolventData c a ha rho hrho A
        spectralPoint normal hsupport) where
  matrixKernel := finiteBlaschkeArcLengthMatrixKernel
    c a ha rho hrho A spectralPoint normal hsupport
  operator_eq := matrixOperator_finiteBlaschkeArcLengthMatrixKernel
    c a ha rho hrho A spectralPoint normal hsupport
  positive_rePart := finiteBlaschkeArcLengthMatrixKernel_positive_rePart
    c a ha rho hrho A spectralPoint normal hsupport

/-- Arc-length source moments construct the full concrete matrix fiber
change-of-variables datum. -/
theorem finiteBlaschkeArcLengthMatrixFiberChangeOfVariables
    (rho : Circle → ℝ) (hrho : ∀ z, 0 < rho z)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (F : CVector n →L[ℂ] CVector n)
    (G : ℕ → (CVector n →L[ℂ] CVector n))
    (M : FiniteBlaschkeArcLengthSourceMomentData c a ha rho
      (finiteBlaschkeArcLengthMatrixResolventData c a ha rho hrho A
        spectralPoint normal hsupport) F G) :
    FiberChangeOfVariables
      (finiteBlaschkeArcLengthMatrixResolventData c a ha rho hrho A
        spectralPoint normal hsupport) F G := by
  apply fiberChangeOfVariables_of_arcLengthSourceMoments
    c a ha rho hrho _ (fun z ↦ rfl) F G M

end MatrixKernel

end CrouzeixFormalization
