import CrouzeixFormalization.MeasurableBlaschkeSheets
import CrouzeixFormalization.BoundaryFiberKernel

/-!
# Concrete finite-Blaschke fiber change of variables

This file instantiates the abstract finite-fiber kernel interface with the
explicit measurable angular sheets.  The resulting change-of-variables
theorems are consequences of the proved sheetwise area formula rather than
additional analytic hypotheses.
-/

noncomputable section

open scoped ComplexConjugate
open MeasureTheory

namespace CrouzeixFormalization

universe u

section KernelIdentification

variable {q : ℕ} [NeZero q]
variable (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration c a ha

/-- The source-side operator integrand whose reciprocal-Jacobian fiber sum
is the finite boundary kernel. -/
def fiberSourceIntegrand (D : FiberResolventData cover E)
    (z : Circle) : E →L[ℂ] E :=
  (D.normal z : ℂ) • D.shiftedResolvent z

/-- When the pointwise kernel weight is the finite-Blaschke angular
derivative, the literal kernel sum is exactly the reciprocal-Jacobian fiber
sum of the source integrand. -/
theorem fiberKernel_eq_finiteBlaschkeReciprocalFiberSum
    (D : FiberResolventData cover E)
    (hkappa : ∀ z : Circle,
      D.kappa z = finiteBlaschkeWeight a (z : ℂ))
    (alpha : Circle) :
    fiberKernel D alpha =
      finiteBlaschkeReciprocalFiberSum c a ha cover
        (fiberSourceIntegrand c a ha D) alpha := by
  classical
  unfold fiberKernel finiteBlaschkeReciprocalFiberSum fiberWeight
  apply Finset.sum_congr rfl
  intro j hj
  rw [hkappa]
  simp only [fiberSourceIntegrand]
  exact (RCLike.real_smul_eq_coe_smul
    (K := ℂ) _ _).symm

end KernelIdentification

section WeightedCoarea

variable {q : ℕ} [NeZero q]
variable (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
variable {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration c a ha

/-- Pulling a target weight through the boundary map commutes pointwise with
the reciprocal-Jacobian fiber sum. -/
theorem finiteBlaschkeReciprocalFiberSum_targetWeight_comp
    (w : Circle → ℂ) (g : Circle → G) (alpha : Circle) :
    finiteBlaschkeReciprocalFiberSum c a ha cover
        (fun z ↦ w (finiteBlaschkeCircleMap c a ha z) • g z) alpha =
      w alpha • finiteBlaschkeReciprocalFiberSum c a ha cover g alpha := by
  classical
  unfold finiteBlaschkeReciprocalFiberSum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (finiteBlaschkeWeight a
      ((finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j : ℂ))⁻¹ •
        (w (finiteBlaschkeCircleMap c a ha
          ((finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j)) •
          g ((finiteBlaschkeMeasurableFiberEnumeration c a ha).sheet alpha j)) = _
  rw [(finiteBlaschkeMeasurableFiberEnumeration c a ha).mapsTo alpha j]
  module

/-- The arbitrary-function sheetwise area formula with a bounded measurable
target weight pulled back along the concrete Blaschke boundary map.  The
conclusion includes the integrability of the weighted fiber sum. -/
theorem integrable_weightedFiberSum_and_integral_eq_source
    (g : Circle → G) (hg : Integrable g circleHaar)
    (w : Circle → ℂ) (hw : Measurable w)
    (C : ℝ) (hwC : ∀ alpha : Circle, ‖w alpha‖ ≤ C) :
    Integrable (fun alpha ↦
      w alpha • finiteBlaschkeReciprocalFiberSum c a ha cover g alpha)
        circleHaar ∧
      ∫ alpha : Circle,
          w alpha • finiteBlaschkeReciprocalFiberSum c a ha cover g alpha
            ∂circleHaar =
        ∫ z : Circle,
          w (finiteBlaschkeCircleMap c a ha z) • g z ∂circleHaar := by
  let source : Circle → G :=
    fun z ↦ w (finiteBlaschkeCircleMap c a ha z) • g z
  have hwcomp : AEStronglyMeasurable
      (fun z : Circle ↦ w (finiteBlaschkeCircleMap c a ha z)) circleHaar :=
    (hw.comp
      (continuous_finiteBlaschkeCircleMap c a ha).measurable).aestronglyMeasurable
  have hsource : Integrable source circleHaar := by
    have h := hg.bdd_smul C hwcomp
      (Filter.Eventually.of_forall fun z ↦
        hwC (finiteBlaschkeCircleMap c a ha z))
    simpa only [Pi.smul_apply] using h
  have harea :=
    finiteBlaschkeMeasurableFiberEnumeration_sheetwiseAreaFormula
      (G := G) c a ha source hsource
  have hpoint (alpha : Circle) :
      finiteBlaschkeReciprocalFiberSum c a ha cover source alpha =
        w alpha • finiteBlaschkeReciprocalFiberSum c a ha cover g alpha := by
    exact finiteBlaschkeReciprocalFiberSum_targetWeight_comp
      c a ha w g alpha
  constructor
  · exact harea.1.congr (Filter.Eventually.of_forall hpoint)
  · calc
      ∫ alpha : Circle,
          w alpha • finiteBlaschkeReciprocalFiberSum c a ha cover g alpha
            ∂circleHaar =
        ∫ alpha : Circle,
          finiteBlaschkeReciprocalFiberSum c a ha cover source alpha
            ∂circleHaar := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun alpha ↦ (hpoint alpha).symm
      _ = ∫ z : Circle, source z ∂circleHaar := harea.2
      _ = ∫ z : Circle,
          w (finiteBlaschkeCircleMap c a ha z) • g z ∂circleHaar := rfl

end WeightedCoarea

section SourceMoments

variable {q : ℕ} [NeZero q]
variable (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration c a ha

/-- Minimal source-side Cauchy data.  The only moment assumptions are the
actual positive- and negative-frequency integrals on the source circle;
fiber integrability and all fiber moments are derived by concrete coarea. -/
structure FiniteBlaschkeSourceCauchyMomentData
    (D : FiberResolventData cover E)
    (F : E →L[ℂ] E) (G : ℕ → (E →L[ℂ] E)) : Prop where
  integrableSource :
    Integrable (fiberSourceIntegrand c a ha D) circleHaar
  positiveSourceMoment : ∀ m : ℕ,
    ∫ z : Circle,
      ((finiteBlaschkeCircleMap c a ha z : Circle) : ℂ) ^ m •
        fiberSourceIntegrand c a ha D z ∂circleHaar = F ^ m
  negativeSourceMoment : ∀ m : ℕ, 1 ≤ m →
    ∫ z : Circle,
      circleConj (finiteBlaschkeCircleMap c a ha z) ^ m •
        fiberSourceIntegrand c a ha D z ∂circleHaar = G m

/-- Concrete coarea promotes the minimal source-side Cauchy data to the
previous `FiberChangeOfVariables` interface. -/
theorem fiberChangeOfVariables_of_sourceCauchyMoments
    (D : FiberResolventData cover E)
    (hkappa : ∀ z : Circle,
      D.kappa z = finiteBlaschkeWeight a (z : ℂ))
    (F : E →L[ℂ] E) (G : ℕ → (E →L[ℂ] E))
    (M : FiniteBlaschkeSourceCauchyMomentData c a ha D F G) :
    FiberChangeOfVariables D F G := by
  have hkernel : fiberKernel D =
      finiteBlaschkeReciprocalFiberSum c a ha cover
        (fiberSourceIntegrand c a ha D) := by
    funext alpha
    exact fiberKernel_eq_finiteBlaschkeReciprocalFiberSum
      c a ha D hkappa alpha
  constructor
  · rw [hkernel]
    exact (finiteBlaschkeMeasurableFiberEnumeration_sheetwiseAreaFormula
      (G := E →L[ℂ] E) c a ha _ M.integrableSource).1
  · intro m
    rw [hkernel]
    have hweighted := integrable_weightedFiberSum_and_integral_eq_source
      c a ha (fiberSourceIntegrand c a ha D) M.integrableSource
      (fun alpha : Circle ↦ (alpha : ℂ) ^ m)
      (by fun_prop) 1 (by intro alpha; simp)
    exact hweighted.2.trans (M.positiveSourceMoment m)
  · intro m hm
    rw [hkernel]
    have hweighted := integrable_weightedFiberSum_and_integral_eq_source
      c a ha (fiberSourceIntegrand c a ha D) M.integrableSource
      (fun alpha : Circle ↦ circleConj alpha ^ m)
      (by fun_prop) 1 (by intro alpha; simp [circleConj])
    exact hweighted.2.trans (M.negativeSourceMoment m hm)

end SourceMoments

section MatrixSpecialization

variable {n q : ℕ} [NeZero q]
variable (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)

local notation "cover" => finiteBlaschkeMeasurableFiberEnumeration c a ha

/-- For the concrete matrix resolvent data, the kernel/source-fiber-sum
identification has no remaining weight hypothesis. -/
theorem fiberKernel_finiteBlaschkeMatrixResolventData_eq
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (alpha : Circle) :
    fiberKernel
        (finiteBlaschkeMatrixResolventData c a ha cover
          A spectralPoint normal hsupport) alpha =
      finiteBlaschkeReciprocalFiberSum c a ha cover
        (fiberSourceIntegrand c a ha
          (finiteBlaschkeMatrixResolventData c a ha cover
            A spectralPoint normal hsupport)) alpha := by
  apply fiberKernel_eq_finiteBlaschkeReciprocalFiberSum
  intro z
  rfl

/-- Matrix specialization: genuine shifted matrix inverses and supporting
half-plane geometry, together with source Cauchy moments, construct the full
fiber change-of-variables package. -/
theorem finiteBlaschkeMatrixFiberChangeOfVariables
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z))
    (F : CVector n →L[ℂ] CVector n)
    (G : ℕ → (CVector n →L[ℂ] CVector n))
    (M : FiniteBlaschkeSourceCauchyMomentData c a ha
      (finiteBlaschkeMatrixResolventData c a ha cover
        A spectralPoint normal hsupport) F G) :
    FiberChangeOfVariables
      (finiteBlaschkeMatrixResolventData c a ha cover
        A spectralPoint normal hsupport) F G := by
  apply fiberChangeOfVariables_of_sourceCauchyMoments c a ha
  · intro z
    rfl
  · exact M

end MatrixSpecialization

end CrouzeixFormalization
