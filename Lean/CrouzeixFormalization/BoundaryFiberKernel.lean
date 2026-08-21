import CrouzeixFormalization.AccretiveKernel
import CrouzeixFormalization.BoundaryKernelFoundations
import CrouzeixFormalization.FiniteBlaschke
import CrouzeixFormalization.RemainderFourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Finite-fiber boundary kernels

This module formalizes the algebra of manuscript equations (K-definition)
through (H-moments).  The global covering/change-of-variables theorem is
isolated in explicit interfaces.  Starting from an enumeration of each finite
fiber, positive angular weights, and rotated shifted resolvents, the kernel is
an actual finite sum.  Positivity, passage to the Hermitian real part,
normalization, and the symmetrized moment identities are then proved here.
-/

noncomputable section

open scoped ComplexConjugate ComplexOrder
open MeasureTheory

namespace CrouzeixFormalization

universe u v

/-! ## Boundary maps and finite fibers -/

/-- An enumeration of every fiber of a degree-`d` boundary map.  The three
fields state membership, absence of repetitions, and exhaustion separately;
no covering theorem is hidden in the definition. -/
structure FiniteFiberEnumeration {Z : Type u}
    (boundaryMap : Z → Circle) (d : ℕ) where
  sheet : Circle → Fin d → Z
  mapsTo : ∀ (α : Circle) (j : Fin d), boundaryMap (sheet α j) = α
  injective : ∀ α : Circle, Function.Injective (sheet α)
  exhaustive : ∀ (α : Circle) (z : Z), boundaryMap z = α →
    ∃ j : Fin d, sheet α j = z

/-- The boundary map of an admissible finite Blaschke product, with its
circle-valued codomain justified by the proved unimodularity theorem. -/
def finiteBlaschkeCircleMap {q : ℕ} (c : Circle) (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) : Circle → Circle :=
  fun z ↦ ⟨finiteBlaschke c a (z : ℂ), by
    exact mem_sphere_zero_iff_norm.mpr
      (norm_finiteBlaschke_circle c a ha z)⟩

@[simp] theorem coe_finiteBlaschkeCircleMap {q : ℕ} (c : Circle)
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) (z : Circle) :
    (finiteBlaschkeCircleMap c a ha z : ℂ) = finiteBlaschke c a (z : ℂ) :=
  rfl

/-! ## The finite resolvent sum -/

variable {Z : Type u} {d : ℕ}
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The adjoint as an explicitly typed continuous conjugate-linear map. -/
def operatorAdjointSemilinear :
    (E →L[ℂ] E) →SL[starRingEnd ℂ] (E →L[ℂ] E) :=
  (ContinuousLinearMap.adjoint :
    (E →L[ℂ] E) ≃ₗᵢ⋆[ℂ] (E →L[ℂ] E)).toLinearIsometry.toContinuousLinearMap

@[simp] theorem operatorAdjointSemilinear_apply (T : E →L[ℂ] E) :
    operatorAdjointSemilinear T = T.adjoint :=
  rfl

/-! The next two lemmas make the finite-matrix result from
`AccretiveKernel` available to the operator-valued kernel interface. -/

theorem matrixOperator_isPositive_iff {n : ℕ} (T : CMatrix n) :
    (matrixOperator T).IsPositive ↔ T.PosSemidef := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff]
  exact Matrix.isPositive_toEuclideanLin_iff

theorem operatorRePart_matrixOperator {n : ℕ} (T : CMatrix n) :
    operatorRePart (matrixOperator T) = matrixOperator (accretiveRePart T) := by
  rw [operatorRePart, accretiveRePart]
  rw [← matrixOperator_adjoint]
  simp [matrixOperator, matrixAdjoint]

/-- Pointwise data entering the finite-fiber kernel.  The intended
`shiftedResolvent z` is `(ζ(z) I - A)⁻¹`; `rotatedPositive` is precisely the
inverse-accretive conclusion already proved for matrices in
`AccretiveKernel`. -/
structure FiberResolventData {boundaryMap : Z → Circle}
    (cover : FiniteFiberEnumeration boundaryMap d) (E : Type v)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  normal : Z → Circle
  kappa : Z → ℝ
  kappa_pos : ∀ z : Z, 0 < kappa z
  shiftedResolvent : Z → (E →L[ℂ] E)
  rotatedPositive : ∀ z : Z,
    (operatorRePart ((normal z : ℂ) • shiftedResolvent z)).IsPositive

/-- Matrix specialization of the pointwise data.  Here the resolvent is not
an abstract input: it is literally the nonsingular inverse of `ζ I - A`.
The support-line hypothesis and `AccretiveKernel` prove the required
operator positivity. -/
noncomputable def matrixFiberResolventData {n : ℕ}
    {boundaryMap : Z → Circle}
    (cover : FiniteFiberEnumeration boundaryMap d)
    (A : CMatrix n) (spectralPoint : Z → ℂ) (normal : Z → Circle)
    (kappa : Z → ℝ) (hkappa : ∀ z : Z, 0 < kappa z)
    (hsupport : ∀ z : Z,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z)) :
    FiberResolventData cover (CVector n) where
  normal := normal
  kappa := kappa
  kappa_pos := hkappa
  shiftedResolvent := fun z ↦
    matrixOperator ((shiftedMatrix A (spectralPoint z))⁻¹)
  rotatedPositive := by
    intro z
    have hacc := rotatedResolvent_accretive A (normal z : ℂ)
      (spectralPoint z) (by simp) (hsupport z)
    have hop :
        (matrixOperator (accretiveRePart
          ((normal z : ℂ) • (shiftedMatrix A (spectralPoint z))⁻¹))).IsPositive :=
      (matrixOperator_isPositive_iff _).mpr hacc
    rw [← operatorRePart_matrixOperator] at hop
    simpa [matrixOperator] using hop

/-- The fully concrete finite-Blaschke/matrix pointwise kernel data.  Its
boundary map is the actual finite Blaschke product on `Circle`, its reciprocal
weights are the proved positive angular derivative
`finiteBlaschkeWeight`, and its operator entries are actual shifted matrix
inverses.  Only the global fiber enumeration and the supporting geometry of
the chosen boundary parametrization remain inputs. -/
noncomputable def finiteBlaschkeMatrixResolventData {n q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (cover : FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q)
    (A : CMatrix n) (spectralPoint : Circle → ℂ)
    (normal : Circle → Circle)
    (hsupport : ∀ z : Circle,
      StrictSupportingHalfPlane A (normal z : ℂ) (spectralPoint z)) :
    FiberResolventData cover (CVector n) :=
  matrixFiberResolventData cover A spectralPoint normal
    (fun z ↦ finiteBlaschkeWeight a (z : ℂ))
    (fun z ↦ finiteBlaschkeWeight_pos a ha z) hsupport

/-- The positive reciprocal angular weight `1/κ`. -/
def fiberWeight {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E) (z : Z) : ℝ :=
  (D.kappa z)⁻¹

theorem fiberWeight_pos {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E) (z : Z) :
    0 < fiberWeight D z :=
  inv_pos.mpr (D.kappa_pos z)

/-- `K_α(A)`, as the literal finite sum over the enumerated fiber. -/
def fiberKernel {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E) (α : Circle) : E →L[ℂ] E :=
  ∑ j : Fin d,
    ((fiberWeight D (cover.sheet α j) : ℝ) : ℂ) •
      ((D.normal (cover.sheet α j) : ℂ) •
        D.shiftedResolvent (cover.sheet α j))

/-- `H_α = Re K_α`. -/
def fiberHermitianKernel {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E) (α : Circle) : E →L[ℂ] E :=
  operatorRePart (fiberKernel D α)

@[simp] theorem operatorRePart_zero :
    operatorRePart (0 : E →L[ℂ] E) = 0 := by
  simp [operatorRePart]

theorem operatorRePart_add (S T : E →L[ℂ] E) :
    operatorRePart (S + T) = operatorRePart S + operatorRePart T := by
  simp [operatorRePart]
  module

theorem operatorRePart_real_smul (r : ℝ) (T : E →L[ℂ] E) :
    operatorRePart ((r : ℂ) • T) = (r : ℂ) • operatorRePart T := by
  ext y
  refine ext_inner_left ℂ fun x ↦ ?_
  simp only [operatorRePart, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, inner_smul_right, inner_add_right]
  rw [ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left,
    Complex.conj_ofReal]
  ring

theorem operatorRePart_sum {ι : Type*} (s : Finset ι)
    (T : ι → (E →L[ℂ] E)) :
    operatorRePart (∑ i ∈ s, T i) = ∑ i ∈ s, operatorRePart (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      simp [hi, operatorRePart_add, ih]

/-- The Hermitian kernel is the finite sum of the positive real parts of the
rotated resolvents with reciprocal angular weights. -/
theorem fiberHermitianKernel_eq_sum {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E) (α : Circle) :
    fiberHermitianKernel D α =
      ∑ j : Fin d,
        ((fiberWeight D (cover.sheet α j) : ℝ) : ℂ) •
          operatorRePart
            ((D.normal (cover.sheet α j) : ℂ) •
              D.shiftedResolvent (cover.sheet α j)) := by
  rw [fiberHermitianKernel, fiberKernel]
  change operatorRePart (∑ j ∈ Finset.univ,
      ((fiberWeight D (cover.sheet α j) : ℝ) : ℂ) •
        ((D.normal (cover.sheet α j) : ℂ) •
          D.shiftedResolvent (cover.sheet α j))) = _
  rw [operatorRePart_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact operatorRePart_real_smul _ _

/-- Positivity of every rotated resolvent is preserved by positive weights
and by the finite fiber sum. -/
theorem fiberHermitianKernel_isPositive {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E) (α : Circle) :
    (fiberHermitianKernel D α).IsPositive := by
  rw [fiberHermitianKernel_eq_sum]
  apply ContinuousLinearMap.isPositive_sum Finset.univ
  intro j hj
  exact (D.rotatedPositive (cover.sheet α j)).smul_of_nonneg
    (RCLike.ofReal_nonneg.mpr (fiberWeight_pos D (cover.sheet α j)).le)

/-! ## Explicit change-of-variables outputs and kernel moments -/

/-- The precise analytic output of the sheetwise boundary
change-of-variables and Cauchy formulas.  Integrability, positive moments,
and negative moments are separate fields.  The finite-fiber kernel itself is
the concrete sum `fiberKernel`; none of its algebra is assumed here. -/
structure FiberChangeOfVariables {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    (D : FiberResolventData cover E)
    (F : E →L[ℂ] E) (G : ℕ → (E →L[ℂ] E)) : Prop where
  integrableKernel : Integrable (fiberKernel D) circleHaar
  positiveMoment : ∀ m : ℕ,
    ∫ α : Circle, ((α : ℂ) ^ m) • fiberKernel D α ∂circleHaar = F ^ m
  negativeMoment : ∀ m : ℕ, 1 ≤ m →
    ∫ α : Circle, circleConj α ^ m • fiberKernel D α ∂circleHaar = G m

namespace FiberChangeOfVariables

variable {boundaryMap : Z → Circle}
variable {cover : FiniteFiberEnumeration boundaryMap d}
variable {D : FiberResolventData cover E}
variable {F : E →L[ℂ] E} {G : ℕ → (E →L[ℂ] E)}

/-- The adjoint, viewed as a continuous semilinear isometry, commutes with
Bochner integration. -/
theorem integral_adjoint
    {T : Circle → (E →L[ℂ] E)} (hT : Integrable T circleHaar) :
    ∫ α : Circle, (T α).adjoint ∂circleHaar =
      (∫ α : Circle, T α ∂circleHaar).adjoint := by
  exact ContinuousLinearMap.integral_comp_commSL
    (σ := starRingEnd ℂ)
    (fun (r : ℝ) (z : ℂ) ↦ by
      change star ((r : ℂ) * z) = (r : ℂ) * star z
      simp) (operatorAdjointSemilinear (E := E)) hT

/-- Integrability of `K` implies integrability of its Hermitian real part. -/
theorem integrableHermitianKernel
    (M : FiberChangeOfVariables D F G) :
    Integrable (fiberHermitianKernel D) circleHaar := by
  have hadj : Integrable (fun α : Circle ↦ (fiberKernel D α).adjoint)
      circleHaar :=
    (operatorAdjointSemilinear (E := E)).integrable_comp M.integrableKernel
  have hbase : Integrable (fun α : Circle ↦ fiberKernel D α)
      circleHaar :=
    M.integrableKernel
  have hsum : Integrable (fun α : Circle ↦
      fiberKernel D α + (fiberKernel D α).adjoint) circleHaar :=
    Integrable.add
      (f := fun α : Circle ↦ fiberKernel D α)
      (g := fun α : Circle ↦ (fiberKernel D α).adjoint)
      hbase hadj
  simpa only [fiberHermitianKernel, operatorRePart, Pi.smul_apply] using
    (Integrable.smul ((2 : ℂ)⁻¹) hsum)

/-- The zeroth positive moment says directly that the finite-fiber kernel
has integral equal to the identity. -/
theorem integral_fiberKernel_eq_id
    (M : FiberChangeOfVariables D F G) :
    ∫ α : Circle, fiberKernel D α ∂circleHaar =
      ContinuousLinearMap.id ℂ E := by
  have hzero := M.positiveMoment 0
  simpa only [pow_zero, one_smul] using hzero

/-- Normalization of the positive Hermitian kernel. -/
theorem integral_fiberHermitianKernel_eq_id
    (M : FiberChangeOfVariables D F G) :
    ∫ α : Circle, fiberHermitianKernel D α ∂circleHaar =
      ContinuousLinearMap.id ℂ E := by
  have hadj : Integrable (fun α : Circle ↦ (fiberKernel D α).adjoint)
      circleHaar :=
    (operatorAdjointSemilinear (E := E)).integrable_comp M.integrableKernel
  calc
    ∫ α : Circle, fiberHermitianKernel D α ∂circleHaar =
        (2 : ℂ)⁻¹ •
          ((∫ α : Circle, fiberKernel D α ∂circleHaar) +
            ∫ α : Circle, (fiberKernel D α).adjoint ∂circleHaar) := by
          simp only [fiberHermitianKernel, operatorRePart, integral_smul,
            integral_add M.integrableKernel hadj]
    _ = (2 : ℂ)⁻¹ •
          (ContinuousLinearMap.id ℂ E +
            (ContinuousLinearMap.id ℂ E).adjoint) := by
          rw [integral_adjoint M.integrableKernel, M.integral_fiberKernel_eq_id]
    _ = ContinuousLinearMap.id ℂ E := by simp; module

/-- Positive circle moments of `H = Re K` are the symmetrized positive and
negative moments of `K`. -/
theorem hermitianKernel_moment
    (M : FiberChangeOfVariables D F G) (m : ℕ) (hm : 1 ≤ m) :
    ∫ α : Circle, ((α : ℂ) ^ m) • fiberHermitianKernel D α ∂circleHaar =
      (2 : ℂ)⁻¹ • (F ^ m + (G m).adjoint) := by
  have hpos : Integrable
      (fun α : Circle ↦ ((α : ℂ) ^ m) • fiberKernel D α) circleHaar :=
    integrable_circle_pow_smul_operator M.integrableKernel m
  have hneg : Integrable
      (fun α : Circle ↦ circleConj α ^ m • fiberKernel D α) circleHaar :=
    integrable_circleConj_pow_smul_operator M.integrableKernel m
  have hnegAdj : Integrable
      (fun α : Circle ↦
        (circleConj α ^ m • fiberKernel D α).adjoint) circleHaar :=
    (operatorAdjointSemilinear (E := E)).integrable_comp hneg
  have hpoint : (fun α : Circle ↦
      ((α : ℂ) ^ m) • (fiberKernel D α).adjoint) =
      fun α : Circle ↦
        (circleConj α ^ m • fiberKernel D α).adjoint := by
    funext α
    rw [map_smulₛₗ]
    simp [circleConj_eq_conj]
  have hadjMoment :
      ∫ α : Circle, ((α : ℂ) ^ m) • (fiberKernel D α).adjoint
          ∂circleHaar = (G m).adjoint := by
    rw [hpoint, integral_adjoint hneg, M.negativeMoment m hm]
  have hposAdj : Integrable
      (fun α : Circle ↦ ((α : ℂ) ^ m) •
        (fiberKernel D α).adjoint) circleHaar := by
    rw [hpoint]
    exact hnegAdj
  have hweightedH : Integrable
      (fun α : Circle ↦ ((α : ℂ) ^ m) • fiberHermitianKernel D α)
      circleHaar := by
    have hmeas : AEStronglyMeasurable (fun α : Circle ↦ (α : ℂ) ^ m)
        circleHaar :=
      (by fun_prop : Continuous (fun α : Circle ↦ (α : ℂ) ^ m)).aestronglyMeasurable
    have hbound : ∀ᵐ α : Circle ∂circleHaar, ‖(α : ℂ) ^ m‖ ≤ 1 := by
      apply ae_of_all
      intro α
      simp
    simpa only [Pi.smul_apply] using
      (M.integrableHermitianKernel.bdd_smul 1 hmeas hbound)
  calc
    ∫ α : Circle, ((α : ℂ) ^ m) • fiberHermitianKernel D α ∂circleHaar =
        ∫ α : Circle, (2 : ℂ)⁻¹ •
          (((α : ℂ) ^ m) • fiberKernel D α +
            ((α : ℂ) ^ m) • (fiberKernel D α).adjoint) ∂circleHaar := by
          apply integral_congr_ae
          exact ae_of_all _ fun α ↦ by
            simp only [fiberHermitianKernel, operatorRePart, smul_add]
            module
    _ = (2 : ℂ)⁻¹ •
          ((∫ α : Circle, ((α : ℂ) ^ m) • fiberKernel D α ∂circleHaar) +
            ∫ α : Circle, ((α : ℂ) ^ m) •
              (fiberKernel D α).adjoint ∂circleHaar) := by
          rw [integral_smul]
          rw [integral_add hpos hposAdj]
    _ = (2 : ℂ)⁻¹ • (F ^ m + (G m).adjoint) := by
          rw [M.positiveMoment m, hadjMoment]

/-! ## Connection to the abstract positive-kernel interface -/

/-- The concrete finite-fiber Hermitian kernel, equipped with the
normalization and positivity proved above. -/
def normalizedFiberKernel
    (M : FiberChangeOfVariables D F G) :
    NormalizedPositiveKernel (E := E) circleHaar where
  kernel := fiberHermitianKernel D
  integrable_kernel := M.integrableHermitianKernel
  positive_ae := ae_of_all circleHaar (fiberHermitianKernel_isPositive D)
  integral_kernel := M.integral_fiberHermitianKernel_eq_id

/-- Every nonzero finite-fiber moment is exactly the conjugate-companion
moment used by the abstract norm estimate. -/
theorem conjugateCompanionMoment
    (M : FiberChangeOfVariables D F G) (m : ℕ) (hm : 1 ≤ m) :
    ConjugateCompanionMoment (M.normalizedFiberKernel)
      (fun α : Circle ↦ (α : ℂ) ^ m) (F ^ m) (G m) := by
  constructor
  simpa only [NormalizedPositiveKernel.moment, normalizedFiberKernel,
    symmetrizedCompanion] using M.hermitianKernel_moment m hm

/-- The standard positive-kernel estimate applied to the concrete
finite-fiber kernel. -/
theorem power_companion_norm_le_two [FiniteDimensional ℂ E]
    (M : FiberChangeOfVariables D F G) (m : ℕ) (hm : 1 ≤ m) :
    ‖F ^ m + (G m).adjoint‖ ≤ 2 := by
  apply symmetrized_companion_bound M.normalizedFiberKernel
  · exact (by fun_prop : Continuous (fun α : Circle ↦ (α : ℂ) ^ m)).aestronglyMeasurable
  · apply ae_of_all
    intro α
    simp
  · exact M.conjugateCompanionMoment m hm

end FiberChangeOfVariables

end CrouzeixFormalization
