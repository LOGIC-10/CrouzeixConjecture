import CrouzeixFormalization.CayleyCircleMoments
import CrouzeixFormalization.ConcreteSOSAssembly
import Mathlib.Tactic

/-!
# Concrete Cayley and SOS inputs for the fixed-domain recurrence

This module removes two more interfaces from `matrix_norm_le_two_of_fixedDomainData`.
The Cayley family is the literal matrix resolvent
`alpha (alpha I - F)⁻¹`; its integrability and all of its circle moments are
proved in `CayleyCircleMoments`.  The pointwise SOS datum is constructed from
the literal matrix kernel and its positive Hermitian real part by
`matrixOperatorSOSData`.

The remaining inputs are exactly the boundary-fiber change of variables, the
commuting analytic companions, and their one uniform functional-calculus
bound.
-/

noncomputable section

open MeasureTheory
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace CrouzeixFormalization

universe u

variable {Z : Type u} {d n : ℕ}
variable {boundaryMap : Z → Circle}
variable {cover : FiniteFiberEnumeration boundaryMap d}

/-- A matrix presentation of the concrete fiber kernel.  This records only
the lossless matrix/operator identification; the kernel moments themselves
remain the theorem `FiberChangeOfVariables`. -/
structure MatrixFiberKernelPresentation
    (D : FiberResolventData cover (CVector n)) where
  matrixKernel : Circle → CMatrix n
  operator_eq : ∀ alpha : Circle,
    matrixOperator (matrixKernel alpha) = fiberKernel D alpha
  positive_rePart : ∀ alpha : Circle,
    (matrixRePart (matrixKernel alpha)).PosSemidef

/-- The spectral-radius hypothesis makes every boundary Cayley difference
nonsingular. -/
theorem cayleyDifference_det_isUnit_of_realSpectralRadius_lt_one
    (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1) (alpha : Circle) :
    IsUnit (cayleyDifference F alpha).det := by
  let x : CMatrix n := circleConj alpha • F
  have hx : Summable (fun k : ℕ => x ^ k) := by
    simpa only [x, smul_pow] using
      summable_cayleyGeometricSeries hn F hspec alpha
  let S : CMatrix n := ∑' k : ℕ, x ^ k
  have hone : IsUnit (1 - x) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨S, by simpa only [S] using hx.one_sub_mul_tsum_pow⟩
  have halpha : IsUnit
      (algebraMap ℂ (CMatrix n) (alpha : ℂ)) :=
    (Circle.coe_ne_zero alpha).isUnit.map (algebraMap ℂ (CMatrix n))
  have hfactor : cayleyDifference F alpha =
      algebraMap ℂ (CMatrix n) (alpha : ℂ) * (1 - x) := by
    have hscalar :
        algebraMap ℂ (CMatrix n) (alpha : ℂ) * x = F := by
      simp [x, Algebra.algebraMap_eq_smul_one]
      rw [smul_smul]
      rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
      simp
    calc
      cayleyDifference F alpha =
          algebraMap ℂ (CMatrix n) (alpha : ℂ) - F := rfl
      _ = algebraMap ℂ (CMatrix n) (alpha : ℂ) * 1 -
          algebraMap ℂ (CMatrix n) (alpha : ℂ) * x := by
            rw [mul_one, hscalar]
      _ = algebraMap ℂ (CMatrix n) (alpha : ℂ) * (1 - x) := by
            rw [mul_sub]
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  rw [hfactor]
  exact halpha.mul hone

/-- The literal matrix Cayley remainder presents the abstract fiber
remainder used by the recurrence assembly. -/
theorem matrix_cayley_remainder_operator_eq
    (F : CMatrix n) {D : FiberResolventData cover (CVector n)}
    (K : MatrixFiberKernelPresentation D) :
    (fun alpha : Circle =>
        matrixOperator (cayleyResolvent F alpha - K.matrixKernel alpha)) =
      cayleyFiberRemainder (cayleyResolventOperator F) D := by
  funext alpha
  have hmap :
      matrixOperator (cayleyResolvent F alpha - K.matrixKernel alpha) =
        matrixOperator (cayleyResolvent F alpha) -
          matrixOperator (K.matrixKernel alpha) := by
    simp [matrixOperator]
  rw [hmap, K.operator_eq]
  rfl

/-- The exact operator SOS certificate for the Cayley-minus-fiber
remainder, derived rather than assumed. -/
noncomputable def concreteCayleyFiberSOSData
    (F : CMatrix n) {D : FiberResolventData cover (CVector n)}
    (K : MatrixFiberKernelPresentation D)
    (hdet : ∀ alpha : Circle, IsUnit (cayleyDifference F alpha).det) :
    OperatorSOSData (matrixOperator F)
      (cayleyFiberRemainder (cayleyResolventOperator F) D) := by
  let R : Circle → CMatrix n :=
    fun alpha => cayleyResolvent F alpha - K.matrixKernel alpha
  have hPKR : ∀ alpha : Circle,
      cayleyResolvent F alpha = K.matrixKernel alpha + R alpha := by
    intro alpha
    simp [R]
  have d := matrixOperatorSOSData F K.matrixKernel R hdet hPKR
    K.positive_rePart
  have hrem : (fun alpha : Circle => matrixOperator (R alpha)) =
      cayleyFiberRemainder (cayleyResolventOperator F) D := by
    simpa [R] using matrix_cayley_remainder_operator_eq F K
  simpa [hrem] using d

/-- **Concrete fixed-domain recurrence conclusion.**  Once the actual fiber
kernel has its change-of-variables moments, the companions commute with
`F`, and one standard fixed-matrix analytic-calculus constant is available,
the sharp norm bound follows.  Cayley moments and the SOS inequality no
longer occur as hypotheses. -/
theorem matrix_norm_le_two_of_concreteFixedDomainData
    (hn : 0 < n) (F : CMatrix n)
    (hspec : realSpectralRadius F < 1)
    {D : FiberResolventData cover (CVector n)}
    {G : ℕ → (CVector n →L[ℂ] CVector n)}
    (M : FiberChangeOfVariables D (matrixOperator F) G)
    (K : MatrixFiberKernelPresentation D)
    (C : ℝ)
    (hcomm : ∀ m : ℕ, (G m).comp (matrixOperator F) =
      (matrixOperator F).comp (G m))
    (hcalculus : ∀ m : ℕ, 1 ≤ m →
      ‖((matrixOperator F) ^ m).comp (G m)‖ ≤ 3 * C) :
    ‖F‖ ≤ 2 := by
  have hdet : ∀ alpha : Circle,
      IsUnit (cayleyDifference F alpha).det := by
    intro alpha
    exact cayleyDifference_det_isUnit_of_realSpectralRadius_lt_one
      hn F hspec alpha
  exact matrix_norm_le_two_of_fixedDomainData hn F M
    (cayleyResolventOperator F)
    (concreteCayleyFiberSOSData F K hdet) C
    (integrable_cayleyResolventOperator hn F hspec)
    (integral_pow_smul_cayleyResolventOperator hn F hspec)
    (fun m hm =>
      integral_circleConj_pow_smul_cayleyResolventOperator hn F hspec
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))
    hcomm hcalculus

end CrouzeixFormalization
