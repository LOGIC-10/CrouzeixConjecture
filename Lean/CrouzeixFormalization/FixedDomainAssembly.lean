import CrouzeixFormalization.BoundaryFiberKernel
import CrouzeixFormalization.RecurrenceAssembly
import CrouzeixFormalization.SingularPairExistence
import Mathlib.Tactic

/-!
# Fixed-domain assembly of the Luo recurrence route

This module connects the literal finite-fiber kernel to the recurrence
theorem.  It makes the remaining analytic obligations especially explicit:
the two circle moments of the Cayley family, the pointwise SOS certificate,
commutation of the companions, and one uniform functional-calculus estimate.

No beta inequality or recurrence is assumed here.  The positive and negative
Fourier coefficients of the remainder are derived by subtracting the proved
fiber-kernel moments from the Cayley moments, and the uniform beta bound is
derived from the displayed operator-norm estimate.
-/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace CrouzeixFormalization

universe u v

variable {Z : Type u} {d : ℕ}
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
variable {boundaryMap : Z → Circle}
variable {cover : FiniteFiberEnumeration boundaryMap d}

/-- The exact remainder `R_α = P_α - K_α` used in the manuscript. -/
def cayleyFiberRemainder
    (P : Circle → (E →L[ℂ] E)) (D : FiberResolventData cover E) :
    Circle → (E →L[ℂ] E) :=
  fun α ↦ P α - fiberKernel D α

/-- Integrability is preserved when the finite-fiber kernel is subtracted
from the Cayley family. -/
theorem integrable_cayleyFiberRemainder
    {P : Circle → (E →L[ℂ] E)} {D : FiberResolventData cover E}
    {F : E →L[ℂ] E} {G : ℕ → (E →L[ℂ] E)}
    (M : FiberChangeOfVariables D F G)
    (hP : Integrable P circleHaar) :
    Integrable (cayleyFiberRemainder P D) circleHaar := by
  exact hP.sub M.integrableKernel

/-- Equality of the positive moments of `P` and `K` kills every nonnegative
Fourier coefficient of `R = P-K`. -/
theorem cayleyFiberRemainder_positiveMoment
    {P : Circle → (E →L[ℂ] E)} {D : FiberResolventData cover E}
    {F : E →L[ℂ] E} {G : ℕ → (E →L[ℂ] E)}
    (M : FiberChangeOfVariables D F G)
    (hP : Integrable P circleHaar)
    (hPmoment : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • P α ∂circleHaar = F ^ m)
    (m : ℕ) :
    ∫ α : Circle, ((α : ℂ) ^ m) • cayleyFiberRemainder P D α
        ∂circleHaar = 0 := by
  have hPi := integrable_circle_pow_smul_operator hP m
  have hKi := integrable_circle_pow_smul_operator M.integrableKernel m
  simp_rw [cayleyFiberRemainder, smul_sub]
  rw [integral_sub hPi hKi, hPmoment m, M.positiveMoment m, sub_self]

/-- The vanishing negative moments of `P`, together with the already proved
negative moments of `K`, give the exact companion coefficient `-G_m`. -/
theorem cayleyFiberRemainder_negativeMoment
    {P : Circle → (E →L[ℂ] E)} {D : FiberResolventData cover E}
    {F : E →L[ℂ] E} {G : ℕ → (E →L[ℂ] E)}
    (M : FiberChangeOfVariables D F G)
    (hP : Integrable P circleHaar)
    (hPmoment : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • P α ∂circleHaar = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ α : Circle,
        circleConj α ^ m • cayleyFiberRemainder P D α ∂circleHaar =
      -G m := by
  have hPi := integrable_circleConj_pow_smul_operator hP m
  have hKi := integrable_circleConj_pow_smul_operator M.integrableKernel m
  simp_rw [cayleyFiberRemainder, smul_sub]
  rw [integral_sub hPi hKi, hPmoment m hm, M.negativeMoment m hm, zero_sub]

/-- A uniform bound for the concrete products `F^m G_m` implies the uniform
bound on the real beta sequence used in the recurrence contradiction. -/
theorem abs_remainderBeta_le_of_comp_norm
    {F : E →L[ℂ] E} (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E)) (m : ℕ) {C : ℝ}
    (hC : ‖(F ^ m).comp (G m)‖ ≤ C) :
    |remainderBeta F s G m| ≤ C := by
  calc
    |remainderBeta F s G m| =
        |(remainderMoment F s G m).re| := rfl
    _ ≤ ‖remainderMoment F s G m‖ := Complex.abs_re_le_norm _
    _ ≤ ‖s.x‖ * ‖(F ^ m) (G m s.x)‖ :=
      norm_inner_le_norm s.x ((F ^ m) (G m s.x))
    _ = ‖((F ^ m).comp (G m)) s.x‖ := by
      simp [s.norm_x]
    _ ≤ ‖(F ^ m).comp (G m)‖ * ‖s.x‖ :=
      ((F ^ m).comp (G m)).le_opNorm s.x
    _ = ‖(F ^ m).comp (G m)‖ := by rw [s.norm_x, mul_one]
    _ ≤ C := hC

/-- Complete fixed-domain conclusion from the concrete finite-fiber moment
data.  In particular, the conclusion is the matrix operator norm bound, not
merely a bound on an abstract recurrence parameter. -/
theorem matrix_norm_le_two_of_fixedDomainData
    {n : ℕ} (hn : 0 < n) (F : CMatrix n)
    {D : FiberResolventData cover (CVector n)}
    {G : ℕ → (CVector n →L[ℂ] CVector n)}
    (M : FiberChangeOfVariables D (matrixOperator F) G)
    (P : Circle → (CVector n →L[ℂ] CVector n))
    (dSOS : OperatorSOSData (matrixOperator F)
      (cayleyFiberRemainder P D))
    (C : ℝ)
    (hP : Integrable P circleHaar)
    (hPpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • P α ∂circleHaar =
        (matrixOperator F) ^ m)
    (hPnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • P α ∂circleHaar = 0)
    (hcomm : ∀ m : ℕ, (G m).comp (matrixOperator F) =
      (matrixOperator F).comp (G m))
    (hcalculus : ∀ m : ℕ, 1 ≤ m →
      ‖((matrixOperator F) ^ m).comp (G m)‖ ≤ 3 * C) :
    ‖F‖ ≤ 2 := by
  by_cases hzero : ‖F‖ = 0
  · rw [hzero]
    norm_num
  have hF : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg F) (Ne.symm hzero)
  obtain ⟨s, hs⟩ := exists_matrixOperator_topSingularPairData hn F hF
  have hR : Integrable (cayleyFiberRemainder P D) circleHaar :=
    integrable_cayleyFiberRemainder M hP
  have hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • cayleyFiberRemainder P D α
          ∂circleHaar = 0 :=
    cayleyFiberRemainder_positiveMoment M hP hPpositive
  have hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle,
          circleConj α ^ m • cayleyFiberRemainder P D α ∂circleHaar =
        -G m :=
    cayleyFiberRemainder_negativeMoment M hP hPnegative
  have hw : AEStronglyMeasurable (fun α : Circle ↦ (α : ℂ)) circleHaar :=
    (by fun_prop : Continuous (fun α : Circle ↦ (α : ℂ))).aestronglyMeasurable
  have hw_le : ∀ᵐ α : Circle ∂circleHaar, ‖(α : ℂ)‖ ≤ 1 := by
    exact ae_of_all _ fun α ↦ by simp
  have hcomp : ConjugateCompanionMoment M.normalizedFiberKernel
      (fun α : Circle ↦ (α : ℂ)) (matrixOperator F) (G 1) := by
    simpa using M.conjugateCompanionMoment 1 (by omega)
  have huniform : ∀ m : ℕ, 1 ≤ m →
      |remainderBeta (matrixOperator F) s G m| ≤ 3 * C := by
    intro m hm
    exact abs_remainderBeta_le_of_comp_norm s G m (hcalculus m hm)
  have hsbound := assembled_lam_le_two M.normalizedFiberKernel
    (fun α : Circle ↦ (α : ℂ)) (matrixOperator F) s
    (cayleyFiberRemainder P D) G dSOS C hw hw_le hcomp hR
    hpositive hnegative hcomm huniform
  rw [hs] at hsbound
  exact hsbound

end CrouzeixFormalization
