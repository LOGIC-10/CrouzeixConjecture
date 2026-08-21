import CrouzeixFormalization.SOSAlgebra
import CrouzeixFormalization.BoundaryKernelFoundations
import CrouzeixFormalization.CircleFourier
import CrouzeixFormalization.Telescoping
import CrouzeixFormalization.RemainderFourier
import CrouzeixFormalization.BetaRecurrence
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic

/-!
# Assembly of the positive remainder estimate and the beta recurrence

This file joins the independently checked pieces of the manuscript argument.
The two genuinely analytic inputs which are not constructed by the preceding
modules remain visible:

* an operator form of the pointwise sum-of-squares decomposition (the finite
  matrix algebra behind it is checked again below from `sos_decomposition`);
* the uniform functional-calculus bound on the beta moments.

In particular, neither the positive-remainder comparison nor either beta
identity is assumed.  They are derived respectively from the pointwise SOS
identity plus circle Fourier averaging, from the normalized positive-kernel
moment, and from the exact remainder Fourier coefficients.
-/

noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator
open MeasureTheory

namespace CrouzeixFormalization

universe u v

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- The scalar density `v† (I - Re(conj(α) F)) v`. -/
def telescopingEnergyDensity (F : E →L[ℂ] E) (s : SingularPairData F)
    (N : ℕ) (α : Circle) : ℝ :=
  ‖telescopingVector F s.x s.y N α‖ ^ 2 -
    (circleConj α *
      inner ℂ (telescopingVector F s.x s.y N α)
        (F (telescopingVector F s.x s.y N α))).re

/-- The already-proved Fourier identities give exactly `2 - λ` for every
manuscript index `N ≥ 1`. -/
theorem integral_telescopingEnergyDensity
    {F : E →L[ℂ] E} (s : SingularPairData F) (N : ℕ) (hN : 1 ≤ N) :
    ∫ α : Circle, telescopingEnergyDensity F s N α ∂circleHaar =
      2 - s.lam := by
  have hmean := telescoping_mean_gap s (N - 1)
  have hindex : N - 1 + 1 = N := Nat.sub_add_cancel hN
  rw [hindex] at hmean
  have hpair : Integrable (fun α : Circle ↦
      circleConj α *
        inner ℂ (telescopingVector F s.x s.y N α)
          (F (telescopingVector F s.x s.y N α))) circleHaar := by
    rw [show N = (N - 1) + 1 by omega]
    simp_rw [telescopingVector_eq_circlePolynomial]
    apply Continuous.integrable_circleHaar
    fun_prop
  have hnorm : Integrable (fun α : Circle ↦
      ‖telescopingVector F s.x s.y N α‖ ^ 2) circleHaar := by
    simp_rw [telescopingVector_eq_circlePolynomial]
    apply Continuous.integrable_circleHaar
    fun_prop
  change (∫ α : Circle,
      ‖telescopingVector F s.x s.y N α‖ ^ 2 -
        (circleConj α *
          inner ℂ (telescopingVector F s.x s.y N α)
            (F (telescopingVector F s.x s.y N α))).re ∂circleHaar) = _
  have hre := congrArg Complex.re hmean
  simp only [Complex.sub_re, Complex.ofReal_re] at hre
  have hintegralRe :
      (∫ α : Circle,
          (circleConj α *
            inner ℂ (telescopingVector F s.x s.y N α)
              (F (telescopingVector F s.x s.y N α))).re ∂circleHaar) =
        (∫ α : Circle,
          circleConj α *
            inner ℂ (telescopingVector F s.x s.y N α)
              (F (telescopingVector F s.x s.y N α)) ∂circleHaar).re := by
    simpa only using integral_re hpair
  calc
    ∫ α : Circle,
        ‖telescopingVector F s.x s.y N α‖ ^ 2 -
          (circleConj α *
            inner ℂ (telescopingVector F s.x s.y N α)
              (F (telescopingVector F s.x s.y N α))).re ∂circleHaar =
        (∫ α : Circle, ‖telescopingVector F s.x s.y N α‖ ^ 2 ∂circleHaar) -
          ∫ α : Circle,
            (circleConj α *
              inner ℂ (telescopingVector F s.x s.y N α)
                (F (telescopingVector F s.x s.y N α))).re ∂circleHaar := by
          exact integral_sub hnorm hpair.re
    _ = 2 - s.lam := by
      rw [hintegralRe]
      exact hre

/-- Operator-level form of the pointwise SOS decomposition used by the
Fourier argument.  The field `identity` is the precise quadratic-form image
of manuscript equation (SOS-decomposition); positivity is kept separate. -/
structure OperatorSOSData (F : E →L[ℂ] E)
    (R : Circle → (E →L[ℂ] E)) where
  positivePart : Circle → (E →L[ℂ] E)
  positive : ∀ α : Circle, (positivePart α).IsPositive
  identity : ∀ (α : Circle) (v : E),
    ‖v‖ ^ 2 - (circleConj α * inner ℂ v (F v)).re =
      operatorQuadraticForm (positivePart α) v +
        operatorQuadraticForm (operatorRePart (R α))
          ((α : ℂ) • v - F v)

namespace OperatorSOSData

/-- Positivity of the SOS term gives the pointwise remainder comparison. -/
theorem remainder_le_energy
    {F : E →L[ℂ] E} {R : Circle → (E →L[ℂ] E)}
    (d : OperatorSOSData F R) (s : SingularPairData F) (N : ℕ)
    (α : Circle) :
    (inner ℂ (remainderThreeMode F s N α)
      (R α (remainderThreeMode F s N α))).re ≤
      telescopingEnergyDensity F s N α := by
  let v := telescopingVector F s.x s.y N α
  have hq : 0 ≤ operatorQuadraticForm (d.positivePart α) v :=
    (d.positive α).re_inner_nonneg_right v
  have hw : (α : ℂ) • v - F v = remainderThreeMode F s N α := by
    simpa [v, remainderThreeMode, singularGap, remainderTail] using
      telescoping_identity s N α
  have hid := d.identity α v
  rw [hw] at hid
  have hrepart :
      operatorQuadraticForm (operatorRePart (R α))
          (remainderThreeMode F s N α) =
        (inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α))).re := by
    simp [operatorQuadraticForm, inner_operatorRePart]
  rw [hrepart] at hid
  change _ ≤ ‖v‖ ^ 2 -
    (circleConj α * inner ℂ v (F v)).re
  linarith

/-- Integrating the pointwise SOS comparison and substituting the exact
Fourier mean produces manuscript equation (positive-remainder-comparison). -/
theorem positive_remainder_comparison
    {F : E →L[ℂ] E} {R : Circle → (E →L[ℂ] E)}
    (d : OperatorSOSData F R) (s : SingularPairData F) (N : ℕ)
    (hN : 1 ≤ N) (hR : Integrable R circleHaar) :
    ∫ α : Circle,
        (inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α))).re ∂circleHaar ≤
      2 - s.lam := by
  have hleft := (integrable_remainderThreeMode_pairing hR F s N).re
  have hright : Integrable (telescopingEnergyDensity F s N) circleHaar := by
    apply Integrable.sub
    · apply Continuous.integrable_circleHaar
      simp_rw [telescopingVector_eq_circlePolynomial]
      fun_prop
    · have hpair : Integrable (fun α : Circle ↦
          circleConj α *
            inner ℂ (telescopingVector F s.x s.y N α)
              (F (telescopingVector F s.x s.y N α))) circleHaar := by
        apply Continuous.integrable_circleHaar
        simp_rw [telescopingVector_eq_circlePolynomial]
        fun_prop
      exact hpair.re
  calc
    ∫ α : Circle,
        (inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α))).re ∂circleHaar ≤
        ∫ α : Circle, telescopingEnergyDensity F s N α ∂circleHaar :=
      integral_mono hleft hright (fun α ↦ d.remainder_le_energy s N α)
    _ = 2 - s.lam := integral_telescopingEnergyDensity s N hN

end OperatorSOSData

/-! ## The concrete matrix SOS algebra behind `OperatorSOSData` -/

/-- The exact matrix decomposition and positivity of its kernel term imply
the scalar pointwise comparison.  This is the coordinate-level algebraic
source of `OperatorSOSData.identity` and `OperatorSOSData.positive`. -/
theorem matrix_sos_remainder_comparison {n : ℕ}
    (F K R : CMatrix n) (α : Circle)
    (hdet : IsUnit (cayleyDifference F α).det)
    (hPKR : cayleyResolvent F α = K + R)
    (hK : (matrixRePart K).PosSemidef) (v : Fin n → ℂ) :
    Complex.re
        (star v ⬝ᵥ
          (((cayleyDifference F α)ᴴ * matrixRePart R *
              cayleyDifference F α) *ᵥ v)) ≤
      Complex.re
        (star v ⬝ᵥ
          ((1 - matrixRePart
              (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F)) *ᵥ v)) := by
  let C : CMatrix n := cayleyDifference F α
  let Q : CMatrix n := Cᴴ * matrixRePart K * C
  let S : CMatrix n := Cᴴ * matrixRePart R * C
  have hQ : Q.PosSemidef := congruence_posSemidef hK
  have hnonneg : 0 ≤ Complex.re (star v ⬝ᵥ (Q *ᵥ v)) :=
    hQ.re_dotProduct_nonneg v
  have hdecomp := sos_decomposition F K R α hdet hPKR
  have hscalar := congrArg
    (fun A : CMatrix n ↦ Complex.re (star v ⬝ᵥ (A *ᵥ v))) hdecomp
  change _ ≤ Complex.re (star v ⬝ᵥ
    ((1 - matrixRePart
      (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F)) *ᵥ v))
  change (Complex.re (star v ⬝ᵥ (S *ᵥ v))) ≤ _
  change Complex.re (star v ⬝ᵥ
    ((1 - matrixRePart
      (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F)) *ᵥ v)) =
      Complex.re (star v ⬝ᵥ ((Q + S) *ᵥ v)) at hscalar
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re] at hscalar
  linarith

/-! ## Initial beta estimate from the normalized positive kernel -/

/-- The exact state pairing used in the first beta estimate. -/
def symmetrizedSingularPairing {F : E →L[ℂ] E}
    (s : SingularPairData F) (G : E →L[ℂ] E) : ℂ :=
  inner ℂ s.y ((F + G.adjoint) s.x)

/-- Singular-pair algebra identifies the real part of the symmetrized
pairing with `λ + β₁/λ`; no beta identity is assumed. -/
theorem re_symmetrizedSingularPairing
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) :
    (symmetrizedSingularPairing s (G 1)).re =
      s.lam + remainderBeta F s G 1 / s.lam := by
  have hfirst : inner ℂ s.y (F s.x) = (s.lam : ℂ) := by
    rw [s.map_x, inner_smul_right, inner_self_eq_norm_sq_to_K, s.norm_y]
    norm_num
  have hadjoint : inner ℂ s.y ((G 1).adjoint s.x) =
      inner ℂ (G 1 s.y) s.x :=
    ContinuousLinearMap.adjoint_inner_right (G 1) s.y s.x
  have hcross := remainder_first_pairing F s G hcomm
  rw [symmetrizedSingularPairing, ContinuousLinearMap.add_apply,
    inner_add_right, hfirst, hadjoint]
  have hconjRe : (inner ℂ (G 1 s.y) s.x).re =
      (inner ℂ s.x (G 1 s.y)).re := by
    have hconj : inner ℂ (G 1 s.y) s.x =
        starRingEnd ℂ (inner ℂ s.x (G 1 s.y)) := by
      exact (inner_conj_symm (𝕜 := ℂ) (G 1 s.y) s.x).symm
    calc
      (inner ℂ (G 1 s.y) s.x).re =
          (starRingEnd ℂ (inner ℂ s.x (G 1 s.y))).re :=
        congrArg Complex.re hconj
      _ = (inner ℂ s.x (G 1 s.y)).re := Complex.conj_re _
  rw [Complex.add_re, Complex.ofReal_re, hconjRe, hcross]
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, remainderBeta]
  ring

/-- The normalized positive-kernel moment bounds the symmetrized state
pairing by two. -/
theorem symmetrizedSingularPairing_re_le_two
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [FiniteDimensional ℂ E]
    (K : NormalizedPositiveKernel (E := E) μ) (w : X → ℂ)
    {F G : E →L[ℂ] E} (s : SingularPairData F)
    (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1)
    (hcomp : ConjugateCompanionMoment K w F G) :
    (symmetrizedSingularPairing s G).re ≤ 2 := by
  have hnorm : ‖F + G.adjoint‖ ≤ 2 :=
    symmetrized_companion_bound K hw hw_le hcomp
  calc
    (symmetrizedSingularPairing s G).re ≤
        ‖symmetrizedSingularPairing s G‖ := Complex.re_le_norm _
    _ ≤ ‖s.y‖ * ‖(F + G.adjoint) s.x‖ :=
      norm_inner_le_norm s.y ((F + G.adjoint) s.x)
    _ ≤ ‖s.y‖ * (‖F + G.adjoint‖ * ‖s.x‖) := by
      gcongr
      exact (F + G.adjoint).le_opNorm s.x
    _ ≤ 1 * (2 * 1) := by rw [s.norm_x, s.norm_y]; gcongr
    _ = 2 := by norm_num

/-- The manuscript's initial beta bound, now derived directly from a
normalized kernel moment and the singular-pair identities. -/
theorem beta_one_bound_from_normalized_kernel
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [FiniteDimensional ℂ E]
    (K : NormalizedPositiveKernel (E := E) μ) (w : X → ℂ)
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (G : ℕ → (E →L[ℂ] E))
    (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1)
    (hcomp : ConjugateCompanionMoment K w F (G 1))
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) :
    remainderBeta F s G 1 ≤ -s.lam * (s.lam - 2) := by
  exact beta_one_bound_of_symmetrized_pairing s.lam s.lam_pos
    (remainderBeta F s G) (symmetrizedSingularPairing s (G 1))
    (symmetrizedSingularPairing_re_le_two K w s hw hw_le hcomp)
    (re_symmetrizedSingularPairing F s G hcomm)

/-! ## Exact Fourier remainder and the boxed recurrence -/

/-- The complex remainder pairing before taking the operator real part. -/
def integratedRemainderPairing
    (R : Circle → (E →L[ℂ] E)) (F : E →L[ℂ] E)
    (s : SingularPairData F) (N : ℕ) : ℂ :=
  ∫ α : Circle,
    inner ℂ (remainderThreeMode F s N α)
      (R α (remainderThreeMode F s N α)) ∂circleHaar

/-- For an integrable remainder family, the real part of the complex
pairing is the integral of the pointwise real parts. -/
theorem integratedRemainderPairing_re
    (R : Circle → (E →L[ℂ] E)) (F : E →L[ℂ] E)
    (s : SingularPairData F) (N : ℕ)
    (hR : Integrable R circleHaar) :
    (integratedRemainderPairing R F s N).re =
      ∫ α : Circle,
        (inner ℂ (remainderThreeMode F s N α)
          (R α (remainderThreeMode F s N α))).re ∂circleHaar := by
  have hpair := integrable_remainderThreeMode_pairing hR F s N
  simpa only [integratedRemainderPairing] using (integral_re hpair).symm

/-- The pointwise SOS identity and exact circle average give the real
comparison for the complex remainder pairing. -/
theorem integratedRemainderPairing_re_le
    {F : E →L[ℂ] E} {R : Circle → (E →L[ℂ] E)}
    (d : OperatorSOSData F R) (s : SingularPairData F) (N : ℕ)
    (hN : 1 ≤ N) (hR : Integrable R circleHaar) :
    (integratedRemainderPairing R F s N).re ≤ 2 - s.lam := by
  rw [integratedRemainderPairing_re R F s N hR]
  exact d.positive_remainder_comparison s N hN hR

/-- Exact coefficient cancellation and singular-pair algebra identify the
real remainder pairing with the three beta terms. -/
theorem integratedRemainderPairing_beta_identity
    (R : Circle → (E →L[ℂ] E)) (G : ℕ → (E →L[ℂ] E))
    (F : E →L[ℂ] E) (s : SingularPairData F) (N : ℕ) (hN : 1 ≤ N)
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m)) :
    (integratedRemainderPairing R F s N).re =
      (s.lam - 1) / s.lam * remainderBeta F s G 1 +
        1 / s.lam * remainderBeta F s G (N + 1) -
          (s.lam - 1) * remainderBeta F s G N := by
  rw [integratedRemainderPairing_re R F s N hR]
  exact remainderThreeMode_real_integral R G F s N hN hR
    hpositive hnegative hcomm

/-- The boxed manuscript recurrence, derived from the explicit SOS data and
the two exact families of Fourier coefficients. -/
theorem boxed_beta_recurrence
    {F : E →L[ℂ] E} {R : Circle → (E →L[ℂ] E)}
    (d : OperatorSOSData F R) (G : ℕ → (E →L[ℂ] E))
    (s : SingularPairData F)
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m))
    (N : ℕ) (hN : 1 ≤ N) :
    remainderBeta F s G (N + 1) ≤
      -s.lam * (s.lam - 2) -
        (s.lam - 1) * remainderBeta F s G 1 +
          s.lam * (s.lam - 1) * remainderBeta F s G N := by
  exact beta_recurrence_of_positive_remainder s.lam s.lam_pos
    (remainderBeta F s G) N (integratedRemainderPairing R F s N)
    (integratedRemainderPairing_re_le d s N hN hR)
    (integratedRemainderPairing_beta_identity R G F s N hN hR
      hpositive hnegative hcomm)

/-! ## Complete recurrence conclusion without `BetaStateInterface` -/

/-- All currently formalized analytic inputs assembled directly.  The only
remaining a-priori hypothesis is the displayed uniform calculus estimate on
the concrete remainder moments. -/
theorem assembled_not_two_lt_lam
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [FiniteDimensional ℂ E]
    (K : NormalizedPositiveKernel (E := E) μ) (w : X → ℂ)
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (R : Circle → (E →L[ℂ] E)) (G : ℕ → (E →L[ℂ] E))
    (d : OperatorSOSData F R) (M : ℝ)
    (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1)
    (hcomp : ConjugateCompanionMoment K w F (G 1))
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m))
    (huniform : ∀ m : ℕ, 1 ≤ m →
      |remainderBeta F s G m| ≤ 3 * M) :
    ¬2 < s.lam := by
  have hbetaOne :
      remainderBeta F s G 1 ≤ -s.lam * (s.lam - 2) :=
    beta_one_bound_from_normalized_kernel K w F s G hw hw_le hcomp hcomm
  have hrecurrence : ∀ N : ℕ, 1 ≤ N →
      remainderBeta F s G (N + 1) ≤
        -s.lam * (s.lam - 2) -
          (s.lam - 1) * remainderBeta F s G 1 +
            s.lam * (s.lam - 1) * remainderBeta F s G N :=
    fun N hN ↦ boxed_beta_recurrence d G s hR hpositive hnegative hcomm N hN
  intro hlam
  exact recurrence_contradiction s.lam M hlam (remainderBeta F s G)
    huniform hbetaOne hrecurrence

/-- Final non-strict conclusion of the assembled recurrence chain. -/
theorem assembled_lam_le_two
    {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [FiniteDimensional ℂ E]
    (K : NormalizedPositiveKernel (E := E) μ) (w : X → ℂ)
    (F : E →L[ℂ] E) (s : SingularPairData F)
    (R : Circle → (E →L[ℂ] E)) (G : ℕ → (E →L[ℂ] E))
    (d : OperatorSOSData F R) (M : ℝ)
    (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1)
    (hcomp : ConjugateCompanionMoment K w F (G 1))
    (hR : Integrable R circleHaar)
    (hpositive : ∀ m : ℕ,
      ∫ α : Circle, ((α : ℂ) ^ m) • R α ∂circleHaar = 0)
    (hnegative : ∀ m : ℕ, 1 ≤ m →
      ∫ α : Circle, circleConj α ^ m • R α ∂circleHaar = -G m)
    (hcomm : ∀ m : ℕ, (G m).comp F = F.comp (G m))
    (huniform : ∀ m : ℕ, 1 ≤ m →
      |remainderBeta F s G m| ≤ 3 * M) :
    s.lam ≤ 2 :=
  le_of_not_gt (assembled_not_two_lt_lam K w F s R G d M hw hw_le
    hcomp hR hpositive hnegative hcomm huniform)

end CrouzeixFormalization
