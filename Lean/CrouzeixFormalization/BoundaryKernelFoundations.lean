import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-!
# Abstract foundations for the boundary kernel

This module isolates the measure-theoretic and Hilbert-space consequences of
the positive boundary kernel used in manuscript lines 91--192.  The geometric
construction of that kernel is intentionally not assumed here.
-/

noncomputable section

open scoped ComplexConjugate
open MeasureTheory

namespace CrouzeixFormalization

universe u v

variable {X : Type u} {E : Type v}
variable [MeasurableSpace X]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## Pointwise positive operators -/

/-- The real quadratic form associated with a continuous endomorphism. -/
def operatorQuadraticForm (T : E →L[ℂ] E) (x : E) : ℝ :=
  Complex.re (inner ℂ x (T x))

omit [CompleteSpace E] in
@[simp]
theorem operatorQuadraticForm_id (x : E) :
    operatorQuadraticForm (ContinuousLinearMap.id ℂ E) x = ‖x‖ ^ 2 := by
  simpa [operatorQuadraticForm] using (inner_self_eq_norm_sq (𝕜 := ℂ) x)

omit [CompleteSpace E] in
/-- Cauchy--Schwarz for the semi-inner product induced by a positive operator. -/
theorem positive_operator_cauchy_schwarz
    [FiniteDimensional ℂ E] {T : E →L[ℂ] E} (hT : T.IsPositive) (x y : E) :
    ‖inner ℂ x (T y)‖ ^ 2 ≤ operatorQuadraticForm T x * operatorQuadraticForm T y := by
  rcases ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hT with ⟨m, u, rfl⟩
  simp only [operatorQuadraticForm, ContinuousLinearMap.sum_apply, inner_sum,
    InnerProductSpace.inner_right_rankOne_apply]
  have hxq :
      Complex.re (∑ i, inner ℂ x (u i) * inner ℂ (u i) x) =
        ∑ i, ‖inner ℂ x (u i)‖ ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← inner_conj_symm (𝕜 := ℂ) (u i) x, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_re]
  have hyq :
      Complex.re (∑ i, inner ℂ y (u i) * inner ℂ (u i) y) =
        ∑ i, ‖inner ℂ y (u i)‖ ^ 2 := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← inner_conj_symm (𝕜 := ℂ) (u i) y, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_re]
  have htriangle :
      ‖∑ i, inner ℂ x (u i) * inner ℂ (u i) y‖ ≤
        ∑ i, ‖inner ℂ x (u i)‖ * ‖inner ℂ y (u i)‖ := by
    calc
      ‖∑ i, inner ℂ x (u i) * inner ℂ (u i) y‖ ≤
          ∑ i, ‖inner ℂ x (u i) * inner ℂ (u i) y‖ :=
        norm_sum_le _ _
      _ = ∑ i, ‖inner ℂ x (u i)‖ * ‖inner ℂ y (u i)‖ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [norm_mul, norm_inner_symm (𝕜 := ℂ) (u i) y]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin m => ‖inner ℂ x (u i)‖)
    (fun i : Fin m => ‖inner ℂ y (u i)‖)
  have hsumNonnegative :
      0 ≤ ∑ i : Fin m, ‖inner ℂ x (u i)‖ * ‖inner ℂ y (u i)‖ :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg (inner ℂ x (u i))) (norm_nonneg (inner ℂ y (u i)))
  rw [hxq, hyq]
  calc
    ‖∑ i, inner ℂ x (u i) * inner ℂ (u i) y‖ ^ 2 ≤
        (∑ i, ‖inner ℂ x (u i)‖ * ‖inner ℂ y (u i)‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ i, inner ℂ x (u i) * inner ℂ (u i) y),
        hsumNonnegative]
    _ ≤ (∑ i, ‖inner ℂ x (u i)‖ ^ 2) *
        ∑ i, ‖inner ℂ y (u i)‖ ^ 2 := hcs

/-! ## Positive operator-valued kernels -/

/-- A Bochner-integrable positive operator-valued kernel over a finite measure.
The normalization says that its zeroth moment is the identity operator. -/
structure NormalizedPositiveKernel (μ : Measure X) [IsFiniteMeasure μ] where
  kernel : X → E →L[ℂ] E
  integrable_kernel : Integrable kernel μ
  positive_ae : ∀ᵐ a ∂μ, (kernel a).IsPositive
  integral_kernel : ∫ a, kernel a ∂μ = ContinuousLinearMap.id ℂ E

namespace NormalizedPositiveKernel

variable {μ : Measure X} [IsFiniteMeasure μ]

/-- On a probability space, the constant identity operator is the basic
normalized positive kernel.  This supplies a concrete probability-kernel
instance without imposing any geometry on the index space. -/
def identityProbabilityKernel (μ : Measure X) [IsProbabilityMeasure μ] :
    NormalizedPositiveKernel (E := E) μ where
  kernel := fun _ => ContinuousLinearMap.id ℂ E
  integrable_kernel := integrable_const _
  positive_ae := ae_of_all μ fun _ => ContinuousLinearMap.isPositive_id
  integral_kernel := by
    simp [integral_const, probReal_univ]

/-- The scalar matrix coefficient of a kernel. -/
def coefficient (K : NormalizedPositiveKernel (E := E) μ) (x y : E) (a : X) : ℂ :=
  inner ℂ x (K.kernel a y)

/-- The nonnegative diagonal density associated with a vector. -/
def diagonal (K : NormalizedPositiveKernel (E := E) μ) (x : E) (a : X) : ℝ :=
  operatorQuadraticForm (K.kernel a) x

/-- The operator-valued moment associated with a scalar weight. -/
def moment (K : NormalizedPositiveKernel (E := E) μ) (w : X → ℂ) : E →L[ℂ] E :=
  ∫ a, w a • K.kernel a ∂μ

omit [CompleteSpace E] in
/-- Constant weights recover scalar multiples of the normalized zeroth
moment. -/
@[simp]
theorem moment_const (K : NormalizedPositiveKernel (E := E) μ) (c : ℂ) :
    K.moment (fun _ => c) = c • ContinuousLinearMap.id ℂ E := by
  rw [moment, integral_smul, K.integral_kernel]

omit [CompleteSpace E] in
/-- The zeroth moment of a normalized positive kernel is the identity. -/
@[simp]
theorem moment_one (K : NormalizedPositiveKernel (E := E) μ) :
    K.moment (fun _ => 1) = ContinuousLinearMap.id ℂ E := by
  simpa only [one_smul] using K.moment_const 1

omit [CompleteSpace E] in
theorem integrable_apply (K : NormalizedPositiveKernel (E := E) μ) (x : E) :
    Integrable (fun a => K.kernel a x) μ :=
  K.integrable_kernel.apply_continuousLinearMap x

omit [CompleteSpace E] in
theorem integral_apply (K : NormalizedPositiveKernel (E := E) μ) (x : E) :
    ∫ a, K.kernel a x ∂μ = x := by
  rw [← ContinuousLinearMap.integral_apply K.integrable_kernel x, K.integral_kernel]
  rfl

theorem integral_coefficient (K : NormalizedPositiveKernel (E := E) μ) (x y : E) :
    ∫ a, K.coefficient x y a ∂μ = inner ℂ x y := by
  change (∫ a, inner ℂ x (K.kernel a y) ∂μ) = inner ℂ x y
  rw [integral_inner (K.integrable_apply y), K.integral_apply]

omit [CompleteSpace E] in
theorem diagonal_nonnegative_ae (K : NormalizedPositiveKernel (E := E) μ) (x : E) :
    ∀ᵐ a ∂μ, 0 ≤ K.diagonal x a := by
  filter_upwards [K.positive_ae] with a ha
  exact ha.re_inner_nonneg_right x

omit [CompleteSpace E] in
theorem integrable_diagonal (K : NormalizedPositiveKernel (E := E) μ) (x : E) :
    Integrable (K.diagonal x) μ := by
  change Integrable (fun a => Complex.re (inner ℂ x (K.kernel a x))) μ
  exact ((K.integrable_apply x).const_inner (𝕜 := ℂ) x).re

theorem integral_diagonal (K : NormalizedPositiveKernel (E := E) μ) (x : E) :
    ∫ a, K.diagonal x a ∂μ = ‖x‖ ^ 2 := by
  change (∫ a, Complex.re (inner ℂ x (K.kernel a x)) ∂μ) = ‖x‖ ^ 2
  have hinner : Integrable (fun a => inner ℂ x (K.kernel a x)) μ :=
    (K.integrable_apply x).const_inner (𝕜 := ℂ) x
  calc
    (∫ a, Complex.re (inner ℂ x (K.kernel a x)) ∂μ) =
        Complex.re (∫ a, inner ℂ x (K.kernel a x) ∂μ) := by
          simpa only using (integral_re (𝕜 := ℂ) hinner)
    _ = Complex.re (inner ℂ x (∫ a, K.kernel a x ∂μ)) := by
          rw [integral_inner (K.integrable_apply x)]
    _ = Complex.re (inner ℂ x x) := by rw [K.integral_apply]
    _ = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

omit [CompleteSpace E] in
theorem integrable_weighted_kernel (K : NormalizedPositiveKernel (E := E) μ)
    {w : X → ℂ} (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1) :
    Integrable (fun a => w a • K.kernel a) μ := by
  simpa only [Pi.smul_apply] using K.integrable_kernel.bdd_smul 1 hw hw_le

omit [CompleteSpace E] in
theorem moment_apply (K : NormalizedPositiveKernel (E := E) μ)
    {w : X → ℂ} (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1) (x : E) :
    K.moment w x = ∫ a, w a • K.kernel a x ∂μ := by
  exact ContinuousLinearMap.integral_apply (K.integrable_weighted_kernel hw hw_le) x

theorem moment_coefficient (K : NormalizedPositiveKernel (E := E) μ)
    {w : X → ℂ} (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1) (x y : E) :
    inner ℂ x (K.moment w y) = ∫ a, w a * K.coefficient x y a ∂μ := by
  have hOp := K.integrable_weighted_kernel hw hw_le
  have hVec : Integrable (fun a => w a • K.kernel a y) μ := by
    simpa only [ContinuousLinearMap.smul_apply] using hOp.apply_continuousLinearMap y
  calc
    inner ℂ x (K.moment w y) = inner ℂ x (∫ a, w a • K.kernel a y ∂μ) := by
      rw [moment_apply K hw hw_le y]
    _ = ∫ a, inner ℂ x (w a • K.kernel a y) ∂μ :=
      (integral_inner hVec x).symm
    _ = ∫ a, w a * K.coefficient x y a ∂μ := by
      apply integral_congr_ae
      filter_upwards with a
      simp [coefficient, inner_smul_right]

/-- A unimodular (or contractive) weight does not increase matrix coefficients
of a normalized positive kernel. -/
theorem norm_moment_coefficient_le
    [FiniteDimensional ℂ E] (K : NormalizedPositiveKernel (E := E) μ)
    {w : X → ℂ} (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1) (x y : E) :
    ‖inner ℂ x (K.moment w y)‖ ≤ ‖x‖ * ‖y‖ := by
  let sx : X → ℝ := fun a => √(K.diagonal x a)
  let sy : X → ℝ := fun a => √(K.diagonal y a)
  have hsx_nonnegative : 0 ≤ᵐ[μ] sx :=
    ae_of_all μ fun a => Real.sqrt_nonneg _
  have hsy_nonnegative : 0 ≤ᵐ[μ] sy :=
    ae_of_all μ fun a => Real.sqrt_nonneg _
  have hsx_measurable : AEStronglyMeasurable sx μ :=
    (K.integrable_diagonal x).aemeasurable.sqrt.aestronglyMeasurable
  have hsy_measurable : AEStronglyMeasurable sy μ :=
    (K.integrable_diagonal y).aemeasurable.sqrt.aestronglyMeasurable
  have hsx_sq : ∀ᵐ a ∂μ, sx a ^ 2 = K.diagonal x a := by
    filter_upwards [K.diagonal_nonnegative_ae x] with a ha
    exact Real.sq_sqrt ha
  have hsy_sq : ∀ᵐ a ∂μ, sy a ^ 2 = K.diagonal y a := by
    filter_upwards [K.diagonal_nonnegative_ae y] with a ha
    exact Real.sq_sqrt ha
  have hsx_sq_integrable : Integrable (fun a => sx a ^ 2) μ :=
    (K.integrable_diagonal x).congr (hsx_sq.mono fun _ h => h.symm)
  have hsy_sq_integrable : Integrable (fun a => sy a ^ 2) μ :=
    (K.integrable_diagonal y).congr (hsy_sq.mono fun _ h => h.symm)
  have hsx_memLp : MemLp sx 2 μ :=
    (memLp_two_iff_integrable_sq hsx_measurable).2 hsx_sq_integrable
  have hsy_memLp : MemLp sy 2 μ :=
    (memLp_two_iff_integrable_sq hsy_measurable).2 hsy_sq_integrable
  have hpointwise :
      ∀ᵐ a ∂μ, ‖w a * K.coefficient x y a‖ ≤ sx a * sy a := by
    filter_upwards [hw_le, K.positive_ae] with a hwa hpositive
    have hdiagx : 0 ≤ K.diagonal x a := hpositive.re_inner_nonneg_right x
    have hdiagy : 0 ≤ K.diagonal y a := hpositive.re_inner_nonneg_right y
    have hcoefficient_sq :
        ‖K.coefficient x y a‖ ^ 2 ≤ K.diagonal x a * K.diagonal y a := by
      simpa [coefficient, diagonal] using
        (positive_operator_cauchy_schwarz hpositive x y)
    have hsquare : (sx a * sy a) ^ 2 = K.diagonal x a * K.diagonal y a := by
      simp [sx, sy, mul_pow, Real.sq_sqrt hdiagx, Real.sq_sqrt hdiagy]
    have hcoefficient : ‖K.coefficient x y a‖ ≤ sx a * sy a := by
      have hsxy : 0 ≤ sx a * sy a :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg (K.coefficient x y a)]
    calc
      ‖w a * K.coefficient x y a‖ = ‖w a‖ * ‖K.coefficient x y a‖ := norm_mul _ _
      _ ≤ 1 * (sx a * sy a) :=
        mul_le_mul hwa hcoefficient (norm_nonneg _) zero_le_one
      _ = sx a * sy a := one_mul _
  have hcoefficient_integrable : Integrable (K.coefficient x y) μ := by
    change Integrable (fun a => inner ℂ x (K.kernel a y)) μ
    exact (K.integrable_apply y).const_inner (𝕜 := ℂ) x
  have hweighted_integrable : Integrable (fun a => w a * K.coefficient x y a) μ := by
    simpa only [Pi.smul_apply, smul_eq_mul] using
      hcoefficient_integrable.bdd_smul 1 hw hw_le
  have hsxsy_integrable : Integrable (fun a => sx a * sy a) μ := by
    simpa only [Pi.mul_apply] using hsx_memLp.integrable_mul hsy_memLp
  have hsx_memLp' : MemLp sx (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hsx_memLp
  have hsy_memLp' : MemLp sy (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hsy_memLp
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two hsx_nonnegative hsy_nonnegative hsx_memLp' hsy_memLp'
  have hholder' :
      ∫ a, sx a * sy a ∂μ ≤
        Real.rpow (∫ a, sx a ^ (2 : ℕ) ∂μ) (1 / 2 : ℝ) *
          Real.rpow (∫ a, sy a ^ (2 : ℕ) ∂μ) (1 / 2 : ℝ) := by
    simpa only [Real.rpow_two] using hholder
  have hsx_integral : ∫ a, sx a ^ 2 ∂μ = ‖x‖ ^ 2 := by
    calc
      ∫ a, sx a ^ 2 ∂μ = ∫ a, K.diagonal x a ∂μ := integral_congr_ae hsx_sq
      _ = ‖x‖ ^ 2 := K.integral_diagonal x
  have hsy_integral : ∫ a, sy a ^ 2 ∂μ = ‖y‖ ^ 2 := by
    calc
      ∫ a, sy a ^ 2 ∂μ = ∫ a, K.diagonal y a ∂μ := integral_congr_ae hsy_sq
      _ = ‖y‖ ^ 2 := K.integral_diagonal y
  have hxroot : Real.rpow (‖x‖ ^ (2 : ℕ)) (1 / 2 : ℝ) = ‖x‖ := by
    simpa [one_div] using
      (Real.pow_rpow_inv_natCast (x := ‖x‖) (n := 2) (norm_nonneg x) (by norm_num))
  have hyroot : Real.rpow (‖y‖ ^ (2 : ℕ)) (1 / 2 : ℝ) = ‖y‖ := by
    simpa [one_div] using
      (Real.pow_rpow_inv_natCast (x := ‖y‖) (n := 2) (norm_nonneg y) (by norm_num))
  rw [K.moment_coefficient hw hw_le x y]
  calc
    ‖∫ a, w a * K.coefficient x y a ∂μ‖ ≤
        ∫ a, ‖w a * K.coefficient x y a‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ a, sx a * sy a ∂μ :=
      integral_mono_ae hweighted_integrable.norm hsxsy_integrable hpointwise
    _ ≤ ‖x‖ * ‖y‖ := by
      rw [hsx_integral, hsy_integral, hxroot, hyroot] at hholder'
      exact hholder'

/-- Operator-norm form of the positive-kernel estimate. -/
theorem norm_moment_le_one
    [FiniteDimensional ℂ E] (K : NormalizedPositiveKernel (E := E) μ)
    {w : X → ℂ} (hw : AEStronglyMeasurable w μ)
    (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1) :
    ‖K.moment w‖ ≤ 1 := by
  apply (K.moment w).opNorm_le_bound zero_le_one
  intro y
  by_cases hz : K.moment w y = 0
  · simp [hz]
  · have hcoefficient := K.norm_moment_coefficient_le hw hw_le (K.moment w y) y
    have hpositive : 0 < ‖K.moment w y‖ := norm_pos_iff.mpr hz
    have hsquare : ‖K.moment w y‖ ^ 2 ≤ ‖K.moment w y‖ * ‖y‖ := by
      simpa [inner_self_eq_norm_sq_to_K] using hcoefficient
    nlinarith

end NormalizedPositiveKernel

/-! ## Conjugate companions and symmetrized moments -/

/-- The symmetrization appearing in the manuscript's moment identity. -/
def symmetrizedCompanion (F G : E →L[ℂ] E) : E →L[ℂ] E :=
  (2 : ℂ)⁻¹ • (F + ContinuousLinearMap.adjoint G)

/-- Data asserting that a positive-kernel moment is the symmetrization of an
analytic operator and the adjoint of its conjugate Cauchy companion. -/
structure ConjugateCompanionMoment {μ : Measure X} [IsFiniteMeasure μ]
    (K : NormalizedPositiveKernel (E := E) μ) (w : X → ℂ) (F G : E →L[ℂ] E) : Prop where
  moment_eq : K.moment w = symmetrizedCompanion F G

theorem symmetrized_companion_bound
    {μ : Measure X} [IsFiniteMeasure μ] [FiniteDimensional ℂ E]
    (K : NormalizedPositiveKernel (E := E) μ) {w : X → ℂ} {F G : E →L[ℂ] E}
    (hw : AEStronglyMeasurable w μ) (hw_le : ∀ᵐ a ∂μ, ‖w a‖ ≤ 1)
    (hcomp : ConjugateCompanionMoment K w F G) :
    ‖F + ContinuousLinearMap.adjoint G‖ ≤ 2 := by
  have hmoment : ‖K.moment w‖ ≤ 1 := K.norm_moment_le_one hw hw_le
  have hrecover :
      F + ContinuousLinearMap.adjoint G = (2 : ℂ) • K.moment w := by
    rw [hcomp.moment_eq, symmetrizedCompanion]
    exact (smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0) _).symm
  rw [hrecover, norm_smul]
  have hscaled := mul_le_mul_of_nonneg_left hmoment (show (0 : ℝ) ≤ 2 by norm_num)
  norm_num at hscaled ⊢
  exact hscaled

end CrouzeixFormalization
