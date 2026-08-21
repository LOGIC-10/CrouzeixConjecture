import CrouzeixFormalization.ConformalInnerDomain
import CrouzeixFormalization.RadialFunctionalCalculusBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Functional calculus on conformal-circle contours

For a normalized disk biholomorphism `psi` and `0 < r < 1`, this file uses
the actual parametrization `t ↦ psi (r * exp (t * I))`.  No polar-angle
reparametrization of its image is introduced.

The scalar/Banach-valued Cauchy formula is transported from the source circle
through the divided slope of `psi`.  The matrix calculus is then the genuine
normalized Bochner integral of the resolvent along that conformal circle.
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate Interval Matrix Matrix.Norms.L2Operator Polynomial Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {U : Set ℂ} {center : ℂ}

/-! ## The source circle and the conformal pullback -/

/-- A constant positive radial datum, used only on the source disk. -/
def constantRadialData (r : ℝ) (hr : 0 < r) : PositivePeriodicRadialData where
  radius := fun _ => r
  radiusDeriv := fun _ => 0
  radius_pos := fun _ => hr
  radius_hasDerivAt := fun t => by simpa using hasDerivAt_const t r
  radiusDeriv_continuous := continuous_const
  radius_periodic := fun _ => rfl

@[simp]
theorem constantRadialData_point (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (constantRadialData r hr).point 0 t = circleMap 0 r t := by
  simp [constantRadialData, PositivePeriodicRadialData.point, circleMap]

@[simp]
theorem constantRadialData_tangent (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (constantRadialData r hr).tangent t = circleMap 0 r t * I := by
  simp [constantRadialData, PositivePeriodicRadialData.tangent, circleMap]
  ring

/-- The source circle bounds its literal open disk. -/
def constantRadialData_ballDomain (r : ℝ) (hr : 0 < r) :
    (constantRadialData r hr).RadialConvexDomain 0 (ball (0 : ℂ) r) where
  isOpen_domain := isOpen_ball
  convex_domain := convex_ball 0 r
  center_mem := mem_ball_self hr
  point_not_mem := by
    intro t _
    rw [constantRadialData_point]
    exact circleMap_notMem_ball 0 r t

namespace NormalizedDiskBiholomorph

variable (e : NormalizedDiskBiholomorph U center)

/-- The divided slope of an injective conformal map never vanishes in the
unit disk, including on the diagonal where it is the derivative. -/
theorem psi_dslope_ne_zero {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    dslope e.psi a z ≠ 0 := by
  by_cases hza : z = a
  · subst z
    rw [dslope_same]
    exact deriv_ne_zero_of_inj isOpen_ball e.psi_differentiableOn
      e.psi_injOn_unitDisk ha
  · have hpsi : e.psi z ≠ e.psi a := by
      exact fun h => hza (e.psi_injOn_unitDisk hz ha h)
    have hfactor : (z - a) * dslope e.psi a z = e.psi z - e.psi a := by
      simpa only [smul_eq_mul] using sub_smul_dslope e.psi a z
    intro hzero
    apply hpsi
    apply sub_eq_zero.mp
    rw [← hfactor, hzero, mul_zero]

/-- The Banach-valued function whose ordinary source-circle Cauchy integral
is exactly the target conformal-contour integral. -/
def conformalCauchyPullback {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (a : ℂ) (h : ℂ → E) (z : ℂ) : E :=
  (deriv e.psi z / dslope e.psi a z) • h (e.psi z)

theorem conformalCauchyPullback_differentiableOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {h : ℂ → E}
    (hh : DifferentiableOn ℂ h U) :
    DifferentiableOn ℂ (e.conformalCauchyPullback a h) (ball (0 : ℂ) 1) := by
  have hderiv : DifferentiableOn ℂ (deriv e.psi) (ball (0 : ℂ) 1) :=
    e.psi_differentiableOn.deriv isOpen_ball
  have hdslope : DifferentiableOn ℂ (dslope e.psi a) (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha)).mpr
      e.psi_differentiableOn
  have hratio : DifferentiableOn ℂ
      (fun z => deriv e.psi z / dslope e.psi a z) (ball (0 : ℂ) 1) :=
    hderiv.div hdslope (fun z hz => e.psi_dslope_ne_zero ha hz)
  exact hratio.smul
    (hh.comp e.psi_differentiableOn e.psi_mapsTo)

@[simp]
theorem conformalCauchyPullback_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) (h : ℂ → E) :
    e.conformalCauchyPullback a h a = h (e.psi a) := by
  have hderiv : deriv e.psi a ≠ 0 :=
    deriv_ne_zero_of_inj isOpen_ball e.psi_differentiableOn
      e.psi_injOn_unitDisk ha
  simp [conformalCauchyPullback, dslope_same, hderiv]

/-! ## Cauchy's formula on the actual conformal circle -/

/-- Banach-valued Cauchy formula on the conformal image of a source circle.

The proof applies the already verified source-circle formula to
`(psi' / dslope psi a) • (h ∘ psi)`.  Injectivity makes the divided slope
nonzero, so no logarithm, winding-number API, or radial reparametrization of
the target curve is required. -/
theorem integral_banach_holomorphic_cauchy_conformal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℝ} (B : ConformalCircleBoundaryData e r)
    {h : ℂ → E} (hh : DifferentiableOn ℂ h U)
    {w : ℂ} (hw : w ∈ conformalInnerDomain e r) :
    (∫ t in (0 : ℝ)..contourPeriod,
      (conformalCircleTangent e r t /
        (conformalCirclePoint e r t - w)) •
          h (conformalCirclePoint e r t)) =
      ((contourPeriod : ℂ) * I) • h w := by
  rcases hw with ⟨a, ha, rfl⟩
  have ha1 : a ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball B.radius_lt_one.le ha
  let R := constantRadialData r B.radius_pos
  let D := constantRadialData_ballDomain r B.radius_pos
  have hclosure : closure (ball (0 : ℂ) r) ⊆ ball (0 : ℂ) 1 := by
    rw [closure_ball 0 B.radius_pos.ne']
    exact closedBall_subset_ball B.radius_lt_one
  have hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      R.point 0 t ∈ closure (ball (0 : ℂ) r) := by
    intro t _
    rw [closure_ball 0 B.radius_pos.ne', constantRadialData_point]
    exact circleMap_mem_closedBall 0 B.radius_pos.le t
  have hpull : DifferentiableOn ℂ (e.conformalCauchyPullback a h)
      (ball (0 : ℂ) 1) :=
    e.conformalCauchyPullback_differentiableOn ha1 hh
  have hsource := integral_banach_holomorphic_cauchy_radial
    R 0 D isOpen_ball (convex_ball 0 1) hclosure hboundary hpull ha
  calc
    (∫ t in (0 : ℝ)..contourPeriod,
      (conformalCircleTangent e r t /
        (conformalCirclePoint e r t - e.psi a)) •
          h (conformalCirclePoint e r t)) =
        ∫ t in (0 : ℝ)..contourPeriod,
          (R.tangent t / (R.point 0 t - a)) •
            e.conformalCauchyPullback a h (R.point 0 t) := by
      apply intervalIntegral.integral_congr
      intro t _
      let z := circleMap 0 r t
      have hz1 : z ∈ ball (0 : ℂ) 1 :=
        circleMap_mem_unitDisk B.radius_pos B.radius_lt_one t
      have hza : z ≠ a := by
        intro hza
        have hznot : z ∉ ball (0 : ℂ) r := by
          simpa only [z] using circleMap_notMem_ball 0 r t
        exact hznot (hza.symm ▸ ha)
      have hq : dslope e.psi a z ≠ 0 := e.psi_dslope_ne_zero ha1 hz1
      have hfactor : e.psi z - e.psi a = (z - a) * dslope e.psi a z := by
        simpa only [smul_eq_mul] using (sub_smul_dslope e.psi a z).symm
      dsimp only [z] at hz1 hza hq hfactor ⊢
      simp only [R, constantRadialData_point, constantRadialData_tangent,
        conformalCirclePoint, conformalCircleTangent,
        conformalCauchyPullback]
      rw [smul_smul, hfactor]
      congr 1
      field_simp [hza, hq]
    _ = ((contourPeriod : ℂ) * I) •
        e.conformalCauchyPullback a h a := hsource
    _ = ((contourPeriod : ℂ) * I) • h (e.psi a) := by
      rw [e.conformalCauchyPullback_self ha1]

/-! ## The normalized matrix resolvent integral -/

/-- The scalar normalization `1 / (2 * pi * I)`. -/
def conformalCauchyNormalization : ℂ :=
  -I * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)

/-- The analytic kernel on a conformal circle. -/
def conformalContourKernel {n : ℕ} (r : ℝ) (A : CMatrix n)
    (t : ℝ) : CMatrix n :=
  conformalCauchyNormalization •
    (conformalCircleTangent e r t •
      CrouzeixConjecture.doubleLayerResolvent A
        (conformalCirclePoint e r t))

/-- The normalized matrix-valued Cauchy integrand. -/
def conformalContourIntegrand {n : ℕ} (r : ℝ) (f : ℂ → ℂ)
    (A : CMatrix n) (t : ℝ) : CMatrix n :=
  f (conformalCirclePoint e r t) • e.conformalContourKernel r A t

/-- Holomorphic matrix evaluation on the actual conformal circle.  This is a
Bochner integral over the compact one-period parameter space. -/
def conformalContourMatrixEval {n : ℕ} (r : ℝ) (f : ℂ → ℂ)
    (A : CMatrix n) : CMatrix n :=
  ∫ x : CrouzeixConjecture.ContourParameter,
    e.conformalContourIntegrand r f A x.1
      ∂CrouzeixConjecture.contourParameterMeasure

/-- The compact-parameter definition is exactly the usual normalized
interval integral from `0` to `2*pi`. -/
theorem conformalContourMatrixEval_eq_intervalIntegral {n : ℕ}
    (r : ℝ) (f : ℂ → ℂ) (A : CMatrix n) :
    e.conformalContourMatrixEval r f A =
      conformalCauchyNormalization •
        (∫ t in (0 : ℝ)..contourPeriod,
          f (conformalCirclePoint e r t) •
            (conformalCircleTangent e r t •
              CrouzeixConjecture.doubleLayerResolvent A
                (conformalCirclePoint e r t))) := by
  let F : ℝ → CMatrix n := fun t =>
    conformalCauchyNormalization •
      (f (conformalCirclePoint e r t) •
        (conformalCircleTangent e r t •
          CrouzeixConjecture.doubleLayerResolvent A
            (conformalCirclePoint e r t)))
  calc
    e.conformalContourMatrixEval r f A =
        ∫ x : CrouzeixConjecture.ContourParameter, F x.1
          ∂CrouzeixConjecture.contourParameterMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [conformalContourIntegrand,
          conformalContourKernel, F, smul_smul]
        congr 1
        ring
    _ = ∫ t in (0 : ℝ)..contourPeriod, F t :=
      CrouzeixConjecture.integral_contourParameter_eq_intervalIntegral F
    _ = conformalCauchyNormalization •
        (∫ t in (0 : ℝ)..contourPeriod,
          f (conformalCirclePoint e r t) •
            (conformalCircleTangent e r t •
              CrouzeixConjecture.doubleLayerResolvent A
                (conformalCirclePoint e r t))) := by
      exact intervalIntegral.integral_smul conformalCauchyNormalization _

theorem conformalCirclePoint_not_mem_numericalRange {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) (t : ℝ) :
    conformalCirclePoint e r t ∉ numericalRange A := by
  intro h
  exact e.conformalCirclePoint_not_mem_innerDomain
    B.radius_pos B.radius_lt_one t (hWA h)

/-- Every point of the conformal circle belongs to the resolvent set of a
matrix whose numerical range is strictly inside the inner domain. -/
theorem conformalCircle_scalarSub_isUnit {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) (t : ℝ) :
    IsUnit (conformalCirclePoint e r t • (1 : CMatrix n) - A) := by
  have hnotSpectrum : conformalCirclePoint e r t ∉ spectrum ℂ A := by
    intro hspectrum
    exact e.conformalCirclePoint_not_mem_numericalRange B A hWA t
      (spectrum_subset_numericalRange A hspectrum)
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (spectrum.notMem_iff.mp hnotSpectrum)

/-- The resolvent varies continuously along the conformal circle. -/
theorem continuous_conformalContourResolvent {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Continuous (fun t : ℝ =>
      CrouzeixConjecture.doubleLayerResolvent A
        (conformalCirclePoint e r t)) := by
  have hmatrix : Continuous (fun t : ℝ =>
      conformalCirclePoint e r t • (1 : CMatrix n) - A) := by
    exact (B.point_contDiff.continuous.smul continuous_const).sub continuous_const
  apply continuous_iff_continuousAt.2
  intro t
  have hunit := e.conformalCircle_scalarSub_isUnit B A hWA t
  have hdet : IsUnit
      (conformalCirclePoint e r t • (1 : CMatrix n) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hinverse : ContinuousAt Ring.inverse
      (conformalCirclePoint e r t • (1 : CMatrix n) - A).det := by
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet.ne_zero
  have hinverseMatrix : ContinuousAt (Inv.inv : CMatrix n → CMatrix n)
      (conformalCirclePoint e r t • (1 : CMatrix n) - A) :=
    continuousAt_matrix_inv _ hinverse
  exact hinverseMatrix.comp'
    (f := fun s : ℝ => conformalCirclePoint e r s • (1 : CMatrix n) - A)
    hmatrix.continuousAt

theorem continuous_conformalContourKernel {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Continuous (e.conformalContourKernel r A) := by
  unfold conformalContourKernel
  exact continuous_const.smul
    (B.tangent_continuous.smul
      (e.continuous_conformalContourResolvent B A hWA))

theorem continuous_conformalContourIntegrand {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closure (conformalInnerDomain e r))) :
    Continuous (e.conformalContourIntegrand r f A) := by
  unfold conformalContourIntegrand
  have hpoint : ∀ t : ℝ,
      conformalCirclePoint e r t ∈ closure (conformalInnerDomain e r) :=
    fun t => frontier_subset_closure (B.point_mapsTo_frontier (mem_univ t))
  exact (hf.comp_continuous B.point_contDiff.continuous hpoint).smul
    (e.continuous_conformalContourKernel B A hWA)

theorem integrable_conformalContourIntegrand {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closure (conformalInnerDomain e r))) :
    Integrable (fun x : CrouzeixConjecture.ContourParameter =>
      e.conformalContourIntegrand r f A x.1)
      CrouzeixConjecture.contourParameterMeasure := by
  apply CrouzeixConjecture.integrable_of_continuous_compact
  exact (e.continuous_conformalContourIntegrand B A hWA hf).comp
    continuous_subtype_val

theorem closure_conformalInnerDomain_subset
    {r : ℝ} (B : ConformalCircleBoundaryData e r) :
    closure (conformalInnerDomain e r) ⊆ U := by
  rw [B.closure_eq_image]
  rintro _ ⟨z, hz, rfl⟩
  exact e.psi_mapsTo (closedBall_subset_ball B.radius_lt_one hz)

/-! ## Simple-spectrum identification -/

private theorem functionResolventIntegrand_eq_diagonal
    {n : ℕ} {A : CMatrix n}
    (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (f : ℂ → ℂ) {sigma tangent : ℂ}
    (hne : ∀ i, sigma ≠ hA.eigenvalues i) :
    f sigma •
        (tangent • CrouzeixConjecture.doubleLayerResolvent A sigma) =
      CrouzeixConjecture.innerConjugation hA.changeBasis
        (Matrix.diagonal fun i =>
          f sigma * (tangent / (sigma - hA.eigenvalues i))) := by
  rw [CrouzeixConjecture.doubleLayerResolvent_eq_innerConjugation_diagonal hA hne]
  let q := CrouzeixConjecture.innerConjugation hA.changeBasis
  change f sigma •
      (tangent • q (Matrix.diagonal fun i =>
        (sigma - hA.eigenvalues i)⁻¹)) = _
  rw [smul_smul]
  calc
    (f sigma * tangent) • q (Matrix.diagonal fun i =>
          (sigma - hA.eigenvalues i)⁻¹) =
        q ((f sigma * tangent) • Matrix.diagonal fun i =>
          (sigma - hA.eigenvalues i)⁻¹) := by
      exact (map_smul q _ _).symm
    _ = q (Matrix.diagonal fun i =>
          f sigma * (tangent / (sigma - hA.eigenvalues i))) := by
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [div_eq_mul_inv]
        ring
      · simp [Matrix.diagonal, hij]

/-- Unnormalized resolvent Cauchy formula on a conformal circle for a matrix
with a supplied simple eigenbasis. -/
theorem integral_holomorphic_resolvent_eq_diagonalMatrixEval_conformal
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    (∫ t in (0 : ℝ)..contourPeriod,
      f (conformalCirclePoint e r t) •
        (conformalCircleTangent e r t •
          CrouzeixConjecture.doubleLayerResolvent A
            (conformalCirclePoint e r t))) =
      ((contourPeriod : ℂ) * I) •
        diagonalHolomorphicMatrixEval hA f := by
  let q := CrouzeixConjecture.innerConjugation hA.changeBasis
  let qCLM := CrouzeixConjecture.innerConjugationCLM hA.changeBasis
  let F : ℝ → CMatrix n := fun t =>
    Matrix.diagonal fun i =>
      f (conformalCirclePoint e r t) *
        (conformalCircleTangent e r t /
          (conformalCirclePoint e r t - hA.eigenvalues i))
  have hlambda (i : Fin n) :
      hA.eigenvalues i ∈ conformalInnerDomain e r := by
    apply hWA
    simpa [numericalRange_eq_radialNumericalRange] using
      (CrouzeixConjecture.matrixSpectrum_subset_numericalRange A
        (hA.eigenvalue_mem_matrixSpectrum i))
  have hpointU (t : ℝ) : conformalCirclePoint e r t ∈ U := by
    exact e.psi_mapsTo
      (circleMap_mem_unitDisk B.radius_pos B.radius_lt_one t)
  have hscalarContinuous (i : Fin n) : ContinuousOn
      (fun t : ℝ => f (conformalCirclePoint e r t) *
        (conformalCircleTangent e r t /
          (conformalCirclePoint e r t - hA.eigenvalues i)))
      (Icc (0 : ℝ) contourPeriod) := by
    apply ContinuousOn.mul
    · exact hf.continuousOn.comp B.point_contDiff.continuous.continuousOn
        (fun t _ => hpointU t)
    · apply ContinuousOn.div B.tangent_continuous.continuousOn
        (B.point_contDiff.continuous.continuousOn.sub continuousOn_const)
      intro t _
      exact sub_ne_zero.mpr fun heq =>
        e.conformalCirclePoint_not_mem_innerDomain
          B.radius_pos B.radius_lt_one t (heq ▸ hlambda i)
  have hFcontinuous : ContinuousOn F (Icc (0 : ℝ) contourPeriod) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simpa [F, Matrix.diagonal] using hscalarContinuous i
    · simpa [F, Matrix.diagonal, hij] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ))
          (Icc (0 : ℝ) contourPeriod))
  have hFint : IntervalIntegrable F volume 0 contourPeriod :=
    hFcontinuous.intervalIntegrable_of_Icc contourPeriod_nonneg
  have hFintegral :
      (∫ t in (0 : ℝ)..contourPeriod, F t) =
        Matrix.diagonal (fun i => f (hA.eigenvalues i) *
          ((contourPeriod : ℂ) * I)) := by
    ext i j
    change CrouzeixConjecture.matrixEntryCLM i j
        (∫ t in (0 : ℝ)..contourPeriod, F t) = _
    rw [← (CrouzeixConjecture.matrixEntryCLM i j).intervalIntegral_comp_comm hFint]
    by_cases hij : i = j
    · subst j
      simpa [F, CrouzeixConjecture.matrixEntryCLM, Matrix.diagonal,
        smul_eq_mul, mul_comm] using
        e.integral_banach_holomorphic_cauchy_conformal B hf (hlambda i)
    · simp [F, CrouzeixConjecture.matrixEntryCLM, Matrix.diagonal, hij]
  have hintegrand : ∀ t ∈ uIcc (0 : ℝ) contourPeriod,
      f (conformalCirclePoint e r t) •
          (conformalCircleTangent e r t •
            CrouzeixConjecture.doubleLayerResolvent A
              (conformalCirclePoint e r t)) =
        qCLM (F t) := by
    intro t _
    simpa [qCLM, CrouzeixConjecture.innerConjugationCLM, F, q] using
      functionResolventIntegrand_eq_diagonal
        (sigma := conformalCirclePoint e r t)
        (tangent := conformalCircleTangent e r t) hA f
        (fun i => fun heq =>
          e.conformalCirclePoint_not_mem_innerDomain
            B.radius_pos B.radius_lt_one t (heq.symm ▸ hlambda i))
  rw [intervalIntegral.integral_congr hintegrand,
    qCLM.intervalIntegral_comp_comm hFint]
  change q (∫ t in (0 : ℝ)..contourPeriod, F t) = _
  rw [hFintegral]
  calc
    q (Matrix.diagonal fun i => f (hA.eigenvalues i) *
          ((contourPeriod : ℂ) * I)) =
        q (((contourPeriod : ℂ) * I) •
          Matrix.diagonal fun i => f (hA.eigenvalues i)) := by
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp
        ring
      · simp [Matrix.diagonal, hij]
    _ = ((contourPeriod : ℂ) * I) •
        q (Matrix.diagonal fun i => f (hA.eigenvalues i)) :=
      map_smul q _ _
    _ = ((contourPeriod : ℂ) * I) •
        diagonalHolomorphicMatrixEval hA f := rfl

/-- On a simple-spectrum matrix, the normalized conformal-contour integral
is exactly diagonal holomorphic evaluation. -/
theorem conformalContourMatrixEval_eq_diagonalMatrixEval
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    e.conformalContourMatrixEval r f A =
      diagonalHolomorphicMatrixEval hA f := by
  rw [e.conformalContourMatrixEval_eq_intervalIntegral]
  rw [e.integral_holomorphic_resolvent_eq_diagonalMatrixEval_conformal
    B hf A hA hWA]
  rw [smul_smul]
  have hnormalization : conformalCauchyNormalization *
      ((contourPeriod : ℂ) * I) = 1 := by
    simpa only [conformalCauchyNormalization] using
      CrouzeixConjecture.cauchyNormalization_mul_period_I
  rw [hnormalization, one_smul]

/-! ## Continuity in the matrix and polynomial consistency -/

/-- A fixed conformal contour defines a matrix-continuous resolvent integral
as long as the numerical range remains strictly inside its domain. -/
theorem continuousOn_conformalContourMatrixEval {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : ContinuousOn f (closure (conformalInnerDomain e r))) :
    ContinuousOn (e.conformalContourMatrixEval r f)
      {A : CMatrix n | numericalRange A ⊆ conformalInnerDomain e r} := by
  let S : Set (CMatrix n) :=
    {A : CMatrix n | numericalRange A ⊆ conformalInnerDomain e r}
  apply continuousOn_integral_of_compact_support (k := Set.univ) isCompact_univ
  · intro p hp
    have hpoint : Continuous
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          conformalCirclePoint e r q.2.1) :=
      B.point_contDiff.continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have htangent : Continuous
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          conformalCircleTangent e r q.2.1) :=
      B.tangent_continuous.comp
        (continuous_subtype_val.comp continuous_snd)
    have hmatrix : Continuous
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          conformalCirclePoint e r q.2.1 • (1 : CMatrix n) - q.1) :=
      (hpoint.smul continuous_const).sub continuous_fst
    have hunit := e.conformalCircle_scalarSub_isUnit B p.1 hp.1 p.2.1
    have hdet : IsUnit
        (conformalCirclePoint e r p.2.1 • (1 : CMatrix n) - p.1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit
    have hinverse : ContinuousAt Ring.inverse
        (conformalCirclePoint e r p.2.1 • (1 : CMatrix n) - p.1).det := by
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet.ne_zero
    have hinverseMatrix : ContinuousAt (Inv.inv : CMatrix n → CMatrix n)
        (conformalCirclePoint e r p.2.1 • (1 : CMatrix n) - p.1) :=
      continuousAt_matrix_inv _ hinverse
    have hresolvent : ContinuousAt
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          (conformalCirclePoint e r q.2.1 • (1 : CMatrix n) - q.1)⁻¹) p :=
      hinverseMatrix.comp'
        (f := fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          conformalCirclePoint e r q.2.1 • (1 : CMatrix n) - q.1)
        hmatrix.continuousAt
    have hkernel : ContinuousAt
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          conformalCauchyNormalization •
            (conformalCircleTangent e r q.2.1 •
              (conformalCirclePoint e r q.2.1 • (1 : CMatrix n) - q.1)⁻¹)) p :=
      continuousAt_const.smul
        (htangent.continuousAt.smul hresolvent)
    have hpointClosure : MapsTo
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          conformalCirclePoint e r q.2.1)
        (S ×ˢ (Set.univ : Set CrouzeixConjecture.ContourParameter))
        (closure (conformalInnerDomain e r)) := by
      intro q _
      exact frontier_subset_closure
        (B.point_mapsTo_frontier (mem_univ q.2.1))
    have hscalar : ContinuousOn
        (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
          f (conformalCirclePoint e r q.2.1))
        (S ×ˢ (Set.univ : Set CrouzeixConjecture.ContourParameter)) :=
      hf.comp hpoint.continuousOn hpointClosure
    change ContinuousWithinAt
      (fun q : CMatrix n × CrouzeixConjecture.ContourParameter =>
        e.conformalContourIntegrand r f q.1 q.2.1)
      (S ×ˢ (Set.univ : Set CrouzeixConjecture.ContourParameter)) p
    simpa [conformalContourIntegrand, conformalContourKernel,
      CrouzeixConjecture.doubleLayerResolvent] using
      (hscalar p hp).smul hkernel.continuousWithinAt
  · intro A x _ hx
    exact (hx (mem_univ x)).elim

/-- For every positive-dimensional finite matrix whose numerical range lies
inside the conformal inner domain, the contour integral extends the concrete
polynomial calculus exactly. -/
@[simp]
theorem conformalContourMatrixEval_polynomial {n : ℕ} (hn : 0 < n)
    {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (p : ℂ[X]) :
    e.conformalContourMatrixEval r (fun z => p.eval z) A =
      polynomialEval A p := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hWA' : CrouzeixConjecture.numericalRange A ⊆
      conformalInnerDomain e r := by
    simpa [numericalRange_eq_radialNumericalRange] using hWA
  have hinsideGeneric : ∀ᶠ k in atTop,
      CrouzeixConjecture.numericalRange
        (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
          conformalInnerDomain e r :=
    CrouzeixConjecture.eventually_simpleSpectrumApproximation_numericalRange_subset_open
      A B.domain_open hWA'
  have hinside : ∀ᶠ k in atTop,
      numericalRange (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
        conformalInnerDomain e r := by
    simpa [numericalRange_eq_radialNumericalRange] using hinsideGeneric
  let S : Set (CMatrix n) :=
    {M : CMatrix n | numericalRange M ⊆ conformalInnerDomain e r}
  have hwithin : Tendsto (CrouzeixConjecture.simpleSpectrumApproximation A) atTop
      (nhdsWithin A S) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (CrouzeixConjecture.simpleSpectrumApproximation A)
      (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A) hinside
  have hlimitEval : Tendsto
      (fun k => e.conformalContourMatrixEval r (fun z => p.eval z)
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) atTop
      (nhds (e.conformalContourMatrixEval r (fun z => p.eval z) A)) :=
    ((e.continuousOn_conformalContourMatrixEval B
      p.continuous.continuousOn) A hWA).tendsto.comp hwithin
  have heq :
      (fun k => e.conformalContourMatrixEval r (fun z => p.eval z)
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) =ᶠ[atTop]
      (fun k => polynomialEval
        (CrouzeixConjecture.simpleSpectrumApproximation A k) p) := by
    filter_upwards [hinside] with k hk
    let hAk := CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
      (CrouzeixConjecture.simpleSpectrumApproximation A k)
      (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k)
    calc
      e.conformalContourMatrixEval r (fun z => p.eval z)
          (CrouzeixConjecture.simpleSpectrumApproximation A k) =
          diagonalHolomorphicMatrixEval hAk (fun z => p.eval z) :=
        e.conformalContourMatrixEval_eq_diagonalMatrixEval B
          p.differentiable.differentiableOn _ hAk hk
      _ = polynomialEval
          (CrouzeixConjecture.simpleSpectrumApproximation A k) p :=
        diagonalHolomorphicMatrixEval_polynomial hAk p
  have hlimitEval' : Tendsto
      (fun k => polynomialEval
        (CrouzeixConjecture.simpleSpectrumApproximation A k) p) atTop
      (nhds (e.conformalContourMatrixEval r (fun z => p.eval z) A)) :=
    hlimitEval.congr' heq
  have hlimitPolynomial : Tendsto
      (fun k => polynomialEval
        (CrouzeixConjecture.simpleSpectrumApproximation A k) p) atTop
      (nhds (polynomialEval A p)) := by
    simpa only [polynomialEval] using
      ((p.continuous_aeval.tendsto A).comp
        (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A))
  exact tendsto_nhds_unique hlimitEval' hlimitPolynomial

/-- The common simple-spectrum holomorphic evaluations converge to the
conformal-contour value of an arbitrary finite matrix. -/
theorem tendsto_simpleSpectrumHolomorphicEval_conformal
    {n : ℕ} [Nonempty (Fin n)] {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Tendsto (CrouzeixConjecture.simpleSpectrumHolomorphicEval A f) atTop
      (nhds (e.conformalContourMatrixEval r f A)) := by
  have hWA' : CrouzeixConjecture.numericalRange A ⊆
      conformalInnerDomain e r := by
    simpa [numericalRange_eq_radialNumericalRange] using hWA
  have hinsideGeneric : ∀ᶠ k in atTop,
      CrouzeixConjecture.numericalRange
        (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
          conformalInnerDomain e r :=
    CrouzeixConjecture.eventually_simpleSpectrumApproximation_numericalRange_subset_open
      A B.domain_open hWA'
  have hinside : ∀ᶠ k in atTop,
      numericalRange (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
        conformalInnerDomain e r := by
    simpa [numericalRange_eq_radialNumericalRange] using hinsideGeneric
  let S : Set (CMatrix n) :=
    {M : CMatrix n | numericalRange M ⊆ conformalInnerDomain e r}
  have hwithin : Tendsto (CrouzeixConjecture.simpleSpectrumApproximation A) atTop
      (nhdsWithin A S) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (CrouzeixConjecture.simpleSpectrumApproximation A)
      (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A) hinside
  have hcontinuous : ContinuousOn f (closure (conformalInnerDomain e r)) :=
    hf.continuousOn.mono (e.closure_conformalInnerDomain_subset B)
  have hlimit : Tendsto
      (fun k => e.conformalContourMatrixEval r f
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) atTop
      (nhds (e.conformalContourMatrixEval r f A)) :=
    ((e.continuousOn_conformalContourMatrixEval B hcontinuous) A hWA).tendsto.comp
      hwithin
  have heq :
      (fun k => e.conformalContourMatrixEval r f
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) =ᶠ[atTop]
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A f := by
    filter_upwards [hinside] with k hk
    let hAk := CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
      (CrouzeixConjecture.simpleSpectrumApproximation A k)
      (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k)
    simpa [CrouzeixConjecture.simpleSpectrumHolomorphicEval,
      diagonalHolomorphicMatrixEval, hAk] using
      (e.conformalContourMatrixEval_eq_diagonalMatrixEval B hf
        (CrouzeixConjecture.simpleSpectrumApproximation A k) hAk hk)
  exact hlimit.congr' heq

/-- The conformal-contour calculus preserves pointwise products. -/
theorem conformalContourMatrixEval_mul
    {n : ℕ} (hn : 0 < n) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    e.conformalContourMatrixEval r (fun z => f z * g z) A =
      e.conformalContourMatrixEval r f A *
        e.conformalContourMatrixEval r g A := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hfLimit := e.tendsto_simpleSpectrumHolomorphicEval_conformal
    B hf A hWA
  have hgLimit := e.tendsto_simpleSpectrumHolomorphicEval_conformal
    B hg A hWA
  have hmulLimit := e.tendsto_simpleSpectrumHolomorphicEval_conformal
    B (hf.mul hg) A hWA
  have hpointwise :
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A (f * g) =
        fun k =>
          CrouzeixConjecture.simpleSpectrumHolomorphicEval A f k *
            CrouzeixConjecture.simpleSpectrumHolomorphicEval A g k := by
    funext k
    simpa only [Pi.mul_apply] using diagonalHolomorphicMatrixEval_mul
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k))
      f g
  rw [hpointwise] at hmulLimit
  exact tendsto_nhds_unique hmulLimit (hfLimit.mul hgLimit)

@[simp]
theorem conformalContourMatrixEval_one
    {n : ℕ} (hn : 0 < n) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    e.conformalContourMatrixEval r (fun _ => 1) A = 1 := by
  simpa using e.conformalContourMatrixEval_polynomial hn B A hWA
    (1 : Polynomial ℂ)

/-- The conformal-contour calculus preserves natural powers. -/
theorem conformalContourMatrixEval_pow
    {n : ℕ} (hn : 0 < n) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (m : ℕ) :
    e.conformalContourMatrixEval r (fun z => f z ^ m) A =
      e.conformalContourMatrixEval r f A ^ m := by
  induction m with
  | zero => simpa using e.conformalContourMatrixEval_one hn B A hWA
  | succ m ih =>
      calc
        e.conformalContourMatrixEval r (fun z => f z ^ (m + 1)) A =
            e.conformalContourMatrixEval r (fun z => f z ^ m * f z) A := by
          apply congrArg (fun h : ℂ → ℂ => e.conformalContourMatrixEval r h A)
          funext z
          rw [pow_succ]
        _ = e.conformalContourMatrixEval r (fun z => f z ^ m) A *
              e.conformalContourMatrixEval r f A :=
          e.conformalContourMatrixEval_mul hn B (hf.pow m) hf A hWA
        _ = e.conformalContourMatrixEval r f A ^ (m + 1) := by
          rw [ih, pow_succ]

/-- Two holomorphic functions of the same matrix commute in the conformal
contour calculus. -/
theorem conformalContourMatrixEval_comm
    {n : ℕ} (hn : 0 < n) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    e.conformalContourMatrixEval r f A *
        e.conformalContourMatrixEval r g A =
      e.conformalContourMatrixEval r g A *
        e.conformalContourMatrixEval r f A := by
  rw [← e.conformalContourMatrixEval_mul hn B hf hg A hWA]
  rw [← e.conformalContourMatrixEval_mul hn B hg hf A hWA]
  congr 1
  funext z
  exact mul_comm _ _

/-! ## A fixed-contour norm bound -/

/-- The elementary calculus constant of one conformal circle and one
matrix.  It is the integral of the norm of the fixed resolvent kernel; in
particular it is independent of the scalar function being evaluated. -/
def conformalCalculusConstant {n : ℕ} (r : ℝ) (A : CMatrix n) : ℝ :=
  ∫ x : CrouzeixConjecture.ContourParameter,
    ‖e.conformalContourKernel r A x.1‖
      ∂CrouzeixConjecture.contourParameterMeasure

theorem conformalCalculusConstant_nonneg {n : ℕ}
    (r : ℝ) (A : CMatrix n) :
    0 ≤ e.conformalCalculusConstant r A := by
  exact integral_nonneg fun _ => norm_nonneg _

/-- The analytic kernel on a fixed conformal circle is Bochner integrable
whenever that circle surrounds the numerical range. -/
theorem integrable_conformalContourKernel {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Integrable (fun x : CrouzeixConjecture.ContourParameter =>
      e.conformalContourKernel r A x.1)
      CrouzeixConjecture.contourParameterMeasure := by
  apply CrouzeixConjecture.integrable_of_continuous_compact
  exact (e.continuous_conformalContourKernel B A hWA).comp
    continuous_subtype_val

/-- A fixed conformal circle gives a uniform norm estimate for every
continuous boundary value.  This is a coarse contour estimate, not a
Crouzeix spectral-set estimate. -/
theorem norm_conformalContourMatrixEval_le
    {n : ℕ} {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (h : ℂ → ℂ)
    (hh : ContinuousOn h (closure (conformalInnerDomain e r)))
    (M : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖h (conformalCirclePoint e r t)‖ ≤ M) :
    ‖e.conformalContourMatrixEval r h A‖ ≤
      M * e.conformalCalculusConstant r A := by
  let kernel : CrouzeixConjecture.ContourParameter → CMatrix n :=
    fun x => e.conformalContourKernel r A x.1
  have hkernel : Integrable kernel
      CrouzeixConjecture.contourParameterMeasure :=
    e.integrable_conformalContourKernel B A hWA
  have hweighted : Integrable
      (fun x : CrouzeixConjecture.ContourParameter =>
        h (conformalCirclePoint e r x.1) • kernel x)
      CrouzeixConjecture.contourParameterMeasure := by
    simpa only [conformalContourIntegrand, kernel] using
      e.integrable_conformalContourIntegrand B A hWA hh
  have hkernelNorm : Integrable (fun x => ‖kernel x‖)
      CrouzeixConjecture.contourParameterMeasure := hkernel.norm
  have hmajorant : Integrable (fun x => M * ‖kernel x‖)
      CrouzeixConjecture.contourParameterMeasure := hkernelNorm.const_mul M
  have hpointwise : ∀ᵐ x ∂CrouzeixConjecture.contourParameterMeasure,
      ‖h (conformalCirclePoint e r x.1) • kernel x‖ ≤
        M * ‖kernel x‖ := by
    filter_upwards [] with x
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound x.1 x.2) (norm_nonneg _)
  calc
    ‖e.conformalContourMatrixEval r h A‖ =
        ‖∫ x : CrouzeixConjecture.ContourParameter,
          h (conformalCirclePoint e r x.1) • kernel x
            ∂CrouzeixConjecture.contourParameterMeasure‖ := rfl
    _ ≤ ∫ x : CrouzeixConjecture.ContourParameter,
          ‖h (conformalCirclePoint e r x.1) • kernel x‖
            ∂CrouzeixConjecture.contourParameterMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : CrouzeixConjecture.ContourParameter, M * ‖kernel x‖
            ∂CrouzeixConjecture.contourParameterMeasure :=
      integral_mono_ae hweighted.norm hmajorant hpointwise
    _ = M * e.conformalCalculusConstant r A := by
      rw [integral_const_mul]
      rfl

/-! ## Uniform companion and power products -/

/-- If `f` is contractive on the conformal circle and every companion
`g m` is bounded there by three, the operators `f(A)^m g_m(A)` share one
bound independent of `m`.  This is the exact fixed-contour input used to
bound the recurrence's companion products. -/
theorem norm_comp_pow_conformalContourMatrixEval_le_three
    {n : ℕ} (hn : 0 < n) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U)
    (hg : ∀ m : ℕ, DifferentiableOn ℂ (g m) U)
    (hfBoundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖f (conformalCirclePoint e r t)‖ ≤ 1)
    (hgBoundary : ∀ (m : ℕ) (t : ℝ),
      t ∈ Icc (0 : ℝ) contourPeriod →
      ‖g m (conformalCirclePoint e r t)‖ ≤ 3)
    (m : ℕ) :
    ‖((matrixOperator (e.conformalContourMatrixEval r f A)) ^ m).comp
        (matrixOperator (e.conformalContourMatrixEval r (g m) A))‖ ≤
      3 * e.conformalCalculusConstant r A := by
  let h : ℂ → ℂ := fun z => f z ^ m * g m z
  have hh : DifferentiableOn ℂ h U := (hf.pow m).mul (hg m)
  have hhContinuous : ContinuousOn h (closure (conformalInnerDomain e r)) :=
    hh.continuousOn.mono (e.closure_conformalInnerDomain_subset B)
  have hhBoundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖h (conformalCirclePoint e r t)‖ ≤ 3 := by
    intro t ht
    rw [show h (conformalCirclePoint e r t) =
      f (conformalCirclePoint e r t) ^ m *
        g m (conformalCirclePoint e r t) from rfl,
      norm_mul, norm_pow]
    calc
      ‖f (conformalCirclePoint e r t)‖ ^ m *
          ‖g m (conformalCirclePoint e r t)‖ ≤ 1 ^ m * 3 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hfBoundary t ht) m)
          (hgBoundary m t ht) (norm_nonneg _) (by positivity)
      _ = 3 := by simp
  have heval : e.conformalContourMatrixEval r h A =
      e.conformalContourMatrixEval r f A ^ m *
        e.conformalContourMatrixEval r (g m) A := by
    calc
      e.conformalContourMatrixEval r h A =
          e.conformalContourMatrixEval r (fun z => f z ^ m) A *
            e.conformalContourMatrixEval r (g m) A := by
        simpa only [h] using
          (e.conformalContourMatrixEval_mul hn B (hf.pow m) (hg m) A hWA)
      _ = e.conformalContourMatrixEval r f A ^ m *
            e.conformalContourMatrixEval r (g m) A := by
        rw [e.conformalContourMatrixEval_pow hn B hf A hWA m]
  calc
    ‖((matrixOperator (e.conformalContourMatrixEval r f A)) ^ m).comp
        (matrixOperator (e.conformalContourMatrixEval r (g m) A))‖ =
        ‖matrixOperator
          (e.conformalContourMatrixEval r f A ^ m *
            e.conformalContourMatrixEval r (g m) A)‖ := by
      rw [matrixOperator_mul, matrixOperator_pow]
    _ = ‖e.conformalContourMatrixEval r f A ^ m *
          e.conformalContourMatrixEval r (g m) A‖ :=
      norm_matrixOperator _
    _ = ‖e.conformalContourMatrixEval r h A‖ := by rw [heval]
    _ ≤ 3 * e.conformalCalculusConstant r A :=
      e.norm_conformalContourMatrixEval_le B A hWA h hhContinuous 3 hhBoundary

end NormalizedDiskBiholomorph

end CrouzeixFormalization
