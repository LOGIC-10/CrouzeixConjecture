import CrouzeixFormalization.ScaledSchurConvergence
import CrouzeixFormalization.SchurConformalReduction

/-!
# Varying-radius Schur approximation on a conformal contour

Finite Blaschke zeros may approach the unit circle.  For the `N`-th Schur
approximant we therefore allow a separate source radius `rho N`, assumed to
tend to one and eventually larger than the fixed evaluation radius.  The
scalar varying-radius convergence theorem and the fixed conformal Cauchy
bound then give convergence of the corresponding matrix evaluations.
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {U : Set ℂ} {center : ℂ}

/-- The `N`-th terminal-`1` Schur approximant transported through the
conformal coordinate and rescaled by its own source radius. -/
def scaledConformalSchurApproximation
    (e : NormalizedDiskBiholomorph U center) (f : ℂ → ℂ)
    (rho : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  schurApproximation f 1 N (e.phi z / (rho N : ℂ))

namespace NormalizedDiskBiholomorph

variable (e : NormalizedDiskBiholomorph U center)

@[simp]
theorem scaledConformalSchurApproximation_conformalCirclePoint
    {s : ℝ} (B : ConformalCircleBoundaryData e s)
    (f : ℂ → ℂ) (rho : ℕ → ℝ) (N : ℕ) (t : ℝ) :
    scaledConformalSchurApproximation e f rho N
        (conformalCirclePoint e s t) =
      schurApproximation f 1 N
        (radialRescale rho N (circleMap 0 s t)) := by
  have hz : circleMap 0 s t ∈ ball (0 : ℂ) 1 :=
    circleMap_mem_unitDisk B.radius_pos B.radius_lt_one t
  simp [scaledConformalSchurApproximation, radialRescale,
    conformalCirclePoint, e.phi_psi hz]

/-- Once the varying source radius is larger than the fixed contour radius,
the scaled approximant is continuous on the entire closed conformal stage. -/
theorem continuousOn_scaledConformalSchurApproximation
    {s : ℝ} (B : ConformalCircleBoundaryData e s)
    {f : ℂ → ℂ} {rho : ℕ → ℝ} {N : ℕ}
    (hchain : SchurChain f N) (hsrho : s < rho N) :
    ContinuousOn (scaledConformalSchurApproximation e f rho N)
      (closure (conformalInnerDomain e s)) := by
  have hclosureU : closure (conformalInnerDomain e s) ⊆ U :=
    e.closure_conformalInnerDomain_subset B
  have hrhoPos : 0 < rho N := B.radius_pos.trans hsrho
  have hrhoNe : (rho N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hrhoPos.ne'
  have hargContinuous : ContinuousOn (fun z ↦ e.phi z / (rho N : ℂ))
      (closure (conformalInnerDomain e s)) :=
    (e.phi_differentiableOn.continuousOn.mono hclosureU).div_const _
  have hargMaps : MapsTo (fun z ↦ e.phi z / (rho N : ℂ))
      (closure (conformalInnerDomain e s)) (ball (0 : ℂ) 1) := by
    rw [B.closure_eq_image]
    rintro _ ⟨w, hw, rfl⟩
    have hwUnit : w ∈ ball (0 : ℂ) 1 :=
      closedBall_subset_ball B.radius_lt_one hw
    change e.phi (e.psi w) / (rho N : ℂ) ∈ ball (0 : ℂ) 1
    rw [e.phi_psi hwUnit, mem_ball_zero_iff, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrhoPos]
    exact (div_lt_one hrhoPos).2
      ((mem_closedBall_zero_iff.mp hw).trans_lt hsrho)
  exact (schurApproximation_isSchur hchain (by norm_num)).1.continuousOn.comp
    hargContinuous hargMaps

/-- Varying-radius Schur approximants converge after evaluation by the fixed
conformal-contour matrix calculus. -/
theorem conformalContourMatrixEval_scaledSchurApproximation_tendsto
    {n : ℕ} {s : ℝ} (B : ConformalCircleBoundaryData e s)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1)) :
    Tendsto
      (fun N ↦ e.conformalContourMatrixEval s
        (scaledConformalSchurApproximation e f rho N) A)
      atTop
      (nhds (e.conformalContourMatrixEval s
        (conformalSchurPullback e f) A)) := by
  have hscalar := scaledSchurApproximation_tendstoUniformlyOn_closedBall
    hchain hrho B.radius_pos.le B.radius_lt_one
  have hrhoLarge : ∀ᶠ N in atTop, s < rho N :=
    (tendsto_order.1 hrho).1 s B.radius_lt_one
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let C : ℝ := e.conformalCalculusConstant s A
  have hC : 0 ≤ C := e.conformalCalculusConstant_nonneg s A
  have hCplus : 0 < C + 1 := by linarith
  let delta : ℝ := epsilon / (C + 1)
  have hdelta : 0 < delta := div_pos hepsilon hCplus
  have hscalarEventually :=
    (Metric.tendstoUniformlyOn_iff.mp hscalar) delta hdelta
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hscalarEventually
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hrhoLarge
  refine ⟨max N₁ N₂, fun N hNmax ↦ ?_⟩
  have hN : ∀ z ∈ closedBall (0 : ℂ) s,
      dist (f z)
        (schurApproximation f 1 N (radialRescale rho N z)) < delta :=
    hN₁ N ((le_max_left N₁ N₂).trans hNmax)
  have hNrho : s < rho N :=
    hN₂ N ((le_max_right N₁ N₂).trans hNmax)
  have hf : IsSchurFunction f := (hchain 0).isSchur
  have hfPull := e.continuousOn_conformalSchurPullback B hf
  have happContinuous := e.continuousOn_scaledConformalSchurApproximation
    B (hchain N) hNrho
  have hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖scaledConformalSchurApproximation e f rho N
          (conformalCirclePoint e s t) -
        conformalSchurPullback e f (conformalCirclePoint e s t)‖ ≤ delta := by
    intro t _
    have hpoint := hN (circleMap 0 s t)
      (circleMap_mem_closedBall 0 B.radius_pos.le t)
    rw [e.scaledConformalSchurApproximation_conformalCirclePoint B,
      e.conformalSchurPullback_conformalCirclePoint B]
    simpa only [dist_eq_norm, norm_sub_rev] using hpoint.le
  have hmatrix :
      ‖e.conformalContourMatrixEval s
          (scaledConformalSchurApproximation e f rho N) A -
        e.conformalContourMatrixEval s (conformalSchurPullback e f) A‖ ≤
        delta * C := by
    rw [← e.conformalContourMatrixEval_sub B A hWA
      happContinuous hfPull]
    exact e.norm_conformalContourMatrixEval_le B A hWA
      (fun z ↦ scaledConformalSchurApproximation e f rho N z -
        conformalSchurPullback e f z)
      (happContinuous.sub hfPull) delta hboundary
  have hdeltaC : delta * C < epsilon := by
    calc
      delta * C < delta * (C + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one C) hdelta
      _ = epsilon := by
        dsimp [delta]
        field_simp [hCplus.ne']
  simpa only [dist_eq_norm] using hmatrix.trans_lt hdeltaC

/-- Any common norm bound for all varying-radius finite approximants passes
to the limiting Schur function. -/
theorem norm_conformalContourMatrixEval_le_of_scaledSchurApproximations
    {n : ℕ} {s : ℝ} (B : ConformalCircleBoundaryData e s)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1))
    (M : ℝ)
    (happroximants : ∀ N,
      ‖e.conformalContourMatrixEval s
        (scaledConformalSchurApproximation e f rho N) A‖ ≤ M) :
    ‖e.conformalContourMatrixEval s (conformalSchurPullback e f) A‖ ≤ M := by
  have heval := e.conformalContourMatrixEval_scaledSchurApproximation_tendsto
    B A hWA hchain hrho
  exact le_of_tendsto'
    (continuous_norm.continuousAt.tendsto.comp heval) happroximants

/-- An eventual common norm bound is enough for the varying-radius Schur
limit.  This is the form needed when the selected Blaschke radii only become
larger than the fixed evaluation contour after finitely many stages. -/
theorem norm_conformalContourMatrixEval_le_of_eventually_scaledSchurApproximations
    {n : ℕ} {s : ℝ} (B : ConformalCircleBoundaryData e s)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1))
    (M : ℝ)
    (happroximants : ∀ᶠ N in atTop,
      ‖e.conformalContourMatrixEval s
        (scaledConformalSchurApproximation e f rho N) A‖ ≤ M) :
    ‖e.conformalContourMatrixEval s (conformalSchurPullback e f) A‖ ≤ M := by
  have heval := e.conformalContourMatrixEval_scaledSchurApproximation_tendsto
    B A hWA hchain hrho
  exact le_of_tendsto
    (continuous_norm.continuousAt.tendsto.comp heval) happroximants

end NormalizedDiskBiholomorph

end CrouzeixFormalization
