import CrouzeixFormalization.SchurApproximation
import CrouzeixFormalization.ConformalContourCalculus

/-!
# Schur approximation on a fixed conformal contour

This module transports the terminal-`1` finite Schur approximation from a
closed source subdisc to the corresponding conformal circle.  Continuity of
the fixed-contour Bochner integral then passes a uniform matrix norm bound to
the limiting Schur function.
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {U : Set ℂ} {center : ℂ}

/-- Pull a scalar function on the unit disc back to the target domain using
the normalized conformal coordinate. -/
def conformalSchurPullback
    (e : NormalizedDiskBiholomorph U center) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => f (e.phi z)

/-- The terminal-`1`, order-`N` Schur approximant, viewed on the target
domain through the conformal coordinate. -/
def conformalSchurApproximation
    (e : NormalizedDiskBiholomorph U center) (f : ℂ → ℂ) (N : ℕ) : ℂ → ℂ :=
  conformalSchurPullback e (schurApproximation f 1 N)

namespace NormalizedDiskBiholomorph

variable (e : NormalizedDiskBiholomorph U center)

@[simp]
theorem conformalSchurPullback_conformalCirclePoint
    {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (f : ℂ → ℂ) (t : ℝ) :
    conformalSchurPullback e f (conformalCirclePoint e r t) =
      f (circleMap 0 r t) := by
  rw [conformalSchurPullback, conformalCirclePoint]
  rw [e.phi_psi]
  exact circleMap_mem_unitDisk B.radius_pos B.radius_lt_one t

theorem continuousOn_conformalSchurPullback
    {r : ℝ} (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : IsSchurFunction f) :
    ContinuousOn (conformalSchurPullback e f)
      (closure (conformalInnerDomain e r)) := by
  have hclosureU : closure (conformalInnerDomain e r) ⊆ U :=
    e.closure_conformalInnerDomain_subset B
  exact hf.1.continuousOn.comp
    (e.phi_differentiableOn.continuousOn.mono hclosureU)
    (e.phi_mapsTo.mono hclosureU subset_rfl)

/-- The fixed conformal-contour evaluation is additive on continuous scalar
boundary data. -/
theorem conformalContourMatrixEval_sub
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f g : ℂ → ℂ}
    (hf : ContinuousOn f (closure (conformalInnerDomain e r)))
    (hg : ContinuousOn g (closure (conformalInnerDomain e r))) :
    e.conformalContourMatrixEval r (fun z => f z - g z) A =
      e.conformalContourMatrixEval r f A -
        e.conformalContourMatrixEval r g A := by
  have hfInt := e.integrable_conformalContourIntegrand B A hWA hf
  have hgInt := e.integrable_conformalContourIntegrand B A hWA hg
  unfold conformalContourMatrixEval
  rw [← integral_sub hfInt hgInt]
  apply integral_congr_ae
  filter_upwards with x
  simp only [conformalContourIntegrand, sub_smul]

/-- A uniform scalar error on the closed source disc controls the difference
of the two conformal-contour matrix evaluations by the fixed calculus
constant. -/
theorem norm_conformalContourMatrixEval_pullback_sub_le
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f g : ℂ → ℂ} (hf : IsSchurFunction f) (hg : IsSchurFunction g)
    (M : ℝ)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) r, ‖f z - g z‖ ≤ M) :
    ‖e.conformalContourMatrixEval r (conformalSchurPullback e f) A -
        e.conformalContourMatrixEval r (conformalSchurPullback e g) A‖ ≤
      M * e.conformalCalculusConstant r A := by
  have hfpull := e.continuousOn_conformalSchurPullback B hf
  have hgpull := e.continuousOn_conformalSchurPullback B hg
  rw [← e.conformalContourMatrixEval_sub B A hWA hfpull hgpull]
  apply e.norm_conformalContourMatrixEval_le B A hWA
    (fun z => conformalSchurPullback e f z - conformalSchurPullback e g z)
    (hfpull.sub hgpull) M
  intro t _
  simp only [e.conformalSchurPullback_conformalCirclePoint B]
  exact hbound (circleMap 0 r t) (circleMap_mem_closedBall 0 B.radius_pos.le t)

/-- The terminal-`1` Schur approximants converge uniformly after transport to
the fixed conformal circle.  This is derived from the closed-source-disc
theorem, rather than stored as an additional convergence hypothesis. -/
theorem conformalSchurApproximation_tendstoUniformlyOn_circle
    {r : ℝ} (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N) :
    TendstoUniformlyOn
      (fun N => conformalSchurApproximation e f N)
      (conformalSchurPullback e f) atTop
      (range (conformalCirclePoint e r)) := by
  have hsource := schurApproximation_one_tendstoUniformlyOn_closedBall
    hchain B.radius_pos.le B.radius_lt_one
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  have heventually :=
    (Metric.tendstoUniformlyOn_iff.mp hsource) epsilon hepsilon
  filter_upwards [heventually] with N hN
  intro z hz
  obtain ⟨t, rfl⟩ := hz
  simp only [conformalSchurApproximation,
    e.conformalSchurPullback_conformalCirclePoint B]
  exact hN (circleMap 0 r t)
    (circleMap_mem_closedBall 0 B.radius_pos.le t)

/-- On a fixed conformal inner domain, conformal-contour matrix evaluation of
the terminal-`1` Schur approximants converges to evaluation of the limiting
Schur function. -/
theorem conformalContourMatrixEval_schurApproximation_tendsto
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N) :
    Tendsto
      (fun N => e.conformalContourMatrixEval r
        (conformalSchurApproximation e f N) A)
      atTop
      (nhds (e.conformalContourMatrixEval r
        (conformalSchurPullback e f) A)) := by
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let C : ℝ := e.conformalCalculusConstant r A
  have hC : 0 ≤ C := e.conformalCalculusConstant_nonneg r A
  have hCplus : 0 < C + 1 := by linarith
  let delta : ℝ := epsilon / (C + 1)
  have hdelta : 0 < delta := div_pos hepsilon hCplus
  have huniform :=
    e.conformalSchurApproximation_tendstoUniformlyOn_circle B hchain
  have heventually :=
    (Metric.tendstoUniformlyOn_iff.mp huniform) delta hdelta
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp heventually
  refine ⟨N0, fun N hN => ?_⟩
  have hf : IsSchurFunction f := (hchain 0).isSchur
  have happ : IsSchurFunction (schurApproximation f 1 N) :=
    schurApproximation_isSchur (hchain N) (by norm_num)
  have hfPull := e.continuousOn_conformalSchurPullback B hf
  have happPull := e.continuousOn_conformalSchurPullback B happ
  have hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖conformalSchurApproximation e f N (conformalCirclePoint e r t) -
          conformalSchurPullback e f (conformalCirclePoint e r t)‖ ≤ delta := by
    intro t _
    have ht := hN0 N hN (conformalCirclePoint e r t) ⟨t, rfl⟩
    simpa only [dist_eq_norm, norm_sub_rev] using ht.le
  have hmatrix :
      ‖e.conformalContourMatrixEval r (conformalSchurApproximation e f N) A -
          e.conformalContourMatrixEval r (conformalSchurPullback e f) A‖ ≤
        delta * C := by
    change
      ‖e.conformalContourMatrixEval r
          (conformalSchurPullback e (schurApproximation f 1 N)) A -
          e.conformalContourMatrixEval r (conformalSchurPullback e f) A‖ ≤
        delta * C
    rw [← e.conformalContourMatrixEval_sub B A hWA happPull hfPull]
    exact e.norm_conformalContourMatrixEval_le B A hWA
      (fun z => conformalSchurApproximation e f N z -
        conformalSchurPullback e f z)
      (happPull.sub hfPull) delta hboundary
  have hdeltaC : delta * C < epsilon := by
    calc
      delta * C < delta * (C + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one C) hdelta
      _ = epsilon := by
        dsimp [delta]
        field_simp [hCplus.ne']
  simpa only [dist_eq_norm] using hmatrix.trans_lt hdeltaC

/-- Any common closed norm bound for all terminal-`1` conformal Schur
approximants passes to the limiting conformal-contour matrix evaluation. -/
theorem norm_conformalContourMatrixEval_le_of_schurApproximations
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    (M : ℝ)
    (happroximants : ∀ N,
      ‖e.conformalContourMatrixEval r
        (conformalSchurApproximation e f N) A‖ ≤ M) :
    ‖e.conformalContourMatrixEval r (conformalSchurPullback e f) A‖ ≤ M := by
  have heval := e.conformalContourMatrixEval_schurApproximation_tendsto
    B A hWA hchain
  exact le_of_tendsto'
    (continuous_norm.continuousAt.tendsto.comp heval) happroximants

/-- Route-specific Schur reduction on a fixed conformal inner domain: if
every terminal-`1` finite Schur approximant has conformal-contour matrix norm
at most `2`, then the limiting Schur function has the same bound. -/
theorem norm_conformalContourMatrixEval_le_two_of_schurApproximations
    {n : ℕ} {r : ℝ} (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    (happroximants : ∀ N,
      ‖e.conformalContourMatrixEval r
        (conformalSchurApproximation e f N) A‖ ≤ 2) :
    ‖e.conformalContourMatrixEval r (conformalSchurPullback e f) A‖ ≤ 2 :=
  e.norm_conformalContourMatrixEval_le_of_schurApproximations
    B A hWA hchain 2 happroximants

end NormalizedDiskBiholomorph

end CrouzeixFormalization
