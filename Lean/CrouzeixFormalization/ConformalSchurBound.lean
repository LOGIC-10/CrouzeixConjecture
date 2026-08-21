import CrouzeixFormalization.SchurTotalDichotomy
import CrouzeixFormalization.SchurBlaschkeSequence
import CrouzeixFormalization.FiniteBlaschkeSpectralRadius
import CrouzeixFormalization.ConformalStageNormalization

/-!
# The complete conformal Schur bound

This module closes both alternatives of the Schur algorithm on a conformal
stage.  In the infinite alternative, the canonical finite-Blaschke sequence
and its zero-enclosing radii give the bound before passage to the Schur limit.
In the terminating alternative, a fixed finite Blaschke product is approached
by radial rescalings whose radii tend to one.  Positive degree is handled by
the concrete finite-Blaschke theorem; degree zero is the unimodular constant
case and is evaluated directly by the unital contour calculus.
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {K : Set ℂ} {E : ConvexMetricExhaustion K} {j : ℕ}

/-! ## Fixed finite Blaschke products and radial rescaling -/

/-- A finite Blaschke product with admissible zeros is a Schur function. -/
theorem isSchurFunction_finiteBlaschke {q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    IsSchurFunction (finiteBlaschke c a) := by
  constructor
  · intro z hz
    exact (hasDerivAt_finiteBlaschke c a ha
      (mem_ball_zero_iff.mp hz).le).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [mem_closedBall_zero_iff]
    exact norm_finiteBlaschke_le_one_of_mem_unitDisk c a ha hz

/-- The canonical radius sequence for repeated radial rescalings of one
fixed finite Blaschke product. -/
def fixedBlaschkeRadius {q : ℕ} (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) : ℕ → ℝ :=
  chosenBlaschkeRadius (fun _ : ℕ ↦ q) (fun _ : ℕ ↦ a)
    (fun _ : ℕ ↦ ha)

theorem fixedBlaschkeRadius_lt_one {q : ℕ} (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) (N : ℕ) :
    fixedBlaschkeRadius a ha N < 1 :=
  chosenBlaschkeRadius_lt_one (fun _ : ℕ ↦ q) (fun _ : ℕ ↦ a)
    (fun _ : ℕ ↦ ha) N

theorem norm_lt_fixedBlaschkeRadius {q : ℕ} (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) (N : ℕ) (i : Fin q) :
    ‖a i‖ < fixedBlaschkeRadius a ha N :=
  norm_lt_chosenBlaschkeRadius (fun _ : ℕ ↦ q) (fun _ : ℕ ↦ a)
    (fun _ : ℕ ↦ ha) N i

theorem tendsto_fixedBlaschkeRadius {q : ℕ} (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) :
    Tendsto (fixedBlaschkeRadius a ha) atTop (nhds 1) :=
  tendsto_chosenBlaschkeRadius (fun _ : ℕ ↦ q) (fun _ : ℕ ↦ a)
    (fun _ : ℕ ↦ ha)

/-- Radially rescaling one fixed finite Blaschke product converges uniformly
on the closed source disk of a conformal stage. -/
theorem finiteBlaschke_radialRescale_tendstoUniformlyOn
    (S : ConvexMetricConformalStage E j) {q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    TendstoUniformlyOn
      (fun N z ↦ finiteBlaschke c a
        (radialRescale (fixedBlaschkeRadius a ha) N z))
      (finiteBlaschke c a) atTop (closedBall (0 : ℂ) S.radius) := by
  let t : ℝ := (S.radius + 1) / 2
  have hst : S.radius < t := by
    dsimp [t]
    linarith [S.radius_lt_one]
  have ht1 : t < 1 := by
    dsimp [t]
    linarith [S.radius_lt_one]
  have hconstant : TendstoUniformlyOn
      (fun _ : ℕ ↦ finiteBlaschke c a) (finiteBlaschke c a) atTop
      (closedBall (0 : ℂ) t) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro epsilon hepsilon
    exact Filter.Eventually.of_forall fun _ z _ ↦ by
      simpa using hepsilon
  have hcontinuous : ContinuousOn (finiteBlaschke c a)
      (closedBall (0 : ℂ) t) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact (hasDerivAt_finiteBlaschke c a ha
      ((mem_closedBall_zero_iff.mp hz).trans ht1.le)).continuousAt
  exact tendstoUniformlyOn_comp_radialRescale
    (tendsto_fixedBlaschkeRadius a ha) S.radius_pos.le hst
    hconstant hcontinuous

/-- The contour evaluations of radially rescaled copies of one fixed finite
Blaschke product converge to the unscaled conformal pullback. -/
theorem conformalContourMatrixEval_fixedBlaschke_tendsto
    (S : ConvexMetricConformalStage E j) {n q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius) :
    Tendsto
      (fun N ↦ S.biholomorph.conformalContourMatrixEval S.radius
        (conformalScaledFiniteBlaschke S.biholomorph
          (fixedBlaschkeRadius a ha N) c a) A)
      atTop
      (nhds (S.biholomorph.conformalContourMatrixEval S.radius
        (conformalSchurPullback S.biholomorph (finiteBlaschke c a)) A)) := by
  have hscalar := finiteBlaschke_radialRescale_tendstoUniformlyOn S c a ha
  have hrhoLarge : ∀ᶠ N in atTop,
      S.radius < fixedBlaschkeRadius a ha N :=
    (tendsto_order.1 (tendsto_fixedBlaschkeRadius a ha)).1
      S.radius S.radius_lt_one
  rw [Metric.tendsto_atTop]
  intro epsilon hepsilon
  let C : ℝ := S.biholomorph.conformalCalculusConstant S.radius A
  have hC : 0 ≤ C :=
    S.biholomorph.conformalCalculusConstant_nonneg S.radius A
  have hCplus : 0 < C + 1 := by linarith
  let delta : ℝ := epsilon / (C + 1)
  have hdelta : 0 < delta := div_pos hepsilon hCplus
  have hscalarEventually :=
    (Metric.tendstoUniformlyOn_iff.mp hscalar) delta hdelta
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hscalarEventually
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hrhoLarge
  refine ⟨max N₁ N₂, fun N hNmax ↦ ?_⟩
  have hN : ∀ z ∈ closedBall (0 : ℂ) S.radius,
      dist (finiteBlaschke c a z)
        (finiteBlaschke c a
          (radialRescale (fixedBlaschkeRadius a ha) N z)) < delta :=
    hN₁ N ((le_max_left N₁ N₂).trans hNmax)
  have hNrho : S.radius < fixedBlaschkeRadius a ha N :=
    hN₂ N ((le_max_right N₁ N₂).trans hNmax)
  let BN : ConformalCircleBoundaryData S.biholomorph
      (fixedBlaschkeRadius a ha N) :=
    S.biholomorph.conformalCircleBoundaryData
      (S.radius_pos.trans hNrho)
      (fixedBlaschkeRadius_lt_one a ha N)
      isOpen_interior (E.convex j).interior
  have hlimitContinuous :=
    S.biholomorph.continuousOn_conformalSchurPullback S.boundaryData
      (isSchurFunction_finiteBlaschke c a ha)
  have happDifferentiable : DifferentiableOn ℂ
      (conformalScaledFiniteBlaschke S.biholomorph
        (fixedBlaschkeRadius a ha N) c a)
      (interior (E.carrier j)) :=
    differentiableOn_conformalScaledFiniteBlaschke S.biholomorph BN c a
      (norm_lt_fixedBlaschkeRadius a ha N)
  have happContinuous : ContinuousOn
      (conformalScaledFiniteBlaschke S.biholomorph
        (fixedBlaschkeRadius a ha N) c a)
      (closure (conformalInnerDomain S.biholomorph S.radius)) :=
    happDifferentiable.continuousOn.mono
      (S.biholomorph.closure_conformalInnerDomain_subset S.boundaryData)
  have hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖conformalScaledFiniteBlaschke S.biholomorph
          (fixedBlaschkeRadius a ha N) c a
          (conformalCirclePoint S.biholomorph S.radius t) -
        conformalSchurPullback S.biholomorph (finiteBlaschke c a)
          (conformalCirclePoint S.biholomorph S.radius t)‖ ≤ delta := by
    intro t _
    have hpoint := hN (circleMap 0 S.radius t)
      (circleMap_mem_closedBall 0 S.radius_pos.le t)
    have hcircle : circleMap 0 S.radius t ∈ ball (0 : ℂ) 1 :=
      NormalizedDiskBiholomorph.circleMap_mem_unitDisk
        S.radius_pos S.radius_lt_one t
    rw [S.biholomorph.conformalSchurPullback_conformalCirclePoint
      S.boundaryData]
    unfold conformalScaledFiniteBlaschke
    rw [conformalCirclePoint, S.biholomorph.phi_psi hcircle]
    simpa only [radialRescale, dist_eq_norm, norm_sub_rev] using hpoint.le
  have hmatrix :
      ‖S.biholomorph.conformalContourMatrixEval S.radius
          (conformalScaledFiniteBlaschke S.biholomorph
            (fixedBlaschkeRadius a ha N) c a) A -
        S.biholomorph.conformalContourMatrixEval S.radius
          (conformalSchurPullback S.biholomorph (finiteBlaschke c a)) A‖ ≤
        delta * C := by
    rw [← S.biholomorph.conformalContourMatrixEval_sub
      S.boundaryData A hWA happContinuous hlimitContinuous]
    exact S.biholomorph.norm_conformalContourMatrixEval_le
      S.boundaryData A hWA
      (fun z ↦ conformalScaledFiniteBlaschke S.biholomorph
          (fixedBlaschkeRadius a ha N) c a z -
        conformalSchurPullback S.biholomorph (finiteBlaschke c a) z)
      (happContinuous.sub hlimitContinuous) delta hboundary
  have hdeltaC : delta * C < epsilon := by
    calc
      delta * C < delta * (C + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one C) hdelta
      _ = epsilon := by
        dsimp [delta]
        field_simp [hCplus.ne']
  simpa only [dist_eq_norm] using hmatrix.trans_lt hdeltaC

/-- The complete constant-two estimate for the conformal pullback of a
positive-degree finite Blaschke product.  The source circles used in the
proof are constructed from the stage itself and are not hypotheses. -/
theorem norm_conformalSchurPullback_finiteBlaschke_le_two
    (S : ConvexMetricConformalStage E j) {n q : ℕ} [NeZero n]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (hq : 0 < q) (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius) :
    ‖S.biholomorph.conformalContourMatrixEval S.radius
      (conformalSchurPullback S.biholomorph (finiteBlaschke c a)) A‖ ≤ 2 := by
  have hrhoLarge : ∀ᶠ N in atTop,
      S.radius < fixedBlaschkeRadius a ha N :=
    (tendsto_order.1 (tendsto_fixedBlaschkeRadius a ha)).1
      S.radius S.radius_lt_one
  have hfinite : ∀ᶠ N in atTop,
      ‖S.biholomorph.conformalContourMatrixEval S.radius
        (conformalScaledFiniteBlaschke S.biholomorph
          (fixedBlaschkeRadius a ha N) c a) A‖ ≤ 2 := by
    filter_upwards [hrhoLarge] with N hNrho
    let BN : ConformalCircleBoundaryData S.biholomorph
        (fixedBlaschkeRadius a ha N) :=
      S.biholomorph.conformalCircleBoundaryData
        (S.radius_pos.trans hNrho)
        (fixedBlaschkeRadius_lt_one a ha N)
        isOpen_interior (E.convex j).interior
    exact norm_conformalScaledFiniteBlaschke_innerContourEval_le_two_of_pos
      S.biholomorph S.boundaryData BN hNrho c a hq
      (norm_lt_fixedBlaschkeRadius a ha N) A hWA
  have heval := conformalContourMatrixEval_fixedBlaschke_tendsto
    S c a ha A hWA
  exact le_of_tendsto
    (continuous_norm.continuousAt.tendsto.comp heval) hfinite

/-! ## The total Schur dichotomy -/

/-- The zero-stage terminating branch is a unimodular constant and hence
has contour-calculus norm one. -/
theorem norm_conformalSchurPullback_le_two_of_eqOn_unimodular_const
    (S : ConvexMetricConformalStage E j) {n : ℕ} [NeZero n]
    (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius)
    {f : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1)
    (hfu : EqOn (Function.const ℂ u) f (ball 0 1)) :
    ‖S.biholomorph.conformalContourMatrixEval S.radius
      (conformalSchurPullback S.biholomorph f) A‖ ≤ 2 := by
  have heval : S.biholomorph.conformalContourMatrixEval S.radius
      (conformalSchurPullback S.biholomorph f) A =
      S.biholomorph.conformalContourMatrixEval S.radius (fun _ ↦ u) A := by
    apply S.biholomorph.conformalContourMatrixEval_congr_boundary
    intro t
    rw [S.biholomorph.conformalSchurPullback_conformalCirclePoint
      S.boundaryData]
    exact (hfu (NormalizedDiskBiholomorph.circleMap_mem_unitDisk
      S.radius_pos S.radius_lt_one t)).symm
  have hconst : S.biholomorph.conformalContourMatrixEval S.radius
      (fun _ : ℂ ↦ u) A = u • (1 : CMatrix n) := by
    calc
      S.biholomorph.conformalContourMatrixEval S.radius
          (fun _ : ℂ ↦ u) A =
          S.biholomorph.conformalContourMatrixEval S.radius
            (fun z : ℂ ↦ u * (fun _ : ℂ ↦ 1) z) A := by
        congr 1
        funext z
        simp
      _ = u • S.biholomorph.conformalContourMatrixEval S.radius
          (fun _ : ℂ ↦ 1) A :=
        S.biholomorph.conformalContourMatrixEval_const_mul u
          (fun _ : ℂ ↦ 1) A
      _ = u • (1 : CMatrix n) := by
        rw [S.biholomorph.conformalContourMatrixEval_one
          (NeZero.pos n) S.boundaryData A hWA]
  rw [heval, hconst, norm_smul, hu, norm_one, mul_one]
  norm_num

/-- **Complete conformal Schur bound.**  Every Schur function has
constant-two matrix norm on a conformal stage containing the numerical range.
All finite-Blaschke, spectral-radius, limiting, terminating, and constant
branches are discharged internally. -/
theorem norm_conformalSchurPullback_eval_le_two
    (S : ConvexMetricConformalStage E j) {n : ℕ} [NeZero n]
    (A : CMatrix n)
    (hWA : numericalRange A ⊆
      conformalInnerDomain S.biholomorph S.radius)
    {f : ℂ → ℂ} (hf : IsSchurFunction f) :
    ‖S.biholomorph.conformalContourMatrixEval S.radius
      (conformalSchurPullback S.biholomorph f) A‖ ≤ 2 := by
  rcases schurChain_all_or_exact_terminal_approximation hf with
      hall | ⟨N, u, hterm, hu, hexact⟩
  · let D : SchurBlaschkeSequenceData f :=
      chosenSchurBlaschkeSequence hall
    have hrhoLarge : ∀ᶠ N in atTop, S.radius < D.rho N :=
      (tendsto_order.1 D.tendsto_rho).1 S.radius S.radius_lt_one
    have hNpos : ∀ᶠ N : ℕ in atTop, 0 < N :=
      eventually_atTop.2 ⟨1, fun N hN ↦ Nat.zero_lt_of_lt hN⟩
    have hfinite : ∀ᶠ N in atTop,
        ‖S.biholomorph.conformalContourMatrixEval S.radius
          (conformalScaledFiniteBlaschke S.biholomorph
            (D.rho N) (D.c N) (D.a N)) A‖ ≤ 2 := by
      filter_upwards [hrhoLarge, hNpos] with N hNrho hN
      let BN : ConformalCircleBoundaryData S.biholomorph (D.rho N) :=
        S.biholomorph.conformalCircleBoundaryData
          (S.radius_pos.trans hNrho) (D.rho_lt_one N)
          isOpen_interior (E.convex j).interior
      have hq : 0 < D.q N := by
        rw [D.q_eq N]
        exact hN
      exact norm_conformalScaledFiniteBlaschke_innerContourEval_le_two_of_pos
        S.biholomorph S.boundaryData BN hNrho (D.c N) (D.a N) hq
        (D.norm_zero_lt_rho N) A hWA
    exact D.norm_conformalContourMatrixEval_le_two_of_eventually_finiteBlaschke
      S.biholomorph S.boundaryData A hWA hall hfinite
  · by_cases hNzero : N = 0
    · subst N
      simpa only [schurApproximation_zero] using
        norm_conformalSchurPullback_le_two_of_eqOn_unimodular_const
          S A hWA hu hexact
    · obtain ⟨q, c, a, hqN, ha, happ⟩ :=
        schurApproximation_eq_finiteBlaschke hterm.1 hu
      have hq : 0 < q := by
        rw [hqN]
        exact Nat.pos_of_ne_zero hNzero
      have hbound := norm_conformalSchurPullback_finiteBlaschke_le_two
        S c a ha hq A hWA
      have heval : S.biholomorph.conformalContourMatrixEval S.radius
          (conformalSchurPullback S.biholomorph f) A =
          S.biholomorph.conformalContourMatrixEval S.radius
            (conformalSchurPullback S.biholomorph
              (finiteBlaschke c a)) A := by
        apply S.biholomorph.conformalContourMatrixEval_congr_boundary
        intro t
        rw [S.biholomorph.conformalSchurPullback_conformalCirclePoint
          S.boundaryData,
          S.biholomorph.conformalSchurPullback_conformalCirclePoint
            S.boundaryData]
        have hz : circleMap 0 S.radius t ∈ ball (0 : ℂ) 1 :=
          NormalizedDiskBiholomorph.circleMap_mem_unitDisk
            S.radius_pos S.radius_lt_one t
        calc
          f (circleMap 0 S.radius t) =
              schurApproximation f u N (circleMap 0 S.radius t) :=
            (hexact hz).symm
          _ = finiteBlaschke c a (circleMap 0 S.radius t) :=
            happ _ (mem_ball_zero_iff.mp hz).le
      rw [heval]
      exact hbound

end CrouzeixFormalization
