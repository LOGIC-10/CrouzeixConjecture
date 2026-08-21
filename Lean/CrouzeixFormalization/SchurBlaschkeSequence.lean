import CrouzeixFormalization.SchurFiniteBlaschkeIdentification
import CrouzeixFormalization.FiniteBlaschkeRadiusSelection
import CrouzeixFormalization.ScaledSchurConformalReduction
import CrouzeixFormalization.ConformalFiberMoments

/-!
# Canonical finite-Blaschke sequences for Schur approximation

This module packages the exact finite-Blaschke identification of every
terminal-`1` Schur approximant together with a canonical sequence of source
radii.  Every selected radius strictly encloses all zeros, and the radii tend
to one.  Consequently, after conformal rescaling, the abstract Schur
approximant and the concrete finite Blaschke product agree exactly wherever
the rescaled conformal coordinate belongs to the closed unit disc.
-/

noncomputable section

open Complex Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

/-- The exact finite-Blaschke data attached to one terminal-`1` Schur
approximant. -/
structure SchurBlaschkeStage (f : ℂ → ℂ) (N : ℕ) where
  q : ℕ
  c : Circle
  a : Fin q → ℂ
  degree_eq : q = N
  zeros : BlaschkeZeros a
  approximation_eq : ∀ z : ℂ, ‖z‖ ≤ 1 →
    schurApproximation f 1 N z = finiteBlaschke c a z

/-- Existence of exact finite-Blaschke data at every Schur stage. -/
theorem nonempty_schurBlaschkeStage {f : ℂ → ℂ} {N : ℕ}
    (hchain : SchurChain f N) : Nonempty (SchurBlaschkeStage f N) := by
  obtain ⟨q, c, a, hq, ha, heq⟩ :=
    schurApproximation_eq_finiteBlaschke (u := (1 : ℂ)) hchain (by norm_num)
  exact ⟨⟨q, c, a, hq, ha, heq⟩⟩

/-- A canonical classical choice of exact finite-Blaschke data at one stage. -/
def chosenSchurBlaschkeStage {f : ℂ → ℂ} {N : ℕ}
    (hchain : SchurChain f N) : SchurBlaschkeStage f N :=
  Classical.choice (nonempty_schurBlaschkeStage hchain)

/-- A stagewise exact finite-Blaschke representation of all terminal-`1`
Schur approximants. -/
structure SchurBlaschkeSequenceData (f : ℂ → ℂ) where
  stage : ∀ N : ℕ, SchurBlaschkeStage f N

/-- The canonical sequence selected from a compatible family of Schur
chains. -/
def chosenSchurBlaschkeSequence {f : ℂ → ℂ}
    (hchain : ∀ N : ℕ, SchurChain f N) : SchurBlaschkeSequenceData f where
  stage N := chosenSchurBlaschkeStage (hchain N)

namespace SchurBlaschkeSequenceData

variable {f : ℂ → ℂ} (D : SchurBlaschkeSequenceData f)

/-- The degree family of a packaged Blaschke sequence. -/
def q (N : ℕ) : ℕ := (D.stage N).q

/-- The unimodular constant family of a packaged Blaschke sequence. -/
def c (N : ℕ) : Circle := (D.stage N).c

/-- The zero family of a packaged Blaschke sequence. -/
def a (N : ℕ) : Fin (D.q N) → ℂ := (D.stage N).a

theorem q_eq (N : ℕ) : D.q N = N := (D.stage N).degree_eq

theorem blaschkeZeros (N : ℕ) : BlaschkeZeros (D.a N) :=
  (D.stage N).zeros

theorem schurApproximation_eq (N : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    schurApproximation f 1 N z = finiteBlaschke (D.c N) (D.a N) z :=
  (D.stage N).approximation_eq z hz

/-- The canonical radius strictly enclosing the zeros of stage `N`. -/
def rho (N : ℕ) : ℝ :=
  chosenBlaschkeRadius D.q D.a D.blaschkeZeros N

theorem radiusFloor_lt_rho (N : ℕ) :
    blaschkeRadiusFloor N < D.rho N :=
  blaschkeRadiusFloor_lt_chosenBlaschkeRadius D.q D.a D.blaschkeZeros N

theorem radiusFloor_pos (N : ℕ) : 0 < blaschkeRadiusFloor N := by
  have hden : (1 : ℝ) < ((N + 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < N + 2 by omega)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hden)

theorem rho_pos (N : ℕ) : 0 < D.rho N :=
  (radiusFloor_pos N).trans (D.radiusFloor_lt_rho N)

theorem rho_lt_one (N : ℕ) : D.rho N < 1 :=
  chosenBlaschkeRadius_lt_one D.q D.a D.blaschkeZeros N

theorem norm_zero_lt_rho (N : ℕ) (i : Fin (D.q N)) :
    ‖D.a N i‖ < D.rho N :=
  norm_lt_chosenBlaschkeRadius D.q D.a D.blaschkeZeros N i

theorem tendsto_rho : Tendsto D.rho atTop (nhds 1) :=
  tendsto_chosenBlaschkeRadius D.q D.a D.blaschkeZeros

/-- After conformal rescaling, the selected Schur approximant is exactly the
selected finite Blaschke product at every point whose rescaled conformal
coordinate lies in the closed unit disc. -/
theorem scaledConformalSchurApproximation_eq_conformalScaledFiniteBlaschke
    {U : Set ℂ} {center : ℂ}
    (e : NormalizedDiskBiholomorph U center) (N : ℕ) {z : ℂ}
    (hz : ‖e.phi z / (D.rho N : ℂ)‖ ≤ 1) :
    scaledConformalSchurApproximation e f D.rho N z =
      conformalScaledFiniteBlaschke e (D.rho N) (D.c N) (D.a N) z := by
  unfold scaledConformalSchurApproximation conformalScaledFiniteBlaschke
  exact D.schurApproximation_eq N hz

/-- On a fixed conformal circle strictly inside the selected source radius,
the two scalar functions agree at every contour point. -/
theorem scaledConformalSchurApproximation_eq_on_conformalCircle
    {U : Set ℂ} {center : ℂ}
    (e : NormalizedDiskBiholomorph U center) {s : ℝ}
    (B : ConformalCircleBoundaryData e s) (N : ℕ)
    (hsrho : s < D.rho N) (t : ℝ) :
    scaledConformalSchurApproximation e f D.rho N
        (conformalCirclePoint e s t) =
      conformalScaledFiniteBlaschke e (D.rho N) (D.c N) (D.a N)
        (conformalCirclePoint e s t) := by
  apply D.scaledConformalSchurApproximation_eq_conformalScaledFiniteBlaschke
  have hcircle : circleMap 0 s t ∈ ball (0 : ℂ) 1 :=
    NormalizedDiskBiholomorph.circleMap_mem_unitDisk
      B.radius_pos B.radius_lt_one t
  have hrhoPos : 0 < D.rho N := B.radius_pos.trans hsrho
  rw [conformalCirclePoint, e.phi_psi hcircle, norm_div,
    norm_circleMap_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos B.radius_pos, abs_of_pos hrhoPos]
  exact (div_le_one hrhoPos).2 hsrho.le

/-- The conformal-contour matrix evaluations are therefore literally equal
whenever the fixed contour radius is below the selected zero-enclosing
radius.  No contour-independence principle is used here: equality follows by
pointwise equality of the two boundary integrands. -/
theorem conformalContourMatrixEval_scaled_eq_finiteBlaschke
    {U : Set ℂ} {center : ℂ}
    (e : NormalizedDiskBiholomorph U center) {n : ℕ} {s : ℝ}
    (B : ConformalCircleBoundaryData e s) (A : CMatrix n) (N : ℕ)
    (hsrho : s < D.rho N) :
    e.conformalContourMatrixEval s
        (scaledConformalSchurApproximation e f D.rho N) A =
      e.conformalContourMatrixEval s
        (conformalScaledFiniteBlaschke e (D.rho N) (D.c N) (D.a N)) A := by
  unfold NormalizedDiskBiholomorph.conformalContourMatrixEval
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun x ↦ by
    unfold NormalizedDiskBiholomorph.conformalContourIntegrand
    change
      scaledConformalSchurApproximation e f D.rho N
          (conformalCirclePoint e s x.1) • e.conformalContourKernel s A x.1 =
        conformalScaledFiniteBlaschke e (D.rho N) (D.c N) (D.a N)
          (conformalCirclePoint e s x.1) • e.conformalContourKernel s A x.1
    rw [D.scaledConformalSchurApproximation_eq_on_conformalCircle
      e B N hsrho x.1]

/-- On every fixed inner contour, the abstract and concrete contour
evaluations agree from some stage onward. -/
theorem eventually_conformalContourMatrixEval_scaled_eq_finiteBlaschke
    {U : Set ℂ} {center : ℂ}
    (e : NormalizedDiskBiholomorph U center) {n : ℕ} {s : ℝ}
    (B : ConformalCircleBoundaryData e s) (A : CMatrix n) :
    ∀ᶠ N in atTop,
      e.conformalContourMatrixEval s
          (scaledConformalSchurApproximation e f D.rho N) A =
        e.conformalContourMatrixEval s
          (conformalScaledFiniteBlaschke e (D.rho N) (D.c N) (D.a N)) A := by
  have hrhoLarge : ∀ᶠ N in atTop, s < D.rho N :=
    (tendsto_order.1 D.tendsto_rho).1 s B.radius_lt_one
  filter_upwards [hrhoLarge] with N hNrho
  exact D.conformalContourMatrixEval_scaled_eq_finiteBlaschke
    e B A N hNrho

/-- An eventual sharp bound for the concrete selected finite Blaschke
products passes to the limiting conformal Schur pullback.  The passage from
concrete to abstract approximants uses the literal boundary-integral equality
proved above, rather than any unformalized contour-independence claim. -/
theorem norm_conformalContourMatrixEval_le_two_of_eventually_finiteBlaschke
    {U : Set ℂ} {center : ℂ}
    (e : NormalizedDiskBiholomorph U center) {n : ℕ} {s : ℝ}
    (B : ConformalCircleBoundaryData e s) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (hchain : ∀ N : ℕ, SchurChain f N)
    (hfinite : ∀ᶠ N in atTop,
      ‖e.conformalContourMatrixEval s
        (conformalScaledFiniteBlaschke e (D.rho N) (D.c N) (D.a N)) A‖ ≤ 2) :
    ‖e.conformalContourMatrixEval s (conformalSchurPullback e f) A‖ ≤ 2 := by
  have heq :=
    D.eventually_conformalContourMatrixEval_scaled_eq_finiteBlaschke e B A
  have habstract : ∀ᶠ N in atTop,
      ‖e.conformalContourMatrixEval s
        (scaledConformalSchurApproximation e f D.rho N) A‖ ≤ 2 := by
    filter_upwards [hfinite, heq] with N hN hEq
    rw [hEq]
    exact hN
  exact e.norm_conformalContourMatrixEval_le_of_eventually_scaledSchurApproximations
    B A hWA hchain D.tendsto_rho 2 habstract

end SchurBlaschkeSequenceData

/-- Canonical-sequence form of the finite-Blaschke reduction theorem. -/
theorem norm_conformalContourMatrixEval_le_two_of_chosenSchurBlaschkeSequence
    {U : Set ℂ} {center : ℂ}
    (e : NormalizedDiskBiholomorph U center) {n : ℕ} {s : ℝ}
    (B : ConformalCircleBoundaryData e s) (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    {f : ℂ → ℂ} (hchain : ∀ N : ℕ, SchurChain f N)
    (hfinite : ∀ᶠ N in atTop,
      ‖e.conformalContourMatrixEval s
        (conformalScaledFiniteBlaschke e
          ((chosenSchurBlaschkeSequence hchain).rho N)
          ((chosenSchurBlaschkeSequence hchain).c N)
          ((chosenSchurBlaschkeSequence hchain).a N)) A‖ ≤ 2) :
    ‖e.conformalContourMatrixEval s (conformalSchurPullback e f) A‖ ≤ 2 :=
  (chosenSchurBlaschkeSequence hchain).norm_conformalContourMatrixEval_le_two_of_eventually_finiteBlaschke
    e B A hWA hchain hfinite

end CrouzeixFormalization
