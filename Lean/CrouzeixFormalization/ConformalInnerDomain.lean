import CrouzeixFormalization.ConvexDiskScaling
import CrouzeixFormalization.JordanCauchyBridge
import CrouzeixConjecture.RadialContour
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Conformal-circle boundaries of inner convex domains

For a normalized biholomorphism `psi : 𝔻 → U` and `0 < r < 1`, this file
packages the analytic curve

`t ↦ psi (r * exp (t * I))`

as a regular, positively oriented Jordan parametrization of the boundary of
the concrete open convex domain `psi '' ball 0 r`.  All arguments take place
strictly inside the unit disk; no boundary extension theorem is used.

The radial-contour API parametrizes a boundary by its *polar angle about a
fixed center*.  A conformal-circle parameter is generally not that polar
angle.  Consequently the canonical object below is an equivalent
`ConformalCircleBoundaryData`, rather than an artificial
`PositivePeriodicRadialData` whose regular reparametrization has not been
proved.
-/

noncomputable section

open Complex Filter Function Metric Set
open scoped Topology ComplexConjugate

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {U : Set ℂ} {center : ℂ}

/-- The inner domain cut out by a concentric disk in normalized conformal
coordinates. -/
def conformalInnerDomain (e : NormalizedDiskBiholomorph U center) (r : ℝ) : Set ℂ :=
  e.psi '' ball (0 : ℂ) r

/-- The conformal image of the positively oriented circle of radius `r`. -/
def conformalCirclePoint (e : NormalizedDiskBiholomorph U center)
    (r : ℝ) (t : ℝ) : ℂ :=
  e.psi (circleMap 0 r t)

/-- The push-forward of the outward radial direction. -/
def conformalCircleTransverse (e : NormalizedDiskBiholomorph U center)
    (r : ℝ) (t : ℝ) : ℂ :=
  deriv e.psi (circleMap 0 r t) * circleMap 0 r t

/-- The derivative of the conformal circle. -/
def conformalCircleTangent (e : NormalizedDiskBiholomorph U center)
    (r : ℝ) (t : ℝ) : ℂ :=
  deriv e.psi (circleMap 0 r t) * (circleMap 0 r t * I)

/-- Concrete boundary data for the conformal image of a strictly inner disk.

The pair `point_periodic`/`point_injOn_Ico` is the precise periodic Jordan
condition.  `point_hasDerivAt`, `tangent_continuous`, and `tangent_ne_zero`
give a regular `C¹` parametrization (in fact `point_analyticAt` records real
analyticity).  Positive orientation is recorded intrinsically using the
push-forward of the outward radial direction. -/
structure ConformalCircleBoundaryData
    (e : NormalizedDiskBiholomorph U center) (r : ℝ) : Prop where
  radius_pos : 0 < r
  radius_lt_one : r < 1
  domain_eq_image : conformalInnerDomain e r = e.psi '' ball (0 : ℂ) r
  domain_open : IsOpen (conformalInnerDomain e r)
  domain_convex : Convex ℝ (conformalInnerDomain e r)
  center_mem : center ∈ conformalInnerDomain e r
  closure_eq_image : closure (conformalInnerDomain e r) =
    e.psi '' closedBall (0 : ℂ) r
  point_periodic : Function.Periodic (conformalCirclePoint e r) contourPeriod
  point_endpoint : conformalCirclePoint e r contourPeriod =
    conformalCirclePoint e r 0
  point_analyticAt : ∀ t, AnalyticAt ℝ (conformalCirclePoint e r) t
  point_contDiff : ContDiff ℝ ⊤ (conformalCirclePoint e r)
  point_hasDerivAt : ∀ t, HasDerivAt (conformalCirclePoint e r)
    (conformalCircleTangent e r t) t
  tangent_continuous : Continuous (conformalCircleTangent e r)
  transverse_ne_zero : ∀ t, conformalCircleTransverse e r t ≠ 0
  tangent_ne_zero : ∀ t, conformalCircleTangent e r t ≠ 0
  point_injOn_Ico : InjOn (conformalCirclePoint e r) (Ico 0 contourPeriod)
  frontier_eq_range : frontier (conformalInnerDomain e r) =
    range (conformalCirclePoint e r)
  point_mapsTo_frontier : MapsTo (conformalCirclePoint e r) univ
    (frontier (conformalInnerDomain e r))
  positive_orientation : ∀ t, 0 <
    (conj (conformalCircleTransverse e r t) *
      conformalCircleTangent e r t).im

namespace NormalizedDiskBiholomorph

variable (e : NormalizedDiskBiholomorph U center)

theorem psi_injOn_unitDisk : InjOn e.psi (ball (0 : ℂ) 1) := by
  intro z hz w hw hzw
  rw [← e.phi_psi hz, ← e.phi_psi hw, hzw]

theorem circleMap_mem_unitDisk {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    circleMap 0 r t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_circleMap_zero]
  simpa only [abs_of_pos hr0] using hr1

theorem conformalCirclePoint_periodic (r : ℝ) :
    Function.Periodic (conformalCirclePoint e r) contourPeriod := by
  intro t
  apply congrArg e.psi
  simpa only [contourPeriod] using periodic_circleMap 0 r t

theorem conformalCirclePoint_endpoint (r : ℝ) :
    conformalCirclePoint e r contourPeriod = conformalCirclePoint e r 0 := by
  simpa using (e.conformalCirclePoint_periodic r 0)

theorem conformalCirclePoint_analyticAt {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (t : ℝ) :
    AnalyticAt ℝ (conformalCirclePoint e r) t := by
  have hw : circleMap 0 r t ∈ ball (0 : ℂ) 1 :=
    circleMap_mem_unitDisk hr0 hr1 t
  have hpsi : AnalyticAt ℂ e.psi (circleMap 0 r t) :=
    (e.psi_differentiableOn.analyticOnNhd isOpen_ball) _ hw
  have hcircle : AnalyticAt ℝ (circleMap 0 r) t :=
    analyticOnNhd_circleMap 0 r t (mem_univ t)
  simpa only [conformalCirclePoint, Function.comp_apply] using
    hpsi.restrictScalars.comp hcircle

theorem conformalCirclePoint_contDiff {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) : ContDiff ℝ ⊤ (conformalCirclePoint e r) := by
  rw [contDiff_iff_contDiffAt]
  exact fun t => (e.conformalCirclePoint_analyticAt hr0 hr1 t).contDiffAt

theorem conformalCirclePoint_hasDerivAt {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (conformalCirclePoint e r) (conformalCircleTangent e r t) t := by
  have hw : circleMap 0 r t ∈ ball (0 : ℂ) 1 :=
    circleMap_mem_unitDisk hr0 hr1 t
  have hpsi : HasDerivAt e.psi (deriv e.psi (circleMap 0 r t))
      (circleMap 0 r t) :=
    (e.psi_differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hw)).hasDerivAt
  convert hpsi.scomp t (hasDerivAt_circleMap 0 r t) using 1
  simp [conformalCircleTangent, smul_eq_mul, mul_comm]

theorem conformalCircleTangent_eq_I_mul_transverse (r t : ℝ) :
    conformalCircleTangent e r t = I * conformalCircleTransverse e r t := by
  simp only [conformalCircleTangent, conformalCircleTransverse]
  ring

theorem conformalCircleTransverse_ne_zero {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (t : ℝ) :
    conformalCircleTransverse e r t ≠ 0 := by
  have hw : circleMap 0 r t ∈ ball (0 : ℂ) 1 :=
    circleMap_mem_unitDisk hr0 hr1 t
  have hderiv : deriv e.psi (circleMap 0 r t) ≠ 0 :=
    deriv_ne_zero_of_inj isOpen_ball e.psi_differentiableOn
      e.psi_injOn_unitDisk hw
  have hcircle : circleMap 0 r t ≠ 0 := by
    exact circleMap_ne_center hr0.ne'
  exact mul_ne_zero hderiv hcircle

theorem conformalCircleTangent_ne_zero {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (t : ℝ) :
    conformalCircleTangent e r t ≠ 0 := by
  rw [e.conformalCircleTangent_eq_I_mul_transverse]
  exact mul_ne_zero I_ne_zero (e.conformalCircleTransverse_ne_zero hr0 hr1 t)

/-- The pushed-forward radial direction followed by the tangent gives the
positive complex orientation.  This is the intrinsic orientation certificate
that does not require choosing a polar-angle parametrization about `center`. -/
theorem conformalCircle_positive_orientation {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (t : ℝ) :
    0 < (conj (conformalCircleTransverse e r t) *
      conformalCircleTangent e r t).im := by
  let v := conformalCircleTransverse e r t
  have hv : v ≠ 0 := e.conformalCircleTransverse_ne_zero hr0 hr1 t
  have him : (conj v * (I * v)).im = normSq v := by
    rw [show conj v * (I * v) = I * (conj v * v) by ring]
    rw [← normSq_eq_conj_mul_self]
    simp
  rw [e.conformalCircleTangent_eq_I_mul_transverse]
  rw [him]
  exact normSq_pos.mpr hv

theorem conformalCircleTangent_continuous {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    Continuous (conformalCircleTangent e r) := by
  have hcircle_maps : MapsTo (circleMap 0 r) univ (ball (0 : ℂ) 1) := by
    intro t _
    exact circleMap_mem_unitDisk hr0 hr1 t
  have hderiv_cont : Continuous
      (fun t : ℝ => deriv e.psi (circleMap 0 r t)) :=
    (e.psi_differentiableOn.deriv isOpen_ball).continuousOn.comp_continuous
      (differentiable_circleMap 0 r).continuous (fun t => hcircle_maps (mem_univ t))
  exact hderiv_cont.mul
    ((differentiable_circleMap 0 r).continuous.mul continuous_const)

theorem conformalCirclePoint_injOn_Ico {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    InjOn (conformalCirclePoint e r) (Ico 0 contourPeriod) := by
  intro t ht s hs hts
  apply injOn_circleMap_of_abs_sub_le' hr0.ne' (by simp [contourPeriod]) ht hs
  apply e.psi_injOn_unitDisk
    (circleMap_mem_unitDisk hr0 hr1 t) (circleMap_mem_unitDisk hr0 hr1 s)
  exact hts

theorem conformalCirclePoint_range {r : ℝ} (hr0 : 0 < r) :
    range (conformalCirclePoint e r) = e.psi '' sphere (0 : ℂ) r := by
  rw [show range (conformalCirclePoint e r) = e.psi '' range (circleMap 0 r) by
    exact range_comp e.psi (circleMap 0 r)]
  rw [range_circleMap, abs_of_pos hr0]

theorem conformalInnerDomain_eq_inter_preimage {r : ℝ} (hr : r < 1) :
    conformalInnerDomain e r = U ∩ e.phi ⁻¹' ball (0 : ℂ) r := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.le hw
    exact ⟨e.psi_mapsTo hw1, by simpa only [mem_preimage, e.phi_psi hw1]⟩
  · rintro ⟨hzU, hzphi⟩
    have hzphi1 : e.phi z ∈ ball (0 : ℂ) 1 :=
      ball_subset_ball hr.le hzphi
    refine ⟨e.phi z, hzphi, ?_⟩
    exact e.psi_phi hzU

theorem conformalInnerDomain_isOpen {r : ℝ} (hr : r < 1)
    (hUopen : IsOpen U) : IsOpen (conformalInnerDomain e r) := by
  rw [e.conformalInnerDomain_eq_inter_preimage hr]
  exact e.phi_differentiableOn.continuousOn.isOpen_inter_preimage
    hUopen isOpen_ball

theorem conformalInnerDomain_convex {r : ℝ} (hr : r < 1)
    (hUconvex : Convex ℝ U) : Convex ℝ (conformalInnerDomain e r) :=
  e.convex_image_ball hr hUconvex

theorem center_mem_conformalInnerDomain {r : ℝ} (hr0 : 0 < r) :
    center ∈ conformalInnerDomain e r := by
  refine ⟨0, mem_ball_self hr0, ?_⟩
  exact e.psi_zero

theorem closure_conformalInnerDomain {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    closure (conformalInnerDomain e r) =
      e.psi '' closedBall (0 : ℂ) r := by
  have hclosed_subset : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr1
  have hpsi_cont : ContinuousOn e.psi (closedBall (0 : ℂ) r) :=
    e.psi_differentiableOn.continuousOn.mono hclosed_subset
  apply Subset.antisymm
  · exact closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall (x := (0 : ℂ)) (r := r)).image_of_continuousOn
        hpsi_cont).isClosed
  · rintro _ ⟨z, hz, rfl⟩
    have hz1 : z ∈ ball (0 : ℂ) 1 := hclosed_subset hz
    have hzclosure : z ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball 0 hr0.ne']
      exact hz
    exact (e.psi_differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hz1)).continuousAt.continuousWithinAt
        |>.mem_closure_image hzclosure

theorem conformalCirclePoint_not_mem_innerDomain {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (t : ℝ) :
    conformalCirclePoint e r t ∉ conformalInnerDomain e r := by
  rintro ⟨z, hz, heq⟩
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
  have hcircle1 : circleMap 0 r t ∈ ball (0 : ℂ) 1 :=
    circleMap_mem_unitDisk hr0 hr1 t
  have hinput : circleMap 0 r t = z :=
    e.psi_injOn_unitDisk hcircle1 hz1 heq.symm
  exact circleMap_notMem_ball 0 r t (hinput ▸ hz)

theorem conformalCirclePoint_mem_closure_innerDomain {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    conformalCirclePoint e r t ∈ closure (conformalInnerDomain e r) := by
  rw [e.closure_conformalInnerDomain hr0 hr1]
  exact ⟨circleMap 0 r t, circleMap_mem_closedBall 0 hr0.le t, rfl⟩

theorem frontier_conformalInnerDomain {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hUopen : IsOpen U) :
    frontier (conformalInnerDomain e r) =
      range (conformalCirclePoint e r) := by
  rw [(e.conformalInnerDomain_isOpen hr1 hUopen).frontier_eq,
    e.closure_conformalInnerDomain hr0 hr1]
  ext z
  constructor
  · rintro ⟨⟨w, hwclosed, rfl⟩, hnot⟩
    have hnot_ball : w ∉ ball (0 : ℂ) r := by
      intro hw
      exact hnot ⟨w, hw, rfl⟩
    have hwnorm_le : ‖w‖ ≤ r := by
      simpa only [mem_closedBall_zero_iff] using hwclosed
    have hwnorm_ge : r ≤ ‖w‖ := le_of_not_gt
      (by simpa only [mem_ball_zero_iff] using hnot_ball)
    have hwsphere : w ∈ sphere (0 : ℂ) |r| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr0]
      exact le_antisymm hwnorm_le hwnorm_ge
    rw [← range_circleMap] at hwsphere
    rcases hwsphere with ⟨t, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨⟨circleMap 0 r t, circleMap_mem_closedBall 0 hr0.le t, rfl⟩,
      e.conformalCirclePoint_not_mem_innerDomain hr0 hr1 t⟩

theorem conformalCirclePoint_mapsTo_frontier {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hUopen : IsOpen U) :
    MapsTo (conformalCirclePoint e r) univ
      (frontier (conformalInnerDomain e r)) := by
  intro t _
  rw [e.frontier_conformalInnerDomain hr0 hr1 hUopen]
  exact mem_range_self t

/-- Every strictly inner conformal disk has a regular analytic, positively
oriented periodic Jordan boundary, and its interior is the concrete convex
domain `psi '' ball 0 r`. -/
def conformalCircleBoundaryData {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hUopen : IsOpen U) (hUconvex : Convex ℝ U) :
    ConformalCircleBoundaryData e r where
  radius_pos := hr0
  radius_lt_one := hr1
  domain_eq_image := rfl
  domain_open := e.conformalInnerDomain_isOpen hr1 hUopen
  domain_convex := e.conformalInnerDomain_convex hr1 hUconvex
  center_mem := e.center_mem_conformalInnerDomain hr0
  closure_eq_image := e.closure_conformalInnerDomain hr0 hr1
  point_periodic := e.conformalCirclePoint_periodic r
  point_endpoint := e.conformalCirclePoint_endpoint r
  point_analyticAt := e.conformalCirclePoint_analyticAt hr0 hr1
  point_contDiff := e.conformalCirclePoint_contDiff hr0 hr1
  point_hasDerivAt := e.conformalCirclePoint_hasDerivAt hr0 hr1
  tangent_continuous := e.conformalCircleTangent_continuous hr0 hr1
  transverse_ne_zero := e.conformalCircleTransverse_ne_zero hr0 hr1
  tangent_ne_zero := e.conformalCircleTangent_ne_zero hr0 hr1
  point_injOn_Ico := e.conformalCirclePoint_injOn_Ico hr0 hr1
  frontier_eq_range := e.frontier_conformalInnerDomain hr0 hr1 hUopen
  point_mapsTo_frontier := e.conformalCirclePoint_mapsTo_frontier hr0 hr1 hUopen
  positive_orientation := e.conformalCircle_positive_orientation hr0 hr1

end NormalizedDiskBiholomorph

end CrouzeixFormalization
