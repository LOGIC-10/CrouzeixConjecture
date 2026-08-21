import CrouzeixFormalization.RegularConvexGeometry
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Analytic convex exhaustion: the quantitative reduction

This module isolates the local planar regularization theorem at the exact
strength needed to construct the nested outer exhaustion in the Crouzeix
argument.  The important point is that the missing input is *local*: at each
positive scale one only has to put one analytic, positively curved convex body
between two explicit parallel bodies.  A dyadic choice then automatically
gives nesting, Hausdorff convergence, support-function convergence, and
convergence of compact suprema.

The file also gives a precise Lean definition of a real-analytic boundary
parametrized by its unit supporting normal and with strictly positive radius
of curvature.  It proves from geometric Hahn--Banach that a compact convex
set is exactly the intersection of its angular support half-planes, and that
adding a constant to the support function gives exactly the metric parallel
body.  No existence theorem is postulated.  The predicate
`HasFiniteTrigPositiveSupportRegularizations` isolates the single classical
convex-geometry theorem still absent from Mathlib: positive-kernel smoothing
produces a finite trigonometric support function whose canonical curve
globally realizes a strictly positively curved boundary.
-/

noncomputable section

open Filter Set
open scoped Topology ComplexConjugate Real

namespace CrouzeixFormalization

/-! ## Dyadic scales -/

/-- Dyadic radii are used because the inner parallel body at one stage is
exactly the outer parallel body at the next stage. -/
def dyadicOuterRadius (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n

@[simp]
theorem dyadicOuterRadius_zero : dyadicOuterRadius 0 = 1 := by
  simp [dyadicOuterRadius]

@[simp]
theorem dyadicOuterRadius_succ (n : ℕ) :
    dyadicOuterRadius (n + 1) = dyadicOuterRadius n / 2 := by
  simp [dyadicOuterRadius, pow_succ, div_eq_mul_inv]

theorem dyadicOuterRadius_pos (n : ℕ) : 0 < dyadicOuterRadius n := by
  unfold dyadicOuterRadius
  positivity

theorem dyadicOuterRadius_tendsto_zero :
    Tendsto dyadicOuterRadius atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyadicOuterRadius_antitone : Antitone dyadicOuterRadius := by
  apply antitone_nat_of_succ_le
  intro n
  rw [dyadicOuterRadius_succ]
  nlinarith [dyadicOuterRadius_pos n]

/-! ## A precise analytic positive-curvature boundary predicate -/

/-- The positively oriented unit tangent corresponding to the angular unit
normal. -/
def angularTangent (theta : ℝ) : ℂ :=
  angularNormal theta * Complex.I

@[simp]
theorem norm_angularTangent (theta : ℝ) : ‖angularTangent theta‖ = 1 := by
  simp [angularTangent, norm_angularNormal]

theorem angularNormal_eq_circleMap (theta : ℝ) :
    angularNormal theta = circleMap 0 1 theta := by
  simp [angularNormal, circleMap]

/-- The angular normal is real analytic. -/
theorem analyticOnNhd_angularNormal :
    AnalyticOnNhd ℝ angularNormal Set.univ := by
  rw [show angularNormal = circleMap 0 1 by
    funext theta
    exact angularNormal_eq_circleMap theta]
  exact analyticOnNhd_circleMap 0 1

/-- Differentiating the unit normal rotates it by a positive right angle. -/
theorem hasDerivAt_angularNormal (theta : ℝ) :
    HasDerivAt angularNormal (angularTangent theta) theta := by
  rw [show angularNormal = circleMap 0 1 by
    funext phi
    exact angularNormal_eq_circleMap phi]
  simpa [angularTangent, angularNormal, circleMap] using
    (hasDerivAt_circleMap 0 1 theta)

/-- The angular tangent is real analytic. -/
theorem analyticOnNhd_angularTangent :
    AnalyticOnNhd ℝ angularTangent Set.univ := by
  intro theta _
  exact (analyticOnNhd_angularNormal theta (Set.mem_univ theta)).mul
    analyticAt_const

/-- Differentiating the tangent gives minus the normal. -/
theorem hasDerivAt_angularTangent (theta : ℝ) :
    HasDerivAt angularTangent (-angularNormal theta) theta := by
  simpa [angularTangent, mul_assoc] using
    (hasDerivAt_angularNormal theta).mul_const Complex.I

/-- Differentiating an angular oriented coordinate in its normal variable
replaces the normal by the angular tangent. -/
theorem hasDerivAt_orientedCoordinate_angularNormal (z : ℂ) (theta : ℝ) :
    HasDerivAt (fun phi ↦ orientedCoordinate (angularNormal phi) z)
      (orientedCoordinate (angularTangent theta) z) theta := by
  have hconst : HasDerivAt (fun _ : ℝ ↦ innerSL ℝ z)
      (0 : ℂ →L[ℝ] ℝ) theta := hasDerivAt_const theta _
  have happ := hconst.clm_apply (hasDerivAt_angularNormal theta)
  convert happ using 1 <;>
    simp [innerSL_apply_apply, Complex.inner, orientedCoordinate,
      Complex.mul_re]

theorem orientedCoordinate_add (normal z w : ℂ) :
    orientedCoordinate normal (z + w) =
      orientedCoordinate normal z + orientedCoordinate normal w := by
  simp [orientedCoordinate, mul_add]

theorem orientedCoordinate_real_smul (normal z : ℂ) (a : ℝ) :
    orientedCoordinate normal (a • z) =
      a * orientedCoordinate normal z := by
  simp [orientedCoordinate, Algebra.smul_def]
  ring

/-- Scaling the normal scales its oriented coordinate. -/
theorem orientedCoordinate_normal_real_smul (normal z : ℂ) (a : ℝ) :
    orientedCoordinate (a • normal) z =
      a * orientedCoordinate normal z := by
  simp [orientedCoordinate, Algebra.smul_def]
  ring

@[simp]
theorem orientedCoordinate_self_unit (normal : ℂ)
    (hnormal : ‖normal‖ = 1) :
    orientedCoordinate normal normal = 1 := by
  have hstep := orientedCoordinate_add_smul_unit normal 0 1 hnormal
  simpa [orientedCoordinate] using hstep

@[simp]
theorem orientedCoordinate_angularTangent (theta : ℝ) :
    orientedCoordinate (angularNormal theta) (angularTangent theta) = 0 := by
  simp [orientedCoordinate, angularTangent]
  ring

/-- The coordinates in the angular normal and tangent determine a planar
point. -/
theorem eq_of_orientedCoordinate_angularNormal_tangent_eq
    {z w : ℂ} {theta : ℝ}
    (hnormal : orientedCoordinate (angularNormal theta) z =
      orientedCoordinate (angularNormal theta) w)
    (htangent : orientedCoordinate (angularTangent theta) z =
      orientedCoordinate (angularTangent theta) w) :
    z = w := by
  let q : ℂ := star (angularNormal theta) * (z - w)
  have hnormal_zero : orientedCoordinate (angularNormal theta) (z - w) = 0 := by
    rw [orientedCoordinate, mul_sub, Complex.sub_re]
    exact sub_eq_zero.mpr hnormal
  have htangent_zero : orientedCoordinate (angularTangent theta) (z - w) = 0 := by
    rw [orientedCoordinate, mul_sub, Complex.sub_re]
    exact sub_eq_zero.mpr htangent
  have hq_re : q.re = 0 := by
    exact hnormal_zero
  have hq_im : q.im = 0 := by
    simpa [q, angularTangent, orientedCoordinate, star_mul,
      Complex.mul_re, mul_assoc] using htangent_zero
  have hq : q = 0 := by
    apply Complex.ext
    · simpa using hq_re
    · simpa using hq_im
  have hnormal_ne : angularNormal theta ≠ 0 := by
    intro hzero
    have := norm_angularNormal theta
    rw [hzero, norm_zero] at this
    norm_num at this
  have hdiff : z - w = 0 :=
    (mul_eq_zero.mp hq).resolve_left (star_ne_zero.mpr hnormal_ne)
  exact sub_eq_zero.mp hdiff

/-- The complex vector representing a real continuous linear functional on
the plane. -/
def normalOfRealFunctional (f : StrongDual ℝ ℂ) : ℂ :=
  (f 1 : ℂ) + (f Complex.I : ℂ) * Complex.I

/-- Riesz representation in the concrete real plane `ℂ`: every real
continuous linear functional is an oriented coordinate. -/
theorem orientedCoordinate_normalOfRealFunctional
    (f : StrongDual ℝ ℂ) (z : ℂ) :
    orientedCoordinate (normalOfRealFunctional f) z = f z := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul]
  simp [normalOfRealFunctional, orientedCoordinate, Algebra.smul_def]
  ring

/-! ## Support-function bodies and their canonical curves -/

/-- Intersection of the oriented support half-planes prescribed by `h`. -/
def angularSupportBody (h : ℝ → ℝ) : Set ℂ :=
  {z | ∀ theta, orientedCoordinate (angularNormal theta) z ≤ h theta}

@[simp]
theorem mem_angularSupportBody {h : ℝ → ℝ} {z : ℂ} :
    z ∈ angularSupportBody h ↔
      ∀ theta, orientedCoordinate (angularNormal theta) z ≤ h theta :=
  Iff.rfl

theorem angularSupportBody_isClosed (h : ℝ → ℝ) :
    IsClosed (angularSupportBody h) := by
  rw [show angularSupportBody h =
      ⋂ theta : ℝ,
        orientedCoordinate (angularNormal theta) ⁻¹' Set.Iic (h theta) by
    ext z
    simp [angularSupportBody]]
  exact isClosed_iInter fun theta ↦
    isClosed_Iic.preimage (continuous_orientedCoordinate (angularNormal theta))

theorem angularSupportBody_convex (h : ℝ → ℝ) :
    Convex ℝ (angularSupportBody h) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab theta
  rw [orientedCoordinate_add, orientedCoordinate_real_smul,
    orientedCoordinate_real_smul]
  calc
    a * orientedCoordinate (angularNormal theta) x +
        b * orientedCoordinate (angularNormal theta) y ≤
      a * h theta + b * h theta :=
        add_le_add (mul_le_mul_of_nonneg_left (hx theta) ha)
          (mul_le_mul_of_nonneg_left (hy theta) hb)
    _ = h theta := by rw [← add_mul, hab, one_mul]

/-- A nonempty compact convex set is exactly the intersection of its angular
support half-planes.  This is the planar support-function representation,
proved here directly from geometric Hahn--Banach and the concrete real Riesz
representation above. -/
theorem angularSupportBody_angularSupportFunction_eq
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) :
    angularSupportBody (angularSupportFunction K) = K := by
  apply Set.Subset.antisymm
  · intro z hz
    by_contra hzK
    obtain ⟨f, u, hfu, huz⟩ :=
      geometric_hahn_banach_closed_point hconvex hK.isClosed hzK
    let normal : ℂ := normalOfRealFunctional f
    have hnormal_ne : normal ≠ 0 := by
      intro hnormal
      obtain ⟨a, ha⟩ := hne
      have hfa : f a = 0 := by
        rw [← orientedCoordinate_normalOfRealFunctional f a]
        simp [normal, hnormal, orientedCoordinate]
      have hfz : f z = 0 := by
        rw [← orientedCoordinate_normalOfRealFunctional f z]
        simp [normal, hnormal, orientedCoordinate]
      linarith [hfu a ha]
    let unitNormal : ℂ := (‖normal‖⁻¹ : ℝ) • normal
    have hnormal_pos : 0 < ‖normal‖ := norm_pos_iff.mpr hnormal_ne
    have hunit_norm : ‖unitNormal‖ = 1 := by
      have h1 : ‖unitNormal‖ = ‖(‖normal‖⁻¹ : ℝ) • normal‖ := by rfl
      rw [h1, norm_smul]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hnormal_pos.le)]
      exact inv_mul_cancel₀ hnormal_pos.ne'
    have hunit_sphere : unitNormal ∈ Metric.sphere (0 : ℂ) 1 := by
      simpa [Metric.mem_sphere] using hunit_norm
    have hunit_range : unitNormal ∈ Set.range (circleMap 0 1) := by
      simpa only [range_circleMap, abs_one] using hunit_sphere
    obtain ⟨theta, htheta⟩ := hunit_range
    have hangular : angularNormal theta = unitNormal := by
      simpa [angularNormal_eq_circleMap] using htheta
    obtain ⟨a, ha, hsupp, hmax⟩ :=
      orientedSupportFunction_attained (angularNormal theta) hK hne
    have hzle : orientedCoordinate (angularNormal theta) z ≤
        orientedCoordinate (angularNormal theta) a := by
      calc
        orientedCoordinate (angularNormal theta) z ≤
            angularSupportFunction K theta := hz theta
        _ = orientedCoordinate (angularNormal theta) a := hsupp
    have hscale : normal = ‖normal‖ • angularNormal theta := by
      rw [hangular]
      simp [unitNormal, hnormal_ne]
    have hf_le : f z ≤ f a := by
      rw [← orientedCoordinate_normalOfRealFunctional f z,
        ← orientedCoordinate_normalOfRealFunctional f a]
      change orientedCoordinate normal z ≤ orientedCoordinate normal a
      rw [hscale, orientedCoordinate_normal_real_smul,
        orientedCoordinate_normal_real_smul]
      exact mul_le_mul_of_nonneg_left hzle (norm_nonneg normal)
    linarith [hfu a ha]
  · intro z hz theta
    obtain ⟨a, ha, hsupp, hmax⟩ :=
      orientedSupportFunction_attained (angularNormal theta) hK hne
    calc
      orientedCoordinate (angularNormal theta) z ≤
          orientedCoordinate (angularNormal theta) a := hmax z hz
      _ = angularSupportFunction K theta := hsupp.symm

/-- Increasing every angular support value by `r` gives exactly the closed
radius-`r` parallel body.  Thus the usual support-function regularization and
the metric outer approximation used elsewhere in the formalization are the
same construction, not merely asymptotically equivalent. -/
theorem angularSupportBody_add_radius_eq_closedOuterApproximation
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) {r : ℝ} (hr : 0 ≤ r) :
    angularSupportBody (fun theta ↦ angularSupportFunction K theta + r) =
      closedOuterApproximation K r := by
  let L := closedOuterApproximation K r
  have hLcompact : IsCompact L := closedOuterApproximation_isCompact hK r
  have hLne : L.Nonempty := closedOuterApproximation_nonempty hne r
  have hLconvex : Convex ℝ L := closedOuterApproximation_convex hconvex r
  have hfun : (fun theta ↦ angularSupportFunction K theta + r) =
      angularSupportFunction L := by
    funext theta
    exact (angularSupportFunction_closedOuterApproximation
      hK hne hr theta).symm
  rw [hfun, angularSupportBody_angularSupportFunction_eq
    hLcompact hLne hLconvex]

/-- Pointwise larger support data define a larger half-plane intersection. -/
theorem angularSupportBody_mono {h g : ℝ → ℝ}
    (hhg : ∀ theta, h theta ≤ g theta) :
    angularSupportBody h ⊆ angularSupportBody g := by
  intro z hz theta
  exact (hz theta).trans (hhg theta)

/-- Uniform upper and lower bounds by shifted support functions immediately
give the desired metric parallel-body sandwich. -/
theorem angularSupportBody_between_parallelBodies
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {h : ℝ → ℝ}
    (hlower : ∀ theta, angularSupportFunction K theta + a ≤ h theta)
    (hupper : ∀ theta, h theta ≤ angularSupportFunction K theta + b) :
    closedOuterApproximation K a ⊆ angularSupportBody h ∧
      angularSupportBody h ⊆ closedOuterApproximation K b := by
  constructor
  · rw [← angularSupportBody_add_radius_eq_closedOuterApproximation
      hK hne hconvex ha]
    exact angularSupportBody_mono hlower
  · rw [← angularSupportBody_add_radius_eq_closedOuterApproximation
      hK hne hconvex hb]
    exact angularSupportBody_mono hupper

/-- A uniform positive support gap puts the smaller parallel body in the
interior of the support body.  The proof is quantitative: the open ball of
radius `delta` about every point of the smaller body remains in all support
half-planes. -/
theorem closedOuterApproximation_subset_interior_angularSupportBody
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) {a delta : ℝ} (ha : 0 ≤ a)
    (hdelta : 0 < delta) {h : ℝ → ℝ}
    (hlower : ∀ theta,
      angularSupportFunction K theta + a + delta ≤ h theta) :
    closedOuterApproximation K a ⊆ interior (angularSupportBody h) := by
  intro x hx
  have hxbody : x ∈ angularSupportBody
      (fun theta ↦ angularSupportFunction K theta + a) := by
    rw [angularSupportBody_add_radius_eq_closedOuterApproximation
      hK hne hconvex ha]
    exact hx
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x hdelta) ?_
  intro y hy theta
  have hchange :=
    abs_orientedCoordinate_point_sub_le (angularNormal theta) y x
  rw [norm_angularNormal, one_mul] at hchange
  have hyx : ‖y - x‖ < delta := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hcoord : orientedCoordinate (angularNormal theta) y -
      orientedCoordinate (angularNormal theta) x < delta :=
    (le_abs_self _).trans_lt (hchange.trans_lt hyx)
  linarith [hxbody theta, hlower theta]

/-- The standard support-function curve `h n + h' t`. -/
def angularSupportCurve (h dh : ℝ → ℝ) (theta : ℝ) : ℂ :=
  h theta • angularNormal theta + dh theta • angularTangent theta

/-- The standard support curve lies on its prescribed supporting line. -/
theorem orientedCoordinate_angularSupportCurve (h dh : ℝ → ℝ)
    (theta : ℝ) :
    orientedCoordinate (angularNormal theta)
        (angularSupportCurve h dh theta) = h theta := by
  rw [angularSupportCurve, orientedCoordinate_add,
    orientedCoordinate_real_smul, orientedCoordinate_real_smul,
    orientedCoordinate_self_unit _ (norm_angularNormal theta),
    orientedCoordinate_angularTangent]
  ring

/-- The tangent coordinate of the canonical support curve is `h'`. -/
theorem orientedCoordinate_angularTangent_angularSupportCurve
    (h dh : ℝ → ℝ) (theta : ℝ) :
    orientedCoordinate (angularTangent theta)
      (angularSupportCurve h dh theta) = dh theta := by
  rw [angularSupportCurve, orientedCoordinate_add,
    orientedCoordinate_real_smul, orientedCoordinate_real_smul,
    orientedCoordinate_self_unit _ (norm_angularTangent theta)]
  have horth : orientedCoordinate (angularTangent theta)
      (angularNormal theta) = 0 := by
    simp [angularTangent, orientedCoordinate]
    ring
  rw [horth]
  ring

/-- Once the support curve is known to lie in the half-plane intersection,
it supplies the required oriented boundary support.  This separates the
elementary support consequence from the genuinely global realization theorem
for positive-curvature support functions. -/
theorem angularSupportBody_support
    {h dh : ℝ → ℝ} {theta : ℝ}
    (hmem : angularSupportCurve h dh theta ∈ angularSupportBody h) :
    OrientedBoundarySupport (angularSupportBody h)
      (angularNormal theta) (angularSupportCurve h dh theta) where
  convex := angularSupportBody_convex h
  point_mem := hmem
  unit_normal := norm_angularNormal theta
  coordinate_le := by
    intro z hz
    rw [orientedCoordinate_angularSupportCurve]
    exact hz theta

/-- A realized support point lies on the frontier of the support body. -/
theorem angularSupportCurve_mem_frontier
    {h dh : ℝ → ℝ} {theta : ℝ}
    (hmem : angularSupportCurve h dh theta ∈ angularSupportBody h) :
    angularSupportCurve h dh theta ∈ frontier (angularSupportBody h) := by
  rw [frontier, angularSupportBody_isClosed h |>.closure_eq]
  refine ⟨hmem, ?_⟩
  intro hinterior
  obtain ⟨epsilon, hepsilon, hball⟩ :=
    Metric.isOpen_iff.mp isOpen_interior _ hinterior
  let w := angularSupportCurve h dh theta +
    (epsilon / 2) • angularNormal theta
  have hwball : w ∈ Metric.ball (angularSupportCurve h dh theta) epsilon := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [w, norm_angularNormal, abs_of_pos hepsilon]
    linarith
  have hwbody : w ∈ angularSupportBody h :=
    interior_subset (hball hwball)
  have hwtheta := hwbody theta
  dsimp [w] at hwtheta
  rw [orientedCoordinate_add] at hwtheta
  change orientedCoordinate (angularNormal theta)
      (angularSupportCurve h dh theta) +
      orientedCoordinate (angularNormal theta)
        ((epsilon / 2) • angularNormal theta) ≤ h theta at hwtheta
  rw [orientedCoordinate_real_smul,
    orientedCoordinate_self_unit _ (norm_angularNormal theta),
    orientedCoordinate_angularSupportCurve] at hwtheta
  linarith

/-- If every prescribed support line is attained by the canonical support
curve, then the prescribed function is exactly (not just an upper bound for)
the angular support function of the resulting body. -/
theorem angularSupportFunction_angularSupportBody_eq
    {h dh : ℝ → ℝ}
    (hbounded : Bornology.IsBounded (angularSupportBody h))
    (hcurve : ∀ theta,
      angularSupportCurve h dh theta ∈ angularSupportBody h)
    (theta : ℝ) :
    angularSupportFunction (angularSupportBody h) theta = h theta := by
  have hcompact : IsCompact (angularSupportBody h) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨angularSupportBody_isClosed h, hbounded⟩
  have hne : (angularSupportBody h).Nonempty :=
    ⟨angularSupportCurve h dh 0, hcurve 0⟩
  obtain ⟨z, hz, hsupp, hmax⟩ :=
    orientedSupportFunction_attained (angularNormal theta) hcompact hne
  change orientedSupportFunction (angularSupportBody h)
    (angularNormal theta) = h theta
  rw [hsupp]
  apply le_antisymm
  · exact hz theta
  · rw [← orientedCoordinate_angularSupportCurve h dh theta]
    exact hmax (angularSupportCurve h dh theta) (hcurve theta)

/-- A differentiable support function whose canonical curve lies in its
support body has singleton exposed faces in every angular direction.  At an
equality point, the support deficit has a global minimum; its zero derivative
recovers the tangent coordinate `h'`, while equality itself recovers the
normal coordinate `h`. -/
theorem angularSupportBody_strictExposure_of_hasDerivAt
    {h dh : ℝ → ℝ}
    (hderiv : ∀ theta, HasDerivAt h (dh theta) theta)
    {theta : ℝ} {z : ℂ} (hz : z ∈ angularSupportBody h)
    (heq : orientedCoordinate (angularNormal theta) z =
      orientedCoordinate (angularNormal theta)
        (angularSupportCurve h dh theta)) :
    z = angularSupportCurve h dh theta := by
  let deficit : ℝ → ℝ := fun phi ↦
    h phi - orientedCoordinate (angularNormal phi) z
  have hdeficit_zero : deficit theta = 0 := by
    dsimp [deficit]
    rw [heq, orientedCoordinate_angularSupportCurve]
    ring
  have hlocal : IsLocalMin deficit theta := by
    apply Filter.Eventually.of_forall
    intro phi
    rw [hdeficit_zero]
    exact sub_nonneg.mpr (hz phi)
  have hdeficit_deriv : HasDerivAt deficit
      (dh theta - orientedCoordinate (angularTangent theta) z) theta := by
    exact (hderiv theta).sub
      (hasDerivAt_orientedCoordinate_angularNormal z theta)
  have hderiv_zero :
      dh theta - orientedCoordinate (angularTangent theta) z = 0 :=
    hlocal.hasDerivAt_eq_zero hdeficit_deriv
  have htangent : orientedCoordinate (angularTangent theta) z =
      orientedCoordinate (angularTangent theta)
        (angularSupportCurve h dh theta) := by
    rw [orientedCoordinate_angularTangent_angularSupportCurve]
    linarith
  exact eq_of_orientedCoordinate_angularNormal_tangent_eq heq htangent

/-- Every boundary point of a bounded support body with nonempty interior has
an angular unit supporting normal.  This is a second concrete application of
geometric Hahn--Banach: separate the open interior from the boundary point,
extend the resulting inequality to the closure, and normalize the real
functional to a point of the unit circle. -/
theorem exists_angularSupport_at_frontier
    {h : ℝ → ℝ} (hinterior : (interior (angularSupportBody h)).Nonempty)
    {z : ℂ} (hz : z ∈ frontier (angularSupportBody h)) :
    ∃ theta, OrientedBoundarySupport (angularSupportBody h)
      (angularNormal theta) z := by
  have hclosed := angularSupportBody_isClosed h
  have hconvex := angularSupportBody_convex h
  have hzpair : z ∈ angularSupportBody h ∧
      z ∉ interior (angularSupportBody h) := by
    simpa only [hclosed.frontier_eq, mem_diff] using hz
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    hconvex.interior isOpen_interior hzpair.2
  have hf_ne : f ≠ 0 := by
    intro hfzero
    obtain ⟨a, ha⟩ := hinterior
    have hlt := hf a ha
    rw [hfzero] at hlt
    simp at hlt
  have hclosure : closure (interior (angularSupportBody h)) =
      angularSupportBody h := by
    rw [hconvex.closure_interior_eq_closure_of_nonempty_interior hinterior,
      hclosed.closure_eq]
  have hbody_f : ∀ w ∈ angularSupportBody h, f w ≤ f z := by
    have hsubset : interior (angularSupportBody h) ⊆
        {w : ℂ | f w ≤ f z} := by
      intro w hw
      exact (hf w hw).le
    have hclosedHalf : IsClosed {w : ℂ | f w ≤ f z} :=
      isClosed_Iic.preimage f.continuous
    have hclosureSubset := closure_minimal hsubset hclosedHalf
    rw [hclosure] at hclosureSubset
    exact fun w hw ↦ hclosureSubset hw
  let normal : ℂ := normalOfRealFunctional f
  have hnormal_ne : normal ≠ 0 := by
    intro hnormal
    apply hf_ne
    ext w
    rw [← orientedCoordinate_normalOfRealFunctional f w]
    simp [normal, hnormal, orientedCoordinate]
  have hnormal_pos : 0 < ‖normal‖ := norm_pos_iff.mpr hnormal_ne
  let unitNormal : ℂ := (‖normal‖⁻¹ : ℝ) • normal
  have hunit_norm : ‖unitNormal‖ = 1 := by
    have h1 : ‖unitNormal‖ = ‖(‖normal‖⁻¹ : ℝ) • normal‖ := by rfl
    rw [h1, norm_smul]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hnormal_pos.le)]
    exact inv_mul_cancel₀ hnormal_pos.ne'
  have hunit_sphere : unitNormal ∈ Metric.sphere (0 : ℂ) 1 := by
    simpa [Metric.mem_sphere] using hunit_norm
  have hunit_range : unitNormal ∈ Set.range (circleMap 0 1) := by
    simpa only [range_circleMap, abs_one] using hunit_sphere
  obtain ⟨theta, htheta⟩ := hunit_range
  have hangular : angularNormal theta = unitNormal := by
    simpa [angularNormal_eq_circleMap] using htheta
  have hscale : normal = ‖normal‖ • angularNormal theta := by
    rw [hangular]
    simp [unitNormal, hnormal_ne]
  refine ⟨theta, {
    convex := hconvex
    point_mem := hzpair.1
    unit_normal := norm_angularNormal theta
    coordinate_le := ?_ }⟩
  intro w hw
  have hfw := hbody_f w hw
  rw [← orientedCoordinate_normalOfRealFunctional f w,
    ← orientedCoordinate_normalOfRealFunctional f z] at hfw
  change orientedCoordinate normal w ≤ orientedCoordinate normal z at hfw
  rw [hscale, orientedCoordinate_normal_real_smul,
    orientedCoordinate_normal_real_smul] at hfw
  exact (mul_le_mul_iff_of_pos_left hnormal_pos).mp hfw

/-- For a bounded support body with nonempty interior, attainment by the
canonical curve plus strict exposure already forces the whole frontier to be
exactly the range of that curve.  Thus boundary surjectivity is a theorem, not
an additional positive-kernel assumption. -/
theorem frontier_angularSupportBody_eq_range
    {h dh : ℝ → ℝ}
    (hinterior : (interior (angularSupportBody h)).Nonempty)
    (hcurve : ∀ theta,
      angularSupportCurve h dh theta ∈ angularSupportBody h)
    (hstrict : ∀ theta z, z ∈ angularSupportBody h →
      orientedCoordinate (angularNormal theta) z =
          orientedCoordinate (angularNormal theta)
            (angularSupportCurve h dh theta) →
        z = angularSupportCurve h dh theta) :
    frontier (angularSupportBody h) =
      Set.range (angularSupportCurve h dh) := by
  apply Set.Subset.antisymm
  · intro z hz
    obtain ⟨theta, hsupport⟩ :=
      exists_angularSupport_at_frontier hinterior hz
    have hcurve_le := hsupport.coordinate_le
      (angularSupportCurve h dh theta) (hcurve theta)
    have hz_le : orientedCoordinate (angularNormal theta) z ≤
        orientedCoordinate (angularNormal theta)
          (angularSupportCurve h dh theta) := by
      rw [orientedCoordinate_angularSupportCurve]
      exact hsupport.point_mem theta
    have heq : orientedCoordinate (angularNormal theta) z =
        orientedCoordinate (angularNormal theta)
          (angularSupportCurve h dh theta) :=
      le_antisymm hz_le hcurve_le
    exact ⟨theta, (hstrict theta z hsupport.point_mem heq).symm⟩
  · rintro z ⟨theta, rfl⟩
    exact angularSupportCurve_mem_frontier (hcurve theta)

/-! ## Finite trigonometric support functions -/

/-- A real finite trigonometric polynomial, represented by finitely many
nonnegative frequencies.  This is the output format of a finite Fejer
regularization. -/
structure FiniteTrigPolynomial where
  frequencies : Finset ℕ
  cosineCoeff : ℕ → ℝ
  sineCoeff : ℕ → ℝ

namespace FiniteTrigPolynomial

/-- One Fourier mode. -/
def term (p : FiniteTrigPolynomial) (k : ℕ) (theta : ℝ) : ℝ :=
  p.cosineCoeff k * Real.cos ((k : ℝ) * theta) +
    p.sineCoeff k * Real.sin ((k : ℝ) * theta)

/-- First derivative of one Fourier mode. -/
def firstTerm (p : FiniteTrigPolynomial) (k : ℕ) (theta : ℝ) : ℝ :=
  (k : ℝ) *
    (-p.cosineCoeff k * Real.sin ((k : ℝ) * theta) +
      p.sineCoeff k * Real.cos ((k : ℝ) * theta))

/-- Second derivative of one Fourier mode. -/
def secondTerm (p : FiniteTrigPolynomial) (k : ℕ) (theta : ℝ) : ℝ :=
  -((k : ℝ) ^ 2) *
    (p.cosineCoeff k * Real.cos ((k : ℝ) * theta) +
      p.sineCoeff k * Real.sin ((k : ℝ) * theta))

/-- Value of the finite trigonometric polynomial. -/
def eval (p : FiniteTrigPolynomial) (theta : ℝ) : ℝ :=
  ∑ k ∈ p.frequencies, p.term k theta

/-- Explicit first derivative. -/
def firstDeriv (p : FiniteTrigPolynomial) (theta : ℝ) : ℝ :=
  ∑ k ∈ p.frequencies, p.firstTerm k theta

/-- Explicit second derivative. -/
def secondDeriv (p : FiniteTrigPolynomial) (theta : ℝ) : ℝ :=
  ∑ k ∈ p.frequencies, p.secondTerm k theta

theorem hasDerivAt_term (p : FiniteTrigPolynomial) (k : ℕ)
    (theta : ℝ) :
    HasDerivAt (p.term k) (p.firstTerm k theta) theta := by
  have harg : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) theta :=
    by simpa only [id_eq, mul_one] using
      (hasDerivAt_id theta).const_mul (k : ℝ)
  have hcos := (Real.hasDerivAt_cos ((k : ℝ) * theta)).comp theta harg
  have hsin := (Real.hasDerivAt_sin ((k : ℝ) * theta)).comp theta harg
  convert (hcos.const_mul (p.cosineCoeff k)).add
    (hsin.const_mul (p.sineCoeff k)) using 1
  simp [firstTerm]
  ring

theorem hasDerivAt_firstTerm (p : FiniteTrigPolynomial) (k : ℕ)
    (theta : ℝ) :
    HasDerivAt (p.firstTerm k) (p.secondTerm k theta) theta := by
  have harg : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x) (k : ℝ) theta :=
    by simpa only [id_eq, mul_one] using
      (hasDerivAt_id theta).const_mul (k : ℝ)
  have hsin := (Real.hasDerivAt_sin ((k : ℝ) * theta)).comp theta harg
  have hcos := (Real.hasDerivAt_cos ((k : ℝ) * theta)).comp theta harg
  convert (((hsin.const_mul (-p.cosineCoeff k)).add
    (hcos.const_mul (p.sineCoeff k))).const_mul (k : ℝ)) using 1
  simp [secondTerm]
  ring

theorem hasDerivAt_eval (p : FiniteTrigPolynomial) (theta : ℝ) :
    HasDerivAt p.eval (p.firstDeriv theta) theta := by
  unfold eval firstDeriv
  exact HasDerivAt.fun_sum fun k _ ↦ p.hasDerivAt_term k theta

theorem hasDerivAt_firstDeriv (p : FiniteTrigPolynomial) (theta : ℝ) :
    HasDerivAt p.firstDeriv (p.secondDeriv theta) theta := by
  unfold firstDeriv secondDeriv
  exact HasDerivAt.fun_sum fun k _ ↦ p.hasDerivAt_firstTerm k theta

/-- Every finite trigonometric polynomial is real analytic. -/
theorem analyticAt_eval (p : FiniteTrigPolynomial) (theta : ℝ) :
    AnalyticAt ℝ p.eval theta := by
  unfold eval
  apply p.frequencies.analyticAt_fun_sum
  intro k _
  unfold term
  have harg : AnalyticAt ℝ (fun x : ℝ ↦ (k : ℝ) * x) theta :=
    analyticAt_const.mul analyticAt_id
  exact (analyticAt_const.mul (Real.analyticAt_cos.comp harg)).add
    (analyticAt_const.mul (Real.analyticAt_sin.comp harg))

theorem analyticOnNhd_eval (p : FiniteTrigPolynomial) :
    AnalyticOnNhd ℝ p.eval Set.univ := by
  intro theta _
  exact p.analyticAt_eval theta

theorem analyticAt_firstDeriv (p : FiniteTrigPolynomial) (theta : ℝ) :
    AnalyticAt ℝ p.firstDeriv theta := by
  unfold firstDeriv
  apply p.frequencies.analyticAt_fun_sum
  intro k _
  unfold firstTerm
  have harg : AnalyticAt ℝ (fun x : ℝ ↦ (k : ℝ) * x) theta :=
    analyticAt_const.mul analyticAt_id
  exact analyticAt_const.mul
    ((analyticAt_const.mul (Real.analyticAt_sin.comp harg)).add
      (analyticAt_const.mul (Real.analyticAt_cos.comp harg)))

theorem analyticOnNhd_firstDeriv (p : FiniteTrigPolynomial) :
    AnalyticOnNhd ℝ p.firstDeriv Set.univ := by
  intro theta _
  exact p.analyticAt_firstDeriv theta

theorem analyticAt_secondDeriv (p : FiniteTrigPolynomial) (theta : ℝ) :
    AnalyticAt ℝ p.secondDeriv theta := by
  unfold secondDeriv
  apply p.frequencies.analyticAt_fun_sum
  intro k _
  unfold secondTerm
  have harg : AnalyticAt ℝ (fun x : ℝ ↦ (k : ℝ) * x) theta :=
    analyticAt_const.mul analyticAt_id
  exact analyticAt_const.mul
    ((analyticAt_const.mul (Real.analyticAt_cos.comp harg)).add
      (analyticAt_const.mul (Real.analyticAt_sin.comp harg)))

theorem analyticOnNhd_secondDeriv (p : FiniteTrigPolynomial) :
    AnalyticOnNhd ℝ p.secondDeriv Set.univ := by
  intro theta _
  exact p.analyticAt_secondDeriv theta

/-- Each finite trigonometric polynomial has period `2*pi`. -/
theorem eval_periodic (p : FiniteTrigPolynomial) :
    Function.Periodic p.eval (2 * Real.pi) := by
  intro theta
  unfold eval term
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (k : ℝ) * (theta + 2 * Real.pi) =
      (k : ℝ) * theta + k * (2 * Real.pi) by
    ring]
  rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem firstDeriv_periodic (p : FiniteTrigPolynomial) :
    Function.Periodic p.firstDeriv (2 * Real.pi) := by
  intro theta
  unfold firstDeriv firstTerm
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (k : ℝ) * (theta + 2 * Real.pi) =
      (k : ℝ) * theta + k * (2 * Real.pi) by
    ring]
  rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem secondDeriv_periodic (p : FiniteTrigPolynomial) :
    Function.Periodic p.secondDeriv (2 * Real.pi) := by
  intro theta
  unfold secondDeriv secondTerm
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (k : ℝ) * (theta + 2 * Real.pi) =
      (k : ℝ) * theta + k * (2 * Real.pi) by
    ring]
  rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- The radius of curvature represented by a support function is `h+h''`. -/
def curvatureRadius (p : FiniteTrigPolynomial) (theta : ℝ) : ℝ :=
  p.eval theta + p.secondDeriv theta

theorem analyticAt_curvatureRadius (p : FiniteTrigPolynomial) (theta : ℝ) :
    AnalyticAt ℝ p.curvatureRadius theta :=
  (p.analyticAt_eval theta).add (p.analyticAt_secondDeriv theta)

/-- The curvature radius of a finite trigonometric support function is itself
real analytic. -/
theorem analyticOnNhd_curvatureRadius (p : FiniteTrigPolynomial) :
    AnalyticOnNhd ℝ p.curvatureRadius Set.univ := by
  intro theta _
  exact p.analyticAt_curvatureRadius theta

theorem curvatureRadius_periodic (p : FiniteTrigPolynomial) :
    Function.Periodic p.curvatureRadius (2 * Real.pi) := by
  intro theta
  simp only [curvatureRadius, p.eval_periodic theta,
    p.secondDeriv_periodic theta]

/-- Canonical analytic curve associated with a finite trigonometric support
function. -/
def supportCurve (p : FiniteTrigPolynomial) : ℝ → ℂ :=
  angularSupportCurve p.eval p.firstDeriv

/-- A canonical choice of an angular parameter for a boundary point.  The
fallback value is irrelevant once boundary coverage is established. -/
def boundaryAngle (p : FiniteTrigPolynomial)
    (z : {z : ℂ // z ∈ frontier (angularSupportBody p.eval)}) : ℝ :=
  by
    classical
    exact if hexists : ∃ theta, p.supportCurve theta = (z : ℂ) then
      Classical.choose hexists
    else 0

theorem supportCurve_boundaryAngle
    (p : FiniteTrigPolynomial)
    (z : {z : ℂ // z ∈ frontier (angularSupportBody p.eval)})
    (hexists : ∃ theta, p.supportCurve theta = (z : ℂ)) :
    p.supportCurve (p.boundaryAngle z) = (z : ℂ) := by
  classical
  rw [boundaryAngle, dif_pos hexists]
  exact Classical.choose_spec hexists

/-- The canonical Gauss normal obtained from the chosen boundary angle. -/
def boundaryNormal (p : FiniteTrigPolynomial) :
    {z : ℂ // z ∈ frontier (angularSupportBody p.eval)} → ℂ :=
  fun z ↦ angularNormal (p.boundaryAngle z)

theorem analyticOnNhd_supportCurve (p : FiniteTrigPolynomial) :
    AnalyticOnNhd ℝ p.supportCurve Set.univ := by
  intro theta _
  unfold supportCurve angularSupportCurve
  exact ((p.analyticAt_eval theta).smul
      (analyticOnNhd_angularNormal theta (Set.mem_univ theta))).add
    ((p.analyticAt_firstDeriv theta).smul
      (analyticOnNhd_angularTangent theta (Set.mem_univ theta)))

theorem angularNormal_periodic :
    Function.Periodic angularNormal (2 * Real.pi) := by
  rw [show angularNormal = circleMap 0 1 by
    funext theta
    exact angularNormal_eq_circleMap theta]
  exact periodic_circleMap 0 1

theorem angularTangent_periodic :
    Function.Periodic angularTangent (2 * Real.pi) := by
  intro theta
  simp only [angularTangent]
  rw [angularNormal_periodic theta]

theorem supportCurve_periodic (p : FiniteTrigPolynomial) :
    Function.Periodic p.supportCurve (2 * Real.pi) := by
  intro theta
  unfold supportCurve angularSupportCurve
  rw [p.eval_periodic theta, p.firstDeriv_periodic theta,
    angularNormal_periodic theta, angularTangent_periodic theta]

/-- The derivative of the canonical support curve is `(h+h'') t`; hence
positivity of `curvatureRadius` is exactly positive curvature. -/
theorem hasDerivAt_supportCurve (p : FiniteTrigPolynomial) (theta : ℝ) :
    HasDerivAt p.supportCurve
      (p.curvatureRadius theta • angularTangent theta) theta := by
  have hnormal := hasDerivAt_angularNormal theta
  have htangent := hasDerivAt_angularTangent theta
  have hfirst := (p.hasDerivAt_eval theta).smul hnormal
  have hsecond := (p.hasDerivAt_firstDeriv theta).smul htangent
  convert hfirst.add hsecond using 1
  simp only [curvatureRadius, add_smul, smul_neg]
  module

/-- Continuity of the canonical Gauss normal is the only field needed to
assemble the full `C1StrictConvexSupportGeometry`: unit length, support, and
strict exposure are automatic from boundary coverage and differentiability
of the finite trigonometric support function. -/
def supportGeometryOfContinuousBoundaryNormal
    (p : FiniteTrigPolynomial)
    (hinterior : (interior (angularSupportBody p.eval)).Nonempty)
    (hcurve : ∀ theta,
      p.supportCurve theta ∈ angularSupportBody p.eval)
    (hcontinuous : Continuous p.boundaryNormal) :
    C1StrictConvexSupportGeometry (angularSupportBody p.eval) := by
  have hstrict : ∀ theta z, z ∈ angularSupportBody p.eval →
      orientedCoordinate (angularNormal theta) z =
          orientedCoordinate (angularNormal theta) (p.supportCurve theta) →
        z = p.supportCurve theta := by
    intro theta z hz heq
    exact angularSupportBody_strictExposure_of_hasDerivAt
      p.hasDerivAt_eval hz heq
  have hfrontier : frontier (angularSupportBody p.eval) =
      Set.range p.supportCurve := by
    simpa only [supportCurve] using
      frontier_angularSupportBody_eq_range hinterior hcurve hstrict
  have hexists (z : {z : ℂ // z ∈ frontier
      (angularSupportBody p.eval)}) :
      ∃ theta, p.supportCurve theta = (z : ℂ) := by
    have hzrange : (z : ℂ) ∈ Set.range p.supportCurve := by
      rw [← hfrontier]
      exact z.property
    exact hzrange
  exact {
    normal := p.boundaryNormal
    continuous_normal := hcontinuous
    unit_normal := fun z ↦ norm_angularNormal (p.boundaryAngle z)
    supports := fun z ↦ by
      have hspec := p.supportCurve_boundaryAngle z (hexists z)
      have hs := angularSupportBody_support
        (hcurve (p.boundaryAngle z))
      change OrientedBoundarySupport (angularSupportBody p.eval)
        (angularNormal (p.boundaryAngle z)) (z : ℂ)
      rw [← hspec]
      exact hs
    strict_exposure := fun z w hw heq ↦ by
      have hspec := p.supportCurve_boundaryAngle z (hexists z)
      change orientedCoordinate (angularNormal (p.boundaryAngle z)) w =
        orientedCoordinate (angularNormal (p.boundaryAngle z)) (z : ℂ) at heq
      rw [← hspec] at heq
      have hwcurve : w = p.supportCurve (p.boundaryAngle z) :=
        hstrict (p.boundaryAngle z) w hw heq
      exact hwcurve.trans hspec }

end FiniteTrigPolynomial

/-- A concrete formulation of "real-analytic boundary with strictly positive
curvature" suited to support-function parametrizations.

The curve is parametrized by normal angle.  Its derivative is
`radiusOfCurvature theta` times the positively oriented unit tangent.  Thus
strict positivity of `radiusOfCurvature` is precisely strict positive
curvature.  The support and strict-exposure clauses record that the angular
normal is the outward supporting normal.  The `supportGeometry` field exposes
the global continuous normal map required by the operator-theoretic part of
the proof. -/
structure AnalyticPositiveCurvatureCertificate (L : Set ℂ) where
  curve : ℝ → ℂ
  radiusOfCurvature : ℝ → ℝ
  curve_analytic : AnalyticOnNhd ℝ curve Set.univ
  curve_periodic : Function.Periodic curve (2 * Real.pi)
  radius_analytic : AnalyticOnNhd ℝ radiusOfCurvature Set.univ
  radius_periodic : Function.Periodic radiusOfCurvature (2 * Real.pi)
  radius_pos : ∀ theta, 0 < radiusOfCurvature theta
  curve_hasDerivAt : ∀ theta,
    HasDerivAt curve
      (radiusOfCurvature theta • angularTangent theta) theta
  frontier_eq_range : frontier L = Set.range curve
  angular_support : ∀ theta,
    OrientedBoundarySupport L (angularNormal theta) (curve theta)
  angular_strict_exposure : ∀ theta z, z ∈ L →
    orientedCoordinate (angularNormal theta) z =
        orientedCoordinate (angularNormal theta) (curve theta) →
      z = curve theta
  supportGeometry : C1StrictConvexSupportGeometry L

namespace AnalyticPositiveCurvatureCertificate

variable {L : Set ℂ}

/-- Positive radius of curvature makes the analytic boundary parametrization
an immersion: its certified derivative never vanishes. -/
theorem curve_derivative_ne_zero
    (C : AnalyticPositiveCurvatureCertificate L) (theta : ℝ) :
    C.radiusOfCurvature theta • angularTangent theta ≠ 0 := by
  exact smul_ne_zero (ne_of_gt (C.radius_pos theta)) (by
    intro hzero
    have := norm_angularTangent theta
    rw [hzero, norm_zero] at this
    norm_num at this)

end AnalyticPositiveCurvatureCertificate

/-- Existence of a real-analytic, strictly positively curved support
parametrization of the boundary. -/
def AnalyticPositiveCurvatureBoundary (L : Set ℂ) : Prop :=
  Nonempty (AnalyticPositiveCurvatureCertificate L)

/-! ## One-scale sandwiches and the dyadic selection -/

/-- A regular convex body placed between the half-radius and full-radius
parallel bodies of `K`.  This is the local datum produced by the classical
Poisson/Fejer support-function regularization. -/
structure RegularConvexSandwich
    (K : Set ℂ) (regularBoundary : Set ℂ → Prop) (r : ℝ) where
  carrier : Set ℂ
  compact : IsCompact carrier
  nonempty : carrier.Nonempty
  convex : Convex ℝ carrier
  regular : regularBoundary carrier
  supportGeometry : C1StrictConvexSupportGeometry carrier
  contains_half_parallelBody :
    closedOuterApproximation K (r / 2) ⊆ interior carrier
  contained_in_parallelBody :
    carrier ⊆ closedOuterApproximation K r

/-- The irreducible one-scale output of positive finite-Fourier smoothing.

The support values lie between the `3r/4` and `r` shifts of the original
support function.  The former leaves the explicit gap `r/4` above the
half-radius parallel body.  All compactness and metric sandwich fields are
*not* included here: they are consequences proved below.  What remains is
precisely the classical global realization theorem for a finite
trigonometric support function with positive curvature. -/
structure FiniteTrigPositiveSupportRegularization
    (K : Set ℂ) (r : ℝ) where
  supportPolynomial : FiniteTrigPolynomial
  curve_mem : ∀ theta,
    supportPolynomial.supportCurve theta ∈
      angularSupportBody supportPolynomial.eval
  curvature_pos : ∀ theta,
    0 < supportPolynomial.curvatureRadius theta
  continuous_boundaryNormal :
    Continuous supportPolynomial.boundaryNormal
  support_lower : ∀ theta,
    angularSupportFunction K theta + r / 2 + r / 4 ≤
      supportPolynomial.eval theta
  support_upper : ∀ theta,
    supportPolynomial.eval theta ≤ angularSupportFunction K theta + r

/-- Fully explicit finite-Fourier data for one local sandwich.  All analytic
calculus is derived in this file; the remaining geometric construction is to
produce this data by positive-kernel smoothing of the original support
function. -/
structure FiniteTrigConvexSandwichData (K : Set ℂ) (r : ℝ) where
  supportPolynomial : FiniteTrigPolynomial
  body_bounded : Bornology.IsBounded
    (angularSupportBody supportPolynomial.eval)
  curve_mem : ∀ theta,
    supportPolynomial.supportCurve theta ∈
      angularSupportBody supportPolynomial.eval
  curvature_pos : ∀ theta,
    0 < supportPolynomial.curvatureRadius theta
  interior_nonempty :
    (interior (angularSupportBody supportPolynomial.eval)).Nonempty
  continuous_boundaryNormal :
    Continuous supportPolynomial.boundaryNormal
  contains_half_parallelBody :
    closedOuterApproximation K (r / 2) ⊆
      interior (angularSupportBody supportPolynomial.eval)
  contained_in_parallelBody :
    angularSupportBody supportPolynomial.eval ⊆
      closedOuterApproximation K r

namespace FiniteTrigPositiveSupportRegularization

variable {K : Set ℂ} {r : ℝ}

/-- The minimal positive-Fourier support realization automatically supplies
all compactness and metric fields of a sandwich. -/
def toSandwichData (R : FiniteTrigPositiveSupportRegularization K r)
    (hK : IsCompact K) (hne : K.Nonempty) (hconvex : Convex ℝ K)
    (hr : 0 < r) : FiniteTrigConvexSandwichData K r where
  supportPolynomial := R.supportPolynomial
  body_bounded := by
    apply (closedOuterApproximation_isCompact hK r).isBounded.subset
    rw [← angularSupportBody_add_radius_eq_closedOuterApproximation
      hK hne hconvex hr.le]
    exact angularSupportBody_mono R.support_upper
  curve_mem := R.curve_mem
  curvature_pos := R.curvature_pos
  interior_nonempty := by
    have hcontains : closedOuterApproximation K (r / 2) ⊆
        interior (angularSupportBody R.supportPolynomial.eval) := by
      apply closedOuterApproximation_subset_interior_angularSupportBody
        hK hne hconvex (by positivity : 0 ≤ r / 2)
        (by positivity : 0 < r / 4)
      exact R.support_lower
    exact (closedOuterApproximation_nonempty hne (r / 2)).mono hcontains
  continuous_boundaryNormal := R.continuous_boundaryNormal
  contains_half_parallelBody := by
    apply closedOuterApproximation_subset_interior_angularSupportBody
      hK hne hconvex (by positivity : 0 ≤ r / 2)
      (by positivity : 0 < r / 4)
    exact R.support_lower
  contained_in_parallelBody := by
    rw [← angularSupportBody_add_radius_eq_closedOuterApproximation
      hK hne hconvex hr.le]
    exact angularSupportBody_mono R.support_upper

end FiniteTrigPositiveSupportRegularization

namespace FiniteTrigConvexSandwichData

variable {K : Set ℂ} {r : ℝ}

/-- The polynomial stored in the finite-Fourier datum is exactly the angular
support function of its realized convex body. -/
theorem angularSupportFunction_eq
    (D : FiniteTrigConvexSandwichData K r) (theta : ℝ) :
    angularSupportFunction
        (angularSupportBody D.supportPolynomial.eval) theta =
      D.supportPolynomial.eval theta := by
  simpa only [FiniteTrigPolynomial.supportCurve] using
    angularSupportFunction_angularSupportBody_eq
      D.body_bounded D.curve_mem theta

/-- The explicit finite Fourier data supplies the analytic positive-curvature
certificate, including the derivative formula for curvature. -/
def toAnalyticCertificate (D : FiniteTrigConvexSandwichData K r) :
    AnalyticPositiveCurvatureCertificate
      (angularSupportBody D.supportPolynomial.eval) where
  curve := D.supportPolynomial.supportCurve
  radiusOfCurvature := D.supportPolynomial.curvatureRadius
  curve_analytic := D.supportPolynomial.analyticOnNhd_supportCurve
  curve_periodic := D.supportPolynomial.supportCurve_periodic
  radius_analytic := D.supportPolynomial.analyticOnNhd_curvatureRadius
  radius_periodic := D.supportPolynomial.curvatureRadius_periodic
  radius_pos := D.curvature_pos
  curve_hasDerivAt := D.supportPolynomial.hasDerivAt_supportCurve
  frontier_eq_range := by
    simpa only [FiniteTrigPolynomial.supportCurve] using
      frontier_angularSupportBody_eq_range D.interior_nonempty
        D.curve_mem (fun _ _ hz heq ↦
          angularSupportBody_strictExposure_of_hasDerivAt
            D.supportPolynomial.hasDerivAt_eval hz heq)
  angular_support := fun theta ↦
    angularSupportBody_support (D.curve_mem theta)
  angular_strict_exposure := fun _ _ hz heq ↦
    angularSupportBody_strictExposure_of_hasDerivAt
      D.supportPolynomial.hasDerivAt_eval hz heq
  supportGeometry :=
    D.supportPolynomial.supportGeometryOfContinuousBoundaryNormal
      D.interior_nonempty D.curve_mem D.continuous_boundaryNormal

/-- Convert explicit finite trigonometric support data into the local regular
convex sandwich required by the dyadic selection theorem. -/
def toRegularConvexSandwich (D : FiniteTrigConvexSandwichData K r) :
    RegularConvexSandwich K AnalyticPositiveCurvatureBoundary r where
  carrier := angularSupportBody D.supportPolynomial.eval
  compact := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨angularSupportBody_isClosed _, D.body_bounded⟩
  nonempty := ⟨D.supportPolynomial.supportCurve 0, D.curve_mem 0⟩
  convex := angularSupportBody_convex _
  regular := ⟨D.toAnalyticCertificate⟩
  supportGeometry := D.toAnalyticCertificate.supportGeometry
  contains_half_parallelBody := D.contains_half_parallelBody
  contained_in_parallelBody := D.contained_in_parallelBody

end FiniteTrigConvexSandwichData

/-- The single local theorem still needed from classical planar convex
geometry: a positive finite-Fourier support regularization with the displayed
quantitative support bounds.  Unlike the downstream interfaces, this contains
no compactness, Hausdorff, nesting, or limit assertions.  Mathlib's
`span_fourier_closure_eq_top` supplies unconstrained uniform Fourier density,
but not the positivity-preserving convolution theorem for the curvature
measure `h + h''`; nor does it currently supply the resulting canonical-curve
support realization and continuous Gauss normal.  Those are exactly the
`curve_mem`, `curvature_pos`, and `continuous_boundaryNormal` witness fields. -/
def HasFiniteTrigPositiveSupportRegularizations : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → Convex ℝ K →
    ∀ r : ℝ, 0 < r →
      Nonempty (FiniteTrigPositiveSupportRegularization K r)

/-- A compatibility interface retaining the already-derived sandwich data. -/
def HasFiniteTrigConvexSandwiches : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → Convex ℝ K →
    ∀ r : ℝ, 0 < r →
      Nonempty (FiniteTrigConvexSandwichData K r)

/-- The minimal local positive-Fourier theorem implies the full finite-Fourier
sandwich interface; all added fields are proved rather than assumed. -/
theorem hasFiniteTrigSandwiches_of_hasPositiveSupportRegularizations
    (hregularize : HasFiniteTrigPositiveSupportRegularizations) :
    HasFiniteTrigConvexSandwiches := by
  intro K hK hne hconvex r hr
  obtain ⟨R⟩ := hregularize K hK hne hconvex r hr
  exact ⟨R.toSandwichData hK hne hconvex hr⟩

/-- The exact one-scale theorem needed for an analytic exhaustion.  In the
classical proof this follows by convolving the support function with a
positive finite Fourier or Poisson kernel and adding a sufficiently small
constant. -/
def HasAnalyticPositiveCurvatureSandwiches : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → Convex ℝ K →
    ∀ r : ℝ, 0 < r →
      Nonempty
        (RegularConvexSandwich K AnalyticPositiveCurvatureBoundary r)

/-- A finite-Fourier regularization gives the local analytic sandwich theorem
without any further analytic argument. -/
theorem hasAnalyticSandwiches_of_hasFiniteTrigSandwiches
    (hfinite : HasFiniteTrigConvexSandwiches) :
    HasAnalyticPositiveCurvatureSandwiches := by
  intro K hK hne hconvex r hr
  obtain ⟨D⟩ := hfinite K hK hne hconvex r hr
  exact ⟨D.toRegularConvexSandwich⟩

variable {K : Set ℂ} {regularBoundary : Set ℂ → Prop}

/-- Choose a sandwich at the `n`-th dyadic scale. -/
def dyadicSandwich
    (hsandwich : ∀ r : ℝ, 0 < r →
      Nonempty (RegularConvexSandwich K regularBoundary r))
    (n : ℕ) : RegularConvexSandwich K regularBoundary
      (dyadicOuterRadius n) :=
  Classical.choice (hsandwich _ (dyadicOuterRadius_pos n))

/-- The carrier selected at the `n`-th dyadic scale. -/
def dyadicRegularCarrier
    (hsandwich : ∀ r : ℝ, 0 < r →
      Nonempty (RegularConvexSandwich K regularBoundary r))
    (n : ℕ) : Set ℂ :=
  (dyadicSandwich hsandwich n).carrier

/-- Local half/full-radius sandwiches assemble into a nested regular convex
exhaustion. -/
def regularConvexExhaustionOfSandwiches
    (hsandwich : ∀ r : ℝ, 0 < r →
      Nonempty (RegularConvexSandwich K regularBoundary r)) :
    RegularConvexExhaustion K regularBoundary where
  carrier := dyadicRegularCarrier hsandwich
  error := dyadicOuterRadius
  error_pos := dyadicOuterRadius_pos
  error_tendsto_zero := dyadicOuterRadius_tendsto_zero
  compact := fun n ↦ (dyadicSandwich hsandwich n).compact
  nonempty := fun n ↦ (dyadicSandwich hsandwich n).nonempty
  convex := fun n ↦ (dyadicSandwich hsandwich n).convex
  nested := by
    apply antitone_nat_of_succ_le
    intro n z hz
    have hzOuter :=
      (dyadicSandwich hsandwich (n + 1)).contained_in_parallelBody hz
    rw [dyadicOuterRadius_succ] at hzOuter
    exact interior_subset
      ((dyadicSandwich hsandwich n).contains_half_parallelBody hzOuter)
  contains_interior := by
    intro n z hz
    apply (dyadicSandwich hsandwich n).contains_half_parallelBody
    exact Metric.self_subset_cthickening K hz
  contained_in_parallelBody := fun n ↦
    (dyadicSandwich hsandwich n).contained_in_parallelBody
  regular := fun n ↦ (dyadicSandwich hsandwich n).regular
  supportGeometry := fun n ↦
    (dyadicSandwich hsandwich n).supportGeometry

/-- The local analytic sandwich theorem implies the full exhaustion theorem
used by the manuscript. -/
theorem hasRegularConvexExhaustions_of_hasSandwiches
    (hsandwich : ∀ K : Set ℂ, IsCompact K → K.Nonempty → Convex ℝ K →
      ∀ r : ℝ, 0 < r →
        Nonempty (RegularConvexSandwich K regularBoundary r)) :
    HasRegularConvexExhaustions regularBoundary := by
  intro K hK hne hconvex
  exact ⟨regularConvexExhaustionOfSandwiches
    (hsandwich K hK hne hconvex)⟩

/-- In particular, the single local Poisson/Fejer regularization statement
implies analytic, positively curved convex exhaustions for every compact
convex planar set. -/
theorem hasAnalyticPositiveCurvatureExhaustions
    (hlocal : HasAnalyticPositiveCurvatureSandwiches) :
    HasRegularConvexExhaustions AnalyticPositiveCurvatureBoundary :=
  hasRegularConvexExhaustions_of_hasSandwiches hlocal

/-- The finite-Fourier construction is sufficient for the final global
analytic exhaustion theorem. -/
theorem hasAnalyticPositiveCurvatureExhaustions_of_hasFiniteTrig
    (hfinite : HasFiniteTrigConvexSandwiches) :
    HasRegularConvexExhaustions AnalyticPositiveCurvatureBoundary :=
  hasAnalyticPositiveCurvatureExhaustions
    (hasAnalyticSandwiches_of_hasFiniteTrigSandwiches hfinite)

/-- Consequently, the one irreducible positive-Fourier realization theorem
alone yields the manuscript's full regular convex exhaustion interface. -/
theorem hasAnalyticPositiveCurvatureExhaustions_of_hasPositiveSupportRegularizations
    (hregularize : HasFiniteTrigPositiveSupportRegularizations) :
    HasRegularConvexExhaustions AnalyticPositiveCurvatureBoundary :=
  hasAnalyticPositiveCurvatureExhaustions_of_hasFiniteTrig
    (hasFiniteTrigSandwiches_of_hasPositiveSupportRegularizations hregularize)

/-! ## Quantitative consequences for the selected analytic exhaustion -/

/-- The canonical dyadic analytic exhaustion selected from local
sandwiches. -/
def analyticConvexExhaustion
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) :
    RegularConvexExhaustion K AnalyticPositiveCurvatureBoundary :=
  regularConvexExhaustionOfSandwiches
    (hlocal K hK hne hconvex)

/-- The selected analytic bodies are nested. -/
theorem analyticConvexExhaustion_nested
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) :
    Antitone (analyticConvexExhaustion hlocal K hK hne hconvex).carrier :=
  (analyticConvexExhaustion hlocal K hK hne hconvex).nested

/-- Quantitative Hausdorff error at dyadic scale. -/
theorem analyticConvexExhaustion_hausdorffDist_le
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) (n : ℕ) :
    Metric.hausdorffDist
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n) K ≤
        dyadicOuterRadius n := by
  exact ConvexMetricExhaustion.hausdorffDist_le_error
    (analyticConvexExhaustion hlocal K hK hne hconvex).toConvexMetricExhaustion
    hK n

/-- Hausdorff convergence of the analytic positively curved bodies. -/
theorem analyticConvexExhaustion_hausdorffDist_tendsto
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) :
    Tendsto (fun n ↦ Metric.hausdorffDist
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n) K)
      atTop (𝓝 0) := by
  exact ConvexMetricExhaustion.hausdorffDist_tendsto_zero
    (analyticConvexExhaustion hlocal K hK hne hconvex).toConvexMetricExhaustion
    hK

/-- The nested analytic bodies have intersection exactly `K`. -/
theorem analyticConvexExhaustion_iInter_eq
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) :
    ⋂ n : ℕ,
      (analyticConvexExhaustion hlocal K hK hne hconvex).carrier n = K := by
  exact ConvexMetricExhaustion.iInter_carrier_eq
    (analyticConvexExhaustion hlocal K hK hne hconvex).toConvexMetricExhaustion
    hK

/-- Uniform-in-angle support-function error. -/
theorem analyticConvexExhaustion_support_error
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) (n : ℕ) (theta : ℝ) :
    |angularSupportFunction
        ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n) theta -
      angularSupportFunction K theta| ≤ dyadicOuterRadius n := by
  exact ConvexMetricExhaustion.abs_angularSupportFunction_sub_le_error
    (analyticConvexExhaustion hlocal K hK hne hconvex).toConvexMetricExhaustion
    hK hne n theta

/-- Pointwise support-function convergence (with the preceding uniform error
bound). -/
theorem analyticConvexExhaustion_support_tendsto
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) (theta : ℝ) :
    Tendsto (fun n ↦ angularSupportFunction
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n) theta)
      atTop (𝓝 (angularSupportFunction K theta)) := by
  exact ConvexMetricExhaustion.angularSupportFunction_tendsto
    (analyticConvexExhaustion hlocal K hK hne hconvex).toConvexMetricExhaustion
    hK hne theta

/-- Compact norm suprema converge on every open neighbourhood where the
function is continuous. -/
theorem analyticConvexExhaustion_compactNormSup_tendsto
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) :
    Tendsto (fun n ↦ compactNormSup
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n) f)
      atTop (𝓝 (compactNormSup K f)) := by
  exact ConvexMetricExhaustion.compactNormSup_tendsto
    (analyticConvexExhaustion hlocal K hK hne hconvex).toConvexMetricExhaustion
    hK hne hU hKU hf

/-- Every boundary point of every selected approximant has the certified unit
oriented supporting normal used by the Crouzeix kernel estimate. -/
theorem analyticConvexExhaustion_boundarySupport
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) (n : ℕ)
    (zeta : {z : ℂ // z ∈ frontier
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n)}) :
    OrientedBoundarySupport
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n)
      (((analyticConvexExhaustion hlocal K hK hne hconvex).supportGeometry n).normal zeta)
      zeta :=
  ((analyticConvexExhaustion hlocal K hK hne hconvex).supportGeometry n).supports zeta

/-- Extract the concrete analytic positive-curvature certificate at each
dyadic scale. -/
def analyticConvexExhaustion_certificate
    (hlocal : HasAnalyticPositiveCurvatureSandwiches)
    (K : Set ℂ) (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) (n : ℕ) :
    AnalyticPositiveCurvatureCertificate
      ((analyticConvexExhaustion hlocal K hK hne hconvex).carrier n) :=
  Classical.choice
    ((analyticConvexExhaustion hlocal K hK hne hconvex).regular n)

end CrouzeixFormalization
