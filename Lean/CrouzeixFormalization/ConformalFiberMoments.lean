import CrouzeixFormalization.ConformalContourCalculus
import CrouzeixFormalization.FiniteBlaschke
import CrouzeixFormalization.MeasurableBlaschkeSheets
import CrouzeixFormalization.ArcLengthFiberChangeOfVariables
import CrouzeixFormalization.AnalyticConvexExhaustion
import CrouzeixFormalization.ScalarCompanionBound
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic

/-!
# Conformal-circle source moments for the finite-fiber kernel

The finite-Blaschke coarea formula is naturally written in the angular
source parameter `alpha : Circle`, whereas the boundary kernel uses unit
normal and arclength.  For

`zeta(alpha) = psi (r * alpha)`

the missing Jacobian is the speed `rho(alpha) = ‖zeta'(alpha)‖`.  The physical
kernel derivative is `kappa_B / rho`, while `shiftedResolvent` remains the
genuine unscaled resolvent and `arcLengthFiberSourceIntegrand` carries the
factor `rho`.  Thus the literal fiber summand is

`rho / kappa_B * normal * (zeta I - A)⁻¹`,

which is exactly `1 / (kappa_B / rho)` times the genuine rotated resolvent.

Positive moments are evaluated by the conformal Cauchy calculus.  Negative
moments define the concrete conjugate Cauchy companion; no holomorphy is
asserted for the conjugated boundary datum.
-/

noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ComplexOrder Interval Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

open CrouzeixConjecture

variable {U : Set ℂ} {center : ℂ}

/-! ## Geometry in the source-circle parameter -/

/-- The conformal boundary point belonging to a unit source parameter. -/
def conformalCircleSourcePoint
    (e : NormalizedDiskBiholomorph U center) (r : ℝ) (alpha : Circle) : ℂ :=
  e.psi ((r : ℂ) * (alpha : ℂ))

/-- The push-forward of the radial source vector. -/
def conformalCircleSourceTransverse
    (e : NormalizedDiskBiholomorph U center) (r : ℝ) (alpha : Circle) : ℂ :=
  deriv e.psi ((r : ℂ) * (alpha : ℂ)) *
    ((r : ℂ) * (alpha : ℂ))

/-- Arclength speed of the conformal source parametrization. -/
def conformalCircleSourceSpeed
    (e : NormalizedDiskBiholomorph U center) (r : ℝ) (alpha : Circle) : ℝ :=
  ‖conformalCircleSourceTransverse e r alpha‖

@[simp] theorem conformalCircleSourcePoint_exp
    (e : NormalizedDiskBiholomorph U center) (r t : ℝ) :
    conformalCircleSourcePoint e r (Circle.exp t) =
      conformalCirclePoint e r t := by
  simp [conformalCircleSourcePoint, conformalCirclePoint, circleMap,
    Circle.coe_exp]

@[simp] theorem conformalCircleSourceTransverse_exp
    (e : NormalizedDiskBiholomorph U center) (r t : ℝ) :
    conformalCircleSourceTransverse e r (Circle.exp t) =
      conformalCircleTransverse e r t := by
  simp [conformalCircleSourceTransverse, conformalCircleTransverse,
    circleMap, Circle.coe_exp]

@[simp] theorem conformalCircleSourceSpeed_exp
    (e : NormalizedDiskBiholomorph U center) (r t : ℝ) :
    conformalCircleSourceSpeed e r (Circle.exp t) =
      ‖conformalCircleTransverse e r t‖ := by
  simp [conformalCircleSourceSpeed]

theorem conformalCircleSourceTransverse_ne_zero
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    conformalCircleSourceTransverse e r alpha ≠ 0 := by
  have hz : (r : ℂ) * (alpha : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    simp only [Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos B.radius_pos]
    exact B.radius_lt_one
  have hderiv : deriv e.psi ((r : ℂ) * (alpha : ℂ)) ≠ 0 :=
    deriv_ne_zero_of_inj isOpen_ball e.psi_differentiableOn
      e.psi_injOn_unitDisk hz
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.radius_pos.ne'
  exact mul_ne_zero hderiv (mul_ne_zero hr (Circle.coe_ne_zero alpha))

theorem conformalCircleSourceSpeed_pos
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    0 < conformalCircleSourceSpeed e r alpha :=
  norm_pos_iff.mpr (conformalCircleSourceTransverse_ne_zero e B alpha)

/-- The outward radial direction normalized to unit modulus. -/
def conformalCircleSourceNormal
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) : Circle :=
  ⟨((conformalCircleSourceSpeed e r alpha : ℂ)⁻¹) *
      conformalCircleSourceTransverse e r alpha,
    by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (conformalCircleSourceSpeed_pos e B alpha)]
      exact inv_mul_cancel₀
        (ne_of_gt (conformalCircleSourceSpeed_pos e B alpha))⟩

@[simp] theorem coe_conformalCircleSourceNormal
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    (conformalCircleSourceNormal e B alpha : ℂ) =
      ((conformalCircleSourceSpeed e r alpha : ℂ)⁻¹) *
        conformalCircleSourceTransverse e r alpha :=
  rfl

theorem conformalCircleSourceNormal_mul_speed
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    (conformalCircleSourceNormal e B alpha : ℂ) *
        (conformalCircleSourceSpeed e r alpha : ℂ) =
      conformalCircleSourceTransverse e r alpha := by
  rw [coe_conformalCircleSourceNormal]
  field_simp [ne_of_gt (conformalCircleSourceSpeed_pos e B alpha)]

theorem conformalCircleSourceTransverse_eq_speed_smul_normal
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    conformalCircleSourceTransverse e r alpha =
      conformalCircleSourceSpeed e r alpha •
        (conformalCircleSourceNormal e B alpha : ℂ) := by
  change conformalCircleSourceTransverse e r alpha =
    (conformalCircleSourceSpeed e r alpha : ℂ) *
      (conformalCircleSourceNormal e B alpha : ℂ)
  rw [mul_comm]
  exact (conformalCircleSourceNormal_mul_speed e B alpha).symm

/-! ### The conformal radial normal is the outward support normal -/

/-- The source radial curve through `alpha`, used only to orient the normal
selected by geometric Hahn--Banach. -/
private def conformalCircleRadialPoint
    (e : NormalizedDiskBiholomorph U center)
    (alpha : Circle) (s : ℝ) : ℂ :=
  e.psi ((s : ℂ) * (alpha : ℂ))

private theorem hasDerivAt_conformalCircleRadialPoint
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    HasDerivAt (conformalCircleRadialPoint e alpha)
      (deriv e.psi ((r : ℂ) * (alpha : ℂ)) * (alpha : ℂ)) r := by
  have hz : (r : ℂ) * (alpha : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    simp only [Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, abs_of_pos B.radius_pos]
    exact B.radius_lt_one
  have hpsi : HasDerivAt e.psi (deriv e.psi ((r : ℂ) * (alpha : ℂ)))
      ((r : ℂ) * (alpha : ℂ)) :=
    (e.psi_differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * (alpha : ℂ))
      (alpha : ℂ) r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).mul_const (alpha : ℂ)
  unfold conformalCircleRadialPoint
  simpa only [Function.comp_def, mul_comm] using hpsi.scomp r hline

private theorem orientedCoordinate_comm_conformal (z w : ℂ) :
    orientedCoordinate z w = orientedCoordinate w z := by
  simp [orientedCoordinate, Complex.mul_re]
  ring

/-- In the real plane, orthogonality to `I*n` identifies a vector with its
component along the unit vector `n`. -/
private theorem eq_coordinate_smul_of_orthogonal_I_conformal
    (n N : ℂ) (hn : ‖n‖ = 1)
    (horth : orientedCoordinate N (I * n) = 0) :
    N = (orientedCoordinate n N) • n := by
  let nc : Circle := ⟨n, mem_sphere_zero_iff_norm.mpr hn⟩
  let theta : ℝ := Complex.arg (nc : ℂ)
  have hangular : angularNormal theta = n := by
    have h := congrArg (↑· : Circle → ℂ) (Circle.exp_arg nc)
    simpa [theta, nc, angularNormal, circleMap, Circle.coe_exp] using h
  apply eq_of_orientedCoordinate_angularNormal_tangent_eq
      (theta := theta)
  · rw [hangular, orientedCoordinate_real_smul,
      orientedCoordinate_self_unit n hn]
    ring
  · rw [angularTangent, hangular, orientedCoordinate_real_smul]
    rw [orientedCoordinate_comm_conformal] at horth
    have hperp : orientedCoordinate (I * n) n = 0 := by
      simp [orientedCoordinate, Complex.mul_re]
      ring
    rw [mul_comm n I, horth, hperp, mul_zero]

private theorem neg_one_mem_posTangentConeAt_Iic_conformal (r : ℝ) :
    (-1 : ℝ) ∈ posTangentConeAt (Iic r) r := by
  apply mem_posTangentConeAt_of_frequently_mem
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with s hs
  change r + s * (-1) ≤ r
  simpa [sub_eq_add_neg] using sub_le_self r hs.le

/-- A strict supporting functional increases in the outward source-radial
direction.  The conclusion is the one-sided derivative test at the endpoint
`r`; no smooth-boundary support theorem is assumed. -/
private theorem conformalCircleRadial_functional_derivative_nonneg
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle)
    (f : StrongDual ℝ ℂ)
    (hf : ∀ w ∈ conformalInnerDomain e r,
      f w < f (conformalCircleSourcePoint e r alpha)) :
    0 ≤ f (deriv e.psi ((r : ℂ) * (alpha : ℂ)) * (alpha : ℂ)) := by
  let g : ℝ → ℝ := fun s ↦ f (conformalCircleRadialPoint e alpha s)
  have hmax : IsLocalMaxOn g (Iic r) r := by
    filter_upwards [
      (eventually_gt_nhds B.radius_pos).filter_mono inf_le_left,
      self_mem_nhdsWithin] with s hspos hsr
    by_cases hsr' : s = r
    · subst s
      exact le_rfl
    · apply (hf (conformalCircleRadialPoint e alpha s) ?_).le
      rw [B.domain_eq_image]
      refine ⟨(s : ℂ) * (alpha : ℂ), ?_, rfl⟩
      rw [mem_ball_zero_iff, norm_mul]
      simp only [Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_of_pos hspos]
      exact lt_of_le_of_ne hsr hsr'
  have hconst : HasDerivAt (fun _ : ℝ ↦ f)
      (0 : ℂ →L[ℝ] ℝ) r := hasDerivAt_const r f
  have hg : HasDerivAt g
      (f (deriv e.psi ((r : ℂ) * (alpha : ℂ)) * (alpha : ℂ))) r := by
    simpa [g] using hconst.clm_apply
      (hasDerivAt_conformalCircleRadialPoint e B alpha)
  have hnonpos := hmax.hasFDerivWithinAt_nonpos
    hg.hasFDerivAt.hasFDerivWithinAt
    (neg_one_mem_posTangentConeAt_Iic_conformal r)
  have hneg :
      -f (deriv e.psi ((r : ℂ) * (alpha : ℂ)) * (alpha : ℂ)) ≤ 0 := by
    simpa using hnonpos
  exact neg_nonpos.mp hneg

/-- The normalized push-forward of the radial source vector is exactly the
outward unit supporting normal of the closed conformal inner domain.  The
proof derives a supporting functional by geometric Hahn--Banach, proves
tangential orthogonality by Fermat's theorem, and fixes the sign by the
one-sided radial derivative. -/
theorem conformalCircleSource_orientedBoundarySupport
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) (alpha : Circle) :
    OrientedBoundarySupport (closure (conformalInnerDomain e r))
      (conformalCircleSourceNormal e B alpha : ℂ)
      (conformalCircleSourcePoint e r alpha) := by
  let t : ℝ := Complex.arg (alpha : ℂ)
  have halpha : Circle.exp t = alpha := Circle.exp_arg alpha
  have hzpoint : conformalCircleSourcePoint e r alpha =
      conformalCirclePoint e r t := by
    rw [← halpha]
    simp
  have hznot : conformalCircleSourcePoint e r alpha ∉
      conformalInnerDomain e r := by
    rw [hzpoint]
    exact e.conformalCirclePoint_not_mem_innerDomain
      B.radius_pos B.radius_lt_one t
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point
    B.domain_convex B.domain_open hznot
  have hf_ne : f ≠ 0 := by
    intro hfzero
    have hc := hf center B.center_mem
    rw [hfzero] at hc
    simp at hc
  have hclosure_le : ∀ w ∈ closure (conformalInnerDomain e r),
      f w ≤ f (conformalCircleSourcePoint e r alpha) := by
    have hsubset : conformalInnerDomain e r ⊆
        {w : ℂ | f w ≤ f (conformalCircleSourcePoint e r alpha)} := by
      intro w hw
      exact (hf w hw).le
    have hclosed : IsClosed
        {w : ℂ | f w ≤ f (conformalCircleSourcePoint e r alpha)} :=
      isClosed_Iic.preimage f.continuous
    exact fun w hw ↦ closure_minimal hsubset hclosed hw
  have hftangent : f (conformalCircleTangent e r t) = 0 := by
    let g : ℝ → ℝ := fun s ↦ f (conformalCirclePoint e r s)
    have hmax : IsLocalMax g t := by
      apply Filter.Eventually.of_forall
      intro s
      change f (conformalCirclePoint e r s) ≤
        f (conformalCirclePoint e r t)
      rw [← hzpoint]
      exact hclosure_le _
        (frontier_subset_closure
          (B.point_mapsTo_frontier (mem_univ s)))
    have hconst : HasDerivAt (fun _ : ℝ ↦ f)
        (0 : ℂ →L[ℝ] ℝ) t := hasDerivAt_const t f
    have hg : HasDerivAt g (f (conformalCircleTangent e r t)) t := by
      simpa [g] using hconst.clm_apply (B.point_hasDerivAt t)
    exact hmax.hasDerivAt_eq_zero hg
  let N : ℂ := normalOfRealFunctional f
  have hN_ne : N ≠ 0 := by
    intro hN
    apply hf_ne
    ext w
    rw [← orientedCoordinate_normalOfRealFunctional f w]
    simp [N, hN, orientedCoordinate]
  have htrans_t : conformalCircleTransverse e r t =
      conformalCircleSourceTransverse e r alpha := by
    rw [← halpha]
    simp
  have htangent : conformalCircleTangent e r t =
      conformalCircleSourceSpeed e r alpha •
        (I * (conformalCircleSourceNormal e B alpha : ℂ)) := by
    rw [e.conformalCircleTangent_eq_I_mul_transverse, htrans_t]
    rw [conformalCircleSourceTransverse_eq_speed_smul_normal e B alpha]
    simp only [Algebra.smul_def]
    ring
  have horth : orientedCoordinate N
      (I * (conformalCircleSourceNormal e B alpha : ℂ)) = 0 := by
    have hscaled : conformalCircleSourceSpeed e r alpha *
        orientedCoordinate N
          (I * (conformalCircleSourceNormal e B alpha : ℂ)) = 0 := by
      rw [← orientedCoordinate_real_smul, ← htangent,
        orientedCoordinate_normalOfRealFunctional]
      exact hftangent
    exact (mul_eq_zero.mp hscaled).resolve_left
      (ne_of_gt (conformalCircleSourceSpeed_pos e B alpha))
  let normal : ℂ := (conformalCircleSourceNormal e B alpha : ℂ)
  let cscale : ℝ := orientedCoordinate normal N
  have hnormal_norm : ‖normal‖ = 1 :=
    Circle.norm_coe (conformalCircleSourceNormal e B alpha)
  have hNrep : N = cscale • normal := by
    exact eq_coordinate_smul_of_orthogonal_I_conformal normal N
      hnormal_norm horth
  have hcscale_ne : cscale ≠ 0 := by
    intro hc
    apply hN_ne
    rw [hNrep, hc]
    simp
  have hradial_nonneg :=
    conformalCircleRadial_functional_derivative_nonneg e B alpha f hf
  let d : ℂ :=
    deriv e.psi ((r : ℂ) * (alpha : ℂ)) * (alpha : ℂ)
  have htrans_d : conformalCircleSourceTransverse e r alpha = r • d := by
    simp only [conformalCircleSourceTransverse, d, Algebra.smul_def]
    change deriv e.psi ((r : ℂ) * (alpha : ℂ)) *
        ((r : ℂ) * (alpha : ℂ)) =
      (r : ℂ) *
        (deriv e.psi ((r : ℂ) * (alpha : ℂ)) * (alpha : ℂ))
    ring
  have hd : d = (conformalCircleSourceSpeed e r alpha / r) • normal := by
    have heq : r • d =
        conformalCircleSourceSpeed e r alpha • normal := by
      rw [← htrans_d,
        conformalCircleSourceTransverse_eq_speed_smul_normal e B alpha]
    simp only [Algebra.smul_def] at heq ⊢
    change (r : ℂ) * d =
      (conformalCircleSourceSpeed e r alpha : ℂ) * normal at heq
    change d =
      ((conformalCircleSourceSpeed e r alpha / r : ℝ) : ℂ) * normal
    rw [Complex.ofReal_div]
    field_simp [Complex.ofReal_ne_zero.mpr B.radius_pos.ne']
    simpa only [mul_comm] using heq
  have hfc_nonneg :
      0 ≤ cscale * (conformalCircleSourceSpeed e r alpha / r) := by
    have hfd : 0 ≤ f d := by
      simpa [d] using hradial_nonneg
    rw [← orientedCoordinate_normalOfRealFunctional f d] at hfd
    change 0 ≤ orientedCoordinate N d at hfd
    rw [hNrep, orientedCoordinate_normal_real_smul, hd,
      orientedCoordinate_real_smul,
      orientedCoordinate_self_unit _ hnormal_norm, mul_one] at hfd
    exact hfd
  have hspeed_div_pos :
      0 < conformalCircleSourceSpeed e r alpha / r :=
    div_pos (conformalCircleSourceSpeed_pos e B alpha) B.radius_pos
  have hcscale_pos : 0 < cscale := by
    exact lt_of_le_of_ne
      (nonneg_of_mul_nonneg_left hfc_nonneg hspeed_div_pos)
      (Ne.symm hcscale_ne)
  refine {
    convex := B.domain_convex.closure
    point_mem := frontier_subset_closure
      (by rw [hzpoint]; exact B.point_mapsTo_frontier (mem_univ t))
    unit_normal := hnormal_norm
    coordinate_le := ?_ }
  intro w hw
  have hfw := hclosure_le w hw
  rw [← orientedCoordinate_normalOfRealFunctional f w,
    ← orientedCoordinate_normalOfRealFunctional f
      (conformalCircleSourcePoint e r alpha)] at hfw
  change orientedCoordinate N w ≤ orientedCoordinate N
    (conformalCircleSourcePoint e r alpha) at hfw
  rw [hNrep, orientedCoordinate_normal_real_smul,
    orientedCoordinate_normal_real_smul] at hfw
  exact (mul_le_mul_iff_of_pos_left hcscale_pos).mp hfw

/-- Numerical-range containment in the conformal inner domain therefore
implies the strict supporting-half-plane hypothesis needed by the positive
resolvent kernel, with no separate geometric interface. -/
theorem conformalCircleSource_strictSupportingHalfPlane
    {n : ℕ} (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (alpha : Circle) :
    StrictSupportingHalfPlane A
      (conformalCircleSourceNormal e B alpha : ℂ)
      (conformalCircleSourcePoint e r alpha) := by
  apply strictSupportingHalfPlane_of_numericalRange_subset_interior A
    (L := closure (conformalInnerDomain e r))
  · have hinterior : (interior (conformalInnerDomain e r)).Nonempty := by
      rw [B.domain_open.interior_eq]
      exact ⟨center, B.center_mem⟩
    rw [B.domain_convex.interior_closure_eq_interior_of_nonempty_interior
      hinterior, B.domain_open.interior_eq]
    exact hWA
  · exact conformalCircleSource_orientedBoundarySupport e B alpha

/-- The physical angular derivative per unit arclength. -/
def conformalFiniteBlaschkePhysicalKappa {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (a : Fin q → ℂ) (alpha : Circle) : ℝ :=
  finiteBlaschkeWeight a (alpha : ℂ) /
    conformalCircleSourceSpeed e r alpha

theorem conformalFiniteBlaschkePhysicalKappa_pos {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) (alpha : Circle) :
    0 < conformalFiniteBlaschkePhysicalKappa e r a alpha :=
  div_pos (finiteBlaschkeWeight_pos a ha alpha)
    (conformalCircleSourceSpeed_pos e B alpha)

/-! ## The concrete scaled inner function -/

/-- The holomorphic inner function on the conformal `r`-disk.  Scaling by
`r` makes its boundary value at `psi (r * alpha)` literally `B(alpha)`. -/
def conformalScaledFiniteBlaschke {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (c : Circle) (a : Fin q → ℂ) (z : ℂ) : ℂ :=
  finiteBlaschke c a (e.phi z / (r : ℂ))

private theorem scaledBlaschke_denominator_ne_zero {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (a : Fin q → ℂ) (haRadius : ∀ i, ‖a i‖ < r)
    {z : ℂ} (hz : z ∈ U) (i : Fin q) :
    1 - star (a i) * (e.phi z / (r : ℂ)) ≠ 0 := by
  have hphi : ‖e.phi z‖ < 1 := by
    simpa only [mem_ball_zero_iff] using e.phi_mapsTo hz
  have hr : 0 < ‖(r : ℂ)‖ := norm_pos_iff.mpr
    (Complex.ofReal_ne_zero.mpr B.radius_pos.ne')
  have hratio : ‖a i‖ / ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos B.radius_pos]
    exact (div_lt_one B.radius_pos).mpr (haRadius i)
  intro hzero
  have hprod : star (a i) * (e.phi z / (r : ℂ)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm : ‖a i‖ * (‖e.phi z‖ / ‖(r : ℂ)‖) = 1 := by
    have := congrArg norm hprod
    simpa [norm_mul, norm_div] using this
  have hlt : ‖a i‖ * (‖e.phi z‖ / ‖(r : ℂ)‖) < 1 := by
    calc
      ‖a i‖ * (‖e.phi z‖ / ‖(r : ℂ)‖) =
          (‖a i‖ / ‖(r : ℂ)‖) * ‖e.phi z‖ := by
            field_simp
      _ < 1 := mul_lt_one_of_nonneg_of_lt_one_left
        (div_nonneg (norm_nonneg _) (norm_nonneg _)) hratio hphi.le
  linarith

/-- If every zero lies strictly inside the source circle of radius `r`, the
scaled finite Blaschke product is holomorphic on the whole conformal chart.
This is the precise pole-separation condition needed by Cauchy's formula. -/
theorem differentiableOn_conformalScaledFiniteBlaschke {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ) (haRadius : ∀ i, ‖a i‖ < r) :
    DifferentiableOn ℂ (conformalScaledFiniteBlaschke e r c a) U := by
  intro z hz
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.radius_pos.ne'
  have hinner : DifferentiableAt ℂ
      (fun w : ℂ ↦ finiteBlaschke c a w) (e.phi z / (r : ℂ)) := by
    unfold finiteBlaschke
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_finset_prod
    intro i hi
    exact (hasDerivAt_blaschkeFactor
      (scaledBlaschke_denominator_ne_zero e B a haRadius hz i)).differentiableAt
  exact hinner.comp_differentiableWithinAt z
    ((e.phi_differentiableOn z hz).div_const (r : ℂ))

@[simp] theorem conformalScaledFiniteBlaschke_sourcePoint {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ) (alpha : Circle) :
    conformalScaledFiniteBlaschke e r c a
        (conformalCircleSourcePoint e r alpha) =
      finiteBlaschke c a (alpha : ℂ) := by
  have hz : (r : ℂ) * (alpha : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos B.radius_pos]
    simpa using B.radius_lt_one
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.radius_pos.ne'
  simp [conformalScaledFiniteBlaschke, conformalCircleSourcePoint,
    e.phi_psi hz, hr]

/-! ## Multiplicativity of the conformal matrix calculus -/

theorem closure_conformalInnerDomain_subset_chart
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) :
    closure (conformalInnerDomain e r) ⊆ U := by
  rw [B.closure_eq_image]
  rintro z ⟨w, hw, rfl⟩
  exact e.psi_mapsTo (closedBall_subset_ball B.radius_lt_one hw)

/-- Simple-spectrum approximation converges to the actual conformal-contour
integral.  This is the conformal counterpart of the radial calculus bridge,
using the matrix-continuity theorem proved in `ConformalContourCalculus`. -/
theorem tendsto_simpleSpectrumHolomorphicEval_conformal
    (e : NormalizedDiskBiholomorph U center) {n : ℕ} [NeZero n] {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Tendsto (CrouzeixConjecture.simpleSpectrumHolomorphicEval A f) atTop
      (nhds (e.conformalContourMatrixEval r f A)) := by
  have hcontinuous : ContinuousOn f
      (closure (conformalInnerDomain e r)) :=
    hf.continuousOn.mono (closure_conformalInnerDomain_subset_chart e B)
  have hinside : ∀ᶠ k in atTop,
      numericalRange (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
        conformalInnerDomain e r :=
    CrouzeixConjecture.eventually_simpleSpectrumApproximation_numericalRange_subset_open
      A B.domain_open hWA
  have hwithin : Tendsto (CrouzeixConjecture.simpleSpectrumApproximation A) atTop
      (nhdsWithin A
        {T : CMatrix n | numericalRange T ⊆ conformalInnerDomain e r}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (CrouzeixConjecture.simpleSpectrumApproximation A)
      (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A) hinside
  have hlimit : Tendsto
      (fun k ↦ e.conformalContourMatrixEval r f
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) atTop
      (nhds (e.conformalContourMatrixEval r f A)) :=
    ((e.continuousOn_conformalContourMatrixEval B hcontinuous) A hWA).tendsto.comp
      hwithin
  have heq :
      (fun k ↦ e.conformalContourMatrixEval r f
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) =ᶠ[atTop]
        CrouzeixConjecture.simpleSpectrumHolomorphicEval A f := by
    filter_upwards [hinside] with k hk
    exact e.conformalContourMatrixEval_eq_diagonalMatrixEval B hf
      (CrouzeixConjecture.simpleSpectrumApproximation A k)
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k))
      hk
  exact hlimit.congr' heq

private theorem diagonalHolomorphicMatrixEval_pow_conformal
    {n : ℕ} {A : CMatrix n}
    (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (f : ℂ → ℂ) (m : ℕ) :
    diagonalHolomorphicMatrixEval hA (f ^ m) =
      diagonalHolomorphicMatrixEval hA f ^ m := by
  induction m with
  | zero =>
      simpa using diagonalHolomorphicMatrixEval_polynomial hA
        (1 : Polynomial ℂ)
  | succ m ih =>
      calc
        diagonalHolomorphicMatrixEval hA (f ^ (m + 1)) =
            diagonalHolomorphicMatrixEval hA (f ^ m) *
              diagonalHolomorphicMatrixEval hA f := by
          simpa [pow_succ] using
            diagonalHolomorphicMatrixEval_mul hA (f ^ m) f
        _ = diagonalHolomorphicMatrixEval hA f ^ (m + 1) := by
          rw [ih, pow_succ]

/-- The all-matrix conformal contour calculus preserves natural powers. -/
theorem conformalContourMatrixEval_pow
    (e : NormalizedDiskBiholomorph U center) {n : ℕ} [NeZero n] {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (m : ℕ) :
    e.conformalContourMatrixEval r (fun z ↦ f z ^ m) A =
      e.conformalContourMatrixEval r f A ^ m := by
  have hfLimit := tendsto_simpleSpectrumHolomorphicEval_conformal
    e B hf A hWA
  have hpowLimit := tendsto_simpleSpectrumHolomorphicEval_conformal
    e B (hf.pow m) A hWA
  have hpointwise :
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A (f ^ m) =
        fun k ↦ (CrouzeixConjecture.simpleSpectrumHolomorphicEval A f k) ^ m := by
    funext k
    exact diagonalHolomorphicMatrixEval_pow_conformal
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
      (CrouzeixConjecture.simpleSpectrumApproximation A k)
      (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k)) f m
  rw [hpointwise] at hpowLimit
  simpa only [Pi.pow_apply] using
    tendsto_nhds_unique hpowLimit (hfLimit.pow m)

/-! ## Haar source density and the conformal contour integral -/

/-- The angular matrix density obtained by pulling the Cauchy boundary
one-form back to the source circle.  Its scalar factor is the transverse
vector, hence already contains the arclength speed. -/
def conformalCircleSourceMatrixDensity {n : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (A : CMatrix n) (alpha : Circle) : CMatrix n :=
  conformalCircleSourceTransverse e r alpha •
    CrouzeixConjecture.doubleLayerResolvent A
      (conformalCircleSourcePoint e r alpha)

@[simp] theorem conformalCircleSourceMatrixDensity_exp {n : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r t : ℝ)
    (A : CMatrix n) :
    conformalCircleSourceMatrixDensity e r A (Circle.exp t) =
      conformalCircleTransverse e r t •
        CrouzeixConjecture.doubleLayerResolvent A
          (conformalCirclePoint e r t) := by
  simp [conformalCircleSourceMatrixDensity]

theorem continuous_conformalCircleTransverse
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r) :
    Continuous (conformalCircleTransverse e r) := by
  have heq : conformalCircleTransverse e r =
      fun t : ℝ ↦ (-I) * conformalCircleTangent e r t := by
    funext t
    rw [e.conformalCircleTangent_eq_I_mul_transverse]
    symm
    calc
      -I * (I * conformalCircleTransverse e r t) =
          (-I * I) * conformalCircleTransverse e r t := by rw [mul_assoc]
      _ = conformalCircleTransverse e r t := by
        rw [neg_mul, Complex.I_mul_I]
        simp
  rw [heq]
  exact continuous_const.mul B.tangent_continuous

/-- The pulled-back matrix density is continuous on the real angular
parameter. -/
theorem continuous_conformalCircleSourceMatrixDensity_exp
    {n : ℕ} (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Continuous (fun t : ℝ ↦
      conformalCircleSourceMatrixDensity e r A (Circle.exp t)) := by
  simp only [conformalCircleSourceMatrixDensity_exp]
  exact (continuous_conformalCircleTransverse e B).smul
    (e.continuous_conformalContourResolvent B A hWA)

/-- The angular source density is Bochner integrable against normalized
Haar measure. -/
theorem integrable_conformalCircleSourceMatrixDensity
    {n : ℕ} (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Integrable (conformalCircleSourceMatrixDensity e r A) circleHaar := by
  apply (integrable_circleHaar_iff_integrableOn_circleExp_Ioc
    (conformalCircleSourceMatrixDensity e r A) 0).mpr
  exact (continuous_conformalCircleSourceMatrixDensity_exp e B A hWA).integrableOn_Ioc

/-- Multiplication by a continuous boundary scalar preserves integrability
of the source density. -/
theorem integrable_smul_conformalCircleSourceMatrixDensity
    {n : ℕ} (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ}
    (hf : ContinuousOn f (closure (conformalInnerDomain e r)))
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Integrable (fun alpha : Circle ↦
      f (conformalCircleSourcePoint e r alpha) •
        conformalCircleSourceMatrixDensity e r A alpha) circleHaar := by
  apply (integrable_circleHaar_iff_integrableOn_circleExp_Ioc _ 0).mpr
  have hpoint : ∀ t : ℝ,
      conformalCirclePoint e r t ∈ closure (conformalInnerDomain e r) :=
    fun t ↦ frontier_subset_closure (B.point_mapsTo_frontier (mem_univ t))
  have hscalar : Continuous (fun t : ℝ ↦
      f (conformalCirclePoint e r t)) :=
    hf.comp_continuous B.point_contDiff.continuous hpoint
  simpa only [conformalCircleSourcePoint_exp] using
    (hscalar.smul
      (continuous_conformalCircleSourceMatrixDensity_exp e B A hWA)).integrableOn_Ioc

/-- Normalized Haar integration of the angular source density is exactly
the conformal Cauchy matrix calculus.  This identity is algebraic: the
factor `I` converting transverse to tangent cancels the Cauchy
normalization `-I/(2*pi)`. -/
theorem integral_smul_conformalCircleSourceMatrixDensity
    {n : ℕ} (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (f : ℂ → ℂ) (A : CMatrix n) :
    ∫ alpha : Circle,
        f (conformalCircleSourcePoint e r alpha) •
          conformalCircleSourceMatrixDensity e r A alpha
          ∂circleHaar =
      e.conformalContourMatrixEval r f A := by
  rw [integral_circleHaar_eq_shiftedInterval _ 0]
  rw [e.conformalContourMatrixEval_eq_intervalIntegral]
  simp only [zero_add, conformalCircleSourcePoint_exp,
    conformalCircleSourceMatrixDensity_exp]
  have htangent :
      (∫ t in (0 : ℝ)..2 * Real.pi,
          f (conformalCirclePoint e r t) •
            (conformalCircleTangent e r t •
              CrouzeixConjecture.doubleLayerResolvent A
                (conformalCirclePoint e r t))) =
        I •
          (∫ t in (0 : ℝ)..2 * Real.pi,
            f (conformalCirclePoint e r t) •
              (conformalCircleTransverse e r t •
                CrouzeixConjecture.doubleLayerResolvent A
                  (conformalCirclePoint e r t))) := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    simp only [e.conformalCircleTangent_eq_I_mul_transverse, smul_smul]
    congr 1
    ring
  change (2 * Real.pi)⁻¹ •
      (∫ t in (0 : ℝ)..2 * Real.pi,
        f (conformalCirclePoint e r t) •
          (conformalCircleTransverse e r t •
            CrouzeixConjecture.doubleLayerResolvent A
              (conformalCirclePoint e r t))) =
    NormalizedDiskBiholomorph.conformalCauchyNormalization •
      (∫ t in (0 : ℝ)..2 * Real.pi,
        f (conformalCirclePoint e r t) •
          (conformalCircleTangent e r t •
            CrouzeixConjecture.doubleLayerResolvent A
              (conformalCirclePoint e r t)))
  rw [htangent, smul_smul]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  congr 1
  simp [NormalizedDiskBiholomorph.conformalCauchyNormalization]
  field_simp [Real.pi_ne_zero]
  rw [Complex.I_sq]
  ring

/-! ### Passage to continuous operators -/

/-- Operator realization of the angular conformal Cauchy density. -/
def conformalCircleSourceOperatorDensity {n : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (A : CMatrix n) (alpha : Circle) : CVector n →L[ℂ] CVector n :=
  matrixOperator (conformalCircleSourceMatrixDensity e r A alpha)

theorem integrable_conformalCircleSourceOperatorDensity
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    Integrable (conformalCircleSourceOperatorDensity e r A) circleHaar := by
  exact (matrixOperatorCLM (n := n)).integrable_comp
    (integrable_conformalCircleSourceMatrixDensity e B A hWA)

/-- Operator-valued form of the normalized Haar/Cauchy identity. -/
theorem integral_smul_conformalCircleSourceOperatorDensity
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ}
    (hf : ContinuousOn f (closure (conformalInnerDomain e r)))
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    ∫ alpha : Circle,
        f (conformalCircleSourcePoint e r alpha) •
          conformalCircleSourceOperatorDensity e r A alpha
          ∂circleHaar =
      matrixOperator (e.conformalContourMatrixEval r f A) := by
  calc
    ∫ alpha : Circle,
        f (conformalCircleSourcePoint e r alpha) •
          conformalCircleSourceOperatorDensity e r A alpha
          ∂circleHaar =
        ∫ alpha : Circle,
          matrixOperatorCLM
            (f (conformalCircleSourcePoint e r alpha) •
              conformalCircleSourceMatrixDensity e r A alpha)
            ∂circleHaar := by
              congr 1
              funext alpha
              simp [conformalCircleSourceOperatorDensity]
    _ = matrixOperatorCLM
        (∫ alpha : Circle,
          f (conformalCircleSourcePoint e r alpha) •
            conformalCircleSourceMatrixDensity e r A alpha
            ∂circleHaar) :=
      matrixOperatorCLM.integral_comp_comm
        (integrable_smul_conformalCircleSourceMatrixDensity e B hf A hWA)
    _ = matrixOperatorCLM (e.conformalContourMatrixEval r f A) := by
      rw [integral_smul_conformalCircleSourceMatrixDensity]
    _ = matrixOperator (e.conformalContourMatrixEval r f A) := rfl

/-! ## Concrete finite-Blaschke positive and conjugate moments -/

/-- Matrix value of the scaled finite Blaschke product under the conformal
Cauchy calculus. -/
def conformalFiniteBlaschkeMatrixEval {n q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (c : Circle) (a : Fin q → ℂ) (A : CMatrix n) : CMatrix n :=
  e.conformalContourMatrixEval r
    (conformalScaledFiniteBlaschke e r c a) A

/-- Continuous-operator realization of the finite-Blaschke matrix value. -/
def conformalFiniteBlaschkeOperatorEval {n q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (c : Circle) (a : Fin q → ℂ) (A : CMatrix n) :
    CVector n →L[ℂ] CVector n :=
  matrixOperator (conformalFiniteBlaschkeMatrixEval e r c a A)

/-- Scalar conjugate Cauchy companion.  It is the Cauchy transform of the
literal conjugated boundary power, not an assumed analytic function. -/
def conformalFiniteBlaschkeConjugateCauchyScalar {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (c : Circle) (a : Fin q → ℂ) (m : ℕ) (w : ℂ) : ℂ :=
  NormalizedDiskBiholomorph.conformalCauchyNormalization *
    ∫ t in (0 : ℝ)..contourPeriod,
      star (conformalScaledFiniteBlaschke e r c a
        (conformalCirclePoint e r t)) ^ m *
        (conformalCircleTangent e r t /
          (conformalCirclePoint e r t - w))

/-- Matrix conjugate Cauchy companion.  The underlying contour calculus is
defined for continuous boundary data, so no false holomorphy claim for
`star (B z)` is required. -/
def conformalFiniteBlaschkeConjugateCauchyMatrix {n q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (c : Circle) (a : Fin q → ℂ) (A : CMatrix n) (m : ℕ) : CMatrix n :=
  e.conformalContourMatrixEval r
    (fun z ↦ star (conformalScaledFiniteBlaschke e r c a z) ^ m) A

/-- Operator conjugate Cauchy companion. -/
def conformalFiniteBlaschkeConjugateCauchyOperator {n q : ℕ}
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (c : Circle) (a : Fin q → ℂ) (A : CMatrix n) (m : ℕ) :
    CVector n →L[ℂ] CVector n :=
  matrixOperator
    (conformalFiniteBlaschkeConjugateCauchyMatrix e r c a A m)

/-! ### Holomorphy of the scalar conjugate companion -/

/-- The conformal Cauchy transform of a continuous angular numerator. -/
private def conformalAngularCauchyTransform
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (g : ℝ → ℂ) (w : ℂ) : ℂ :=
  NormalizedDiskBiholomorph.conformalCauchyNormalization *
    ∫ t in (0 : ℝ)..contourPeriod,
      g t / (conformalCirclePoint e r t - w)

/-- A conformal Cauchy transform with continuous boundary numerator is
holomorphic throughout the enclosed conformal inner domain. -/
private theorem differentiableOn_conformalAngularCauchyTransform
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (g : ℝ → ℂ) (hg : Continuous g) :
    DifferentiableOn ℂ (conformalAngularCauchyTransform e r g)
      (conformalInnerDomain e r) := by
  intro w hw
  obtain ⟨eps, heps, hball⟩ :=
    (Metric.isOpen_iff.mp B.domain_open) w hw
  let delta : ℝ := eps / 2
  have hdelta : 0 < delta := div_pos heps (by norm_num)
  let s : Set ℂ := ball w delta
  let p : ℝ → ℂ := conformalCirclePoint e r
  let F : ℂ → ℝ → ℂ := fun x t ↦ g t / (p t - x)
  let F' : ℂ → ℝ → ℂ := fun x t ↦ g t / (p t - x) ^ 2
  let bound : ℝ → ℝ := fun t ↦ ‖g t‖ / delta ^ 2
  have hpout (t : ℝ) : p t ∉ conformalInnerDomain e r :=
    e.conformalCirclePoint_not_mem_innerDomain
      B.radius_pos B.radius_lt_one t
  have hpdist (t : ℝ) : eps ≤ ‖p t - w‖ := by
    have hnot : p t ∉ ball w eps := fun hmem ↦ hpout t (hball hmem)
    have hge : eps ≤ dist (p t) w := by
      simpa only [Metric.mem_ball, not_lt] using hnot
    simpa only [dist_eq_norm] using hge
  have hsep (x : ℂ) (hx : x ∈ s) (t : ℝ) : delta ≤ ‖p t - x‖ := by
    have hxlt : ‖x - w‖ < delta := by
      simpa only [s, Metric.mem_ball, dist_eq_norm] using hx
    have htri := norm_sub_le_norm_sub_add_norm_sub (p t) x w
    dsimp only [delta]
    dsimp only [delta] at hxlt
    linarith [hpdist t]
  have hne (x : ℂ) (hx : x ∈ s) (t : ℝ) : p t - x ≠ 0 := by
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le hdelta (hsep x hx t)
  have hpcont : Continuous p := B.point_contDiff.continuous
  have hFcont (x : ℂ) (hx : x ∈ s) : Continuous (F x) :=
    hg.div (hpcont.sub continuous_const) (fun t ↦ hne x hx t)
  have hF'cont (x : ℂ) (hx : x ∈ s) : Continuous (F' x) :=
    hg.div ((hpcont.sub continuous_const).pow 2)
      (fun t ↦ pow_ne_zero 2 (hne x hx t))
  have hw_s : w ∈ s := by
    simpa only [s, mem_ball, dist_self] using hdelta
  have hbound_cont : Continuous bound :=
    (continuous_norm.comp hg).div_const (delta ^ 2)
  have hbound_int : IntervalIntegrable bound volume 0 contourPeriod :=
    hbound_cont.intervalIntegrable _ _
  have hF_meas : ∀ᶠ x in 𝓝 w,
      AEStronglyMeasurable (F x) (volume.restrict (Ι 0 contourPeriod)) := by
    filter_upwards [show s ∈ 𝓝 w from Metric.ball_mem_nhds w hdelta] with x hx
    exact (hFcont x hx).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F w) volume 0 contourPeriod :=
    (hFcont w hw_s).intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' w)
      (volume.restrict (Ι 0 contourPeriod)) :=
    (hF'cont w hw_s).aestronglyMeasurable
  have hbound_ae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) contourPeriod →
      ∀ x ∈ s, ‖F' x t‖ ≤ bound t := by
    filter_upwards [] with t
    intro _ x hx
    have hsq : delta ^ 2 ≤ ‖p t - x‖ ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hdelta) (hsep x hx t) 2
    simp only [F', bound, norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg (g t))
      (sq_pos_of_pos hdelta) hsq
  have hdiff : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) contourPeriod →
      ∀ x ∈ s, HasDerivAt (fun y ↦ F y t) (F' x t) x := by
    filter_upwards [] with t
    intro _ x hx
    have hd : HasDerivAt (fun y : ℂ ↦ p t - y) (-1) x := by
      simpa using (hasDerivAt_const x (p t)).sub (hasDerivAt_id x)
    have hi := hd.inv (hne x hx t)
    have hm := hi.const_mul (g t)
    simpa only [F, F', div_eq_mul_inv, neg_neg, one_mul] using hm
  have hmain :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds w hdelta) hF_meas hF_int hF'_meas
      hbound_ae hbound_int hdiff
  exact (hmain.2.const_mul
    NormalizedDiskBiholomorph.conformalCauchyNormalization).differentiableAt.differentiableWithinAt

/-- The angular numerator defining the conjugate companion is continuous. -/
private theorem continuous_conformalFiniteBlaschkeConjugateBoundaryCoefficient
    {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r) (m : ℕ) :
    Continuous (fun t : ℝ ↦
      star (conformalScaledFiniteBlaschke e r c a
        (conformalCirclePoint e r t)) ^ m *
        conformalCircleTangent e r t) := by
  let ha : BlaschkeZeros a :=
    fun i ↦ (haRadius i).trans B.radius_lt_one
  have hfinite : Continuous (fun t : ℝ ↦
      finiteBlaschke c a (Circle.exp t : ℂ)) := by
    have hcircle : Continuous (fun t : ℝ ↦
        ((finiteBlaschkeCircleMap c a ha (Circle.exp t) : Circle) : ℂ)) :=
      continuous_subtype_val.comp
        ((continuous_finiteBlaschkeCircleMap c a ha).comp
          Circle.exp.continuous)
    simpa only [coe_finiteBlaschkeCircleMap] using hcircle
  have hscaled : Continuous (fun t : ℝ ↦
      conformalScaledFiniteBlaschke e r c a
        (conformalCirclePoint e r t)) := by
    convert hfinite using 1
    funext t
    simpa only [conformalCircleSourcePoint_exp] using
      (conformalScaledFiniteBlaschke_sourcePoint e B c a (Circle.exp t))
  exact (hscaled.star.pow m).mul B.tangent_continuous

/-- The scalar conjugate Cauchy companion is genuinely holomorphic in the
whole outer conformal inner domain. -/
theorem differentiableOn_conformalFiniteBlaschkeConjugateCauchyScalar
    {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r) (m : ℕ) :
    DifferentiableOn ℂ
      (conformalFiniteBlaschkeConjugateCauchyScalar e r c a m)
      (conformalInnerDomain e r) := by
  let g : ℝ → ℂ := fun t ↦
    star (conformalScaledFiniteBlaschke e r c a
      (conformalCirclePoint e r t)) ^ m *
      conformalCircleTangent e r t
  have hg : Continuous g :=
    continuous_conformalFiniteBlaschkeConjugateBoundaryCoefficient
      e B c a haRadius m
  have hdiff := differentiableOn_conformalAngularCauchyTransform e B g hg
  have heq : conformalFiniteBlaschkeConjugateCauchyScalar e r c a m =
      conformalAngularCauchyTransform e r g := by
    funext w
    unfold conformalFiniteBlaschkeConjugateCauchyScalar
      conformalAngularCauchyTransform
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g]
    field_simp
  rw [heq]
  exact hdiff

/-! ### Localized conformal Cauchy calculus -/

/-- The Cauchy pullback is holomorphic on a smaller disk whenever the
original function is holomorphic on the corresponding conformal domain. -/
private theorem conformalCauchyPullback_differentiableOn_inner
    (e : NormalizedDiskBiholomorph U center)
    {R : ℝ} (hR1 : R < 1) {a : ℂ} (ha : a ∈ ball (0 : ℂ) R)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (conformalInnerDomain e R)) :
    DifferentiableOn ℂ (e.conformalCauchyPullback a h) (ball (0 : ℂ) R) := by
  have hsubset : ball (0 : ℂ) R ⊆ ball (0 : ℂ) 1 :=
    ball_subset_ball hR1.le
  have ha1 : a ∈ ball (0 : ℂ) 1 := hsubset ha
  have hpsi : DifferentiableOn ℂ e.psi (ball (0 : ℂ) R) :=
    e.psi_differentiableOn.mono hsubset
  have hderiv : DifferentiableOn ℂ (deriv e.psi) (ball (0 : ℂ) R) :=
    (e.psi_differentiableOn.deriv isOpen_ball).mono hsubset
  have hdslope : DifferentiableOn ℂ (dslope e.psi a) (ball (0 : ℂ) R) :=
    ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha1)).mpr
      e.psi_differentiableOn).mono hsubset
  have hratio : DifferentiableOn ℂ
      (fun z ↦ deriv e.psi z / dslope e.psi a z) (ball (0 : ℂ) R) :=
    hderiv.div hdslope
      (fun z hz ↦ e.psi_dslope_ne_zero ha1 (hsubset hz))
  exact hratio.smul
    (hh.comp hpsi (fun z hz ↦ ⟨z, hz, rfl⟩))

/-- Localized conformal Cauchy formula: the integrand need only be
holomorphic on a strictly larger conformal inner domain. -/
private theorem integral_holomorphic_cauchy_conformal_of_inner
    (e : NormalizedDiskBiholomorph U center)
    {s R : ℝ} (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (conformalInnerDomain e R))
    {w : ℂ} (hw : w ∈ conformalInnerDomain e s) :
    (∫ t in (0 : ℝ)..contourPeriod,
      (conformalCircleTangent e s t /
        (conformalCirclePoint e s t - w)) *
          h (conformalCirclePoint e s t)) =
      ((contourPeriod : ℂ) * I) * h w := by
  rcases hw with ⟨a, ha, rfl⟩
  have haR : a ∈ ball (0 : ℂ) R := ball_subset_ball hsR.le ha
  let RD := constantRadialData s Bs.radius_pos
  let D := constantRadialData_ballDomain s Bs.radius_pos
  have hclosure : closure (ball (0 : ℂ) s) ⊆ ball (0 : ℂ) R := by
    rw [closure_ball 0 Bs.radius_pos.ne']
    exact closedBall_subset_ball hsR
  have hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      RD.point 0 t ∈ closure (ball (0 : ℂ) s) := by
    intro t _
    rw [closure_ball 0 Bs.radius_pos.ne', constantRadialData_point]
    exact circleMap_mem_closedBall 0 Bs.radius_pos.le t
  have hpull : DifferentiableOn ℂ (e.conformalCauchyPullback a h)
      (ball (0 : ℂ) R) :=
    conformalCauchyPullback_differentiableOn_inner e hR1 haR hh
  have hsource := integral_banach_holomorphic_cauchy_radial
    RD 0 D isOpen_ball (convex_ball 0 R) hclosure hboundary hpull ha
  calc
    (∫ t in (0 : ℝ)..contourPeriod,
      (conformalCircleTangent e s t /
        (conformalCirclePoint e s t - e.psi a)) *
          h (conformalCirclePoint e s t)) =
        ∫ t in (0 : ℝ)..contourPeriod,
          (RD.tangent t / (RD.point 0 t - a)) *
            e.conformalCauchyPullback a h (RD.point 0 t) := by
      apply intervalIntegral.integral_congr
      intro t _
      let z := circleMap 0 s t
      have hzclosure : z ∈ closure (ball (0 : ℂ) s) := by
        rw [closure_ball 0 Bs.radius_pos.ne']
        exact circleMap_mem_closedBall 0 Bs.radius_pos.le t
      have hzR : z ∈ ball (0 : ℂ) R := hclosure hzclosure
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hR1.le hzR
      have ha1 : a ∈ ball (0 : ℂ) 1 := ball_subset_ball hR1.le haR
      have hza : z ≠ a := by
        intro hza
        have hznot : z ∉ ball (0 : ℂ) s := by
          simpa only [z] using circleMap_notMem_ball 0 s t
        exact hznot (hza.symm ▸ ha)
      have hq : dslope e.psi a z ≠ 0 :=
        e.psi_dslope_ne_zero ha1 hz1
      have hfactor : e.psi z - e.psi a =
          (z - a) * dslope e.psi a z := by
        simpa only [smul_eq_mul] using
          (sub_smul_dslope e.psi a z).symm
      dsimp only [z] at hz1 hza hq hfactor ⊢
      simp only [RD, constantRadialData_point, constantRadialData_tangent,
        conformalCirclePoint, conformalCircleTangent,
        NormalizedDiskBiholomorph.conformalCauchyPullback, smul_eq_mul]
      rw [hfactor]
      field_simp [hza, hq]
    _ = ((contourPeriod : ℂ) * I) *
        e.conformalCauchyPullback a h a := hsource
    _ = ((contourPeriod : ℂ) * I) * h (e.psi a) := by
      rw [e.conformalCauchyPullback_self
        (ball_subset_ball hR1.le haR)]

private theorem functionResolventIntegrand_eq_diagonal_inner
    {n : ℕ} {A : CMatrix n}
    (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (f : ℂ → ℂ) {sigma tangent : ℂ}
    (hne : ∀ i, sigma ≠ hA.eigenvalues i) :
    f sigma •
        (tangent • CrouzeixConjecture.doubleLayerResolvent A sigma) =
      CrouzeixConjecture.innerConjugation hA.changeBasis
        (Matrix.diagonal fun i ↦
          f sigma * (tangent / (sigma - hA.eigenvalues i))) := by
  rw [CrouzeixConjecture.doubleLayerResolvent_eq_innerConjugation_diagonal
    hA hne]
  let q := CrouzeixConjecture.innerConjugation hA.changeBasis
  change f sigma •
      (tangent • q (Matrix.diagonal fun i ↦
        (sigma - hA.eigenvalues i)⁻¹)) = _
  rw [smul_smul]
  calc
    (f sigma * tangent) • q (Matrix.diagonal fun i ↦
          (sigma - hA.eigenvalues i)⁻¹) =
        q ((f sigma * tangent) • Matrix.diagonal fun i ↦
          (sigma - hA.eigenvalues i)⁻¹) := by
      exact (map_smul q _ _).symm
    _ = q (Matrix.diagonal fun i ↦
          f sigma * (tangent / (sigma - hA.eigenvalues i))) := by
      congr 1
      ext i j
      by_cases hij : i = j
      · subst j
        simp [div_eq_mul_inv]
        ring
      · simp [Matrix.diagonal, hij]

/-- A conformal contour at radius `s` computes the usual simple-spectrum
functional calculus when the scalar function is holomorphic on a strictly
larger conformal inner domain. -/
private theorem conformalContourMatrixEval_eq_diagonalMatrixEval_of_inner
    {n : ℕ}
    (e : NormalizedDiskBiholomorph U center) {s R : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (conformalInnerDomain e R))
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    e.conformalContourMatrixEval s f A =
      diagonalHolomorphicMatrixEval hA f := by
  let q := CrouzeixConjecture.innerConjugation hA.changeBasis
  let qCLM := CrouzeixConjecture.innerConjugationCLM hA.changeBasis
  let F : ℝ → CMatrix n := fun t ↦
    Matrix.diagonal fun i ↦
      f (conformalCirclePoint e s t) *
        (conformalCircleTangent e s t /
          (conformalCirclePoint e s t - hA.eigenvalues i))
  have hlambda (i : Fin n) :
      hA.eigenvalues i ∈ conformalInnerDomain e s := by
    apply hWA
    simpa [numericalRange_eq_radialNumericalRange] using
      (CrouzeixConjecture.matrixSpectrum_subset_numericalRange A
        (hA.eigenvalue_mem_matrixSpectrum i))
  have hpointOuter (t : ℝ) :
      conformalCirclePoint e s t ∈ conformalInnerDomain e R := by
    refine ⟨circleMap 0 s t, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_circleMap_zero,
      abs_of_pos Bs.radius_pos]
    exact hsR
  have hscalarContinuous (i : Fin n) : ContinuousOn
      (fun t : ℝ ↦ f (conformalCirclePoint e s t) *
        (conformalCircleTangent e s t /
          (conformalCirclePoint e s t - hA.eigenvalues i)))
      (Icc (0 : ℝ) contourPeriod) := by
    apply ContinuousOn.mul
    · exact hf.continuousOn.comp Bs.point_contDiff.continuous.continuousOn
        (fun t _ ↦ hpointOuter t)
    · apply ContinuousOn.div Bs.tangent_continuous.continuousOn
        (Bs.point_contDiff.continuous.continuousOn.sub continuousOn_const)
      intro t _
      exact sub_ne_zero.mpr fun heq ↦
        e.conformalCirclePoint_not_mem_innerDomain
          Bs.radius_pos Bs.radius_lt_one t (heq ▸ hlambda i)
  have hFcontinuous : ContinuousOn F (Icc (0 : ℝ) contourPeriod) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simpa [F, Matrix.diagonal] using hscalarContinuous i
    · simpa [F, Matrix.diagonal, hij] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℂ))
          (Icc (0 : ℝ) contourPeriod))
  have hFint : IntervalIntegrable F volume 0 contourPeriod :=
    hFcontinuous.intervalIntegrable_of_Icc contourPeriod_nonneg
  have hFintegral :
      (∫ t in (0 : ℝ)..contourPeriod, F t) =
        Matrix.diagonal (fun i ↦ f (hA.eigenvalues i) *
          ((contourPeriod : ℂ) * I)) := by
    ext i j
    change CrouzeixConjecture.matrixEntryCLM i j
        (∫ t in (0 : ℝ)..contourPeriod, F t) = _
    rw [← (CrouzeixConjecture.matrixEntryCLM i j).intervalIntegral_comp_comm
      hFint]
    by_cases hij : i = j
    · subst j
      simpa [F, CrouzeixConjecture.matrixEntryCLM, Matrix.diagonal,
        mul_comm] using
        (integral_holomorphic_cauchy_conformal_of_inner
          e Bs hsR hR1 hf (hlambda i))
    · simp [F, CrouzeixConjecture.matrixEntryCLM, Matrix.diagonal, hij]
  have hintegrand : ∀ t ∈ uIcc (0 : ℝ) contourPeriod,
      f (conformalCirclePoint e s t) •
          (conformalCircleTangent e s t •
            CrouzeixConjecture.doubleLayerResolvent A
              (conformalCirclePoint e s t)) =
        qCLM (F t) := by
    intro t _
    simpa [qCLM, CrouzeixConjecture.innerConjugationCLM, F, q] using
      functionResolventIntegrand_eq_diagonal_inner
        (sigma := conformalCirclePoint e s t)
        (tangent := conformalCircleTangent e s t) hA f
        (fun i ↦ fun heq ↦
          e.conformalCirclePoint_not_mem_innerDomain
            Bs.radius_pos Bs.radius_lt_one t (heq.symm ▸ hlambda i))
  rw [e.conformalContourMatrixEval_eq_intervalIntegral]
  rw [intervalIntegral.integral_congr hintegrand,
    qCLM.intervalIntegral_comp_comm hFint]
  change NormalizedDiskBiholomorph.conformalCauchyNormalization •
      q (∫ t in (0 : ℝ)..contourPeriod, F t) = _
  rw [hFintegral]
  have hdiag : Matrix.diagonal (fun i ↦ f (hA.eigenvalues i) *
        ((contourPeriod : ℂ) * I)) =
      ((contourPeriod : ℂ) * I) •
        Matrix.diagonal (fun i ↦ f (hA.eigenvalues i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [Matrix.diagonal, hij]
  rw [hdiag, map_smul, smul_smul]
  have hnormalization :
      NormalizedDiskBiholomorph.conformalCauchyNormalization *
        ((contourPeriod : ℂ) * I) = 1 := by
    simpa only [NormalizedDiskBiholomorph.conformalCauchyNormalization] using
      CrouzeixConjecture.cauchyNormalization_mul_period_I
  rw [hnormalization, one_smul]
  rfl

/-- Simple-spectrum approximation for a contour strictly inside the domain
on which the scalar function is holomorphic. -/
private theorem tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s R : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (conformalInnerDomain e R))
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    Tendsto (CrouzeixConjecture.simpleSpectrumHolomorphicEval A f) atTop
      (nhds (e.conformalContourMatrixEval s f A)) := by
  have hclosureSubset : closure (conformalInnerDomain e s) ⊆
      conformalInnerDomain e R := by
    rw [Bs.closure_eq_image]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedBall_subset_ball hsR hz, rfl⟩
  have hcontinuous : ContinuousOn f
      (closure (conformalInnerDomain e s)) :=
    hf.continuousOn.mono hclosureSubset
  have hinside : ∀ᶠ k in atTop,
      numericalRange (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
        conformalInnerDomain e s :=
    CrouzeixConjecture.eventually_simpleSpectrumApproximation_numericalRange_subset_open
      A Bs.domain_open hWA
  have hwithin : Tendsto
      (CrouzeixConjecture.simpleSpectrumApproximation A) atTop
      (nhdsWithin A
        {T : CMatrix n | numericalRange T ⊆ conformalInnerDomain e s}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (CrouzeixConjecture.simpleSpectrumApproximation A)
      (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A) hinside
  have hlimit : Tendsto
      (fun k ↦ e.conformalContourMatrixEval s f
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) atTop
      (nhds (e.conformalContourMatrixEval s f A)) :=
    ((e.continuousOn_conformalContourMatrixEval Bs hcontinuous) A
      hWA).tendsto.comp hwithin
  have heq :
      (fun k ↦ e.conformalContourMatrixEval s f
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) =ᶠ[atTop]
        CrouzeixConjecture.simpleSpectrumHolomorphicEval A f := by
    filter_upwards [hinside] with k hk
    exact conformalContourMatrixEval_eq_diagonalMatrixEval_of_inner
      e Bs hsR hR1 hf
      (CrouzeixConjecture.simpleSpectrumApproximation A k)
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues
          A k))
      hk
  exact hlimit.congr' heq

/-- Localized multiplicativity of the conformal contour calculus. -/
theorem conformalContourMatrixEval_mul_of_inner
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s R : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (conformalInnerDomain e R))
    (hg : DifferentiableOn ℂ g (conformalInnerDomain e R))
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    e.conformalContourMatrixEval s (fun z ↦ f z * g z) A =
      e.conformalContourMatrixEval s f A *
        e.conformalContourMatrixEval s g A := by
  have hfLimit := tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    e Bs hsR hR1 hf A hWA
  have hgLimit := tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    e Bs hsR hR1 hg A hWA
  have hmulLimit := tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    e Bs hsR hR1 (hf.mul hg) A hWA
  have hpointwise :
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A (f * g) =
        fun k ↦
          CrouzeixConjecture.simpleSpectrumHolomorphicEval A f k *
            CrouzeixConjecture.simpleSpectrumHolomorphicEval A g k := by
    funext k
    simpa only [Pi.mul_apply] using diagonalHolomorphicMatrixEval_mul
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues
          A k))
      f g
  rw [hpointwise] at hmulLimit
  exact tendsto_nhds_unique hmulLimit (hfLimit.mul hgLimit)

/-- Localized preservation of natural powers. -/
theorem conformalContourMatrixEval_pow_of_inner
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s R : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (conformalInnerDomain e R))
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (m : ℕ) :
    e.conformalContourMatrixEval s (fun z ↦ f z ^ m) A =
      e.conformalContourMatrixEval s f A ^ m := by
  have hfLimit := tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    e Bs hsR hR1 hf A hWA
  have hpowLimit := tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    e Bs hsR hR1 (hf.pow m) A hWA
  have hpointwise :
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A (f ^ m) =
        fun k ↦ (CrouzeixConjecture.simpleSpectrumHolomorphicEval A f k) ^ m := by
    funext k
    exact diagonalHolomorphicMatrixEval_pow_conformal
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues
          A k))
      f m
  rw [hpointwise] at hpowLimit
  simpa only [Pi.pow_apply] using
    tendsto_nhds_unique hpowLimit (hfLimit.pow m)

/-- Localized commutativity for two functions holomorphic on a strictly
larger conformal inner domain. -/
theorem conformalContourMatrixEval_comm_of_inner
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s R : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (conformalInnerDomain e R))
    (hg : DifferentiableOn ℂ g (conformalInnerDomain e R))
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    e.conformalContourMatrixEval s f A *
        e.conformalContourMatrixEval s g A =
      e.conformalContourMatrixEval s g A *
        e.conformalContourMatrixEval s f A := by
  rw [← conformalContourMatrixEval_mul_of_inner
    e Bs hsR hR1 hf hg A hWA]
  rw [← conformalContourMatrixEval_mul_of_inner
    e Bs hsR hR1 hg hf A hWA]
  congr 1
  funext z
  exact mul_comm _ _

/-- Localized fixed-contour companion estimate.  Boundary bounds are needed
only on the inner evaluation contour. -/
theorem norm_comp_pow_conformalContourMatrixEval_le_three_of_inner
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s R : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (hsR : s < R) (hR1 : R < 1)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (conformalInnerDomain e R))
    (hg : ∀ m : ℕ, DifferentiableOn ℂ (g m)
      (conformalInnerDomain e R))
    (hfBoundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖f (conformalCirclePoint e s t)‖ ≤ 1)
    (hgBoundary : ∀ (m : ℕ) (t : ℝ),
      t ∈ Icc (0 : ℝ) contourPeriod →
      ‖g m (conformalCirclePoint e s t)‖ ≤ 3)
    (m : ℕ) :
    ‖((matrixOperator (e.conformalContourMatrixEval s f A)) ^ m).comp
        (matrixOperator (e.conformalContourMatrixEval s (g m) A))‖ ≤
      3 * e.conformalCalculusConstant s A := by
  let h : ℂ → ℂ := fun z ↦ f z ^ m * g m z
  have hh : DifferentiableOn ℂ h (conformalInnerDomain e R) :=
    (hf.pow m).mul (hg m)
  have hclosureSubset : closure (conformalInnerDomain e s) ⊆
      conformalInnerDomain e R := by
    rw [Bs.closure_eq_image]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedBall_subset_ball hsR hz, rfl⟩
  have hhContinuous : ContinuousOn h
      (closure (conformalInnerDomain e s)) :=
    hh.continuousOn.mono hclosureSubset
  have hhBoundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖h (conformalCirclePoint e s t)‖ ≤ 3 := by
    intro t ht
    rw [show h (conformalCirclePoint e s t) =
      f (conformalCirclePoint e s t) ^ m *
        g m (conformalCirclePoint e s t) from rfl,
      norm_mul, norm_pow]
    calc
      ‖f (conformalCirclePoint e s t)‖ ^ m *
          ‖g m (conformalCirclePoint e s t)‖ ≤ 1 ^ m * 3 :=
        mul_le_mul
          (pow_le_pow_left₀ (norm_nonneg _) (hfBoundary t ht) m)
          (hgBoundary m t ht) (norm_nonneg _) (by positivity)
      _ = 3 := by simp
  have heval : e.conformalContourMatrixEval s h A =
      e.conformalContourMatrixEval s f A ^ m *
        e.conformalContourMatrixEval s (g m) A := by
    calc
      e.conformalContourMatrixEval s h A =
          e.conformalContourMatrixEval s (fun z ↦ f z ^ m) A *
            e.conformalContourMatrixEval s (g m) A := by
        simpa only [h] using
          (conformalContourMatrixEval_mul_of_inner
            e Bs hsR hR1 (hf.pow m) (hg m) A hWA)
      _ = e.conformalContourMatrixEval s f A ^ m *
            e.conformalContourMatrixEval s (g m) A := by
        rw [conformalContourMatrixEval_pow_of_inner
          e Bs hsR hR1 hf A hWA m]
  calc
    ‖((matrixOperator (e.conformalContourMatrixEval s f A)) ^ m).comp
        (matrixOperator (e.conformalContourMatrixEval s (g m) A))‖ =
        ‖matrixOperator
          (e.conformalContourMatrixEval s f A ^ m *
            e.conformalContourMatrixEval s (g m) A)‖ := by
      rw [matrixOperator_mul, matrixOperator_pow]
    _ = ‖e.conformalContourMatrixEval s f A ^ m *
          e.conformalContourMatrixEval s (g m) A‖ :=
      norm_matrixOperator _
    _ = ‖e.conformalContourMatrixEval s h A‖ := by rw [heval]
    _ ≤ 3 * e.conformalCalculusConstant s A :=
      e.norm_conformalContourMatrixEval_le
        Bs A hWA h hhContinuous 3 hhBoundary

/-! ### Identifying the outer conjugate contour with its analytic companion -/

/-- A simple-spectrum contour integral with an arbitrary continuous boundary
coefficient is diagonal evaluation of its scalar Cauchy transform. -/
private theorem conformalContourMatrixEval_eq_diagonalAngularCauchyTransform
    {n : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (b : ℂ → ℂ) (g : ℝ → ℂ) (hg : Continuous g)
    (hgdef : ∀ t, g t = b (conformalCirclePoint e r t) *
      conformalCircleTangent e r t)
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    e.conformalContourMatrixEval r b A =
      diagonalHolomorphicMatrixEval hA
        (conformalAngularCauchyTransform e r g) := by
  let q := CrouzeixConjecture.innerConjugation hA.changeBasis
  let qCLM := CrouzeixConjecture.innerConjugationCLM hA.changeBasis
  let F : ℝ → CMatrix n := fun t ↦
    Matrix.diagonal fun i ↦
      g t / (conformalCirclePoint e r t - hA.eigenvalues i)
  have hlambda (i : Fin n) :
      hA.eigenvalues i ∈ conformalInnerDomain e r := by
    apply hWA
    simpa [numericalRange_eq_radialNumericalRange] using
      (CrouzeixConjecture.matrixSpectrum_subset_numericalRange A
        (hA.eigenvalue_mem_matrixSpectrum i))
  have hscalarContinuous (i : Fin n) : Continuous
      (fun t : ℝ ↦
        g t / (conformalCirclePoint e r t - hA.eigenvalues i)) := by
    apply hg.div (B.point_contDiff.continuous.sub continuous_const)
    intro t
    exact sub_ne_zero.mpr fun heq ↦
      e.conformalCirclePoint_not_mem_innerDomain
        B.radius_pos B.radius_lt_one t (heq ▸ hlambda i)
  have hFcontinuous : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · subst j
      simpa [F, Matrix.diagonal] using hscalarContinuous i
    · simpa [F, Matrix.diagonal, hij] using
        (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℂ)))
  have hFint : IntervalIntegrable F volume 0 contourPeriod :=
    hFcontinuous.intervalIntegrable _ _
  have hFintegral :
      NormalizedDiskBiholomorph.conformalCauchyNormalization •
          (∫ t in (0 : ℝ)..contourPeriod, F t) =
        Matrix.diagonal (fun i ↦
          conformalAngularCauchyTransform e r g (hA.eigenvalues i)) := by
    ext i j
    change CrouzeixConjecture.matrixEntryCLM i j
        (NormalizedDiskBiholomorph.conformalCauchyNormalization •
          (∫ t in (0 : ℝ)..contourPeriod, F t)) = _
    rw [map_smul]
    rw [← (CrouzeixConjecture.matrixEntryCLM i j).intervalIntegral_comp_comm
      hFint]
    by_cases hij : i = j
    · subst j
      simp [F, CrouzeixConjecture.matrixEntryCLM, Matrix.diagonal,
        conformalAngularCauchyTransform]
    · simp [F, CrouzeixConjecture.matrixEntryCLM, Matrix.diagonal,
        conformalAngularCauchyTransform, hij]
  have hintegrand : ∀ t ∈ uIcc (0 : ℝ) contourPeriod,
      b (conformalCirclePoint e r t) •
          (conformalCircleTangent e r t •
            CrouzeixConjecture.doubleLayerResolvent A
              (conformalCirclePoint e r t)) =
        qCLM (F t) := by
    intro t _
    have hdiag := functionResolventIntegrand_eq_diagonal_inner
      (sigma := conformalCirclePoint e r t)
      (tangent := conformalCircleTangent e r t) hA b
      (fun i ↦ fun heq ↦
        e.conformalCirclePoint_not_mem_innerDomain
          B.radius_pos B.radius_lt_one t (heq.symm ▸ hlambda i))
    simpa [qCLM, CrouzeixConjecture.innerConjugationCLM, F, q,
      hgdef t, div_eq_mul_inv, mul_assoc] using hdiag
  rw [e.conformalContourMatrixEval_eq_intervalIntegral]
  rw [intervalIntegral.integral_congr hintegrand,
    qCLM.intervalIntegral_comp_comm hFint]
  change NormalizedDiskBiholomorph.conformalCauchyNormalization •
      q (∫ t in (0 : ℝ)..contourPeriod, F t) = _
  rw [← map_smul, hFintegral]
  rfl

/-- For a simple-spectrum matrix, the outer conjugated boundary integral is
exactly diagonal evaluation of the analytic scalar companion. -/
private theorem conformalFiniteBlaschkeConjugateCauchyMatrix_eq_diagonal
    {n q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (m : ℕ) :
    conformalFiniteBlaschkeConjugateCauchyMatrix e r c a A m =
      diagonalHolomorphicMatrixEval hA
        (conformalFiniteBlaschkeConjugateCauchyScalar e r c a m) := by
  let b : ℂ → ℂ := fun z ↦
    star (conformalScaledFiniteBlaschke e r c a z) ^ m
  let g : ℝ → ℂ := fun t ↦
    b (conformalCirclePoint e r t) * conformalCircleTangent e r t
  have hout := conformalContourMatrixEval_eq_diagonalAngularCauchyTransform
    e B b g
      (continuous_conformalFiniteBlaschkeConjugateBoundaryCoefficient
        e B c a haRadius m)
      (fun _ ↦ rfl) A hA hWA
  have heq : conformalAngularCauchyTransform e r g =
      conformalFiniteBlaschkeConjugateCauchyScalar e r c a m := by
    funext w
    unfold conformalAngularCauchyTransform
      conformalFiniteBlaschkeConjugateCauchyScalar
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [g, b]
    field_simp
  simpa only [conformalFiniteBlaschkeConjugateCauchyMatrix, b, heq] using
    hout

private theorem conformalFiniteBlaschke_outerCompanion_eq_inner_simpleSpectrum
    {n q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (m : ℕ) :
    conformalFiniteBlaschkeConjugateCauchyMatrix e r c a A m =
      e.conformalContourMatrixEval s
        (conformalFiniteBlaschkeConjugateCauchyScalar e r c a m) A := by
  have hsubset : conformalInnerDomain e s ⊆
      conformalInnerDomain e r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ball_subset_ball hsr.le hz, rfl⟩
  rw [conformalFiniteBlaschkeConjugateCauchyMatrix_eq_diagonal
    e B c a haRadius A hA (hWA.trans hsubset) m]
  symm
  exact conformalContourMatrixEval_eq_diagonalMatrixEval_of_inner
    e Bs hsr B.radius_lt_one
    (differentiableOn_conformalFiniteBlaschkeConjugateCauchyScalar
      e B c a haRadius m)
    A hA hWA

/-- A simple-spectrum identity between two fixed contour integrals extends
to every matrix by the explicit simple-spectrum approximation. -/
private theorem conformalContourMatrixEval_eq_of_simpleSpectrum_approximation
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r)
    (hsubset : conformalInnerDomain e s ⊆ conformalInnerDomain e r)
    (b g : ℂ → ℂ)
    (hb : ContinuousOn b (closure (conformalInnerDomain e r)))
    (hg : ContinuousOn g (closure (conformalInnerDomain e s)))
    (hsimple : ∀ (M : CMatrix n),
      CrouzeixConjecture.SimpleDiagonalization M →
      numericalRange M ⊆ conformalInnerDomain e s →
      e.conformalContourMatrixEval r b M =
        e.conformalContourMatrixEval s g M)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    e.conformalContourMatrixEval r b A =
      e.conformalContourMatrixEval s g A := by
  have hinsideS : ∀ᶠ k in atTop,
      numericalRange (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
        conformalInnerDomain e s :=
    CrouzeixConjecture.eventually_simpleSpectrumApproximation_numericalRange_subset_open
      A Bs.domain_open hWA
  have hinsideR : ∀ᶠ k in atTop,
      numericalRange (CrouzeixConjecture.simpleSpectrumApproximation A k) ⊆
        conformalInnerDomain e r := by
    filter_upwards [hinsideS] with k hk
    exact hk.trans hsubset
  have hwithinS : Tendsto
      (CrouzeixConjecture.simpleSpectrumApproximation A) atTop
      (nhdsWithin A
        {T : CMatrix n | numericalRange T ⊆ conformalInnerDomain e s}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (CrouzeixConjecture.simpleSpectrumApproximation A)
      (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A) hinsideS
  have hwithinR : Tendsto
      (CrouzeixConjecture.simpleSpectrumApproximation A) atTop
      (nhdsWithin A
        {T : CMatrix n | numericalRange T ⊆ conformalInnerDomain e r}) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (CrouzeixConjecture.simpleSpectrumApproximation A)
      (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A) hinsideR
  have hout : Tendsto
      (fun k ↦ e.conformalContourMatrixEval r b
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) atTop
      (nhds (e.conformalContourMatrixEval r b A)) :=
    ((e.continuousOn_conformalContourMatrixEval B hb) A
      (hWA.trans hsubset)).tendsto.comp hwithinR
  have hin : Tendsto
      (fun k ↦ e.conformalContourMatrixEval s g
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) atTop
      (nhds (e.conformalContourMatrixEval s g A)) :=
    ((e.continuousOn_conformalContourMatrixEval Bs hg) A
      hWA).tendsto.comp hwithinS
  have heq :
      (fun k ↦ e.conformalContourMatrixEval r b
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) =ᶠ[atTop]
      (fun k ↦ e.conformalContourMatrixEval s g
        (CrouzeixConjecture.simpleSpectrumApproximation A k)) := by
    filter_upwards [hinsideS] with k hk
    exact hsimple _
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues
          A k))
      hk
  exact tendsto_nhds_unique (hout.congr' heq) hin

/-- For every matrix whose numerical range is inside the inner contour, the
outer conjugated boundary integral equals the inner holomorphic functional
calculus of the scalar companion. -/
theorem conformalFiniteBlaschke_outerCompanion_eq_inner
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (m : ℕ) :
    conformalFiniteBlaschkeConjugateCauchyMatrix e r c a A m =
      e.conformalContourMatrixEval s
        (conformalFiniteBlaschkeConjugateCauchyScalar e r c a m) A := by
  let b : ℂ → ℂ := fun z ↦
    star (conformalScaledFiniteBlaschke e r c a z) ^ m
  let companion : ℂ → ℂ :=
    conformalFiniteBlaschkeConjugateCauchyScalar e r c a m
  have hsubset : conformalInnerDomain e s ⊆
      conformalInnerDomain e r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ball_subset_ball hsr.le hz, rfl⟩
  have hclosureOuter : closure (conformalInnerDomain e r) ⊆ U :=
    e.closure_conformalInnerDomain_subset B
  have hb : ContinuousOn b (closure (conformalInnerDomain e r)) :=
    (((differentiableOn_conformalScaledFiniteBlaschke
      e B c a haRadius).continuousOn.mono hclosureOuter).star).pow m
  have hcompanionDiff : DifferentiableOn ℂ companion
      (conformalInnerDomain e r) :=
    differentiableOn_conformalFiniteBlaschkeConjugateCauchyScalar
      e B c a haRadius m
  have hclosureSubset : closure (conformalInnerDomain e s) ⊆
      conformalInnerDomain e r := by
    rw [Bs.closure_eq_image]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, closedBall_subset_ball hsr hz, rfl⟩
  have hg : ContinuousOn companion
      (closure (conformalInnerDomain e s)) :=
    hcompanionDiff.continuousOn.mono hclosureSubset
  simpa only [conformalFiniteBlaschkeConjugateCauchyMatrix, b, companion]
    using conformalContourMatrixEval_eq_of_simpleSpectrum_approximation
      e Bs B hsubset b companion hb hg
        (fun M hM hWM ↦
          conformalFiniteBlaschke_outerCompanion_eq_inner_simpleSpectrum
            e Bs B hsr c a haRadius M hM hWM m)
        A hWA

/-- A holomorphic function evaluated on the outer conformal contour agrees
with its evaluation on any inner contour enclosing the numerical range. -/
theorem conformalContourMatrixEval_eq_inner
    {n : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s) :
    e.conformalContourMatrixEval r f A =
      e.conformalContourMatrixEval s f A := by
  have hsubset : conformalInnerDomain e s ⊆
      conformalInnerDomain e r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ball_subset_ball hsr.le hz, rfl⟩
  have hout := tendsto_simpleSpectrumHolomorphicEval_conformal
    e B hf A (hWA.trans hsubset)
  have hin := tendsto_simpleSpectrumHolomorphicEval_conformal_of_inner
    e Bs hsr B.radius_lt_one
      (hf.mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact e.psi_mapsTo (ball_subset_ball B.radius_lt_one.le hz)))
      A hWA
  exact tendsto_nhds_unique hout hin

/-! ### Scalar realization of the same fiber kernel -/

private theorem operatorRePart_scalarMultiplication (z : ℂ) :
    operatorRePart (scalarMultiplication z) =
      scalarMultiplication (z.re : ℂ) := by
  rw [operatorRePart, scalarMultiplication_adjoint]
  apply ContinuousLinearMap.ext
  intro w
  simp [scalarMultiplication]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring

private theorem scalarMultiplication_isPositive_of_re_nonneg
    {z : ℂ} (hz : 0 ≤ z.re) :
    (scalarMultiplication (z.re : ℂ)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro x y
    simp [inner]
    ring
  · intro x
    have heq : inner ℂ (scalarMultiplication (z.re : ℂ) x) x =
        ((z.re * Complex.normSq x : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [inner, scalarMultiplication, Complex.normSq,
          Complex.mul_re, Complex.mul_im]
        ring
      · simp [inner, scalarMultiplication, Complex.normSq,
          Complex.mul_re, Complex.mul_im]
        ring
    rw [heq, Complex.nonneg_iff]
    simp only [ofReal_re, ofReal_im, and_true]
    exact mul_nonneg hz (Complex.normSq_nonneg x)

private theorem rotated_scalar_re (normal zeta w : ℂ) :
    (normal * (zeta - w)⁻¹).re =
      orientedPointGap normal zeta w / Complex.normSq (zeta - w) := by
  rw [Complex.inv_def]
  simp only [orientedPointGap, div_eq_mul_inv, Complex.mul_re,
    Complex.mul_im, map_sub, conj_re, conj_im, sub_re, sub_im,
    ofReal_re, ofReal_im, RCLike.star_def]
  ring

private theorem rotated_scalar_positive
    {L : Set ℂ} {normal zeta w : ℂ}
    (hsupport : OrientedBoundarySupport L normal zeta)
    (hw : w ∈ interior L) :
    (operatorRePart
      (normal • scalarMultiplication ((zeta - w)⁻¹))).IsPositive := by
  have hne : zeta - w ≠ 0 := by
    intro hzero
    have hzw : zeta = w := sub_eq_zero.mp hzero
    have hgap := orientedPointGap_pos_of_mem_interior hsupport hw
    simp [orientedPointGap, hzw] at hgap
  have hre : 0 ≤ (normal * (zeta - w)⁻¹).re := by
    rw [rotated_scalar_re normal zeta w]
    exact (div_pos (orientedPointGap_pos_of_mem_interior hsupport hw)
      (Complex.normSq_pos.mpr hne)).le
  have hop : normal • scalarMultiplication ((zeta - w)⁻¹) =
      scalarMultiplication (normal * (zeta - w)⁻¹) := by
    apply ContinuousLinearMap.ext
    intro x
    simp [scalarMultiplication, mul_assoc]
  rw [hop, operatorRePart_scalarMultiplication]
  exact scalarMultiplication_isPositive_of_re_nonneg hre

/-- Scalar transverse Cauchy density on the conformal source circle. -/
def conformalScalarSourceDensity
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (w : ℂ) (alpha : Circle) : ℂ :=
  conformalCircleSourceTransverse e r alpha /
    (conformalCircleSourcePoint e r alpha - w)

private theorem integral_weighted_conformalScalarSourceDensity
    (e : NormalizedDiskBiholomorph U center) (r : ℝ)
    (h : ℂ → ℂ) (w : ℂ) :
    ∫ alpha : Circle,
        h (conformalCircleSourcePoint e r alpha) *
          conformalScalarSourceDensity e r w alpha ∂circleHaar =
      NormalizedDiskBiholomorph.conformalCauchyNormalization *
        ∫ t in (0 : ℝ)..contourPeriod,
          h (conformalCirclePoint e r t) *
            (conformalCircleTangent e r t /
              (conformalCirclePoint e r t - w)) := by
  rw [integral_circleHaar_eq_shiftedInterval _ 0]
  simp only [zero_add, contourPeriod, conformalCircleSourcePoint_exp,
    conformalScalarSourceDensity, conformalCircleSourceTransverse_exp]
  have htangent :
      (∫ t in (0 : ℝ)..2 * Real.pi,
          h (conformalCirclePoint e r t) *
            (conformalCircleTangent e r t /
              (conformalCirclePoint e r t - w))) =
        I *
          (∫ t in (0 : ℝ)..2 * Real.pi,
            h (conformalCirclePoint e r t) *
              (conformalCircleTransverse e r t /
                (conformalCirclePoint e r t - w))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp
    rw [e.conformalCircleTangent_eq_I_mul_transverse]
    field_simp
  rw [htangent]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_eq_mul]
  rw [← mul_assoc]
  congr 1
  have hcoefficient :
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) =
        NormalizedDiskBiholomorph.conformalCauchyNormalization * I := by
    unfold NormalizedDiskBiholomorph.conformalCauchyNormalization
    symm
    calc
      (-I * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)) * I =
          (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) * (-I * I) := by ring
      _ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [neg_mul, Complex.I_mul_I]
        simp
  exact hcoefficient

private theorem integrable_weighted_conformalScalarSourceDensity
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (h : ℂ → ℂ)
    (hh : ContinuousOn h (closure (conformalInnerDomain e r)))
    {w : ℂ} (hw : w ∈ conformalInnerDomain e r) :
    Integrable (fun alpha : Circle ↦
      h (conformalCircleSourcePoint e r alpha) *
        conformalScalarSourceDensity e r w alpha) circleHaar := by
  apply (integrable_circleHaar_iff_integrableOn_circleExp_Ioc _ 0).mpr
  have hpoint (t : ℝ) :
      conformalCirclePoint e r t ∈ closure (conformalInnerDomain e r) :=
    frontier_subset_closure (B.point_mapsTo_frontier (mem_univ t))
  have hscalar : Continuous (fun t : ℝ ↦
      h (conformalCirclePoint e r t)) :=
    hh.comp_continuous B.point_contDiff.continuous hpoint
  have hden : Continuous (fun t : ℝ ↦
      conformalCirclePoint e r t - w) :=
    B.point_contDiff.continuous.sub continuous_const
  have hden_ne : ∀ t : ℝ,
      conformalCirclePoint e r t - w ≠ 0 := by
    intro t hzero
    exact e.conformalCirclePoint_not_mem_innerDomain
      B.radius_pos B.radius_lt_one t (sub_eq_zero.mp hzero ▸ hw)
  have hdensity : Continuous (fun t : ℝ ↦
      conformalCircleTransverse e r t /
        (conformalCirclePoint e r t - w)) :=
    (continuous_conformalCircleTransverse e B).div hden hden_ne
  simpa only [conformalCircleSourcePoint_exp,
    conformalScalarSourceDensity,
    conformalCircleSourceTransverse_exp] using
      (hscalar.mul hdensity).integrableOn_Ioc

private theorem positive_conformalScalarSourceMoment
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {w : ℂ} (hw : w ∈ conformalInnerDomain e r) (m : ℕ) :
    ∫ alpha : Circle,
        f (conformalCircleSourcePoint e r alpha) ^ m *
          conformalScalarSourceDensity e r w alpha ∂circleHaar =
      f w ^ m := by
  rw [integral_weighted_conformalScalarSourceDensity
    (h := fun z ↦ f z ^ m)]
  have hcauchy := e.integral_banach_holomorphic_cauchy_conformal
    B (hf.pow m) hw
  simp only [smul_eq_mul] at hcauchy
  have hintegral :
      (∫ t in (0 : ℝ)..contourPeriod,
        f (conformalCirclePoint e r t) ^ m *
          (conformalCircleTangent e r t /
            (conformalCirclePoint e r t - w))) =
        ((contourPeriod : ℂ) * I) * f w ^ m := by
    simpa only [Pi.pow_apply, mul_comm] using hcauchy
  rw [hintegral, ← mul_assoc]
  have hnorm : NormalizedDiskBiholomorph.conformalCauchyNormalization *
      ((contourPeriod : ℂ) * I) = 1 := by
    simpa only [NormalizedDiskBiholomorph.conformalCauchyNormalization] using
      CrouzeixConjecture.cauchyNormalization_mul_period_I
  rw [hnorm, one_mul]

private def scalarMultiplicationCLM : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) :=
  ContinuousLinearMap.lsmul ℂ ℂ

@[simp] private theorem scalarMultiplicationCLM_apply (z : ℂ) :
    scalarMultiplicationCLM z = scalarMultiplication z := by
  rfl

/-- The scalar specialization of the physical conformal fiber resolvent. -/
noncomputable def conformalScalarFiberResolventData
    {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (ha : BlaschkeZeros a)
    (w : ℂ) (hw : w ∈ conformalInnerDomain e r) :
    FiberResolventData
      (finiteBlaschkeMeasurableFiberEnumeration c a ha) ℂ where
  normal := conformalCircleSourceNormal e B
  kappa := fun alpha ↦ finiteBlaschkeWeight a (alpha : ℂ) /
    conformalCircleSourceSpeed e r alpha
  kappa_pos := fun alpha ↦ div_pos
    (finiteBlaschkeWeight_pos a ha alpha)
    (conformalCircleSourceSpeed_pos e B alpha)
  shiftedResolvent := fun alpha ↦
    scalarMultiplication
      ((conformalCircleSourcePoint e r alpha - w)⁻¹)
  rotatedPositive := by
    intro alpha
    apply rotated_scalar_positive
      (conformalCircleSource_orientedBoundarySupport e B alpha)
    exact interior_maximal subset_closure B.domain_open hw

private theorem arcLengthScalarSourceIntegrand_eq
    {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (ha : BlaschkeZeros a)
    (w : ℂ) (hw : w ∈ conformalInnerDomain e r)
    (alpha : Circle) :
    arcLengthFiberSourceIntegrand c a ha
        (conformalCircleSourceSpeed e r)
        (conformalScalarFiberResolventData e B c a ha w hw) alpha =
      scalarMultiplication
        (conformalScalarSourceDensity e r w alpha) := by
  unfold arcLengthFiberSourceIntegrand fiberSourceIntegrand
  change (conformalCircleSourceSpeed e r alpha : ℂ) •
      ((conformalCircleSourceNormal e B alpha : ℂ) •
        scalarMultiplication
          ((conformalCircleSourcePoint e r alpha - w)⁻¹)) =
    scalarMultiplication (conformalScalarSourceDensity e r w alpha)
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.smul_apply, scalarMultiplication_apply,
    smul_eq_mul]
  change (conformalCircleSourceSpeed e r alpha : ℂ) *
      ((conformalCircleSourceNormal e B alpha : ℂ) *
        ((conformalCircleSourcePoint e r alpha - w)⁻¹ * x)) =
      conformalScalarSourceDensity e r w alpha * x
  rw [← mul_assoc, show (conformalCircleSourceSpeed e r alpha : ℂ) *
      (conformalCircleSourceNormal e B alpha : ℂ) =
        conformalCircleSourceTransverse e r alpha by
      rw [mul_comm]
      exact conformalCircleSourceNormal_mul_speed e B alpha]
  simp only [conformalScalarSourceDensity, div_eq_mul_inv]
  ring

private theorem integrable_arcLengthScalarSourceIntegrand
    {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (ha : BlaschkeZeros a)
    (w : ℂ) (hw : w ∈ conformalInnerDomain e r) :
    Integrable (arcLengthFiberSourceIntegrand c a ha
      (conformalCircleSourceSpeed e r)
      (conformalScalarFiberResolventData e B c a ha w hw)) circleHaar := by
  have hscalar := integrable_weighted_conformalScalarSourceDensity e B
    (fun _ ↦ 1) continuousOn_const hw
  have hop := scalarMultiplicationCLM.integrable_comp hscalar
  apply hop.congr
  exact Filter.Eventually.of_forall fun alpha ↦ by
    rw [arcLengthScalarSourceIntegrand_eq e B c a ha w hw alpha]
    simpa only [one_mul] using
      (scalarMultiplicationCLM_apply
        (conformalScalarSourceDensity e r w alpha))

/-- Exact positive and conjugate moments for the scalar conformal fiber. -/
theorem conformalScalarArcLengthSourceMomentData
    {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (w : ℂ) (hw : w ∈ conformalInnerDomain e r) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    FiniteBlaschkeArcLengthSourceMomentData c a ha
      (conformalCircleSourceSpeed e r)
      (conformalScalarFiberResolventData e B c a ha w hw)
      (scalarMultiplication (conformalScaledFiniteBlaschke e r c a w))
      (fun m ↦ scalarMultiplication
        (conformalFiniteBlaschkeConjugateCauchyScalar e r c a m w)) := by
  dsimp only
  let ha : BlaschkeZeros a :=
    fun i ↦ (haRadius i).trans B.radius_lt_one
  let f : ℂ → ℂ := conformalScaledFiniteBlaschke e r c a
  let D := conformalScalarFiberResolventData e B c a ha w hw
  have hf : DifferentiableOn ℂ f U :=
    differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius
  have hsource (alpha : Circle) :
      arcLengthFiberSourceIntegrand c a ha
          (conformalCircleSourceSpeed e r) D alpha =
        scalarMultiplication
          (conformalScalarSourceDensity e r w alpha) :=
    arcLengthScalarSourceIntegrand_eq e B c a ha w hw alpha
  constructor
  · exact integrable_arcLengthScalarSourceIntegrand
      e B c a ha w hw
  · intro m
    have hscalarInt : Integrable (fun alpha : Circle ↦
        f (conformalCircleSourcePoint e r alpha) ^ m *
          conformalScalarSourceDensity e r w alpha) circleHaar :=
      integrable_weighted_conformalScalarSourceDensity e B
        (fun z ↦ f z ^ m)
        ((hf.pow m).continuousOn.mono
          (closure_conformalInnerDomain_subset_chart e B)) hw
    calc
      ∫ alpha : Circle,
          ((finiteBlaschkeCircleMap c a ha alpha : Circle) : ℂ) ^ m •
            arcLengthFiberSourceIntegrand c a ha
              (conformalCircleSourceSpeed e r) D alpha ∂circleHaar =
          ∫ alpha : Circle,
            scalarMultiplicationCLM
              (f (conformalCircleSourcePoint e r alpha) ^ m *
                conformalScalarSourceDensity e r w alpha) ∂circleHaar := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun alpha ↦ by
              dsimp
              rw [hsource alpha]
              rw [show f (conformalCircleSourcePoint e r alpha) =
                finiteBlaschke c a (alpha : ℂ) by
                  exact conformalScaledFiniteBlaschke_sourcePoint
                    e B c a alpha]
              apply ContinuousLinearMap.ext
              intro x
              simp [scalarMultiplicationCLM, mul_assoc]
      _ = scalarMultiplicationCLM
          (∫ alpha : Circle,
            f (conformalCircleSourcePoint e r alpha) ^ m *
              conformalScalarSourceDensity e r w alpha ∂circleHaar) :=
        scalarMultiplicationCLM.integral_comp_comm hscalarInt
      _ = scalarMultiplication (f w ^ m) := by
        rw [positive_conformalScalarSourceMoment e B hf hw m]
        rfl
      _ = scalarMultiplication (f w) ^ m := by
        rw [scalarMultiplication_pow]
  · intro m _
    let b : ℂ → ℂ := fun z ↦ star (f z) ^ m
    have hbcont : ContinuousOn b
        (closure (conformalInnerDomain e r)) :=
      (((hf.continuousOn.mono
        (closure_conformalInnerDomain_subset_chart e B)).star).pow m)
    have hscalarInt : Integrable (fun alpha : Circle ↦
        b (conformalCircleSourcePoint e r alpha) *
          conformalScalarSourceDensity e r w alpha) circleHaar :=
      integrable_weighted_conformalScalarSourceDensity e B b hbcont hw
    calc
      ∫ alpha : Circle,
          circleConj (finiteBlaschkeCircleMap c a ha alpha) ^ m •
            arcLengthFiberSourceIntegrand c a ha
              (conformalCircleSourceSpeed e r) D alpha ∂circleHaar =
          ∫ alpha : Circle,
            scalarMultiplicationCLM
              (b (conformalCircleSourcePoint e r alpha) *
                conformalScalarSourceDensity e r w alpha) ∂circleHaar := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun alpha ↦ by
              dsimp
              rw [hsource alpha]
              rw [circleConj_eq_conj, coe_finiteBlaschkeCircleMap]
              apply ContinuousLinearMap.ext
              intro x
              simp [b, scalarMultiplicationCLM, mul_assoc,
                show f (conformalCircleSourcePoint e r alpha) =
                  finiteBlaschke c a (alpha : ℂ) by
                    exact conformalScaledFiniteBlaschke_sourcePoint
                      e B c a alpha]
      _ = scalarMultiplicationCLM
          (∫ alpha : Circle,
            b (conformalCircleSourcePoint e r alpha) *
              conformalScalarSourceDensity e r w alpha ∂circleHaar) :=
        scalarMultiplicationCLM.integral_comp_comm hscalarInt
      _ = scalarMultiplication
          (conformalFiniteBlaschkeConjugateCauchyScalar
            e r c a m w) := by
        rw [integral_weighted_conformalScalarSourceDensity]
        rfl

/-- Scalar finite-fiber change of variables, with no new analytic
assumption beyond membership of the scalar point in the conformal domain. -/
theorem conformalScalarFiberChangeOfVariables
    {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (w : ℂ) (hw : w ∈ conformalInnerDomain e r) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    FiberChangeOfVariables
      (conformalScalarFiberResolventData e B c a ha w hw)
      (scalarMultiplication (conformalScaledFiniteBlaschke e r c a w))
      (fun m ↦ scalarMultiplication
        (conformalFiniteBlaschkeConjugateCauchyScalar e r c a m w)) := by
  dsimp only
  apply fiberChangeOfVariables_of_arcLengthSourceMoments
    c a (fun i ↦ (haRadius i).trans B.radius_lt_one)
    (conformalCircleSourceSpeed e r)
    (conformalCircleSourceSpeed_pos e B)
    (conformalScalarFiberResolventData e B c a
      (fun i ↦ (haRadius i).trans B.radius_lt_one) w hw)
    (fun _ ↦ rfl)
  exact conformalScalarArcLengthSourceMomentData
    e B c a haRadius w hw

/-- A single admissible Blaschke factor is contractive in the open unit
disk. -/
theorem norm_blaschkeFactor_le_one_of_mem_unitDisk
    {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blaschkeFactor a z‖ ≤ 1 := by
  have hzNorm : ‖z‖ < 1 := by
    simpa only [mem_ball_zero_iff] using hz
  have hden : 1 - star a * z ≠ 0 :=
    blaschke_denominator_ne_zero ha hzNorm.le
  rw [blaschkeFactor, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hden)).mpr
    (norm_sub_lt_norm_one_sub_star_mul ha hzNorm).le

/-- A finite Blaschke product is contractive in the open unit disk. -/
theorem norm_finiteBlaschke_le_one_of_mem_unitDisk
    {q : ℕ} (c : Circle) (a : Fin q → ℂ)
    (ha : BlaschkeZeros a) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖finiteBlaschke c a z‖ ≤ 1 := by
  rw [finiteBlaschke, norm_mul, Circle.norm_coe, one_mul, norm_prod]
  exact Finset.prod_le_one
    (fun i _ ↦ norm_nonneg (blaschkeFactor (a i) z))
    (fun i _ ↦ norm_blaschkeFactor_le_one_of_mem_unitDisk
      (ha i) hz)

/-- The scaled conformal finite Blaschke product is contractive throughout
the conformal inner domain. -/
theorem norm_conformalScaledFiniteBlaschke_le_one
    {q : ℕ}
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    {w : ℂ} (hw : w ∈ conformalInnerDomain e r) :
    ‖conformalScaledFiniteBlaschke e r c a w‖ ≤ 1 := by
  rcases hw with ⟨z, hz, rfl⟩
  have hzUnit : z ∈ ball (0 : ℂ) 1 :=
    ball_subset_ball B.radius_lt_one.le hz
  have hr : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr B.radius_pos.ne'
  have hscaled : z / (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos B.radius_pos]
    exact (div_lt_one B.radius_pos).mpr
      (by simpa only [mem_ball_zero_iff] using hz)
  unfold conformalScaledFiniteBlaschke
  rw [e.phi_psi hzUnit]
  exact norm_finiteBlaschke_le_one_of_mem_unitDisk c a
    (fun i ↦ (haRadius i).trans B.radius_lt_one) hscaled

/-- The analytic scalar companion satisfies the universal pointwise bound
three throughout the outer conformal inner domain. -/
theorem norm_conformalFiniteBlaschkeConjugateCauchyScalar_le_three
    {q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    {w : ℂ} (hw : w ∈ conformalInnerDomain e r)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖conformalFiniteBlaschkeConjugateCauchyScalar e r c a m w‖ ≤ 3 := by
  exact scalar_companion_norm_le_three
    (conformalScalarFiberChangeOfVariables e B c a haRadius w hw)
    (norm_conformalScaledFiniteBlaschke_le_one e B c a haRadius hw)
    m hm

/-- Every positive source moment is the corresponding power of the
finite-Blaschke conformal functional-calculus value. -/
theorem conformalFiniteBlaschke_positiveSourceMoment
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (m : ℕ) :
    ∫ alpha : Circle,
        ((finiteBlaschkeCircleMap c a
          (fun i ↦ (haRadius i).trans B.radius_lt_one) alpha : Circle) : ℂ) ^ m •
          conformalCircleSourceOperatorDensity e r A alpha
          ∂circleHaar =
      conformalFiniteBlaschkeOperatorEval e r c a A ^ m := by
  let ha : BlaschkeZeros a := fun i ↦ (haRadius i).trans B.radius_lt_one
  let f : ℂ → ℂ := conformalScaledFiniteBlaschke e r c a
  have hf : DifferentiableOn ℂ f U :=
    differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius
  have hfContinuous : ContinuousOn (fun z ↦ f z ^ m)
      (closure (conformalInnerDomain e r)) :=
    (hf.pow m).continuousOn.mono
      (closure_conformalInnerDomain_subset_chart e B)
  calc
    ∫ alpha : Circle,
        ((finiteBlaschkeCircleMap c a ha alpha : Circle) : ℂ) ^ m •
          conformalCircleSourceOperatorDensity e r A alpha
          ∂circleHaar =
        ∫ alpha : Circle,
          f (conformalCircleSourcePoint e r alpha) ^ m •
            conformalCircleSourceOperatorDensity e r A alpha
            ∂circleHaar := by
              congr 1
              funext alpha
              rw [show f (conformalCircleSourcePoint e r alpha) =
                finiteBlaschke c a (alpha : ℂ) by
                  exact conformalScaledFiniteBlaschke_sourcePoint
                    e B c a alpha]
              rw [coe_finiteBlaschkeCircleMap]
    _ = matrixOperator
        (e.conformalContourMatrixEval r (fun z ↦ f z ^ m) A) :=
      integral_smul_conformalCircleSourceOperatorDensity
        e B hfContinuous A hWA
    _ = matrixOperator (e.conformalContourMatrixEval r f A ^ m) := by
      rw [conformalContourMatrixEval_pow e B hf A hWA m]
    _ = conformalFiniteBlaschkeOperatorEval e r c a A ^ m := by
      rw [matrixOperator_pow]
      rfl

/-- The negative source moment is the concrete positive-sign conjugate
Cauchy companion.  The minus sign used in the manuscript's Fourier
remainder appears later from `R = P - K`. -/
theorem conformalFiniteBlaschke_negativeSourceMoment
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (m : ℕ) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    ∫ alpha : Circle,
        circleConj (finiteBlaschkeCircleMap c a ha alpha) ^ m •
          conformalCircleSourceOperatorDensity e r A alpha
          ∂circleHaar =
      conformalFiniteBlaschkeConjugateCauchyOperator e r c a A m := by
  dsimp only
  let f : ℂ → ℂ := conformalScaledFiniteBlaschke e r c a
  have hf : DifferentiableOn ℂ f U :=
    differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius
  have hconjContinuous : ContinuousOn (fun z ↦ star (f z) ^ m)
      (closure (conformalInnerDomain e r)) :=
    ((hf.continuousOn.mono
      (closure_conformalInnerDomain_subset_chart e B)).star).pow m
  calc
    ∫ alpha : Circle,
        circleConj (finiteBlaschkeCircleMap c a
          (fun i ↦ (haRadius i).trans B.radius_lt_one) alpha) ^ m •
          conformalCircleSourceOperatorDensity e r A alpha
          ∂circleHaar =
        ∫ alpha : Circle,
          star (f (conformalCircleSourcePoint e r alpha)) ^ m •
            conformalCircleSourceOperatorDensity e r A alpha
            ∂circleHaar := by
              congr 1
              funext alpha
              rw [circleConj_eq_conj, coe_finiteBlaschkeCircleMap]
              rw [show f (conformalCircleSourcePoint e r alpha) =
                finiteBlaschke c a (alpha : ℂ) by
                  exact conformalScaledFiniteBlaschke_sourcePoint
                    e B c a alpha]
    _ = matrixOperator
        (e.conformalContourMatrixEval r (fun z ↦ star (f z) ^ m) A) :=
      integral_smul_conformalCircleSourceOperatorDensity
        e B hconjContinuous A hWA
    _ = conformalFiniteBlaschkeConjugateCauchyOperator e r c a A m := rfl

/-! ## Identification with the physical arc-length fiber data -/

/-- The speed-weighted source integrand of the physical fiber data is
literally the operator realization of the transverse Cauchy density. -/
theorem arcLengthFiberSourceIntegrand_conformal_eq
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (A : CMatrix n)
    (hsupport : ∀ alpha : Circle,
      StrictSupportingHalfPlane A
        (conformalCircleSourceNormal e B alpha : ℂ)
        (conformalCircleSourcePoint e r alpha))
    (alpha : Circle) :
    arcLengthFiberSourceIntegrand c a ha
        (conformalCircleSourceSpeed e r)
        (finiteBlaschkeArcLengthMatrixResolventData c a ha
          (conformalCircleSourceSpeed e r)
          (conformalCircleSourceSpeed_pos e B) A
          (conformalCircleSourcePoint e r)
          (conformalCircleSourceNormal e B) hsupport) alpha =
      conformalCircleSourceOperatorDensity e r A alpha := by
  simp only [arcLengthFiberSourceIntegrand, fiberSourceIntegrand,
    finiteBlaschkeArcLengthMatrixResolventData, matrixFiberResolventData]
  simp only [smul_smul]
  rw [show ((conformalCircleSourceSpeed e r alpha : ℂ) *
      (conformalCircleSourceNormal e B alpha : ℂ)) =
      conformalCircleSourceTransverse e r alpha by
        rw [mul_comm]
        exact conformalCircleSourceNormal_mul_speed e B alpha]
  simp only [conformalCircleSourceOperatorDensity,
    conformalCircleSourceMatrixDensity]
  calc
    conformalCircleSourceTransverse e r alpha •
        matrixOperator
          (shiftedMatrix A (conformalCircleSourcePoint e r alpha))⁻¹ =
      matrixOperator
        (conformalCircleSourceTransverse e r alpha •
          (shiftedMatrix A (conformalCircleSourcePoint e r alpha))⁻¹) :=
        (map_smul (matrixOperatorCLM (n := n)) _ _).symm
    _ = matrixOperator
        (conformalCircleSourceTransverse e r alpha •
          CrouzeixConjecture.doubleLayerResolvent A
            (conformalCircleSourcePoint e r alpha)) := by
      congr 2
      simp [shiftedMatrix, CrouzeixConjecture.doubleLayerResolvent,
        Algebra.algebraMap_eq_smul_one]

/-- Once the supporting-half-plane statement is available, the conformal
source density supplies all of the arc-length-correct source moments.  This
lemma isolates the analytic moment calculation from the geometric proof that
the conformal radial normal is the outward supporting normal. -/
theorem conformalFiniteBlaschkeArcLengthSourceMomentData_of_support
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (hsupport : ∀ alpha : Circle,
      StrictSupportingHalfPlane A
        (conformalCircleSourceNormal e B alpha : ℂ)
        (conformalCircleSourcePoint e r alpha)) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    FiniteBlaschkeArcLengthSourceMomentData c a ha
      (conformalCircleSourceSpeed e r)
      (finiteBlaschkeArcLengthMatrixResolventData c a ha
        (conformalCircleSourceSpeed e r)
        (conformalCircleSourceSpeed_pos e B) A
        (conformalCircleSourcePoint e r)
        (conformalCircleSourceNormal e B) hsupport)
      (conformalFiniteBlaschkeOperatorEval e r c a A)
      (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A) := by
  dsimp only
  let D := finiteBlaschkeArcLengthMatrixResolventData c a
    (fun i ↦ (haRadius i).trans B.radius_lt_one)
    (conformalCircleSourceSpeed e r)
    (conformalCircleSourceSpeed_pos e B) A
    (conformalCircleSourcePoint e r)
    (conformalCircleSourceNormal e B) hsupport
  have hsource : ∀ alpha : Circle,
      arcLengthFiberSourceIntegrand c a
          (fun i ↦ (haRadius i).trans B.radius_lt_one)
          (conformalCircleSourceSpeed e r) D alpha =
        conformalCircleSourceOperatorDensity e r A alpha := by
    intro alpha
    exact arcLengthFiberSourceIntegrand_conformal_eq e B c a
      (fun i ↦ (haRadius i).trans B.radius_lt_one) A hsupport alpha
  constructor
  · exact (integrable_conformalCircleSourceOperatorDensity e B A hWA).congr
      (Filter.Eventually.of_forall fun alpha ↦ (hsource alpha).symm)
  · intro m
    calc
      ∫ alpha : Circle,
          ((finiteBlaschkeCircleMap c a
            (fun i ↦ (haRadius i).trans B.radius_lt_one) alpha : Circle) : ℂ) ^ m •
            arcLengthFiberSourceIntegrand c a
              (fun i ↦ (haRadius i).trans B.radius_lt_one)
              (conformalCircleSourceSpeed e r) D alpha
            ∂circleHaar =
          ∫ alpha : Circle,
            ((finiteBlaschkeCircleMap c a
              (fun i ↦ (haRadius i).trans B.radius_lt_one) alpha : Circle) : ℂ) ^ m •
              conformalCircleSourceOperatorDensity e r A alpha
              ∂circleHaar := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun alpha ↦ by
                  change _ • arcLengthFiberSourceIntegrand c a
                      (fun i ↦ (haRadius i).trans B.radius_lt_one)
                      (conformalCircleSourceSpeed e r) D alpha =
                    _ • conformalCircleSourceOperatorDensity e r A alpha
                  rw [hsource alpha]
      _ = conformalFiniteBlaschkeOperatorEval e r c a A ^ m :=
        conformalFiniteBlaschke_positiveSourceMoment
          e B c a haRadius A hWA m
  · intro m _hm
    calc
      ∫ alpha : Circle,
          circleConj (finiteBlaschkeCircleMap c a
            (fun i ↦ (haRadius i).trans B.radius_lt_one) alpha) ^ m •
            arcLengthFiberSourceIntegrand c a
              (fun i ↦ (haRadius i).trans B.radius_lt_one)
              (conformalCircleSourceSpeed e r) D alpha
            ∂circleHaar =
          ∫ alpha : Circle,
            circleConj (finiteBlaschkeCircleMap c a
              (fun i ↦ (haRadius i).trans B.radius_lt_one) alpha) ^ m •
              conformalCircleSourceOperatorDensity e r A alpha
              ∂circleHaar := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun alpha ↦ by
                  change _ • arcLengthFiberSourceIntegrand c a
                      (fun i ↦ (haRadius i).trans B.radius_lt_one)
                      (conformalCircleSourceSpeed e r) D alpha =
                    _ • conformalCircleSourceOperatorDensity e r A alpha
                  rw [hsource alpha]
      _ = conformalFiniteBlaschkeConjugateCauchyOperator e r c a A m :=
        conformalFiniteBlaschke_negativeSourceMoment
          e B c a haRadius A hWA m

/-- Concrete sheetwise change of variables after the supporting geometry has
been identified.  The only change-of-variables theorem used here is the
proved finite-Blaschke measurable-sheet formula. -/
theorem conformalFiniteBlaschkeFiberChangeOfVariables_of_support
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r)
    (hsupport : ∀ alpha : Circle,
      StrictSupportingHalfPlane A
        (conformalCircleSourceNormal e B alpha : ℂ)
        (conformalCircleSourcePoint e r alpha)) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    FiberChangeOfVariables
      (finiteBlaschkeArcLengthMatrixResolventData c a ha
        (conformalCircleSourceSpeed e r)
        (conformalCircleSourceSpeed_pos e B) A
        (conformalCircleSourcePoint e r)
        (conformalCircleSourceNormal e B) hsupport)
      (conformalFiniteBlaschkeOperatorEval e r c a A)
      (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A) := by
  dsimp only
  exact finiteBlaschkeArcLengthMatrixFiberChangeOfVariables c a
    (fun i ↦ (haRadius i).trans B.radius_lt_one)
    (conformalCircleSourceSpeed e r)
    (conformalCircleSourceSpeed_pos e B) A
    (conformalCircleSourcePoint e r)
    (conformalCircleSourceNormal e B) hsupport
    (conformalFiniteBlaschkeOperatorEval e r c a A)
    (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A)
    (conformalFiniteBlaschkeArcLengthSourceMomentData_of_support
      e B c a haRadius A hWA hsupport)

/-- Fully concrete conformal source moments.  The supporting-half-plane
input has now been discharged from numerical-range containment and convexity
of the conformal inner domain. -/
theorem conformalFiniteBlaschkeArcLengthSourceMomentData
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    let hsupport :=
      conformalCircleSource_strictSupportingHalfPlane e B A hWA
    FiniteBlaschkeArcLengthSourceMomentData c a ha
      (conformalCircleSourceSpeed e r)
      (finiteBlaschkeArcLengthMatrixResolventData c a ha
        (conformalCircleSourceSpeed e r)
        (conformalCircleSourceSpeed_pos e B) A
        (conformalCircleSourcePoint e r)
        (conformalCircleSourceNormal e B) hsupport)
      (conformalFiniteBlaschkeOperatorEval e r c a A)
      (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A) := by
  dsimp only
  exact conformalFiniteBlaschkeArcLengthSourceMomentData_of_support
    e B c a haRadius A hWA
    (conformalCircleSource_strictSupportingHalfPlane e B A hWA)

/-- Fully concrete boundary-fiber change of variables on the conformal
circle, with physical derivative `kappa_B/rho` and no remaining support or
sheet-enumeration hypothesis. -/
theorem conformalFiniteBlaschkeFiberChangeOfVariables
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    let hsupport :=
      conformalCircleSource_strictSupportingHalfPlane e B A hWA
    FiberChangeOfVariables
      (finiteBlaschkeArcLengthMatrixResolventData c a ha
        (conformalCircleSourceSpeed e r)
        (conformalCircleSourceSpeed_pos e B) A
        (conformalCircleSourcePoint e r)
        (conformalCircleSourceNormal e B) hsupport)
      (conformalFiniteBlaschkeOperatorEval e r c a A)
      (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A) := by
  dsimp only
  exact conformalFiniteBlaschkeFiberChangeOfVariables_of_support
    e B c a haRadius A hWA
    (conformalCircleSource_strictSupportingHalfPlane e B A hWA)

/-- Literal positive matrix kernel presentation corresponding to the same
conformal fiber data. -/
noncomputable def conformalFiniteBlaschkeMatrixFiberKernelPresentation
    {n q : ℕ} [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    let hsupport :=
      conformalCircleSource_strictSupportingHalfPlane e B A hWA
    MatrixFiberKernelPresentation
      (finiteBlaschkeArcLengthMatrixResolventData c a ha
        (conformalCircleSourceSpeed e r)
        (conformalCircleSourceSpeed_pos e B) A
        (conformalCircleSourcePoint e r)
        (conformalCircleSourceNormal e B) hsupport) := by
  dsimp only
  exact finiteBlaschkeArcLengthMatrixFiberKernelPresentation c a
    (fun i ↦ (haRadius i).trans B.radius_lt_one)
    (conformalCircleSourceSpeed e r)
    (conformalCircleSourceSpeed_pos e B) A
    (conformalCircleSourcePoint e r)
    (conformalCircleSourceNormal e B)
    (conformalCircleSource_strictSupportingHalfPlane e B A hWA)

/-- The exact pair of fiber facts consumed by
`matrix_norm_le_two_of_concreteFixedDomainData`: moment change of variables
and a positive literal matrix-kernel presentation, sharing definitionally the
same resolvent datum. -/
noncomputable def conformalFiniteBlaschke_concreteFixedDomainFiberData
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {r : ℝ}
    (B : ConformalCircleBoundaryData e r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n)
    (hWA : numericalRange A ⊆ conformalInnerDomain e r) :
    let ha : BlaschkeZeros a :=
      fun i ↦ (haRadius i).trans B.radius_lt_one
    let hsupport :=
      conformalCircleSource_strictSupportingHalfPlane e B A hWA
    let D := finiteBlaschkeArcLengthMatrixResolventData c a ha
      (conformalCircleSourceSpeed e r)
      (conformalCircleSourceSpeed_pos e B) A
      (conformalCircleSourcePoint e r)
      (conformalCircleSourceNormal e B) hsupport
    {_K : MatrixFiberKernelPresentation D //
      FiberChangeOfVariables D
        (conformalFiniteBlaschkeOperatorEval e r c a A)
        (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A)} := by
  dsimp only
  exact ⟨conformalFiniteBlaschkeMatrixFiberKernelPresentation
      e B c a haRadius A hWA,
    conformalFiniteBlaschkeFiberChangeOfVariables
      e B c a haRadius A hWA⟩

/-! ## Closed fixed-domain analytic assembly -/

/-- The conjugate companion commutes with the scaled finite-Blaschke matrix
value.  Both operators are identified with holomorphic evaluations on an
inner contour before commutativity is applied. -/
theorem conformalFiniteBlaschke_companion_comm
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (m : ℕ) :
    (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A m).comp
        (conformalFiniteBlaschkeOperatorEval e r c a A) =
      (conformalFiniteBlaschkeOperatorEval e r c a A).comp
        (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A m) := by
  let f : ℂ → ℂ := conformalScaledFiniteBlaschke e r c a
  let g : ℂ → ℂ :=
    conformalFiniteBlaschkeConjugateCauchyScalar e r c a m
  have hf : DifferentiableOn ℂ f (conformalInnerDomain e r) :=
    (differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius).mono
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact e.psi_mapsTo (ball_subset_ball B.radius_lt_one.le hz))
  have hg : DifferentiableOn ℂ g (conformalInnerDomain e r) :=
    differentiableOn_conformalFiniteBlaschkeConjugateCauchyScalar
      e B c a haRadius m
  have hF : conformalFiniteBlaschkeMatrixEval e r c a A =
      e.conformalContourMatrixEval s f A := by
    exact conformalContourMatrixEval_eq_inner e Bs B hsr
      (differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius)
      A hWA
  have hG : conformalFiniteBlaschkeConjugateCauchyMatrix e r c a A m =
      e.conformalContourMatrixEval s g A :=
    conformalFiniteBlaschke_outerCompanion_eq_inner
      e Bs B hsr c a haRadius A hWA m
  rw [conformalFiniteBlaschkeConjugateCauchyOperator,
    conformalFiniteBlaschkeOperatorEval]
  rw [← matrixOperator_mul, ← matrixOperator_mul]
  congr 1
  rw [hF, hG]
  exact (conformalContourMatrixEval_comm_of_inner
    e Bs hsr B.radius_lt_one hf hg A hWA).symm

/-- The precise uniform companion-calculus estimate consumed by the boxed
fixed-domain recurrence. -/
theorem norm_comp_pow_conformalFiniteBlaschke_le_three
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (m : ℕ) (hm : 1 ≤ m) :
    ‖((conformalFiniteBlaschkeOperatorEval e r c a A) ^ m).comp
        (conformalFiniteBlaschkeConjugateCauchyOperator e r c a A m)‖ ≤
      3 * e.conformalCalculusConstant s A := by
  let f : ℂ → ℂ := conformalScaledFiniteBlaschke e r c a
  let g : ℂ → ℂ :=
    conformalFiniteBlaschkeConjugateCauchyScalar e r c a m
  have hfU : DifferentiableOn ℂ f U :=
    differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius
  have hf : DifferentiableOn ℂ f (conformalInnerDomain e r) :=
    hfU.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact e.psi_mapsTo (ball_subset_ball B.radius_lt_one.le hz))
  have hg : DifferentiableOn ℂ g (conformalInnerDomain e r) :=
    differentiableOn_conformalFiniteBlaschkeConjugateCauchyScalar
      e B c a haRadius m
  have hpoint (t : ℝ) :
      conformalCirclePoint e s t ∈ conformalInnerDomain e r := by
    refine ⟨circleMap 0 s t, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos Bs.radius_pos]
    exact hsr
  have hfBoundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      ‖f (conformalCirclePoint e s t)‖ ≤ 1 := by
    intro t _
    exact norm_conformalScaledFiniteBlaschke_le_one
      e B c a haRadius (hpoint t)
  have hgBoundary : ∀ (_k : ℕ) (t : ℝ),
      t ∈ Icc (0 : ℝ) contourPeriod →
      ‖g (conformalCirclePoint e s t)‖ ≤ 3 := by
    intro _ t _
    exact norm_conformalFiniteBlaschkeConjugateCauchyScalar_le_three
      e B c a haRadius (hpoint t) m hm
  have hF : conformalFiniteBlaschkeMatrixEval e r c a A =
      e.conformalContourMatrixEval s f A :=
    conformalContourMatrixEval_eq_inner e Bs B hsr hfU A hWA
  have hG : conformalFiniteBlaschkeConjugateCauchyMatrix e r c a A m =
      e.conformalContourMatrixEval s g A :=
    conformalFiniteBlaschke_outerCompanion_eq_inner
      e Bs B hsr c a haRadius A hWA m
  rw [conformalFiniteBlaschkeOperatorEval,
    conformalFiniteBlaschkeConjugateCauchyOperator, hF, hG]
  exact norm_comp_pow_conformalContourMatrixEval_le_three_of_inner
    e Bs hsr B.radius_lt_one A hWA f (fun _ ↦ g) hf
      (fun _ ↦ hg) hfBoundary hgBoundary m

/-- **Concrete fixed-domain Luo inequality.**  For the scaled finite
Blaschke function
`conformalScaledFiniteBlaschke e r c a`, the concrete conformal fiber
kernel, scalar companion bound, inner-contour calculus and recurrence
assemble to the sharp matrix estimate. -/
theorem norm_conformalFiniteBlaschkeMatrixEval_le_two
    {n q : ℕ} [NeZero n] [NeZero q]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (hspec : realSpectralRadius
      (conformalFiniteBlaschkeMatrixEval e r c a A) < 1) :
    ‖conformalFiniteBlaschkeMatrixEval e r c a A‖ ≤ 2 := by
  let F := conformalFiniteBlaschkeMatrixEval e r c a A
  have hsubset : conformalInnerDomain e s ⊆
      conformalInnerDomain e r := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ball_subset_ball hsr.le hz, rfl⟩
  let data := conformalFiniteBlaschke_concreteFixedDomainFiberData
    e B c a haRadius A (hWA.trans hsubset)
  exact matrix_norm_le_two_of_concreteFixedDomainData
    (Nat.pos_of_ne_zero (NeZero.ne n)) F hspec data.property data.val
      (e.conformalCalculusConstant s A)
      (fun m ↦ conformalFiniteBlaschke_companion_comm
        e Bs B hsr c a haRadius A hWA m)
      (fun m hm ↦ norm_comp_pow_conformalFiniteBlaschke_le_three
        e Bs B hsr c a haRadius A hWA m hm)

/-- Inner-contour form used by the varying-radius Schur reduction.  The
finite product has positive degree `q`; the constant (`q = 0`) case is
excluded explicitly because its unimodular value cannot satisfy the strict
spectral-radius hypothesis. -/
theorem norm_conformalScaledFiniteBlaschke_innerContourEval_le_two
    {n q : ℕ} [NeZero n]
    (e : NormalizedDiskBiholomorph U center) {s r : ℝ}
    (Bs : ConformalCircleBoundaryData e s)
    (B : ConformalCircleBoundaryData e r) (hsr : s < r)
    (c : Circle) (a : Fin q → ℂ) (hq : 0 < q)
    (haRadius : ∀ i, ‖a i‖ < r)
    (A : CMatrix n) (hWA : numericalRange A ⊆ conformalInnerDomain e s)
    (hspec : realSpectralRadius
      (e.conformalContourMatrixEval s
        (conformalScaledFiniteBlaschke e r c a) A) < 1) :
    ‖e.conformalContourMatrixEval s
      (conformalScaledFiniteBlaschke e r c a) A‖ ≤ 2 := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hEq : conformalFiniteBlaschkeMatrixEval e r c a A =
      e.conformalContourMatrixEval s
        (conformalScaledFiniteBlaschke e r c a) A :=
    conformalContourMatrixEval_eq_inner e Bs B hsr
      (differentiableOn_conformalScaledFiniteBlaschke e B c a haRadius)
      A hWA
  have hspecOuter : realSpectralRadius
      (conformalFiniteBlaschkeMatrixEval e r c a A) < 1 := by
    rw [hEq]
    exact hspec
  have hbound := norm_conformalFiniteBlaschkeMatrixEval_le_two
    e Bs B hsr c a haRadius A hWA hspecOuter
  rw [hEq] at hbound
  exact hbound

end CrouzeixFormalization
