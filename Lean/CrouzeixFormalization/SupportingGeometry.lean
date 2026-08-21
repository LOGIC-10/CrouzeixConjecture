import CrouzeixFormalization.NumericalRangeTopology
import CrouzeixFormalization.AccretiveKernel
import CrouzeixFormalization.OuterApproximation
import Mathlib.Tactic

/-!
# Supporting-line geometry for the numerical range

This module separates the elementary convex geometry behind the strict
supporting-half-plane hypothesis from the later analytic boundary
construction.  The only geometric input is the explicitly named predicate
`OrientedBoundarySupport`: a convex outer set has a supporting line at `ζ`
with a chosen unit normal.  Points in the interior then have a strictly
positive oriented gap.  Compact inner sets have a uniform positive gap, and
the result specializes directly to the finite-dimensional numerical range.
-/

noncomputable section

open Set
open scoped Topology ComplexConjugate

namespace CrouzeixFormalization

/-- Real coordinate in the direction of a complex normal. -/
def orientedCoordinate (normal z : ℂ) : ℝ :=
  Complex.re (star normal * z)

/-- Signed distance numerator from `z` to the oriented line through `ζ`.
For a unit normal this is the signed Euclidean distance. -/
def orientedPointGap (normal ζ z : ℂ) : ℝ :=
  Complex.re (star normal * (ζ - z))

/-- Support function of a planar set in the direction `normal`. -/
def orientedSupportFunction (K : Set ℂ) (normal : ℂ) : ℝ :=
  sSup (orientedCoordinate normal '' K)

/-- Gap between the oriented line through `ζ` and the support function of `K`. -/
def orientedSupportGap (K : Set ℂ) (normal ζ : ℂ) : ℝ :=
  orientedCoordinate normal ζ - orientedSupportFunction K normal

/-- The sole boundary-support hypothesis used below.  It records that `L` is
convex, `ζ` lies in `L`, `normal` is a unit normal, and all of `L` lies in the
corresponding closed supporting half-plane. -/
structure OrientedBoundarySupport (L : Set ℂ) (normal ζ : ℂ) : Prop where
  convex : Convex ℝ L
  point_mem : ζ ∈ L
  unit_normal : ‖normal‖ = 1
  coordinate_le : ∀ z ∈ L,
    orientedCoordinate normal z ≤ orientedCoordinate normal ζ

theorem continuous_orientedCoordinate (normal : ℂ) :
    Continuous (orientedCoordinate normal) := by
  exact Complex.continuous_re.comp
    (continuous_const.mul continuous_id)

theorem continuous_orientedPointGap (normal ζ : ℂ) :
    Continuous (orientedPointGap normal ζ) := by
  exact Complex.continuous_re.comp
    (continuous_const.mul (continuous_const.sub continuous_id))

theorem orientedPointGap_eq_coordinate_sub (normal ζ z : ℂ) :
    orientedPointGap normal ζ z =
      orientedCoordinate normal ζ - orientedCoordinate normal z := by
  simp [orientedPointGap, orientedCoordinate, mul_sub]

/-- Moving a real distance `t` along a unit normal increases the oriented
coordinate by exactly `t`. -/
theorem orientedCoordinate_add_smul_unit (normal z : ℂ) (t : ℝ)
    (hnormal : ‖normal‖ = 1) :
    orientedCoordinate normal (z + t • normal) =
      orientedCoordinate normal z + t := by
  have hstar : star normal * normal = 1 := by
    simpa [hnormal] using Complex.conj_mul' normal
  simp only [orientedCoordinate, mul_add, Complex.add_re, Algebra.smul_def]
  have hprod :
      star normal * ((algebraMap ℝ ℂ) t * normal) =
        (algebraMap ℝ ℂ) t := by
    calc
      star normal * ((algebraMap ℝ ℂ) t * normal) =
          (algebraMap ℝ ℂ) t * (star normal * normal) := by ac_rfl
      _ = (algebraMap ℝ ℂ) t := by rw [hstar, mul_one]
  rw [hprod]
  simp

/-- The support function of a nonempty compact set is attained. -/
theorem orientedSupportFunction_attained {K : Set ℂ} (normal : ℂ)
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ z ∈ K,
      orientedSupportFunction K normal = orientedCoordinate normal z ∧
      ∀ w ∈ K,
        orientedCoordinate normal w ≤ orientedCoordinate normal z := by
  simpa [orientedSupportFunction] using
    hK.exists_sSup_image_eq_and_ge hne
      (continuous_orientedCoordinate normal).continuousOn

/-- A supporting line gives a nonnegative gap on the supported set. -/
theorem orientedPointGap_nonneg_of_mem
    {L : Set ℂ} {normal ζ z : ℂ}
    (hsupport : OrientedBoundarySupport L normal ζ) (hz : z ∈ L) :
    0 ≤ orientedPointGap normal ζ z := by
  rw [orientedPointGap_eq_coordinate_sub]
  exact sub_nonneg.mpr (hsupport.coordinate_le z hz)

/-- Every interior point of a supported convex set lies strictly behind its
supporting line.  The proof explicitly moves a short distance along the unit
normal while remaining inside the set. -/
theorem orientedPointGap_pos_of_mem_interior
    {L : Set ℂ} {normal ζ z : ℂ}
    (hsupport : OrientedBoundarySupport L normal ζ)
    (hz : z ∈ interior L) :
    0 < orientedPointGap normal ζ z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  let t : ℝ := ε / 2
  let w : ℂ := z + t • normal
  have ht : 0 < t := by
    dsimp [t]
    linarith
  have htε : t < ε := by
    dsimp [t]
    linarith
  have hwball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball]
    have hdist : dist w z = t := by
      rw [dist_eq_norm]
      simp [w, hsupport.unit_normal, abs_of_pos ht]
    rw [hdist]
    exact htε
  have hwL : w ∈ L := interior_subset (hball hwball)
  have hcoord := hsupport.coordinate_le w hwL
  have hstep := orientedCoordinate_add_smul_unit normal z t
    hsupport.unit_normal
  rw [show w = z + t • normal by rfl, hstep] at hcoord
  rw [orientedPointGap_eq_coordinate_sub]
  linarith

/-- Compact containment in an open set has a positive closed-neighbourhood
buffer.  This is the exact compact-inside-open fact used by outer
approximations; no boundary regularity is involved. -/
theorem compact_subset_open_has_closedOuter_buffer
    {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedOuterApproximation K ρ ⊆ U := by
  simpa [closedOuterApproximation] using
    hK.exists_cthickening_subset_open hU hKU

/-- A nonempty compact set contained in the interior of a supported set has a
uniform quantitative supporting gap. -/
theorem exists_uniform_orientedPointGap
    {K L : Set ℂ} {normal ζ : ℂ}
    (hK : IsCompact K) (hne : K.Nonempty)
    (_hKconvex : Convex ℝ K) (hKL : K ⊆ interior L)
    (hsupport : OrientedBoundarySupport L normal ζ) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ z ∈ K, γ ≤ orientedPointGap normal ζ z := by
  obtain ⟨z, hzK, hzmin⟩ :=
    hK.exists_isMinOn hne
      (continuous_orientedPointGap normal ζ).continuousOn
  refine ⟨orientedPointGap normal ζ z,
    orientedPointGap_pos_of_mem_interior hsupport (hKL hzK), ?_⟩
  intro w hwK
  exact hzmin hwK

/-- Equivalently, the support-function gap of the compact inner set is
strictly positive. -/
theorem orientedSupportGap_pos
    {K L : Set ℂ} {normal ζ : ℂ}
    (hK : IsCompact K) (hne : K.Nonempty)
    (_hKconvex : Convex ℝ K) (hKL : K ⊆ interior L)
    (hsupport : OrientedBoundarySupport L normal ζ) :
    0 < orientedSupportGap K normal ζ := by
  obtain ⟨z, hzK, hsupportValue, _⟩ :=
    orientedSupportFunction_attained normal hK hne
  rw [orientedSupportGap, hsupportValue,
    ← orientedPointGap_eq_coordinate_sub]
  exact orientedPointGap_pos_of_mem_interior hsupport (hKL hzK)

/-- The support-function gap bounds every pointwise gap from below. -/
theorem orientedSupportGap_le_pointGap
    {K : Set ℂ} {normal ζ z : ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hz : z ∈ K) :
    orientedSupportGap K normal ζ ≤ orientedPointGap normal ζ z := by
  obtain ⟨w, hwK, hsupportValue, hwmax⟩ :=
    orientedSupportFunction_attained normal hK hne
  rw [orientedSupportGap, hsupportValue,
    orientedPointGap_eq_coordinate_sub]
  linarith [hwmax z hz]

/-- If the numerical range lies in the interior of the supported outer set,
the exact strict supporting-half-plane condition required by the accretive
kernel module follows. -/
theorem strictSupportingHalfPlane_of_numericalRange_subset_interior
    {n : ℕ} (A : CMatrix n) {L : Set ℂ} {normal ζ : ℂ}
    (hnum : numericalRange A ⊆ interior L)
    (hsupport : OrientedBoundarySupport L normal ζ) :
    StrictSupportingHalfPlane A normal ζ := by
  intro x hx
  exact orientedPointGap_pos_of_mem_interior hsupport
    (hnum ⟨x, hx, rfl⟩)

/-- In positive dimension compactness of the numerical range upgrades strict
separation to one uniform constant valid for every unit vector. -/
theorem exists_uniform_strictSupportingHalfPlane
    {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    {L : Set ℂ} {normal ζ : ℂ}
    (hnum : numericalRange A ⊆ interior L)
    (hsupport : OrientedBoundarySupport L normal ζ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : CVector n, ‖x‖ = 1 →
      γ ≤ Complex.re
        (star normal * (ζ - matrixQuadraticForm A x)) := by
  obtain ⟨z, hz, hzmin⟩ :=
    (numericalRange_isCompact A).exists_isMinOn
      (numericalRange_nonempty hn A)
      (continuous_orientedPointGap normal ζ).continuousOn
  refine ⟨orientedPointGap normal ζ z,
    orientedPointGap_pos_of_mem_interior hsupport (hnum hz), ?_⟩
  intro x hx
  exact hzmin ⟨x, hx, rfl⟩

end CrouzeixFormalization
