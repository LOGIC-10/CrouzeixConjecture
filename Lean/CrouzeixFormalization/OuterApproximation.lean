import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Compact outer approximation

This module isolates the final limiting step used after proving an estimate on
regular outer domains.  A compact planar set is thickened by closed metric
neighbourhoods of radius `1 / (n + 1)`.  These sets are compact, retain
convexity, converge in Hausdorff distance, avoid any fixed finite pole set for
all sufficiently small radii, and their attained suprema of `‖f‖` converge to
the corresponding supremum on the original compact set.

No boundary smoothness is used here.  Producing real-analytic boundaries with
strict curvature remains a separate geometric regularization problem.
-/

noncomputable section

open Filter Set
open scoped Topology

namespace CrouzeixFormalization

/-- Closed metric outer neighbourhood of a planar set. -/
def closedOuterApproximation (K : Set ℂ) (r : ℝ) : Set ℂ :=
  Metric.cthickening r K

/-- Canonical positive radii decreasing to zero. -/
def outerRadius (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1)

/-- The canonical sequence of closed outer approximations. -/
def outerApproximation (K : Set ℂ) (n : ℕ) : Set ℂ :=
  closedOuterApproximation K (outerRadius n)

/-- Supremum of the norm of a complex-valued function on a set.  Compactness
and nonemptiness below show that this supremum is attained. -/
def compactNormSup (K : Set ℂ) (f : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' K)

/-- Explicit interface for the one geometric input not supplied by metric
thickening.  The predicate argument is intended to mean “has real-analytic
boundary with strictly positive curvature”.  This definition asserts nothing;
it records exactly what a later geometric construction must prove. -/
def RegularBoundaryOuterApproximation
    (K : Set ℂ) (regularBoundary : Set ℂ → Prop) : Prop :=
  ∃ L : ℕ → Set ℂ,
    (∀ n, K ⊆ L n) ∧
    (∀ n, IsCompact (L n)) ∧
    (∀ n, Convex ℝ (L n)) ∧
    (∀ n, regularBoundary (L n)) ∧
    Tendsto (fun n => Metric.hausdorffDist (L n) K) atTop (𝓝 0)

@[simp]
theorem outerRadius_pos (n : ℕ) : 0 < outerRadius n := by
  simp [outerRadius]
  positivity

theorem outerRadius_tendsto_zero :
    Tendsto outerRadius atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem closedOuterApproximation_isCompact {K : Set ℂ}
    (hK : IsCompact K) (r : ℝ) :
    IsCompact (closedOuterApproximation K r) := by
  exact hK.cthickening

theorem closedOuterApproximation_nonempty {K : Set ℂ}
    (hK : K.Nonempty) (r : ℝ) :
    (closedOuterApproximation K r).Nonempty :=
  hK.mono (Metric.self_subset_cthickening K)

theorem outerApproximation_isCompact {K : Set ℂ}
    (hK : IsCompact K) (n : ℕ) :
    IsCompact (outerApproximation K n) :=
  closedOuterApproximation_isCompact hK _

theorem outerApproximation_nonempty {K : Set ℂ}
    (hK : K.Nonempty) (n : ℕ) :
    (outerApproximation K n).Nonempty :=
  closedOuterApproximation_nonempty hK _

theorem closedOuterApproximation_convex {K : Set ℂ}
    (hK : Convex ℝ K) (r : ℝ) :
    Convex ℝ (closedOuterApproximation K r) := by
  exact hK.cthickening r

theorem outerApproximation_convex {K : Set ℂ}
    (hK : Convex ℝ K) (n : ℕ) :
    Convex ℝ (outerApproximation K n) :=
  closedOuterApproximation_convex hK _

/-- Quantitative Hausdorff estimate for a closed thickening. -/
theorem hausdorffDist_closedOuterApproximation_le {K : Set ℂ}
    (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    Metric.hausdorffDist (closedOuterApproximation K r) K ≤ r := by
  apply Metric.hausdorffDist_le_of_mem_dist hr
  · intro x hx
    have hx' : x ∈ ⋃ y ∈ K, Metric.closedBall y r := by
      rw [← hK.cthickening_eq_biUnion_closedBall hr]
      exact hx
    obtain ⟨y, hyK, hxy⟩ := Set.mem_iUnion₂.mp hx'
    exact ⟨y, hyK, by simpa [Metric.mem_closedBall, dist_comm] using hxy⟩
  · intro x hx
    exact ⟨x, Metric.self_subset_cthickening K hx, by simpa using hr⟩

/-- The canonical outer approximations converge to `K` in Hausdorff distance. -/
theorem hausdorffDist_outerApproximation_tendsto_zero {K : Set ℂ}
    (hK : IsCompact K) :
    Tendsto (fun n => Metric.hausdorffDist (outerApproximation K n) K)
      atTop (𝓝 0) := by
  apply squeeze_zero
  · intro n
    exact Metric.hausdorffDist_nonneg
  · intro n
    exact hausdorffDist_closedOuterApproximation_le hK (outerRadius_pos n).le
  · exact outerRadius_tendsto_zero

/-- A finite pole set disjoint from `K` remains disjoint from every sufficiently
small nonnegative closed thickening of `K`. -/
theorem finitePoles_disjoint_small_closedOuterApproximation {K poles : Set ℂ}
    (hK : IsCompact K) (hpoles : poles.Finite) (hdis : Disjoint K poles) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      Disjoint (closedOuterApproximation K r) poles := by
  obtain ⟨δ, hδ, hthick⟩ := hdis.exists_cthickenings hK hpoles.isClosed
  refine ⟨δ, hδ, fun r _hr hrδ => ?_⟩
  exact hthick.mono (Metric.cthickening_mono hrδ K)
    (Metric.self_subset_cthickening poles)

/-- On a nonempty compact set, `compactNormSup` is a genuine attained maximum. -/
theorem compactNormSup_attained {K : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn f K) :
    ∃ z ∈ K, compactNormSup K f = ‖f z‖ ∧
      ∀ w ∈ K, ‖f w‖ ≤ ‖f z‖ := by
  simpa [compactNormSup] using
    hK.exists_sSup_image_eq_and_ge hne hf.norm

/-- Monotonicity of the attained norm supremum on nested nonempty compact sets. -/
theorem compactNormSup_mono {K L : Set ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hL : IsCompact L) (hneK : K.Nonempty)
    (hneL : L.Nonempty) (hKL : K ⊆ L) (hf : ContinuousOn f L) :
    compactNormSup K f ≤ compactNormSup L f := by
  obtain ⟨x, hxK, hx, _⟩ := compactNormSup_attained hK hneK (hf.mono hKL)
  obtain ⟨y, hyL, hy, hymax⟩ := compactNormSup_attained hL hneL hf
  rw [hx, hy]
  exact hymax x (hKL hxK)

/-- If `f` is continuous on an open neighbourhood of `K`, then the norm
supremum on every sufficiently small closed outer approximation is attained. -/
theorem compactNormSup_closedOuterApproximation_eventually_attained
    {K U : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 ≤ r → r ≤ ρ →
      ∃ z ∈ closedOuterApproximation K r,
        compactNormSup (closedOuterApproximation K r) f = ‖f z‖ ∧
          ∀ w ∈ closedOuterApproximation K r, ‖f w‖ ≤ ‖f z‖ := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨ρ, hρ, fun r _hr hrρ => ?_⟩
  have hsub : closedOuterApproximation K r ⊆ U :=
    (Metric.cthickening_mono hrρ K).trans hρU
  exact compactNormSup_attained (closedOuterApproximation_isCompact hK r)
    (closedOuterApproximation_nonempty hne r) (hf.mono hsub)

/-- Quantitative continuity of the attained norm maximum under closed outer
approximation. -/
theorem compactNormSup_closedOuterApproximation_close
    {K U : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 ≤ r → r < δ →
        dist (compactNormSup (closedOuterApproximation K r) f)
          (compactNormSup K f) < η := by
  intro η hη
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  let S := closedOuterApproximation K ρ
  have hScompact : IsCompact S := closedOuterApproximation_isCompact hK ρ
  have hSf : ContinuousOn f S := hf.mono hρU
  have huniform : UniformContinuousOn f S :=
    hScompact.uniformContinuousOn_of_continuous hSf
  obtain ⟨d, hd, hud⟩ :=
    (Metric.uniformContinuousOn_iff.mp huniform) η hη
  refine ⟨min ρ d, lt_min hρ hd, fun r hr hrmin => ?_⟩
  have hrρ : r ≤ ρ := le_of_lt (hrmin.trans_le (min_le_left ρ d))
  have hrd : r < d := hrmin.trans_le (min_le_right ρ d)
  let Kr := closedOuterApproximation K r
  have hKrcompact : IsCompact Kr := closedOuterApproximation_isCompact hK r
  have hKrne : Kr.Nonempty := closedOuterApproximation_nonempty hne r
  have hKrS : Kr ⊆ S := Metric.cthickening_mono hrρ K
  have hKsubKr : K ⊆ Kr := Metric.self_subset_cthickening K
  have hKf : ContinuousOn f K := hf.mono hKU
  obtain ⟨z, hzK, hzEq, hzmax⟩ := compactNormSup_attained hK hne hKf
  obtain ⟨x, hxKr, hxEq, hxmax⟩ :=
    compactNormSup_attained hKrcompact hKrne (hSf.mono hKrS)
  have hlower : compactNormSup K f ≤ compactNormSup Kr f := by
    rw [hzEq, hxEq]
    exact hxmax z (hKsubKr hzK)
  have hxUnion : x ∈ ⋃ y ∈ K, Metric.closedBall y r := by
    rw [← hK.cthickening_eq_biUnion_closedBall hr]
    exact hxKr
  obtain ⟨y, hyK, hxy⟩ := Set.mem_iUnion₂.mp hxUnion
  have hxydist : dist x y ≤ r := by
    simpa [Metric.mem_closedBall, dist_comm] using hxy
  have hxS : x ∈ S := hKrS hxKr
  have hyS : y ∈ S := Metric.self_subset_cthickening K hyK
  have hfxy : dist (f x) (f y) < η :=
    hud x hxS y hyS (hxydist.trans_lt hrd)
  have hnormxy : |‖f x‖ - ‖f y‖| < η :=
    (abs_norm_sub_norm_le (f x) (f y)).trans_lt hfxy
  have hupper : compactNormSup Kr f < compactNormSup K f + η := by
    rw [hxEq, hzEq]
    have hymax := hzmax y hyK
    have hdiff := (abs_lt.mp hnormxy).2
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

/-- For a function continuous on a neighbourhood of `K`, the attained maxima
on the canonical compact outer approximations converge to the attained maximum
on `K`. -/
theorem compactNormSup_outerApproximation_tendsto
    {K U : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) :
    Tendsto (fun n => compactNormSup (outerApproximation K n) f)
      atTop (𝓝 (compactNormSup K f)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hclose⟩ :=
    compactNormSup_closedOuterApproximation_close hK hne hU hKU hf η hη
  have hradius := Metric.tendsto_nhds.mp outerRadius_tendsto_zero δ hδ
  filter_upwards [hradius] with n hn
  have hnδ : outerRadius n < δ := by
    simpa [Real.dist_eq, abs_of_pos (outerRadius_pos n)] using hn
  simpa [outerApproximation] using
    hclose (outerRadius n) (outerRadius_pos n).le hnδ

end CrouzeixFormalization
