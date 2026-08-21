import CrouzeixFormalization.SupportingGeometry
import Mathlib.Tactic

/-!
# Regular convex outer geometry

This file formalizes the metric and support-function part of the regular
outer-domain passage in the manuscript.  In particular, it proves an exact
formula for the support function of a closed parallel body and packages the
precise geometric data that a Poisson-smoothed support-function construction
must provide.

Mathlib does not currently contain the planar theorem which turns periodic
Poisson smoothing of a support function (and positivity of `h + h''`) into a
real-analytic, positively curved convex boundary.  Consequently, the final
existence of the regular family is deliberately represented by the structure
`RegularConvexExhaustion`; it is not asserted as an axiom.  All compactness,
Hausdorff, support, pole-avoidance, and numerical-range separation
consequences of such a family are proved below.  The purely metric parallel
body family is constructed unconditionally.
-/

noncomputable section

open Filter Set
open scoped Topology ComplexConjugate

namespace CrouzeixFormalization

/-! ## Angular support functions -/

/-- The unit complex normal with angle `theta`. -/
def angularNormal (theta : ℝ) : ℂ :=
  Complex.exp ((theta : ℂ) * Complex.I)

@[simp]
theorem norm_angularNormal (theta : ℝ) : ‖angularNormal theta‖ = 1 := by
  rw [angularNormal, Complex.norm_exp]
  simp

theorem continuous_angularNormal : Continuous angularNormal := by
  exact Complex.continuous_exp.comp
    (Complex.continuous_ofReal.mul continuous_const)

/-- The usual angular support function `h_K(theta)`. -/
def angularSupportFunction (K : Set ℂ) (theta : ℝ) : ℝ :=
  orientedSupportFunction K (angularNormal theta)

/-- Changing the normal changes an oriented coordinate by at most the norm
of the change times the norm of the point. -/
theorem abs_orientedCoordinate_sub_le (normal₁ normal₂ z : ℂ) :
    |orientedCoordinate normal₁ z - orientedCoordinate normal₂ z| ≤
      ‖normal₁ - normal₂‖ * ‖z‖ := by
  calc
    |orientedCoordinate normal₁ z - orientedCoordinate normal₂ z| =
        |Complex.re (star (normal₁ - normal₂) * z)| := by
          rw [orientedCoordinate, orientedCoordinate, star_sub, sub_mul,
            Complex.sub_re]
    _ ≤ ‖star (normal₁ - normal₂) * z‖ :=
      Complex.abs_re_le_norm _
    _ = ‖normal₁ - normal₂‖ * ‖z‖ := by
      rw [norm_mul, norm_star]

/-- Changing the point changes an oriented coordinate by at most the normal
norm times the displacement. -/
theorem abs_orientedCoordinate_point_sub_le (normal z w : ℂ) :
    |orientedCoordinate normal z - orientedCoordinate normal w| ≤
      ‖normal‖ * ‖z - w‖ := by
  calc
    |orientedCoordinate normal z - orientedCoordinate normal w| =
        |Complex.re (star normal * (z - w))| := by
          simp only [orientedCoordinate, mul_sub, Complex.sub_re]
    _ ≤ ‖star normal * (z - w)‖ := Complex.abs_re_le_norm _
    _ = ‖normal‖ * ‖z - w‖ := by rw [norm_mul, norm_star]

/-- Inclusion of nonempty compact sets implies monotonicity of support
functions. -/
theorem orientedSupportFunction_mono {K L : Set ℂ} (normal : ℂ)
    (hK : IsCompact K) (hL : IsCompact L) (hneK : K.Nonempty)
    (hneL : L.Nonempty) (hKL : K ⊆ L) :
    orientedSupportFunction K normal ≤
      orientedSupportFunction L normal := by
  obtain ⟨x, hxK, hxEq, _⟩ :=
    orientedSupportFunction_attained normal hK hneK
  obtain ⟨y, hyL, hyEq, hymax⟩ :=
    orientedSupportFunction_attained normal hL hneL
  rw [hxEq, hyEq]
  exact hymax x (hKL hxK)

/-- A compact set contained in a radius-`R` ball has an `R`-Lipschitz support
function on the whole normal plane. -/
theorem abs_orientedSupportFunction_sub_le_of_norm_le
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R) (normal₁ normal₂ : ℂ) :
    |orientedSupportFunction K normal₁ -
        orientedSupportFunction K normal₂| ≤
      R * ‖normal₁ - normal₂‖ := by
  obtain ⟨x, hxK, hxEq, hxmax⟩ :=
    orientedSupportFunction_attained normal₁ hK hne
  obtain ⟨y, hyK, hyEq, hymax⟩ :=
    orientedSupportFunction_attained normal₂ hK hne
  rw [hxEq, hyEq]
  apply abs_le.mpr
  constructor
  · have hchange := abs_orientedCoordinate_sub_le normal₁ normal₂ y
    have hleft := (abs_le.mp hchange).1
    have hnorm := hR y hyK
    have hxy := hxmax y hyK
    have hnonneg : 0 ≤ ‖normal₁ - normal₂‖ := norm_nonneg _
    nlinarith
  · have hchange := abs_orientedCoordinate_sub_le normal₁ normal₂ x
    have hright := (abs_le.mp hchange).2
    have hnorm := hR x hxK
    have hyx := hymax x hxK
    have hnonneg : 0 ≤ ‖normal₁ - normal₂‖ := norm_nonneg _
    nlinarith

/-- The support function of a nonempty compact planar set is continuous in
the normal.  This supplies the continuity assertion for `h_K` used before
Poisson smoothing in the manuscript. -/
theorem continuous_orientedSupportFunction {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous (orientedSupportFunction K) := by
  obtain ⟨z, hzK, hzmax⟩ :=
    hK.exists_isMaxOn hne continuous_norm.continuousOn
  let C : NNReal := ⟨‖z‖, norm_nonneg z⟩
  apply (LipschitzWith.of_dist_le_mul (K := C) ?_).continuous
  intro normal₁ normal₂
  rw [Real.dist_eq, Complex.dist_eq]
  change |orientedSupportFunction K normal₁ -
      orientedSupportFunction K normal₂| ≤
    ‖z‖ * ‖normal₁ - normal₂‖
  exact abs_orientedSupportFunction_sub_le_of_norm_le hK hne
    (fun w hw ↦ hzmax hw) normal₁ normal₂

theorem continuous_angularSupportFunction {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous (angularSupportFunction K) := by
  exact (continuous_orientedSupportFunction hK hne).comp
    continuous_angularNormal

/-- The support function of the radius-`r` closed parallel body is exactly
`h_K + r` in every unit direction. -/
theorem orientedSupportFunction_closedOuterApproximation
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) {normal : ℂ} (hnormal : ‖normal‖ = 1) :
    orientedSupportFunction (closedOuterApproximation K r) normal =
      orientedSupportFunction K normal + r := by
  let L := closedOuterApproximation K r
  have hLcompact : IsCompact L := closedOuterApproximation_isCompact hK r
  have hLne : L.Nonempty := closedOuterApproximation_nonempty hne r
  obtain ⟨x, hxL, hxEq, hxmax⟩ :=
    orientedSupportFunction_attained normal hLcompact hLne
  obtain ⟨y, hyK, hyEq, hymax⟩ :=
    orientedSupportFunction_attained normal hK hne
  apply le_antisymm
  · rw [hxEq, hyEq]
    have hxUnion : x ∈ ⋃ y ∈ K, Metric.closedBall y r := by
      rw [← hK.cthickening_eq_biUnion_closedBall hr]
      exact hxL
    obtain ⟨z, hzK, hxz⟩ := Set.mem_iUnion₂.mp hxUnion
    have hdist : ‖x - z‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hxz
    have hchange := abs_orientedCoordinate_point_sub_le normal x z
    rw [hnormal, one_mul] at hchange
    have hright := (abs_le.mp hchange).2
    linarith [hymax z hzK]
  · rw [hxEq, hyEq]
    let w : ℂ := y + r • normal
    have hdist : dist w y ≤ r := by
      rw [dist_eq_norm]
      simp [w, hnormal, abs_of_nonneg hr]
    have hwL : w ∈ L :=
      Metric.mem_cthickening_of_dist_le w y r K hyK hdist
    have hwcoord := orientedCoordinate_add_smul_unit normal y r hnormal
    calc
      orientedCoordinate normal y + r = orientedCoordinate normal w := by
        exact hwcoord.symm
      _ ≤ orientedCoordinate normal x := hxmax w hwL

/-- Angular version of the parallel-body support formula. -/
theorem angularSupportFunction_closedOuterApproximation
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {r : ℝ} (hr : 0 ≤ r) (theta : ℝ) :
    angularSupportFunction (closedOuterApproximation K r) theta =
      angularSupportFunction K theta + r := by
  exact orientedSupportFunction_closedOuterApproximation hK hne hr
    (norm_angularNormal theta)

/-! ## A fully constructed metric outer family -/

theorem outerRadius_antitone : Antitone outerRadius := by
  intro n m hnm
  unfold outerRadius
  apply one_div_le_one_div_of_le
  · positivity
  · have hreal : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    simpa [add_comm] using add_le_add_right hreal 1

theorem outerApproximation_antitone (K : Set ℂ) :
    Antitone (outerApproximation K) := by
  intro n m hnm
  exact Metric.cthickening_mono (outerRadius_antitone hnm) K

/-- The metric facts needed from an outer approximation, separated from any
boundary regularity assertion. -/
structure ConvexMetricExhaustion (K : Set ℂ) where
  carrier : ℕ → Set ℂ
  error : ℕ → ℝ
  error_pos : ∀ n, 0 < error n
  error_tendsto_zero : Tendsto error atTop (𝓝 0)
  compact : ∀ n, IsCompact (carrier n)
  nonempty : ∀ n, (carrier n).Nonempty
  convex : ∀ n, Convex ℝ (carrier n)
  nested : Antitone carrier
  contains_interior : ∀ n, K ⊆ interior (carrier n)
  contained_in_parallelBody :
    ∀ n, carrier n ⊆ closedOuterApproximation K (error n)

/-- Closed parallel bodies give an unconditional metric convex exhaustion. -/
def parallelBodyExhaustion (K : Set ℂ) (hK : IsCompact K)
    (hne : K.Nonempty) (hconvex : Convex ℝ K) :
    ConvexMetricExhaustion K where
  carrier := outerApproximation K
  error := outerRadius
  error_pos := outerRadius_pos
  error_tendsto_zero := outerRadius_tendsto_zero
  compact := outerApproximation_isCompact hK
  nonempty := outerApproximation_nonempty hne
  convex := outerApproximation_convex hconvex
  nested := outerApproximation_antitone K
  contains_interior := fun n ↦
    (Metric.self_subset_thickening (outerRadius_pos n) K).trans
      (Metric.thickening_subset_interior_cthickening (outerRadius n) K)
  contained_in_parallelBody := fun _ ↦ Subset.rfl

/-! ## The precise regularity interface -/

/-- Support-geometric content of a `C¹` strictly convex planar boundary.

The continuous unit normal is part of the data.  `strict_exposure` says that
its supporting line meets the body only at the given boundary point.  These
are exactly the consequences of `C¹` regularity and strict convexity used by
the matrix proof; this structure does not claim to construct the boundary. -/
structure C1StrictConvexSupportGeometry (L : Set ℂ) where
  normal : {z : ℂ // z ∈ frontier L} → ℂ
  continuous_normal : Continuous normal
  unit_normal : ∀ z, ‖normal z‖ = 1
  supports : ∀ z, OrientedBoundarySupport L (normal z) z
  strict_exposure : ∀ z w, w ∈ L →
    orientedCoordinate (normal z) w = orientedCoordinate (normal z) z →
      w = z

/-- A regular convex exhaustion consists of the completely explicit metric
exhaustion plus a regular-boundary predicate and its support-geometric
certificate.  For the manuscript, `regularBoundary` is instantiated by
"real-analytic boundary with positive curvature". -/
structure RegularConvexExhaustion
    (K : Set ℂ) (regularBoundary : Set ℂ → Prop)
    extends ConvexMetricExhaustion K where
  regular : ∀ n, regularBoundary (carrier n)
  supportGeometry : ∀ n, C1StrictConvexSupportGeometry (carrier n)

/-! ## Consequences of a metric or regular exhaustion -/

namespace ConvexMetricExhaustion

variable {K : Set ℂ} (E : ConvexMetricExhaustion K)

theorem subset_carrier (n : ℕ) : K ⊆ E.carrier n :=
  E.contains_interior n |>.trans interior_subset

/-- The metric sandwich in the structure gives the quantitative Hausdorff
bound used in the limiting argument. -/
theorem hausdorffDist_le_error (hK : IsCompact K) (n : ℕ) :
    Metric.hausdorffDist (E.carrier n) K ≤ E.error n := by
  apply Metric.hausdorffDist_le_of_mem_dist (E.error_pos n).le
  · intro x hx
    have hxOuter := E.contained_in_parallelBody n hx
    have hxUnion :
        x ∈ ⋃ y ∈ K, Metric.closedBall y (E.error n) := by
      rw [← hK.cthickening_eq_biUnion_closedBall (E.error_pos n).le]
      exact hxOuter
    obtain ⟨y, hyK, hxy⟩ := Set.mem_iUnion₂.mp hxUnion
    exact ⟨y, hyK, by
      simpa [Metric.mem_closedBall, dist_comm] using hxy⟩
  · intro x hx
    exact ⟨x, E.subset_carrier n hx, by
      simpa using (E.error_pos n).le⟩

theorem hausdorffDist_tendsto_zero (hK : IsCompact K) :
    Tendsto (fun n ↦ Metric.hausdorffDist (E.carrier n) K)
      atTop (𝓝 0) := by
  apply squeeze_zero
  · exact fun _ ↦ Metric.hausdorffDist_nonneg
  · exact E.hausdorffDist_le_error hK
  · exact E.error_tendsto_zero

/-- The nested outer sets have exactly `K` as their intersection.  The proof
uses only the metric sandwich and closedness of compact `K`. -/
theorem iInter_carrier_eq (hK : IsCompact K) :
    ⋂ n : ℕ, E.carrier n = K := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hK.isClosed.closure_eq]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have herr := Metric.tendsto_nhds.mp E.error_tendsto_zero ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp herr
    have herror : E.error N < ε := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (E.error_pos N)] at this
      exact this
    have hxN : x ∈ E.carrier N := Set.mem_iInter.mp hx N
    have hxOuter := E.contained_in_parallelBody N hxN
    have hxUnion :
        x ∈ ⋃ y ∈ K, Metric.closedBall y (E.error N) := by
      rw [← hK.cthickening_eq_biUnion_closedBall (E.error_pos N).le]
      exact hxOuter
    obtain ⟨y, hyK, hxy⟩ := Set.mem_iUnion₂.mp hxUnion
    refine ⟨y, hyK, ?_⟩
    have hdist : dist x y ≤ E.error N := by
      simpa [Metric.mem_closedBall, dist_comm] using hxy
    exact hdist.trans_lt herror
  · intro x hx
    exact Set.mem_iInter.mpr (fun n ↦ E.subset_carrier n hx)

/-- Support functions of the outer sets are squeezed between `h_K` and
`h_K + error`, uniformly over every unit normal. -/
theorem supportFunction_sandwich (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) {normal : ℂ} (hnormal : ‖normal‖ = 1) :
    orientedSupportFunction K normal ≤
        orientedSupportFunction (E.carrier n) normal ∧
      orientedSupportFunction (E.carrier n) normal ≤
        orientedSupportFunction K normal + E.error n := by
  constructor
  · exact orientedSupportFunction_mono normal hK (E.compact n) hne
      (E.nonempty n) (E.subset_carrier n)
  · calc
      orientedSupportFunction (E.carrier n) normal ≤
          orientedSupportFunction
            (closedOuterApproximation K (E.error n)) normal :=
        orientedSupportFunction_mono normal (E.compact n)
          (closedOuterApproximation_isCompact hK _) (E.nonempty n)
          (closedOuterApproximation_nonempty hne _)
          (E.contained_in_parallelBody n)
      _ = orientedSupportFunction K normal + E.error n :=
        orientedSupportFunction_closedOuterApproximation hK hne
          (E.error_pos n).le hnormal

theorem abs_supportFunction_sub_le_error
    (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ)
    {normal : ℂ} (hnormal : ‖normal‖ = 1) :
    |orientedSupportFunction (E.carrier n) normal -
        orientedSupportFunction K normal| ≤ E.error n := by
  obtain ⟨hlower, hupper⟩ := E.supportFunction_sandwich hK hne n hnormal
  rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

theorem abs_angularSupportFunction_sub_le_error
    (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) (theta : ℝ) :
    |angularSupportFunction (E.carrier n) theta -
        angularSupportFunction K theta| ≤ E.error n := by
  exact E.abs_supportFunction_sub_le_error hK hne n
    (norm_angularNormal theta)

/-- Pointwise convergence of the angular support functions; the preceding
bound is uniform in `theta`. -/
theorem angularSupportFunction_tendsto
    (hK : IsCompact K) (hne : K.Nonempty) (theta : ℝ) :
    Tendsto (fun n ↦ angularSupportFunction (E.carrier n) theta)
      atTop (𝓝 (angularSupportFunction K theta)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have herr := Metric.tendsto_nhds.mp E.error_tendsto_zero ε hε
  filter_upwards [herr] with n hn
  rw [Real.dist_eq]
  have hbound := E.abs_angularSupportFunction_sub_le_error hK hne n theta
  have herrlt : E.error n < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (E.error_pos n)] at hn
    exact hn
  exact hbound.trans_lt herrlt

/-- Continuous scalar maxima on any certified outer family converge to the
maximum on `K`.  This is the exact limiting statement used for polynomial and
rational functions after the fixed-domain estimate. -/
theorem compactNormSup_tendsto
    {U : Set ℂ} {f : ℂ → ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) :
    Tendsto (fun n ↦ compactNormSup (E.carrier n) f)
      atTop (𝓝 (compactNormSup K f)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨δ, hδ, hclose⟩ :=
    compactNormSup_closedOuterApproximation_close hK hne hU hKU hf η hη
  have herr := Metric.tendsto_nhds.mp E.error_tendsto_zero
    (min ρ δ) (lt_min hρ hδ)
  filter_upwards [herr] with n hn
  have herrMin : E.error n < min ρ δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (E.error_pos n)] at hn
    exact hn
  have herrρ : E.error n ≤ ρ :=
    (herrMin.trans_le (min_le_left ρ δ)).le
  have herrδ : E.error n < δ :=
    herrMin.trans_le (min_le_right ρ δ)
  let O := closedOuterApproximation K (E.error n)
  have hOU : O ⊆ U :=
    (Metric.cthickening_mono herrρ K).trans hρU
  have hEU : E.carrier n ⊆ U :=
    (E.contained_in_parallelBody n).trans hOU
  have hOf : ContinuousOn f O := hf.mono hOU
  have hEf : ContinuousOn f (E.carrier n) := hf.mono hEU
  have hlower : compactNormSup K f ≤ compactNormSup (E.carrier n) f :=
    compactNormSup_mono hK (E.compact n) hne (E.nonempty n)
      (E.subset_carrier n) hEf
  have hupper : compactNormSup (E.carrier n) f ≤ compactNormSup O f :=
    compactNormSup_mono (E.compact n)
      (closedOuterApproximation_isCompact hK _) (E.nonempty n)
      (closedOuterApproximation_nonempty hne _)
      (E.contained_in_parallelBody n) hOf
  have hKOuter : compactNormSup K f ≤ compactNormSup O f :=
    compactNormSup_mono hK (closedOuterApproximation_isCompact hK _)
      hne (closedOuterApproximation_nonempty hne _)
      (Metric.self_subset_cthickening K) hOf
  have hclose' := hclose (E.error n) (E.error_pos n).le herrδ
  change dist (compactNormSup (E.carrier n) f) (compactNormSup K f) < η
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hKOuter)] at hclose'
  linarith

/-- Every finite pole set disjoint from `K` is avoided by all sufficiently
late outer sets. -/
theorem eventually_disjoint_finitePoles
    (hK : IsCompact K) {poles : Set ℂ} (hpoles : poles.Finite)
    (hdis : Disjoint K poles) :
    ∀ᶠ n in atTop, Disjoint (E.carrier n) poles := by
  obtain ⟨δ, hδ, houter⟩ :=
    finitePoles_disjoint_small_closedOuterApproximation hK hpoles hdis
  have herr := Metric.tendsto_nhds.mp E.error_tendsto_zero δ hδ
  filter_upwards [herr] with n hn
  have hnδ : E.error n ≤ δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (E.error_pos n)] at hn
    exact hn.le
  exact (houter (E.error n) (E.error_pos n).le hnδ).mono_left
    (E.contained_in_parallelBody n)

end ConvexMetricExhaustion

namespace RegularConvexExhaustion

variable {K : Set ℂ} {regularBoundary : Set ℂ → Prop}
  (E : RegularConvexExhaustion K regularBoundary)

/-- Forgetting the support certificate recovers the interface originally
isolated in `OuterApproximation`. -/
theorem toRegularBoundaryOuterApproximation
    (F : RegularConvexExhaustion K regularBoundary) (hK : IsCompact K) :
    RegularBoundaryOuterApproximation K regularBoundary := by
  unfold RegularBoundaryOuterApproximation
  refine ⟨F.toConvexMetricExhaustion.carrier, ?_,
    F.toConvexMetricExhaustion.compact,
    F.toConvexMetricExhaustion.convex, F.regular, ?_⟩
  · exact fun n ↦
      ConvexMetricExhaustion.subset_carrier F.toConvexMetricExhaustion n
  · exact ConvexMetricExhaustion.hausdorffDist_tendsto_zero
      F.toConvexMetricExhaustion hK

/-- The certified boundary point realizes the support function in its
certified outward-normal direction. -/
theorem boundary_supportFunction_eq (n : ℕ)
    (zeta : {z : ℂ // z ∈ frontier (E.carrier n)}) :
    orientedSupportFunction (E.carrier n)
        ((E.supportGeometry n).normal zeta) =
      orientedCoordinate ((E.supportGeometry n).normal zeta) zeta := by
  let normal := (E.supportGeometry n).normal zeta
  obtain ⟨x, hxL, hxEq, hxmax⟩ :=
    orientedSupportFunction_attained normal (E.compact n) (E.nonempty n)
  rw [hxEq]
  apply le_antisymm
  · exact (E.supportGeometry n).supports zeta |>.coordinate_le x hxL
  · exact hxmax zeta ((E.supportGeometry n).supports zeta).point_mem

/-- Strict convexity in the certificate makes the exposed support point
unique. -/
theorem boundary_unique_supportPoint (n : ℕ)
    (zeta : {z : ℂ // z ∈ frontier (E.carrier n)})
    {w : ℂ} (hw : w ∈ E.carrier n)
    (hwmax : orientedCoordinate ((E.supportGeometry n).normal zeta) w =
      orientedSupportFunction (E.carrier n)
        ((E.supportGeometry n).normal zeta)) :
    w = zeta := by
  apply (E.supportGeometry n).strict_exposure zeta w hw
  rw [hwmax, E.boundary_supportFunction_eq n zeta]

/-- Every certified boundary support has a strictly positive support-function
gap over the compact inner set. -/
theorem inner_supportGap_pos (hK : IsCompact K) (hne : K.Nonempty)
    (hconvex : Convex ℝ K) (n : ℕ)
    (zeta : {z : ℂ // z ∈ frontier (E.carrier n)}) :
    0 < orientedSupportGap K ((E.supportGeometry n).normal zeta) zeta := by
  exact orientedSupportGap_pos hK hne hconvex (E.contains_interior n)
    ((E.supportGeometry n).supports zeta)

/-- At every boundary point of every regular approximant, the numerical
range lying inside `K` satisfies the manuscript's strict supporting
half-plane condition. -/
theorem strictSupportingHalfPlane
    {d : ℕ} (A : CMatrix d) (hnum : numericalRange A ⊆ K)
    (n : ℕ) (zeta : {z : ℂ // z ∈ frontier (E.carrier n)}) :
    StrictSupportingHalfPlane A
      ((E.supportGeometry n).normal zeta) zeta := by
  apply strictSupportingHalfPlane_of_numericalRange_subset_interior A
    (L := E.carrier n)
  · exact hnum.trans (E.contains_interior n)
  · exact (E.supportGeometry n).supports zeta

/-- In positive matrix dimension the same boundary support has a uniform
strict gap over all unit vectors. -/
theorem exists_uniform_strictSupportingHalfPlane
    {d : ℕ} (hd : 0 < d) (A : CMatrix d)
    (hnum : numericalRange A ⊆ K) (n : ℕ)
    (zeta : {z : ℂ // z ∈ frontier (E.carrier n)}) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x : CVector d, ‖x‖ = 1 →
      γ ≤ Complex.re
        (star ((E.supportGeometry n).normal zeta) *
          (zeta - matrixQuadraticForm A x)) := by
  apply CrouzeixFormalization.exists_uniform_strictSupportingHalfPlane
    (L := E.carrier n) hd A
  · exact hnum.trans (E.contains_interior n)
  · exact (E.supportGeometry n).supports zeta

end RegularConvexExhaustion

/-- The exact remaining geometric construction problem.  For a predicate
formalizing real-analytic boundary and positive curvature, proving this
proposition is precisely the missing Poisson-support regularization theorem;
none of the results in this file assume that it holds. -/
def HasRegularConvexExhaustions
    (regularBoundary : Set ℂ → Prop) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → Convex ℝ K →
    Nonempty (RegularConvexExhaustion K regularBoundary)

end CrouzeixFormalization
