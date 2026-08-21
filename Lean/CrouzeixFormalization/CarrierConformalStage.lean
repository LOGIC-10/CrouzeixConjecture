import CrouzeixFormalization.ConformalInnerCapture
import CrouzeixFormalization.RegularConvexGeometry

/-!
# Conformal inner stages inside a convex metric exhaustion

Every compact convex carrier has a proper open convex interior.  Because the
limit set lies in that interior, a normalized Riemann map can be chosen at a
point of the limit set, and compactness then captures the entire limit set in
one strictly smaller conformal disk.  Its closure remains inside the original
carrier, so scalar suprema on the conformal stage are bounded by the carrier
suprema used in the final outer-limit argument.
-/

noncomputable section

open Complex Metric Set
open scoped Topology

namespace CrouzeixFormalization

variable {K : Set ℂ}

/-- Complete conformal data selected inside one carrier of a convex metric
exhaustion. -/
structure ConvexMetricConformalStage
    (E : ConvexMetricExhaustion K) (j : ℕ) where
  center : ℂ
  center_mem : center ∈ K
  biholomorph :
    NormalizedDiskBiholomorph (interior (E.carrier j)) center
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  captures : K ⊆ conformalInnerDomain biholomorph radius
  closure_subset_carrier :
    closure (conformalInnerDomain biholomorph radius) ⊆ E.carrier j
  boundaryData : ConformalCircleBoundaryData biholomorph radius

namespace ConvexMetricExhaustion

variable (E : ConvexMetricExhaustion K)

/-- The interior of each compact carrier is a proper subset of the plane. -/
theorem interior_carrier_ne_univ (j : ℕ) :
    interior (E.carrier j) ≠ (Set.univ : Set ℂ) := by
  intro hinterior
  apply (E.compact j).ne_univ
  apply Set.eq_univ_of_univ_subset
  rw [← hinterior]
  exact interior_subset

/-- The closure of a strict conformal inner disk stays inside its ambient
compact carrier. -/
theorem closure_conformalInnerDomain_subset_carrier
    {j : ℕ} {center : ℂ}
    (e : NormalizedDiskBiholomorph (interior (E.carrier j)) center)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    closure (conformalInnerDomain e r) ⊆ E.carrier j := by
  rw [e.closure_conformalInnerDomain hr0 hr1]
  rintro _ ⟨z, hz, rfl⟩
  apply interior_subset
  apply e.psi_mapsTo
  exact closedBall_subset_ball hr1 hz

/-- Every stage of a convex metric exhaustion admits fully concrete conformal
circle data capturing the limit set. -/
theorem exists_conformalStage
    (hK : IsCompact K) (hne : K.Nonempty) (j : ℕ) :
    Nonempty (ConvexMetricConformalStage E j) := by
  let center : ℂ := hne.some
  have hcenterK : center ∈ K := hne.some_mem
  have hcenterInterior : center ∈ interior (E.carrier j) :=
    E.contains_interior j hcenterK
  have hinteriorOpen : IsOpen (interior (E.carrier j)) := isOpen_interior
  have hinteriorConvex : Convex ℝ (interior (E.carrier j)) :=
    (E.convex j).interior
  obtain ⟨e⟩ :=
    NormalizedDiskBiholomorph.nonempty_normalizedDiskBiholomorph_of_isOpen_convex
      hinteriorOpen (E.interior_carrier_ne_univ j) hinteriorConvex
      hcenterInterior
  obtain ⟨r, hr0, hr1, hcapture⟩ :=
    exists_conformalInnerDomain_capture e hK hne (E.contains_interior j)
  exact ⟨{
    center := center
    center_mem := hcenterK
    biholomorph := e
    radius := r
    radius_pos := hr0
    radius_lt_one := hr1
    captures := hcapture
    closure_subset_carrier :=
      E.closure_conformalInnerDomain_subset_carrier e hr0 hr1
    boundaryData := e.conformalCircleBoundaryData hr0 hr1
      hinteriorOpen hinteriorConvex }⟩

/-- A canonical choice of the preceding conformal data. -/
def conformalStage (hK : IsCompact K) (hne : K.Nonempty) (j : ℕ) :
    ConvexMetricConformalStage E j :=
  Classical.choice (E.exists_conformalStage hK hne j)

end ConvexMetricExhaustion

end CrouzeixFormalization
