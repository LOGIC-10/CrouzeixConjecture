import CrouzeixFormalization.ConformalInnerDomain
import CrouzeixFormalization.NumericalRangeTopology
import CrouzeixFormalization.OuterApproximation

/-!
# Compact capture by a conformal inner domain

If a compact set lies in the domain of a normalized disk biholomorphism,
then one strictly smaller concentric conformal disk already contains the whole
compact set.  This is the compactness step needed before applying the
conformal-circle kernel construction to a numerical range.
-/

noncomputable section

open Complex Metric Set
open scoped Topology

namespace CrouzeixFormalization

variable {U : Set ℂ} {center : ℂ}

/-- A nonempty compact subset of a normalized disk domain is contained in one
strictly inner conformal disk. -/
theorem exists_conformalInnerDomain_capture
    (e : NormalizedDiskBiholomorph U center) {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ K ⊆ conformalInnerDomain e r := by
  have hphi : ContinuousOn e.phi K :=
    e.phi_differentiableOn.continuousOn.mono hKU
  obtain ⟨z, hzK, _hzSup, hzmax⟩ :=
    compactNormSup_attained hK hne hphi
  have hzU : z ∈ U := hKU hzK
  have hzlt : ‖e.phi z‖ < 1 := by
    simpa only [mem_ball_zero_iff] using e.phi_mapsTo hzU
  let r : ℝ := (‖e.phi z‖ + 1) / 2
  have hr0 : 0 < r := by
    dsimp only [r]
    positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    linarith
  refine ⟨r, hr0, hr1, ?_⟩
  intro w hwK
  have hwU : w ∈ U := hKU hwK
  have hwle : ‖e.phi w‖ ≤ ‖e.phi z‖ := hzmax w hwK
  have hwr : ‖e.phi w‖ < r := by
    dsimp only [r]
    linarith
  refine ⟨e.phi w, ?_, e.psi_phi hwU⟩
  simpa only [mem_ball_zero_iff] using hwr

/-- In positive dimension, a numerical range contained in the Riemann-map
domain is uniformly captured by a strictly inner conformal disk. -/
theorem exists_conformalInnerDomain_capture_numericalRange
    {n : ℕ} (hn : 0 < n) (A : CMatrix n)
    (e : NormalizedDiskBiholomorph U center)
    (hWU : numericalRange A ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      numericalRange A ⊆ conformalInnerDomain e r :=
  exists_conformalInnerDomain_capture e (numericalRange_isCompact A)
    (numericalRange_nonempty hn A) hWU

end CrouzeixFormalization

