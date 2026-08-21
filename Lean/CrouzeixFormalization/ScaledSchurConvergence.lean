import CrouzeixFormalization.FiniteBlaschkeRadiusSelection
import CrouzeixFormalization.SchurApproximation
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Schur convergence under varying radial rescaling

To keep every finite Blaschke product holomorphic on a fixed conformal chart,
the fiber circle is chosen outside all of its zeros.  Those radii can vary
with the approximation order and tend to one.  This module proves that the
resulting radially rescaled Schur approximants still converge uniformly on
every fixed closed subdisc.
-/

noncomputable section

namespace CrouzeixFormalization

open Complex Filter Function Metric Set
open scoped Topology

/-- Radial rescaling by the `N`-th real radius. -/
def radialRescale (rho : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  z / (rho N : ℂ)

/-- If the radii tend to one, radial rescaling tends uniformly to the
identity on every bounded closed disc. -/
theorem radialRescale_tendstoUniformlyOn_id
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1))
    {s : ℝ} (hs : 0 ≤ s) :
    TendstoUniformlyOn (radialRescale rho) id atTop
      (closedBall (0 : ℂ) s) := by
  have hrhoC : Tendsto (fun N ↦ (rho N : ℂ)) atTop (nhds 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).comp hrho
  have hinv : Tendsto (fun N ↦ ((rho N : ℂ))⁻¹) atTop (nhds 1) := by
    simpa using hrhoC.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  have hdenom : 0 < s + 1 := by linarith
  have hcoeff := (Metric.tendsto_atTop.mp hinv)
    (epsilon / (s + 1)) (div_pos hepsilon hdenom)
  obtain ⟨N₀, hN₀⟩ := hcoeff
  refine Filter.eventually_atTop.2 ⟨N₀, fun N hN z hz ↦ ?_⟩
  have hzNorm : ‖z‖ ≤ s := mem_closedBall_zero_iff.mp hz
  have hcoef : ‖((rho N : ℂ))⁻¹ - 1‖ < epsilon / (s + 1) := by
    simpa only [dist_eq_norm] using hN₀ N hN
  rw [dist_comm, dist_eq_norm]
  change ‖z / (rho N : ℂ) - z‖ < epsilon
  have heq : z / (rho N : ℂ) - z =
      z * (((rho N : ℂ))⁻¹ - 1) := by
    rw [div_eq_mul_inv]
    ring
  rw [heq]
  calc
    ‖z * (((rho N : ℂ))⁻¹ - 1)‖ =
        ‖z‖ * ‖((rho N : ℂ))⁻¹ - 1‖ := norm_mul _ _
    _ ≤ s * ‖((rho N : ℂ))⁻¹ - 1‖ :=
      mul_le_mul_of_nonneg_right hzNorm (norm_nonneg _)
    _ ≤ (s + 1) * ‖((rho N : ℂ))⁻¹ - 1‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (s + 1) * (epsilon / (s + 1)) :=
      mul_lt_mul_of_pos_left hcoef hdenom
    _ = epsilon := by field_simp

/-- Eventual radial rescaling maps a fixed closed subdisc into any strictly
larger closed subdisc. -/
theorem radialRescale_eventually_mapsTo_closedBall
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᶠ N in atTop, MapsTo (radialRescale rho N)
      (closedBall (0 : ℂ) s) (closedBall (0 : ℂ) t) := by
  have huniform := radialRescale_tendstoUniformlyOn_id hrho hs
  have heventually :=
    (Metric.tendstoUniformlyOn_iff.mp huniform) (t - s) (sub_pos.mpr hst)
  filter_upwards [heventually] with N hN
  intro z hz
  rw [mem_closedBall_zero_iff]
  have hdist := hN z hz
  have hdist' : dist (radialRescale rho N z) z < t - s := by
    simpa only [id_eq, dist_comm] using hdist
  have hzNorm : ‖z‖ ≤ s := mem_closedBall_zero_iff.mp hz
  have htriangle : ‖radialRescale rho N z‖ ≤
      dist (radialRescale rho N z) z + ‖z‖ := by
    simpa [dist_eq_norm] using norm_add_le
      (radialRescale rho N z - z) z
  apply le_of_lt
  calc
    ‖radialRescale rho N z‖ ≤
        dist (radialRescale rho N z) z + ‖z‖ := htriangle
    _ < (t - s) + s := add_lt_add_of_lt_of_le hdist' hzNorm
    _ = t := by ring

/-- Uniform convergence is stable under a moving radial rescaling that tends
to the identity, provided the limiting function is continuous. -/
theorem tendstoUniformlyOn_comp_radialRescale
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hF : TendstoUniformlyOn F f atTop (closedBall (0 : ℂ) t))
    (hf : ContinuousOn f (closedBall (0 : ℂ) t)) :
    TendstoUniformlyOn
      (fun N z ↦ F N (radialRescale rho N z)) f atTop
      (closedBall (0 : ℂ) s) := by
  have hmaps := radialRescale_eventually_mapsTo_closedBall hrho hs hst
  have hrescale := radialRescale_tendstoUniformlyOn_id hrho hs
  have hfuniform : UniformContinuousOn f (closedBall (0 : ℂ) t) :=
    (isCompact_closedBall (0 : ℂ) t).uniformContinuousOn_of_continuous hf
  have hlimit : TendstoUniformlyOn
      (fun N z ↦ f (radialRescale rho N z)) f atTop
      (closedBall (0 : ℂ) s) := by
    have hIdMaps : MapsTo id (closedBall (0 : ℂ) s)
        (closedBall (0 : ℂ) t) := by
      intro z hz
      exact mem_closedBall_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hz).trans hst.le)
    simpa only [id_eq] using
      hfuniform.comp_tendstoUniformlyOn_eventually hmaps hIdMaps hrescale
  rw [Metric.tendstoUniformlyOn_iff] at hF hlimit ⊢
  intro epsilon hepsilon
  have hehalf : 0 < epsilon / 2 := half_pos hepsilon
  have hFev := hF (epsilon / 2) hehalf
  have hlimitev := hlimit (epsilon / 2) hehalf
  filter_upwards [hFev, hlimitev, hmaps] with N hN₁ hN₂ hNMaps z hz
  have h₁ := hN₁ (radialRescale rho N z) (hNMaps hz)
  have h₂ := hN₂ z hz
  exact (dist_triangle (f z) (f (radialRescale rho N z))
    (F N (radialRescale rho N z))).trans_lt (by
    linarith)

/-- Terminal-`1` Schur approximants remain locally uniformly convergent after
rescaling by any radii tending to one. -/
theorem scaledSchurApproximation_tendstoUniformlyOn_closedBall
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    {rho : ℕ → ℝ} (hrho : Tendsto rho atTop (nhds 1))
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    TendstoUniformlyOn
      (fun N z ↦ schurApproximation f 1 N (radialRescale rho N z))
      f atTop (closedBall (0 : ℂ) s) := by
  let t : ℝ := (s + 1) / 2
  have hst : s < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have ht0 : 0 ≤ t := le_trans hs hst.le
  apply tendstoUniformlyOn_comp_radialRescale hrho hs hst
  · exact schurApproximation_one_tendstoUniformlyOn_closedBall
      hchain ht0 ht1
  · exact (hchain 0).isSchur.1.continuousOn.mono
      (closedBall_subset_ball ht1)

end CrouzeixFormalization
