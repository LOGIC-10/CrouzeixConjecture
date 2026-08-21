import CrouzeixFormalization.ConvexRiemannMap
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Convexity of concentric Riemann-map exhaustions

This file proves the classical Schwarz-lemma argument that the inverse images
of concentric disks under a normalized Riemann map of a convex domain are
convex.  No boundary extension or reflection theorem is used.
-/

noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace CrouzeixFormalization

/-- A biholomorphic pair between `U` and the unit disk, normalized so that
`center` corresponds to the origin.  The functions are total functions on
`ℂ`; all inverse and regularity assertions are restricted to their natural
domains. -/
structure NormalizedDiskBiholomorph (U : Set ℂ) (center : ℂ) where
  phi : ℂ → ℂ
  psi : ℂ → ℂ
  center_mem : center ∈ U
  phi_center : phi center = 0
  phi_differentiableOn : DifferentiableOn ℂ phi U
  psi_differentiableOn : DifferentiableOn ℂ psi (ball 0 1)
  phi_mapsTo : MapsTo phi U (ball 0 1)
  psi_mapsTo : MapsTo psi (ball 0 1) U
  phi_psi : LeftInvOn phi psi (ball 0 1)
  psi_phi : LeftInvOn psi phi U

namespace NormalizedDiskBiholomorph

variable {U : Set ℂ} {center : ℂ} (e : NormalizedDiskBiholomorph U center)

@[simp]
theorem psi_zero : e.psi 0 = center := by
  rw [← e.phi_center]
  exact e.psi_phi e.center_mem

@[simp]
theorem phi_psi_apply {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    e.phi (e.psi z) = z :=
  e.phi_psi hz

@[simp]
theorem psi_phi_apply {z : ℂ} (hz : z ∈ U) :
    e.psi (e.phi z) = z :=
  e.psi_phi hz

private theorem phi_convexCombo_norm_le_right
    (hUconvex : Convex ℝ U) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1)
    (hnorm : ‖z₁‖ ≤ ‖z₂‖) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖e.phi (a • e.psi z₁ + b • e.psi z₂)‖ ≤ ‖z₂‖ := by
  by_cases hz₂zero : z₂ = 0
  · subst z₂
    have hz₁zero : z₁ = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa using hnorm) (norm_nonneg z₁)
    subst z₁
    have hcombo : a • e.psi 0 + b • e.psi 0 = center := by
      rw [e.psi_zero, ← add_smul, hab, one_smul]
    rw [hcombo, e.phi_center]
  · let q : ℂ := z₁ / z₂
    let g : ℂ → ℂ := fun z =>
      a • e.psi (q * z) + b • e.psi z
    let h : ℂ → ℂ := fun z => e.phi (g z)
    have hqnorm : ‖q‖ ≤ 1 := by
      change ‖z₁ / z₂‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr hz₂zero)]
      exact hnorm
    have hq_maps : MapsTo (fun z : ℂ => q * z) (ball 0 1) (ball 0 1) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      calc
        ‖q * z‖ = ‖q‖ * ‖z‖ := norm_mul _ _
        _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hqnorm (norm_nonneg z)
        _ < 1 := by simpa using hz
    have hq_diff : DifferentiableOn ℂ (fun z : ℂ => q * z) (ball 0 1) :=
      (differentiableOn_const q).mul differentiableOn_id
    have hpsi_q_diff : DifferentiableOn ℂ (fun z : ℂ => e.psi (q * z)) (ball 0 1) :=
      e.psi_differentiableOn.comp hq_diff hq_maps
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
      simpa only [g, Complex.real_smul] using
        (hpsi_q_diff.const_mul (a : ℂ)).add
          (e.psi_differentiableOn.const_mul (b : ℂ))
    have hg_maps : MapsTo g (ball 0 1) U := by
      intro z hz
      exact hUconvex
        (e.psi_mapsTo (hq_maps hz)) (e.psi_mapsTo hz) ha hb hab
    have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
      e.phi_differentiableOn.comp hg_diff hg_maps
    have hh_maps : MapsTo h (ball 0 1) (closedBall 0 1) := by
      intro z hz
      exact ball_subset_closedBall (e.phi_mapsTo (hg_maps hz))
    have hg_zero : g 0 = center := by
      simp only [g, mul_zero, e.psi_zero, ← add_smul, hab, one_smul]
    have hh_zero : h 0 = 0 := by
      simp only [h, hg_zero, e.phi_center]
    have hz₂norm : ‖z₂‖ < 1 := by
      simpa only [mem_ball_zero_iff] using hz₂
    have hschwarz : ‖h z₂‖ ≤ ‖z₂‖ :=
      norm_le_norm_of_mapsTo_ball hh_diff hh_maps hh_zero hz₂norm
    have hqz₂ : q * z₂ = z₁ := by
      simp only [q, div_mul_cancel₀ _ hz₂zero]
    simpa only [h, g, hqz₂] using hschwarz

/-- The image under `psi` of every concentric disk of radius `r < 1` is
convex.  This is the interior convexity lemma used in radial exhaustion
arguments. -/
theorem convex_image_ball {r : ℝ} (hr : r < 1) (hUconvex : Convex ℝ U) :
    Convex ℝ (e.psi '' ball (0 : ℂ) r) := by
  rw [convex_iff_add_mem]
  rintro _ ⟨z₁, hz₁r, rfl⟩ _ ⟨z₂, hz₂r, rfl⟩ a b ha hb hab
  have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.le hz₁r
  have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.le hz₂r
  have hcomboU : a • e.psi z₁ + b • e.psi z₂ ∈ U :=
    hUconvex (e.psi_mapsTo hz₁) (e.psi_mapsTo hz₂) ha hb hab
  refine ⟨e.phi (a • e.psi z₁ + b • e.psi z₂), ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    rcases le_total ‖z₁‖ ‖z₂‖ with hnorm | hnorm
    · exact (e.phi_convexCombo_norm_le_right hUconvex hz₁ hz₂ hnorm ha hb hab).trans_lt
        (by simpa only [mem_ball_zero_iff] using hz₂r)
    · have hbound := e.phi_convexCombo_norm_le_right hUconvex hz₂ hz₁ hnorm hb ha
          (by linarith [hab])
      rw [add_comm] at hbound
      exact hbound.trans_lt (by simpa only [mem_ball_zero_iff] using hz₁r)
  · exact e.psi_phi hcomboU

/-- Every proper nonempty open convex domain admits a normalized disk
biholomorphism at any prescribed interior point.  The inverse is chosen only
on the disk, and its holomorphicity is proved locally from the analytic
inverse function theorem and injectivity. -/
theorem nonempty_normalizedDiskBiholomorph_of_isOpen_convex
    (hUopen : IsOpen U) (hUproper : U ≠ Set.univ)
    (hUconvex : Convex ℝ U) (hcenter : center ∈ U) :
    Nonempty (NormalizedDiskBiholomorph U center) := by
  classical
  obtain ⟨f, hf_diff, hf_inj, hf_image⟩ :=
    exists_riemannMap_of_isOpen_convex hUopen ⟨center, hcenter⟩
      hUproper hUconvex
  have hfc : f center ∈ 𝔻 := by
    simpa only [𝔻] using (show f center ∈ ball (0 : ℂ) 1 from
      hf_image ▸ ⟨center, hcenter, rfl⟩)
  let f₀ : ℂ → ℂ := fun z => φ hfc (f z)
  have hf_maps : MapsTo f U 𝔻 := by
    intro z hz
    simpa only [hf_image] using (show f z ∈ f '' U from ⟨z, hz, rfl⟩)
  have hf₀_diff : DifferentiableOn ℂ f₀ U :=
    (φ hfc).is_diff.comp hf_diff hf_maps
  have hf₀_maps : MapsTo f₀ U 𝔻 :=
    (φ hfc).maps_to.comp hf_maps
  have hf₀_inj : InjOn f₀ U :=
    (φ hfc).is_inj.comp hf_inj hf_maps
  have hf₀_center : f₀ center = 0 := by
    simp [f₀, φ]
  have hφ_image : (φ hfc : ℂ → ℂ) '' 𝔻 = 𝔻 := by
    apply Set.Subset.antisymm
    · exact image_subset_iff.mpr (φ hfc).maps_to
    · intro z hz
      refine ⟨φ (neg_in_𝔻 hfc) z, (φ (neg_in_𝔻 hfc)).maps_to hz, ?_⟩
      simpa using φ_inv (neg_in_𝔻 hfc) hz
  have hf₀_image : f₀ '' U = 𝔻 := by
    rw [show f₀ '' U = (φ hfc : ℂ → ℂ) '' (f '' U) by
      exact image_image (φ hfc) f U |>.symm, hf_image]
    simpa only [𝔻] using hφ_image
  have hsurj : ∀ z ∈ 𝔻, ∃ x, x ∈ U ∧ f₀ x = z := by
    intro z hz
    have hz' : z ∈ f₀ '' U := by
      rw [hf₀_image]
      exact hz
    simpa only [mem_image] using hz'
  let preimage : (z : ℂ) → z ∈ 𝔻 → {x : ℂ // x ∈ U ∧ f₀ x = z} :=
    fun z hz => ⟨Classical.choose (hsurj z hz), Classical.choose_spec (hsurj z hz)⟩
  let psi : ℂ → ℂ := fun z =>
    if hz : z ∈ 𝔻 then (preimage z hz : ℂ) else center
  have hpsi_maps : MapsTo psi 𝔻 U := by
    intro z hz
    simp only [psi, dif_pos hz]
    exact (preimage z hz).property.1
  have hf₀_psi : LeftInvOn f₀ psi 𝔻 := by
    intro z hz
    simp only [psi, dif_pos hz]
    exact (preimage z hz).property.2
  have hpsi_f₀ : LeftInvOn psi f₀ U := by
    intro z hz
    apply hf₀_inj (hpsi_maps (hf₀_maps hz)) hz
    exact hf₀_psi (hf₀_maps hz)
  have hpsi_diff : DifferentiableOn ℂ psi 𝔻 := by
    intro z hz
    let x : ℂ := psi z
    have hx : x ∈ U := hpsi_maps hz
    have hfx : f₀ x = z := hf₀_psi hz
    have hf₀_analytic : AnalyticAt ℂ f₀ x :=
      hf₀_diff.analyticAt (hUopen.mem_nhds hx)
    have hf₀_deriv : deriv f₀ x ≠ 0 :=
      deriv_ne_zero_of_inj hUopen hf₀_diff hf₀_inj hx
    let localInv : ℂ → ℂ :=
      hf₀_analytic.hasStrictDerivAt.localInverse f₀ (deriv f₀ x) x hf₀_deriv
    have hlocal_analytic : AnalyticAt ℂ localInv (f₀ x) :=
      hf₀_analytic.analyticAt_localInverse hf₀_deriv
    have hlocal_x : localInv (f₀ x) = x := by
      exact (hf₀_analytic.hasStrictDerivAt.eventually_left_inverse
        hf₀_deriv).self_of_nhds
    have hlocal_maps : ∀ᶠ w in 𝓝 (f₀ x), localInv w ∈ U := by
      apply hlocal_analytic.continuousAt.eventually
      rw [hlocal_x]
      exact hUopen.mem_nhds hx
    have hlocal_right : ∀ᶠ w in 𝓝 (f₀ x), f₀ (localInv w) = w := by
      exact hf₀_analytic.hasStrictDerivAt.eventually_right_inverse hf₀_deriv
    have hdisk : 𝔻 ∈ 𝓝 (f₀ x) := by
      rw [hfx]
      exact isOpen_ball.mem_nhds hz
    have heq : psi =ᶠ[𝓝 (f₀ x)] localInv := by
      filter_upwards [hdisk, hlocal_maps, hlocal_right] with w hwD hwU hright
      apply hf₀_inj (hpsi_maps hwD) hwU
      rw [hf₀_psi hwD, hright]
    have hpsi_analytic : AnalyticAt ℂ psi (f₀ x) :=
      hlocal_analytic.congr heq.symm
    rw [hfx] at hpsi_analytic
    exact hpsi_analytic.differentiableAt.differentiableWithinAt
  refine ⟨{
    phi := f₀
    psi := psi
    center_mem := hcenter
    phi_center := hf₀_center
    phi_differentiableOn := hf₀_diff
    psi_differentiableOn := by simpa only [𝔻] using hpsi_diff
    phi_mapsTo := by simpa only [𝔻] using hf₀_maps
    psi_mapsTo := by simpa only [𝔻] using hpsi_maps
    phi_psi := by simpa only [𝔻] using hf₀_psi
    psi_phi := hpsi_f₀ }⟩

/-- A proper open convex domain has a normalized Riemann map whose every
strictly smaller concentric inverse image is convex. -/
theorem exists_normalizedDiskBiholomorph_with_convex_scalings
    (hUopen : IsOpen U) (hUproper : U ≠ Set.univ)
    (hUconvex : Convex ℝ U) (hcenter : center ∈ U) :
    ∃ e : NormalizedDiskBiholomorph U center,
      ∀ {r : ℝ}, r < 1 → Convex ℝ (e.psi '' ball (0 : ℂ) r) := by
  obtain ⟨e⟩ := nonempty_normalizedDiskBiholomorph_of_isOpen_convex
    hUopen hUproper hUconvex hcenter
  exact ⟨e, fun hr => e.convex_image_ball hr hUconvex⟩

end NormalizedDiskBiholomorph

end CrouzeixFormalization
