import CrouzeixFormalization.FiniteBlaschke
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Radii enclosing finite Blaschke zeros

The conformal-circle implementation works on a strict source circle of
radius less than one.  Every finite family of Blaschke zeros can be enclosed
by such a circle, while simultaneously imposing any prescribed lower radius
strictly below one.  A canonical choice with a lower bound tending to one is
also provided for sequences of finite Blaschke products.
-/

noncomputable section

namespace CrouzeixFormalization

open Filter

/-- A strict circle can be placed above a prescribed radius and all zeros of
a finite Blaschke product, while remaining inside the unit circle. -/
theorem exists_blaschke_enclosing_radius {q : ℕ} {a : Fin q → ℂ}
    (ha : BlaschkeZeros a) {s : ℝ} (hs : s < 1) :
    ∃ r : ℝ, s < r ∧ r < 1 ∧ ∀ i, ‖a i‖ < r := by
  classical
  cases isEmpty_or_nonempty (Fin q) with
  | inl hempty =>
      let r := (s + 1) / 2
      refine ⟨r, by dsimp [r]; linarith, by dsimp [r]; linarith, ?_⟩
      intro i
      exact isEmptyElim i
  | inr hnonempty =>
      letI : Nonempty (Fin q) := hnonempty
      obtain ⟨i₀, -, hi₀⟩ :=
        Finset.exists_max_image Finset.univ (fun i : Fin q ↦ ‖a i‖)
          Finset.univ_nonempty
      let m : ℝ := max s ‖a i₀‖
      let r : ℝ := (m + 1) / 2
      have hm : m < 1 := by
        rw [max_lt_iff]
        exact ⟨hs, ha i₀⟩
      have hmr : m < r := by
        dsimp [r]
        linarith
      refine ⟨r, (le_max_left s ‖a i₀‖).trans_lt hmr,
        by dsimp [r]; linarith, ?_⟩
      intro i
      exact (hi₀ i (Finset.mem_univ i)).trans_lt
        ((le_max_right s ‖a i₀‖).trans_lt hmr)

/-- A simple increasing floor below one. -/
def blaschkeRadiusFloor (N : ℕ) : ℝ :=
  1 - ((N + 2 : ℕ) : ℝ)⁻¹

theorem blaschkeRadiusFloor_lt_one (N : ℕ) :
    blaschkeRadiusFloor N < 1 := by
  have hpos : 0 < ((N + 2 : ℕ) : ℝ) := by positivity
  simp only [blaschkeRadiusFloor]
  exact sub_lt_self 1 (inv_pos.mpr hpos)

theorem tendsto_blaschkeRadiusFloor :
    Tendsto blaschkeRadiusFloor atTop (nhds 1) := by
  have hnat : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 2)
  have hinv : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ)⁻¹)
      atTop (nhds 0) := tendsto_inv_atTop_zero.comp hnat
  simpa only [blaschkeRadiusFloor, sub_zero] using
    tendsto_const_nhds.sub hinv

/-- A chosen admissible radius for the `N`-th member of an arbitrary family
of finite Blaschke products. -/
def chosenBlaschkeRadius
    (q : ℕ → ℕ) (a : ∀ N, Fin (q N) → ℂ)
    (ha : ∀ N, BlaschkeZeros (a N)) (N : ℕ) : ℝ :=
  Classical.choose
    (exists_blaschke_enclosing_radius (ha N)
      (blaschkeRadiusFloor_lt_one N))

theorem blaschkeRadiusFloor_lt_chosenBlaschkeRadius
    (q : ℕ → ℕ) (a : ∀ N, Fin (q N) → ℂ)
    (ha : ∀ N, BlaschkeZeros (a N)) (N : ℕ) :
    blaschkeRadiusFloor N < chosenBlaschkeRadius q a ha N :=
  (Classical.choose_spec
    (exists_blaschke_enclosing_radius (ha N)
      (blaschkeRadiusFloor_lt_one N))).1

theorem chosenBlaschkeRadius_lt_one
    (q : ℕ → ℕ) (a : ∀ N, Fin (q N) → ℂ)
    (ha : ∀ N, BlaschkeZeros (a N)) (N : ℕ) :
    chosenBlaschkeRadius q a ha N < 1 :=
  (Classical.choose_spec
    (exists_blaschke_enclosing_radius (ha N)
      (blaschkeRadiusFloor_lt_one N))).2.1

theorem norm_lt_chosenBlaschkeRadius
    (q : ℕ → ℕ) (a : ∀ N, Fin (q N) → ℂ)
    (ha : ∀ N, BlaschkeZeros (a N)) (N : ℕ) (i : Fin (q N)) :
    ‖a N i‖ < chosenBlaschkeRadius q a ha N :=
  (Classical.choose_spec
    (exists_blaschke_enclosing_radius (ha N)
      (blaschkeRadiusFloor_lt_one N))).2.2 i

/-- The chosen radii converge to one, irrespective of the individual zero
locations. -/
theorem tendsto_chosenBlaschkeRadius
    (q : ℕ → ℕ) (a : ∀ N, Fin (q N) → ℂ)
    (ha : ∀ N, BlaschkeZeros (a N)) :
    Tendsto (chosenBlaschkeRadius q a ha) atTop (nhds 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_blaschkeRadiusFloor tendsto_const_nhds
  · exact Filter.Eventually.of_forall fun N ↦
      (blaschkeRadiusFloor_lt_chosenBlaschkeRadius q a ha N).le
  · exact Filter.Eventually.of_forall fun N ↦
      (chosenBlaschkeRadius_lt_one q a ha N).le

end CrouzeixFormalization
