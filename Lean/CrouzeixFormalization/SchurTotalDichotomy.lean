import CrouzeixFormalization.SchurFunctionalCalculus

/-!
# Total Schur-algorithm dichotomy

This module packages the finite-stage dichotomy into the global alternative
needed in the final reduction.  A Schur function either admits every finite
strict Schur chain, or there is a first stage at which the Schur parameter is
unimodular.  In the latter case the corresponding reverse Schur approximant
recovers the original function exactly on the open unit disc.
-/

noncomputable section

namespace CrouzeixFormalization

open Function Metric Set

/-- A Schur function either has strict Schur parameters at every finite
stage, or the Schur algorithm terminates at a finite stage. -/
theorem schurChain_all_or_terminates {f : ℂ → ℂ}
    (hf : IsSchurFunction f) :
    (∀ N : ℕ, SchurChain f N) ∨ ∃ N : ℕ, SchurTerminatesAt f N := by
  classical
  by_cases hall : ∀ N : ℕ, SchurChain f N
  · exact Or.inl hall
  · right
    have hex : ∃ N : ℕ, ¬ SchurChain f N := by
      simpa only [not_forall] using hall
    let n := Nat.find hex
    have hnnot : ¬ SchurChain f n := Nat.find_spec hex
    have hnne : n ≠ 0 := by
      intro hn
      apply hnnot
      simpa [n, hn] using hf
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnne
    have hkchain : SchurChain f k := by
      have hklt : k < Nat.find hex := by
        simp [n, hk]
      exact Classical.not_not.mp (Nat.find_min hex hklt)
    rcases hkchain.extend_or_terminates with hext | hterm
    · exfalso
      apply hnnot
      simpa [hk] using hext
    · exact ⟨k, hterm⟩

/-- In the terminating alternative, one finite reverse Schur approximant is
literally the original Schur function throughout the unit disc. -/
theorem schurChain_all_or_exact_terminal_approximation {f : ℂ → ℂ}
    (hf : IsSchurFunction f) :
    (∀ N : ℕ, SchurChain f N) ∨
      ∃ N : ℕ, ∃ u : ℂ,
        SchurTerminatesAt f N ∧ ‖u‖ = 1 ∧
          EqOn (schurApproximation f u N) f (ball 0 1) := by
  rcases schurChain_all_or_terminates hf with hall | ⟨N, hterm⟩
  · exact Or.inl hall
  · right
    refine ⟨N, schurIterate f N 0, hterm, hterm.2, ?_⟩
    intro z hz
    exact schurApproximation_terminal_eq hterm (mem_ball_zero_iff.mp hz)

end CrouzeixFormalization
