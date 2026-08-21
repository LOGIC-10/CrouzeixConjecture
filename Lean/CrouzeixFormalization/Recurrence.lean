import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Bounded recurrence contradiction

This module checks the terminal real-variable argument in manuscript
lines 369--401.  The hypotheses corresponding to the analytic construction
are derived in later modules; they are deliberately explicit here.
-/

namespace CrouzeixFormalization

/--
If `lam > 2`, a uniformly bounded real sequence cannot satisfy the initial
bound and the affine recurrence obtained in the manuscript.
-/
theorem recurrence_contradiction
    (lam M : ℝ) (hlam : 2 < lam)
    (β : ℕ → ℝ)
    (hBound : ∀ n : ℕ, 1 ≤ n → |β n| ≤ 3 * M)
    (hBetaOne : β 1 ≤ -lam * (lam - 2))
    (hRec : ∀ n : ℕ, 1 ≤ n →
      β (n + 1) ≤
        -lam * (lam - 2) - (lam - 1) * β 1 +
          lam * (lam - 1) * β n) :
    False := by
  let q : ℝ := lam * (lam - 1)
  let c : ℝ := -lam * (lam - 2) - (lam - 1) * β 1
  have hq : 1 < q := by
    dsimp [q]
    nlinarith
  have hq0 : 0 < q - 1 := by linarith
  have hprod : 0 < lam * (lam - 2) := by
    have hlam0 : 0 < lam := by linarith
    have hlam2 : 0 < lam - 2 := sub_pos.mpr hlam
    exact mul_pos hlam0 hlam2
  have hBetaOneLt : β 1 < 1 := by
    have hneg : -lam * (lam - 2) < 1 := by nlinarith
    linarith
  let s : ℝ := -c / (q - 1)
  let U : ℕ → ℝ := fun k => s + q ^ k * (β 1 - s)
  have hU0 : U 0 = β 1 := by
    simp [U]
  have hURec (k : ℕ) : U (k + 1) = c + q * U k := by
    dsimp [U]
    rw [show s = -c / (q - 1) by rfl]
    field_simp [ne_of_gt hq0]
    ring
  have hMajorize : ∀ k : ℕ, β (k + 1) ≤ U k := by
    intro k
    induction k with
    | zero => simp [hU0]
    | succ k ih =>
        have hStep := hRec (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
        have hqNonneg : 0 ≤ q := le_of_lt (lt_trans (by norm_num) hq)
        calc
          β (k + 2) ≤ c + q * β (k + 1) := by
            simpa [c, q, Nat.add_assoc] using hStep
          _ ≤ c + q * U k := by gcongr
          _ = U (k + 1) := (hURec k).symm
  have hFixed :
      (q - 1) * (β 1 - s) =
        lam * (lam - 2) * (β 1 - 1) := by
    have hne : q - 1 ≠ 0 := ne_of_gt hq0
    dsimp [s]
    field_simp [hne]
    dsimp [c, q]
    ring
  have hBetaBelow : β 1 - s < 0 := by
    have hrhs : lam * (lam - 2) * (β 1 - 1) < 0 :=
      mul_neg_of_pos_of_neg hprod (sub_neg.mpr hBetaOneLt)
    rw [← hFixed] at hrhs
    nlinarith
  let d : ℝ := s - β 1
  have hd : 0 < d := by
    dsimp [d]
    linarith
  have hUForm (k : ℕ) : U k = s - q ^ k * d := by
    dsimp [U, d]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℕ, s + 3 * M < q ^ k * d := by
    by_cases hTarget : s + 3 * M ≤ 0
    · refine ⟨0, ?_⟩
      simpa using lt_of_le_of_lt hTarget hd
    · have hTendsto : ∀ b : ℝ, ∃ N : ℕ, ∀ n ≥ N, b ≤ q ^ n := by
        simpa [Filter.tendsto_atTop_atTop] using
          tendsto_pow_atTop_atTop_of_one_lt hq
      obtain ⟨N, hN⟩ := hTendsto ((s + 3 * M) / d + 1)
      have hPow : (s + 3 * M) / d < q ^ N := by
        have := hN N (le_refl N)
        linarith
      refine ⟨N, ?_⟩
      have hMul := mul_lt_mul_of_pos_right hPow hd
      have hCancel : ((s + 3 * M) / d) * d = s + 3 * M := by
        field_simp [ne_of_gt hd]
      rwa [hCancel] at hMul
  have hUNeg : U k < -3 * M := by
    rw [hUForm]
    linarith
  have hBetaNeg : β (k + 1) < -3 * M := lt_of_le_of_lt (hMajorize k) hUNeg
  have hAbs := hBound (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have hLower : -3 * M ≤ β (k + 1) := by
    have hLower' := (abs_le.mp hAbs).1
    nlinarith
  linarith

end CrouzeixFormalization
