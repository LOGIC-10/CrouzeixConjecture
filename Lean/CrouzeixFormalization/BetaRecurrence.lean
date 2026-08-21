import CrouzeixFormalization.Recurrence
import CrouzeixFormalization.SingularPair

/-!
# The beta recurrence: explicit real-algebra interface

This module formalizes the real-variable layer of manuscript lines 241--362.
The analytic objects enter only through explicitly named complex moment and
pairing sequences and explicitly stated bounds/identities.  No positivity,
functional-calculus, or Fourier assertion is built into a definition.
-/

noncomputable section

namespace CrouzeixFormalization

/-- The manuscript sequence `βₘ = Re τ(f^m gₘ)`, abstracting only the complex
state moments themselves. -/
def betaSequence (stateMoment : ℕ → ℂ) : ℕ → ℝ :=
  fun m => (stateMoment m).re

@[simp] theorem betaSequence_apply (stateMoment : ℕ → ℂ) (m : ℕ) :
    betaSequence stateMoment m = (stateMoment m).re :=
  rfl

/-- The initial beta estimate is a purely real consequence of the
symmetrized-companion coefficient bound and its exact state-pairing identity.

`symmetrizedPairing` represents `y*(F + G₁†)x`; both the analytic bound and the
identity reducing its real part to beta data are separate hypotheses. -/
theorem beta_one_bound_of_symmetrized_pairing
    (lam : ℝ) (hlam : 0 < lam) (β : ℕ → ℝ)
    (symmetrizedPairing : ℂ)
    (hbound : symmetrizedPairing.re ≤ 2)
    (hidentity : symmetrizedPairing.re = lam + β 1 / lam) :
    β 1 ≤ -lam * (lam - 2) := by
  rw [hidentity] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound hlam.le
  field_simp [ne_of_gt hlam] at hscaled
  nlinarith

/-- The boxed recurrence follows by clearing the positive factor `lam` in
the positive-remainder comparison after substituting the exact real part of
the three surviving Fourier pairings. -/
theorem beta_recurrence_of_positive_remainder
    (lam : ℝ) (hlam : 0 < lam) (β : ℕ → ℝ) (N : ℕ)
    (remainderPairing : ℂ)
    (hcomparison : remainderPairing.re ≤ 2 - lam)
    (hthreePairings :
      remainderPairing.re =
        (lam - 1) / lam * β 1 +
          1 / lam * β (N + 1) - (lam - 1) * β N) :
    β (N + 1) ≤
      -lam * (lam - 2) - (lam - 1) * β 1 +
        lam * (lam - 1) * β N := by
  rw [hthreePairings] at hcomparison
  have hscaled := mul_le_mul_of_nonneg_left hcomparison hlam.le
  field_simp [ne_of_gt hlam] at hscaled
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
variable {F : E →L[ℂ] E}

/-- Explicit interface between the analytic construction and the beta
recurrence.  Each non-algebraic input from the manuscript is a separate field:

* complex state moments defining beta;
* the uniform calculus bound;
* the symmetrized-companion coefficient bound and exact identity;
* the positive-remainder comparison and exact three-pairing identity.

The singular value is supplied by actual `SingularPairData`, rather than by an
unrelated real parameter. -/
structure BetaStateInterface (s : SingularPairData F) (M : ℝ) where
  stateMoment : ℕ → ℂ
  symmetrizedPairing : ℂ
  remainderPairing : ℕ → ℂ
  uniform_bound :
    ∀ m : ℕ, 1 ≤ m → |betaSequence stateMoment m| ≤ 3 * M
  symmetrized_inner_bound : symmetrizedPairing.re ≤ 2
  initial_pairing_identity :
    symmetrizedPairing.re =
      s.lam + betaSequence stateMoment 1 / s.lam
  positive_remainder_comparison :
    ∀ N : ℕ, 1 ≤ N → (remainderPairing N).re ≤ 2 - s.lam
  three_pairing_real_identity :
    ∀ N : ℕ, 1 ≤ N →
      (remainderPairing N).re =
        (s.lam - 1) / s.lam * betaSequence stateMoment 1 +
          1 / s.lam * betaSequence stateMoment (N + 1) -
            (s.lam - 1) * betaSequence stateMoment N

namespace BetaStateInterface

variable {s : SingularPairData F} {M : ℝ}

/-- The beta sequence exposed by the interface. -/
def beta (d : BetaStateInterface s M) : ℕ → ℝ :=
  betaSequence d.stateMoment

@[simp] theorem beta_apply (d : BetaStateInterface s M) (m : ℕ) :
    d.beta m = (d.stateMoment m).re :=
  rfl

/-- Interface form of the manuscript's initial bound
`β₁ ≤ -λ(λ-2)`. -/
theorem beta_one_bound (d : BetaStateInterface s M) :
    d.beta 1 ≤ -s.lam * (s.lam - 2) := by
  exact beta_one_bound_of_symmetrized_pairing s.lam s.lam_pos d.beta
    d.symmetrizedPairing d.symmetrized_inner_bound
    d.initial_pairing_identity

/-- Interface form of the boxed beta recurrence. -/
theorem boxed_recurrence (d : BetaStateInterface s M) (N : ℕ)
    (hN : 1 ≤ N) :
    d.beta (N + 1) ≤
      -s.lam * (s.lam - 2) - (s.lam - 1) * d.beta 1 +
        s.lam * (s.lam - 1) * d.beta N := by
  exact beta_recurrence_of_positive_remainder s.lam s.lam_pos d.beta N
    (d.remainderPairing N) (d.positive_remainder_comparison N hN)
    (d.three_pairing_real_identity N hN)

/-- Uniform boundedness and the explicit analytic-to-beta interface exclude
the manuscript's contradiction hypothesis `2 < λ`. -/
theorem not_two_lt_lam (d : BetaStateInterface s M) : ¬2 < s.lam := by
  intro hlam
  exact recurrence_contradiction s.lam M hlam d.beta d.uniform_bound
    d.beta_one_bound d.boxed_recurrence

/-- Final non-strict form: the singular value in any such beta state is at
most two. -/
theorem lam_le_two (d : BetaStateInterface s M) : s.lam ≤ 2 :=
  le_of_not_gt d.not_two_lt_lam

end BetaStateInterface

end CrouzeixFormalization
