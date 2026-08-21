import CrouzeixFormalization.MatrixFoundations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-!
# Singular-vector state identities

This file checks the Hilbert-space algebra used in manuscript lines 255--278.
The statements are independent of the analytic functional calculus: an
operator `H` only needs to commute with `F`.
-/

noncomputable section

open scoped ComplexConjugate

namespace CrouzeixFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The exact two-sided singular-vector equations used in the manuscript. -/
structure SingularPairData (F : E →L[ℂ] E) where
  x : E
  y : E
  lam : ℝ
  lam_pos : 0 < lam
  norm_x : ‖x‖ = 1
  norm_y : ‖y‖ = 1
  map_x : F x = (lam : ℂ) • y
  adjoint_map_y : F.adjoint y = (lam : ℂ) • x

namespace SingularPairData

variable {F H : E →L[ℂ] E} (s : SingularPairData F)

theorem lam_ne_zero : s.lam ≠ 0 := ne_of_gt s.lam_pos

theorem lam_complex_ne_zero : (s.lam : ℂ) ≠ 0 := by
  exact_mod_cast s.lam_ne_zero

/-- The right singular vector expressed through the left one. -/
theorem y_eq_inv_smul_map_x :
    s.y = ((s.lam : ℂ)⁻¹) • F s.x := by
  rw [s.map_x, smul_smul]
  simp [s.lam_complex_ne_zero]

/-- `F†F x = λ²x`, derived only from the two singular equations. -/
theorem adjoint_comp_map_x :
    F.adjoint (F s.x) = ((s.lam : ℂ) ^ 2) • s.x := by
  rw [s.map_x, map_smul, s.adjoint_map_y, smul_smul]
  ring_nf

/-- The vector state has the same value at the two singular vectors. -/
theorem state_identity
    (hcomm : H.comp F = F.comp H) :
    inner ℂ s.y (H s.y) = inner ℂ s.x (H s.x) := by
  let a : ℂ := s.lam
  have ha : a ≠ 0 := s.lam_complex_ne_zero
  have happ : H (F s.x) = F (H s.x) := by
    exact congrArg (fun T : E →L[ℂ] E => T s.x) hcomm
  have henergy :
      (a * a) * inner ℂ s.y (H s.y) =
        (a * a) * inner ℂ s.x (H s.x) := by
    calc
      (a * a) * inner ℂ s.y (H s.y)
          = inner ℂ (F s.x) (H (F s.x)) := by
              rw [s.map_x]
              simp only [map_smul, inner_smul_left, inner_smul_right]
              simp [a]
              ring
      _ = inner ℂ (F s.x) (F (H s.x)) := by rw [happ]
      _ = inner ℂ (F.adjoint (F s.x)) (H s.x) := by
            rw [ContinuousLinearMap.adjoint_inner_left]
      _ = (a * a) * inner ℂ s.x (H s.x) := by
            have hstar : (starRingEnd ℂ) ((s.lam : ℂ) ^ 2) = a * a := by
              simp [a, pow_two]
            rw [s.adjoint_comp_map_x, inner_smul_left, hstar]
  exact mul_left_cancel₀ (mul_ne_zero ha ha) henergy

/-- The mixed state is the next `F`-moment divided by `λ`. -/
theorem cross_identity
    (hcomm : H.comp F = F.comp H) :
    inner ℂ s.x (H s.y) =
      (s.lam : ℂ)⁻¹ * inner ℂ s.x (F (H s.x)) := by
  rw [s.y_eq_inv_smul_map_x, map_smul, inner_smul_right]
  have happ : H (F s.x) = F (H s.x) :=
    congrArg (fun T : E →L[ℂ] E => T s.x) hcomm
  rw [happ]

end SingularPairData

end CrouzeixFormalization
