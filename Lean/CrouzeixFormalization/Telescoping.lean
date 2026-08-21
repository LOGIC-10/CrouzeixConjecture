import CrouzeixFormalization.SingularPair
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic

/-!
# The finite telescoping vector

This file verifies manuscript equations (vN-definition) and (wN-definition)
without invoking integration.  Fourier averaging is developed separately.
-/

noncomputable section

open scoped ComplexConjugate

namespace CrouzeixFormalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The scalar `conj α`, represented through the inverse in the circle group. -/
def circleConj (α : Circle) : ℂ := ((α⁻¹ : Circle) : ℂ)

@[simp] theorem circleConj_eq_conj (α : Circle) :
    circleConj α = star (α : ℂ) := by
  exact Circle.coe_inv_eq_conj α

@[simp] theorem circle_mul_circleConj (α : Circle) :
    (α : ℂ) * circleConj α = 1 := by
  calc
    (α : ℂ) * circleConj α = ((α * α⁻¹ : Circle) : ℂ) := rfl
    _ = 1 := by simp

theorem circle_mul_circleConj_pow_succ (α : Circle) (N : ℕ) :
    (α : ℂ) * circleConj α ^ (N + 1) = circleConj α ^ N := by
  rw [pow_succ]
  calc
    (α : ℂ) * (circleConj α ^ N * circleConj α) =
        ((α : ℂ) * circleConj α) * circleConj α ^ N := by ring
    _ = circleConj α ^ N := by rw [circle_mul_circleConj, one_mul]

/-- The vectors `v_N(α)` from the manuscript, written recursively. -/
def telescopingVector (F : E →L[ℂ] E) (x y : E) : ℕ → Circle → E
  | 0, _ => x
  | N + 1, α =>
      telescopingVector F x y N α +
        circleConj α ^ (N + 1) • (F ^ N) y

omit [CompleteSpace E] in
@[simp] theorem telescopingVector_zero
    (F : E →L[ℂ] E) (x y : E) (α : Circle) :
    telescopingVector F x y 0 α = x := rfl

omit [CompleteSpace E] in
theorem telescopingVector_succ
    (F : E →L[ℂ] E) (x y : E) (N : ℕ) (α : Circle) :
    telescopingVector F x y (N + 1) α =
      telescopingVector F x y N α +
        circleConj α ^ (N + 1) • (F ^ N) y := rfl

/-- Multiplication by `C_α = αI-F` telescopes to three Fourier modes. -/
theorem telescoping_identity
    {F : E →L[ℂ] E} (s : SingularPairData F) (N : ℕ) (α : Circle) :
    (α : ℂ) • telescopingVector F s.x s.y N α -
        F (telescopingVector F s.x s.y N α) =
      (α : ℂ) • s.x - ((s.lam - 1 : ℝ) : ℂ) • s.y -
        circleConj α ^ N • (F ^ N) s.y := by
  induction N with
  | zero =>
      simp only [telescopingVector_zero, pow_zero, ContinuousLinearMap.one_apply,
        one_smul]
      rw [s.map_x]
      module
  | succ N ih =>
      have hscalar := circle_mul_circleConj_pow_succ α N
      have hpow : F ((F ^ N) s.y) = (F ^ (N + 1)) s.y := by
        rw [pow_succ', ContinuousLinearMap.mul_apply]
      calc
        (α : ℂ) • telescopingVector F s.x s.y (N + 1) α -
              F (telescopingVector F s.x s.y (N + 1) α)
            = ((α : ℂ) • telescopingVector F s.x s.y N α -
                F (telescopingVector F s.x s.y N α)) +
              ((α : ℂ) * circleConj α ^ (N + 1)) • (F ^ N) s.y -
              circleConj α ^ (N + 1) • (F ^ (N + 1)) s.y := by
                rw [telescopingVector_succ, map_add, map_smul, hpow]
                module
        _ = ((α : ℂ) • s.x - ((s.lam - 1 : ℝ) : ℂ) • s.y -
                circleConj α ^ N • (F ^ N) s.y) +
              circleConj α ^ N • (F ^ N) s.y -
              circleConj α ^ (N + 1) • (F ^ (N + 1)) s.y := by
                rw [ih, hscalar]
        _ = (α : ℂ) • s.x - ((s.lam - 1 : ℝ) : ℂ) • s.y -
              circleConj α ^ (N + 1) • (F ^ (N + 1)) s.y := by
                module

end CrouzeixFormalization
