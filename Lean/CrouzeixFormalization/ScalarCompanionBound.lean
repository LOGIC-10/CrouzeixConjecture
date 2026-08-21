import CrouzeixFormalization.BoundaryFiberKernel
import Mathlib.Tactic

/-!
# Scalar consequence of the normalized fiber kernel

The manuscript uses the positive operator kernel twice: first at the matrix
`A`, and then at an arbitrary scalar point `z` of the domain.  This file
formalizes the second use.  From the same symmetrized moment estimate it
derives the uniform companion bound `|g_m(z)| ≤ 3` whenever `|f(z)| ≤ 1`.
-/

noncomputable section

open scoped ComplexConjugate

namespace CrouzeixFormalization

/-- Multiplication by a complex scalar as a continuous complex-linear map. -/
def scalarMultiplication (z : ℂ) : ℂ →L[ℂ] ℂ :=
  z • ContinuousLinearMap.id ℂ ℂ

@[simp] theorem scalarMultiplication_apply (z w : ℂ) :
    scalarMultiplication z w = z * w := by
  simp [scalarMultiplication]

@[simp] theorem scalarMultiplication_one (z : ℂ) :
    scalarMultiplication z 1 = z := by
  simp

@[simp] theorem scalarMultiplication_adjoint (z : ℂ) :
    (scalarMultiplication z).adjoint = scalarMultiplication (star z) := by
  apply ContinuousLinearMap.ext
  intro w
  refine ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [scalarMultiplication, mul_comm, mul_left_comm]

@[simp] theorem scalarMultiplication_mul (z w : ℂ) :
    (scalarMultiplication z).comp (scalarMultiplication w) =
      scalarMultiplication (z * w) := by
  apply ContinuousLinearMap.ext
  intro v
  simp [mul_assoc]

@[simp] theorem scalarMultiplication_pow (z : ℂ) (m : ℕ) :
    scalarMultiplication z ^ m = scalarMultiplication (z ^ m) := by
  induction m with
  | zero =>
      apply ContinuousLinearMap.ext
      intro v
      simp [scalarMultiplication]
  | succ m ih =>
      rw [pow_succ, ih]
      apply ContinuousLinearMap.ext
      intro v
      simp [pow_succ, mul_assoc]

/-- The scalar symmetrized estimate implies the manuscript's uniform
`3`-bound for every conjugate Cauchy companion. -/
theorem scalar_companion_norm_le_three
    {Z : Type*} {d : ℕ} {boundaryMap : Z → Circle}
    {cover : FiniteFiberEnumeration boundaryMap d}
    {D : FiberResolventData cover ℂ}
    {f : ℂ} {g : ℕ → ℂ}
    (M : FiberChangeOfVariables D (scalarMultiplication f)
      (fun m ↦ scalarMultiplication (g m)))
    (hf : ‖f‖ ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    ‖g m‖ ≤ 3 := by
  have hsym := M.power_companion_norm_le_two m hm
  have happly :
      ‖(scalarMultiplication f ^ m +
          (scalarMultiplication (g m)).adjoint) 1‖ ≤ 2 := by
    calc
      ‖(scalarMultiplication f ^ m +
          (scalarMultiplication (g m)).adjoint) 1‖ ≤
          ‖scalarMultiplication f ^ m +
            (scalarMultiplication (g m)).adjoint‖ * ‖(1 : ℂ)‖ :=
        (scalarMultiplication f ^ m +
          (scalarMultiplication (g m)).adjoint).le_opNorm 1
      _ ≤ 2 := by simpa using hsym
  have hsum : ‖f ^ m + star (g m)‖ ≤ 2 := by
    simpa using happly
  calc
    ‖g m‖ = ‖star (g m)‖ := by simp
    _ = ‖(f ^ m + star (g m)) - f ^ m‖ := by ring_nf
    _ ≤ ‖f ^ m + star (g m)‖ + ‖f ^ m‖ := norm_sub_le _ _
    _ ≤ 2 + 1 := by
      gcongr
      simpa [norm_pow] using pow_le_one₀ (norm_nonneg f) hf
    _ = 3 := by norm_num

end CrouzeixFormalization
