import CrouzeixFormalization.MatrixFoundations
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Cayley congruence and the sum-of-squares decomposition

This module checks the noncommutative matrix algebra in manuscript equations
(congruence-P) and (SOS-decomposition).  The analytic construction of `K` and
`R` is deliberately kept in separate modules.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder

namespace CrouzeixFormalization

/-- Hermitian real part of a complex square matrix. -/
def matrixRePart {n : ℕ} (A : CMatrix n) : CMatrix n :=
  (2 : ℂ)⁻¹ • (A + Aᴴ)

@[simp] theorem matrixRePart_add {n : ℕ} (A B : CMatrix n) :
    matrixRePart (A + B) = matrixRePart A + matrixRePart B := by
  simp [matrixRePart]
  module

/-- `C_α = αI-F`. -/
def cayleyDifference {n : ℕ} (F : CMatrix n) (α : Circle) : CMatrix n :=
  algebraMap ℂ (CMatrix n) (α : ℂ) - F

/-- `P_α(A) = α C_α⁻¹`. -/
def cayleyResolvent {n : ℕ} (F : CMatrix n) (α : Circle) : CMatrix n :=
  algebraMap ℂ (CMatrix n) (α : ℂ) * (cayleyDifference F α)⁻¹

theorem cayleyDifference_conjTranspose {n : ℕ} (F : CMatrix n) (α : Circle) :
    (cayleyDifference F α)ᴴ =
      algebraMap ℂ (CMatrix n) (star (α : ℂ)) - Fᴴ := by
  simp [cayleyDifference, Algebra.algebraMap_eq_smul_one]

theorem cayleyResolvent_congruence {n : ℕ} (F : CMatrix n) (α : Circle)
    (hdet : IsUnit (cayleyDifference F α).det) :
    (cayleyDifference F α)ᴴ * matrixRePart (cayleyResolvent F α) *
        cayleyDifference F α =
      1 - matrixRePart
        (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F) := by
  let C : CMatrix n := cayleyDifference F α
  let a : CMatrix n := algebraMap ℂ (CMatrix n) (α : ℂ)
  let b : CMatrix n := algebraMap ℂ (CMatrix n) (star (α : ℂ))
  have hC : C = cayleyDifference F α := rfl
  have ha : a = algebraMap ℂ (CMatrix n) (α : ℂ) := rfl
  have hb : b = algebraMap ℂ (CMatrix n) (star (α : ℂ)) := rfl
  have hCiC : C⁻¹ * C = 1 := by
    exact Matrix.nonsing_inv_mul C (by simpa [C] using hdet)
  have hCCi : C * C⁻¹ = 1 := by
    exact Matrix.mul_nonsing_inv C (by simpa [C] using hdet)
  have hCstar : Cᴴ * Cᴴ⁻¹ = 1 := by
    calc
      Cᴴ * Cᴴ⁻¹ = Cᴴ * C⁻¹ᴴ := by rw [Matrix.conjTranspose_nonsing_inv]
      _ = (C⁻¹ * C)ᴴ := by rw [Matrix.conjTranspose_mul]
      _ = 1 := by rw [hCiC, Matrix.conjTranspose_one]
  have hstarUnit : (star (α : ℂ)) * (α : ℂ) = 1 := by
    simp [RCLike.conj_mul]
  have hunitAB : b * a = 1 := by
    rw [ha, hb, ← map_mul, hstarUnit, map_one]
  have hunitBA : a * b = 1 := by
    rw [ha, hb, ← map_mul]
    have hscalar : (α : ℂ) * star (α : ℂ) = 1 := by
      rw [mul_comm, hstarUnit]
    rw [hscalar, map_one]
  have habC : a * Cᴴ = Cᴴ * a := Algebra.commutes _ _
  have hbaC : b * C = C * b := Algebra.commutes _ _
  have hfirst : Cᴴ * (a * C⁻¹) * C = a * Cᴴ := by
    calc
      Cᴴ * (a * C⁻¹) * C = (Cᴴ * a) * (C⁻¹ * C) := by noncomm_ring
      _ = Cᴴ * a := by rw [hCiC, Matrix.mul_one]
      _ = a * Cᴴ := habC.symm
  have hsecond : Cᴴ * (Cᴴ⁻¹ * b) * C = b * C := by
    calc
      Cᴴ * (Cᴴ⁻¹ * b) * C = (Cᴴ * Cᴴ⁻¹) * b * C := by noncomm_ring
      _ = b * C := by rw [hCstar, Matrix.one_mul]
  have haStar : aᴴ = b := by
    simp [a, b, Algebra.algebraMap_eq_smul_one]
  have hbStar : bᴴ = a := by
    simp [a, b, Algebra.algebraMap_eq_smul_one]
  change Cᴴ * matrixRePart (a * C⁻¹) * C =
    1 - matrixRePart (b * F)
  rw [matrixRePart]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul]
  rw [Matrix.conjTranspose_nonsing_inv, haStar, hfirst, hsecond]
  have hCform : C = a - F := by simp [C, a, cayleyDifference]
  have hCstarform : Cᴴ = b - Fᴴ := by
    rw [hCform, Matrix.conjTranspose_sub, haStar]
  rw [hCstarform, hCform]
  rw [matrixRePart, Matrix.conjTranspose_mul, hbStar]
  rw [Matrix.mul_sub, Matrix.mul_sub]
  have hFa : Fᴴ * a = a * Fᴴ := (Algebra.commutes _ _).symm
  rw [hFa]
  rw [hunitAB, hunitBA]
  module

/-- The exact algebraic decomposition after writing `P = K + R`. -/
theorem sos_decomposition {n : ℕ} (F K R : CMatrix n) (α : Circle)
    (hdet : IsUnit (cayleyDifference F α).det)
    (hPKR : cayleyResolvent F α = K + R) :
    1 - matrixRePart (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F) =
      (cayleyDifference F α)ᴴ * matrixRePart K * cayleyDifference F α +
      (cayleyDifference F α)ᴴ * matrixRePart R * cayleyDifference F α := by
  rw [← cayleyResolvent_congruence F α hdet, hPKR, matrixRePart_add]
  noncomm_ring

/-- Congruence preserves positive-semidefiniteness. -/
theorem congruence_posSemidef {n : ℕ} {H C : CMatrix n}
    (hH : H.PosSemidef) : (Cᴴ * H * C).PosSemidef := by
  exact hH.conjTranspose_mul_mul_same C

end CrouzeixFormalization
