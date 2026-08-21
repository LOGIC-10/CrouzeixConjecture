import CrouzeixFormalization.MatrixFoundations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-!
# Topology of the finite-dimensional numerical range

This module supplies the compactness and maximum-attainment facts needed to
read the suprema in `MatrixFoundations` as the literal maxima in the frozen
manuscript.  It also records the elementary spectral inclusion obtained by
normalizing a finite-dimensional eigenvector.
-/

namespace CrouzeixFormalization

open Polynomial
open scoped Matrix Matrix.Norms.L2Operator Polynomial

/-- Matrix action is continuous in the vector argument. -/
theorem continuous_matrixAction {n : ℕ} (A : CMatrix n) :
    Continuous (matrixAction A) := by
  simpa [matrixAction] using (matrixOperator A).continuous

/-- The numerical-range quadratic form is continuous. -/
theorem continuous_matrixQuadraticForm {n : ℕ} (A : CMatrix n) :
    Continuous (matrixQuadraticForm A) := by
  simpa [matrixQuadraticForm] using
    (continuous_id.inner (continuous_matrixAction A))

/-- The numerical range is the continuous image of the Euclidean unit sphere. -/
theorem numericalRange_eq_image_unitSphere {n : ℕ} (A : CMatrix n) :
    numericalRange A =
      matrixQuadraticForm A '' Metric.sphere (0 : CVector n) 1 := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    simpa [Metric.mem_sphere] using hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    simpa [Metric.mem_sphere] using hx

/-- In positive dimension the numerical range is nonempty. -/
theorem numericalRange_nonempty {n : ℕ} (hn : 0 < n) (A : CMatrix n) :
    (numericalRange A).Nonempty := by
  let i : Fin n := ⟨0, hn⟩
  let x : CVector n := EuclideanSpace.single i 1
  refine ⟨matrixQuadraticForm A x, x, ?_, rfl⟩
  simp [x]

/-- In finite dimensions the numerical range is compact. -/
theorem numericalRange_isCompact {n : ℕ} (A : CMatrix n) :
    IsCompact (numericalRange A) := by
  rw [numericalRange_eq_image_unitSphere]
  exact (isCompact_sphere (0 : CVector n) 1).image
    (continuous_matrixQuadraticForm A)

/-- The quadratic form obeys the expected operator-norm estimate. -/
theorem norm_matrixQuadraticForm_le {n : ℕ} (A : CMatrix n) (x : CVector n) :
    ‖matrixQuadraticForm A x‖ ≤ ‖A‖ * ‖x‖ ^ 2 := by
  calc
    ‖matrixQuadraticForm A x‖ ≤ ‖x‖ * ‖matrixAction A x‖ := by
      exact norm_inner_le_norm x (matrixAction A x)
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by
      apply mul_le_mul_of_nonneg_left
      · simpa [matrixAction] using (matrixOperator A).le_opNorm x
      · exact norm_nonneg x
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

/-- Every point of the numerical range is bounded by the matrix operator norm. -/
theorem norm_le_of_mem_numericalRange {n : ℕ} {A : CMatrix n} {z : ℂ}
    (hz : z ∈ numericalRange A) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨x, hx, rfl⟩ := hz
  simpa [hx] using norm_matrixQuadraticForm_le A x

/-- The norm of a scalar polynomial is continuous. -/
theorem continuous_norm_polynomialEval (p : ℂ[X]) :
    Continuous (fun z : ℂ => ‖p.eval z‖) :=
  p.continuous.norm

/-- A scalar polynomial attains its numerical-range supremum.  The equality
identifies the `sSup` used in `MatrixFoundations` with an actual maximum. -/
theorem exists_polynomial_maximizer {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (p : ℂ[X]) :
    ∃ z ∈ numericalRange A,
      polynomialSupOnNumericalRange A p = ‖p.eval z‖ ∧
        ∀ w ∈ numericalRange A, ‖p.eval w‖ ≤ ‖p.eval z‖ := by
  simpa [polynomialSupOnNumericalRange] using
    (numericalRange_isCompact A).exists_sSup_image_eq_and_ge
      (numericalRange_nonempty hn A)
      (continuous_norm_polynomialEval p).continuousOn

/-- Equivalently, a unit vector realizes the maximum of `|p(xᴴAx)|`. -/
theorem exists_unitVector_polynomial_maximizer {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (p : ℂ[X]) :
    ∃ x : CVector n, ‖x‖ = 1 ∧
      polynomialSupOnNumericalRange A p =
        ‖p.eval (matrixQuadraticForm A x)‖ ∧
      ∀ y : CVector n, ‖y‖ = 1 →
        ‖p.eval (matrixQuadraticForm A y)‖ ≤
          ‖p.eval (matrixQuadraticForm A x)‖ := by
  obtain ⟨z, hz, hsup, hmax⟩ := exists_polynomial_maximizer hn A p
  obtain ⟨x, hx, hxz⟩ := hz
  refine ⟨x, hx, ?_, ?_⟩
  · simpa [hxz] using hsup
  · intro y hy
    simpa [hxz] using hmax (matrixQuadraticForm A y) ⟨y, hy, rfl⟩

/-- An eigenvalue of the matrix action belongs to the numerical range. -/
theorem eigenvalue_mem_numericalRange {n : ℕ} {A : CMatrix n} {z : ℂ}
    (hz : Module.End.HasEigenvalue (Matrix.toEuclideanLin A) z) :
    z ∈ numericalRange A := by
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  let x : CVector n := ((‖v‖ : ℂ)⁻¹) • v
  have hxnorm : ‖x‖ = 1 := by
    simp [x, norm_smul, hv0]
  refine ⟨x, hxnorm, ?_⟩
  have hvapply : matrixAction A v = z • v := by
    simpa [matrixAction, matrixOperator] using hv.apply_eq_smul
  have hAx : matrixAction A x = z • x := by
    calc
      matrixAction A x = ((‖v‖ : ℂ)⁻¹) • matrixAction A v := by
        change matrixOperator A (((‖v‖ : ℂ)⁻¹) • v) = _
        exact (matrixOperator A).map_smul ((‖v‖ : ℂ)⁻¹) v
      _ = ((‖v‖ : ℂ)⁻¹) • (z • v) := by rw [hvapply]
      _ = z • (((‖v‖ : ℂ)⁻¹) • v) := by
        simp only [smul_smul]
        rw [mul_comm]
      _ = z • x := rfl
  rw [matrixQuadraticForm, hAx, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one hxnorm, mul_one]

/-- Every spectral value of a finite complex matrix belongs to its numerical range. -/
theorem spectrum_subset_numericalRange {n : ℕ} (A : CMatrix n) :
    spectrum ℂ A ⊆ numericalRange A := by
  intro z hz
  apply eigenvalue_mem_numericalRange
  rw [Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLpLin 2]
  exact hz

end CrouzeixFormalization
