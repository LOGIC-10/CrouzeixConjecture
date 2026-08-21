import CrouzeixFormalization.NumericalRangeTopology
import CrouzeixFormalization.SingularPair

/-!
# Existence of a top singular pair in finite dimension

On a nonzero finite-dimensional complex Euclidean space, every continuous
linear endomorphism attains its operator norm on the unit sphere.  Normalizing
the image of a maximizing vector gives the two-sided singular-vector
equations.  The final declaration specializes this construction to the matrix
operator bridge used throughout the Crouzeix formalization.
-/

noncomputable section

namespace CrouzeixFormalization

open scoped InnerProduct Matrix Matrix.Norms.L2Operator

/-- A continuous linear endomorphism of a nonzero finite-dimensional complex
Euclidean space attains its operator norm on a unit vector. -/
theorem exists_unitVector_norm_image_eq_opNorm {n : ℕ} (hn : 0 < n)
    (T : CVector n →L[ℂ] CVector n) :
    ∃ x : CVector n, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  let i : Fin n := ⟨0, hn⟩
  let e : CVector n := EuclideanSpace.single i 1
  have hsphere : (Metric.sphere (0 : CVector n) 1).Nonempty := by
    refine ⟨e, ?_⟩
    simp [e]
  obtain ⟨x, hxsphere, hmax⟩ :=
    (isCompact_sphere (0 : CVector n) 1).exists_isMaxOn hsphere
      T.continuous.norm.continuousOn
  have hx : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere] using hxsphere
  have hop_le : ‖T‖ ≤ ‖T x‖ := by
    apply T.opNorm_le_bound (norm_nonneg (T x))
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · let w : CVector n := ((‖v‖ : ℂ)⁻¹) • v
      have hw : ‖w‖ = 1 := by
        simp [w, norm_smul, hv]
      have hwmax : ‖T w‖ ≤ ‖T x‖ := by
        exact hmax (by simpa [Metric.mem_sphere] using hw)
      have hvw : ((‖v‖ : ℂ)) • w = v := by
        simp [w, smul_smul, hv]
      calc
        ‖T v‖ = ‖T (((‖v‖ : ℂ)) • w)‖ := by rw [hvw]
        _ = ‖((‖v‖ : ℂ)) • T w‖ := by rw [map_smul]
        _ = ‖v‖ * ‖T w‖ := by simp [norm_smul]
        _ ≤ ‖v‖ * ‖T x‖ :=
          mul_le_mul_of_nonneg_left hwmax (norm_nonneg v)
        _ = ‖T x‖ * ‖v‖ := mul_comm _ _
  refine ⟨x, hx, le_antisymm ?_ hop_le⟩
  simpa [hx] using T.le_opNorm x

/-- A norm-attaining vector for a nonzero endomorphism produces a top
two-sided singular pair. -/
theorem exists_topSingularPairData {n : ℕ} (hn : 0 < n)
    (T : CVector n →L[ℂ] CVector n) (hT : 0 < ‖T‖) :
    ∃ s : SingularPairData T, s.lam = ‖T‖ := by
  obtain ⟨x, hx, hxmax⟩ := exists_unitVector_norm_image_eq_opNorm hn T
  let y : CVector n := ((‖T‖ : ℂ)⁻¹) • T x
  have hT0 : ‖T‖ ≠ 0 := ne_of_gt hT
  have hy : ‖y‖ = 1 := by
    simp [y, norm_smul, hxmax, hT0]
  have hmap : T x = (‖T‖ : ℂ) • y := by
    simp [y, smul_smul, hT0]
  have hadj_norm : ‖T.adjoint‖ = ‖T‖ := by
    exact ContinuousLinearMap.adjoint.norm_map T
  have hadj_le : ‖T.adjoint y‖ ≤ ‖((‖T‖ : ℂ) • x)‖ := by
    calc
      ‖T.adjoint y‖ ≤ ‖T.adjoint‖ * ‖y‖ := T.adjoint.le_opNorm y
      _ = ‖T‖ := by rw [hadj_norm, hy, mul_one]
      _ = ‖((‖T‖ : ℂ) • x)‖ := by simp [norm_smul, hx]
  have hadj_inner : inner ℂ (T.adjoint y) x = (‖T‖ : ℂ) := by
    rw [T.adjoint_inner_left, hmap, inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hy, mul_one]
  have hadj_re :
      Complex.re (inner ℂ (T.adjoint y) ((‖T‖ : ℂ) • x)) =
        ‖((‖T‖ : ℂ) • x)‖ ^ 2 := by
    rw [inner_smul_right, hadj_inner]
    simp [norm_smul, hx, pow_two]
  have hadj : T.adjoint y = (‖T‖ : ℂ) • x :=
    eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) hadj_le hadj_re
  let s : SingularPairData T :=
    { x := x
      y := y
      lam := ‖T‖
      lam_pos := hT
      norm_x := hx
      norm_y := hy
      map_x := hmap
      adjoint_map_y := hadj }
  exact ⟨s, rfl⟩

/-- The top singular-pair data for a matrix operator, with singular value
exactly the matrix operator norm fixed in `MatrixFoundations`. -/
theorem exists_matrixOperator_topSingularPairData {n : ℕ} (hn : 0 < n)
    (F : CMatrix n) (hF : 0 < ‖F‖) :
    ∃ s : SingularPairData (matrixOperator F), s.lam = ‖F‖ := by
  have hTop : 0 < ‖matrixOperator F‖ := by simpa using hF
  obtain ⟨s, hs⟩ := exists_topSingularPairData hn (matrixOperator F) hTop
  exact ⟨s, by simpa using hs⟩

/-- A chosen top singular pair for a nonzero matrix. -/
noncomputable def matrixOperatorTopSingularPairData {n : ℕ} (hn : 0 < n)
    (F : CMatrix n) (hF : 0 < ‖F‖) :
    SingularPairData (matrixOperator F) :=
  (exists_matrixOperator_topSingularPairData hn F hF).choose

@[simp] theorem matrixOperatorTopSingularPairData_lam {n : ℕ} (hn : 0 < n)
    (F : CMatrix n) (hF : 0 < ‖F‖) :
    (matrixOperatorTopSingularPairData hn F hF).lam = ‖F‖ :=
  (exists_matrixOperator_topSingularPairData hn F hF).choose_spec

end CrouzeixFormalization
