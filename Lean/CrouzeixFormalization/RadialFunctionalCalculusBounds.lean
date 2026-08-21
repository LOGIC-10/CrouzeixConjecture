import CrouzeixFormalization.JordanCauchyBridge
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Algebra and a uniform coarse bound for radial contour calculus

This file supplies the only functional-calculus estimate needed for the
boundedness of the beta sequence in the Luo recurrence.  It deliberately
does **not** use any Crouzeix estimate.  The constant is simply the integral
of the norm of the fixed analytic half of the boundary kernel.

Multiplicativity is proved by passing the elementary diagonal identity
through the same simple-spectrum approximation used in
`JordanCauchyBridge`.  Thus the proof remains independent of every endpoint
theorem in the pinned comparison development.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace CrouzeixFormalization

/-! ## The fixed-contour constant -/

/-- The coarse calculus constant attached to one fixed radial contour and
matrix.  It is finite by construction and nonnegative. -/
def radialCalculusConstant {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega) (A : CMatrix n) : ℝ :=
  ∫ x : CrouzeixConjecture.ContourParameter,
    ‖CrouzeixConjecture.parametricBoundaryFirstPart
      (G.parametricBoundary R c) A x‖
      ∂CrouzeixConjecture.contourParameterMeasure

theorem radialCalculusConstant_nonneg {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega) (A : CMatrix n) :
    0 ≤ radialCalculusConstant R c G A := by
  exact integral_nonneg fun _ ↦ norm_nonneg _

/-- A fixed radial contour gives a uniform, completely elementary norm
bound.  No spectral-set estimate enters this statement. -/
theorem norm_radialHolomorphicMatrixEval_le
    {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega)
    (h : ℂ → ℂ) (hh : ContinuousOn h (closure Omega))
    (M : ℝ)
    (hbound : ∀ x : CrouzeixConjecture.ContourParameter,
      ‖h ((G.parametricBoundary R c).point x)‖ ≤ M) :
    ‖radialHolomorphicMatrixEval R c G h A‖ ≤
      M * radialCalculusConstant R c G A := by
  let Gamma := G.parametricBoundary R c
  let first : CrouzeixConjecture.ContourParameter → CMatrix n :=
    CrouzeixConjecture.parametricBoundaryFirstPart Gamma A
  have hfirst : Integrable first
      CrouzeixConjecture.contourParameterMeasure := by
    exact CrouzeixConjecture.integrable_parametricBoundaryFirstPart
      Gamma A (by
        simpa [numericalRange_eq_radialNumericalRange] using hWA)
  have hweighted : Integrable
      (fun x : CrouzeixConjecture.ContourParameter ↦
        h (Gamma.point x) • first x)
      CrouzeixConjecture.contourParameterMeasure := by
    have hpointClosure : ∀ x : CrouzeixConjecture.ContourParameter,
        Gamma.point x ∈ closure Omega := by
      intro x
      exact frontier_subset_closure (Gamma.supported x).boundary_point
    have hscalarContinuous : Continuous
        (fun x : CrouzeixConjecture.ContourParameter ↦ h (Gamma.point x)) :=
      hh.comp_continuous Gamma.point.continuous hpointClosure
    exact hfirst.bdd_smul M hscalarContinuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  have hfirstNorm : Integrable (fun x ↦ ‖first x‖)
      CrouzeixConjecture.contourParameterMeasure := hfirst.norm
  have hmajorant : Integrable (fun x ↦ M * ‖first x‖)
      CrouzeixConjecture.contourParameterMeasure := hfirstNorm.const_mul M
  have hpointwise : ∀ᵐ x ∂CrouzeixConjecture.contourParameterMeasure,
      ‖h (Gamma.point x) • first x‖ ≤ M * ‖first x‖ := by
    filter_upwards [] with x
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  calc
    ‖radialHolomorphicMatrixEval R c G h A‖ =
        ‖∫ x, h (Gamma.point x) • first x
          ∂CrouzeixConjecture.contourParameterMeasure‖ := rfl
    _ ≤ ∫ x, ‖h (Gamma.point x) • first x‖
          ∂CrouzeixConjecture.contourParameterMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * ‖first x‖
          ∂CrouzeixConjecture.contourParameterMeasure :=
      integral_mono_ae hweighted.norm hmajorant hpointwise
    _ = M * radialCalculusConstant R c G A := by
      rw [integral_const_mul]
      rfl

/-! ## Algebra of the contour evaluation -/

/-- Simple diagonal evaluation preserves pointwise multiplication.  This is
proved locally so this module does not import the comparison development's
outer-limit or endpoint files. -/
theorem diagonalHolomorphicMatrixEval_mul {n : ℕ}
    {B : CMatrix n} (hB : CrouzeixConjecture.SimpleDiagonalization B)
    (f g : ℂ → ℂ) :
    diagonalHolomorphicMatrixEval hB (fun z ↦ f z * g z) =
      diagonalHolomorphicMatrixEval hB f *
        diagonalHolomorphicMatrixEval hB g := by
  unfold diagonalHolomorphicMatrixEval
  unfold CrouzeixConjecture.SimpleDiagonalization.functionEval
  rw [← map_mul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Matrix.mul_apply, Matrix.diagonal]
  · simp [Matrix.mul_apply, Matrix.diagonal, hij]

/-- The fixed-contour matrix calculus preserves products of functions
holomorphic on one common convex neighborhood. -/
theorem radialHolomorphicMatrixEval_mul
    {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega V : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (hVopen : IsOpen V) (hVconvex : Convex ℝ V)
    (hclosure : closure Omega ⊆ V)
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega) :
    radialHolomorphicMatrixEval R c G (fun z ↦ f z * g z) A =
      radialHolomorphicMatrixEval R c G f A *
        radialHolomorphicMatrixEval R c G g A := by
  have hfLimit := G.tendsto_simpleSpectrumHolomorphicEval
    R c hVopen hVconvex hclosure hf A
      (by simpa [numericalRange_eq_radialNumericalRange] using hWA)
  have hgLimit := G.tendsto_simpleSpectrumHolomorphicEval
    R c hVopen hVconvex hclosure hg A
      (by simpa [numericalRange_eq_radialNumericalRange] using hWA)
  have hmulLimit := G.tendsto_simpleSpectrumHolomorphicEval
    R c hVopen hVconvex hclosure (hf.mul hg) A
      (by simpa [numericalRange_eq_radialNumericalRange] using hWA)
  have hpointwise :
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A (f * g) =
        fun k ↦
          CrouzeixConjecture.simpleSpectrumHolomorphicEval A f k *
            CrouzeixConjecture.simpleSpectrumHolomorphicEval A g k := by
    funext k
    simpa only [Pi.mul_apply] using diagonalHolomorphicMatrixEval_mul
      (CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
        (CrouzeixConjecture.simpleSpectrumApproximation A k)
        (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k))
      f g
  rw [hpointwise] at hmulLimit
  exact tendsto_nhds_unique hmulLimit (hfLimit.mul hgLimit)

/-- The fixed-contour calculus sends the constant one function to the
identity matrix. -/
@[simp] theorem radialHolomorphicMatrixEval_one
    {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega) :
    radialHolomorphicMatrixEval R c G (fun _ ↦ 1) A = 1 := by
  simpa using radialHolomorphicMatrixEval_polynomial R c G A hWA
    (1 : Polynomial ℂ)

/-- The fixed-contour calculus preserves every natural power. -/
theorem radialHolomorphicMatrixEval_pow
    {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega V : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (hVopen : IsOpen V) (hVconvex : Convex ℝ V)
    (hclosure : closure Omega ⊆ V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega) (m : ℕ) :
    radialHolomorphicMatrixEval R c G (fun z ↦ f z ^ m) A =
      radialHolomorphicMatrixEval R c G f A ^ m := by
  induction m with
  | zero => simpa using radialHolomorphicMatrixEval_one R c G A hWA
  | succ m ih =>
      calc
        radialHolomorphicMatrixEval R c G (fun z ↦ f z ^ (m + 1)) A =
            radialHolomorphicMatrixEval R c G
              (fun z ↦ f z ^ m * f z) A := by
                apply congrArg (fun h : ℂ → ℂ ↦
                  radialHolomorphicMatrixEval R c G h A)
                funext z
                rw [pow_succ]
        _ = radialHolomorphicMatrixEval R c G (fun z ↦ f z ^ m) A *
              radialHolomorphicMatrixEval R c G f A :=
          radialHolomorphicMatrixEval_mul R c G hVopen hVconvex
            hclosure (hf.pow m) hf A hWA
        _ = radialHolomorphicMatrixEval R c G f A ^ (m + 1) := by
          rw [ih, pow_succ]

/-- Matrix multiplication is transported exactly to composition of the
associated Euclidean continuous linear maps. -/
theorem matrixOperator_mul {n : ℕ} (A B : CMatrix n) :
    matrixOperator (A * B) =
      (matrixOperator A).comp (matrixOperator B) := by
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (A * B) =
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A *
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) B
  exact map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A B

@[simp] theorem matrixOperator_pow {n : ℕ} (A : CMatrix n) (m : ℕ) :
    matrixOperator (A ^ m) = (matrixOperator A) ^ m := by
  exact map_pow (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A m

/-- Two holomorphic functions of the same finite matrix commute. -/
theorem radialHolomorphicMatrixEval_comm
    {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega V : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (hVopen : IsOpen V) (hVconvex : Convex ℝ V)
    (hclosure : closure Omega ⊆ V)
    {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) (hg : DifferentiableOn ℂ g V)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega) :
    radialHolomorphicMatrixEval R c G f A *
        radialHolomorphicMatrixEval R c G g A =
      radialHolomorphicMatrixEval R c G g A *
        radialHolomorphicMatrixEval R c G f A := by
  rw [← radialHolomorphicMatrixEval_mul R c G hVopen hVconvex
    hclosure hf hg A hWA]
  rw [← radialHolomorphicMatrixEval_mul R c G hVopen hVconvex
    hclosure hg hf A hWA]
  congr 1
  funext z
  exact mul_comm _ _

/-! ## The uniform products needed by the recurrence -/

/-- If `f` is contractive on the fixed contour and every companion `g m` is
bounded there by three, then the products `f(A)^m g_m(A)` have one bound,
independent of `m`.  This is precisely the coarse functional-calculus input
used to bound the beta sequence; it is obtained from the fixed contour and
does not invoke any spectral-set estimate. -/
theorem norm_comp_pow_radialHolomorphicMatrixEval_le_three
    {n : ℕ} [NeZero n]
    (R : CrouzeixConjecture.PositivePeriodicRadialData) (c : ℂ)
    {Omega V : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (hVopen : IsOpen V) (hVconvex : Convex ℝ V)
    (hclosure : closure Omega ⊆ V)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega)
    (f : ℂ → ℂ) (g : ℕ → ℂ → ℂ)
    (hf : DifferentiableOn ℂ f V)
    (hg : ∀ m : ℕ, DifferentiableOn ℂ (g m) V)
    (hfBoundary : ∀ x : CrouzeixConjecture.ContourParameter,
      ‖f ((G.parametricBoundary R c).point x)‖ ≤ 1)
    (hgBoundary : ∀ (m : ℕ) (x : CrouzeixConjecture.ContourParameter),
      ‖g m ((G.parametricBoundary R c).point x)‖ ≤ 3)
    (m : ℕ) :
    ‖((matrixOperator (radialHolomorphicMatrixEval R c G f A)) ^ m).comp
        (matrixOperator (radialHolomorphicMatrixEval R c G (g m) A))‖ ≤
      3 * radialCalculusConstant R c G A := by
  let h : ℂ → ℂ := fun z ↦ f z ^ m * g m z
  have hh : DifferentiableOn ℂ h V := (hf.pow m).mul (hg m)
  have hhContinuous : ContinuousOn h (closure Omega) :=
    hh.continuousOn.mono hclosure
  have hhBoundary : ∀ x : CrouzeixConjecture.ContourParameter,
      ‖h ((G.parametricBoundary R c).point x)‖ ≤ 3 := by
    intro x
    rw [show h ((G.parametricBoundary R c).point x) =
      f ((G.parametricBoundary R c).point x) ^ m *
        g m ((G.parametricBoundary R c).point x) from rfl,
      norm_mul, norm_pow]
    calc
      ‖f ((G.parametricBoundary R c).point x)‖ ^ m *
          ‖g m ((G.parametricBoundary R c).point x)‖ ≤
          1 ^ m * 3 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hfBoundary x) m)
          (hgBoundary m x) (norm_nonneg _) (by positivity)
      _ = 3 := by simp
  have heval : radialHolomorphicMatrixEval R c G h A =
      radialHolomorphicMatrixEval R c G f A ^ m *
        radialHolomorphicMatrixEval R c G (g m) A := by
    calc
      radialHolomorphicMatrixEval R c G h A =
          radialHolomorphicMatrixEval R c G (fun z ↦ f z ^ m) A *
            radialHolomorphicMatrixEval R c G (g m) A := by
        simpa only [h] using
          (radialHolomorphicMatrixEval_mul R c G hVopen hVconvex hclosure
            (f := fun z ↦ f z ^ m) (g := g m) (hf.pow m) (hg m) A hWA)
      _ = radialHolomorphicMatrixEval R c G f A ^ m *
            radialHolomorphicMatrixEval R c G (g m) A := by
        rw [radialHolomorphicMatrixEval_pow R c G hVopen hVconvex hclosure
          hf A hWA m]
  calc
    ‖((matrixOperator (radialHolomorphicMatrixEval R c G f A)) ^ m).comp
        (matrixOperator (radialHolomorphicMatrixEval R c G (g m) A))‖ =
        ‖matrixOperator
          (radialHolomorphicMatrixEval R c G f A ^ m *
            radialHolomorphicMatrixEval R c G (g m) A)‖ := by
      rw [matrixOperator_mul, matrixOperator_pow]
    _ = ‖radialHolomorphicMatrixEval R c G f A ^ m *
          radialHolomorphicMatrixEval R c G (g m) A‖ :=
      norm_matrixOperator _
    _ = ‖radialHolomorphicMatrixEval R c G h A‖ := by rw [heval]
    _ ≤ 3 * radialCalculusConstant R c G A :=
      norm_radialHolomorphicMatrixEval_le R c G A hWA h hhContinuous 3
        hhBoundary

end CrouzeixFormalization
