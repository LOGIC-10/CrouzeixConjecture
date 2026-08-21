import CrouzeixFormalization.RationalSeriesBridge
import Mathlib.Topology.Order.Compact

/-!
# Holomorphic functional calculus on a spectral disk

This file gives a concrete, placeholder-free holomorphic calculus for a
finite complex matrix on any closed disk whose interior contains its
spectrum.  Evaluation is the norm-convergent Taylor series in the shifted
matrix.  Cauchy's coefficient estimate and Gelfand's formula then give an
explicit finite constant, depending only on the matrix and the disk, which
bounds every such evaluation by the scalar supremum on the closed disk.

The construction agrees exactly with the polynomial functional calculus.
Thus it supplies the a-priori, function-independent bound needed in the
finite-dimensional passage of the manuscript without invoking the Crouzeix
inequality itself.
-/

noncomputable section

namespace CrouzeixFormalization

open Filter Function Metric Set Polynomial
open scoped ENNReal Matrix Matrix.Norms.L2Operator Polynomial Topology

/-! ## Centering a matrix and a scalar function -/

/-- The matrix obtained by moving the scalar center `c` to the origin. -/
def centeredMatrix {n : ℕ} (A : CMatrix n) (c : ℂ) : CMatrix n :=
  A - algebraMap ℂ (CMatrix n) c

/-- Translation of a scalar function to coordinates centered at `c`. -/
def translateToOrigin (c : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  h (c + z)

/-- Taylor-series evaluation on a disk centered at `c`.

The convergence theorem below applies whenever the radius is strictly larger
than the spectral radius of `A - cI` and `h` is holomorphic in the disk and
continuous on its closure. -/
noncomputable def diskHolomorphicMatrixEval {n : ℕ}
    (A : CMatrix n) (c : ℂ) (h : ℂ → ℂ) : CMatrix n :=
  taylorMatrixEval (centeredMatrix A c) (translateToOrigin c h)

/-- The scalar power-norm majorant which is the uniform matrix-calculus
constant for the disk centered at `c` of radius `R`. -/
noncomputable def diskHolomorphicMatrixBound {n : ℕ}
    (A : CMatrix n) (c : ℂ) (R : ℝ) : ℝ :=
  matrixPowerNormSeries (centeredMatrix A c) R

/-- Supremum of the scalar norm on the closed disk.  Under the hypotheses used
below it is an attained maximum. -/
noncomputable def closedDiskNormSup (c : ℂ) (R : ℝ) (h : ℂ → ℂ) : ℝ :=
  sSup ((fun z : ℂ => ‖h z‖) '' closedBall c R)

@[simp]
theorem centeredMatrix_add_center {n : ℕ} (A : CMatrix n) (c : ℂ) :
    centeredMatrix A c + algebraMap ℂ (CMatrix n) c = A := by
  simp [centeredMatrix]

@[simp]
theorem centeredMatrix_zero {n : ℕ} (A : CMatrix n) :
    centeredMatrix A 0 = A := by
  simp [centeredMatrix]

@[simp]
theorem translateToOrigin_zero (h : ℂ → ℂ) :
    translateToOrigin 0 h = h := by
  funext z
  simp [translateToOrigin]

@[simp]
theorem diskHolomorphicMatrixEval_zero_center {n : ℕ}
    (A : CMatrix n) (h : ℂ → ℂ) :
    diskHolomorphicMatrixEval A 0 h = taylorMatrixEval A h := by
  simp [diskHolomorphicMatrixEval]

/-- Holomorphy and boundary continuity are preserved when the disk center is
translated to the origin. -/
theorem diffContOnCl_translateToOrigin {h : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hh : DiffContOnCl ℂ h (ball c R)) :
    DiffContOnCl ℂ (translateToOrigin c h) (ball 0 R) := by
  have hg : DiffContOnCl ℂ (fun z : ℂ => c + z) (ball 0 R) :=
    ((differentiable_const c).add differentiable_id).diffContOnCl
  have hmaps : MapsTo (fun z : ℂ => c + z) (ball 0 R) (ball c R) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    calc
      dist (c + z) c = dist (c + z) (c + 0) := by rw [add_zero]
      _ = dist z 0 := dist_add_left c z 0
      _ < R := hz
  simpa only [translateToOrigin, comp_apply] using hh.comp hg hmaps

/-! ## Spectrum containment -/

/-- Every spectral value is bounded in norm by the real spectral radius. -/
theorem norm_le_realSpectralRadius_of_mem_spectrum {n : ℕ}
    (hn : 0 < n) {A : CMatrix n} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ‖z‖ ≤ realSpectralRadius A := by
  have hfinite : spectralRadius ℂ A ≠ ∞ := spectralRadius_ne_top_matrix hn A
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ A :=
    le_iSup₂ (α := ℝ≥0∞) z hz
  have := ENNReal.toReal_mono hfinite hle
  simpa [realSpectralRadius] using this

/-- The strict shifted spectral-radius condition says precisely enough to
ensure that the open disk contains the whole spectrum of `A`. -/
theorem spectrum_subset_ball_of_shifted_spectralRadius_lt {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) (c : ℂ) {R : ℝ}
    (hspec : realSpectralRadius (centeredMatrix A c) < R) :
    spectrum ℂ A ⊆ ball c R := by
  intro z hz
  have hzsub : z - c ∈ spectrum ℂ (centeredMatrix A c) := by
    rw [centeredMatrix, ← spectrum.sub_singleton_eq A c]
    exact Set.sub_mem_sub hz (by simp)
  rw [mem_ball, Complex.dist_eq]
  exact (norm_le_realSpectralRadius_of_mem_spectrum hn hzsub).trans_lt hspec

/-! ## Compatibility with polynomial evaluation -/

/-- Translating a polynomial scalar function corresponds to composition with
`X + C c`. -/
theorem translateToOrigin_polynomial (c : ℂ) (p : ℂ[X]) :
    translateToOrigin c (fun z => p.eval z) =
      fun z => (p.comp (X + C c)).eval z := by
  funext z
  simp [translateToOrigin, Polynomial.eval_comp, add_comm]

/-- The disk holomorphic calculus extends the concrete polynomial calculus
exactly, for every choice of center. -/
@[simp]
theorem diskHolomorphicMatrixEval_polynomial {n : ℕ}
    (A : CMatrix n) (c : ℂ) (p : ℂ[X]) :
    diskHolomorphicMatrixEval A c (fun z => p.eval z) =
      polynomialEval A p := by
  rw [diskHolomorphicMatrixEval, translateToOrigin_polynomial,
    taylorMatrixEval_polynomial_eval]
  simp only [polynomialEval]
  rw [Polynomial.aeval_comp]
  simp [centeredMatrix]

/-! ## Compact scalar supremum and the uniform matrix bound -/

/-- A continuous scalar function attains its norm supremum on a nonempty
closed disk. -/
theorem closedDiskNormSup_attained {c : ℂ} {R : ℝ} {h : ℂ → ℂ}
    (hR : 0 ≤ R) (hh : DiffContOnCl ℂ h (ball c R)) :
    ∃ z ∈ closedBall c R,
      closedDiskNormSup c R h = ‖h z‖ ∧
        ∀ w ∈ closedBall c R, ‖h w‖ ≤ ‖h z‖ := by
  simpa [closedDiskNormSup] using
    ((isCompact_closedBall (x := c) (r := R)).exists_sSup_image_eq_and_ge
      (Metric.nonempty_closedBall.mpr hR) hh.continuousOn_ball.norm)

/-- Boundary version of the matrix-calculus estimate.  The constant on the
right depends on `A`, `c`, and `R`, but not on `h`. -/
theorem norm_diskHolomorphicMatrixEval_le_boundary_bound {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) (c : ℂ) {h : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R)
    (hspec : realSpectralRadius (centeredMatrix A c) < R)
    (hh : DiffContOnCl ℂ h (ball c R))
    (hC : ∀ z ∈ sphere c R, ‖h z‖ ≤ C) :
    ‖diskHolomorphicMatrixEval A c h‖ ≤
      C * diskHolomorphicMatrixBound A c R := by
  apply norm_taylorMatrixEval_le_powerNormSeries
    hn (centeredMatrix A c) hR hspec (diffContOnCl_translateToOrigin hh)
  intro z hz
  apply hC (c + z)
  rw [mem_sphere] at hz ⊢
  calc
    dist (c + z) c = dist (c + z) (c + 0) := by rw [add_zero]
    _ = dist z 0 := dist_add_left c z 0
    _ = R := hz

/-- The a-priori bound by the actual scalar maximum on the closed disk. -/
theorem norm_diskHolomorphicMatrixEval_le_closedDiskNormSup {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) (c : ℂ) {h : ℂ → ℂ} {R : ℝ}
    (hR : 0 < R)
    (hspec : realSpectralRadius (centeredMatrix A c) < R)
    (hh : DiffContOnCl ℂ h (ball c R)) :
    ‖diskHolomorphicMatrixEval A c h‖ ≤
      closedDiskNormSup c R h * diskHolomorphicMatrixBound A c R := by
  obtain ⟨z, hz, hsup, hmax⟩ :=
    closedDiskNormSup_attained hR.le hh
  apply norm_diskHolomorphicMatrixEval_le_boundary_bound
    hn A c hR hspec hh
  intro w hw
  rw [hsup]
  exact hmax w (sphere_subset_closedBall hw)

/-- The disk-calculus constant is nonnegative. -/
theorem diskHolomorphicMatrixBound_nonneg {n : ℕ}
    (A : CMatrix n) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ diskHolomorphicMatrixBound A c R :=
  matrixPowerNormSeries_nonneg (centeredMatrix A c) hR

/-- The series defining the uniform constant is genuinely summable under the
spectral-disk hypothesis. -/
theorem summable_shifted_powerNorm_div {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) (c : ℂ) {R : ℝ}
    (hR : 0 < R)
    (hspec : realSpectralRadius (centeredMatrix A c) < R) :
    Summable (fun k : ℕ => ‖(centeredMatrix A c) ^ k‖ / R ^ k) :=
  summable_norm_pow_div_of_spectralRadius_lt
    hn (centeredMatrix A c) hR hspec

/-- Uniform-bound formulation: for a fixed matrix and spectral disk, one
finite nonnegative constant works simultaneously for every holomorphic scalar
function continuous on the closed disk. -/
theorem exists_uniform_diskHolomorphicMatrix_bound {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) (c : ℂ) {R : ℝ}
    (hR : 0 < R)
    (hspec : realSpectralRadius (centeredMatrix A c) < R) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (h : ℂ → ℂ), DiffContOnCl ℂ h (ball c R) →
        ‖diskHolomorphicMatrixEval A c h‖ ≤
          M * closedDiskNormSup c R h := by
  refine ⟨diskHolomorphicMatrixBound A c R,
    diskHolomorphicMatrixBound_nonneg A c hR.le, ?_⟩
  intro h hh
  rw [mul_comm]
  exact norm_diskHolomorphicMatrixEval_le_closedDiskNormSup
    hn A c hR hspec hh

/-! ## Agreement with the reduced-denominator rational calculus -/

/-- At the origin-centered disk, the holomorphic evaluation of a rational
scalar function is exactly the reduced-denominator matrix evaluation whenever
the closed disk avoids its poles and the denominator is known to be invertible
through the numerical-range condition. -/
theorem diskHolomorphicMatrixEval_rationalScalarEval_eq_rationalEval
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) {R : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hden : DenominatorNonzeroOnClosedDisk r R) :
    diskHolomorphicMatrixEval A 0
        (fun z => RatFunc.eval (RingHom.id ℂ) z r) =
      rationalEval A r := by
  simpa using taylorMatrixEval_rationalScalarEval_eq_rationalEval
    hn A r hr hR hspec hden

end CrouzeixFormalization
