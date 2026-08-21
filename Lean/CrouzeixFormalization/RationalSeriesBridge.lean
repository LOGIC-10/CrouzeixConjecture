import CrouzeixFormalization.SchurFunctionalCalculus
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Spectral-radius and rational-series bridges

This file strengthens the finite-matrix Taylor calculus in
`SchurFunctionalCalculus`.  Convergence is controlled by the spectral radius
rather than by the generally larger operator norm.  It also records the
algebraic uniqueness step which identifies an analytic series evaluation with
the reduced-denominator rational evaluation.
-/

noncomputable section

namespace CrouzeixFormalization

open Filter Function Metric Set Polynomial
open scoped ENNReal Matrix Matrix.Norms.L2Operator Polynomial Topology

/-- The real spectral radius of a finite complex matrix. -/
noncomputable def realSpectralRadius {n : ℕ} (A : CMatrix n) : ℝ :=
  (spectralRadius ℂ A).toReal

/-- An eventual geometric bound on the powers of a matrix, with ratio
strictly below `R`.  Eventual bounds are exactly what is required by the root
test and avoid an irrelevant constant accounting for finitely many powers. -/
def MatrixPowerGrowthBelow {n : ℕ} (A : CMatrix n) (R : ℝ) : Prop :=
  ∃ q : ℝ, 0 < q ∧ q < R ∧ ∀ᶠ k : ℕ in atTop, ‖A ^ k‖ ≤ q ^ k

/-- The spectral radius is finite for every finite matrix. -/
theorem spectralRadius_ne_top_matrix {n : ℕ} (hn : 0 < n) (A : CMatrix n) :
    spectralRadius ℂ A ≠ ∞ := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) A)

/-- Gelfand's formula, expressed as a real-valued convergence statement. -/
theorem gelfand_formula_real {n : ℕ} (hn : 0 < n) (A : CMatrix n) :
    Tendsto (fun k : ℕ => ‖A ^ k‖ ^ (1 / k : ℝ)) atTop
      (𝓝 (realSpectralRadius A)) := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have h := (ENNReal.tendsto_toReal (spectralRadius_ne_top_matrix hn A)).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  apply h.congr'
  filter_upwards with k
  rw [Function.comp_apply, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- A positive `k`-th-root bound implies the corresponding power bound. -/
private theorem norm_pow_le_of_rpow_one_div_le {x q : ℝ} {k : ℕ}
    (hx : 0 ≤ x) (_hq : 0 ≤ q) (hk : k ≠ 0)
    (hroot : x ^ (1 / k : ℝ) ≤ q) : x ≤ q ^ k := by
  calc
    x = (x ^ (1 / k : ℝ)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
        one_div_mul_cancel (mod_cast hk : (k : ℝ) ≠ 0), Real.rpow_one]
    _ ≤ q ^ k := by gcongr

/-- Gelfand's formula supplies an eventual geometric power bound for every
radius strictly larger than the spectral radius. -/
theorem matrixPowerGrowthBelow_of_spectralRadius_lt {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) {R : ℝ} (hR : 0 < R)
    (hspec : realSpectralRadius A < R) : MatrixPowerGrowthBelow A R := by
  let q : ℝ := (realSpectralRadius A + R) / 2
  have hsr_nonneg : 0 ≤ realSpectralRadius A := by
    exact ENNReal.toReal_nonneg
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hsrq : realSpectralRadius A < q := by dsimp [q]; linarith
  have hqR : q < R := by dsimp [q]; linarith
  refine ⟨q, hq_pos, hqR, ?_⟩
  filter_upwards [
      (gelfand_formula_real hn A).eventually_lt_const hsrq,
      eventually_atTop.2 ⟨1, fun k hk => (Nat.ne_of_gt hk)⟩] with k hkroot hk
  exact norm_pow_le_of_rpow_one_div_le (norm_nonneg _) hq_pos.le hk hkroot.le

/-! ## Spectral-radius control of the Taylor matrix series -/

/-- The scalar power-norm majorant associated with a matrix and a circle. -/
noncomputable def matrixPowerNormSeries {n : ℕ} (A : CMatrix n) (R : ℝ) : ℝ :=
  ∑' k : ℕ, ‖A ^ k‖ / R ^ k

/-- An eventual geometric power bound makes the power-norm majorant
summable. -/
theorem summable_norm_pow_div_of_powerGrowth {n : ℕ} (A : CMatrix n)
    {R : ℝ} (hR : 0 < R) (hgrowth : MatrixPowerGrowthBelow A R) :
    Summable (fun k : ℕ => ‖A ^ k‖ / R ^ k) := by
  obtain ⟨q, hq, hqR, hpow⟩ := hgrowth
  have hratio0 : 0 ≤ q / R := div_nonneg hq.le hR.le
  have hratio1 : q / R < 1 := (div_lt_one hR).2 hqR
  have hgeom : Summable (fun k : ℕ => (q / R) ^ k) :=
    summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_nonneg hratio0]
      exact hratio1)
  apply hgeom.of_norm_bounded_eventually_nat
  filter_upwards [hpow] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg hR.le _))]
  calc
    ‖A ^ k‖ / R ^ k ≤ q ^ k / R ^ k :=
      div_le_div_of_nonneg_right hk (pow_nonneg hR.le k)
    _ = (q / R) ^ k := by rw [div_pow]

/-- In particular Gelfand's formula proves summability as soon as the circle
strictly contains the spectrum. -/
theorem summable_norm_pow_div_of_spectralRadius_lt {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) {R : ℝ} (hR : 0 < R)
    (hspec : realSpectralRadius A < R) :
    Summable (fun k : ℕ => ‖A ^ k‖ / R ^ k) :=
  summable_norm_pow_div_of_powerGrowth A hR
    (matrixPowerGrowthBelow_of_spectralRadius_lt hn A hR hspec)

/-- The power-norm majorant is nonnegative. -/
theorem matrixPowerNormSeries_nonneg {n : ℕ} (A : CMatrix n)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ matrixPowerNormSeries A R := by
  exact tsum_nonneg fun k => div_nonneg (norm_nonneg _) (pow_nonneg hR k)

/-- A sharper term bound which retains the actual norm of `A ^ k` rather
than replacing it by `‖A‖ ^ k`. -/
theorem norm_coefficientMatrixTerm_le_norm_pow {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (c : ℕ → ℂ) (k : ℕ) :
    ‖coefficientMatrixTerm A c k‖ ≤ ‖c k‖ * ‖A ^ k‖ := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [coefficientMatrixTerm]
  calc
    ‖(algebraMap ℂ (CMatrix n)) (c k) * A ^ k‖ ≤
        ‖(algebraMap ℂ (CMatrix n)) (c k)‖ * ‖A ^ k‖ := norm_mul_le _ _
    _ = ‖c k‖ * ‖A ^ k‖ := by simp

/-- Cauchy's estimate plus the power-norm majorant proves norm summability
under the spectral-radius hypothesis. -/
theorem summable_norm_coefficientMatrixTerm_taylor_of_spectralRadius_lt
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    Summable (fun k => ‖coefficientMatrixTerm A (taylorCoefficient f) k‖) := by
  have hpow := summable_norm_pow_div_of_spectralRadius_lt hn A hR hspec
  have hmajor : Summable (fun k : ℕ => C * (‖A ^ k‖ / R ^ k)) := hpow.mul_left C
  apply Summable.of_nonneg_of_le (fun k => norm_nonneg _) _ hmajor
  intro k
  calc
    ‖coefficientMatrixTerm A (taylorCoefficient f) k‖ ≤
        ‖taylorCoefficient f k‖ * ‖A ^ k‖ :=
      norm_coefficientMatrixTerm_le_norm_pow hn A _ k
    _ ≤ (C / R ^ k) * ‖A ^ k‖ :=
      mul_le_mul_of_nonneg_right (norm_taylorCoefficient_le hR hf hC k)
        (norm_nonneg _)
    _ = C * (‖A ^ k‖ / R ^ k) := by ring

/-- The matrix-valued Taylor series itself is therefore summable under the
same sharp spectral-radius condition. -/
theorem summable_coefficientMatrixTerm_taylor_of_spectralRadius_lt
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    Summable (fun k => coefficientMatrixTerm A (taylorCoefficient f) k) :=
  (summable_norm_coefficientMatrixTerm_taylor_of_spectralRadius_lt
    hn A hR hspec hf hC).of_norm

/-- Quantitative Taylor evaluation bound with the exact power-norm
majorant.  This is finite whenever the radius dominates the spectral radius. -/
theorem norm_taylorMatrixEval_le_powerNormSeries {n : ℕ}
    (hn : 0 < n) (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    ‖taylorMatrixEval A f‖ ≤ C * matrixPowerNormSeries A R := by
  have hnorm :=
    summable_norm_coefficientMatrixTerm_taylor_of_spectralRadius_lt
      hn A hR hspec hf hC
  have hpow := summable_norm_pow_div_of_spectralRadius_lt hn A hR hspec
  have hmajor : Summable (fun k : ℕ => C * (‖A ^ k‖ / R ^ k)) := hpow.mul_left C
  rw [taylorMatrixEval, coefficientMatrixEval, matrixPowerNormSeries]
  calc
    ‖∑' k, coefficientMatrixTerm A (taylorCoefficient f) k‖ ≤
        ∑' k, ‖coefficientMatrixTerm A (taylorCoefficient f) k‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, C * (‖A ^ k‖ / R ^ k) :=
      hnorm.tsum_le_tsum (fun k => by
        calc
          ‖coefficientMatrixTerm A (taylorCoefficient f) k‖ ≤
              ‖taylorCoefficient f k‖ * ‖A ^ k‖ :=
            norm_coefficientMatrixTerm_le_norm_pow hn A _ k
          _ ≤ (C / R ^ k) * ‖A ^ k‖ :=
            mul_le_mul_of_nonneg_right (norm_taylorCoefficient_le hR hf hC k)
              (norm_nonneg _)
          _ = C * (‖A ^ k‖ / R ^ k) := by ring) hmajor
    _ = C * ∑' k : ℕ, ‖A ^ k‖ / R ^ k := by rw [tsum_mul_left]

/-! ## Multiplication by a polynomial inside the series calculus -/

/-- Cauchy convolution of a scalar coefficient sequence with a polynomial. -/
def coefficientPolynomialConvolution (c : ℕ → ℂ) (q : ℂ[X]) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), c k * q.coeff (m - k)

/-- Polynomial coefficient series are absolutely summable after matrix
evaluation, since they have finite support. -/
theorem summable_norm_coefficientMatrixTerm_coeff {n : ℕ}
    (A : CMatrix n) (q : ℂ[X]) :
    Summable (fun k => ‖coefficientMatrixTerm A q.coeff k‖) := by
  apply summable_of_ne_finset_zero (s := q.support)
  intro k hk
  simp [coefficientMatrixTerm, Polynomial.notMem_support_iff.mp hk]

/-- The coefficient-series calculus respects right multiplication by a
polynomial whenever the first series is absolutely summable. -/
theorem coefficientMatrixEval_mul_polynomialEval {n : ℕ}
    (A : CMatrix n) (c : ℕ → ℂ) (q : ℂ[X])
    (hc : Summable (fun k => ‖coefficientMatrixTerm A c k‖)) :
    coefficientMatrixEval A c * polynomialEval A q =
      coefficientMatrixEval A (coefficientPolynomialConvolution c q) := by
  have hq := summable_norm_coefficientMatrixTerm_coeff A q
  rw [← coefficientMatrixEval_coeff_eq_polynomialEval A q]
  rw [coefficientMatrixEval, coefficientMatrixEval, coefficientMatrixEval]
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hc hq]
  apply tsum_congr
  intro m
  simp only [coefficientPolynomialConvolution, coefficientMatrixTerm,
    map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hcomm : A ^ k * algebraMap ℂ (CMatrix n) (q.coeff (m - k)) =
      algebraMap ℂ (CMatrix n) (q.coeff (m - k)) * A ^ k :=
    (Algebra.commutes (q.coeff (m - k)) (A ^ k)).symm
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A ^ k), hcomm,
    Matrix.mul_assoc, ← Matrix.mul_assoc
      (algebraMap ℂ (CMatrix n) (c k))
      (algebraMap ℂ (CMatrix n) (q.coeff (m - k))),
    ← map_mul, ← pow_add, Nat.add_sub_of_le hkm]

/-- Recovering an iterated derivative from its normalized Taylor
coefficient. -/
theorem factorial_mul_taylorCoefficient (f : ℂ → ℂ) (k : ℕ) :
    (k.factorial : ℂ) * taylorCoefficient f k = iteratedDeriv k f 0 := by
  rw [taylorCoefficient]
  field_simp [Nat.factorial_ne_zero]

/-- Taylor coefficients obey the Cauchy product formula when the second
factor is a polynomial. -/
theorem taylorCoefficient_mul_polynomial {f : ℂ → ℂ} (q : ℂ[X])
    (hf : AnalyticAt ℂ f 0) (m : ℕ) :
    taylorCoefficient (fun z => f z * q.eval z) m =
      coefficientPolynomialConvolution (taylorCoefficient f) q m := by
  rw [taylorCoefficient,
    iteratedDeriv_fun_mul (n := m) hf.contDiffAt
      (q.differentiable.analyticAt 0).contDiffAt]
  rw [coefficientPolynomialConvolution]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [← factorial_mul_taylorCoefficient f k]
  rw [← factorial_mul_taylorCoefficient (fun z => q.eval z) (m - k)]
  rw [taylorCoefficient_polynomial_eval]
  have hfac := Nat.choose_mul_factorial_mul_factorial hkm
  have hfacC : (m.choose k : ℂ) * (k.factorial : ℂ) *
      ((m - k).factorial : ℂ) = (m.factorial : ℂ) := by
    exact_mod_cast hfac
  calc
    (m.factorial : ℂ)⁻¹ *
        ((m.choose k : ℂ) * ((k.factorial : ℂ) * taylorCoefficient f k) *
          (((m - k).factorial : ℂ) * q.coeff (m - k))) =
        ((m.factorial : ℂ)⁻¹ *
          ((m.choose k : ℂ) * (k.factorial : ℂ) *
            (m - k).factorial)) *
          (taylorCoefficient f k * q.coeff (m - k)) := by ring
    _ = taylorCoefficient f k * q.coeff (m - k) := by
      rw [hfacC]
      field_simp [Nat.factorial_ne_zero]

/-- Hence Taylor matrix evaluation commutes with right multiplication by a
polynomial, under the single absolute-summability obligation needed by the
Cauchy product theorem. -/
theorem taylorMatrixEval_mul_polynomialEval {n : ℕ}
    (A : CMatrix n) {f : ℂ → ℂ} (q : ℂ[X])
    (hf : AnalyticAt ℂ f 0)
    (hsum : Summable
      (fun k => ‖coefficientMatrixTerm A (taylorCoefficient f) k‖)) :
    taylorMatrixEval A f * polynomialEval A q =
      taylorMatrixEval A (fun z => f z * q.eval z) := by
  rw [taylorMatrixEval, taylorMatrixEval]
  rw [coefficientMatrixEval_mul_polynomialEval A _ q hsum]
  congr 1
  funext m
  exact (taylorCoefficient_mul_polynomial q hf m).symm

/-! ## Identification with reduced-denominator rational evaluation -/

/-- The reduced denominator has no zero on the closed disk on which the
rational function is to be expanded. -/
def DenominatorNonzeroOnClosedDisk (r : RatFunc ℂ) (R : ℝ) : Prop :=
  ∀ z ∈ closedBall (0 : ℂ) R, r.denom.eval z ≠ 0

/-- A reduced rational quotient with denominator nonzero on the closed disk
is differentiable on the open disk and continuous on its closure. -/
theorem rationalScalarEval_diffContOnCl (r : RatFunc ℂ) {R : ℝ}
    (hR : 0 < R) (hden : DenominatorNonzeroOnClosedDisk r R) :
    DiffContOnCl ℂ (fun z => RatFunc.eval (RingHom.id ℂ) z r) (ball 0 R) := by
  have hnum : DiffContOnCl ℂ (fun z : ℂ => r.num.eval z) (ball 0 R) :=
    r.num.differentiable.diffContOnCl
  have hdenDC : DiffContOnCl ℂ (fun z : ℂ => r.denom.eval z) (ball 0 R) :=
    r.denom.differentiable.diffContOnCl
  have hdenClosure : ∀ z ∈ closure (ball (0 : ℂ) R), r.denom.eval z ≠ 0 := by
    intro z hz
    apply hden z
    rwa [closure_ball 0 (ne_of_gt hR)] at hz
  have hinv := hdenDC.inv hdenClosure
  simpa [RatFunc.eval, div_eq_mul_inv, smul_eq_mul] using hnum.smul hinv

/-- Taylor coefficients only depend on the germ of a function at the
origin. -/
theorem taylorCoefficient_congr_of_eventuallyEq {f g : ℂ → ℂ}
    (hfg : f =ᶠ[𝓝 0] g) (k : ℕ) :
    taylorCoefficient f k = taylorCoefficient g k := by
  rw [taylorCoefficient, taylorCoefficient, hfg.iteratedDeriv_eq k]

/-- On a disk avoiding the reduced denominator zeros, multiplication by the
denominator recovers the reduced numerator as a germ at the origin. -/
theorem rationalScalarEval_mul_denom_eventuallyEq (r : RatFunc ℂ) {R : ℝ}
    (hR : 0 < R) (hden : DenominatorNonzeroOnClosedDisk r R) :
    (fun z => RatFunc.eval (RingHom.id ℂ) z r * r.denom.eval z) =ᶠ[𝓝 0]
      (fun z => r.num.eval z) := by
  filter_upwards [ball_mem_nhds (0 : ℂ) hR] with z hz
  have hzclosed : z ∈ closedBall (0 : ℂ) R :=
    Metric.ball_subset_closedBall hz
  have hne := hden z hzclosed
  simp [RatFunc.eval, hne]

/-- **Rational-series bridge.**  If a disk centered at the Taylor expansion
point contains the spectrum and avoids all reduced denominator zeros, then
the norm-convergent Taylor matrix series of the scalar rational quotient is
exactly the reduced-denominator matrix evaluation `rationalEval`.

The additional `polesOffNumericalRange` hypothesis is precisely the existing
condition that makes the reduced denominator invertible at `A`; it is used
only for the final uniqueness step. -/
theorem taylorMatrixEval_rationalScalarEval_eq_rationalEval
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) {R : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hden : DenominatorNonzeroOnClosedDisk r R) :
    taylorMatrixEval A (fun z => RatFunc.eval (RingHom.id ℂ) z r) =
      rationalEval A r := by
  let f : ℂ → ℂ := fun z => RatFunc.eval (RingHom.id ℂ) z r
  have hfDC : DiffContOnCl ℂ f (ball 0 R) :=
    rationalScalarEval_diffContOnCl r hR hden
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    ((hfDC.continuousOn_ball).mono Metric.sphere_subset_closedBall)
  have hsum : Summable
      (fun k => ‖coefficientMatrixTerm A (taylorCoefficient f) k‖) :=
    summable_norm_coefficientMatrixTerm_taylor_of_spectralRadius_lt
      hn A hR hspec hfDC hC
  have hfAnalytic : AnalyticAt ℂ f 0 :=
    hfDC.differentiableOn.analyticAt (ball_mem_nhds 0 hR)
  have hmul := taylorMatrixEval_mul_polynomialEval A r.denom hfAnalytic hsum
  have hlocal := rationalScalarEval_mul_denom_eventuallyEq r hR hden
  have hproduct : taylorMatrixEval A
      (fun z => f z * r.denom.eval z) = polynomialEval A r.num := by
    rw [← taylorMatrixEval_polynomial_eval A r.num]
    rw [taylorMatrixEval, taylorMatrixEval]
    congr 1
    funext k
    exact taylorCoefficient_congr_of_eventuallyEq hlocal k
  apply rationalEval_eq_of_mul_denominator_eq A hn r hr
  exact hmul.trans hproduct

/-! ## Spectral-radius continuity and the rational endpoint passage -/

/-- Uniform scalar error on a circle gives a matrix error controlled by the
exact power-norm majorant.  Unlike the earlier geometric estimate, this only
requires the circle to dominate the spectral radius. -/
theorem norm_polynomialEval_sub_taylorMatrixEval_le_powerNormSeries
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℂ[X])
    {f : ℂ → ℂ} {R B C : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖p.eval z - f z‖ ≤ C) :
    ‖polynomialEval A p - taylorMatrixEval A f‖ ≤
      C * matrixPowerNormSeries A R := by
  have hpAnalytic : AnalyticAt ℂ (fun z => p.eval z) 0 :=
    p.differentiable.analyticAt 0
  have hfAnalytic : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (ball_mem_nhds 0 hR)
  have hpSummable : Summable
      (fun k => coefficientMatrixTerm A
        (taylorCoefficient fun z => p.eval z) k) := by
    rw [show taylorCoefficient (fun z => p.eval z) = p.coeff by
      funext k
      exact taylorCoefficient_polynomial_eval p k]
    exact summable_coefficientMatrixTerm_coeff A p
  have hfSummable : Summable
      (fun k => coefficientMatrixTerm A (taylorCoefficient f) k) :=
    summable_coefficientMatrixTerm_taylor_of_spectralRadius_lt
      hn A hR hspec hf hB
  have heq := taylorMatrixEval_sub A hpAnalytic hfAnalytic
    hpSummable hfSummable
  have hpf : DiffContOnCl ℂ (fun z => p.eval z) (ball 0 R) :=
    p.differentiable.diffContOnCl
  calc
    ‖polynomialEval A p - taylorMatrixEval A f‖ =
        ‖taylorMatrixEval A ((fun z => p.eval z) - f)‖ := by
      rw [heq, taylorMatrixEval_polynomial_eval]
    _ ≤ C * matrixPowerNormSeries A R :=
      norm_taylorMatrixEval_le_powerNormSeries hn A hR hspec (hpf.sub hf) hC

/-- Uniform convergence of polynomials on one circle outside the spectrum
implies convergence of their matrix evaluations in the operator-compatible
matrix norm. -/
theorem tendsto_polynomialEval_taylorMatrixEval_of_spectralRadius_lt
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℕ → ℂ[X])
    {f : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hconv : TendstoUniformlyOn (fun N z => (p N).eval z) f atTop
      (sphere 0 R)) :
    Tendsto (fun N => polynomialEval A (p N)) atTop
      (𝓝 (taylorMatrixEval A f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : ℝ := matrixPowerNormSeries A R
  have hS0 : 0 ≤ S := matrixPowerNormSeries_nonneg A hR.le
  have hS1 : 0 < S + 1 := by linarith
  let δ : ℝ := ε / (2 * (S + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv _ hδ] with N hN
  rw [dist_eq_norm]
  have herror : ∀ z ∈ sphere (0 : ℂ) R,
      ‖(p N).eval z - f z‖ ≤ δ := by
    intro z hz
    have hzerr := hN z hz
    rw [dist_eq_norm, norm_sub_rev] at hzerr
    exact hzerr.le
  calc
    ‖polynomialEval A (p N) - taylorMatrixEval A f‖ ≤ δ * S := by
      simpa only [S] using
        norm_polynomialEval_sub_taylorMatrixEval_le_powerNormSeries
          hn A (p N) hR hspec hf hB herror
    _ ≤ δ * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hS1]
    _ < ε := by linarith

/-- The preceding convergence is literally operator-norm convergence after
the matrix-to-continuous-linear-map bridge. -/
theorem tendsto_matrixOperator_polynomialEval_of_spectralRadius_lt
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℕ → ℂ[X])
    {f : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hconv : TendstoUniformlyOn (fun N z => (p N).eval z) f atTop
      (sphere 0 R)) :
    Tendsto (fun N => matrixOperator (polynomialEval A (p N))) atTop
      (𝓝 (matrixOperator (taylorMatrixEval A f))) := by
  have hmatrix :=
    tendsto_polynomialEval_taylorMatrixEval_of_spectralRadius_lt
      hn A p hR hspec hf hB hconv
  rw [Metric.tendsto_nhds] at hmatrix ⊢
  intro ε hε
  filter_upwards [hmatrix ε hε] with N hN
  simpa only [dist_matrixOperator] using hN

/-- The spectral-radius quantitative estimate for two analytic functions. -/
theorem norm_taylorMatrixEval_sub_le_powerNormSeries
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) {f g : ℂ → ℂ}
    {R Bf Bg C : ℝ} (hR : 0 < R)
    (hspec : realSpectralRadius A < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hg : DiffContOnCl ℂ g (ball 0 R))
    (hBf : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ Bf)
    (hBg : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ Bg)
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z - g z‖ ≤ C) :
    ‖taylorMatrixEval A f - taylorMatrixEval A g‖ ≤
      C * matrixPowerNormSeries A R := by
  have hfAnalytic : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (ball_mem_nhds 0 hR)
  have hgAnalytic : AnalyticAt ℂ g 0 :=
    hg.differentiableOn.analyticAt (ball_mem_nhds 0 hR)
  have hfSummable :=
    summable_coefficientMatrixTerm_taylor_of_spectralRadius_lt
      hn A hR hspec hf hBf
  have hgSummable :=
    summable_coefficientMatrixTerm_taylor_of_spectralRadius_lt
      hn A hR hspec hg hBg
  have heq := taylorMatrixEval_sub A hfAnalytic hgAnalytic
    hfSummable hgSummable
  rw [← heq]
  exact norm_taylorMatrixEval_le_powerNormSeries
    hn A hR hspec (hf.sub hg) hC

/-- Uniform convergence on a circle outside the spectrum gives convergence
of Taylor matrix evaluations for arbitrary analytic functions. -/
theorem tendsto_taylorMatrixEval_of_spectralRadius_lt
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (g : ℕ → ℂ → ℂ)
    {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R)
    (hspec : realSpectralRadius A < R)
    (hg : ∀ N, DiffContOnCl ℂ (g N) (ball 0 R))
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hconv : TendstoUniformlyOn g f atTop (sphere 0 R)) :
    Tendsto (fun N => taylorMatrixEval A (g N)) atTop
      (𝓝 (taylorMatrixEval A f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : ℝ := matrixPowerNormSeries A R
  have hS0 : 0 ≤ S := matrixPowerNormSeries_nonneg A hR.le
  have hS1 : 0 < S + 1 := by linarith
  let δ : ℝ := ε / (2 * (S + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv _ hδ] with N hN
  rw [dist_eq_norm]
  have herror : ∀ z ∈ sphere (0 : ℂ) R, ‖g N z - f z‖ ≤ δ := by
    intro z hz
    have hzerr := hN z hz
    rw [dist_eq_norm, norm_sub_rev] at hzerr
    exact hzerr.le
  have hgBound : ∀ z ∈ sphere (0 : ℂ) R, ‖g N z‖ ≤ B + δ := by
    intro z hz
    calc
      ‖g N z‖ = ‖f z + (g N z - f z)‖ := by
        congr 1
        ring
      _ ≤ ‖f z‖ + ‖g N z - f z‖ := norm_add_le _ _
      _ ≤ B + δ := add_le_add (hB z hz) (herror z hz)
  calc
    ‖taylorMatrixEval A (g N) - taylorMatrixEval A f‖ ≤ δ * S := by
      simpa only [S] using norm_taylorMatrixEval_sub_le_powerNormSeries
        hn A hR hspec (hg N) hf hgBound hB herror
    _ ≤ δ * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = ε / 2 := by
      dsimp [δ]
      field_simp [ne_of_gt hS1]
    _ < ε := by linarith

/-- The Schur approximants therefore converge after matrix evaluation under
the sharp condition `spectral radius < R < 1`; no bound on `‖A‖` is needed. -/
theorem tendsto_taylorMatrixEval_schurApproximation_one_of_spectralRadius_lt
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) {f : ℂ → ℂ}
    (hchain : ∀ N, SchurChain f N) {R : ℝ}
    (hR : 0 < R) (hR1 : R < 1)
    (hspec : realSpectralRadius A < R) :
    Tendsto (fun N => taylorMatrixEval A (schurApproximation f 1 N)) atTop
      (𝓝 (taylorMatrixEval A f)) := by
  have hfSchur : IsSchurFunction f := (hchain 0).isSchur
  have hfDC : DiffContOnCl ℂ f (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 (ne_of_gt hR)]
    exact hfSchur.1.mono (closedBall_subset_ball hR1)
  have happDC : ∀ N,
      DiffContOnCl ℂ (schurApproximation f 1 N) (ball 0 R) := by
    intro N
    have happ : IsSchurFunction (schurApproximation f (1 : ℂ) N) :=
      schurApproximation_isSchur (hchain N) (by norm_num)
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 (ne_of_gt hR)]
    exact happ.1.mono (closedBall_subset_ball hR1)
  have hfBound : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ 1 := by
    intro z hz
    have hzUnit : z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hz).trans_lt hR1)
    simpa only [mem_closedBall_zero_iff] using hfSchur.2 hzUnit
  have huniform : TendstoUniformlyOn
      (fun N => schurApproximation f 1 N) f atTop (sphere 0 R) :=
    (schurApproximation_one_tendstoUniformlyOn_closedBall
      hchain hR.le hR1).mono Metric.sphere_subset_closedBall
  exact tendsto_taylorMatrixEval_of_spectralRadius_lt hn A
    (fun N => schurApproximation f 1 N) hR hspec happDC hfDC hfBound huniform

/-- For a rational quotient analytic on a spectral disk, circle convergence
supplies the operator half of the simultaneous polynomial approximation
interface without an extra Taylor/rational identification hypothesis. -/
theorem hasPolynomialNumericalRangeApproximation_of_rational_disk
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) {R : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hden : DenominatorNonzeroOnClosedDisk r R)
    (p : ℕ → ℂ[X])
    (hcircle : TendstoUniformlyOn (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop (sphere 0 R))
    (hscalar : TendstoUniformlyOn (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop
      (numericalRange A)) :
    HasPolynomialNumericalRangeApproximation A r := by
  let f : ℂ → ℂ := fun z => RatFunc.eval (RingHom.id ℂ) z r
  have hfDC : DiffContOnCl ℂ f (ball 0 R) :=
    rationalScalarEval_diffContOnCl r hR hden
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    ((hfDC.continuousOn_ball).mono Metric.sphere_subset_closedBall)
  have heval : taylorMatrixEval A f = rationalEval A r :=
    taylorMatrixEval_rationalScalarEval_eq_rationalEval
      hn A r hr hR hspec hden
  apply hasPolynomialNumericalRangeApproximation_of_tendsto hn A r hr p
  · simpa only [heval] using
      tendsto_polynomialEval_taylorMatrixEval_of_spectralRadius_lt
        hn A p hR hspec hfDC hB hcircle
  · exact hscalar

/-- The polynomial Crouzeix endpoint passes to such a rational function.
This is the manuscript's rational limiting step, with every analytic and
spectral obligation exposed in the theorem statement. -/
theorem rationalBound_of_rational_disk
    (hpoly : PolynomialCrouzeixEndpoint)
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) {R : ℝ}
    (hR : 0 < R) (hspec : realSpectralRadius A < R)
    (hden : DenominatorNonzeroOnClosedDisk r R)
    (p : ℕ → ℂ[X])
    (hcircle : TendstoUniformlyOn (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop (sphere 0 R))
    (hscalar : TendstoUniformlyOn (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop
      (numericalRange A)) :
    ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r := by
  apply rationalBound_of_polynomialApproximation hpoly hn A r
  exact hasPolynomialNumericalRangeApproximation_of_rational_disk
    hn A r hr hR hspec hden p hcircle hscalar





end CrouzeixFormalization
