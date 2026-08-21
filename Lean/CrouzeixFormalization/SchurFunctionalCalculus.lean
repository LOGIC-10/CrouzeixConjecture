import CrouzeixFormalization.SchurApproximation
import CrouzeixFormalization.RationalFunctionalCalculus
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Schur termination and finite-matrix Taylor functional calculus

This module closes the terminating branch of the scalar Schur algorithm and
gives a quantitative continuity bridge from uniform convergence on a circle
to convergence of finite-matrix evaluations.  The latter is proved directly
from Cauchy's coefficient estimates and a norm-convergent matrix power
series; no abstract holomorphic-functional-calculus black box is used.
-/

noncomputable section

namespace CrouzeixFormalization

open Filter Function Metric Set Asymptotics Polynomial
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator Polynomial Topology

/-! ## The terminating Schur branch -/

/-- A Schur function whose value at the origin is unimodular is constant on
the open unit disc. -/
theorem IsSchurFunction.eqOn_const_of_norm_zero_eq_one {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (hzero : ‖f 0‖ = 1) :
    EqOn f (Function.const ℂ (f 0)) (ball 0 1) := by
  apply Complex.eq_const_of_exists_max hf.1
    (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  intro z hz
  change ‖f z‖ ≤ ‖f 0‖
  rw [hzero]
  simpa only [mem_closedBall_zero_iff] using hf.2 hz

/-- At each Schur stage either the next strict step is available or the
algorithm has reached a unimodular constant. -/
theorem IsSchurFunction.parameter_dichotomy {f : ℂ → ℂ}
    (hf : IsSchurFunction f) :
    ‖f 0‖ < 1 ∨
      (‖f 0‖ = 1 ∧ EqOn f (Function.const ℂ (f 0)) (ball 0 1)) := by
  have hle : ‖f 0‖ ≤ 1 := by
    simpa only [mem_closedBall_zero_iff] using
      hf.2 (mem_ball_self (by norm_num : (0 : ℝ) < 1))
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hf.eqOn_const_of_norm_zero_eq_one heq⟩

/-- The `N`-fold forward Schur iterate. -/
def schurIterate (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | N + 1 => schurStep (schurIterate f N)

@[simp] theorem schurIterate_zero (f : ℂ → ℂ) : schurIterate f 0 = f := rfl

@[simp] theorem schurIterate_succ (f : ℂ → ℂ) (N : ℕ) :
    schurIterate f (N + 1) = schurStep (schurIterate f N) := rfl

/-- Iterating after one forward step is the same as shifting the iteration
index by one. -/
theorem schurIterate_step (f : ℂ → ℂ) (N : ℕ) :
    schurIterate (schurStep f) N = schurIterate f (N + 1) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [schurIterate_succ, ih]

/-- A finite strict Schur chain terminates at stage `N` when its final Schur
parameter is unimodular. -/
def SchurTerminatesAt (f : ℂ → ℂ) (N : ℕ) : Prop :=
  SchurChain f N ∧ ‖schurIterate f N 0‖ = 1

/-- The terminal iterate of a finite Schur chain is a Schur function. -/
theorem SchurChain.iterate_isSchur {f : ℂ → ℂ} {N : ℕ}
    (h : SchurChain f N) : IsSchurFunction (schurIterate f N) := by
  induction N generalizing f with
  | zero => exact h
  | succ N ih =>
      rw [← schurIterate_step]
      exact ih h.tail

/-- Exact finite-stage dichotomy: a chain can be extended by one further
strict Schur step, or it terminates at a unimodular constant. -/
theorem SchurChain.extend_or_terminates {f : ℂ → ℂ} {N : ℕ}
    (h : SchurChain f N) :
    SchurChain f (N + 1) ∨ SchurTerminatesAt f N := by
  have hfinal := h.iterate_isSchur.parameter_dichotomy
  rcases hfinal with hstrict | ⟨hunimod, hconst⟩
  · left
    induction N generalizing f with
    | zero => exact ⟨h, hstrict, schurStep_isSchur h hstrict⟩
    | succ N ih =>
        have hstrict' : ‖schurIterate (schurStep f) N 0‖ < 1 := by
          rw [schurIterate_step]
          exact hstrict
        exact ⟨h.isSchur, h.norm_zero_lt_one, ih h.tail hstrict'⟩
  · right
    exact ⟨h, hunimod⟩

/-- In the terminating branch, reverse recursion with the terminal Schur
parameter recovers the original function exactly throughout the unit disc. -/
theorem schurApproximation_terminal_eq {f : ℂ → ℂ} {N : ℕ}
    (hterm : SchurTerminatesAt f N) {z : ℂ} (hz : ‖z‖ < 1) :
    schurApproximation f (schurIterate f N 0) N z = f z := by
  induction N generalizing f with
  | zero =>
      have hconst := hterm.1.iterate_isSchur.eqOn_const_of_norm_zero_eq_one hterm.2
      simpa using (hconst (mem_ball_zero_iff.mpr hz)).symm
  | succ N ih =>
      have hf := hterm.1.isSchur
      have hstrict := hterm.1.norm_zero_lt_one
      have htail : SchurTerminatesAt (schurStep f) N := by
        refine ⟨hterm.1.tail, ?_⟩
        simpa only [schurIterate_step] using hterm.2
      rw [schurApproximation_succ,
        show schurIterate f (N + 1) 0 = schurIterate (schurStep f) N 0 by
          rw [schurIterate_step]]
      unfold reverseSchur
      rw [ih htail]
      simpa only [reverseSchur] using reverseSchur_schurStep hf hstrict hz

/-! ## Taylor coefficients and their matrix evaluation -/

/-- The normalized Taylor coefficient at the origin. -/
noncomputable def taylorCoefficient (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0

/-- One term of the matrix power series with coefficient sequence `c`. -/
noncomputable def coefficientMatrixTerm {n : ℕ} (A : CMatrix n)
    (c : ℕ → ℂ) (k : ℕ) : CMatrix n :=
  algebraMap ℂ (CMatrix n) (c k) * A ^ k

/-- Evaluation of a coefficient sequence at a matrix, defined by its norm
convergent power series whenever the hypotheses below apply. -/
noncomputable def coefficientMatrixEval {n : ℕ} (A : CMatrix n)
    (c : ℕ → ℂ) : CMatrix n :=
  ∑' k, coefficientMatrixTerm A c k

/-- Taylor-series matrix evaluation at the origin. -/
noncomputable def taylorMatrixEval {n : ℕ} (A : CMatrix n)
    (f : ℂ → ℂ) : CMatrix n :=
  coefficientMatrixEval A (taylorCoefficient f)

/-- Iterated analytic derivatives of a polynomial function agree with
iterated formal polynomial derivatives. -/
theorem iteratedDeriv_polynomial_eval (p : ℂ[X]) (k : ℕ) :
    iteratedDeriv k (fun z => p.eval z) =
      fun z => ((Polynomial.derivative)^[k] p).eval z := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iteratedDeriv_succ, Function.iterate_succ_apply']
      rw [ih]
      funext z
      exact Polynomial.deriv _

/-- The normalized analytic Taylor coefficient of a polynomial is its
algebraic coefficient. -/
@[simp] theorem taylorCoefficient_polynomial_eval (p : ℂ[X]) (k : ℕ) :
    taylorCoefficient (fun z => p.eval z) k = p.coeff k := by
  rw [taylorCoefficient, iteratedDeriv_polynomial_eval]
  change (k.factorial : ℂ)⁻¹ *
      ((Polynomial.derivative)^[k] p).eval 0 = p.coeff k
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, Nat.factorial_ne_zero]

/-- Polynomial evaluation is exactly the finite-support instance of the
coefficient-series matrix calculus. -/
theorem coefficientMatrixEval_coeff_eq_polynomialEval {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) :
    coefficientMatrixEval A p.coeff = polynomialEval A p := by
  rw [coefficientMatrixEval, tsum_eq_sum (s := p.support) (fun k hk => by
    simp [coefficientMatrixTerm, Polynomial.notMem_support_iff.mp hk])]
  rw [polynomialEval, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def]
  rfl

/-- Consequently Taylor-series evaluation extends the existing polynomial
functional calculus from `MatrixFoundations`. -/
@[simp] theorem taylorMatrixEval_polynomial_eval {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) :
    taylorMatrixEval A (fun z => p.eval z) = polynomialEval A p := by
  rw [taylorMatrixEval]
  rw [show taylorCoefficient (fun z => p.eval z) = p.coeff by
    funext k
    exact taylorCoefficient_polynomial_eval p k]
  exact coefficientMatrixEval_coeff_eq_polynomialEval A p

/-- On embedded polynomials the Taylor calculus also agrees exactly with
the rational calculus from `RationalFunctionalCalculus`. -/
@[simp] theorem taylorMatrixEval_polynomial_eq_rationalEval {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) :
    taylorMatrixEval A (fun z => p.eval z) =
      rationalEval A (algebraMap ℂ[X] (RatFunc ℂ) p) := by
  rw [taylorMatrixEval_polynomial_eval, rationalEval_algebraMap]

/-- The norm of one coefficient-series term is bounded by the scalar
coefficient norm times the corresponding matrix power. -/
theorem norm_coefficientMatrixTerm_le {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) (c : ℕ → ℂ) (k : ℕ) :
    ‖coefficientMatrixTerm A c k‖ ≤ ‖c k‖ * ‖A‖ ^ k := by
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [coefficientMatrixTerm]
  calc
    ‖(algebraMap ℂ (CMatrix n)) (c k) * A ^ k‖ ≤
        ‖(algebraMap ℂ (CMatrix n)) (c k)‖ * ‖A ^ k‖ := norm_mul_le _ _
    _ ≤ ‖c k‖ * ‖A‖ ^ k := by
      gcongr
      · simp
      · exact norm_pow_le A k

/-- Cauchy's estimate, normalized to a bound on Taylor coefficients. -/
theorem norm_taylorCoefficient_le {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) (k : ℕ) :
    ‖taylorCoefficient f k‖ ≤ C / R ^ k := by
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    k hR hf hC
  calc
    ‖taylorCoefficient f k‖ =
        ((k.factorial : ℝ)⁻¹) * ‖iteratedDeriv k f 0‖ := by
      simp [taylorCoefficient, norm_inv]
    _ ≤ ((k.factorial : ℝ)⁻¹) *
        (k.factorial * C / R ^ k) :=
      mul_le_mul_of_nonneg_left hder (by positivity)
    _ = C / R ^ k := by
      field_simp [Nat.factorial_ne_zero]

/-- Cauchy's estimate and submultiplicativity give a geometric majorant for
the matrix Taylor series. -/
theorem norm_coefficientMatrixTerm_taylor_le {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) (k : ℕ) :
    ‖coefficientMatrixTerm A (taylorCoefficient f) k‖ ≤
      C * (‖A‖ / R) ^ k := by
  calc
    ‖coefficientMatrixTerm A (taylorCoefficient f) k‖ ≤
        ‖taylorCoefficient f k‖ * ‖A‖ ^ k :=
      norm_coefficientMatrixTerm_le hn A _ k
    _ ≤ (C / R ^ k) * ‖A‖ ^ k :=
      mul_le_mul_of_nonneg_right (norm_taylorCoefficient_le hR hf hC k)
        (pow_nonneg (norm_nonneg A) k)
    _ = C * (‖A‖ / R) ^ k := by rw [div_pow]; ring

/-- The Taylor matrix power series is norm summable whenever the circle
radius strictly dominates the matrix norm. -/
theorem summable_norm_coefficientMatrixTerm_taylor {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    Summable (fun k => ‖coefficientMatrixTerm A (taylorCoefficient f) k‖) := by
  have hs0 : 0 ≤ ‖A‖ / R := div_nonneg (norm_nonneg A) hR.le
  have hs1 : ‖A‖ / R < 1 := (div_lt_one hR).2 hAR
  have hgeom : Summable (fun k : ℕ => C * (‖A‖ / R) ^ k) :=
    (summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hs1)).mul_left C
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => norm_coefficientMatrixTerm_taylor_le hn A hR hf hC k) hgeom

/-- In particular the matrix-valued Taylor series itself is summable. -/
theorem summable_coefficientMatrixTerm_taylor {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    Summable (fun k => coefficientMatrixTerm A (taylorCoefficient f) k) :=
  (summable_norm_coefficientMatrixTerm_taylor hn A hR hAR hf hC).of_norm

/-- Quantitative norm bound for Taylor matrix evaluation. -/
theorem norm_taylorMatrixEval_le_geometric {n : ℕ} (hn : 0 < n)
    (A : CMatrix n) {f : ℂ → ℂ} {R C : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ C) :
    ‖taylorMatrixEval A f‖ ≤ C * (1 - ‖A‖ / R)⁻¹ := by
  have hs0 : 0 ≤ ‖A‖ / R := div_nonneg (norm_nonneg A) hR.le
  have hs1 : ‖A‖ / R < 1 := (div_lt_one hR).2 hAR
  have hnorm := summable_norm_coefficientMatrixTerm_taylor
    hn A hR hAR hf hC
  have hgeom : Summable (fun k : ℕ => C * (‖A‖ / R) ^ k) :=
    (summable_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_nonneg hs0]
      exact hs1)).mul_left C
  rw [taylorMatrixEval, coefficientMatrixEval]
  calc
    ‖∑' k, coefficientMatrixTerm A (taylorCoefficient f) k‖ ≤
        ∑' k, ‖coefficientMatrixTerm A (taylorCoefficient f) k‖ :=
      norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k : ℕ, C * (‖A‖ / R) ^ k :=
      hnorm.tsum_le_tsum
        (fun k => norm_coefficientMatrixTerm_taylor_le hn A hR hf hC k) hgeom
    _ = C * (1 - ‖A‖ / R)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hs0 hs1]

/-- Polynomial coefficient series are summable because they have finite
support. -/
theorem summable_coefficientMatrixTerm_coeff {n : ℕ}
    (A : CMatrix n) (p : ℂ[X]) :
    Summable (fun k => coefficientMatrixTerm A p.coeff k) := by
  apply summable_of_ne_finset_zero (s := p.support)
  intro k hk
  simp [coefficientMatrixTerm, Polynomial.notMem_support_iff.mp hk]

/-- Taylor coefficients respect subtraction at analytic points. -/
theorem taylorCoefficient_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    taylorCoefficient (f - g) k =
      taylorCoefficient f k - taylorCoefficient g k := by
  rw [taylorCoefficient, taylorCoefficient, taylorCoefficient,
    show iteratedDeriv k (f - g) 0 =
        iteratedDeriv k (fun z => f z - g z) 0 by rfl,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt]
  ring

/-- Coefficient-series terms respect pointwise subtraction. -/
@[simp] theorem coefficientMatrixTerm_sub {n : ℕ} (A : CMatrix n)
    (c d : ℕ → ℂ) (k : ℕ) :
    coefficientMatrixTerm A (c - d) k =
      coefficientMatrixTerm A c k - coefficientMatrixTerm A d k := by
  simp [coefficientMatrixTerm, sub_mul]

/-- The coefficient matrix calculus is additive under the exact summability
hypotheses needed for exchanging subtraction and infinite summation. -/
theorem coefficientMatrixEval_sub {n : ℕ} (A : CMatrix n)
    (c d : ℕ → ℂ)
    (hc : Summable (fun k => coefficientMatrixTerm A c k))
    (hd : Summable (fun k => coefficientMatrixTerm A d k)) :
    coefficientMatrixEval A (c - d) =
      coefficientMatrixEval A c - coefficientMatrixEval A d := by
  rw [coefficientMatrixEval, coefficientMatrixEval, coefficientMatrixEval]
  simp_rw [coefficientMatrixTerm_sub]
  exact hc.tsum_sub hd

/-- Taylor matrix evaluation respects subtraction when both defining series
are summable. -/
theorem taylorMatrixEval_sub {n : ℕ} (A : CMatrix n) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hsf : Summable
      (fun k => coefficientMatrixTerm A (taylorCoefficient f) k))
    (hsg : Summable
      (fun k => coefficientMatrixTerm A (taylorCoefficient g) k)) :
    taylorMatrixEval A (f - g) =
      taylorMatrixEval A f - taylorMatrixEval A g := by
  rw [taylorMatrixEval, taylorMatrixEval, taylorMatrixEval,
    show taylorCoefficient (f - g) = taylorCoefficient f - taylorCoefficient g by
      funext k
      exact taylorCoefficient_sub hf hg k]
  exact coefficientMatrixEval_sub A _ _ hsf hsg

/-- Quantitative finite-matrix continuity bridge.  Uniform scalar error `C`
on a circle of radius `R > ‖A‖` yields operator-norm error at most the
geometric resolvent factor `C / (1 - ‖A‖/R)`. -/
theorem norm_polynomialEval_sub_taylorMatrixEval_le_geometric
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℂ[X])
    {f : ℂ → ℂ} {R B C : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖p.eval z - f z‖ ≤ C) :
    ‖polynomialEval A p - taylorMatrixEval A f‖ ≤
      C * (1 - ‖A‖ / R)⁻¹ := by
  have hpf : DiffContOnCl ℂ (fun z => p.eval z) (ball 0 R) :=
    p.differentiable.diffContOnCl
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
    summable_coefficientMatrixTerm_taylor hn A hR hAR hf hB
  have heq := taylorMatrixEval_sub A hpAnalytic hfAnalytic
    hpSummable hfSummable
  calc
    ‖polynomialEval A p - taylorMatrixEval A f‖ =
        ‖taylorMatrixEval A ((fun z => p.eval z) - f)‖ := by
      rw [heq, taylorMatrixEval_polynomial_eval]
    _ ≤ C * (1 - ‖A‖ / R)⁻¹ :=
      norm_taylorMatrixEval_le_geometric hn A hR hAR (hpf.sub hf) hC

/-- Uniform convergence of polynomials on one circle strictly outside the
matrix norm implies convergence of their matrix evaluations in operator
norm, to the Taylor functional calculus of the limiting analytic function. -/
theorem tendsto_polynomialEval_taylorMatrixEval_of_tendstoUniformlyOn_sphere
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℕ → ℂ[X])
    {f : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hconv : TendstoUniformlyOn (fun N z => (p N).eval z) f atTop
      (sphere 0 R)) :
    Tendsto (fun N => polynomialEval A (p N)) atTop
      (𝓝 (taylorMatrixEval A f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs1 : ‖A‖ / R < 1 := (div_lt_one hR).2 hAR
  have hd : 0 < 1 - ‖A‖ / R := sub_pos.mpr hs1
  have hδ : 0 < ε * (1 - ‖A‖ / R) / 2 := div_pos (mul_pos hε hd) (by norm_num)
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv _ hδ] with N hN
  rw [dist_eq_norm]
  have herror : ∀ z ∈ sphere (0 : ℂ) R,
      ‖(p N).eval z - f z‖ ≤ ε * (1 - ‖A‖ / R) / 2 := by
    intro z hz
    have hzerr := hN z hz
    rw [dist_eq_norm, norm_sub_rev] at hzerr
    exact hzerr.le
  calc
    ‖polynomialEval A (p N) - taylorMatrixEval A f‖ ≤
        (ε * (1 - ‖A‖ / R) / 2) * (1 - ‖A‖ / R)⁻¹ :=
      norm_polynomialEval_sub_taylorMatrixEval_le_geometric
        hn A (p N) hR hAR hf hB herror
    _ = ε / 2 *
        ((1 - ‖A‖ / R) * (1 - ‖A‖ / R)⁻¹) := by ring
    _ = ε / 2 := by rw [mul_inv_cancel₀ (ne_of_gt hd), mul_one]
    _ < ε := by linarith

/-- The same quantitative continuity estimate for two analytic functions. -/
theorem norm_taylorMatrixEval_sub_le_geometric
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) {f g : ℂ → ℂ}
    {R Bf Bg C : ℝ} (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hg : DiffContOnCl ℂ g (ball 0 R))
    (hBf : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ Bf)
    (hBg : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ Bg)
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖f z - g z‖ ≤ C) :
    ‖taylorMatrixEval A f - taylorMatrixEval A g‖ ≤
      C * (1 - ‖A‖ / R)⁻¹ := by
  have hfAnalytic : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (ball_mem_nhds 0 hR)
  have hgAnalytic : AnalyticAt ℂ g 0 :=
    hg.differentiableOn.analyticAt (ball_mem_nhds 0 hR)
  have hfSummable :=
    summable_coefficientMatrixTerm_taylor hn A hR hAR hf hBf
  have hgSummable :=
    summable_coefficientMatrixTerm_taylor hn A hR hAR hg hBg
  have heq := taylorMatrixEval_sub A hfAnalytic hgAnalytic
    hfSummable hgSummable
  rw [← heq]
  exact norm_taylorMatrixEval_le_geometric hn A hR hAR (hf.sub hg) hC

/-- Uniform convergence on a circle also gives operator-norm convergence for
the Taylor evaluations of arbitrary analytic functions, not just
polynomials. -/
theorem tendsto_taylorMatrixEval_of_tendstoUniformlyOn_sphere
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (g : ℕ → ℂ → ℂ)
    {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R) (hAR : ‖A‖ < R)
    (hg : ∀ N, DiffContOnCl ℂ (g N) (ball 0 R))
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hconv : TendstoUniformlyOn g f atTop (sphere 0 R)) :
    Tendsto (fun N => taylorMatrixEval A (g N)) atTop
      (𝓝 (taylorMatrixEval A f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hs1 : ‖A‖ / R < 1 := (div_lt_one hR).2 hAR
  have hd : 0 < 1 - ‖A‖ / R := sub_pos.mpr hs1
  have hδ : 0 < ε * (1 - ‖A‖ / R) / 2 := div_pos (mul_pos hε hd) (by norm_num)
  rw [Metric.tendstoUniformlyOn_iff] at hconv
  filter_upwards [hconv _ hδ] with N hN
  rw [dist_eq_norm]
  have herror : ∀ z ∈ sphere (0 : ℂ) R,
      ‖g N z - f z‖ ≤ ε * (1 - ‖A‖ / R) / 2 := by
    intro z hz
    have hzerr := hN z hz
    rw [dist_eq_norm, norm_sub_rev] at hzerr
    exact hzerr.le
  have hgBound : ∀ z ∈ sphere (0 : ℂ) R,
      ‖g N z‖ ≤ B + ε * (1 - ‖A‖ / R) / 2 := by
    intro z hz
    calc
      ‖g N z‖ = ‖f z + (g N z - f z)‖ := by
        congr 1
        ring
      _ ≤ ‖f z‖ + ‖g N z - f z‖ := norm_add_le _ _
      _ ≤ B + ε * (1 - ‖A‖ / R) / 2 :=
        add_le_add (hB z hz) (herror z hz)
  calc
    ‖taylorMatrixEval A (g N) - taylorMatrixEval A f‖ ≤
        (ε * (1 - ‖A‖ / R) / 2) * (1 - ‖A‖ / R)⁻¹ :=
      norm_taylorMatrixEval_sub_le_geometric hn A hR hAR
        (hg N) hf hgBound hB herror
    _ = ε / 2 *
        ((1 - ‖A‖ / R) * (1 - ‖A‖ / R)⁻¹) := by ring
    _ = ε / 2 := by rw [mul_inv_cancel₀ (ne_of_gt hd), mul_one]
    _ < ε := by linarith

/-- Applying the analytic bridge to the unimodular-terminal Schur
approximants from `SchurApproximation`: whenever `‖A‖ < R < 1`, their matrix
Taylor evaluations converge in operator-compatible matrix norm. -/
theorem tendsto_taylorMatrixEval_schurApproximation_one
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) {f : ℂ → ℂ}
    (hchain : ∀ N, SchurChain f N) {R : ℝ}
    (hR : 0 < R) (hR1 : R < 1) (hAR : ‖A‖ < R) :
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
    (schurApproximation_one_tendstoUniformlyOn_closedBall hchain hR.le hR1).mono
      Metric.sphere_subset_closedBall
  exact tendsto_taylorMatrixEval_of_tendstoUniformlyOn_sphere
    hn A (fun N => schurApproximation f 1 N) hR hAR happDC hfDC hfBound huniform

/-! ## Explicit operator-norm and rational-approximation adapters -/

/-- The concrete matrix-to-operator bridge is an isometry for distances. -/
theorem dist_matrixOperator {n : ℕ} (A B : CMatrix n) :
    dist (matrixOperator A) (matrixOperator B) = dist A B := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A -
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) B‖ = ‖A - B‖
  rw [← map_sub]
  exact norm_matrixOperator (A - B)

/-- Thus the preceding matrix convergence is literally convergence in the
operator norm on continuous linear maps. -/
theorem tendsto_matrixOperator_polynomialEval_of_tendstoUniformlyOn_sphere
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℕ → ℂ[X])
    {f : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hconv : TendstoUniformlyOn (fun N z => (p N).eval z) f atTop
      (sphere 0 R)) :
    Tendsto (fun N => matrixOperator (polynomialEval A (p N))) atTop
      (𝓝 (matrixOperator (taylorMatrixEval A f))) := by
  have hmatrix :=
    tendsto_polynomialEval_taylorMatrixEval_of_tendstoUniformlyOn_sphere
      hn A p hR hAR hf hB hconv
  rw [Metric.tendsto_nhds] at hmatrix ⊢
  intro ε hε
  filter_upwards [hmatrix ε hε] with N hN
  simpa only [dist_matrixOperator] using hN

/-- An operator-norm convergent polynomial sequence which also converges
uniformly on the numerical range supplies exactly the simultaneous
approximation interface from `RationalFunctionalCalculus`. -/
theorem hasPolynomialNumericalRangeApproximation_of_tendsto
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) (p : ℕ → ℂ[X])
    (hop : Tendsto (fun N => polynomialEval A (p N)) atTop
      (𝓝 (rationalEval A r)))
    (hscalar : TendstoUniformlyOn
      (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop
      (numericalRange A)) :
    HasPolynomialNumericalRangeApproximation A r := by
  rw [Metric.tendsto_nhds] at hop
  rw [Metric.tendstoUniformlyOn_iff] at hscalar
  intro ε hε
  obtain ⟨N, hopN, hscalarN⟩ :=
    ((hop ε hε).and (hscalar ε hε)).exists
  refine ⟨p N, ?_, ?_⟩
  · rw [← dist_eq_norm]
    exact hopN.le
  · obtain ⟨z, hz, hsup, hmax⟩ := exists_polynomial_maximizer hn A (p N)
    obtain ⟨w, hw, hrsup, hrmax⟩ := exists_rational_maximizer hn A r hr
    rw [hsup]
    have hdiff : ‖(p N).eval z - RatFunc.eval (RingHom.id ℂ) z r‖ ≤ ε := by
      rw [← dist_eq_norm]
      simpa only [dist_comm] using (hscalarN z hz).le
    calc
      ‖(p N).eval z‖ =
          ‖RatFunc.eval (RingHom.id ℂ) z r +
            ((p N).eval z - RatFunc.eval (RingHom.id ℂ) z r)‖ := by
        congr 1
        ring
      _ ≤ ‖RatFunc.eval (RingHom.id ℂ) z r‖ +
          ‖(p N).eval z - RatFunc.eval (RingHom.id ℂ) z r‖ := norm_add_le _ _
      _ ≤ rationalSupOnNumericalRange A r + ε :=
        add_le_add (by simpa [hrsup] using hrmax z hz) hdiff

/-- Circle convergence gives the operator half of rational approximation;
combined with scalar convergence on `W(A)` and identification of the Taylor
calculus with `rationalEval`, it discharges the existing approximation
interface. -/
theorem hasPolynomialNumericalRangeApproximation_of_circle_and_taylorEval
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) (p : ℕ → ℂ[X])
    {f : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hcircle : TendstoUniformlyOn (fun N z => (p N).eval z) f atTop
      (sphere 0 R))
    (heval : taylorMatrixEval A f = rationalEval A r)
    (hscalar : TendstoUniformlyOn
      (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop
      (numericalRange A)) :
    HasPolynomialNumericalRangeApproximation A r := by
  apply hasPolynomialNumericalRangeApproximation_of_tendsto hn A r hr p
  · simpa only [heval] using
      tendsto_polynomialEval_taylorMatrixEval_of_tendstoUniformlyOn_sphere
        hn A p hR hAR hf hB hcircle
  · exact hscalar

/-- The existing polynomial Crouzeix endpoint therefore passes to a rational
function whenever the two explicit convergence obligations above and the
Taylor/rational identification have been verified. -/
theorem rationalBound_of_circle_and_taylorEval
    (hpoly : PolynomialCrouzeixEndpoint)
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) (p : ℕ → ℂ[X])
    {f : ℂ → ℂ} {R B : ℝ}
    (hR : 0 < R) (hAR : ‖A‖ < R)
    (hf : DiffContOnCl ℂ f (ball 0 R))
    (hB : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B)
    (hcircle : TendstoUniformlyOn (fun N z => (p N).eval z) f atTop
      (sphere 0 R))
    (heval : taylorMatrixEval A f = rationalEval A r)
    (hscalar : TendstoUniformlyOn
      (fun N z => (p N).eval z)
      (fun z => RatFunc.eval (RingHom.id ℂ) z r) atTop
      (numericalRange A)) :
    ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r := by
  apply rationalBound_of_polynomialApproximation hpoly hn A r
  exact hasPolynomialNumericalRangeApproximation_of_circle_and_taylorEval
    hn A r hr p hR hAR hf hB hcircle heval hscalar

end CrouzeixFormalization
