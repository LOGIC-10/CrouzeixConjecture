import CrouzeixFormalization.MatrixFoundations
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Schwarz

/-!
# Finite Schur approximants

This file isolates the scalar approximation argument used after the finite
Blaschke-product estimate.  Everything here takes place in the complex unit
disc.  In particular, no operator-theoretic or Crouzeix estimate is assumed.

The forward Schur transform is given its removable value at the origin.  The
reverse transform is the fractional-linear recursion from the manuscript.
Finite reverse chains preserve the closed unit disc, have unimodular boundary
values when their terminal value is unimodular, and erase dependence on the
terminal function one Taylor coefficient at a time.  Finally, the generalized
Schwarz lemma turns this coefficient matching into the quantitative estimate
`2 * ‖z‖ ^ N`, and hence uniform convergence on every closed subdisc.
-/

noncomputable section

namespace CrouzeixFormalization

open Filter Function Metric Set Asymptotics
open scoped ComplexConjugate Topology

/-- The usual automorphism of the unit disc sending `a` to zero. -/
def diskAutomorphism (a z : ℂ) : ℂ :=
  (z - a) / (1 - conj a * z)

/-- The inverse fractional-linear map to `diskAutomorphism a`. -/
def diskAutomorphismInv (a w : ℂ) : ℂ :=
  (a + w) / (1 + conj a * w)

/-- One forward Schur step, including the removable value at the origin. -/
def schurStep (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  dslope (fun w => diskAutomorphism (f 0) (f w)) 0 z

/-- One reverse Schur step with parameter `a`. -/
def reverseSchur (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  diskAutomorphismInv a (z * f z)

/-- Reverse a finite list of Schur parameters, in outermost-first order. -/
def reverseSchurList : List ℂ → (ℂ → ℂ) → ℂ → ℂ
  | [], f => f
  | a :: as, f => reverseSchur a (reverseSchurList as f)

/-- The order-`N` truncation with parameters `gamma 0, ..., gamma (N-1)`
and constant terminal value `u`. -/
def schurTruncation (gamma : ℕ → ℂ) (u : ℂ) (N : ℕ) : ℂ → ℂ :=
  reverseSchurList (List.ofFn fun j : Fin N => gamma j) (fun _ => u)

@[simp] theorem diskAutomorphism_self (a : ℂ) : diskAutomorphism a a = 0 := by
  simp [diskAutomorphism]

@[simp] theorem diskAutomorphismInv_zero (a : ℂ) : diskAutomorphismInv a 0 = a := by
  simp [diskAutomorphismInv]

@[simp] theorem reverseSchur_zero (a : ℂ) (f : ℂ → ℂ) : reverseSchur a f 0 = a := by
  simp [reverseSchur]

/-- Away from zero, the bundled removable definition is the quotient in the
usual displayed Schur recursion. -/
theorem schurStep_of_ne (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    schurStep f z = diskAutomorphism (f 0) (f z) / z := by
  rw [schurStep, dslope_of_ne _ hz, slope_def_field]
  simp [diskAutomorphism]

@[simp] theorem reverseSchurList_nil (f : ℂ → ℂ) : reverseSchurList [] f = f := rfl

@[simp] theorem reverseSchurList_cons (a : ℂ) (as : List ℂ) (f : ℂ → ℂ) :
    reverseSchurList (a :: as) f = reverseSchur a (reverseSchurList as f) := rfl

/-- The denominator of the inverse disc automorphism cannot vanish when both
arguments lie in the appropriate open/closed unit discs. -/
theorem diskAutomorphismInv_denominator_ne_zero {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 + conj a * w ≠ 0 := by
  intro h
  have hnorm : ‖conj a * w‖ < 1 := by
    calc
      ‖conj a * w‖ = ‖a‖ * ‖w‖ := by simp
      _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
      _ < 1 := by simpa using ha
  have : conj a * w = -1 := by linear_combination h
  rw [this, norm_neg, norm_one] at hnorm
  exact (lt_irrefl 1 hnorm).elim

/-- The denominator of `diskAutomorphism` cannot vanish on the closed unit
disc when its parameter lies in the open unit disc. -/
theorem diskAutomorphism_denominator_ne_zero {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    1 - conj a * w ≠ 0 := by
  simpa [sub_eq_add_neg] using
    (diskAutomorphismInv_denominator_ne_zero (a := -a) (w := w) (by simpa) hw)

/-- Fundamental norm-square identity behind the disc automorphisms. -/
theorem normSq_diskAutomorphismInv_identity (a w : ℂ) :
    Complex.normSq (1 + conj a * w) - Complex.normSq (a + w) =
      (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
  rw [Complex.normSq_add, Complex.normSq_add, Complex.normSq_mul,
    Complex.normSq_conj]
  simp only [Complex.normSq_one, one_mul]
  simp only [map_mul, Complex.conj_conj]
  ring

/-- One reverse step sends the closed unit disc to itself. -/
theorem norm_diskAutomorphismInv_le_one {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖diskAutomorphismInv a w‖ ≤ 1 := by
  have haSq : Complex.normSq a ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg a]
  have hwSq : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hsq : Complex.normSq (a + w) ≤ Complex.normSq (1 + conj a * w) := by
    have hnonneg : 0 ≤ (1 - Complex.normSq a) * (1 - Complex.normSq w) :=
      mul_nonneg (sub_nonneg.mpr haSq) (sub_nonneg.mpr hwSq)
    linarith [normSq_diskAutomorphismInv_identity a w]
  rw [diskAutomorphismInv, norm_div]
  apply (div_le_one (norm_pos_iff.mpr
    (diskAutomorphismInv_denominator_ne_zero ha hw))).2
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa only [Complex.sq_norm] using hsq

/-- On the unit circle the inverse disc automorphism has modulus one. -/
theorem norm_diskAutomorphismInv_eq_one {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) :
    ‖diskAutomorphismInv a w‖ = 1 := by
  have hnormSq : Complex.normSq (a + w) = Complex.normSq (1 + conj a * w) := by
    have hwSq : Complex.normSq w = 1 := by simp [Complex.normSq_eq_norm_sq, hw]
    have hid := normSq_diskAutomorphismInv_identity a w
    rw [hwSq] at hid
    norm_num at hid
    linarith
  rw [diskAutomorphismInv, norm_div]
  have hden := diskAutomorphismInv_denominator_ne_zero ha hw.le
  apply (div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)).2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simpa only [Complex.sq_norm] using hnormSq

/-- The forward disc automorphism also preserves the closed unit disc. -/
theorem norm_diskAutomorphism_le_one {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    ‖diskAutomorphism a w‖ ≤ 1 := by
  simpa [diskAutomorphism, diskAutomorphismInv, sub_eq_add_neg, add_comm] using
    (norm_diskAutomorphismInv_le_one (a := -a) (w := w) (by simpa) hw)

/-- The two scalar fractional-linear maps are inverse on the closed unit
disc. -/
theorem diskAutomorphismInv_diskAutomorphism {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ ≤ 1) :
    diskAutomorphismInv a (diskAutomorphism a w) = w := by
  have hforward := diskAutomorphism_denominator_ne_zero ha hw
  have hbackward := diskAutomorphismInv_denominator_ne_zero ha
    (norm_diskAutomorphism_le_one ha hw)
  rw [diskAutomorphismInv]
  apply (div_eq_iff hbackward).2
  rw [diskAutomorphism]
  have hforward' : 1 - w * conj a ≠ 0 := by simpa [mul_comm] using hforward
  field_simp [hforward']
  ring

/-- The exact scalar Schur-class predicate used in this file. -/
def IsSchurFunction (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (closedBall 0 1)

/-- Composition with a strict disc automorphism is analytic on the unit
disc. -/
theorem differentiableOn_diskAutomorphism_comp {f : ℂ → ℂ}
    (hf : IsSchurFunction f) (ha : ‖f 0‖ < 1) :
    DifferentiableOn ℂ (fun z => diskAutomorphism (f 0) (f z)) (ball 0 1) := by
  intro z hz
  have hfz : DifferentiableAt ℂ f z :=
    hf.1.differentiableAt (isOpen_ball.mem_nhds hz)
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.div
  · exact hfz.sub_const _
  · exact (differentiableAt_const _).sub ((differentiableAt_const _).mul hfz)
  · apply diskAutomorphism_denominator_ne_zero ha
    simpa only [mem_closedBall_zero_iff] using hf.2 hz

/-- As long as the current Schur parameter is strict, the forward Schur
transform is again a Schur function.  The proof is Schwarz's lemma applied to
the disc-automorphism conjugate of `f`. -/
theorem schurStep_isSchur {f : ℂ → ℂ} (hf : IsSchurFunction f)
    (hgamma : ‖f 0‖ < 1) :
    IsSchurFunction (schurStep f) := by
  let g : ℂ → ℂ := fun z => diskAutomorphism (f 0) (f z)
  have hgdiff : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_diskAutomorphism_comp hf hgamma
  have hgzero : g 0 = 0 := by simp [g]
  have hgmaps : MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    apply norm_diskAutomorphism_le_one hgamma
    simpa only [mem_closedBall_zero_iff] using hf.2 hz
  constructor
  · simpa only [schurStep, g] using
      (Complex.differentiableOn_dslope
        (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1)))).mpr hgdiff
  · intro z hz
    rw [mem_closedBall_zero_iff]
    have hbound := Complex.norm_dslope_le_div_of_mapsTo_ball
      (f := g) (c := 0) (R₁ := 1) (R₂ := 1) hgdiff
      (by simpa [hgzero] using hgmaps) hz
    simpa [schurStep, g] using hbound

/-- On the unit disc, a strict forward Schur step is exactly inverted by the
corresponding reverse step. -/
theorem reverseSchur_schurStep {f : ℂ → ℂ} (hf : IsSchurFunction f)
    (hgamma : ‖f 0‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    reverseSchur (f 0) (schurStep f) z = f z := by
  rcases eq_or_ne z 0 with rfl | hzne
  · simp
  · rw [reverseSchur, schurStep_of_ne f hzne]
    have hcancel : z * (diskAutomorphism (f 0) (f z) / z) =
        diskAutomorphism (f 0) (f z) := by
      field_simp
    rw [hcancel]
    apply diskAutomorphismInv_diskAutomorphism hgamma
    simpa only [mem_closedBall_zero_iff] using hf.2 (mem_ball_zero_iff.mpr hz)


/-- A reverse Schur step preserves pointwise contractivity in the unit disc. -/
theorem reverseSchur_norm_le_one {a z : ℂ} {f : ℂ → ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) (hf : ‖f z‖ ≤ 1) :
    ‖reverseSchur a f z‖ ≤ 1 := by
  apply norm_diskAutomorphismInv_le_one ha
  rw [norm_mul]
  exact (mul_le_mul hz hf (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- If the input and terminal value are unimodular, one reverse step remains
unimodular. -/
theorem reverseSchur_norm_eq_one {a z : ℂ} {f : ℂ → ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) (hf : ‖f z‖ = 1) :
    ‖reverseSchur a f z‖ = 1 := by
  apply norm_diskAutomorphismInv_eq_one ha
  simp [hz, hf]

/-- A reverse step with a strict parameter sends a Schur function to a
Schur function. -/
theorem reverseSchur_isSchur {a : ℂ} {f : ℂ → ℂ}
    (ha : ‖a‖ < 1) (hf : IsSchurFunction f) :
    IsSchurFunction (reverseSchur a f) := by
  constructor
  · intro z hz
    have hfz : DifferentiableAt ℂ f z :=
      hf.1.differentiableAt (isOpen_ball.mem_nhds hz)
    apply DifferentiableAt.differentiableWithinAt
    unfold reverseSchur diskAutomorphismInv
    apply DifferentiableAt.div
    · exact (differentiableAt_const _).add (differentiableAt_id.mul hfz)
    · exact (differentiableAt_const _).add
        ((differentiableAt_const _).mul (differentiableAt_id.mul hfz))
    · apply diskAutomorphismInv_denominator_ne_zero ha
      rw [norm_mul]
      exact (mul_le_mul (mem_ball_zero_iff.mp hz).le
        (by simpa only [mem_closedBall_zero_iff] using hf.2 hz)
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  · intro z hz
    rw [mem_closedBall_zero_iff]
    exact reverseSchur_norm_le_one ha (mem_ball_zero_iff.mp hz).le
      (by simpa only [mem_closedBall_zero_iff] using hf.2 hz)

/-- The exact finite regularity condition for running `N` strict Schur steps.
It is recursive so every analytic/contractive proof obligation is visible. -/
def SchurChain : (ℂ → ℂ) → ℕ → Prop
  | f, 0 => IsSchurFunction f
  | f, N + 1 =>
      IsSchurFunction f ∧ ‖f 0‖ < 1 ∧ SchurChain (schurStep f) N

/-- Replace the `N`-th Schur iterate by the constant `u` and reverse all
`N` preceding steps. -/
def schurApproximation : (ℂ → ℂ) → ℂ → ℕ → ℂ → ℂ
  | _, u, 0 => fun _ => u
  | f, u, N + 1 =>
      reverseSchur (f 0) (schurApproximation (schurStep f) u N)

@[simp] theorem schurApproximation_zero (f : ℂ → ℂ) (u : ℂ) :
    schurApproximation f u 0 = fun _ => u := rfl

@[simp] theorem schurApproximation_succ (f : ℂ → ℂ) (u : ℂ) (N : ℕ) :
    schurApproximation f u (N + 1) =
      reverseSchur (f 0) (schurApproximation (schurStep f) u N) := rfl

/-- Every finite Schur approximant is again a Schur function. -/
theorem schurApproximation_isSchur {f : ℂ → ℂ} {u : ℂ} {N : ℕ}
    (hchain : SchurChain f N) (hu : ‖u‖ ≤ 1) :
    IsSchurFunction (schurApproximation f u N) := by
  induction N generalizing f with
  | zero =>
      constructor
      · change DifferentiableOn ℂ (fun _ : ℂ => u) (ball 0 1)
        exact differentiableOn_const u
      · intro z hz
        simpa [mem_closedBall_zero_iff] using hu
  | succ N ih =>
      exact reverseSchur_isSchur hchain.2.1 (ih hchain.2.2)

/-- If the terminal value is unimodular, every finite Schur approximant has
unimodular boundary values. -/
theorem schurApproximation_norm_eq_one {f : ℂ → ℂ} {u z : ℂ} {N : ℕ}
    (hchain : SchurChain f N) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖schurApproximation f u N z‖ = 1 := by
  induction N generalizing f with
  | zero => simpa using hu
  | succ N ih =>
      exact reverseSchur_norm_eq_one hchain.2.1 hz (ih hchain.2.2)

/-- A finite reverse chain is contractive on the closed unit disc. -/
theorem reverseSchurList_norm_le_one {as : List ℂ} {z : ℂ} {f : ℂ → ℂ}
    (has : ∀ a ∈ as, ‖a‖ < 1) (hz : ‖z‖ ≤ 1) (hf : ‖f z‖ ≤ 1) :
    ‖reverseSchurList as f z‖ ≤ 1 := by
  induction as generalizing f with
  | nil => simpa
  | cons a as ih =>
      simp only [reverseSchurList_cons]
      exact reverseSchur_norm_le_one (has a (by simp)) hz
        (ih (fun b hb => has b (by simp [hb])) hf)

/-- A finite reverse chain with a unimodular terminal value has modulus one
on the unit circle: this is the boundary-modulus property of the resulting
finite Blaschke product. -/
theorem reverseSchurList_norm_eq_one {as : List ℂ} {z : ℂ} {f : ℂ → ℂ}
    (has : ∀ a ∈ as, ‖a‖ < 1) (hz : ‖z‖ = 1) (hf : ‖f z‖ = 1) :
    ‖reverseSchurList as f z‖ = 1 := by
  induction as generalizing f with
  | nil => simpa
  | cons a as ih =>
      simp only [reverseSchurList_cons]
      exact reverseSchur_norm_eq_one (has a (by simp)) hz
        (ih (fun b hb => has b (by simp [hb])) hf)

/-- Consequently every `schurTruncation` with strict Schur parameters is
contractive on the closed unit disc. -/
theorem schurTruncation_norm_le_one {gamma : ℕ → ℂ} {u z : ℂ} {N : ℕ}
    (hgamma : ∀ j < N, ‖gamma j‖ < 1) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖schurTruncation gamma u N z‖ ≤ 1 := by
  have has : ∀ a ∈ List.ofFn (fun j : Fin N => gamma j), ‖a‖ < 1 := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact hgamma j j.isLt
  exact reverseSchurList_norm_le_one has hz (by simpa using hu)

/-- With a unimodular terminal value, `schurTruncation` has unimodular
boundary values. -/
theorem schurTruncation_norm_eq_one {gamma : ℕ → ℂ} {u z : ℂ} {N : ℕ}
    (hgamma : ∀ j < N, ‖gamma j‖ < 1) (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) :
    ‖schurTruncation gamma u N z‖ = 1 := by
  have has : ∀ a ∈ List.ofFn (fun j : Fin N => gamma j), ‖a‖ < 1 := by
    intro a ha
    rw [List.mem_ofFn] at ha
    obtain ⟨j, rfl⟩ := ha
    exact hgamma j j.isLt
  exact reverseSchurList_norm_eq_one has hz (by simpa using hu)

/-- Exact difference formula for two reverse steps with the same Schur
parameter.  It is the algebraic reason that every reverse step adds a zero at
the origin. -/
theorem reverseSchur_sub_identity (a z : ℂ) (f g : ℂ → ℂ)
    (hfden : 1 + conj a * (z * f z) ≠ 0)
    (hgden : 1 + conj a * (z * g z) ≠ 0) :
    reverseSchur a f z - reverseSchur a g z =
      z * ((1 : ℂ) - Complex.normSq a) * (f z - g z) /
        ((1 + conj a * (z * f z)) * (1 + conj a * (z * g z))) := by
  rw [reverseSchur, reverseSchur, diskAutomorphismInv, diskAutomorphismInv]
  rw [div_sub_div _ _ hfden hgden]
  congr 1
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-- A reverse step preserves analyticity at the origin. -/
theorem reverseSchur_analyticAt (a : ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (reverseSchur a f) 0 := by
  unfold reverseSchur diskAutomorphismInv
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · simp

/-- Finite reverse chains preserve analyticity at the origin. -/
theorem reverseSchurList_analyticAt (as : List ℂ) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (reverseSchurList as f) 0 := by
  induction as with
  | nil => simpa
  | cons a as ih => exact reverseSchur_analyticAt a ih

/-- Applying the same reverse step to two analytic functions raises the
order of their difference at the origin by at least one. -/
theorem reverseSchur_order_succ (a : ℂ) {f g : ℂ → ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hn : (n : ℕ∞) ≤ analyticOrderAt (f - g) 0) :
    ((n + 1 : ℕ) : ℕ∞) ≤
      analyticOrderAt (reverseSchur a f - reverseSchur a g) 0 := by
  have hfg : AnalyticAt ℂ (f - g) 0 := hf.sub hg
  obtain ⟨h, hh, heq⟩ := (natCast_le_analyticOrderAt hfg).mp hn
  let df : ℂ → ℂ := fun z => 1 + conj a * (z * f z)
  let dg : ℂ → ℂ := fun z => 1 + conj a * (z * g z)
  have hdf : AnalyticAt ℂ df 0 := by
    dsimp [df]
    fun_prop
  have hdg : AnalyticAt ℂ dg 0 := by
    dsimp [dg]
    fun_prop
  have hdf0 : df 0 ≠ 0 := by simp [df]
  have hdg0 : dg 0 ≠ 0 := by simp [dg]
  have hquot : AnalyticAt ℂ
      (fun z => ((1 : ℂ) - Complex.normSq a) * h z / (df z * dg z)) 0 := by
    apply AnalyticAt.div
    · exact (analyticAt_const.mul hh)
    · exact hdf.mul hdg
    · simp [df, dg]
  rw [natCast_le_analyticOrderAt
    ((reverseSchur_analyticAt a hf).sub (reverseSchur_analyticAt a hg))]
  refine ⟨fun z => ((1 : ℂ) - Complex.normSq a) * h z / (df z * dg z), hquot, ?_⟩
  filter_upwards [heq, hdf.continuousAt.eventually_ne hdf0,
    hdg.continuousAt.eventually_ne hdg0] with z hz hdfz hdgz
  have hid := reverseSchur_sub_identity a z f g (by simpa [df] using hdfz)
    (by simpa [dg] using hdgz)
  change reverseSchur a f z - reverseSchur a g z = _
  rw [hid, show f z - g z = (z - 0) ^ n • h z by
    simpa only [Pi.sub_apply] using hz]
  simp only [sub_zero, smul_eq_mul, pow_succ]
  ring

/-- Reversing a list of parameters raises the zero order by the length of
the list. -/
theorem reverseSchurList_order_add (as : List ℂ) {f g : ℂ → ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hn : (n : ℕ∞) ≤ analyticOrderAt (f - g) 0) :
    ((n + as.length : ℕ) : ℕ∞) ≤
      analyticOrderAt (reverseSchurList as f - reverseSchurList as g) 0 := by
  induction as with
  | nil => simpa using hn
  | cons a as ih =>
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        reverseSchur_order_succ a
          (reverseSchurList_analyticAt as hf)
          (reverseSchurList_analyticAt as hg) ih

/-- The first `as.length` Taylor coefficients of two reverse chains with the
same parameter list agree, independently of their analytic terminal
functions.  Coefficients are expressed by iterated derivatives at zero. -/
theorem reverseSchurList_iteratedDeriv_eq (as : List ℂ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) {i : ℕ}
    (hi : i < as.length) :
    iteratedDeriv i (reverseSchurList as f) 0 =
      iteratedDeriv i (reverseSchurList as g) 0 := by
  have hF := reverseSchurList_analyticAt as hf
  have hG := reverseSchurList_analyticAt as hg
  have horder : (as.length : ℕ∞) ≤
      analyticOrderAt (reverseSchurList as f - reverseSchurList as g) 0 := by
    simpa using reverseSchurList_order_add as hf hg (n := 0) (by simp)
  have hzero :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hF.sub hG)).mp horder i hi
  change iteratedDeriv i
    (fun z => reverseSchurList as f z - reverseSchurList as g z) 0 = 0 at hzero
  rw [iteratedDeriv_fun_sub hF.contDiffAt hG.contDiffAt] at hzero
  exact sub_eq_zero.mp hzero

/-- In particular, changing the terminal unimodular constant of an order-`N`
Schur truncation cannot change any Taylor coefficient of index `< N`. -/
theorem schurTruncation_iteratedDeriv_eq (gamma : ℕ → ℂ) (u v : ℂ)
    {N i : ℕ} (hi : i < N) :
    iteratedDeriv i (schurTruncation gamma u N) 0 =
      iteratedDeriv i (schurTruncation gamma v N) 0 := by
  apply reverseSchurList_iteratedDeriv_eq
    (List.ofFn fun j : Fin N => gamma j) (analyticAt_const)
    (analyticAt_const) (by simpa using hi)

/-- Vanishing to order `n+1` gives the little-oh hypothesis required by the
generalized Schwarz lemma. -/
theorem isLittleO_pow_of_analyticOrder_succ {h : ℂ → ℂ} {n : ℕ}
    (hh : AnalyticAt ℂ h 0)
    (hn : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt h 0) :
    (fun z => h z - h 0) =o[𝓝 0] (fun z : ℂ => z ^ n) := by
  obtain ⟨k, hk, heq⟩ := (natCast_le_analyticOrderAt hh).mp hn
  have hzero : h 0 = 0 := by
    have hz := heq.self_of_nhds
    simpa using hz
  have hpow : (fun z : ℂ => z ^ (n + 1)) =o[𝓝 0] (fun z : ℂ => z ^ n) :=
    isLittleO_pow_pow (Nat.lt_succ_self n)
  have hkO : k =O[𝓝 0] (fun _ : ℂ => (1 : ℂ)) :=
    hk.continuousAt.isBigO_one ℂ
  refine (hpow.mul_isBigO hkO).congr' ?_ ?_
  · filter_upwards [heq] with z hz
    simp only [hzero, sub_zero]
    simpa only [sub_zero, smul_eq_mul] using hz.symm
  · exact Eventually.of_forall fun z => by simp

/-- Quantitative generalized Schwarz estimate for two Schur functions whose
difference vanishes to order `N`. -/
theorem norm_sub_le_two_mul_pow_of_analyticOrder {f g : ℂ → ℂ} {N : ℕ}
    (hf : IsSchurFunction f) (hg : IsSchurFunction g)
    (horder : (N : ℕ∞) ≤ analyticOrderAt (f - g) 0)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z - g z‖ ≤ 2 * ‖z‖ ^ N := by
  cases N with
  | zero =>
      simp only [pow_zero, mul_one]
      calc
        ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add
          (by simpa only [mem_closedBall_zero_iff] using
            hf.2 (mem_ball_zero_iff.mpr hz))
          (by simpa only [mem_closedBall_zero_iff] using
            hg.2 (mem_ball_zero_iff.mpr hz))
        _ = 2 := by norm_num
  | succ n =>
      let h : ℂ → ℂ := f - g
      have hhan : AnalyticAt ℂ h 0 :=
        (hf.1.analyticAt (ball_mem_nhds 0 (by norm_num))).sub
          (hg.1.analyticAt (ball_mem_nhds 0 (by norm_num)))
      have hlittle : (fun w => h w - h 0) =o[𝓝 0] (fun w : ℂ => w ^ n) :=
        isLittleO_pow_of_analyticOrder_succ hhan (by simpa [h] using horder)
      have hzero : h 0 = 0 := by
        have hpos : (0 : ℕ∞) < (n + 1 : ℕ) := by simp
        exact apply_eq_zero_of_analyticOrderAt_ne_zero
          (ne_of_gt (hpos.trans_le (by simpa [h] using horder)))
      have hdiff : DifferentiableOn ℂ h (ball 0 1) := hf.1.sub hg.1
      have hmaps : MapsTo h (ball 0 1) (closedBall 0 2) := by
        intro w hw
        rw [mem_closedBall_zero_iff]
        change ‖f w - g w‖ ≤ 2
        calc
          ‖f w - g w‖ ≤ ‖f w‖ + ‖g w‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add
            (by simpa only [mem_closedBall_zero_iff] using hf.2 hw)
            (by simpa only [mem_closedBall_zero_iff] using hg.2 hw)
          _ = 2 := by norm_num
      have hlittle' : (fun w => h w - h 0) =o[𝓝 0]
          (fun w : ℂ => ‖w - 0‖ ^ n) := by
        have := isLittleO_norm_right.mpr hlittle
        simpa [norm_pow] using this
      have hs := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
        (f := h) (c := 0) (z := z) (R₁ := 1) (R₂ := 2) hdiff
        (by simpa [hzero] using hmaps) hlittle' (mem_ball_zero_iff.mpr hz)
      simpa [h, hzero, dist_eq_norm, Nat.succ_eq_add_one] using hs

/-- The coefficient-order estimate implies uniform convergence on every
closed subdisc `‖z‖ ≤ r < 1`. -/
theorem tendstoUniformlyOn_closedBall_of_analyticOrder
    {b : ℕ → ℂ → ℂ} {q : ℂ → ℂ}
    (hb : ∀ N, IsSchurFunction (b N)) (hq : IsSchurFunction q)
    (horder : ∀ N : ℕ, (N : ℕ∞) ≤ analyticOrderAt (b N - q) 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn b q atTop (closedBall 0 r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp : Tendsto (fun N : ℕ => 2 * r ^ N) atTop (𝓝 0) := by
    convert tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨by linarith, hr1⟩)) using 1
    simp
  filter_upwards [(tendsto_order.1 hp).2 ε hε] with N hN z hz
  rw [dist_eq_norm, norm_sub_rev]
  calc
    ‖b N z - q z‖ ≤ 2 * ‖z‖ ^ N :=
      norm_sub_le_two_mul_pow_of_analyticOrder (hb N) hq (horder N)
        ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
    _ ≤ 2 * r ^ N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) N) (by norm_num)
    _ < ε := hN

/-- The function at the head of a finite Schur chain is itself a Schur
function. -/
theorem SchurChain.isSchur {f : ℂ → ℂ} {N : ℕ} (h : SchurChain f N) :
    IsSchurFunction f := by
  cases N with
  | zero => exact h
  | succ N => exact h.1

/-- The tail of a nonempty Schur chain is the chain of the forward Schur
transform. -/
theorem SchurChain.tail {f : ℂ → ℂ} {N : ℕ} (h : SchurChain f (N + 1)) :
    SchurChain (schurStep f) N :=
  h.2.2

/-- Every parameter occurring at the head of a nonempty Schur chain is
strictly inside the unit disc. -/
theorem SchurChain.norm_zero_lt_one {f : ℂ → ℂ} {N : ℕ}
    (h : SchurChain f (N + 1)) : ‖f 0‖ < 1 :=
  h.2.1

/-- Replacing the `N`-th Schur iterate by any contractive constant changes
the original function only in Taylor order `N` and higher. -/
theorem schurApproximation_order {f : ℂ → ℂ} {u : ℂ} {N : ℕ}
    (hchain : SchurChain f N) (hu : ‖u‖ ≤ 1) :
    (N : ℕ∞) ≤ analyticOrderAt (schurApproximation f u N - f) 0 := by
  induction N generalizing f with
  | zero => exact bot_le
  | succ N ih =>
      have hf : IsSchurFunction f := hchain.isSchur
      have hstrict : ‖f 0‖ < 1 := hchain.norm_zero_lt_one
      have htail : SchurChain (schurStep f) N := hchain.tail
      have hstep : IsSchurFunction (schurStep f) :=
        schurStep_isSchur hf hstrict
      have happ : IsSchurFunction
          (schurApproximation (schurStep f) u N) :=
        schurApproximation_isSchur htail hu
      have hraised := reverseSchur_order_succ (f 0)
        (happ.1.analyticAt (ball_mem_nhds 0 (by norm_num)))
        (hstep.1.analyticAt (ball_mem_nhds 0 (by norm_num)))
        (ih htail)
      have heq :
          schurApproximation f u (N + 1) - f =ᶠ[𝓝 0]
            reverseSchur (f 0) (schurApproximation (schurStep f) u N) -
              reverseSchur (f 0) (schurStep f) := by
        filter_upwards [ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1)] with z hz
        change reverseSchur (f 0) (schurApproximation (schurStep f) u N) z -
            f z =
          reverseSchur (f 0) (schurApproximation (schurStep f) u N) z -
            reverseSchur (f 0) (schurStep f) z
        rw [reverseSchur_schurStep hf hstrict (mem_ball_zero_iff.mp hz)]
      rw [analyticOrderAt_congr heq]
      simpa only [Nat.cast_add, Nat.cast_one] using hraised

/-- The first `N` Taylor coefficients of the order-`N` Schur approximant
agree exactly with those of the original function. -/
theorem schurApproximation_iteratedDeriv_eq {f : ℂ → ℂ} {u : ℂ} {N i : ℕ}
    (hchain : SchurChain f N) (hu : ‖u‖ ≤ 1) (hi : i < N) :
    iteratedDeriv i (schurApproximation f u N) 0 = iteratedDeriv i f 0 := by
  have happ := schurApproximation_isSchur hchain hu
  have hf := hchain.isSchur
  have hdiff : AnalyticAt ℂ (schurApproximation f u N - f) 0 :=
    (happ.1.analyticAt (ball_mem_nhds 0 (by norm_num))).sub
      (hf.1.analyticAt (ball_mem_nhds 0 (by norm_num)))
  have hzero :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdiff).mp
      (schurApproximation_order hchain hu) i hi
  change iteratedDeriv i
    (fun z => schurApproximation f u N z - f z) 0 = 0 at hzero
  rw [iteratedDeriv_fun_sub
    (happ.1.analyticAt (ball_mem_nhds 0 (by norm_num))).contDiffAt
    (hf.1.analyticAt (ball_mem_nhds 0 (by norm_num))).contDiffAt] at hzero
  exact sub_eq_zero.mp hzero

/-- Explicit pointwise error for the Schur approximant on the open unit
disc. -/
theorem schurApproximation_error {f : ℂ → ℂ} {u z : ℂ} {N : ℕ}
    (hchain : SchurChain f N) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ < 1) :
    ‖schurApproximation f u N z - f z‖ ≤ 2 * ‖z‖ ^ N :=
  norm_sub_le_two_mul_pow_of_analyticOrder
    (schurApproximation_isSchur hchain hu) hchain.isSchur
    (schurApproximation_order hchain hu) hz

/-- Any sequence of finite Schur approximants whose terminal constants stay
in the closed unit disc converges uniformly to the original Schur function on
every closed subdisc. -/
theorem schurApproximation_tendstoUniformlyOn_closedBall
    {f : ℂ → ℂ} {u : ℕ → ℂ}
    (hchain : ∀ N, SchurChain f N) (hu : ∀ N, ‖u N‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun N => schurApproximation f (u N) N) f atTop
      (closedBall 0 r) := by
  apply tendstoUniformlyOn_closedBall_of_analyticOrder
  · intro N
    exact schurApproximation_isSchur (hchain N) (hu N)
  · exact (hchain 0).isSchur
  · intro N
    exact schurApproximation_order (hchain N) (hu N)
  · exact hr0
  · exact hr1

/-- Choosing terminal value `1` gives the standard finite Blaschke
approximants: every boundary value has modulus one. -/
theorem schurApproximation_one_norm_eq_one {f : ℂ → ℂ} {z : ℂ} {N : ℕ}
    (hchain : SchurChain f N) (hz : ‖z‖ = 1) :
    ‖schurApproximation f 1 N z‖ = 1 :=
  schurApproximation_norm_eq_one hchain (by norm_num) hz

/-- The standard unimodular-terminal finite Blaschke approximants converge
locally uniformly throughout the unit disc. -/
theorem schurApproximation_one_tendstoUniformlyOn_closedBall
    {f : ℂ → ℂ} (hchain : ∀ N, SchurChain f N)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun N => schurApproximation f 1 N) f atTop
      (closedBall 0 r) := by
  apply schurApproximation_tendstoUniformlyOn_closedBall hchain
    (u := fun _ => 1)
  · intro N
    norm_num
  · exact hr0
  · exact hr1

end CrouzeixFormalization
