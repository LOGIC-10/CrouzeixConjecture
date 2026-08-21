import CrouzeixFormalization.BoundaryFiberKernel
import CrouzeixFormalization.BlaschkeFiberPolynomial
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

/-!
# Global circle facts for finite Blaschke products

This module develops the global analytic input needed by the finite-fiber
boundary kernel.  It keeps fiber assertions invariant under permutations:
the map itself, its positive angular derivative, and weighted pushforward
integrals are primary; a numbered collection of sheets is secondary.
-/

noncomputable section

open scoped ComplexConjugate Real
open MeasureTheory Metric Set

namespace CrouzeixFormalization

universe u

/-! ## Exact finite-fiber bookkeeping -/

namespace FiniteFiberEnumeration

/-- An enumeration identifies `Fin d` with the set-theoretic fiber.  This
packages the three defining fields into the exact cardinality statement that
is used by the boundary-kernel construction. -/
def equivFiber {Z : Type u} {boundaryMap : Z → Circle} {d : ℕ}
    (cover : FiniteFiberEnumeration boundaryMap d) (alpha : Circle) :
    Fin d ≃ {z : Z // boundaryMap z = alpha} where
  toFun j := ⟨cover.sheet alpha j, cover.mapsTo alpha j⟩
  invFun z := Classical.choose (cover.exhaustive alpha z.1 z.2)
  left_inv j := cover.injective alpha (Classical.choose_spec
    (cover.exhaustive alpha (cover.sheet alpha j) (cover.mapsTo alpha j)))
  right_inv z := Subtype.ext (Classical.choose_spec
    (cover.exhaustive alpha z.1 z.2))

/-- Consequently every enumerated fiber has set cardinality exactly `d`. -/
theorem fiber_ncard {Z : Type u} {boundaryMap : Z → Circle} {d : ℕ}
    (cover : FiniteFiberEnumeration boundaryMap d) (alpha : Circle) :
    Set.ncard {z : Z | boundaryMap z = alpha} = d := by
  rw [← Nat.card_coe_set_eq]
  calc
    Nat.card {z : Z // boundaryMap z = alpha} = Nat.card (Fin d) :=
      Nat.card_congr (cover.equivFiber alpha).symm
    _ = d := by simp

/-- A positive-degree enumerated boundary map is surjective. -/
theorem surjective {Z : Type u} {boundaryMap : Z → Circle} {d : ℕ}
    [NeZero d] (cover : FiniteFiberEnumeration boundaryMap d) :
    Function.Surjective boundaryMap := by
  intro alpha
  let j : Fin d := ⟨0, NeZero.pos d⟩
  exact ⟨cover.sheet alpha j, cover.mapsTo alpha j⟩

end FiniteFiberEnumeration

/-- Finite fibers of the right cardinality canonically yield an enumeration.
No ordering of the roots is used; the construction is invariant under any
permutation of `Fin d`. -/
noncomputable def finiteFiberEnumerationOfFiniteNcard
    {Z : Type u} (boundaryMap : Z → Circle) (d : ℕ)
    (hfinite : ∀ alpha : Circle, Set.Finite {z : Z | boundaryMap z = alpha})
    (hcard : ∀ alpha : Circle, Set.ncard {z : Z | boundaryMap z = alpha} = d) :
    FiniteFiberEnumeration boundaryMap d := by
  let fiberEquiv (alpha : Circle) :
      Fin d ≃ {z : Z // boundaryMap z = alpha} := by
    letI : Fintype {z : Z // boundaryMap z = alpha} := (hfinite alpha).fintype
    have hc : Fintype.card {z : Z // boundaryMap z = alpha} = d := by
      calc
        Fintype.card {z : Z // boundaryMap z = alpha} =
            Nat.card {z : Z // boundaryMap z = alpha} :=
          Nat.card_eq_fintype_card.symm
        _ = Set.ncard {z : Z | boundaryMap z = alpha} :=
          Nat.card_coe_set_eq _
        _ = d := hcard alpha
    exact (Fintype.equivFinOfCardEq hc).symm
  exact
    { sheet := fun alpha j ↦ (fiberEquiv alpha j).1
      mapsTo := fun alpha j ↦ (fiberEquiv alpha j).2
      injective := by
        intro alpha j k hjk
        apply (fiberEquiv alpha).injective
        exact Subtype.ext hjk
      exhaustive := by
        intro alpha z hz
        exact ⟨(fiberEquiv alpha).symm ⟨z, hz⟩,
          congrArg Subtype.val ((fiberEquiv alpha).apply_symm_apply ⟨z, hz⟩)⟩ }

/-! ## Continuity and absence of critical boundary points -/

/-- A single admissible Blaschke factor is continuous on `Circle`. -/
theorem continuous_blaschkeFactor_circle {a : ℂ} (ha : ‖a‖ < 1) :
    Continuous (fun z : Circle ↦ blaschkeFactor a (z : ℂ)) := by
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro z
    exact blaschke_denominator_ne_zero ha (by simp)

/-- The concrete circle-valued finite Blaschke boundary map is continuous. -/
theorem continuous_finiteBlaschkeCircleMap {q : ℕ} (c : Circle)
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    Continuous (finiteBlaschkeCircleMap c a ha) := by
  apply Continuous.subtype_mk
  unfold finiteBlaschke
  apply Continuous.mul continuous_const
  apply continuous_finset_prod
  intro i hi
  exact continuous_blaschkeFactor_circle (ha i)

/-- A nonconstant finite Blaschke product has no critical point on the unit
circle.  This is the analytic source of simplicity of every boundary fiber. -/
theorem deriv_finiteBlaschke_circle_ne_zero {q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) (z : Circle) :
    deriv (finiteBlaschke c a) (z : ℂ) ≠ 0 := by
  have hderiv := finiteBlaschke_derivative_circle c a ha z
  have hweight : (finiteBlaschkeWeight a (z : ℂ) : ℂ) ≠ 0 := by
    exact_mod_cast (finiteBlaschkeWeight_pos a ha z).ne'
  have hvalue : finiteBlaschke c a (z : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_finiteBlaschke_circle c a ha z]; exact one_ne_zero)
  have hproduct :
      deriv (finiteBlaschke c a) (z : ℂ) * (z : ℂ) ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero hweight hvalue
  exact (mul_ne_zero_iff.mp hproduct).1

/-! ## The concrete finite Blaschke covering fibers -/

/-- The polynomial root enumeration gives an actual enumeration of every
fiber of the circle-valued Blaschke map.  The enumeration is only pointwise;
no false global continuity of numbered sheets is asserted. -/
noncomputable def finiteBlaschkeFiberEnumeration {q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q where
  sheet alpha j := finiteBlaschkeFiberRootCircle c alpha a ha j
  mapsTo alpha j := by
    apply Subtype.ext
    exact finiteBlaschke_finiteBlaschkeFiberRootCircle c alpha a ha j
  injective alpha := by
    intro i j hij
    apply finiteBlaschkeFiberRoot_injective c alpha a ha
    change (finiteBlaschkeFiberRootCircle c alpha a ha i : ℂ) =
      (finiteBlaschkeFiberRootCircle c alpha a ha j : ℂ)
    exact congrArg (fun z : Circle ↦ (z : ℂ)) hij
  exhaustive alpha z hz := by
    have hz' : finiteBlaschke c a (z : ℂ) = (alpha : ℂ) :=
      congrArg Subtype.val hz
    obtain ⟨j, hj⟩ := finiteBlaschkeFiberRoot_exhaustive c alpha a ha z hz'
    exact ⟨j, Subtype.ext hj⟩

/-- Every admissible nonconstant finite Blaschke boundary map is onto. -/
theorem finiteBlaschkeCircleMap_surjective {q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    Function.Surjective (finiteBlaschkeCircleMap c a ha) :=
  (finiteBlaschkeFiberEnumeration c a ha).surjective

/-- Every circle fiber contains exactly `q` distinct points. -/
theorem finiteBlaschkeCircleMap_fiber_ncard {q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (alpha : Circle) :
    Set.ncard {z : Circle | finiteBlaschkeCircleMap c a ha z = alpha} = q :=
  (finiteBlaschkeFiberEnumeration c a ha).fiber_ncard alpha

/-- In particular, every circle fiber is a finite set. -/
theorem finiteBlaschkeCircleMap_fiber_finite {q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (alpha : Circle) :
    Set.Finite {z : Circle | finiteBlaschkeCircleMap c a ha z = alpha} := by
  rw [← Set.finite_coe_iff]
  exact Finite.of_equiv (Fin q)
    ((finiteBlaschkeFiberEnumeration c a ha).equivFiber alpha)

/-! ## Haar measure and circle averages -/

/-- The `circleHaar` integral of an ambient function is its normalized unit
circle average. -/
theorem integral_circleHaar_coe_eq_circleAverage
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℂ → G) :
    ∫ z : Circle, f (z : ℂ) ∂circleHaar = Real.circleAverage f 0 1 := by
  rw [integral_circleHaar_eq_addCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0]
  rw [Real.circleAverage]
  congr 1
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro t ht
  change f (AddCircle.toCircle (t : AddCircle (2 * Real.pi)) : ℂ) =
    f (circleMap 0 1 t)
  rw [AddCircle.toCircle_apply_mk]
  simp [circleMap, Circle.coe_exp]

/-! ## The angular weight has the correct total mass -/

/-- The holomorphic Herglotz function whose boundary real part is the
single-factor angular derivative. -/
def blaschkeHerglotz (a z : ℂ) : ℂ :=
  (1 + star a * z) / (1 - star a * z)

/-- On the unit circle, the Poisson/Blaschke weight is the real part of its
Herglotz function. -/
theorem blaschkeWeight_eq_re_blaschkeHerglotz (a : ℂ) (z : Circle) :
    blaschkeWeight a (z : ℂ) =
      Complex.re (blaschkeHerglotz a (z : ℂ)) := by
  rw [blaschkeHerglotz, Complex.div_re, ← add_div]
  have hnum :
      (1 + star a * (z : ℂ)).re * (1 - star a * (z : ℂ)).re +
          (1 + star a * (z : ℂ)).im * (1 - star a * (z : ℂ)).im =
        1 - ‖a‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hidentity (b : ℂ) :
        (1 + b).re * (1 - b).re + (1 + b).im * (1 - b).im =
          1 - Complex.normSq b := by
      simp [Complex.normSq_apply]
      ring
    calc
      (1 + star a * (z : ℂ)).re * (1 - star a * (z : ℂ)).re +
            (1 + star a * (z : ℂ)).im * (1 - star a * (z : ℂ)).im =
          1 - Complex.normSq (star a * (z : ℂ)) :=
            hidentity (star a * (z : ℂ))
      _ = 1 - Complex.normSq a := by
        simp [Complex.normSq_mul, Complex.normSq_conj]
  have hden :
      Complex.normSq (1 - star a * (z : ℂ)) = ‖(z : ℂ) - a‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, ← circle_sub_norm_eq_denominator_norm a z]
  rw [hnum, hden]
  rfl

/-- The Herglotz function has unit mean on the unit circle. -/
theorem circleAverage_blaschkeHerglotz {a : ℂ} (ha : ‖a‖ < 1) :
    Real.circleAverage (blaschkeHerglotz a) 0 1 = 1 := by
  have hcontinuous : ContinuousOn (blaschkeHerglotz a) (closedBall 0 |(1 : ℝ)|) := by
    unfold blaschkeHerglotz
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      apply blaschke_denominator_ne_zero ha
      simpa [mem_closedBall, dist_zero_right] using hz
  have hdifferentiable : ∀ z ∈ ball (0 : ℂ) |(1 : ℝ)| \ (∅ : Set ℂ),
      DifferentiableAt ℂ (blaschkeHerglotz a) z := by
    intro z hz
    unfold blaschkeHerglotz
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · apply blaschke_denominator_ne_zero ha
      have hzlt : ‖z‖ < 1 := by
        simpa [mem_ball, dist_zero_right] using hz.1
      exact hzlt.le
  have hmean := circleAverage_of_differentiable_on_off_countable
    (s := (∅ : Set ℂ)) countable_empty hcontinuous hdifferentiable
  simpa [blaschkeHerglotz] using hmean

/-- The boundary weight of one factor is continuous. -/
theorem continuous_blaschkeWeight_circle {a : ℂ} (ha : ‖a‖ < 1) :
    Continuous (fun z : Circle ↦ blaschkeWeight a (z : ℂ)) := by
  unfold blaschkeWeight
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro z
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (circle_ne_blaschke_zero ha z)))

/-- Each positive angular-derivative summand has normalized Haar mass one. -/
theorem integral_blaschkeWeight_circleHaar {a : ℂ} (ha : ‖a‖ < 1) :
    ∫ z : Circle, blaschkeWeight a (z : ℂ) ∂circleHaar = 1 := by
  rw [integral_circleHaar_coe_eq_circleAverage]
  have hcircleIntegrable : CircleIntegrable (blaschkeHerglotz a) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    unfold blaschkeHerglotz
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro z hz
      apply blaschke_denominator_ne_zero ha
      have hznorm : ‖z‖ = 1 := by
        simpa [mem_sphere, dist_zero_right] using hz
      exact hznorm.le
  calc
    Real.circleAverage (blaschkeWeight a) 0 1 =
        Real.circleAverage (fun z ↦ Complex.re (blaschkeHerglotz a z)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      let ζ : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
      exact blaschkeWeight_eq_re_blaschkeHerglotz a ζ
    _ = Complex.re (Real.circleAverage (blaschkeHerglotz a) 0 1) := by
      simpa only [Function.comp_apply] using
        Complex.reCLM.circleAverage_comp_comm hcircleIntegrable
    _ = 1 := by rw [circleAverage_blaschkeHerglotz ha]; simp

/-- A degree-`q` finite Blaschke product has total angular mass exactly `q`. -/
theorem integral_finiteBlaschkeWeight_circleHaar {q : ℕ}
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    ∫ z : Circle, finiteBlaschkeWeight a (z : ℂ) ∂circleHaar = q := by
  unfold finiteBlaschkeWeight
  rw [integral_finset_sum]
  · calc
      ∑ i : Fin q, ∫ z : Circle, blaschkeWeight (a i) (z : ℂ) ∂circleHaar =
          ∑ _i : Fin q, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_blaschkeWeight_circleHaar (ha i)]
      _ = q := by simp
  · intro i hi
    simpa only [integrableOn_univ] using
      (continuous_blaschkeWeight_circle (ha i)).continuousOn.integrableOn_compact
        (isCompact_univ : IsCompact (Set.univ : Set Circle))

/-! ## Fourier form of the weighted pushforward formula -/

/-- The explicit holomorphic formula for the derivative of a finite Blaschke
product.  Naming it separately lets the mean-value theorem see a rational
function rather than the opaque operation `deriv`. -/
def finiteBlaschkeDerivativeFormula {q : ℕ} (c : Circle)
    (a : Fin q → ℂ) (z : ℂ) : ℂ :=
  (c : ℂ) * ∑ i, (∏ j ∈ Finset.univ.erase i, blaschkeFactor (a j) z) *
    ((1 - star (a i) * a i) / (1 - star (a i) * z) ^ 2)

/-- The explicit derivative formula agrees with `deriv` throughout the
closed disk. -/
theorem finiteBlaschkeDerivativeFormula_eq_deriv {q : ℕ} (c : Circle)
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    finiteBlaschkeDerivativeFormula c a z = deriv (finiteBlaschke c a) z := by
  exact (hasDerivAt_finiteBlaschke c a ha hz).deriv.symm

/-- The explicit derivative formula is complex differentiable at every point
of the closed unit disk. -/
theorem differentiableAt_finiteBlaschkeDerivativeFormula {q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ (finiteBlaschkeDerivativeFormula c a) z := by
  have hfac (i : Fin q) :
      DifferentiableAt ℂ (fun w ↦ blaschkeFactor (a i) w) z :=
    (hasDerivAt_blaschkeFactor
      (blaschke_denominator_ne_zero (ha i) hz)).differentiableAt
  have hquot (i : Fin q) : DifferentiableAt ℂ
      (fun w ↦ (1 - star (a i) * a i) /
        (1 - star (a i) * w) ^ 2) z := by
    apply DifferentiableAt.div
    · fun_prop
    · fun_prop
    · exact pow_ne_zero 2 (blaschke_denominator_ne_zero (ha i) hz)
  unfold finiteBlaschkeDerivativeFormula
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro i hi
  apply DifferentiableAt.mul
  · exact DifferentiableAt.fun_finset_prod
      (u := Finset.univ.erase i) (f := fun j w ↦ blaschkeFactor (a j) w)
      (fun j hj ↦ hfac j)
  · exact hquot i

/-- The circle mean of `z B'(z) B(z)^n` is zero.  This is the analytic
cancellation behind every nonconstant Fourier coefficient of the weighted
pushforward. -/
theorem circleAverage_mul_derivativeFormula_pow_eq_zero {q n : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    Real.circleAverage
      (fun z ↦ z * finiteBlaschkeDerivativeFormula c a z *
        finiteBlaschke c a z ^ n) 0 1 = 0 := by
  let g : ℂ → ℂ := fun z ↦ z * finiteBlaschkeDerivativeFormula c a z *
    finiteBlaschke c a z ^ n
  have hdiff : ∀ z : ℂ, ‖z‖ ≤ 1 → DifferentiableAt ℂ g z := by
    intro z hz
    apply DifferentiableAt.mul
    · exact differentiableAt_id.mul
        (differentiableAt_finiteBlaschkeDerivativeFormula c a ha hz)
    · exact ((hasDerivAt_finiteBlaschke c a ha hz).differentiableAt).pow n
  have hcontinuous : ContinuousOn g (closedBall 0 |(1 : ℝ)|) := by
    intro z hz
    apply (hdiff z ?_).continuousAt.continuousWithinAt
    simpa [mem_closedBall, dist_zero_right] using hz
  have hdifferentiable : ∀ z ∈ ball (0 : ℂ) |(1 : ℝ)| \ (∅ : Set ℂ),
      DifferentiableAt ℂ g z := by
    intro z hz
    apply hdiff z
    have hzlt : ‖z‖ < 1 := by
      simpa [mem_ball, dist_zero_right] using hz.1
    exact hzlt.le
  have hmean := circleAverage_of_differentiable_on_off_countable
    (s := (∅ : Set ℂ)) countable_empty hcontinuous hdifferentiable
  simpa [g] using hmean

/-- Every positive nonzero Fourier coefficient of the angularly weighted
pushforward measure vanishes. -/
theorem integral_finiteBlaschkeWeight_mul_pow_circleHaar {q m : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) (hm : 1 ≤ m) :
    ∫ z : Circle,
        (finiteBlaschkeWeight a (z : ℂ) : ℂ) *
          finiteBlaschke c a (z : ℂ) ^ m ∂circleHaar = 0 := by
  change ∫ z : Circle,
    (fun w : ℂ ↦ (finiteBlaschkeWeight a w : ℂ) *
      finiteBlaschke c a w ^ m) (z : ℂ) ∂circleHaar = 0
  refine (integral_circleHaar_coe_eq_circleAverage
    (fun w : ℂ ↦ (finiteBlaschkeWeight a w : ℂ) *
      finiteBlaschke c a w ^ m)).trans ?_
  calc
    Real.circleAverage
        (fun z ↦ (finiteBlaschkeWeight a z : ℂ) *
          finiteBlaschke c a z ^ m) 0 1 =
      Real.circleAverage
        (fun z ↦ z * finiteBlaschkeDerivativeFormula c a z *
          finiteBlaschke c a z ^ (m - 1)) 0 1 := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      let ζ : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
      have hderiv := finiteBlaschke_derivative_circle c a ha ζ
      have hformula := finiteBlaschkeDerivativeFormula_eq_deriv c a ha
        (z := z) (by simpa using le_of_eq hz)
      change (finiteBlaschkeWeight a z : ℂ) * finiteBlaschke c a z ^ m =
        z * finiteBlaschkeDerivativeFormula c a z *
          finiteBlaschke c a z ^ (m - 1)
      change deriv (finiteBlaschke c a) z * z =
        (finiteBlaschkeWeight a z : ℂ) * finiteBlaschke c a z at hderiv
      rw [hformula]
      have hpow : finiteBlaschke c a z ^ m =
          finiteBlaschke c a z * finiteBlaschke c a z ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        ring
      calc
        (finiteBlaschkeWeight a z : ℂ) * finiteBlaschke c a z ^ m =
            ((finiteBlaschkeWeight a z : ℂ) * finiteBlaschke c a z) *
              finiteBlaschke c a z ^ (m - 1) := by rw [hpow]; ring
        _ = (deriv (finiteBlaschke c a) z * z) *
              finiteBlaschke c a z ^ (m - 1) := by rw [hderiv]
        _ = z * deriv (finiteBlaschke c a) z *
              finiteBlaschke c a z ^ (m - 1) := by ring
    _ = 0 := circleAverage_mul_derivativeFormula_pow_eq_zero c a ha

/-- The conjugate nonzero Fourier coefficients vanish as well. -/
theorem integral_finiteBlaschkeWeight_mul_conjPow_circleHaar {q m : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) (hm : 1 ≤ m) :
    ∫ z : Circle,
        (finiteBlaschkeWeight a (z : ℂ) : ℂ) *
          star (finiteBlaschke c a (z : ℂ)) ^ m ∂circleHaar = 0 := by
  calc
    ∫ z : Circle,
        (finiteBlaschkeWeight a (z : ℂ) : ℂ) *
          star (finiteBlaschke c a (z : ℂ)) ^ m ∂circleHaar =
      ∫ z : Circle, star
        ((finiteBlaschkeWeight a (z : ℂ) : ℂ) *
          finiteBlaschke c a (z : ℂ) ^ m) ∂circleHaar := by
        congr 1
        funext z
        simp
    _ = star (∫ z : Circle,
        (finiteBlaschkeWeight a (z : ℂ) : ℂ) *
          finiteBlaschke c a (z : ℂ) ^ m ∂circleHaar) :=
      integral_conj
    _ = 0 := by rw [integral_finiteBlaschkeWeight_mul_pow_circleHaar c a ha hm]; simp

/-! ## The invariant weighted pushforward measure -/

/-- The finite Blaschke angular measure `kappa(z) d z`. -/
def finiteBlaschkeAngularMeasure {q : ℕ} (a : Fin q → ℂ) : Measure Circle :=
  circleHaar.withDensity
    (fun z ↦ ENNReal.ofReal (finiteBlaschkeWeight a (z : ℂ)))

/-- The total angular weight is continuous on the circle. -/
theorem continuous_finiteBlaschkeWeight_circle {q : ℕ}
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    Continuous (fun z : Circle ↦ finiteBlaschkeWeight a (z : ℂ)) := by
  unfold finiteBlaschkeWeight
  apply continuous_finset_sum
  intro i hi
  exact continuous_blaschkeWeight_circle (ha i)

/-- Integration against the angular measure is exactly weighted Haar
integration. -/
theorem integral_finiteBlaschkeAngularMeasure {q : ℕ}
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) (g : Circle → ℂ) :
    ∫ z : Circle, g z ∂finiteBlaschkeAngularMeasure a =
      ∫ z : Circle,
        (finiteBlaschkeWeight a (z : ℂ) : ℂ) * g z ∂circleHaar := by
  rw [finiteBlaschkeAngularMeasure,
    integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (finiteBlaschkeWeight_nonneg a ha z)]
    simp [Complex.real_smul]
  · exact ENNReal.measurable_ofReal.comp
      (continuous_finiteBlaschkeWeight_circle a ha).measurable
  · filter_upwards with z
    exact ENNReal.ofReal_lt_top

/-- Vector-valued form of integration against the angular measure.  This is
the form used for operator-valued kernels: the density acts by real scalar
multiplication. -/
theorem integral_finiteBlaschkeAngularMeasure_smul {q : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) (g : Circle → G) :
    ∫ z : Circle, g z ∂finiteBlaschkeAngularMeasure a =
      ∫ z : Circle,
        finiteBlaschkeWeight a (z : ℂ) • g z ∂circleHaar := by
  rw [finiteBlaschkeAngularMeasure,
    integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with z
    rw [ENNReal.toReal_ofReal (finiteBlaschkeWeight_nonneg a ha z)]
  · exact ENNReal.measurable_ofReal.comp
      (continuous_finiteBlaschkeWeight_circle a ha).measurable
  · filter_upwards with z
    exact ENNReal.ofReal_lt_top

/-- The angular measure has total mass exactly the degree. -/
theorem finiteBlaschkeAngularMeasure_apply_univ {q : ℕ}
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    finiteBlaschkeAngularMeasure a Set.univ = q := by
  rw [finiteBlaschkeAngularMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_finiteBlaschkeWeight_circleHaar a ha]
    simp
  · simpa only [integrableOn_univ] using
      (continuous_finiteBlaschkeWeight_circle a ha).continuousOn.integrableOn_compact
        (isCompact_univ : IsCompact (Set.univ : Set Circle))
  · filter_upwards with z
    exact finiteBlaschkeWeight_nonneg a ha z

/-- The angularly weighted image measure under the boundary map. -/
def finiteBlaschkePushforwardMeasure {q : ℕ} (c : Circle)
    (a : Fin q → ℂ) (ha : BlaschkeZeros a) : Measure Circle :=
  Measure.map (finiteBlaschkeCircleMap c a ha) (finiteBlaschkeAngularMeasure a)

/-- The pushforward has the expected total mass `q`. -/
theorem finiteBlaschkePushforwardMeasure_apply_univ {q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    finiteBlaschkePushforwardMeasure c a ha Set.univ = q := by
  rw [finiteBlaschkePushforwardMeasure,
    Measure.map_apply_of_aemeasurable
      (continuous_finiteBlaschkeCircleMap c a ha).aemeasurable MeasurableSet.univ,
    preimage_univ, finiteBlaschkeAngularMeasure_apply_univ a ha]

/-- All natural-power Fourier coefficients of the pushforward are exact:
the constant coefficient is `q`, and every positive coefficient is zero. -/
theorem integral_pow_finiteBlaschkePushforwardMeasure {q m : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    ∫ alpha : Circle, (alpha : ℂ) ^ m
        ∂finiteBlaschkePushforwardMeasure c a ha =
      if m = 0 then q else 0 := by
  rw [finiteBlaschkePushforwardMeasure,
    integral_map (continuous_finiteBlaschkeCircleMap c a ha).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun alpha : Circle ↦ (alpha : ℂ) ^ m)
        (Measure.map (finiteBlaschkeCircleMap c a ha)
          (finiteBlaschkeAngularMeasure a))),
    integral_finiteBlaschkeAngularMeasure a ha]
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, mul_one, if_pos]
    rw [integral_complex_ofReal,
      integral_finiteBlaschkeWeight_circleHaar a ha]
    simp
  · rw [if_neg hm]
    simpa only [coe_finiteBlaschkeCircleMap, Nat.cast_zero] using
      integral_finiteBlaschkeWeight_mul_pow_circleHaar c a ha
        (Nat.one_le_iff_ne_zero.mpr hm)

/-- The conjugate Fourier coefficients of the pushforward obey the same
formula. -/
theorem integral_conjPow_finiteBlaschkePushforwardMeasure {q m : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    ∫ alpha : Circle, star (alpha : ℂ) ^ m
        ∂finiteBlaschkePushforwardMeasure c a ha =
      if m = 0 then q else 0 := by
  rw [finiteBlaschkePushforwardMeasure,
    integral_map (continuous_finiteBlaschkeCircleMap c a ha).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun alpha : Circle ↦ star (alpha : ℂ) ^ m)
        (Measure.map (finiteBlaschkeCircleMap c a ha)
          (finiteBlaschkeAngularMeasure a))),
    integral_finiteBlaschkeAngularMeasure a ha]
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, mul_one, if_pos]
    rw [integral_complex_ofReal,
      integral_finiteBlaschkeWeight_circleHaar a ha]
    simp
  · rw [if_neg hm]
    simpa only [coe_finiteBlaschkeCircleMap, Nat.cast_zero] using
      integral_finiteBlaschkeWeight_mul_conjPow_circleHaar c a ha
        (Nat.one_le_iff_ne_zero.mpr hm)

/-! ## Fourier uniqueness and the exact pushforward identity -/

/-- Integer circle characters as bundled continuous functions. -/
def circleCharacterContinuous (n : ℤ) : C(Circle, ℂ) where
  toFun := circleChar n
  continuous_toFun := by
    unfold circleChar
    exact continuous_subtype_val.zpow₀ n
      (fun alpha : Circle ↦ Or.inl (Circle.coe_ne_zero alpha))

@[simp] theorem circleCharacterContinuous_apply (n : ℤ) (z : Circle) :
    circleCharacterContinuous n z = circleChar n z :=
  rfl

/-- The star subalgebra generated by all integer circle characters. -/
def circleCharacterSubalgebra : StarSubalgebra ℂ C(Circle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range circleCharacterContinuous)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range circleCharacterContinuous) ≤
      star (Algebra.adjoin ℂ (Set.range circleCharacterContinuous))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨n, rfl⟩
    exact Algebra.subset_adjoin ⟨-n, by
      ext z
      simp [circleCharacterContinuous, circleChar, ← Circle.coe_inv_eq_conj]⟩

/-- The character algebra is exactly the linear span of the characters. -/
theorem circleCharacterSubalgebra_toSubmodule :
    Subalgebra.toSubmodule circleCharacterSubalgebra.toSubalgebra =
      Submodule.span ℂ (Set.range circleCharacterContinuous) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_ hx
  · ext z
    simp [circleCharacterContinuous, circleChar]
  · rintro _ _ _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by
      ext z
      exact circleChar_add m n z⟩

/-- The character algebra separates points of the circle. -/
theorem circleCharacterSubalgebra_separatesPoints :
    circleCharacterSubalgebra.SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨circleCharacterContinuous 1,
    Algebra.subset_adjoin ⟨1, rfl⟩, rfl⟩, ?_⟩
  dsimp [circleCharacterContinuous, circleChar]
  exact fun h ↦ hxy (Circle.coe_injective (by simpa using h))

/-- Laurent polynomials are uniformly dense in the continuous complex
functions on `Circle`. -/
theorem circleCharacterSpan_closure_eq_top :
    (Submodule.span ℂ (Set.range circleCharacterContinuous)).topologicalClosure = ⊤ := by
  rw [← circleCharacterSubalgebra_toSubmodule]
  exact congrArg (Subalgebra.toSubmodule ∘ StarSubalgebra.toSubalgebra)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      circleCharacterSubalgebra circleCharacterSubalgebra_separatesPoints)

/-- Integration of continuous functions against a finite measure, bundled as
a continuous complex-linear functional for the uniform norm. -/
noncomputable def continuousMapIntegralCLM (mu : Measure Circle)
    [IsFiniteMeasure mu] : C(Circle, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ z : Circle, f z ∂mu
      map_add' := by
        intro f g
        have hf : Integrable (fun z : Circle ↦ f z) mu := by
          simpa only [integrableOn_univ] using
            f.continuous.continuousOn.integrableOn_compact
              (isCompact_univ : IsCompact (Set.univ : Set Circle))
        have hg : Integrable (fun z : Circle ↦ g z) mu := by
          simpa only [integrableOn_univ] using
            g.continuous.continuousOn.integrableOn_compact
              (isCompact_univ : IsCompact (Set.univ : Set Circle))
        change (∫ z : Circle, f z + g z ∂mu) =
          (∫ z : Circle, f z ∂mu) + ∫ z : Circle, g z ∂mu
        exact integral_add hf hg
      map_smul' := by
        intro r f
        exact integral_smul r f }
    (mu.real Set.univ) (fun f ↦ by
      calc
        ‖∫ z : Circle, f z ∂mu‖ ≤ ‖f‖ * mu.real Set.univ :=
          norm_integral_le_of_norm_le_const
            (ae_of_all mu fun z ↦ ContinuousMap.norm_coe_le_norm f z)
        _ = mu.real Set.univ * ‖f‖ := mul_comm _ _)

@[simp] theorem continuousMapIntegralCLM_apply (mu : Measure Circle)
    [IsFiniteMeasure mu] (f : C(Circle, ℂ)) :
    continuousMapIntegralCLM mu f = ∫ z : Circle, f z ∂mu :=
  rfl

/-- Finite Borel measures on the circle are determined by all of their
integer Fourier coefficients. -/
theorem measure_eq_of_integral_circleChar_eq (mu nu : Measure Circle)
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hchar : ∀ n : ℤ,
      ∫ z : Circle, circleChar n z ∂mu =
        ∫ z : Circle, circleChar n z ∂nu) :
    mu = nu := by
  have hdense : Dense
      (Submodule.span ℂ (Set.range circleCharacterContinuous) : Set C(Circle, ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr
      circleCharacterSpan_closure_eq_top
  have hCLM : continuousMapIntegralCLM mu = continuousMapIntegralCLM nu := by
    apply ContinuousLinearMap.ext_on hdense
    intro f hf
    obtain ⟨n, rfl⟩ := hf
    exact hchar n
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  let fC : C(Circle, ℂ) :=
    ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hc : ∫ z : Circle, fC z ∂mu = ∫ z : Circle, fC z ∂nu := by
    exact congrArg (fun L : C(Circle, ℂ) →L[ℂ] ℂ ↦ L fC) hCLM
  change (∫ z : Circle, ((f z : ℝ) : ℂ) ∂mu) =
    ∫ z : Circle, ((f z : ℝ) : ℂ) ∂nu at hc
  rw [integral_complex_ofReal, integral_complex_ofReal] at hc
  exact Complex.ofReal_injective hc

/-- Complete integer-character formula for the weighted pushforward. -/
theorem integral_circleChar_finiteBlaschkePushforwardMeasure {q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) (n : ℤ) :
    ∫ alpha : Circle, circleChar n alpha
        ∂finiteBlaschkePushforwardMeasure c a ha =
      if n = 0 then q else 0 := by
  cases n with
  | ofNat m =>
      simpa only [Int.ofNat_eq_natCast, circleChar_natCast,
        Int.natCast_eq_zero] using
          integral_pow_finiteBlaschkePushforwardMeasure c a ha (m := m)
  | negSucc m =>
      have hn : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := by omega
      rw [hn]
      simp_rw [circleChar_neg_natCast]
      have hneg : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [if_neg hneg]
      simpa only [circleConj_eq_conj, starRingEnd_apply,
        if_neg (by omega : m + 1 ≠ 0)] using
        integral_conjPow_finiteBlaschkePushforwardMeasure c a ha (m := m + 1)

/-- The degree-scaled Haar measure has the same character formula. -/
theorem integral_circleChar_nsmul_circleHaar (q : ℕ) (n : ℤ) :
    ∫ alpha : Circle, circleChar n alpha ∂(q : ENNReal) • circleHaar =
      if n = 0 then q else 0 := by
  rw [integral_smul_measure, integral_circleChar]
  by_cases hn : n = 0 <;> simp [hn]

/-- **Exact weighted Haar change of variables.**  The pushforward of
`finiteBlaschkeWeight(z) d z` by a degree-`q` finite Blaschke boundary map is
exactly `q` times normalized Haar measure. -/
theorem finiteBlaschkePushforwardMeasure_eq_nsmul_circleHaar {q : ℕ}
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) :
    finiteBlaschkePushforwardMeasure c a ha = (q : ENNReal) • circleHaar := by
  letI : IsFiniteMeasure (finiteBlaschkeAngularMeasure a) :=
    ⟨by rw [finiteBlaschkeAngularMeasure_apply_univ a ha]; exact ENNReal.coe_lt_top⟩
  letI : IsFiniteMeasure (finiteBlaschkePushforwardMeasure c a ha) := by
    unfold finiteBlaschkePushforwardMeasure
    infer_instance
  letI : IsFiniteMeasure ((q : ENNReal) • circleHaar) :=
    circleHaar.smul_finite (by simp)
  apply measure_eq_of_integral_circleChar_eq
  intro n
  rw [integral_circleChar_finiteBlaschkePushforwardMeasure c a ha n,
    integral_circleChar_nsmul_circleHaar q n]

/-- **Invariant weighted change of variables, vector-valued form.**  For any
strongly measurable Banach-valued function, pullback by a degree-`q` finite
Blaschke boundary map and multiplication by its positive angular derivative
multiplies the normalized Haar integral by exactly `q`. -/
theorem integral_finiteBlaschkeWeight_smul_comp_circleHaar {q : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (g : Circle → G) (hg : StronglyMeasurable g) :
    ∫ z : Circle,
        finiteBlaschkeWeight a (z : ℂ) •
          g (finiteBlaschkeCircleMap c a ha z) ∂circleHaar =
      (q : ℝ) • ∫ alpha : Circle, g alpha ∂circleHaar := by
  letI : IsFiniteMeasure (finiteBlaschkeAngularMeasure a) :=
    ⟨by
      rw [finiteBlaschkeAngularMeasure_apply_univ a ha]
      simp⟩
  calc
    ∫ z : Circle,
        finiteBlaschkeWeight a (z : ℂ) •
          g (finiteBlaschkeCircleMap c a ha z) ∂circleHaar =
      ∫ z : Circle, g (finiteBlaschkeCircleMap c a ha z)
          ∂finiteBlaschkeAngularMeasure a :=
        (integral_finiteBlaschkeAngularMeasure_smul a ha
          (fun z ↦ g (finiteBlaschkeCircleMap c a ha z))).symm
    _ = ∫ alpha : Circle, g alpha
          ∂finiteBlaschkePushforwardMeasure c a ha := by
      rw [finiteBlaschkePushforwardMeasure,
        integral_map (continuous_finiteBlaschkeCircleMap c a ha).aemeasurable
          hg.aestronglyMeasurable]
    _ = ∫ alpha : Circle, g alpha ∂(q : ENNReal) • circleHaar := by
      rw [finiteBlaschkePushforwardMeasure_eq_nsmul_circleHaar c a ha]
    _ = (q : ℝ) • ∫ alpha : Circle, g alpha ∂circleHaar := by
      rw [integral_smul_measure]
      simp

/-! ## The remaining sheetwise coarea statement -/

/-- The symmetric reciprocal-weighted sum of a vector-valued function over
an enumerated Blaschke fiber.  Although a particular enumeration is passed
in, this finite sum is invariant under relabeling of the fiber. -/
def finiteBlaschkeReciprocalFiberSum {q : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (cover : FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q)
    (g : Circle → G) (alpha : Circle) : G :=
  ∑ j : Fin q,
    (finiteBlaschkeWeight a (cover.sheet alpha j : ℂ))⁻¹ •
      g (cover.sheet alpha j)

/-- Reciprocal fiber summation cancels the angular derivative pointwise on
weighted pullbacks.  This proves the sheetwise formula on the complete
subspace already controlled by the invariant pushforward theorem. -/
theorem finiteBlaschkeReciprocalFiberSum_weighted_comp {q : ℕ}
    [NeZero q]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (cover : FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q)
    (h : Circle → G) (alpha : Circle) :
    finiteBlaschkeReciprocalFiberSum c a ha cover
        (fun z ↦ finiteBlaschkeWeight a (z : ℂ) •
          h (finiteBlaschkeCircleMap c a ha z)) alpha =
      (q : ℝ) • h alpha := by
  classical
  unfold finiteBlaschkeReciprocalFiberSum
  calc
    ∑ j : Fin q,
        (finiteBlaschkeWeight a (cover.sheet alpha j : ℂ))⁻¹ •
          (finiteBlaschkeWeight a (cover.sheet alpha j : ℂ) •
            h (finiteBlaschkeCircleMap c a ha (cover.sheet alpha j))) =
      ∑ _j : Fin q, h alpha := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [cover.mapsTo alpha j]
        exact inv_smul_smul₀
          (finiteBlaschkeWeight_pos a ha (cover.sheet alpha j)).ne' _
    _ = (q : ℝ) • h alpha := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]

/-- The preceding pointwise identity and the invariant weighted pushforward
give the exact sheetwise integral formula for weighted pullbacks. -/
theorem integral_finiteBlaschkeReciprocalFiberSum_weighted_comp {q : ℕ}
    [NeZero q]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (cover : FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q)
    (h : Circle → G) (hh : StronglyMeasurable h) :
    ∫ alpha : Circle,
        finiteBlaschkeReciprocalFiberSum c a ha cover
          (fun z ↦ finiteBlaschkeWeight a (z : ℂ) •
            h (finiteBlaschkeCircleMap c a ha z)) alpha ∂circleHaar =
      ∫ z : Circle,
        finiteBlaschkeWeight a (z : ℂ) •
          h (finiteBlaschkeCircleMap c a ha z) ∂circleHaar := by
  calc
    ∫ alpha : Circle,
        finiteBlaschkeReciprocalFiberSum c a ha cover
          (fun z ↦ finiteBlaschkeWeight a (z : ℂ) •
            h (finiteBlaschkeCircleMap c a ha z)) alpha ∂circleHaar =
      ∫ alpha : Circle, (q : ℝ) • h alpha ∂circleHaar := by
        apply integral_congr_ae
        exact ae_of_all circleHaar
          (finiteBlaschkeReciprocalFiberSum_weighted_comp c a ha cover h)
    _ = (q : ℝ) • ∫ alpha : Circle, h alpha ∂circleHaar :=
      integral_smul _ _
    _ = ∫ z : Circle,
        finiteBlaschkeWeight a (z : ℂ) •
          h (finiteBlaschkeCircleMap c a ha z) ∂circleHaar :=
      (integral_finiteBlaschkeWeight_smul_comp_circleHaar c a ha h hh).symm

/-- A finite-fiber enumeration has measurable numbered sheets when each
selected inverse branch is measurable.  Global continuity is intentionally
not required, since monodromy generally prevents it. -/
def FiniteFiberEnumeration.MeasurableSheets
    {Z : Type*} [MeasurableSpace Z] {boundaryMap : Z → Circle} {d : ℕ}
    (cover : FiniteFiberEnumeration boundaryMap d) : Prop :=
  ∀ j : Fin d, Measurable (fun alpha : Circle ↦ cover.sheet alpha j)

/-- The exact measurable-selection obligation for the concrete Blaschke
fibers.  Mathlib currently has neither a measurable polynomial-root sorter
nor the finite-to-one measurable selection theorem needed to derive this
from the pointwise algebraic enumeration. -/
def ExistsMeasurableFiniteBlaschkeFiberEnumeration {q : ℕ} [NeZero q]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a) : Prop :=
  ∃ cover : FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q,
    cover.MeasurableSheets

/-- This proposition is the smallest remaining global analytic input needed
to pass from the invariant weighted formula to arbitrary functions on the
individual sheets.  It states both the required integrability and the exact
reciprocal-Jacobian coarea identity; no kernel or moment algebra is bundled
into it. -/
def FiniteBlaschkeSheetwiseAreaFormula {q : ℕ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Circle) (a : Fin q → ℂ) (ha : BlaschkeZeros a)
    (cover : FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q) : Prop :=
  ∀ g : Circle → G, Integrable g circleHaar →
    Integrable (finiteBlaschkeReciprocalFiberSum c a ha cover g) circleHaar ∧
      ∫ alpha : Circle,
          finiteBlaschkeReciprocalFiberSum c a ha cover g alpha ∂circleHaar =
        ∫ z : Circle, g z ∂circleHaar

end CrouzeixFormalization
