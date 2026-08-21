import CrouzeixFormalization.RegularConvexGeometry
import CrouzeixFormalization.NumericalRangeTopology
import CrouzeixFormalization.NumericalRangeConvexity
import CrouzeixFormalization.RationalFunctionalCalculus

/-!
# Passing regular-domain estimates to the numerical range

This module formalizes the last Hausdorff-limit argument in the manuscript.
It is deliberately independent of the proof of the estimate on each regular
outer carrier.  Given those stage estimates, compact maximum convergence
passes the same constant to the numerical range.  For rational functions the
module also proves that all sufficiently late carriers avoid the finite set of
reduced-denominator zeros.
-/

noncomputable section

open Filter Set
open Polynomial
open scoped Topology Matrix Matrix.Norms.L2Operator Polynomial

namespace CrouzeixFormalization

namespace ConvexMetricExhaustion

/-- A constant estimate on every sufficiently late carrier survives the
Hausdorff limit. -/
theorem bound_of_eventually_bound
    {K U : Set ℂ} (E : ConvexMetricExhaustion K) {f : ℂ → ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ContinuousOn f U) {x C : ℝ}
    (hstage : ∀ᶠ j in atTop,
      x ≤ C * compactNormSup (E.carrier j) f) :
    x ≤ C * compactNormSup K f := by
  have hmax := E.compactNormSup_tendsto hK hne hU hKU hf
  have hscaled :
      Tendsto (fun j ↦ C * compactNormSup (E.carrier j) f) atTop
        (nhds (C * compactNormSup K f)) :=
    tendsto_const_nhds.mul hmax
  exact ge_of_tendsto hscaled hstage

/-- The everywhere version of `bound_of_eventually_bound`. -/
theorem bound_of_bound
    {K U : Set ℂ} (E : ConvexMetricExhaustion K) {f : ℂ → ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : ContinuousOn f U) {x C : ℝ}
    (hstage : ∀ j, x ≤ C * compactNormSup (E.carrier j) f) :
    x ≤ C * compactNormSup K f :=
  E.bound_of_eventually_bound hK hne hU hKU hf
    (Filter.Eventually.of_forall hstage)

end ConvexMetricExhaustion

/-- A constant-two polynomial estimate on all members of any certified convex
outer exhaustion passes exactly to `W(A)`. -/
theorem polynomial_bound_of_convexMetricExhaustion
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (p : ℂ[X])
    (E : ConvexMetricExhaustion (numericalRange A))
    (hstage : ∀ j,
      ‖polynomialEval A p‖ ≤
        2 * compactNormSup (E.carrier j) (fun z ↦ p.eval z)) :
    ‖polynomialEval A p‖ ≤ 2 * polynomialSupOnNumericalRange A p := by
  have h := E.bound_of_bound
    (numericalRange_isCompact A) (numericalRange_nonempty hn A)
    isOpen_univ (subset_univ _) p.continuous.continuousOn hstage
  simpa [polynomialSupOnNumericalRange, compactNormSup] using h

/-- The zero set of the reduced denominator of a rational function is finite. -/
theorem rationalDenominatorZeroSet_finite (r : RatFunc ℂ) :
    {z : ℂ | r.denom.eval z = 0}.Finite := by
  simpa [Polynomial.IsRoot] using
    (Polynomial.finite_setOf_isRoot r.denom_ne_zero)

/-- Poles off `W(A)` make the numerical range disjoint from the reduced
denominator zero set. -/
theorem numericalRange_disjoint_rationalDenominatorZeroSet
    {n : ℕ} (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r) :
    Disjoint (numericalRange A) {z : ℂ | r.denom.eval z = 0} := by
  rw [Set.disjoint_left]
  intro z hzW hz0
  exact hr z hzW hz0

/-- The scalar rational quotient is continuous on the open complement of its
reduced-denominator zero set. -/
theorem rationalScalarEval_continuousOn_denominatorNonzero
    (r : RatFunc ℂ) :
    ContinuousOn (fun z : ℂ ↦ RatFunc.eval (RingHom.id ℂ) z r)
      {z : ℂ | r.denom.eval z ≠ 0} := by
  simpa [RatFunc.eval] using
    r.num.continuous.continuousOn.div
      r.denom.continuous.continuousOn (fun z hz ↦ hz)

/-- A constant-two rational estimate on every pole-free carrier of a convex
outer exhaustion passes exactly to `W(A)`.  Pole-freeness of all sufficiently
late carriers is proved here, rather than assumed. -/
theorem rational_bound_of_convexMetricExhaustion
    {n : ℕ} (hn : 0 < n) (A : CMatrix n) (r : RatFunc ℂ)
    (hr : polesOffNumericalRange A r)
    (E : ConvexMetricExhaustion (numericalRange A))
    (hstage : ∀ j,
      (∀ z ∈ E.carrier j, r.denom.eval z ≠ 0) →
      ‖rationalEval A r‖ ≤
        2 * compactNormSup (E.carrier j)
          (fun z ↦ RatFunc.eval (RingHom.id ℂ) z r)) :
    ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r := by
  let poles : Set ℂ := {z : ℂ | r.denom.eval z = 0}
  have hpoles : poles.Finite := rationalDenominatorZeroSet_finite r
  have hdis : Disjoint (numericalRange A) poles :=
    numericalRange_disjoint_rationalDenominatorZeroSet A r hr
  have hlate : ∀ᶠ j in atTop, Disjoint (E.carrier j) poles :=
    E.eventually_disjoint_finitePoles (numericalRange_isCompact A) hpoles hdis
  have hlateBound : ∀ᶠ j in atTop,
      ‖rationalEval A r‖ ≤
        2 * compactNormSup (E.carrier j)
          (fun z ↦ RatFunc.eval (RingHom.id ℂ) z r) := by
    filter_upwards [hlate] with j hj
    apply hstage j
    intro z hz hzero
    exact Set.disjoint_left.mp hj hz hzero
  let U : Set ℂ := {z : ℂ | r.denom.eval z ≠ 0}
  have hU : IsOpen U := by
    change IsOpen (r.denom.eval ⁻¹' ({0} : Set ℂ)ᶜ)
    exact isOpen_compl_singleton.preimage r.denom.continuous
  have hWU : numericalRange A ⊆ U := fun z hz ↦ hr z hz
  have h := E.bound_of_eventually_bound
    (numericalRange_isCompact A) (numericalRange_nonempty hn A)
    hU hWU (rationalScalarEval_continuousOn_denominatorNonzero r)
    hlateBound
  simpa [rationalSupOnNumericalRange, compactNormSup] using h

/-- Exact endpoint packaging once one regular-exhaustion estimate is supplied
for each matrix and scalar polynomial/rational function. -/
theorem crouzeixEndpoint_of_outerExhaustionBounds
    (hpoly : ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (p : ℂ[X]),
      ∃ E : ConvexMetricExhaustion (numericalRange A), ∀ j,
        ‖polynomialEval A p‖ ≤
          2 * compactNormSup (E.carrier j) (fun z ↦ p.eval z))
    (hrat : ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (r : RatFunc ℂ),
      polesOffNumericalRange A r →
      ∃ E : ConvexMetricExhaustion (numericalRange A), ∀ j,
        (∀ z ∈ E.carrier j, r.denom.eval z ≠ 0) →
        ‖rationalEval A r‖ ≤
          2 * compactNormSup (E.carrier j)
            (fun z ↦ RatFunc.eval (RingHom.id ℂ) z r)) :
    CrouzeixEndpoint := by
  constructor
  · intro n hn A p
    obtain ⟨E, hE⟩ := hpoly n hn A p
    exact polynomial_bound_of_convexMetricExhaustion hn A p E hE
  · intro n hn A r hr
    obtain ⟨E, hE⟩ := hrat n hn A r hr
    exact rational_bound_of_convexMetricExhaustion hn A r hr E hE

end CrouzeixFormalization
