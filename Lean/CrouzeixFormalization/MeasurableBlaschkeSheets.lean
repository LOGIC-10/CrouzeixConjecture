import CrouzeixFormalization.BlaschkeCircleCovering
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Measurable sheets of a finite Blaschke boundary map

We construct the sheets through the increasing angular lift.  This avoids
choosing (and then proving measurable) an ordering of the roots of a
parameter-dependent polynomial.  The eventual fibre sums are symmetric, so
the cut used by the principal argument has no mathematical significance.
-/

noncomputable section

open scoped ComplexConjugate Real
open MeasureTheory Metric Set Function Filter

namespace CrouzeixFormalization

universe u

section AngularLift

variable {q : ℕ} [NeZero q] (a : Fin q → ℂ)
  (ha : BlaschkeZeros a)

include ha

/-- The positive angular derivative along the standard real parametrization
of the unit circle. -/
def finiteBlaschkeAngularDensity (t : ℝ) : ℝ :=
  finiteBlaschkeWeight a (Circle.exp t : ℂ)

/-- The real angular lift, normalized to vanish at `0`. -/
def finiteBlaschkeAngularLift (t : ℝ) : ℝ :=
  ∫ s in 0..t, finiteBlaschkeAngularDensity a s

omit [NeZero q] in theorem continuous_finiteBlaschkeAngularDensity :
    Continuous (finiteBlaschkeAngularDensity a) :=
  (continuous_finiteBlaschkeWeight_circle a ha).comp Circle.exp.continuous

omit ha [NeZero q] in theorem periodic_finiteBlaschkeAngularDensity :
    Periodic (finiteBlaschkeAngularDensity a) (2 * Real.pi) := by
  intro t
  simp only [finiteBlaschkeAngularDensity, Circle.exp_add_two_pi]

theorem finiteBlaschkeAngularDensity_pos (t : ℝ) :
    0 < finiteBlaschkeAngularDensity a t :=
  finiteBlaschkeWeight_pos a ha (Circle.exp t)

omit [NeZero q] in theorem hasDerivAt_finiteBlaschkeAngularLift (t : ℝ) :
    HasDerivAt (finiteBlaschkeAngularLift a)
      (finiteBlaschkeAngularDensity a t) t := by
  exact (continuous_finiteBlaschkeAngularDensity a ha).integral_hasStrictDerivAt 0 t
    |>.hasDerivAt

omit [NeZero q] in theorem continuous_finiteBlaschkeAngularLift :
    Continuous (finiteBlaschkeAngularLift a) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_finiteBlaschkeAngularLift a ha t).continuousAt

theorem strictMono_finiteBlaschkeAngularLift :
    StrictMono (finiteBlaschkeAngularLift a) :=
  strictMono_of_hasDerivAt_pos
    (hasDerivAt_finiteBlaschkeAngularLift a ha)
    (finiteBlaschkeAngularDensity_pos a ha)

omit [NeZero q] in theorem integral_finiteBlaschkeAngularDensity_period :
    ∫ t in 0..2 * Real.pi, finiteBlaschkeAngularDensity a t =
      (2 * Real.pi) * q := by
  have h := integral_finiteBlaschkeWeight_circleHaar a ha
  rw [integral_circleHaar_coe_eq_circleAverage] at h
  have h' : (2 * Real.pi)⁻¹ *
      (∫ t in 0..2 * Real.pi, finiteBlaschkeAngularDensity a t) = q := by
    simpa [Real.circleAverage, circleMap, finiteBlaschkeAngularDensity,
      smul_eq_mul] using h
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  calc
    ∫ t in 0..2 * Real.pi, finiteBlaschkeAngularDensity a t =
        (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
          (∫ t in 0..2 * Real.pi, finiteBlaschkeAngularDensity a t)) := by
            field_simp
    _ = (2 * Real.pi) * q := by rw [h']

omit [NeZero q] in theorem finiteBlaschkeAngularLift_add_period (t : ℝ) :
    finiteBlaschkeAngularLift a (t + 2 * Real.pi) =
      finiteBlaschkeAngularLift a t + (2 * Real.pi) * q := by
  let hcont := continuous_finiteBlaschkeAngularDensity a ha
  calc
    finiteBlaschkeAngularLift a (t + 2 * Real.pi) =
        (∫ s in 0..t, finiteBlaschkeAngularDensity a s) +
          ∫ s in t..t + 2 * Real.pi, finiteBlaschkeAngularDensity a s := by
            rw [finiteBlaschkeAngularLift,
              intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 t)
                (hcont.intervalIntegrable t (t + 2 * Real.pi))]
    _ = finiteBlaschkeAngularLift a t +
        ∫ s in 0..2 * Real.pi, finiteBlaschkeAngularDensity a s := by
          rw [finiteBlaschkeAngularLift,
            (periodic_finiteBlaschkeAngularDensity a).intervalIntegral_add_eq t 0,
            zero_add]
    _ = finiteBlaschkeAngularLift a t + (2 * Real.pi) * q := by
          rw [integral_finiteBlaschkeAngularDensity_period a ha]

theorem tendsto_finiteBlaschkeAngularLift_atTop :
    Tendsto (finiteBlaschkeAngularLift a) atTop atTop := by
  apply (periodic_finiteBlaschkeAngularDensity a).tendsto_atTop_intervalIntegral_of_pos'
  · exact (continuous_finiteBlaschkeAngularDensity a ha).intervalIntegrable _ _
  · exact finiteBlaschkeAngularDensity_pos a ha
  · positivity

theorem tendsto_finiteBlaschkeAngularLift_atBot :
    Tendsto (finiteBlaschkeAngularLift a) atBot atBot := by
  apply (periodic_finiteBlaschkeAngularDensity a).tendsto_atBot_intervalIntegral_of_pos'
  · exact (continuous_finiteBlaschkeAngularDensity a ha).intervalIntegrable _ _
  · exact finiteBlaschkeAngularDensity_pos a ha
  · positivity

theorem surjective_finiteBlaschkeAngularLift :
    Function.Surjective (finiteBlaschkeAngularLift a) :=
  (continuous_finiteBlaschkeAngularLift a ha).surjective
    (tendsto_finiteBlaschkeAngularLift_atTop a ha)
    (tendsto_finiteBlaschkeAngularLift_atBot a ha)

/-- The angular lift as an order isomorphism of the real line. -/
def finiteBlaschkeAngularOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (finiteBlaschkeAngularLift a)
    (strictMono_finiteBlaschkeAngularLift a ha)
    (surjective_finiteBlaschkeAngularLift a ha)

@[simp] theorem finiteBlaschkeAngularOrderIso_apply (t : ℝ) :
    finiteBlaschkeAngularOrderIso a ha t = finiteBlaschkeAngularLift a t :=
  rfl

/-! ### Identification with the boundary argument -/

variable (c : Circle)

/-- The finite Blaschke product along the standard angular parametrization. -/
def finiteBlaschkeBoundaryLift (t : ℝ) : ℂ :=
  finiteBlaschke c a (circleMap 0 1 t)

omit [NeZero q] in theorem hasDerivAt_finiteBlaschkeBoundaryLift (t : ℝ) :
    HasDerivAt (finiteBlaschkeBoundaryLift a c)
      (finiteBlaschkeAngularDensity a t •
        (finiteBlaschkeBoundaryLift a c t * Complex.I)) t := by
  have hcircle := hasDerivAt_circleMap 0 1 t
  have houter : HasDerivAt (finiteBlaschke c a)
      (deriv (finiteBlaschke c a) (circleMap 0 1 t)) (circleMap 0 1 t) :=
    (hasDerivAt_finiteBlaschke c a ha (by simp [circleMap])).congr_deriv
      (hasDerivAt_finiteBlaschke c a ha (by simp [circleMap])).deriv.symm
  have hcomp := houter.scomp t hcircle
  convert hcomp using 1
  have hcircleMap : circleMap 0 1 t = (Circle.exp t : ℂ) := by
    simp [circleMap, Circle.coe_exp]
  rw [hcircleMap]
  simp only [finiteBlaschkeBoundaryLift, finiteBlaschkeAngularDensity,
    circleMap, zero_add, Complex.ofReal_one, one_mul, Circle.coe_exp, Complex.real_smul]
  have hlog :
      deriv (finiteBlaschke c a) (Complex.exp (t * Complex.I)) *
          Complex.exp (t * Complex.I) =
        (finiteBlaschkeWeight a (Complex.exp (t * Complex.I)) : ℂ) *
          finiteBlaschke c a (Complex.exp (t * Complex.I)) := by
    simpa only [Circle.coe_exp] using
      finiteBlaschke_derivative_circle c a ha (Circle.exp t)
  calc
    (finiteBlaschkeWeight a (Complex.exp (t * Complex.I)) : ℂ) *
          (finiteBlaschke c a (Complex.exp (t * Complex.I)) * Complex.I) =
        (deriv (finiteBlaschke c a) (Complex.exp (t * Complex.I)) *
          Complex.exp (t * Complex.I)) * Complex.I := by rw [hlog]; ring
    _ = (Complex.exp (t * Complex.I) * Complex.I) *
        deriv (finiteBlaschke c a) (Complex.exp (t * Complex.I)) := by ring

/-- The unit complex exponential of the increasing angular lift. -/
def finiteBlaschkeAngularUnit (t : ℝ) : ℂ :=
  circleMap 0 1 (finiteBlaschkeAngularLift a t)

omit [NeZero q] in theorem hasDerivAt_finiteBlaschkeAngularUnit (t : ℝ) :
    HasDerivAt (finiteBlaschkeAngularUnit a)
      (finiteBlaschkeAngularDensity a t •
        (finiteBlaschkeAngularUnit a t * Complex.I)) t := by
  have houter := hasDerivAt_circleMap 0 1 (finiteBlaschkeAngularLift a t)
  have hcomp := houter.scomp t (hasDerivAt_finiteBlaschkeAngularLift a ha t)
  simpa [finiteBlaschkeAngularUnit, Function.comp_def, Complex.real_smul, mul_assoc]
    using hcomp

omit ha [NeZero q] in theorem finiteBlaschkeAngularUnit_ne_zero (t : ℝ) :
    finiteBlaschkeAngularUnit a t ≠ 0 := by
  rw [finiteBlaschkeAngularUnit]
  simp [circleMap]

omit [NeZero q] in theorem hasDerivAt_finiteBlaschkeBoundaryLift_div_angularUnit (t : ℝ) :
    HasDerivAt
      (fun s ↦ finiteBlaschkeBoundaryLift a c s /
        finiteBlaschkeAngularUnit a s) 0 t := by
  convert (hasDerivAt_finiteBlaschkeBoundaryLift a ha c t).div
    (hasDerivAt_finiteBlaschkeAngularUnit a ha t)
      (finiteBlaschkeAngularUnit_ne_zero a t) using 1
  simp only [Complex.real_smul]
  field_simp [finiteBlaschkeAngularUnit_ne_zero a t]
  ring

omit [NeZero q] in
/-- The increasing real lift is the actual boundary argument, up to the
constant value of the Blaschke product at angle zero. -/
theorem finiteBlaschkeBoundaryLift_eq_base_mul_angularUnit (t : ℝ) :
    finiteBlaschkeBoundaryLift a c t =
      finiteBlaschkeBoundaryLift a c 0 * finiteBlaschkeAngularUnit a t := by
  have hconst :
      finiteBlaschkeBoundaryLift a c t / finiteBlaschkeAngularUnit a t =
        finiteBlaschkeBoundaryLift a c 0 / finiteBlaschkeAngularUnit a 0 :=
    is_const_of_deriv_eq_zero
      (fun s ↦
        (hasDerivAt_finiteBlaschkeBoundaryLift_div_angularUnit a ha c s).differentiableAt)
      (fun s ↦
        (hasDerivAt_finiteBlaschkeBoundaryLift_div_angularUnit a ha c s).deriv)
      t 0
  have hu0 : finiteBlaschkeAngularUnit a 0 = 1 := by
    simp [finiteBlaschkeAngularUnit, finiteBlaschkeAngularLift, circleMap]
  rw [hu0, div_one] at hconst
  exact (div_eq_iff (finiteBlaschkeAngularUnit_ne_zero a t)).mp hconst

/-- The inverse of the increasing angular lift. -/
def finiteBlaschkeAngularInverse (s : ℝ) : ℝ :=
  (finiteBlaschkeAngularOrderIso a ha).symm s

@[simp] theorem finiteBlaschkeAngularLift_inverse (s : ℝ) :
    finiteBlaschkeAngularLift a (finiteBlaschkeAngularInverse a ha s) = s :=
  (finiteBlaschkeAngularOrderIso a ha).apply_symm_apply s

@[simp] theorem finiteBlaschkeAngularInverse_lift (t : ℝ) :
    finiteBlaschkeAngularInverse a ha (finiteBlaschkeAngularLift a t) = t :=
  (finiteBlaschkeAngularOrderIso a ha).symm_apply_apply t

theorem continuous_finiteBlaschkeAngularInverse :
    Continuous (finiteBlaschkeAngularInverse a ha) :=
  (finiteBlaschkeAngularOrderIso a ha).symm.continuous

theorem measurable_finiteBlaschkeAngularInverse :
    Measurable (finiteBlaschkeAngularInverse a ha) :=
  (continuous_finiteBlaschkeAngularInverse a ha).measurable

/-- One full turn in the source corresponds to `q` turns in the target. -/
theorem finiteBlaschkeAngularInverse_add_degree_period (s : ℝ) :
    finiteBlaschkeAngularInverse a ha (s + (2 * Real.pi) * q) =
      finiteBlaschkeAngularInverse a ha s + 2 * Real.pi := by
  apply (strictMono_finiteBlaschkeAngularLift a ha).injective
  rw [finiteBlaschkeAngularLift_add_period a ha,
    finiteBlaschkeAngularLift_inverse a ha,
    finiteBlaschkeAngularLift_inverse a ha]

end AngularLift

section MeasurableSheets

variable {q : ℕ} [NeZero q] (c : Circle) (a : Fin q → ℂ)
  (ha : BlaschkeZeros a)

include ha

/-- The value at the chosen angular origin. -/
def finiteBlaschkeBase : Circle :=
  finiteBlaschkeCircleMap c a ha 1

/-- Principal relative target angle, measured from `finiteBlaschkeBase`. -/
def finiteBlaschkeRelativeArg (alpha : Circle) : ℝ :=
  Complex.arg (((finiteBlaschkeBase c a ha)⁻¹ * alpha : Circle) : ℂ)

omit [NeZero q] in theorem measurable_finiteBlaschkeRelativeArg :
    Measurable (finiteBlaschkeRelativeArg c a ha) := by
  unfold finiteBlaschkeRelativeArg
  fun_prop

omit [NeZero q] in theorem finiteBlaschkeBase_mul_exp_relativeArg (alpha : Circle) :
    finiteBlaschkeBase c a ha * Circle.exp (finiteBlaschkeRelativeArg c a ha alpha) =
      alpha := by
  rw [finiteBlaschkeRelativeArg, Circle.exp_arg]
  simp

/-- The `j`-th measurable inverse sheet.  Its lifted target angle lies in
the `j`-th principal `2π` strip. -/
def finiteBlaschkeMeasurableSheet (alpha : Circle) (j : Fin q) : Circle :=
  Circle.exp (finiteBlaschkeAngularInverse a ha
    (finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi)))

theorem measurable_finiteBlaschkeMeasurableSheet (j : Fin q) :
    Measurable (fun alpha ↦ finiteBlaschkeMeasurableSheet c a ha alpha j) := by
  apply Circle.exp.continuous.measurable.comp
  apply (measurable_finiteBlaschkeAngularInverse a ha).comp
  exact (measurable_finiteBlaschkeRelativeArg c a ha).add_const _

omit [NeZero q] in
/-- The boundary map is the base value times the exponential of its
increasing angular lift. -/
theorem finiteBlaschkeCircleMap_exp (t : ℝ) :
    finiteBlaschkeCircleMap c a ha (Circle.exp t) =
      finiteBlaschkeBase c a ha * Circle.exp (finiteBlaschkeAngularLift a t) := by
  apply Subtype.ext
  simpa [finiteBlaschkeBoundaryLift, finiteBlaschkeBase,
    finiteBlaschkeAngularUnit, circleMap, Circle.coe_exp] using
      finiteBlaschkeBoundaryLift_eq_base_mul_angularUnit a ha c t

theorem finiteBlaschkeMeasurableSheet_mapsTo (alpha : Circle) (j : Fin q) :
    finiteBlaschkeCircleMap c a ha
      (finiteBlaschkeMeasurableSheet c a ha alpha j) = alpha := by
  rw [finiteBlaschkeMeasurableSheet, finiteBlaschkeCircleMap_exp,
    finiteBlaschkeAngularLift_inverse]
  have hperiod :
      Circle.exp (finiteBlaschkeRelativeArg c a ha alpha +
          (j : ℝ) * (2 * Real.pi)) =
        Circle.exp (finiteBlaschkeRelativeArg c a ha alpha) := by
    apply Circle.exp_eq_exp.mpr
    refine ⟨(j : ℤ), ?_⟩
    simp
  rw [hperiod, finiteBlaschkeBase_mul_exp_relativeArg]

/-- Every sheet angle belongs to one common half-open interval of length
`2π`; this is what makes the exponentials pairwise distinct despite the
argument cut. -/
theorem finiteBlaschkeMeasurableSheet_angle_mem (alpha : Circle) (j : Fin q) :
    finiteBlaschkeAngularInverse a ha (-Real.pi) <
        finiteBlaschkeAngularInverse a ha
          (finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi)) ∧
      finiteBlaschkeAngularInverse a ha
          (finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi)) ≤
        finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi := by
  have hargLower : -Real.pi < finiteBlaschkeRelativeArg c a ha alpha :=
    Complex.neg_pi_lt_arg _
  have hargUpper : finiteBlaschkeRelativeArg c a ha alpha ≤ Real.pi :=
    Complex.arg_le_pi _
  have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hjq : ((j : ℝ) + 1) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr j.isLt)
  have htwoPi : 0 < 2 * Real.pi := by positivity
  have hlower : -Real.pi <
      finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi) := by
    nlinarith
  have hupper :
      finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi) ≤
        -Real.pi + (2 * Real.pi) * q := by
    nlinarith
  constructor
  · exact (finiteBlaschkeAngularOrderIso a ha).symm.strictMono hlower
  · have hinv := (finiteBlaschkeAngularOrderIso a ha).symm.monotone hupper
    calc
      finiteBlaschkeAngularInverse a ha
          (finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi)) ≤
          finiteBlaschkeAngularInverse a ha
            (-Real.pi + (2 * Real.pi) * q) := by
        simpa [finiteBlaschkeAngularInverse] using hinv
      _ = finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi := by
        simpa using
          (finiteBlaschkeAngularInverse_add_degree_period a ha (-Real.pi))

omit a ha [NeZero q] in
/-- The ordinary exponential is injective on any half-open interval of one
full turn. -/
theorem circleExp_injOn_Ioc (r : ℝ) :
    Set.InjOn Circle.exp (Set.Ioc r (r + 2 * Real.pi)) := by
  intro x hx y hy hxy
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hxy
  have htwoPi : 0 < 2 * Real.pi := by positivity
  have hmLower : (-1 : ℝ) < (m : ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right htwoPi).mp
    have : (-1 : ℝ) * (2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by
      nlinarith [hx.1, hy.2, hm]
    exact this
  have hmUpper : (m : ℝ) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right htwoPi).mp
    have : (m : ℝ) * (2 * Real.pi) < (1 : ℝ) * (2 * Real.pi) := by
      nlinarith [hx.2, hy.1, hm]
    exact this
  have hmLower' : (-1 : ℤ) < m := by exact_mod_cast hmLower
  have hmUpper' : m < (1 : ℤ) := by exact_mod_cast hmUpper
  have hmzero : m = 0 := by omega
  simpa [hmzero] using hm

theorem finiteBlaschkeMeasurableSheet_injective (alpha : Circle) :
    Function.Injective (finiteBlaschkeMeasurableSheet c a ha alpha) := by
  intro j k hjk
  have hjmem := finiteBlaschkeMeasurableSheet_angle_mem c a ha alpha j
  have hkmem := finiteBlaschkeMeasurableSheet_angle_mem c a ha alpha k
  have hangle :
      finiteBlaschkeAngularInverse a ha
          (finiteBlaschkeRelativeArg c a ha alpha + (j : ℝ) * (2 * Real.pi)) =
        finiteBlaschkeAngularInverse a ha
          (finiteBlaschkeRelativeArg c a ha alpha + (k : ℝ) * (2 * Real.pi)) := by
    apply circleExp_injOn_Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
    · exact hjmem
    · exact hkmem
    · exact hjk
  have htarget := congrArg (finiteBlaschkeAngularLift a) hangle
  simp only [finiteBlaschkeAngularLift_inverse] at htarget
  apply Fin.ext
  have htwoPi : 0 < 2 * Real.pi := by positivity
  exact_mod_cast (by nlinarith [htarget] : (j : ℝ) = (k : ℝ))

/-- The angular sheets form an actual enumeration of every boundary fiber.
Surjectivity of the enumeration is obtained from the already-proved exact
fiber cardinality, not from an additional choice principle. -/
noncomputable def finiteBlaschkeMeasurableFiberEnumeration :
    FiniteFiberEnumeration (finiteBlaschkeCircleMap c a ha) q where
  sheet := finiteBlaschkeMeasurableSheet c a ha
  mapsTo := finiteBlaschkeMeasurableSheet_mapsTo c a ha
  injective := finiteBlaschkeMeasurableSheet_injective c a ha
  exhaustive := by
    intro alpha z hz
    letI : Fintype {w : Circle // finiteBlaschkeCircleMap c a ha w = alpha} :=
      (finiteBlaschkeCircleMap_fiber_finite c a ha alpha).fintype
    let f : Fin q → {w : Circle // finiteBlaschkeCircleMap c a ha w = alpha} :=
      fun j ↦ ⟨finiteBlaschkeMeasurableSheet c a ha alpha j,
        finiteBlaschkeMeasurableSheet_mapsTo c a ha alpha j⟩
    have hfInjective : Function.Injective f := by
      intro j k hjk
      apply finiteBlaschkeMeasurableSheet_injective c a ha alpha
      exact congrArg Subtype.val hjk
    have hcard : Nat.card (Fin q) =
        Nat.card {w : Circle // finiteBlaschkeCircleMap c a ha w = alpha} := by
      exact Nat.card_congr
        (FiniteFiberEnumeration.equivFiber
          (finiteBlaschkeFiberEnumeration c a ha) alpha)
    have hfSurjective : Function.Surjective f :=
      ((Nat.bijective_iff_injective_and_card f).mpr
        ⟨hfInjective, hcard⟩).surjective
    obtain ⟨j, hj⟩ := hfSurjective ⟨z, hz⟩
    exact ⟨j, congrArg Subtype.val hj⟩

theorem finiteBlaschkeMeasurableFiberEnumeration_hasMeasurableSheets :
    (finiteBlaschkeMeasurableFiberEnumeration c a ha).MeasurableSheets := by
  intro j
  exact measurable_finiteBlaschkeMeasurableSheet c a ha j

/-- The measurable finite-fiber enumeration required by the abstract
covering interface exists, witnessed by the explicit angular sheets. -/
theorem existsMeasurableFiniteBlaschkeFiberEnumeration :
    ExistsMeasurableFiniteBlaschkeFiberEnumeration c a ha :=
  ⟨finiteBlaschkeMeasurableFiberEnumeration c a ha,
    finiteBlaschkeMeasurableFiberEnumeration_hasMeasurableSheets c a ha⟩

/-! ### Real-line coarea for the increasing angular lift -/

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit ha [NeZero q] in
/-- Haar integration on `Circle` is normalized integration over any real
interval of length `2π`. -/
theorem integral_circleHaar_eq_shiftedInterval (f : Circle → G) (r : ℝ) :
    ∫ alpha : Circle, f alpha ∂circleHaar =
      (2 * Real.pi)⁻¹ •
        ∫ t in r..r + 2 * Real.pi, f (Circle.exp t) := by
  rw [integral_circleHaar_eq_addCircle, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) r]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  change f (AddCircle.toCircle (t : AddCircle (2 * Real.pi))) =
    f (Circle.exp t)
  rw [AddCircle.toCircle_apply_mk]
  congr 1
  rw [div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul]

omit ha [NeZero q] [NormedSpace ℝ G] in
/-- An integrable circle function pulls back to an integrable function on
every real fundamental interval. -/
theorem Integrable.integrableOn_circleExp_Ioc {g : Circle → G}
    (hg : Integrable g circleHaar) (r : ℝ) :
    IntegrableOn (fun t : ℝ ↦ g (Circle.exp t))
      (Set.Ioc r (r + 2 * Real.pi)) := by
  have haddHaar : Integrable
      (fun t : AddCircle (2 * Real.pi) ↦ g (AddCircle.toCircle t))
      AddCircle.haarAddCircle := by
    rw [circleHaar] at hg
    have h :=
      (integrable_map_equiv AddCircle.homeomorphCircle'.toMeasurableEquiv g).mp hg
    have hfun : g ∘ AddCircle.homeomorphCircle'.toMeasurableEquiv =
        (fun t : AddCircle (2 * Real.pi) ↦ g (AddCircle.toCircle t)) := by
      funext t
      change g (AddCircle.homeomorphCircle' t) = g (AddCircle.toCircle t)
      rw [homeomorphCircle'_apply]
    rw [hfun] at h
    exact h
  have haddVol : Integrable
      (fun t : AddCircle (2 * Real.pi) ↦ g (AddCircle.toCircle t)) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact haddHaar.smul_measure (by finiteness)
  have hpre :=
    (AddCircle.measurePreserving_mk (2 * Real.pi) r).integrable_comp_of_integrable haddVol
  have hT : (2 * Real.pi) ≠ 0 :=
    mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hfun :
      (fun t : AddCircle (2 * Real.pi) ↦ g (AddCircle.toCircle t)) ∘
          ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        (fun t : ℝ ↦ g (Circle.exp t)) := by
    funext t
    simp only [Function.comp_apply, AddCircle.toCircle_apply_mk,
      div_self hT, one_mul]
  rw [hfun] at hpre
  exact hpre

omit ha [NeZero q] [NormedSpace ℝ G] in
/-- Integrability on an additive circle is equivalent to integrability of
its real pullback over any half-open fundamental interval. -/
theorem integrable_addCircle_iff_integrableOn_mk_Ioc
    (F : AddCircle (2 * Real.pi) → G) (r : ℝ) :
    Integrable F ↔
      IntegrableOn (F ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)))
        (Set.Ioc r (r + 2 * Real.pi)) := by
  let e := AddCircle.measurableEquivIoc (2 * Real.pi) r
  let h : Set.Ioc r (r + 2 * Real.pi) → G :=
    fun x ↦ F (x.1 : AddCircle (2 * Real.pi))
  have he := AddCircle.measurePreserving_equivIoc
    (T := 2 * Real.pi) (a := r)
  have hmap := integrable_map_equiv
    (μ := (volume : Measure (AddCircle (2 * Real.pi)))) e h
  dsimp [e] at hmap
  have heq :
      ((AddCircle.measurableEquivIoc (2 * Real.pi) r :
          AddCircle (2 * Real.pi) → Set.Ioc r (r + 2 * Real.pi))) =
        AddCircle.equivIoc (2 * Real.pi) r := by
    rfl
  rw [heq, he.map_eq] at hmap
  have hcomp : h ∘ AddCircle.equivIoc (2 * Real.pi) r = F := by
    funext x
    change F (((AddCircle.equivIoc (2 * Real.pi) r x).1 : ℝ) :
      AddCircle (2 * Real.pi)) = F x
    congr 1
    exact (AddCircle.equivIoc (2 * Real.pi) r).symm_apply_apply x
  rw [hcomp] at hmap
  rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioc]
  have hrestrict :
      (F ∘ ((↑) : ℝ → AddCircle (2 * Real.pi))) ∘
          ((↑) : Set.Ioc r (r + 2 * Real.pi) → ℝ) = h := by
    rfl
  rw [hrestrict]
  exact hmap.symm

omit ha [NeZero q] [NormedSpace ℝ G] in
/-- Conversely to `Integrable.integrableOn_circleExp_Ioc`, integrability of
the real pullback over one fundamental interval already gives Haar
integrability on the circle. -/
theorem integrable_circleHaar_iff_integrableOn_circleExp_Ioc
    (g : Circle → G) (r : ℝ) :
    Integrable g circleHaar ↔
      IntegrableOn (fun t : ℝ ↦ g (Circle.exp t))
        (Set.Ioc r (r + 2 * Real.pi)) := by
  let F : AddCircle (2 * Real.pi) → G :=
    fun t ↦ g (AddCircle.toCircle t)
  have hfun :
      F ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) =
        (fun t : ℝ ↦ g (Circle.exp t)) := by
    funext t
    dsimp [F]
    rw [AddCircle.toCircle_apply_mk]
    congr 1
    rw [div_self (mul_ne_zero (by norm_num) Real.pi_ne_zero), one_mul]
  constructor
  · intro hg
    exact CrouzeixFormalization.Integrable.integrableOn_circleExp_Ioc hg r
  · intro hg
    have haddVol : Integrable F := by
      rw [integrable_addCircle_iff_integrableOn_mk_Ioc]
      rwa [hfun]
    have haddHaar : Integrable F AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle] at haddVol
      exact (integrable_smul_measure (by positivity) (by finiteness)).mp haddVol
    rw [circleHaar]
    apply (integrable_map_equiv
      AddCircle.homeomorphCircle'.toMeasurableEquiv g).mpr
    have hcompose :
        g ∘ AddCircle.homeomorphCircle'.toMeasurableEquiv = F := by
      funext t
      dsimp [F]
      change g (AddCircle.homeomorphCircle' t) = g (AddCircle.toCircle t)
      rw [homeomorphCircle'_apply]
    rwa [hcompose]

/-- The reciprocal-Jacobian integrand in the lifted target angle. -/
def finiteBlaschkePhaseFiberIntegrand (g : Circle → G) (s : ℝ) : G :=
  (finiteBlaschkeAngularDensity a (finiteBlaschkeAngularInverse a ha s))⁻¹ •
    g (Circle.exp (finiteBlaschkeAngularInverse a ha s))

theorem finiteBlaschkeAngularLift_image_fundamentalIoc :
    finiteBlaschkeAngularLift a ''
        Set.Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
          (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi) =
      Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q) := by
  have himage := (finiteBlaschkeAngularOrderIso a ha).image_Ioc
    (finiteBlaschkeAngularInverse a ha (-Real.pi))
    (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi)
  change finiteBlaschkeAngularLift a ''
      Set.Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
        (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi) =
    Set.Ioc
      (finiteBlaschkeAngularLift a
        (finiteBlaschkeAngularInverse a ha (-Real.pi)))
      (finiteBlaschkeAngularLift a
        (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi)) at himage
  rw [finiteBlaschkeAngularLift_inverse a ha,
    finiteBlaschkeAngularLift_add_period a ha,
    finiteBlaschkeAngularLift_inverse a ha] at himage
  exact himage

/-- Exact Banach-valued change of variables on one source turn.  Mathlib's
one-dimensional Jacobian theorem makes this valid even when either side is
nonintegrable (both Bochner integrals then use the standard zero convention). -/
theorem integral_finiteBlaschkePhaseFiberIntegrand_fundamentalIoc
    (g : Circle → G) :
    ∫ s in Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q),
        finiteBlaschkePhaseFiberIntegrand a ha g s =
      ∫ t in Set.Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
          (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi),
        g (Circle.exp t) := by
  let source : Set ℝ :=
    Set.Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
      (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi)
  have hchange := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := finiteBlaschkeAngularLift a)
    (f' := finiteBlaschkeAngularDensity a)
    (s := source)
    measurableSet_Ioc
    (fun t _ ↦ (hasDerivAt_finiteBlaschkeAngularLift a ha t).hasDerivWithinAt)
    ((strictMono_finiteBlaschkeAngularLift a ha).monotone.monotoneOn source)
    (finiteBlaschkePhaseFiberIntegrand a ha g)
  rw [show finiteBlaschkeAngularLift a '' source =
      Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q) by
        exact finiteBlaschkeAngularLift_image_fundamentalIoc a ha] at hchange
  rw [hchange]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [finiteBlaschkePhaseFiberIntegrand,
    finiteBlaschkeAngularInverse_lift]
  exact smul_inv_smul₀ (finiteBlaschkeAngularDensity_pos a ha t).ne' _

/-- Integrability is preserved in both directions by the same angular
change of variables. -/
theorem integrableOn_finiteBlaschkePhaseFiberIntegrand_fundamentalIoc_iff
    (g : Circle → G) :
    IntegrableOn (finiteBlaschkePhaseFiberIntegrand a ha g)
        (Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q)) ↔
      IntegrableOn (fun t ↦ g (Circle.exp t))
        (Set.Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
          (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi)) := by
  let source : Set ℝ :=
    Set.Ioc (finiteBlaschkeAngularInverse a ha (-Real.pi))
      (finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi)
  have hchange := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    (f := finiteBlaschkeAngularLift a)
    (f' := finiteBlaschkeAngularDensity a)
    (s := source)
    measurableSet_Ioc
    (fun t _ ↦ (hasDerivAt_finiteBlaschkeAngularLift a ha t).hasDerivWithinAt)
    ((strictMono_finiteBlaschkeAngularLift a ha).monotone.monotoneOn source)
    (finiteBlaschkePhaseFiberIntegrand a ha g)
  rw [show finiteBlaschkeAngularLift a '' source =
      Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q) by
        exact finiteBlaschkeAngularLift_image_fundamentalIoc a ha] at hchange
  refine hchange.trans ?_
  apply integrableOn_congr_fun
  · intro t ht
    simp only [finiteBlaschkePhaseFiberIntegrand,
      finiteBlaschkeAngularInverse_lift]
    exact smul_inv_smul₀ (finiteBlaschkeAngularDensity_pos a ha t).ne' _
  · exact measurableSet_Ioc

/-! ### Matching the argument cut with the finite sheet sum -/

omit [NeZero q] in theorem finiteBlaschkeRelativeArg_exp_baseArg_add {u : ℝ}
    (hu : u ∈ Set.Ioc (-Real.pi) Real.pi) :
    finiteBlaschkeRelativeArg c a ha
        (Circle.exp (Complex.arg (finiteBlaschkeBase c a ha : ℂ) + u)) = u := by
  unfold finiteBlaschkeRelativeArg
  rw [Circle.exp_add, Circle.exp_arg]
  simp only [inv_mul_cancel_left]
  exact Circle.arg_exp hu.1 hu.2

theorem finiteBlaschkeReciprocalFiberSum_exp_baseArg_add
    (g : Circle → G) {u : ℝ} (hu : u ∈ Set.Ioc (-Real.pi) Real.pi) :
    finiteBlaschkeReciprocalFiberSum c a ha
        (finiteBlaschkeMeasurableFiberEnumeration c a ha) g
        (Circle.exp (Complex.arg (finiteBlaschkeBase c a ha : ℂ) + u)) =
      ∑ j : Fin q, finiteBlaschkePhaseFiberIntegrand a ha g
        (u + (j : ℝ) * (2 * Real.pi)) := by
  classical
  unfold finiteBlaschkeReciprocalFiberSum
  apply Finset.sum_congr rfl
  intro j hj
  simp only [finiteBlaschkeMeasurableFiberEnumeration,
    finiteBlaschkeMeasurableSheet, finiteBlaschkePhaseFiberIntegrand,
    finiteBlaschkeAngularDensity]
  rw [finiteBlaschkeRelativeArg_exp_baseArg_add c a ha hu]

/-- The `q` translated principal strips concatenate to the full target-angle
interval swept out by one source turn. -/
theorem sum_integral_finiteBlaschkePhaseFiberIntegrand_shifts
    (g : Circle → G)
    (hK : IntegrableOn (finiteBlaschkePhaseFiberIntegrand a ha g)
      (Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q))) :
    ∑ j : Fin q,
        ∫ u in -Real.pi..Real.pi,
          finiteBlaschkePhaseFiberIntegrand a ha g
            (u + (j : ℝ) * (2 * Real.pi)) =
      ∫ s in -Real.pi..-Real.pi + (2 * Real.pi) * q,
        finiteBlaschkePhaseFiberIntegrand a ha g s := by
  let K := finiteBlaschkePhaseFiberIntegrand a ha g
  let cuts : ℕ → ℝ := fun k ↦ -Real.pi + (k : ℝ) * (2 * Real.pi)
  have hqpos : (0 : ℝ) < q := by
    exact_mod_cast NeZero.pos q
  have htwoPi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbigOrder : -Real.pi ≤ -Real.pi + (2 * Real.pi) * (q : ℝ) := by
    have : 0 ≤ (2 * Real.pi) * (q : ℝ) :=
      mul_nonneg htwoPi.le hqpos.le
    linarith
  have hBig : IntervalIntegrable K volume (-Real.pi)
      (-Real.pi + (2 * Real.pi) * q) := by
    rw [intervalIntegrable_iff, uIoc_of_le hbigOrder]
    exact hK
  have hPiece (k : ℕ) (hk : k < q) :
      IntervalIntegrable K volume (cuts k) (cuts (k + 1)) := by
    have hstep : cuts k ≤ cuts (k + 1) := by
      dsimp [cuts]
      push_cast
      nlinarith [htwoPi]
    apply hBig.mono_set
    rw [uIcc_of_le hstep, uIcc_of_le hbigOrder]
    intro x hx
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkq : ((k : ℝ) + 1) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hk)
    have hkprod : 0 ≤ (k : ℝ) * (2 * Real.pi) :=
      mul_nonneg hk0 htwoPi.le
    have hprodle : ((k : ℝ) + 1) * (2 * Real.pi) ≤
        (q : ℝ) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_right hkq htwoPi.le
    dsimp [cuts] at hx ⊢
    push_cast at hx
    constructor
    · have hcutLower : -Real.pi ≤
          -Real.pi + (k : ℝ) * (2 * Real.pi) := by
        linarith
      exact hcutLower.trans hx.1
    · have hcutUpper :
          -Real.pi + ((k : ℝ) + 1) * (2 * Real.pi) ≤
            -Real.pi + (2 * Real.pi) * (q : ℝ) := by
        calc
          -Real.pi + ((k : ℝ) + 1) * (2 * Real.pi) ≤
              -Real.pi + (q : ℝ) * (2 * Real.pi) :=
            by simpa [add_comm] using add_le_add_left hprodle (-Real.pi)
          _ = -Real.pi + (2 * Real.pi) * (q : ℝ) := by ring
      exact hx.2.trans hcutUpper
  calc
    ∑ j : Fin q,
          ∫ u in -Real.pi..Real.pi,
            K (u + (j : ℝ) * (2 * Real.pi)) =
        ∑ k ∈ Finset.range q,
          ∫ u in -Real.pi..Real.pi,
            K (u + (k : ℝ) * (2 * Real.pi)) := by
      simpa using (Fin.sum_univ_eq_sum_range
        (fun k : ℕ ↦
          ∫ u in -Real.pi..Real.pi,
            K (u + (k : ℝ) * (2 * Real.pi))) q)
    _ = ∑ k ∈ Finset.range q,
          ∫ s in cuts k..cuts (k + 1), K s := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [intervalIntegral.integral_comp_add_right]
      congr 1
      dsimp [cuts]
      push_cast
      ring
    _ = ∫ s in cuts 0..cuts q, K s := by
      exact intervalIntegral.sum_integral_adjacent_intervals hPiece
    _ = ∫ s in -Real.pi..-Real.pi + (2 * Real.pi) * q, K s := by
      congr 1 <;> dsimp [cuts] <;> ring

/-- Interval-integral form of the exact angular change of variables. -/
theorem intervalIntegral_finiteBlaschkePhaseFiberIntegrand_fundamental
    (g : Circle → G) :
    ∫ s in -Real.pi..-Real.pi + (2 * Real.pi) * q,
        finiteBlaschkePhaseFiberIntegrand a ha g s =
      ∫ t in finiteBlaschkeAngularInverse a ha (-Real.pi)..
          finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi,
        g (Circle.exp t) := by
  have htarget : -Real.pi ≤
      -Real.pi + (2 * Real.pi) * (q : ℝ) := by
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    nlinarith [Real.pi_pos]
  have hsource : finiteBlaschkeAngularInverse a ha (-Real.pi) ≤
      finiteBlaschkeAngularInverse a ha (-Real.pi) + 2 * Real.pi := by
    linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le htarget,
    intervalIntegral.integral_of_le hsource]
  exact integral_finiteBlaschkePhaseFiberIntegrand_fundamentalIoc a ha g

/-- Each translated principal target strip is interval-integrable whenever
the phase integrand is integrable over the complete degree-`q` strip. -/
theorem intervalIntegrable_finiteBlaschkePhaseFiberIntegrand_shift
    (g : Circle → G)
    (hK : IntegrableOn (finiteBlaschkePhaseFiberIntegrand a ha g)
      (Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q)))
    (j : Fin q) :
    IntervalIntegrable
      (fun u ↦ finiteBlaschkePhaseFiberIntegrand a ha g
        (u + (j : ℝ) * (2 * Real.pi)))
      volume (-Real.pi) Real.pi := by
  let K := finiteBlaschkePhaseFiberIntegrand a ha g
  let d : ℝ := (j : ℝ) * (2 * Real.pi)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have htwoPi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hbigOrder : -Real.pi ≤ -Real.pi + (2 * Real.pi) * (q : ℝ) := by
    nlinarith
  have hstep : -Real.pi + d ≤ Real.pi + d := by
    linarith [Real.pi_pos]
  have hjq : ((j : ℝ) + 1) ≤ (q : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr j.isLt)
  have hPiece : IntervalIntegrable K volume
      (-Real.pi + d) (Real.pi + d) := by
    rw [intervalIntegrable_iff, uIoc_of_le hstep]
    apply hK.mono_set
    intro x hx
    constructor
    · have hdnonneg : 0 ≤ d := by
        dsimp [d]
        positivity
      exact (by linarith : -Real.pi ≤ -Real.pi + d) |>.trans_lt hx.1
    · have hupper : Real.pi + d ≤
          -Real.pi + (2 * Real.pi) * (q : ℝ) := by
        dsimp [d]
        nlinarith
      exact hx.2.trans hupper
  have hshift := hPiece.comp_add_right d
  convert hshift using 1 <;> dsimp [d] <;> ring

/-! ### Arbitrary-function sheetwise coarea -/

/-- The explicit angular sheets satisfy the full arbitrary-function
sheetwise area formula.  In particular, the reciprocal-Jacobian fiber sum
of every Haar-integrable Banach-valued function is again Haar-integrable,
and its integral is exactly the original integral. -/
theorem finiteBlaschkeMeasurableFiberEnumeration_sheetwiseAreaFormula :
    FiniteBlaschkeSheetwiseAreaFormula (G := G) c a ha
      (finiteBlaschkeMeasurableFiberEnumeration c a ha) := by
  intro g hg
  let cover := finiteBlaschkeMeasurableFiberEnumeration c a ha
  let S : Circle → G :=
    finiteBlaschkeReciprocalFiberSum c a ha cover g
  let K : ℝ → G := finiteBlaschkePhaseFiberIntegrand a ha g
  let b : ℝ := Complex.arg (finiteBlaschkeBase c a ha : ℂ)
  let r : ℝ := finiteBlaschkeAngularInverse a ha (-Real.pi)
  have hsource : IntegrableOn (fun t ↦ g (Circle.exp t))
      (Set.Ioc r (r + 2 * Real.pi)) := by
    exact CrouzeixFormalization.Integrable.integrableOn_circleExp_Ioc hg r
  have hK : IntegrableOn K
      (Set.Ioc (-Real.pi) (-Real.pi + (2 * Real.pi) * q)) := by
    exact (integrableOn_finiteBlaschkePhaseFiberIntegrand_fundamentalIoc_iff
      a ha g).mpr hsource
  have hshift (j : Fin q) :
      IntervalIntegrable
        (fun u ↦ K (u + (j : ℝ) * (2 * Real.pi)))
        volume (-Real.pi) Real.pi := by
    exact intervalIntegrable_finiteBlaschkePhaseFiberIntegrand_shift
      a ha g hK j
  have hsum : IntervalIntegrable
      (fun u ↦ ∑ j : Fin q, K (u + (j : ℝ) * (2 * Real.pi)))
      volume (-Real.pi) Real.pi := by
    let f : Fin q → ℝ → G :=
      fun j u ↦ K (u + (j : ℝ) * (2 * Real.pi))
    have hraw : IntervalIntegrable (∑ j : Fin q, f j)
        volume (-Real.pi) Real.pi := by
      exact IntervalIntegrable.sum Finset.univ (fun j _ ↦ hshift j)
    have hfun : (∑ j : Fin q, f j) =
        (fun u ↦ ∑ j : Fin q, K (u + (j : ℝ) * (2 * Real.pi))) := by
      funext u
      simp [f]
    rwa [hfun] at hraw
  have hpoint (u : ℝ) (hu : u ∈ Set.Ioc (-Real.pi) Real.pi) :
      S (Circle.exp (b + u)) =
        ∑ j : Fin q, K (u + (j : ℝ) * (2 * Real.pi)) := by
    exact finiteBlaschkeReciprocalFiberSum_exp_baseArg_add c a ha g hu
  have hshiftedS :
      IntervalIntegrable (fun u ↦ S (Circle.exp (b + u)))
        volume (-Real.pi) Real.pi := by
    have hpile : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    rw [intervalIntegrable_iff, uIoc_of_le hpile] at hsum ⊢
    exact (integrableOn_congr_fun
      (fun u hu ↦ (hpoint u hu).symm) measurableSet_Ioc).mp hsum
  have hrealS :
      IntervalIntegrable (fun t ↦ S (Circle.exp t))
        volume (b - Real.pi) (b + Real.pi) := by
    have h := hshiftedS.comp_sub_right b
    simpa [sub_eq_add_neg, add_comm] using h
  have hend : b - Real.pi + 2 * Real.pi = b + Real.pi := by ring
  have hS : Integrable S circleHaar := by
    apply (integrable_circleHaar_iff_integrableOn_circleExp_Ioc
      S (b - Real.pi)).mpr
    rw [hend]
    have horder : b - Real.pi ≤ b + Real.pi := by
      linarith [Real.pi_pos]
    rw [← uIoc_of_le horder, ← intervalIntegrable_iff]
    exact hrealS
  refine ⟨hS, ?_⟩
  have hleftInterval :
      ∫ t in b - Real.pi..b - Real.pi + 2 * Real.pi,
          S (Circle.exp t) =
        ∫ t in r..r + 2 * Real.pi, g (Circle.exp t) := by
    calc
      ∫ t in b - Real.pi..b - Real.pi + 2 * Real.pi,
            S (Circle.exp t) =
          ∫ t in b - Real.pi..b + Real.pi,
            S (Circle.exp t) := by rw [hend]
      _ = ∫ u in -Real.pi..Real.pi,
            S (Circle.exp (b + u)) := by
        symm
        have htranslate := intervalIntegral.integral_comp_add_left
          (f := fun t : ℝ ↦ S (Circle.exp t))
          (a := -Real.pi) (b := Real.pi) b
        simpa [sub_eq_add_neg] using htranslate
      _ = ∫ u in -Real.pi..Real.pi,
            ∑ j : Fin q, K (u + (j : ℝ) * (2 * Real.pi)) := by
        apply intervalIntegral.integral_congr_ae'
        · exact Filter.Eventually.of_forall fun u hu ↦ hpoint u hu
        · exact Filter.Eventually.of_forall fun u hu ↦ by
            exfalso
            nlinarith [Real.pi_pos, hu.1, hu.2]
      _ = ∑ j : Fin q,
            ∫ u in -Real.pi..Real.pi,
              K (u + (j : ℝ) * (2 * Real.pi)) := by
        simpa using intervalIntegral.integral_finset_sum
          (s := Finset.univ) (fun j _ ↦ hshift j)
      _ = ∫ s in -Real.pi..-Real.pi + (2 * Real.pi) * q, K s := by
        exact sum_integral_finiteBlaschkePhaseFiberIntegrand_shifts
          a ha g hK
      _ = ∫ t in r..r + 2 * Real.pi, g (Circle.exp t) := by
        exact intervalIntegral_finiteBlaschkePhaseFiberIntegrand_fundamental
          a ha g
  calc
    ∫ alpha : Circle, S alpha ∂circleHaar =
        (2 * Real.pi)⁻¹ •
          ∫ t in b - Real.pi..b - Real.pi + 2 * Real.pi,
            S (Circle.exp t) :=
      integral_circleHaar_eq_shiftedInterval S (b - Real.pi)
    _ = (2 * Real.pi)⁻¹ •
          ∫ t in r..r + 2 * Real.pi, g (Circle.exp t) := by
      rw [hleftInterval]
    _ = ∫ z : Circle, g z ∂circleHaar :=
      (integral_circleHaar_eq_shiftedInterval g r).symm

end MeasurableSheets

end CrouzeixFormalization
