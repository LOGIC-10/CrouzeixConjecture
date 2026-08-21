import CrouzeixFormalization.AnalyticConvexExhaustion
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finite-trigonometric support regularization

This module develops the remaining positive-curvature realization step for
finite trigonometric support functions.  Its first goal is to remove the
global `curve_mem` field from the regularization problem: positivity of
`p + p''` already forces the canonical support curve to lie in every
prescribed support half-plane.
-/

noncomputable section

open Filter Set
open scoped Topology ComplexConjugate Real

namespace CrouzeixFormalization

local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

theorem orientedCoordinate_angularNormal_angularTangent
    (phi theta : ℝ) :
    orientedCoordinate (angularNormal phi) (angularTangent theta) =
      Real.sin (phi - theta) := by
  simp [angularTangent, angularNormal_eq_circleMap, circleMap,
    orientedCoordinate, Complex.exp_mul_I,
    Complex.sin_ofReal_re, Complex.cos_ofReal_re, Real.sin_sub]
  ring

theorem angularNormal_eq_addCircle_toCircle (theta : ℝ) :
    angularNormal theta =
      ((AddCircle.toCircle (theta : AddCircle (2 * Real.pi)) : Circle) : ℂ) := by
  rw [AddCircle.toCircle_apply_mk]
  simp [angularNormal, Circle.exp]

/-- The canonical support curve descended to the additive angle circle. -/
def FiniteTrigPolynomial.supportCurveCircle (p : FiniteTrigPolynomial) :
    AddCircle (2 * Real.pi) → ℂ :=
  p.supportCurve_periodic.lift

@[simp]
theorem FiniteTrigPolynomial.supportCurveCircle_coe
    (p : FiniteTrigPolynomial) (theta : ℝ) :
    p.supportCurveCircle (theta : AddCircle (2 * Real.pi)) =
      p.supportCurve theta :=
  rfl

theorem FiniteTrigPolynomial.continuous_supportCurveCircle
    (p : FiniteTrigPolynomial) : Continuous p.supportCurveCircle := by
  exact p.analyticOnNhd_supportCurve.continuous.quotient_liftOn' _

/-- The angular normal descended to the additive angle circle. -/
def angularNormalCircle : AddCircle (2 * Real.pi) → ℂ :=
  FiniteTrigPolynomial.angularNormal_periodic.lift

@[simp]
theorem angularNormalCircle_coe (theta : ℝ) :
    angularNormalCircle (theta : AddCircle (2 * Real.pi)) =
      angularNormal theta :=
  rfl

theorem continuous_angularNormalCircle : Continuous angularNormalCircle := by
  exact continuous_angularNormal.quotient_liftOn' _

theorem angularNormalCircle_eq_toCircle
    (theta : AddCircle (2 * Real.pi)) :
    angularNormalCircle theta =
      ((AddCircle.toCircle theta : Circle) : ℂ) := by
  induction theta using QuotientAddGroup.induction_on
  exact angularNormal_eq_addCircle_toCircle _

theorem injective_angularNormalCircle :
    Function.Injective angularNormalCircle := by
  intro theta phi heq
  apply AddCircle.injective_toCircle (by positivity : 2 * Real.pi ≠ 0)
  apply Subtype.ext
  simpa only [← angularNormalCircle_eq_toCircle] using heq

theorem FiniteTrigPolynomial.hasDerivAt_orientedCoordinate_supportCurve
    (p : FiniteTrigPolynomial) (normal : ℂ) (theta : ℝ) :
    HasDerivAt
      (fun s ↦ orientedCoordinate normal (p.supportCurve s))
      (p.curvatureRadius theta *
        orientedCoordinate normal (angularTangent theta)) theta := by
  have hconst : HasDerivAt (fun _ : ℝ ↦ innerSL ℝ normal)
      (0 : ℂ →L[ℝ] ℝ) theta := hasDerivAt_const theta _
  have happ := hconst.clm_apply (p.hasDerivAt_supportCurve theta)
  convert happ using 1 <;>
    simp [innerSL_apply_apply, Complex.inner, orientedCoordinate,
      Complex.mul_re, mul_comm]
  ring

theorem FiniteTrigPolynomial.coordinate_supportCurve_monotoneOn_left
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 ≤ p.curvatureRadius theta)
    (phi : ℝ) :
    MonotoneOn
      (fun theta ↦
        orientedCoordinate (angularNormal phi) (p.supportCurve theta))
      (Set.Icc (phi - Real.pi) phi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg
    (D := Set.Icc (phi - Real.pi) phi) (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun theta ↦
      (p.hasDerivAt_orientedCoordinate_supportCurve
        (angularNormal phi) theta).continuousAt).continuousOn
  · intro theta _
    exact (p.hasDerivAt_orientedCoordinate_supportCurve
      (angularNormal phi) theta).hasDerivWithinAt
  · intro theta htheta
    rw [orientedCoordinate_angularNormal_angularTangent]
    have hi : theta ∈ Set.Ioo (phi - Real.pi) phi := by
      simpa only [interior_Icc] using htheta
    exact mul_nonneg (hcurvature theta)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by
        exact sub_nonneg.mpr hi.2.le)
        (by linarith [hi.1]))

theorem FiniteTrigPolynomial.coordinate_supportCurve_antitoneOn_right
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 ≤ p.curvatureRadius theta)
    (phi : ℝ) :
    AntitoneOn
      (fun theta ↦
        orientedCoordinate (angularNormal phi) (p.supportCurve theta))
      (Set.Icc phi (phi + Real.pi)) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (D := Set.Icc phi (phi + Real.pi)) (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun theta ↦
      (p.hasDerivAt_orientedCoordinate_supportCurve
        (angularNormal phi) theta).continuousAt).continuousOn
  · intro theta _
    exact (p.hasDerivAt_orientedCoordinate_supportCurve
      (angularNormal phi) theta).hasDerivWithinAt
  · intro theta htheta
    rw [orientedCoordinate_angularNormal_angularTangent]
    apply mul_nonpos_of_nonneg_of_nonpos (hcurvature theta)
    have hmem : theta - phi ∈ Set.Icc 0 Real.pi := by
      have hi : theta ∈ Set.Ioo phi (phi + Real.pi) := by
        simpa only [interior_Icc] using htheta
      constructor <;> linarith [hi.1, hi.2]
    rw [show phi - theta = -(theta - phi) by ring, Real.sin_neg]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc hmem)

theorem FiniteTrigPolynomial.coordinate_supportCurve_strictMonoOn_left
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (phi : ℝ) :
    StrictMonoOn
      (fun theta ↦
        orientedCoordinate (angularNormal phi) (p.supportCurve theta))
      (Set.Icc (phi - Real.pi) phi) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos
    (D := Set.Icc (phi - Real.pi) phi) (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun theta ↦
      (p.hasDerivAt_orientedCoordinate_supportCurve
        (angularNormal phi) theta).continuousAt).continuousOn
  · intro theta _
    exact (p.hasDerivAt_orientedCoordinate_supportCurve
      (angularNormal phi) theta).hasDerivWithinAt
  · intro theta htheta
    rw [orientedCoordinate_angularNormal_angularTangent]
    have hi : theta ∈ Set.Ioo (phi - Real.pi) phi := by
      simpa only [interior_Icc] using htheta
    exact mul_pos (hcurvature theta)
      (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hi.2)
        (by linarith [hi.1]))

theorem FiniteTrigPolynomial.coordinate_supportCurve_strictAntiOn_right
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (phi : ℝ) :
    StrictAntiOn
      (fun theta ↦
        orientedCoordinate (angularNormal phi) (p.supportCurve theta))
      (Set.Icc phi (phi + Real.pi)) := by
  apply strictAntiOn_of_hasDerivWithinAt_neg
    (D := Set.Icc phi (phi + Real.pi)) (convex_Icc _ _)
  · exact (continuous_iff_continuousAt.mpr fun theta ↦
      (p.hasDerivAt_orientedCoordinate_supportCurve
        (angularNormal phi) theta).continuousAt).continuousOn
  · intro theta _
    exact (p.hasDerivAt_orientedCoordinate_supportCurve
      (angularNormal phi) theta).hasDerivWithinAt
  · intro theta htheta
    rw [orientedCoordinate_angularNormal_angularTangent]
    have hi : theta ∈ Set.Ioo phi (phi + Real.pi) := by
      simpa only [interior_Icc] using htheta
    have hsin : Real.sin (theta - phi) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hi.1)
        (by linarith [hi.2])
    rw [show phi - theta = -(theta - phi) by ring, Real.sin_neg]
    exact mul_neg_of_pos_of_neg (hcurvature theta) (neg_lt_zero.mpr hsin)

/-- Positive (indeed, merely nonnegative) radius of curvature makes the
canonical finite-trigonometric curve realize all of its prescribed support
inequalities.  This is the global support-realization theorem that was left
as a field in the preliminary interface. -/
theorem FiniteTrigPolynomial.supportCurve_mem_angularSupportBody
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 ≤ p.curvatureRadius theta)
    (theta : ℝ) :
    p.supportCurve theta ∈ angularSupportBody p.eval := by
  intro phi
  let f : ℝ → ℝ := fun s ↦
    orientedCoordinate (angularNormal phi) (p.supportCurve s)
  have hfperiodic : Function.Periodic f (2 * Real.pi) := by
    intro s
    simp only [f, p.supportCurve_periodic s]
  obtain ⟨s, hs, hfs⟩ := hfperiodic.exists_mem_Ico
    Real.two_pi_pos theta (phi - Real.pi)
  have hs' : s ∈ Set.Ico (phi - Real.pi) (phi + Real.pi) := by
    convert hs using 1
    ring_nf
  have hle : f s ≤ f phi := by
    rcases le_total s phi with hsphi | hphis
    · exact p.coordinate_supportCurve_monotoneOn_left hcurvature phi
        ⟨hs'.1, hsphi⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hsphi
    · exact p.coordinate_supportCurve_antitoneOn_right hcurvature phi
        ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hphis, hs'.2.le⟩ hphis
  calc
    orientedCoordinate (angularNormal phi) (p.supportCurve theta) = f theta := rfl
    _ = f s := hfs
    _ ≤ f phi := hle
    _ = p.eval phi := by
      simpa only [f, FiniteTrigPolynomial.supportCurve] using
        orientedCoordinate_angularSupportCurve p.eval p.firstDeriv phi

/-- For strictly positive curvature, a point of the canonical curve has a
unique angular normal (although its real parameter is only unique modulo
`2*pi`). -/
theorem FiniteTrigPolynomial.angularNormal_eq_of_supportCurve_eq
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    {theta phi : ℝ} (heq : p.supportCurve theta = p.supportCurve phi) :
    angularNormal theta = angularNormal phi := by
  let g : ℝ → ℂ × ℂ := fun s ↦
    (p.supportCurve s, angularNormal s)
  have hgperiodic : Function.Periodic g (2 * Real.pi) := by
    intro s
    simp only [g, p.supportCurve_periodic s, angularNormal_periodic s]
  obtain ⟨s, hs, hgs⟩ := hgperiodic.exists_mem_Ico
    Real.two_pi_pos theta (phi - Real.pi)
  have hs' : s ∈ Set.Ico (phi - Real.pi) (phi + Real.pi) := by
    convert hs using 1
    ring_nf
  have hcurve_theta_s : p.supportCurve theta = p.supportCurve s :=
    congrArg Prod.fst hgs
  have hnormal_theta_s : angularNormal theta = angularNormal s :=
    congrArg Prod.snd hgs
  have hcurve_s_phi : p.supportCurve s = p.supportCurve phi :=
    hcurve_theta_s.symm.trans heq
  rcases lt_trichotomy s phi with hlt | hequal | hgt
  · have hstrict := p.coordinate_supportCurve_strictMonoOn_left
        hcurvature phi ⟨hs'.1, hlt.le⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ hlt
    have hcoordinate :
        orientedCoordinate (angularNormal phi) (p.supportCurve s) =
          orientedCoordinate (angularNormal phi) (p.supportCurve phi) := by
      rw [hcurve_s_phi]
    exact (hstrict.ne hcoordinate).elim
  · exact hnormal_theta_s.trans (congrArg angularNormal hequal)
  · have hstrict := p.coordinate_supportCurve_strictAntiOn_right
        hcurvature phi ⟨le_rfl, by linarith [Real.pi_pos]⟩
        ⟨hgt.le, hs'.2.le⟩ hgt
    have hcoordinate :
        orientedCoordinate (angularNormal phi) (p.supportCurve s) =
          orientedCoordinate (angularNormal phi) (p.supportCurve phi) := by
      rw [hcurve_s_phi]
    exact (hstrict.ne hcoordinate).elim

theorem FiniteTrigPolynomial.injective_supportCurveCircle
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta) :
    Function.Injective p.supportCurveCircle := by
  intro theta phi heq
  apply injective_angularNormalCircle
  induction theta using QuotientAddGroup.induction_on with
  | _ theta =>
    induction phi using QuotientAddGroup.induction_on with
    | _ phi =>
      exact p.angularNormal_eq_of_supportCurve_eq hcurvature heq

/-- The canonical curve, bundled as a point of the frontier of its support
body.  Nonnegative curvature is enough for this construction. -/
def FiniteTrigPolynomial.supportCurveFrontier
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 ≤ p.curvatureRadius theta) :
    AddCircle (2 * Real.pi) →
      {z : ℂ // z ∈ frontier (angularSupportBody p.eval)} :=
  fun theta ↦ ⟨p.supportCurveCircle theta, by
    induction theta using QuotientAddGroup.induction_on
    exact angularSupportCurve_mem_frontier
      (p.supportCurve_mem_angularSupportBody hcurvature _)⟩

@[simp]
theorem FiniteTrigPolynomial.coe_supportCurveFrontier
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 ≤ p.curvatureRadius theta)
    (theta : AddCircle (2 * Real.pi)) :
    (p.supportCurveFrontier hcurvature theta : ℂ) =
      p.supportCurveCircle theta :=
  rfl

theorem FiniteTrigPolynomial.continuous_supportCurveFrontier
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 ≤ p.curvatureRadius theta) :
    Continuous (p.supportCurveFrontier hcurvature) := by
  exact p.continuous_supportCurveCircle.subtype_mk _

theorem FiniteTrigPolynomial.surjective_supportCurveFrontier
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (hinterior : (interior (angularSupportBody p.eval)).Nonempty) :
    Function.Surjective
      (p.supportCurveFrontier (fun theta ↦ (hcurvature theta).le)) := by
  have hfrontier : frontier (angularSupportBody p.eval) =
      Set.range p.supportCurve := by
    simpa only [FiniteTrigPolynomial.supportCurve] using
      frontier_angularSupportBody_eq_range hinterior
        (p.supportCurve_mem_angularSupportBody
          (fun theta ↦ (hcurvature theta).le))
        (fun _ _ hz heq ↦
          angularSupportBody_strictExposure_of_hasDerivAt
            p.hasDerivAt_eval hz heq)
  intro z
  have hzrange : (z : ℂ) ∈ Set.range p.supportCurve := by
    rw [← hfrontier]
    exact z.property
  obtain ⟨theta, htheta⟩ := hzrange
  refine ⟨(theta : AddCircle (2 * Real.pi)), ?_⟩
  apply Subtype.ext
  exact htheta

/-- Positive curvature and nonempty interior make the angular support curve a
homeomorphism from the angle circle onto the frontier. -/
noncomputable def FiniteTrigPolynomial.supportCurveFrontierHomeomorph
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (hinterior : (interior (angularSupportBody p.eval)).Nonempty) :
    AddCircle (2 * Real.pi) ≃ₜ
      {z : ℂ // z ∈ frontier (angularSupportBody p.eval)} := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let f := p.supportCurveFrontier (fun theta ↦ (hcurvature theta).le)
  have hfcontinuous : Continuous f :=
    p.continuous_supportCurveFrontier _
  have hfinjective : Function.Injective f := by
    intro theta phi heq
    apply p.injective_supportCurveCircle hcurvature
    exact congrArg Subtype.val heq
  have hfsurjective : Function.Surjective f :=
    p.surjective_supportCurveFrontier hcurvature hinterior
  exact ((isHomeomorph_iff_continuous_bijective).2
    ⟨hfcontinuous, hfinjective, hfsurjective⟩).homeomorph f

@[simp]
theorem FiniteTrigPolynomial.supportCurveFrontierHomeomorph_apply
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (hinterior : (interior (angularSupportBody p.eval)).Nonempty)
    (theta : AddCircle (2 * Real.pi)) :
    p.supportCurveFrontierHomeomorph hcurvature hinterior theta =
      p.supportCurveFrontier (fun phi ↦ (hcurvature phi).le) theta :=
  rfl

theorem FiniteTrigPolynomial.boundaryNormal_eq_angularNormalCircle
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (theta : AddCircle (2 * Real.pi))
    (z : {z : ℂ // z ∈ frontier (angularSupportBody p.eval)})
    (heq : p.supportCurveCircle theta = (z : ℂ)) :
    p.boundaryNormal z = angularNormalCircle theta := by
  induction theta using QuotientAddGroup.induction_on with
  | _ theta =>
    have hexists : ∃ phi, p.supportCurve phi = (z : ℂ) :=
      ⟨theta, heq⟩
    change angularNormal (p.boundaryAngle z) = angularNormal theta
    apply p.angularNormal_eq_of_supportCurve_eq hcurvature
    exact (p.supportCurve_boundaryAngle z hexists).trans heq.symm

/-- The apparently discontinuous choice in `boundaryAngle` is harmless:
strict curvature makes its normal unique.  Consequently continuity of the
Gauss normal is a theorem, not a regularization witness field. -/
theorem FiniteTrigPolynomial.continuous_boundaryNormal_of_curvature_pos
    (p : FiniteTrigPolynomial)
    (hcurvature : ∀ theta, 0 < p.curvatureRadius theta)
    (hinterior : (interior (angularSupportBody p.eval)).Nonempty) :
    Continuous p.boundaryNormal := by
  let e := p.supportCurveFrontierHomeomorph hcurvature hinterior
  have hcontinuous : Continuous
      (fun z ↦ angularNormalCircle (e.symm z)) :=
    continuous_angularNormalCircle.comp e.symm.continuous
  have heq : p.boundaryNormal =
      (fun z ↦ angularNormalCircle (e.symm z)) := by
    funext z
    apply p.boundaryNormal_eq_angularNormalCircle hcurvature
    have hinverse := e.apply_symm_apply z
    exact congrArg Subtype.val hinverse
  rw [heq]
  exact hcontinuous

/-! ## A finite-Fourier positive approximate identity -/

/-- The elementary peak on the angular circle.  Its powers are nonnegative
finite Fourier kernels and concentrate at the zero angle. -/
def circlePeak (theta : AddCircle (2 * Real.pi)) : ℝ :=
  1 + (((AddCircle.toCircle theta : Circle) : ℂ).re)

@[simp]
theorem circlePeak_zero : circlePeak (0 : AddCircle (2 * Real.pi)) = 2 := by
  norm_num [circlePeak]

theorem continuous_circlePeak : Continuous circlePeak := by
  exact continuous_const.add
    (Complex.continuous_re.comp
      (continuous_subtype_val.comp AddCircle.continuous_toCircle))

theorem circlePeak_nonneg (theta : AddCircle (2 * Real.pi)) :
    0 ≤ circlePeak theta := by
  let z : Circle := AddCircle.toCircle theta
  have hre : -1 ≤ (z : ℂ).re := by
    have h := neg_le_of_abs_le (Complex.abs_re_le_norm (z : ℂ))
    simpa using h
  dsimp [circlePeak]
  linarith

theorem circlePeak_lt_two_of_ne_zero
    {theta : AddCircle (2 * Real.pi)} (htheta : theta ≠ 0) :
    circlePeak theta < 2 := by
  let z : Circle := AddCircle.toCircle theta
  have hz_ne : (z : ℂ) ≠ 1 := by
    intro hz
    apply htheta
    apply AddCircle.injective_toCircle (by positivity : 2 * Real.pi ≠ 0)
    apply Subtype.ext
    simpa [z] using hz
  have hre_le : (z : ℂ).re ≤ 1 := by
    calc
      (z : ℂ).re ≤ |(z : ℂ).re| := le_abs_self _
      _ ≤ ‖(z : ℂ)‖ := Complex.abs_re_le_norm _
      _ = 1 := Circle.norm_coe z
  have hre_ne : (z : ℂ).re ≠ 1 := by
    intro hre
    apply hz_ne
    apply Complex.ext
    · simpa using hre
    · have hnormSq := Circle.normSq_coe z
      rw [Complex.normSq_apply, hre] at hnormSq
      norm_num at hnormSq ⊢
      nlinarith [sq_nonneg (z : ℂ).im]
  have hre_lt : (z : ℂ).re < 1 := lt_of_le_of_ne hre_le hre_ne
  dsimp [circlePeak]
  linarith

/-- Total mass of the `n`-th peak kernel (with respect to circle volume). -/
def circlePeakMass (n : ℕ) : ℝ :=
  ∫ theta : AddCircle (2 * Real.pi), circlePeak theta ^ n

theorem circlePeakMass_pos (n : ℕ) : 0 < circlePeakMass n := by
  apply (continuous_circlePeak.pow n)
    |>.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := (0 : AddCircle (2 * Real.pi)))
  · exact HasCompactSupport.of_compactSpace _
  · exact fun theta ↦ pow_nonneg (circlePeak_nonneg theta) n
  · norm_num [circlePeak]

/-- First normal-distance moment of the normalized peak kernel. -/
def circlePeakNormalMoment (n : ℕ) : ℝ :=
  (circlePeakMass n)⁻¹ *
    ∫ theta : AddCircle (2 * Real.pi), circlePeak theta ^ n *
      ‖((AddCircle.toCircle theta : Circle) : ℂ) - 1‖

theorem circlePeakNormalMoment_tendsto_zero :
    Tendsto circlePeakNormalMoment atTop (nhds 0) := by
  let g : AddCircle (2 * Real.pi) → ℝ := fun theta ↦
    ‖((AddCircle.toCircle theta : Circle) : ℂ) - 1‖
  have hg : Continuous g := by
    exact ((continuous_subtype_val.comp AddCircle.continuous_toCircle).sub
      continuous_const).norm
  have htend :=
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (x₀ := (0 : AddCircle (2 * Real.pi))) (s := Set.univ)
      (c := circlePeak) (g := g) (μ := MeasureTheory.volume)
      isCompact_univ continuous_circlePeak.continuousOn
      (by
        intro theta _ htheta
        simpa using circlePeak_lt_two_of_ne_zero htheta)
      (fun theta _ ↦ circlePeak_nonneg theta) (by simp)
      (by simp) hg.continuousOn
  simpa [circlePeakNormalMoment, circlePeakMass, g, smul_eq_mul] using htend

/-- The angular support function as a continuous function on the quotient
circle. -/
def angularSupportFunctionCircle (K : Set ℂ)
    (theta : AddCircle (2 * Real.pi)) : ℝ :=
  orientedSupportFunction K (angularNormalCircle theta)

@[simp]
theorem angularSupportFunctionCircle_coe (K : Set ℂ) (theta : ℝ) :
    angularSupportFunctionCircle K (theta : AddCircle (2 * Real.pi)) =
      angularSupportFunction K theta :=
  rfl

theorem continuous_angularSupportFunctionCircle
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous (angularSupportFunctionCircle K) := by
  exact (continuous_orientedSupportFunction hK hne).comp
    continuous_angularNormalCircle

theorem norm_angularNormalCircle_sub (theta phi : AddCircle (2 * Real.pi)) :
    ‖angularNormalCircle (theta - phi) - angularNormalCircle theta‖ =
      ‖angularNormalCircle phi - 1‖ := by
  let a : Circle := AddCircle.toCircle theta
  let b : Circle := AddCircle.toCircle phi
  have ha : ‖(a : ℂ)‖ = 1 := Circle.norm_coe a
  have hb : ‖(b : ℂ)‖ = 1 := Circle.norm_coe b
  have hbne : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
  have hbinv : ‖((b : ℂ)⁻¹)‖ = 1 := by simp [hb]
  rw [angularNormalCircle_eq_toCircle,
    angularNormalCircle_eq_toCircle,
    angularNormalCircle_eq_toCircle]
  change ‖((AddCircle.toCircle (theta - phi) : Circle) : ℂ) - (a : ℂ)‖ =
    ‖(b : ℂ) - 1‖
  rw [show theta - phi = theta + (-phi) by abel,
    AddCircle.toCircle_add, AddCircle.toCircle_neg]
  change ‖(a : ℂ) * (b : ℂ)⁻¹ - (a : ℂ)‖ = ‖(b : ℂ) - 1‖
  calc
    ‖(a : ℂ) * (b : ℂ)⁻¹ - (a : ℂ)‖ =
        ‖(a : ℂ) * ((b : ℂ)⁻¹ - 1)‖ := by ring_nf
    _ = ‖((b : ℂ)⁻¹ - 1)‖ := by rw [norm_mul, ha, one_mul]
    _ = ‖((b : ℂ)⁻¹ * (1 - (b : ℂ)))‖ := by
      congr 1
      rw [mul_sub, mul_one, inv_mul_cancel₀ hbne]
    _ = ‖(b : ℂ) - 1‖ := by
      rw [norm_mul, hbinv, one_mul, norm_sub_rev]

/-- Convolution of a support function with the normalized finite peak
kernel, written in the form that preserves support inequalities. -/
def peakRegularizedSupportCircle (K : Set ℂ) (n : ℕ)
    (theta : AddCircle (2 * Real.pi)) : ℝ :=
  (circlePeakMass n)⁻¹ *
    ∫ phi : AddCircle (2 * Real.pi),
      circlePeak phi ^ n * angularSupportFunctionCircle K (theta - phi)

/-- The same convolution pulled back to the real angular parameter. -/
def peakRegularizedSupport (K : Set ℂ) (n : ℕ) (theta : ℝ) : ℝ :=
  peakRegularizedSupportCircle K n (theta : AddCircle (2 * Real.pi))

theorem normalized_circlePeak_integral (n : ℕ) :
    (circlePeakMass n)⁻¹ *
      ∫ phi : AddCircle (2 * Real.pi), circlePeak phi ^ n = 1 := by
  exact inv_mul_cancel₀ (circlePeakMass_pos n).ne'

theorem abs_angularSupportFunctionCircle_sub_le
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (theta phi : AddCircle (2 * Real.pi)) :
    |angularSupportFunctionCircle K (theta - phi) -
        angularSupportFunctionCircle K theta| ≤
      R * ‖angularNormalCircle phi - 1‖ := by
  have h := abs_orientedSupportFunction_sub_le_of_norm_le
    hK hne hR (angularNormalCircle (theta - phi))
      (angularNormalCircle theta)
  simpa only [angularSupportFunctionCircle,
    norm_angularNormalCircle_sub] using h

/-- Quantitative uniform approximation: the error is bounded by the radius
of `K` times the first normal-distance moment of the peak kernel. -/
theorem abs_peakRegularizedSupportCircle_sub_le
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    {R : ℝ} (hR : ∀ z ∈ K, ‖z‖ ≤ R)
    (n : ℕ) (theta : AddCircle (2 * Real.pi)) :
    |peakRegularizedSupportCircle K n theta -
        angularSupportFunctionCircle K theta| ≤
      R * circlePeakNormalMoment n := by
  let w : AddCircle (2 * Real.pi) → ℝ := fun phi ↦ circlePeak phi ^ n
  let h : AddCircle (2 * Real.pi) → ℝ := fun phi ↦
    angularSupportFunctionCircle K (theta - phi)
  let h₀ : ℝ := angularSupportFunctionCircle K theta
  let g : AddCircle (2 * Real.pi) → ℝ := fun phi ↦
    ‖angularNormalCircle phi - 1‖
  have hwcont : Continuous w := continuous_circlePeak.pow n
  have hhcont : Continuous h :=
    (continuous_angularSupportFunctionCircle hK hne).comp
      (continuous_const.sub continuous_id)
  have hgcont : Continuous g :=
    (continuous_angularNormalCircle.sub continuous_const).norm
  have hw : MeasureTheory.Integrable w := by
    simpa only [MeasureTheory.integrableOn_univ] using
      hwcont.continuousOn.integrableOn_compact isCompact_univ
  have hwh : MeasureTheory.Integrable (fun phi ↦ w phi * h phi) :=
    by
      simpa only [MeasureTheory.integrableOn_univ] using
        (hwcont.mul hhcont).continuousOn.integrableOn_compact isCompact_univ
  have hwconst : MeasureTheory.Integrable (fun phi ↦ w phi * h₀) :=
    hw.mul_const h₀
  have hwdiff : MeasureTheory.Integrable
      (fun phi ↦ w phi * (h phi - h₀)) :=
    by
      simpa only [MeasureTheory.integrableOn_univ] using
        (hwcont.mul (hhcont.sub continuous_const)).continuousOn
          |>.integrableOn_compact isCompact_univ
  have hwg : MeasureTheory.Integrable (fun phi ↦ w phi * g phi) :=
    by
      simpa only [MeasureTheory.integrableOn_univ] using
        (hwcont.mul hgcont).continuousOn.integrableOn_compact isCompact_univ
  have hwabs : MeasureTheory.Integrable
      (fun phi ↦ w phi * |h phi - h₀|) := by
    simpa only [MeasureTheory.integrableOn_univ] using
      (hwcont.mul (hhcont.sub continuous_const).abs).continuousOn
        |>.integrableOn_compact isCompact_univ
  have hRwG : MeasureTheory.Integrable (fun phi ↦ R * (w phi * g phi)) :=
    hwg.const_mul R
  have hw_nonneg : ∀ phi, 0 ≤ w phi := fun phi ↦
    pow_nonneg (circlePeak_nonneg phi) n
  have hmpos : 0 < circlePeakMass n := circlePeakMass_pos n
  have hdiffIntegral :
      (∫ phi, w phi * h phi) - (∫ phi, w phi) * h₀ =
        ∫ phi, w phi * (h phi - h₀) := by
    rw [← MeasureTheory.integral_mul_const]
    rw [← MeasureTheory.integral_sub hwh hwconst]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with phi
    ring
  have herror : peakRegularizedSupportCircle K n theta - h₀ =
      (circlePeakMass n)⁻¹ *
        ∫ phi, w phi * (h phi - h₀) := by
    rw [peakRegularizedSupportCircle]
    change (circlePeakMass n)⁻¹ * (∫ phi, w phi * h phi) - h₀ = _
    have hmass : circlePeakMass n = ∫ phi, w phi := rfl
    have hmassne : (∫ phi, w phi) ≠ 0 := by
      rw [← hmass]
      exact hmpos.ne'
    rw [hmass]
    calc
      (∫ phi, w phi)⁻¹ * (∫ phi, w phi * h phi) - h₀ =
          (∫ phi, w phi)⁻¹ *
            ((∫ phi, w phi * h phi) - (∫ phi, w phi) * h₀) := by
              field_simp [hmassne]
      _ = _ := by rw [hdiffIntegral]
  rw [show angularSupportFunctionCircle K theta = h₀ by rfl, herror]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hmpos)]
  calc
    (circlePeakMass n)⁻¹ *
        |∫ phi, w phi * (h phi - h₀)| ≤
      (circlePeakMass n)⁻¹ *
        ∫ phi, |w phi * (h phi - h₀)| := by
          gcongr
          simpa only [Real.norm_eq_abs] using
            (MeasureTheory.norm_integral_le_integral_norm
              (fun phi ↦ w phi * (h phi - h₀)))
    _ = (circlePeakMass n)⁻¹ *
        ∫ phi, w phi * |h phi - h₀| := by
          congr 1
          apply MeasureTheory.integral_congr_ae
          filter_upwards with phi
          rw [abs_mul, abs_of_nonneg (hw_nonneg phi)]
    _ ≤ (circlePeakMass n)⁻¹ *
        ∫ phi, R * (w phi * g phi) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hmpos.le)
          apply MeasureTheory.integral_mono hwabs hRwG
          intro phi
          have hsupport := abs_angularSupportFunctionCircle_sub_le
            hK hne hR theta phi
          change |h phi - h₀| ≤ R * g phi at hsupport
          calc
            w phi * |h phi - h₀| ≤ w phi * (R * g phi) :=
              mul_le_mul_of_nonneg_left hsupport (hw_nonneg phi)
            _ = R * (w phi * g phi) := by ring
    _ = R * circlePeakNormalMoment n := by
      rw [MeasureTheory.integral_const_mul]
      simp only [circlePeakNormalMoment, w, g]
      simp_rw [angularNormalCircle_eq_toCircle]
      ring

/-! ### Bounded Fourier subspaces -/

/-- Fourier monomials with integer frequency between `-n` and `n`. -/
noncomputable def boundedFourierGenerators (n : ℕ) :
    Finset C(AddCircle (2 * Real.pi), ℂ) :=
  by
    classical
    exact (Finset.Icc (-(n : ℤ)) (n : ℤ)).image
      (fun k ↦ fourier (T := 2 * Real.pi) k)

/-- The finite-dimensional subspace of complex trigonometric polynomials of
degree at most `n`. -/
def boundedFourierSubmodule (n : ℕ) :
    Submodule ℂ C(AddCircle (2 * Real.pi), ℂ) :=
  Submodule.span ℂ (boundedFourierGenerators n :
    Set C(AddCircle (2 * Real.pi), ℂ))

noncomputable instance finiteDimensional_boundedFourierSubmodule (n : ℕ) :
    FiniteDimensional ℂ (boundedFourierSubmodule n) := by
  unfold boundedFourierSubmodule
  infer_instance

theorem boundedFourierSubmodule_isClosed (n : ℕ) :
    IsClosed (boundedFourierSubmodule n :
      Set C(AddCircle (2 * Real.pi), ℂ)) :=
  (boundedFourierSubmodule n).closed_of_finiteDimensional

theorem fourier_mem_boundedFourierSubmodule
    {n : ℕ} {k : ℤ} (hk : -(n : ℤ) ≤ k ∧ k ≤ (n : ℤ)) :
    fourier (T := 2 * Real.pi) k ∈ boundedFourierSubmodule n := by
  classical
  apply Submodule.subset_span
  change fourier (T := 2 * Real.pi) k ∈ boundedFourierGenerators n
  rw [boundedFourierGenerators, Finset.mem_image]
  exact ⟨k, Finset.mem_Icc.mpr hk, rfl⟩

theorem one_mem_boundedFourierSubmodule (n : ℕ) :
    (1 : C(AddCircle (2 * Real.pi), ℂ)) ∈
      boundedFourierSubmodule n := by
  have hzero : fourier (T := 2 * Real.pi) 0 ∈
      boundedFourierSubmodule n :=
    fourier_mem_boundedFourierSubmodule (by constructor <;> omega)
  have heq : fourier (T := 2 * Real.pi) 0 =
      (1 : C(AddCircle (2 * Real.pi), ℂ)) := by
    ext theta
    exact fourier_zero
  rwa [heq] at hzero

/-- Multiplication adds Fourier degree bounds. -/
theorem mul_mem_boundedFourierSubmodule
    {m n : ℕ} {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : f ∈ boundedFourierSubmodule m)
    (hg : g ∈ boundedFourierSubmodule n) :
    f * g ∈ boundedFourierSubmodule (m + n) := by
  classical
  apply LinearMap.BilinMap.apply_apply_mem_of_mem_span
    (boundedFourierSubmodule (m + n))
    (boundedFourierGenerators m : Set C(AddCircle (2 * Real.pi), ℂ))
    (boundedFourierGenerators n : Set C(AddCircle (2 * Real.pi), ℂ))
    (LinearMap.mul ℂ C(AddCircle (2 * Real.pi), ℂ)) _ f g hf hg
  intro u hu v hv
  change u ∈ boundedFourierGenerators m at hu
  change v ∈ boundedFourierGenerators n at hv
  rw [boundedFourierGenerators, Finset.mem_image] at hu hv
  obtain ⟨i, hi, rfl⟩ := hu
  obtain ⟨j, hj, rfl⟩ := hv
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hij : -((m + n : ℕ) : ℤ) ≤ i + j ∧
      i + j ≤ ((m + n : ℕ) : ℤ) := by
    norm_num at hi' hj' ⊢
    constructor <;> omega
  have hmem := fourier_mem_boundedFourierSubmodule hij
  convert hmem using 1
  ext theta
  exact fourier_add.symm

/-- The translate of the basic peak kernel, bundled as a complex-valued
trigonometric polynomial in the first variable.  Writing it explicitly in
the Fourier basis makes its finite degree independent of any later integral
argument. -/
def circlePeakShiftComplex (phi : AddCircle (2 * Real.pi)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  (1 : C(AddCircle (2 * Real.pi), ℂ)) +
    (((2 : ℂ)⁻¹ *
      (((AddCircle.toCircle phi : Circle) : ℂ)⁻¹)) •
        fourier (T := 2 * Real.pi) 1) +
    (((2 : ℂ)⁻¹ *
      ((AddCircle.toCircle phi : Circle) : ℂ)) •
        fourier (T := 2 * Real.pi) (-1))

@[simp]
theorem circlePeakShiftComplex_apply
    (theta phi : AddCircle (2 * Real.pi)) :
    circlePeakShiftComplex phi theta =
      (circlePeak (theta - phi) : ℂ) := by
  let a : Circle := AddCircle.toCircle theta
  let b : Circle := AddCircle.toCircle phi
  have hbne : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
  rw [circlePeakShiftComplex]
  simp only [ContinuousMap.add_apply, ContinuousMap.one_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [fourier_one]
  have hneg : fourier (T := 2 * Real.pi) (-1) theta =
      conj (a : ℂ) := by
    rw [show (-1 : ℤ) = -(1 : ℤ) by norm_num, fourier_neg,
      fourier_one]
  rw [hneg]
  have hshift : ((AddCircle.toCircle (theta - phi) : Circle) : ℂ) =
      (a : ℂ) * (b : ℂ)⁻¹ := by
    rw [show theta - phi = theta + (-phi) by abel,
      AddCircle.toCircle_add, AddCircle.toCircle_neg]
    rfl
  have hconja : conj (a : ℂ) = (a : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj]
    rfl
  have hconjb : conj (b : ℂ) = (b : ℂ)⁻¹ := by
    rw [← Circle.coe_inv_eq_conj]
    rfl
  change 1 + (2 : ℂ)⁻¹ * (b : ℂ)⁻¹ * (a : ℂ) +
      (2 : ℂ)⁻¹ * (b : ℂ) * conj (a : ℂ) =
    ((1 + (((AddCircle.toCircle (theta - phi) : Circle) : ℂ)).re : ℝ) : ℂ)
  rw [Complex.ofReal_add, Complex.ofReal_one,
    Complex.re_eq_add_conj, hshift,
    map_mul, map_inv₀, hconja, hconjb]
  field_simp
  ring

theorem circlePeakShiftComplex_mem_boundedFourierSubmodule
    (phi : AddCircle (2 * Real.pi)) :
    circlePeakShiftComplex phi ∈ boundedFourierSubmodule 1 := by
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact one_mem_boundedFourierSubmodule 1
    · apply Submodule.smul_mem
      exact fourier_mem_boundedFourierSubmodule (by constructor <;> norm_num)
  · apply Submodule.smul_mem
    exact fourier_mem_boundedFourierSubmodule (by constructor <;> norm_num)

/-- A power of a degree-one Fourier polynomial has degree at most its
exponent. -/
theorem pow_mem_boundedFourierSubmodule
    {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : f ∈ boundedFourierSubmodule 1) (n : ℕ) :
    f ^ n ∈ boundedFourierSubmodule n := by
  induction n with
  | zero => simpa using one_mem_boundedFourierSubmodule 0
  | succ n ih =>
      rw [pow_succ]
      simpa only [Nat.add_comm n 1] using
        mul_mem_boundedFourierSubmodule ih hf

/-- The reverse-convolution integrand as a continuous function of the output
angle.  Every value is a Fourier polynomial of degree at most `n`. -/
def reversePeakIntegrand (K : Set ℂ) (n : ℕ)
    (phi : AddCircle (2 * Real.pi)) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  (angularSupportFunctionCircle K phi : ℂ) •
    circlePeakShiftComplex phi ^ n

@[simp]
theorem reversePeakIntegrand_apply
    (K : Set ℂ) (n : ℕ)
    (phi theta : AddCircle (2 * Real.pi)) :
    reversePeakIntegrand K n phi theta =
      (angularSupportFunctionCircle K phi : ℂ) *
        (circlePeak (theta - phi) : ℂ) ^ n := by
  simp [reversePeakIntegrand]

theorem continuous_reversePeakIntegrand
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    Continuous (reversePeakIntegrand K n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun q :
      AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
    (angularSupportFunctionCircle K q.1 : ℂ) *
      (circlePeak (q.2 - q.1) : ℂ) ^ n) := by
    exact
      (Complex.continuous_ofReal.comp
          ((continuous_angularSupportFunctionCircle hK hne).comp
            continuous_fst)).mul
        ((Complex.continuous_ofReal.comp
          (continuous_circlePeak.comp
            (continuous_snd.sub continuous_fst))).pow n)
  simpa [Function.uncurry] using h

theorem integrable_reversePeakIntegrand
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    MeasureTheory.Integrable (reversePeakIntegrand K n) := by
  simpa only [MeasureTheory.integrableOn_univ] using
    (continuous_reversePeakIntegrand hK hne n).continuousOn
      |>.integrableOn_compact isCompact_univ

/-- Unnormalised reverse convolution, integrated in the Banach space of
continuous circle functions. -/
def reversePeakIntegral (K : Set ℂ) (n : ℕ) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ∫ phi : AddCircle (2 * Real.pi), reversePeakIntegrand K n phi

theorem reversePeakIntegral_apply
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) (theta : AddCircle (2 * Real.pi)) :
    reversePeakIntegral K n theta =
      ∫ phi : AddCircle (2 * Real.pi),
        (angularSupportFunctionCircle K phi : ℂ) *
          (circlePeak (theta - phi) : ℂ) ^ n := by
  rw [reversePeakIntegral,
    ContinuousMap.integral_apply (integrable_reversePeakIntegrand hK hne n)]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with phi
  exact reversePeakIntegrand_apply K n phi theta

theorem reversePeakIntegrand_mem_boundedFourierSubmodule
    (K : Set ℂ) (n : ℕ) (phi : AddCircle (2 * Real.pi)) :
    reversePeakIntegrand K n phi ∈ boundedFourierSubmodule n := by
  apply Submodule.smul_mem
  exact pow_mem_boundedFourierSubmodule
    (circlePeakShiftComplex_mem_boundedFourierSubmodule phi) n

/-- A Bochner integral of the reverse-convolution integrands remains in the
closed finite-dimensional Fourier subspace. -/
theorem reversePeakIntegral_mem_boundedFourierSubmodule
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    reversePeakIntegral K n ∈ boundedFourierSubmodule n := by
  let S : Submodule ℂ C(AddCircle (2 * Real.pi), ℂ) :=
    boundedFourierSubmodule n
  letI : IsClosed (S : Set C(AddCircle (2 * Real.pi), ℂ)) := by
    simpa only [S] using boundedFourierSubmodule_isClosed n
  let q : C(AddCircle (2 * Real.pi), ℂ) →L[ℂ]
      C(AddCircle (2 * Real.pi), ℂ) ⧸ S :=
    LinearMap.mkContinuous S.mkQ 1 (fun f ↦ by
      simpa only [one_mul] using Submodule.Quotient.norm_mk_le S f)
  have hint := integrable_reversePeakIntegrand hK hne n
  have hqint := q.integral_comp_comm hint
  rw [reversePeakIntegral]
  change (∫ phi, reversePeakIntegrand K n phi) ∈ S
  rw [← Submodule.Quotient.mk_eq_zero]
  change q (∫ phi, reversePeakIntegrand K n phi) = 0
  rw [← hqint]
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with phi
  change Submodule.Quotient.mk (reversePeakIntegrand K n phi) = 0
  exact (Submodule.Quotient.mk_eq_zero S).2
    (reversePeakIntegrand_mem_boundedFourierSubmodule K n phi)

/-- Haar invariance under `phi ↦ theta - phi` identifies the reverse and
forward convolution formulas. -/
theorem integral_angularSupport_mul_peak_sub_eq
    (K : Set ℂ) (n : ℕ) (theta : AddCircle (2 * Real.pi)) :
    (∫ phi : AddCircle (2 * Real.pi),
        (angularSupportFunctionCircle K phi : ℂ) *
          (circlePeak (theta - phi) : ℂ) ^ n) =
      ∫ phi : AddCircle (2 * Real.pi),
        (circlePeak phi : ℂ) ^ n *
          (angularSupportFunctionCircle K (theta - phi) : ℂ) := by
  conv_lhs =>
    rw [← MeasureTheory.integral_add_left_eq_self theta
      (f := fun phi : AddCircle (2 * Real.pi) ↦
        (angularSupportFunctionCircle K phi : ℂ) *
          (circlePeak (theta - phi) : ℂ) ^ n),
      ← MeasureTheory.integral_neg_eq_self]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with phi
  have hsub : theta + -phi = theta - phi := by abel
  rw [hsub]
  have hpeak : theta - (theta - phi) = phi := by abel
  rw [hpeak]
  ring

/-- The normalized reverse convolution, now a finite Fourier polynomial as
a bundled continuous map. -/
def reversePeakRegularizedComplex (K : Set ℂ) (n : ℕ) :
    C(AddCircle (2 * Real.pi), ℂ) :=
  ((circlePeakMass n : ℂ)⁻¹) • reversePeakIntegral K n

theorem reversePeakRegularizedComplex_mem_boundedFourierSubmodule
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    reversePeakRegularizedComplex K n ∈ boundedFourierSubmodule n := by
  exact Submodule.smul_mem _ _
    (reversePeakIntegral_mem_boundedFourierSubmodule hK hne n)

@[simp]
theorem reversePeakRegularizedComplex_apply
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) (theta : AddCircle (2 * Real.pi)) :
    reversePeakRegularizedComplex K n theta =
      (peakRegularizedSupportCircle K n theta : ℂ) := by
  rw [reversePeakRegularizedComplex]
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  rw [reversePeakIntegral_apply hK hne,
    integral_angularSupport_mul_peak_sub_eq]
  rw [peakRegularizedSupportCircle]
  rw [Complex.ofReal_mul, Complex.ofReal_inv]
  rw [← integral_complex_ofReal]
  congr 1
  exact_mod_cast rfl

/-! ### Real trigonometric-polynomial algebra -/

/-- The zero real trigonometric polynomial. -/
def FiniteTrigPolynomial.zero : FiniteTrigPolynomial where
  frequencies := ∅
  cosineCoeff := 0
  sineCoeff := 0

@[simp]
theorem FiniteTrigPolynomial.eval_zero (theta : ℝ) :
    FiniteTrigPolynomial.zero.eval theta = 0 := by
  simp [FiniteTrigPolynomial.zero, FiniteTrigPolynomial.eval]

/-- A single real cosine/sine mode. -/
def FiniteTrigPolynomial.single (k : ℕ) (a b : ℝ) :
    FiniteTrigPolynomial where
  frequencies := {k}
  cosineCoeff := fun j ↦ if j = k then a else 0
  sineCoeff := fun j ↦ if j = k then b else 0

@[simp]
theorem FiniteTrigPolynomial.eval_single
    (k : ℕ) (a b theta : ℝ) :
    (FiniteTrigPolynomial.single k a b).eval theta =
      a * Real.cos ((k : ℝ) * theta) +
        b * Real.sin ((k : ℝ) * theta) := by
  simp [FiniteTrigPolynomial.single, FiniteTrigPolynomial.eval,
    FiniteTrigPolynomial.term]

/-- Real scalar multiplication of a trigonometric polynomial. -/
def FiniteTrigPolynomial.realSMul (a : ℝ)
    (p : FiniteTrigPolynomial) : FiniteTrigPolynomial where
  frequencies := p.frequencies
  cosineCoeff := fun k ↦ a * p.cosineCoeff k
  sineCoeff := fun k ↦ a * p.sineCoeff k

theorem FiniteTrigPolynomial.eval_realSMul
    (a : ℝ) (p : FiniteTrigPolynomial) (theta : ℝ) :
    (p.realSMul a).eval theta = a * p.eval theta := by
  unfold FiniteTrigPolynomial.eval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [FiniteTrigPolynomial.realSMul, FiniteTrigPolynomial.term]
  ring

/-- Addition with coefficients explicitly zero-extended away from each
operand's declared finite support. -/
def FiniteTrigPolynomial.add (p q : FiniteTrigPolynomial) :
    FiniteTrigPolynomial where
  frequencies := p.frequencies ∪ q.frequencies
  cosineCoeff := fun k ↦
    (if k ∈ p.frequencies then p.cosineCoeff k else 0) +
      (if k ∈ q.frequencies then q.cosineCoeff k else 0)
  sineCoeff := fun k ↦
    (if k ∈ p.frequencies then p.sineCoeff k else 0) +
      (if k ∈ q.frequencies then q.sineCoeff k else 0)

theorem FiniteTrigPolynomial.term_add
    (p q : FiniteTrigPolynomial) (k : ℕ) (theta : ℝ) :
    (p.add q).term k theta =
      (if k ∈ p.frequencies then p.term k theta else 0) +
        (if k ∈ q.frequencies then q.term k theta else 0) := by
  by_cases hp : k ∈ p.frequencies <;>
    by_cases hq : k ∈ q.frequencies <;>
      (simp [FiniteTrigPolynomial.add, FiniteTrigPolynomial.term, hp, hq]; try ring)

theorem FiniteTrigPolynomial.eval_add
    (p q : FiniteTrigPolynomial) (theta : ℝ) :
    (p.add q).eval theta = p.eval theta + q.eval theta := by
  unfold FiniteTrigPolynomial.eval
  rw [Finset.sum_congr rfl (fun k _ ↦ p.term_add q k theta)]
  rw [Finset.sum_add_distrib]
  congr 1
  · symm
    change (∑ k ∈ p.frequencies, p.term k theta) =
      ∑ k ∈ p.frequencies ∪ q.frequencies,
        if k ∈ p.frequencies then p.term k theta else 0
    calc
      (∑ k ∈ p.frequencies, p.term k theta) =
          ∑ k ∈ p.frequencies,
            if k ∈ p.frequencies then p.term k theta else 0 := by
              apply Finset.sum_congr rfl
              intro k hk
              simp [hk]
      _ = _ := Finset.sum_subset
        (f := fun k ↦ if k ∈ p.frequencies then p.term k theta else 0)
        Finset.subset_union_left (by
        intro k _ hk
        simp [hk])
  · symm
    change (∑ k ∈ q.frequencies, q.term k theta) =
      ∑ k ∈ p.frequencies ∪ q.frequencies,
        if k ∈ q.frequencies then q.term k theta else 0
    calc
      (∑ k ∈ q.frequencies, q.term k theta) =
          ∑ k ∈ q.frequencies,
            if k ∈ q.frequencies then q.term k theta else 0 := by
              apply Finset.sum_congr rfl
              intro k hk
              simp [hk]
      _ = _ := Finset.sum_subset
        (f := fun k ↦ if k ∈ q.frequencies then q.term k theta else 0)
        Finset.subset_union_right (by
        intro k _ hk
        simp [hk])

/-- Additive inverse in the real trigonometric-polynomial algebra. -/
def FiniteTrigPolynomial.neg (p : FiniteTrigPolynomial) :
    FiniteTrigPolynomial :=
  p.realSMul (-1)

theorem FiniteTrigPolynomial.eval_neg
    (p : FiniteTrigPolynomial) (theta : ℝ) :
    p.neg.eval theta = -p.eval theta := by
  rw [FiniteTrigPolynomial.neg, p.eval_realSMul]
  ring

/-- Subtraction in the real trigonometric-polynomial algebra. -/
def FiniteTrigPolynomial.sub (p q : FiniteTrigPolynomial) :
    FiniteTrigPolynomial :=
  p.add q.neg

theorem FiniteTrigPolynomial.eval_sub
    (p q : FiniteTrigPolynomial) (theta : ℝ) :
    (p.sub q).eval theta = p.eval theta - q.eval theta := by
  rw [FiniteTrigPolynomial.sub, p.eval_add, q.eval_neg]
  ring

/-- A complex circle function has a real trigonometric decomposition if its
real and imaginary parts are represented by finite real trigonometric
polynomials. -/
def HasRealTrigDecomposition
    (f : C(AddCircle (2 * Real.pi), ℂ)) : Prop :=
  ∃ p q : FiniteTrigPolynomial, ∀ theta : ℝ,
    f (theta : AddCircle (2 * Real.pi)) =
      (p.eval theta : ℂ) + (q.eval theta : ℂ) * Complex.I

theorem hasRealTrigDecomposition_zero :
    HasRealTrigDecomposition
      (0 : C(AddCircle (2 * Real.pi), ℂ)) := by
  refine ⟨FiniteTrigPolynomial.zero, FiniteTrigPolynomial.zero, ?_⟩
  intro theta
  simp

theorem HasRealTrigDecomposition.add
    {f g : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : HasRealTrigDecomposition f)
    (hg : HasRealTrigDecomposition g) :
    HasRealTrigDecomposition (f + g) := by
  obtain ⟨p, q, hpq⟩ := hf
  obtain ⟨r, s, hrs⟩ := hg
  refine ⟨p.add r, q.add s, ?_⟩
  intro theta
  rw [ContinuousMap.add_apply, hpq theta, hrs theta,
    p.eval_add, q.eval_add]
  push_cast
  ring

theorem HasRealTrigDecomposition.smul
    {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : HasRealTrigDecomposition f) (c : ℂ) :
    HasRealTrigDecomposition (c • f) := by
  obtain ⟨p, q, hpq⟩ := hf
  rcases c with ⟨a, b⟩
  let realPart : FiniteTrigPolynomial :=
    (p.realSMul a).sub (q.realSMul b)
  let imagPart : FiniteTrigPolynomial :=
    (p.realSMul b).add (q.realSMul a)
  refine ⟨realPart, imagPart, ?_⟩
  intro theta
  rw [ContinuousMap.smul_apply, smul_eq_mul, hpq theta]
  simp only [realPart, imagPart, FiniteTrigPolynomial.eval_sub,
    FiniteTrigPolynomial.eval_add, FiniteTrigPolynomial.eval_realSMul]
  push_cast
  apply Complex.ext <;> (simp [Complex.mul_re, Complex.mul_im]; try ring)

theorem fourier_nonneg_decomposition
    {k : ℤ} (hk : 0 ≤ k) :
    HasRealTrigDecomposition (fourier (T := 2 * Real.pi) k) := by
  let m : ℕ := k.toNat
  refine ⟨FiniteTrigPolynomial.single m 1 0,
    FiniteTrigPolynomial.single m 0 1, ?_⟩
  intro theta
  rw [fourier_coe_apply]
  simp only [FiniteTrigPolynomial.eval_single, one_mul, zero_mul,
    zero_add]
  have hk_cast : (k : ℂ) = (m : ℂ) := by
    norm_cast
    exact (Int.toNat_of_nonneg hk).symm
  have harg :
      (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (theta : ℂ)) /
          (2 * (Real.pi : ℂ)) =
        (((m : ℝ) * theta : ℝ) : ℂ) * Complex.I := by
    rw [hk_cast]
    field_simp [Real.pi_ne_zero]
    push_cast
    ring
  have hden : ((2 * Real.pi : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := Complex.ofReal_mul 2 Real.pi
  rw [hden]
  rw [harg, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

theorem fourier_neg_decomposition
    {k : ℤ} (hk : k < 0) :
    HasRealTrigDecomposition (fourier (T := 2 * Real.pi) k) := by
  let m : ℕ := k.natAbs
  refine ⟨FiniteTrigPolynomial.single m 1 0,
    FiniteTrigPolynomial.single m 0 (-1), ?_⟩
  intro theta
  rw [fourier_coe_apply]
  simp only [FiniteTrigPolynomial.eval_single, one_mul, zero_mul,
    zero_add, neg_one_mul]
  have hk_cast : (k : ℂ) = -(m : ℂ) := by
    norm_cast
    simpa [m] using (Int.eq_neg_natAbs_of_nonpos hk.le)
  have harg :
      (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (theta : ℂ)) /
          (2 * (Real.pi : ℂ)) =
        ((-((m : ℝ) * theta) : ℝ) : ℂ) * Complex.I := by
    rw [hk_cast]
    field_simp [Real.pi_ne_zero]
    push_cast
    ring
  have hden : ((2 * Real.pi : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := Complex.ofReal_mul 2 Real.pi
  rw [hden]
  rw [harg, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

theorem fourier_hasRealTrigDecomposition (k : ℤ) :
    HasRealTrigDecomposition (fourier (T := 2 * Real.pi) k) := by
  by_cases hk : 0 ≤ k
  · exact fourier_nonneg_decomposition hk
  · exact fourier_neg_decomposition (lt_of_not_ge hk)

/-- Every element of a bounded Fourier span admits a pair of finite real
trigonometric polynomials representing its real and imaginary parts. -/
theorem boundedFourierSubmodule_hasRealTrigDecomposition
    {n : ℕ} {f : C(AddCircle (2 * Real.pi), ℂ)}
    (hf : f ∈ boundedFourierSubmodule n) :
    HasRealTrigDecomposition f := by
  unfold boundedFourierSubmodule at hf
  let P : (g : C(AddCircle (2 * Real.pi), ℂ)) →
      g ∈ Submodule.span ℂ
        (boundedFourierGenerators n : Set C(AddCircle (2 * Real.pi), ℂ)) →
      Prop := fun g _ ↦ HasRealTrigDecomposition g
  exact Submodule.span_induction (p := P)
    (by
      intro g hg
      classical
      change g ∈ boundedFourierGenerators n at hg
      rw [boundedFourierGenerators, Finset.mem_image] at hg
      obtain ⟨k, _, rfl⟩ := hg
      exact fourier_hasRealTrigDecomposition k)
    hasRealTrigDecomposition_zero
    (by
      intro x y _ _ hx hy
      exact hx.add hy)
    (by
      intro c x _ hx
      exact hx.smul c)
    hf

/-- The peak convolution itself is represented exactly by a finite real
trigonometric polynomial. -/
theorem exists_finiteTrigPolynomial_peakRegularizedSupport
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ p : FiniteTrigPolynomial, ∀ theta : ℝ,
      p.eval theta = peakRegularizedSupport K n theta := by
  have hmem := reversePeakRegularizedComplex_mem_boundedFourierSubmodule
    hK hne n
  obtain ⟨p, q, hpq⟩ :=
    boundedFourierSubmodule_hasRealTrigDecomposition hmem
  refine ⟨p, ?_⟩
  intro theta
  have heq := hpq theta
  rw [reversePeakRegularizedComplex_apply hK hne] at heq
  have hre := congrArg Complex.re heq
  simpa [peakRegularizedSupport] using hre.symm

/-! ### Distributional convexity, in a classical second-difference form -/

theorem angularNormal_add_add_sub
    (theta t : ℝ) :
    angularNormal (theta + t) + angularNormal (theta - t) =
      (2 * Real.cos t : ℝ) • angularNormal theta := by
  have hnormal : ∀ x : ℝ,
      angularNormal x =
        (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    intro x
    rw [angularNormal, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hnormal, hnormal, hnormal]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Algebra.smul_def,
      Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub] <;>
    ring

theorem orientedCoordinate_normal_add (normal₁ normal₂ z : ℂ) :
    orientedCoordinate (normal₁ + normal₂) z =
      orientedCoordinate normal₁ z + orientedCoordinate normal₂ z := by
  simp [orientedCoordinate, add_mul, Complex.add_re]

/-- Every compact support function satisfies the symmetric second-difference
inequality expressing nonnegative distributional `h + h''`. -/
theorem angularSupportFunction_symmetric_inequality
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (theta t : ℝ) :
    2 * Real.cos t * angularSupportFunction K theta ≤
      angularSupportFunction K (theta + t) +
        angularSupportFunction K (theta - t) := by
  obtain ⟨z, hz, hzEq, _⟩ :=
    orientedSupportFunction_attained (angularNormal theta) hK hne
  obtain ⟨zp, hzp, hzpEq, hzpmax⟩ :=
    orientedSupportFunction_attained (angularNormal (theta + t)) hK hne
  obtain ⟨zm, hzm, hzmEq, hzmmax⟩ :=
    orientedSupportFunction_attained (angularNormal (theta - t)) hK hne
  have hp : orientedCoordinate (angularNormal (theta + t)) z ≤
      angularSupportFunction K (theta + t) := by
    change orientedCoordinate (angularNormal (theta + t)) z ≤
      orientedSupportFunction K (angularNormal (theta + t))
    rw [hzpEq]
    exact hzpmax z hz
  have hm : orientedCoordinate (angularNormal (theta - t)) z ≤
      angularSupportFunction K (theta - t) := by
    change orientedCoordinate (angularNormal (theta - t)) z ≤
      orientedSupportFunction K (angularNormal (theta - t))
    rw [hzmEq]
    exact hzmmax z hz
  have hsum :
      orientedCoordinate (angularNormal (theta + t)) z +
          orientedCoordinate (angularNormal (theta - t)) z =
        2 * Real.cos t * angularSupportFunction K theta := by
    rw [← orientedCoordinate_normal_add]
    rw [angularNormal_add_add_sub]
    rw [orientedCoordinate_normal_real_smul]
    change 2 * Real.cos t * orientedCoordinate (angularNormal theta) z =
      2 * Real.cos t * orientedSupportFunction K (angularNormal theta)
    rw [hzEq]
  linarith

theorem angularSupportFunctionCircle_symmetric_inequality
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (theta : AddCircle (2 * Real.pi)) (t : ℝ) :
    2 * Real.cos t * angularSupportFunctionCircle K theta ≤
      angularSupportFunctionCircle K (theta + (t : AddCircle (2 * Real.pi))) +
        angularSupportFunctionCircle K (theta - (t : AddCircle (2 * Real.pi))) := by
  induction theta using QuotientAddGroup.induction_on
  simpa only [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub,
    angularSupportFunctionCircle_coe] using
      angularSupportFunction_symmetric_inequality hK hne _ t

/-- Positive finite peak convolution preserves the support-function
second-difference inequality. -/
theorem peakRegularizedSupportCircle_symmetric_inequality
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (n : ℕ) (theta : AddCircle (2 * Real.pi)) (t : ℝ) :
    2 * Real.cos t * peakRegularizedSupportCircle K n theta ≤
      peakRegularizedSupportCircle K n
          (theta + (t : AddCircle (2 * Real.pi))) +
        peakRegularizedSupportCircle K n
          (theta - (t : AddCircle (2 * Real.pi))) := by
  let w : AddCircle (2 * Real.pi) → ℝ := fun phi ↦ circlePeak phi ^ n
  let h0 : AddCircle (2 * Real.pi) → ℝ := fun phi ↦
    angularSupportFunctionCircle K (theta - phi)
  let hp : AddCircle (2 * Real.pi) → ℝ := fun phi ↦
    angularSupportFunctionCircle K
      (theta + (t : AddCircle (2 * Real.pi)) - phi)
  let hm : AddCircle (2 * Real.pi) → ℝ := fun phi ↦
    angularSupportFunctionCircle K
      (theta - (t : AddCircle (2 * Real.pi)) - phi)
  have hw : Continuous w := continuous_circlePeak.pow n
  have hh := continuous_angularSupportFunctionCircle hK hne
  have hh0 : Continuous h0 := hh.comp (continuous_const.sub continuous_id)
  have hhp : Continuous hp := hh.comp
    ((continuous_const.add continuous_const).sub continuous_id)
  have hhm : Continuous hm := hh.comp
    ((continuous_const.sub continuous_const).sub continuous_id)
  have hi0 : MeasureTheory.Integrable (fun phi ↦
      2 * Real.cos t * (w phi * h0 phi)) := by
    simpa only [MeasureTheory.integrableOn_univ] using
      (continuous_const.mul (hw.mul hh0)).continuousOn
        |>.integrableOn_compact isCompact_univ
  have hip : MeasureTheory.Integrable (fun phi ↦ w phi * hp phi) := by
    simpa only [MeasureTheory.integrableOn_univ] using
      (hw.mul hhp).continuousOn.integrableOn_compact isCompact_univ
  have him : MeasureTheory.Integrable (fun phi ↦ w phi * hm phi) := by
    simpa only [MeasureTheory.integrableOn_univ] using
      (hw.mul hhm).continuousOn.integrableOn_compact isCompact_univ
  have hpoint : ∀ phi,
      2 * Real.cos t * (w phi * h0 phi) ≤
        w phi * hp phi + w phi * hm phi := by
    intro phi
    have hs := angularSupportFunctionCircle_symmetric_inequality
      hK hne (theta - phi) t
    have hplus : theta - phi + (t : AddCircle (2 * Real.pi)) =
        theta + (t : AddCircle (2 * Real.pi)) - phi := by abel
    have hminus : theta - phi - (t : AddCircle (2 * Real.pi)) =
        theta - (t : AddCircle (2 * Real.pi)) - phi := by abel
    rw [hplus, hminus] at hs
    dsimp [w, h0, hp, hm]
    nlinarith [pow_nonneg (circlePeak_nonneg phi) n]
  have hint :
      (∫ phi, 2 * Real.cos t * (w phi * h0 phi)) ≤
        ∫ phi, (w phi * hp phi + w phi * hm phi) := by
    exact MeasureTheory.integral_mono hi0 (hip.add him) hpoint
  have hmpos := circlePeakMass_pos n
  have hfinal :
      2 * Real.cos t *
          ((circlePeakMass n)⁻¹ * (∫ phi, w phi * h0 phi)) ≤
        (circlePeakMass n)⁻¹ * (∫ phi, w phi * hp phi) +
          (circlePeakMass n)⁻¹ * (∫ phi, w phi * hm phi) := by
    calc
      2 * Real.cos t *
          ((circlePeakMass n)⁻¹ * (∫ phi, w phi * h0 phi)) =
        (circlePeakMass n)⁻¹ *
          ∫ phi, 2 * Real.cos t * (w phi * h0 phi) := by
            rw [MeasureTheory.integral_const_mul]
            ring
      _ ≤ (circlePeakMass n)⁻¹ *
          ∫ phi, (w phi * hp phi + w phi * hm phi) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hmpos.le)
      _ = (circlePeakMass n)⁻¹ * (∫ phi, w phi * hp phi) +
          (circlePeakMass n)⁻¹ * (∫ phi, w phi * hm phi) := by
        have hadd :
            (∫ phi, (w phi * hp phi + w phi * hm phi)) =
              (∫ phi, w phi * hp phi) +
                ∫ phi, w phi * hm phi :=
          MeasureTheory.integral_add hip him
        rw [hadd]
        ring
  simpa only [peakRegularizedSupportCircle, w, h0, hp, hm] using hfinal

/-- For a twice differentiable finite trigonometric polynomial, the
support-function second-difference inequality forces pointwise
nonnegative radius of curvature. -/
theorem FiniteTrigPolynomial.curvatureRadius_nonneg_of_symmetric_inequality
    (p : FiniteTrigPolynomial)
    (hineq : ∀ theta t : ℝ,
      2 * Real.cos t * p.eval theta ≤
        p.eval (theta + t) + p.eval (theta - t)) :
    ∀ theta : ℝ, 0 ≤ p.curvatureRadius theta := by
  intro theta
  let g : ℝ → ℝ := fun t ↦
    p.eval (theta + t) + p.eval (theta - t) -
      2 * Real.cos t * p.eval theta
  let gp : ℝ → ℝ := fun t ↦
    p.firstDeriv (theta + t) - p.firstDeriv (theta - t) +
      2 * Real.sin t * p.eval theta
  have hgderiv : ∀ t : ℝ, HasDerivAt g (gp t) t := by
    intro t
    have hplusArg : HasDerivAt (fun s : ℝ ↦ theta + s) 1 t := by
      simpa using (hasDerivAt_const t theta).add (hasDerivAt_id t)
    have hminusArg : HasDerivAt (fun s : ℝ ↦ theta - s) (-1) t := by
      simpa only [zero_sub] using
        (hasDerivAt_const t theta).sub (hasDerivAt_id t)
    have hplus := (p.hasDerivAt_eval (theta + t)).comp t hplusArg
    have hminus := (p.hasDerivAt_eval (theta - t)).comp t hminusArg
    have hcos := (Real.hasDerivAt_cos t).const_mul (2 * p.eval theta)
    convert (hplus.add hminus).sub hcos using 1 <;>
      first
      | (funext x; dsimp [g, gp, Function.comp_apply]; ring)
      | (simp [gp]; ring)
  have hgpderiv : HasDerivAt gp (2 * p.curvatureRadius theta) 0 := by
    have hplusArg : HasDerivAt (fun s : ℝ ↦ theta + s) 1 0 := by
      simpa using (hasDerivAt_const 0 theta).add (hasDerivAt_id 0)
    have hminusArg : HasDerivAt (fun s : ℝ ↦ theta - s) (-1) 0 := by
      simpa only [zero_sub] using
        (hasDerivAt_const 0 theta).sub (hasDerivAt_id 0)
    have hplus :=
      (p.hasDerivAt_firstDeriv (theta + 0)).comp 0 hplusArg
    have hminus :=
      (p.hasDerivAt_firstDeriv (theta - 0)).comp 0 hminusArg
    have hsin := (Real.hasDerivAt_sin 0).const_mul (2 * p.eval theta)
    convert (hplus.sub hminus).add hsin using 1 <;>
      first
      | (funext x; dsimp [gp, Function.comp_apply]; ring)
      | (simp [FiniteTrigPolynomial.curvatureRadius]; ring)
  have hderivEq : deriv g = gp := by
    funext t
    exact (hgderiv t).deriv
  have hfirst : deriv g 0 = 0 := by
    rw [hderivEq]
    simp [gp]
  have hsecond : deriv (deriv g) 0 =
      2 * p.curvatureRadius theta := by
    rw [hderivEq]
    exact hgpderiv.deriv
  have hgzero : g 0 = 0 := by
    simp [g]
    ring
  have hgnonneg : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    dsimp [g]
    linarith [hineq theta t]
  by_contra hneg
  have hcurvneg : p.curvatureRadius theta < 0 := lt_of_not_ge hneg
  have hsecondneg : deriv (deriv g) 0 < 0 := by
    rw [hsecond]
    linarith
  have hlocalMax : IsLocalMax g 0 :=
    isLocalMax_of_deriv_deriv_neg hsecondneg hfirst
      (hgderiv 0).continuousAt
  have heq : g =ᶠ[𝓝 0] (fun _ : ℝ ↦ g 0) := by
    filter_upwards [hlocalMax] with t ht
    exact le_antisymm ht (by simpa [hgzero] using hgnonneg t)
  have heqDeriv : deriv g =ᶠ[𝓝 0]
      deriv (fun _ : ℝ ↦ g 0) := heq.deriv
  have hsecondZero : deriv (deriv g) 0 = 0 := by
    calc
      deriv (deriv g) 0 = deriv (deriv (fun _ : ℝ ↦ g 0)) 0 :=
        heqDeriv.deriv_eq
      _ = 0 := by simp
  linarith

/-! ### Strictification by an explicit constant mode -/

theorem FiniteTrigPolynomial.firstDeriv_add
    (p q : FiniteTrigPolynomial) (theta : ℝ) :
    (p.add q).firstDeriv theta = p.firstDeriv theta + q.firstDeriv theta := by
  have hleft := (p.add q).hasDerivAt_eval theta
  have hright := (p.hasDerivAt_eval theta).add (q.hasDerivAt_eval theta)
  have hfun : (p.add q).eval = fun x ↦ p.eval x + q.eval x := by
    funext x
    exact p.eval_add q x
  rw [hfun] at hleft
  exact hleft.unique hright

theorem FiniteTrigPolynomial.secondDeriv_add
    (p q : FiniteTrigPolynomial) (theta : ℝ) :
    (p.add q).secondDeriv theta = p.secondDeriv theta + q.secondDeriv theta := by
  have hleft := (p.add q).hasDerivAt_firstDeriv theta
  have hright :=
    (p.hasDerivAt_firstDeriv theta).add (q.hasDerivAt_firstDeriv theta)
  have hfun : (p.add q).firstDeriv =
      fun x ↦ p.firstDeriv x + q.firstDeriv x := by
    funext x
    exact p.firstDeriv_add q x
  rw [hfun] at hleft
  exact hleft.unique hright

/-- Add a constant Fourier mode without changing finiteness or analyticity. -/
def FiniteTrigPolynomial.addConstant
    (p : FiniteTrigPolynomial) (c : ℝ) : FiniteTrigPolynomial :=
  p.add (FiniteTrigPolynomial.single 0 c 0)

@[simp]
theorem FiniteTrigPolynomial.eval_addConstant
    (p : FiniteTrigPolynomial) (c theta : ℝ) :
    (p.addConstant c).eval theta = p.eval theta + c := by
  rw [FiniteTrigPolynomial.addConstant, p.eval_add]
  simp

@[simp]
theorem FiniteTrigPolynomial.secondDeriv_single_zero
    (c theta : ℝ) :
    (FiniteTrigPolynomial.single 0 c 0).secondDeriv theta = 0 := by
  simp [FiniteTrigPolynomial.single, FiniteTrigPolynomial.secondDeriv,
    FiniteTrigPolynomial.secondTerm]

@[simp]
theorem FiniteTrigPolynomial.secondDeriv_addConstant
    (p : FiniteTrigPolynomial) (c theta : ℝ) :
    (p.addConstant c).secondDeriv theta = p.secondDeriv theta := by
  rw [FiniteTrigPolynomial.addConstant, p.secondDeriv_add]
  simp

@[simp]
theorem FiniteTrigPolynomial.curvatureRadius_addConstant
    (p : FiniteTrigPolynomial) (c theta : ℝ) :
    (p.addConstant c).curvatureRadius theta =
      p.curvatureRadius theta + c := by
  simp [FiniteTrigPolynomial.curvatureRadius]
  ring

/-- The exact finite trigonometric representative of the peak convolution
has pointwise nonnegative curvature radius. -/
theorem exists_finiteTrigPolynomial_peakRegularizedSupport_curvature_nonneg
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (n : ℕ) :
    ∃ p : FiniteTrigPolynomial,
      (∀ theta : ℝ, p.eval theta = peakRegularizedSupport K n theta) ∧
      ∀ theta : ℝ, 0 ≤ p.curvatureRadius theta := by
  obtain ⟨p, hp⟩ := exists_finiteTrigPolynomial_peakRegularizedSupport hK hne n
  refine ⟨p, hp, p.curvatureRadius_nonneg_of_symmetric_inequality ?_⟩
  intro theta t
  rw [hp theta, hp (theta + t), hp (theta - t)]
  simpa only [peakRegularizedSupport, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_sub] using
      peakRegularizedSupportCircle_symmetric_inequality hK hne n
        (theta : AddCircle (2 * Real.pi)) t

/-! ## The genuinely minimal one-scale datum -/

/-- Once the global support realization and Gauss-map continuity have been
derived, the Fejer step only has to provide a finite trigonometric polynomial
with positive `p + p''` and the quantitative support bounds. -/
structure FiniteTrigCurvatureSandwich (K : Set ℂ) (r : ℝ) where
  supportPolynomial : FiniteTrigPolynomial
  curvature_pos : ∀ theta,
    0 < supportPolynomial.curvatureRadius theta
  support_lower : ∀ theta,
    angularSupportFunction K theta + r / 2 + r / 4 ≤
      supportPolynomial.eval theta
  support_upper : ∀ theta,
    supportPolynomial.eval theta ≤ angularSupportFunction K theta + r

namespace FiniteTrigCurvatureSandwich

variable {K : Set ℂ} {r : ℝ}

/-- The curvature-and-bounds datum supplies every field of the former
positive-support interface. -/
def toPositiveSupportRegularization
    (R : FiniteTrigCurvatureSandwich K r)
    (hK : IsCompact K) (hne : K.Nonempty) (hconvex : Convex ℝ K)
    (hr : 0 < r) : FiniteTrigPositiveSupportRegularization K r := by
  have hcurve : ∀ theta,
      R.supportPolynomial.supportCurve theta ∈
        angularSupportBody R.supportPolynomial.eval :=
    R.supportPolynomial.supportCurve_mem_angularSupportBody
      (fun theta ↦ (R.curvature_pos theta).le)
  have hcontains : closedOuterApproximation K (r / 2) ⊆
      interior (angularSupportBody R.supportPolynomial.eval) := by
    apply closedOuterApproximation_subset_interior_angularSupportBody
      hK hne hconvex (by positivity : 0 ≤ r / 2)
      (by positivity : 0 < r / 4)
    exact R.support_lower
  have hinterior :
      (interior (angularSupportBody R.supportPolynomial.eval)).Nonempty :=
    (closedOuterApproximation_nonempty hne (r / 2)).mono hcontains
  exact {
    supportPolynomial := R.supportPolynomial
    curve_mem := hcurve
    curvature_pos := R.curvature_pos
    continuous_boundaryNormal :=
      R.supportPolynomial.continuous_boundaryNormal_of_curvature_pos
        R.curvature_pos hinterior
    support_lower := R.support_lower
    support_upper := R.support_upper }

end FiniteTrigCurvatureSandwich

/-- Minimal curvature-only form of the local finite-Fourier theorem. -/
def HasFiniteTrigCurvatureSandwiches : Prop :=
  ∀ K : Set ℂ, IsCompact K → K.Nonempty → Convex ℝ K →
    ∀ r : ℝ, 0 < r →
      Nonempty (FiniteTrigCurvatureSandwich K r)

theorem hasPositiveSupportRegularizations_of_hasCurvatureSandwiches
    (hregularize : HasFiniteTrigCurvatureSandwiches) :
    HasFiniteTrigPositiveSupportRegularizations := by
  intro K hK hne hconvex r hr
  obtain ⟨R⟩ := hregularize K hK hne hconvex r hr
  exact ⟨R.toPositiveSupportRegularization hK hne hconvex hr⟩

/-! ## Unconditional finite trigonometric regularization -/

theorem circlePeakNormalMoment_nonneg (n : ℕ) :
    0 ≤ circlePeakNormalMoment n := by
  unfold circlePeakNormalMoment
  apply mul_nonneg
  · exact inv_nonneg.mpr (circlePeakMass_pos n).le
  · apply MeasureTheory.integral_nonneg
    intro theta
    exact mul_nonneg (pow_nonneg (circlePeak_nonneg theta) n) (norm_nonneg _)

/-- Every nonempty compact convex planar set admits the quantitative
finite-trigonometric, strictly-positive-curvature support sandwich.  The
construction is the normalized finite peak convolution, followed by addition
of the constant mode `7r/8`. -/
theorem hasFiniteTrigCurvatureSandwiches : HasFiniteTrigCurvatureSandwiches := by
  intro K hK hne _hconvex r hr
  obtain ⟨R, hRpos, hR⟩ := hK.isBounded.exists_pos_norm_le
  have htarget : 0 < r / (16 * R) := by positivity
  have heventually :
      ∀ᶠ n : ℕ in atTop, circlePeakNormalMoment n < r / (16 * R) :=
    (tendsto_order.1 circlePeakNormalMoment_tendsto_zero).2 _ htarget
  obtain ⟨n, hn⟩ := heventually.exists
  have hmoment : R * circlePeakNormalMoment n < r / 16 := by
    calc
      R * circlePeakNormalMoment n < R * (r / (16 * R)) :=
        mul_lt_mul_of_pos_left hn hRpos
      _ = r / 16 := by
        field_simp [hRpos.ne']
  have herr : ∀ theta : ℝ,
      |peakRegularizedSupport K n theta - angularSupportFunction K theta| <
        r / 16 := by
    intro theta
    have hbound := abs_peakRegularizedSupportCircle_sub_le
      hK hne hR n (theta : AddCircle (2 * Real.pi))
    have hbound' :
        |peakRegularizedSupport K n theta - angularSupportFunction K theta| ≤
          R * circlePeakNormalMoment n := by
      simpa only [peakRegularizedSupport,
        angularSupportFunctionCircle_coe] using hbound
    exact hbound'.trans_lt hmoment
  obtain ⟨p, hp, hcurv⟩ :=
    exists_finiteTrigPolynomial_peakRegularizedSupport_curvature_nonneg
      hK hne n
  let q : FiniteTrigPolynomial := p.addConstant (7 * r / 8)
  refine ⟨{
    supportPolynomial := q
    curvature_pos := ?_
    support_lower := ?_
    support_upper := ?_ }⟩
  · intro theta
    change 0 < (p.addConstant (7 * r / 8)).curvatureRadius theta
    rw [p.curvatureRadius_addConstant]
    nlinarith [hcurv theta]
  · intro theta
    change angularSupportFunction K theta + r / 2 + r / 4 ≤
      (p.addConstant (7 * r / 8)).eval theta
    rw [p.eval_addConstant, hp theta]
    have hlower := (abs_lt.mp (herr theta)).1
    linarith
  · intro theta
    change (p.addConstant (7 * r / 8)).eval theta ≤
      angularSupportFunction K theta + r
    rw [p.eval_addConstant, hp theta]
    have hupper := (abs_lt.mp (herr theta)).2
    linarith

/-- The formerly isolated regularization interface is therefore a theorem,
with no geometric regularity assumption on the input compact convex set. -/
theorem hasFiniteTrigPositiveSupportRegularizations :
    HasFiniteTrigPositiveSupportRegularizations :=
  hasPositiveSupportRegularizations_of_hasCurvatureSandwiches
    hasFiniteTrigCurvatureSandwiches

/-- Hence the manuscript's nested analytic, strictly positively curved outer
exhaustions exist unconditionally for every nonempty compact convex planar
set. -/
theorem hasAnalyticPositiveCurvatureExhaustions_unconditional :
    HasRegularConvexExhaustions AnalyticPositiveCurvatureBoundary :=
  hasAnalyticPositiveCurvatureExhaustions_of_hasPositiveSupportRegularizations
    hasFiniteTrigPositiveSupportRegularizations

end CrouzeixFormalization
