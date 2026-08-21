import CrouzeixFormalization.HolomorphicMatrixCalculus
import CrouzeixConjecture.HolomorphicFunctionalCalculus
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# A Cauchy bridge for smoothly homotopic contours

This file isolates the part of the Jordan-curve functional calculus that is
currently supported by Mathlib.  A holomorphic Banach-valued function gives a
closed real `1`-form.  Consequently its curve integral is invariant under a
fixed-endpoint `C²` homotopy whose image stays in the holomorphy region.

For the Cauchy kernel this is the analytic bridge needed to replace a contour
by a circle.  The remaining geometric input for a general positively oriented
real-analytic Jordan curve is the construction of such a homotopy in the
punctured region (equivalently, the winding-number-one theorem).  No such
geometric statement is assumed here.
-/

noncomputable section

namespace CrouzeixFormalization

open Complex Filter Function MeasureTheory Set
open scoped Interval Matrix Matrix.Norms.L2Operator Polynomial Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Holomorphic functions as closed one-forms -/

/-- The complex-linear `1`-form associated with a Banach-valued function:
`holomorphicOneForm g z v = v • g z`. -/
def holomorphicOneForm (g : ℂ → E) (z : ℂ) : ℂ →L[ℂ] E :=
  ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (g z)

@[simp]
theorem holomorphicOneForm_apply (g : ℂ → E) (z v : ℂ) :
    holomorphicOneForm g z v = v • g z := by
  simp [holomorphicOneForm]

/-- The real Fréchet derivative of `holomorphicOneForm g` determined by a
complex derivative `g'` of `g`. -/
def holomorphicOneFormDerivative (g' : ℂ →L[ℂ] E) :
    ℂ →L[ℝ] ℂ →L[ℂ] E :=
  (ContinuousLinearMap.smulRightL ℂ ℂ E (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ ∘L
    g'.restrictScalars ℝ

@[simp]
theorem holomorphicOneFormDerivative_apply (g' : ℂ →L[ℂ] E) (u v : ℂ) :
    holomorphicOneFormDerivative g' u v = v • g' u := by
  simp [holomorphicOneFormDerivative, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply]

/-- Differentiating a holomorphic Banach-valued function and then forming its
associated one-form gives the expected real Fréchet derivative. -/
theorem HasFDerivAt.hasFDerivAt_holomorphicOneForm {g : ℂ → E}
    {g' : ℂ →L[ℂ] E} {z : ℂ} (hg : HasFDerivAt g g' z) :
    HasFDerivAt (holomorphicOneForm g)
      (holomorphicOneFormDerivative g') z := by
  let L : E →L[ℂ] (ℂ →L[ℂ] E) :=
    ContinuousLinearMap.smulRightL ℂ ℂ E (1 : ℂ →L[ℂ] ℂ)
  have hcomplex : HasFDerivAt (fun w => L (g w)) (L.comp g') z :=
    L.hasFDerivAt.comp z hg
  simpa [holomorphicOneForm, holomorphicOneFormDerivative, L] using
    hcomplex.restrictScalars ℝ

/-- The derivative of the one-form associated with a holomorphic function is
symmetric.  This is the closedness condition used by Poincaré's theorem. -/
theorem holomorphicOneFormDerivative_symmetric (g' : ℂ →L[ℂ] E) (u v : ℂ) :
    holomorphicOneFormDerivative g' u v =
      holomorphicOneFormDerivative g' v u := by
  simp only [holomorphicOneFormDerivative_apply]
  calc
    v • g' u = v • g' (u • (1 : ℂ)) := by simp
    _ = v • (u • g' (1 : ℂ)) := by rw [g'.map_smul]
    _ = (v * u) • g' (1 : ℂ) := by rw [smul_smul]
    _ = (u * v) • g' (1 : ℂ) := by rw [mul_comm]
    _ = u • (v • g' (1 : ℂ)) := by rw [smul_smul]
    _ = u • g' (v • (1 : ℂ)) := by rw [g'.map_smul]
    _ = u • g' v := by simp

/-! ## Fixed-endpoint smooth-homotopy invariance -/

/-- The curve integral of a holomorphic Banach-valued function is invariant
under a fixed-endpoint `C²` homotopy which remains inside the open
holomorphy set.

The regularity hypothesis is exactly the one in Mathlib's Poincaré theorem:
it asserts `C²` regularity of the canonical extension of the homotopy to the
closed real unit square.  Unlike a conclusion packaged as an assumption, it
is a directly checkable property of a concrete parametrized homotopy. -/
theorem curveIntegral_holomorphicOneForm_eq_of_pathHomotopy
    {a b : ℂ} {γ₁ γ₂ : Path a b} (φ : Path.Homotopy γ₁ γ₂)
    {U : Set ℂ} (hU : IsOpen U) {g : ℂ → E}
    (hg : DifferentiableOn ℂ g U)
    (hrange : range φ.toHomotopy ⊆ U)
    (hφsmooth : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦
        IccExtend zero_le_one (φ.toHomotopy.extend xy.1) xy.2) (Icc 0 1)) :
    (∫ᶜ z in γ₁, holomorphicOneForm g z) =
      ∫ᶜ z in γ₂, holomorphicOneForm g z := by
  let H := φ.toHomotopy
  let dω : ℂ → ℂ →L[ℝ] ℂ →L[ℂ] E := fun z =>
    holomorphicOneFormDerivative (fderiv ℂ g z)
  have hboundary :=
    H.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt
      (t := range H) (ω := holomorphicOneForm g) (dω := dω)
      (by
        intro s hs t ht
        exact mem_range_self (s, t))
      (by
        intro z hz
        have hgz : DifferentiableAt ℂ g z :=
          (hg z (hrange hz)).differentiableAt (hU.mem_nhds (hrange hz))
        exact (HasFDerivAt.hasFDerivAt_holomorphicOneForm hgz.hasFDerivAt).hasFDerivWithinAt)
      (by
        rw [(isCompact_range H.continuous).isClosed.closure_eq]
        intro z hz
        have hgz : DifferentiableAt ℂ g z :=
          (hg z (hrange hz)).differentiableAt (hU.mem_nhds (hrange hz))
        exact (HasFDerivAt.hasFDerivAt_holomorphicOneForm
          hgz.hasFDerivAt).continuousAt.continuousWithinAt)
      (by
        intro z hz u hu v hv
        exact holomorphicOneFormDerivative_symmetric (fderiv ℂ g z) u v)
      hφsmooth
  let ρ₀ : Path (γ₁.toContinuousMap 0) (γ₂.toContinuousMap 0) :=
    (Path.refl a).cast γ₁.source γ₂.source
  let ρ₁ : Path (γ₁.toContinuousMap 1) (γ₂.toContinuousMap 1) :=
    (Path.refl b).cast γ₁.target γ₂.target
  have hside0 : H.evalAt 0 = ρ₀ := by
    ext t
    change φ (t, 0) = a
    exact φ.source t
  have hside1 : H.evalAt 1 = ρ₁ := by
    ext t
    change φ (t, 1) = b
    exact φ.target t
  rw [hside0, hside1] at hboundary
  simpa [ρ₀, ρ₁] using hboundary

/-! ## The Banach-valued Cauchy kernel -/

/-- The Cauchy kernel with values in a complex normed space. -/
def banachCauchyKernel (h : ℂ → E) (w z : ℂ) : E :=
  (z - w)⁻¹ • h z

/-- A Banach-valued Cauchy kernel is holomorphic wherever both `h` is
holomorphic and its pole is absent. -/
theorem differentiableOn_banachCauchyKernel {U : Set ℂ} {h : ℂ → E} {w : ℂ}
    (hh : DifferentiableOn ℂ h U) (hw : w ∉ U) :
    DifferentiableOn ℂ (banachCauchyKernel h w) U := by
  intro z hz
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw)
  exact ((differentiableWithinAt_id.sub_const w).inv hzw).smul (hh z hz)

/-- Cauchy-kernel contour integrals agree along any fixed-endpoint smooth
homotopy that stays in the pole-free holomorphy region. -/
theorem curveIntegral_banachCauchyKernel_eq_of_pathHomotopy
    {a b : ℂ} {γ₁ γ₂ : Path a b} (φ : Path.Homotopy γ₁ γ₂)
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ → E} {w : ℂ}
    (hh : DifferentiableOn ℂ h U) (hw : w ∉ U)
    (hrange : range φ.toHomotopy ⊆ U)
    (hφsmooth : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ ↦
        IccExtend zero_le_one (φ.toHomotopy.extend xy.1) xy.2) (Icc 0 1)) :
    (∫ᶜ z in γ₁, holomorphicOneForm (banachCauchyKernel h w) z) =
      ∫ᶜ z in γ₂, holomorphicOneForm (banachCauchyKernel h w) z :=
  curveIntegral_holomorphicOneForm_eq_of_pathHomotopy φ hU
    (differentiableOn_banachCauchyKernel hh hw) hrange hφsmooth

/-! ## A directly verified radial Jordan-class Cauchy formula -/

open CrouzeixConjecture

/-- Banach-valued divided-difference decomposition along a Cauchy contour. -/
theorem banachCauchy_decomposition (f : ℂ → E) {z w v : ℂ} (hzw : z ≠ w) :
    (v / (z - w)) • f z =
      (v / (z - w)) • f w + v • dslope f w z := by
  have hslope := sub_smul_dslope f w z
  have hdecomp : f z = f w + (z - w) • dslope f w z := by
    calc
      f z = (f z - f w) + f w := by simp
      _ = (z - w) • dslope f w z + f w := by rw [hslope]
      _ = f w + (z - w) • dslope f w z := add_comm _ _
  rw [hdecomp, smul_add]
  congr 1
  rw [smul_smul]
  have hscalar : (v / (z - w)) * (z - w) = v := by
    field_simp [sub_ne_zero.mpr hzw]
  rw [hscalar]

variable [CompleteSpace E]

/-- Banach-valued Cauchy formula on the positively oriented radial boundary
of an open convex domain.

This covers the manuscript's real-analytic convex boundaries after choosing
an interior center and supplying their positive periodic radial
parametrization.  Only `C¹` regularity of that parametrization is used. -/
theorem integral_banach_holomorphic_cauchy_radial
    (R : PositivePeriodicRadialData) (c : ℂ) {Omega V : Set ℂ}
    (D : R.RadialConvexDomain c Omega)
    (hVopen : IsOpen V) (hVconvex : Convex ℝ V)
    (hclosure : closure Omega ⊆ V)
    (hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      R.point c t ∈ closure Omega)
    {f : ℂ → E} (hf : DifferentiableOn ℂ f V)
    {w : ℂ} (hw : w ∈ Omega) :
    (∫ t in (0 : ℝ)..contourPeriod,
      (R.tangent t / (R.point c t - w)) • f (R.point c t)) =
      ((contourPeriod : ℂ) * Complex.I) • f w := by
  have hwV : w ∈ V := hclosure (subset_closure hw)
  have hdslope : DifferentiableOn ℂ (dslope f w) V :=
    (Complex.differentiableOn_dslope (hVopen.mem_nhds hwV)).2 hf
  obtain ⟨F, hF⟩ := hVconvex.exists_forall_hasDerivWithinAt hdslope
  have hpointV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) contourPeriod) :
      R.point c t ∈ V :=
    hclosure (hboundary t ht)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) contourPeriod,
      HasDerivAt (fun s : ℝ => F (R.point c s))
        (R.tangent t • dslope f w (R.point c t)) t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) contourPeriod := by
      simpa only [uIcc_of_le contourPeriod_nonneg] using ht
    have hFat : HasDerivAt F (dslope f w (R.point c t)) (R.point c t) :=
      (hF (R.point c t) (hpointV t htIcc)).hasDerivAt
        (hVopen.mem_nhds (hpointV t htIcc))
    convert (hFat.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (R.point_hasDerivAt c t) using 1
  have hdslopePath : ContinuousOn
      (fun t : ℝ => dslope f w (R.point c t))
      (Icc (0 : ℝ) contourPeriod) :=
    hdslope.continuousOn.comp (R.point_continuous c).continuousOn hpointV
  have hremainderContinuous : ContinuousOn
      (fun t : ℝ => R.tangent t • dslope f w (R.point c t))
      (Icc (0 : ℝ) contourPeriod) :=
    R.tangent_continuous.continuousOn.smul hdslopePath
  have hremainderInt : IntervalIntegrable
      (fun t : ℝ => R.tangent t • dslope f w (R.point c t))
      volume 0 contourPeriod :=
    hremainderContinuous.intervalIntegrable_of_Icc contourPeriod_nonneg
  have hremainderZero :
      (∫ t in (0 : ℝ)..contourPeriod,
        R.tangent t • dslope f w (R.point c t)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hremainderInt,
      R.point_periodic_endpoint c]
    simp
  have hwind := D.intervalIntegrable_tangent_div_point_sub R c hw
  have hwindSmul : IntervalIntegrable
      (fun t : ℝ => (R.tangent t / (R.point c t - w)) • f w)
      volume 0 contourPeriod :=
    ⟨hwind.1.smul_const (f w), hwind.2.smul_const (f w)⟩
  rw [intervalIntegral.integral_congr (fun t ht =>
    banachCauchy_decomposition f
      (D.point_ne_interior R c
        (by simpa only [uIcc_of_le contourPeriod_nonneg] using ht) hw))]
  rw [intervalIntegral.integral_add
    hwindSmul hremainderInt]
  rw [intervalIntegral.integral_smul_const,
    D.integral_tangent_div_point_sub R c hw,
    hremainderZero, add_zero]

/-! ## Finite-matrix functional calculus on the radial contour -/

/-- The independent matrix model used in this development has definitionally
the same numerical range as the generic finite-index model used by the radial
contour library. -/
theorem numericalRange_eq_radialNumericalRange {n : ℕ} (A : CMatrix n) :
    numericalRange A = CrouzeixConjecture.numericalRange A :=
  rfl

/-- Holomorphic matrix evaluation in a supplied simple eigenbasis.  This is a
concrete finite-dimensional functional calculus, not an assumed interface. -/
noncomputable def diagonalHolomorphicMatrixEval {n : ℕ} {A : CMatrix n}
    (hA : CrouzeixConjecture.SimpleDiagonalization A) (f : ℂ → ℂ) : CMatrix n :=
  hA.functionEval f

/-- The diagonal holomorphic calculus extends our polynomial calculus
exactly. -/
@[simp]
theorem diagonalHolomorphicMatrixEval_polynomial {n : ℕ} {A : CMatrix n}
    (hA : CrouzeixConjecture.SimpleDiagonalization A) (p : ℂ[X]) :
    diagonalHolomorphicMatrixEval hA (fun z => p.eval z) =
      polynomialEval A p := by
  let e := CrouzeixConjecture.innerConjugation hA.changeBasis
  change e (Matrix.diagonal fun i => p.eval (hA.eigenvalues i)) =
    polynomialEval A p
  symm
  calc
    polynomialEval A p = CrouzeixConjecture.polynomialEval p A := rfl
    _ = CrouzeixConjecture.polynomialEval p
        (e (Matrix.diagonal hA.eigenvalues)) :=
      congrArg (CrouzeixConjecture.polynomialEval p) hA.eq_conjugate
    _ = e (CrouzeixConjecture.polynomialEval p
        (Matrix.diagonal hA.eigenvalues)) :=
      Polynomial.aeval_algHom_apply e (Matrix.diagonal hA.eigenvalues) p
    _ = e (Matrix.diagonal fun i => p.eval (hA.eigenvalues i)) := by
      rw [CrouzeixConjecture.polynomialEval_diagonal]

/-- Exact radial-contour realization of the finite-matrix holomorphic
functional calculus at the simple-spectrum stage of the manuscript. -/
theorem integral_holomorphic_resolvent_eq_diagonalMatrixEval
    {n : ℕ}
    (R : PositivePeriodicRadialData) (c : ℂ) {Omega V : Set ℂ}
    (D : R.RadialConvexDomain c Omega)
    (hVopen : IsOpen V) (hVconvex : Convex ℝ V)
    (hclosure : closure Omega ⊆ V)
    (hboundary : ∀ t ∈ Icc (0 : ℝ) contourPeriod,
      R.point c t ∈ closure Omega)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    (A : CMatrix n) (hA : CrouzeixConjecture.SimpleDiagonalization A)
    (hWA : numericalRange A ⊆ Omega) :
    (∫ t in (0 : ℝ)..contourPeriod,
      f (R.point c t) •
        (R.tangent t • CrouzeixConjecture.doubleLayerResolvent A (R.point c t))) =
      ((contourPeriod : ℂ) * Complex.I) •
        diagonalHolomorphicMatrixEval hA f := by
  apply D.integral_holomorphic_cauchy_resolvent_of_simpleDiagonalization
    R c hVopen hVconvex hclosure hboundary hf A hA
  simpa [numericalRange_eq_radialNumericalRange] using hWA

/-- The normalized radial-contour evaluation for an arbitrary finite matrix.
The definition is an actual Bochner integral of the resolvent density. -/
noncomputable def radialHolomorphicMatrixEval {n : ℕ} [NeZero n]
    (R : PositivePeriodicRadialData) (c : ℂ) {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (f : ℂ → ℂ) (A : CMatrix n) : CMatrix n :=
  CrouzeixConjecture.parametricBoundaryIntegral
    (G.parametricBoundary R c) contourParameterMeasure f A

/-- The normalized abstract boundary integral is exactly the usual
parametrized resolvent contour integral `1/(2πi) ∫ f(z)(zI-A)⁻¹ dz`. -/
theorem radialHolomorphicMatrixEval_eq_normalized_resolventIntegral
    {n : ℕ} [NeZero n]
    (R : PositivePeriodicRadialData) (c : ℂ) {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (f : ℂ → ℂ) (A : CMatrix n) :
    radialHolomorphicMatrixEval R c G f A =
      (-Complex.I * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)) •
        (∫ t in (0 : ℝ)..contourPeriod,
          f (R.point c t) •
            (R.tangent t •
              CrouzeixConjecture.doubleLayerResolvent A (R.point c t))) := by
  let k : ℂ := -Complex.I * (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ)
  let F : ℝ → CMatrix n := fun t =>
    k • (f (R.point c t) •
      (R.tangent t •
        CrouzeixConjecture.doubleLayerResolvent A (R.point c t)))
  calc
    radialHolomorphicMatrixEval R c G f A =
        ∫ x : ContourParameter, F x.1 ∂contourParameterMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change f (R.point c x.1) •
            CrouzeixConjecture.parametricBoundaryFirstPart
              (G.parametricBoundary R c) A x = F x.1
        rw [G.parametricBoundaryFirstPart_eq_cauchyIntegrand R c A x]
        ext i j
        simp [F, k, CrouzeixConjecture.parametricBoundaryResolvent, smul_smul]
        ring
    _ = ∫ t in (0 : ℝ)..contourPeriod, F t :=
      integral_contourParameter_eq_intervalIntegral F
    _ = k • (∫ t in (0 : ℝ)..contourPeriod,
        f (R.point c t) •
          (R.tangent t •
            CrouzeixConjecture.doubleLayerResolvent A (R.point c t))) := by
      exact intervalIntegral.integral_smul k _

/-- For every finite matrix whose numerical range lies in the radial domain,
the contour calculus extends the concrete polynomial calculus exactly. -/
@[simp]
theorem radialHolomorphicMatrixEval_polynomial
    {n : ℕ} [NeZero n]
    (R : PositivePeriodicRadialData) (c : ℂ) {Omega : Set ℂ}
    (G : R.OrientedRadialConvexBoundary c Omega)
    (A : CMatrix n) (hWA : numericalRange A ⊆ Omega) (p : ℂ[X]) :
    radialHolomorphicMatrixEval R c G (fun z => p.eval z) A =
      polynomialEval A p := by
  have hWA' : CrouzeixConjecture.numericalRange A ⊆ Omega := by
    simpa [numericalRange_eq_radialNumericalRange] using hWA
  have hlimitContour := G.tendsto_simpleSpectrumHolomorphicEval
    R c isOpen_univ convex_univ (by simp : closure Omega ⊆ (univ : Set ℂ))
    p.differentiable.differentiableOn A hWA'
  have heq :
      CrouzeixConjecture.simpleSpectrumHolomorphicEval A (fun z => p.eval z) =
        fun k => polynomialEval
          (CrouzeixConjecture.simpleSpectrumApproximation A k) p := by
    funext k
    let hAk := CrouzeixConjecture.simpleDiagonalization_of_hasDistinctEigenvalues
      (CrouzeixConjecture.simpleSpectrumApproximation A k)
      (CrouzeixConjecture.simpleSpectrumApproximation_hasDistinctEigenvalues A k)
    simpa [CrouzeixConjecture.simpleSpectrumHolomorphicEval,
      diagonalHolomorphicMatrixEval, hAk] using
      (diagonalHolomorphicMatrixEval_polynomial hAk p)
  rw [heq] at hlimitContour
  have hlimitPolynomial : Tendsto
      (fun k => polynomialEval
        (CrouzeixConjecture.simpleSpectrumApproximation A k) p) atTop
      (nhds (polynomialEval A p)) := by
    simpa only [polynomialEval] using
      ((p.continuous_aeval.tendsto A).comp
        (CrouzeixConjecture.tendsto_simpleSpectrumApproximation A))
  exact tendsto_nhds_unique hlimitContour hlimitPolynomial

/-- Contour independence for arbitrary finite matrices: two admissible
oriented radial boundaries compute the same holomorphic matrix value. -/
theorem radialHolomorphicMatrixEval_eq_of_two_boundaries
    {n : ℕ} [NeZero n]
    (R₁ R₂ : PositivePeriodicRadialData) (c₁ c₂ : ℂ)
    {Omega₁ Omega₂ V₁ V₂ : Set ℂ}
    (G₁ : R₁.OrientedRadialConvexBoundary c₁ Omega₁)
    (G₂ : R₂.OrientedRadialConvexBoundary c₂ Omega₂)
    (hV₁open : IsOpen V₁) (hV₁convex : Convex ℝ V₁)
    (hclosure₁ : closure Omega₁ ⊆ V₁)
    (hV₂open : IsOpen V₂) (hV₂convex : Convex ℝ V₂)
    (hclosure₂ : closure Omega₂ ⊆ V₂)
    {f : ℂ → ℂ} (hf₁ : DifferentiableOn ℂ f V₁)
    (hf₂ : DifferentiableOn ℂ f V₂)
    (A : CMatrix n)
    (hWA₁ : numericalRange A ⊆ Omega₁)
    (hWA₂ : numericalRange A ⊆ Omega₂) :
    radialHolomorphicMatrixEval R₁ c₁ G₁ f A =
      radialHolomorphicMatrixEval R₂ c₂ G₂ f A := by
  apply G₁.parametricBoundaryIntegral_eq_of_two_orientedRadialBoundaries
    R₁ R₂ c₁ c₂ G₂ hV₁open hV₁convex hclosure₁
      hV₂open hV₂convex hclosure₂ hf₁ hf₂ A
  · simpa [numericalRange_eq_radialNumericalRange] using hWA₁
  · simpa [numericalRange_eq_radialNumericalRange] using hWA₂

/-!
## Exact remaining Jordan-geometric boundary

The preceding theorems require no unproved analytic interface.  They cover:

* any concrete contour equipped with a fixed-endpoint `C²` homotopy in the
  pole-free holomorphy region; and
* the positive periodic radial parametrizations of convex domains, including
  the real-analytic convex boundaries used in the manuscript.

At the pinned Mathlib revision there is no winding-number definition for
general paths, no Jordan/Schoenflies theorem, and no theorem constructing the
required smooth homotopy from an arbitrary real-analytic Jordan embedding.
Consequently the only missing step for a completely representation-free
Jordan statement is geometric: extract a positive orientation/winding-one
certificate (or the corresponding `C²` punctured-domain homotopy) from such an
embedding.  None of those absent facts is postulated in this file.
-/

end CrouzeixFormalization
