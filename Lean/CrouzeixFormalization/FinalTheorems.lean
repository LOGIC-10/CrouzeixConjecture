import CrouzeixFormalization.LuoEndpoint
import CrouzeixFormalization.IndependentEndpointBridge
import CrouzeixFormalization.Sharpness

/-!
# Public endpoint declarations

These declarations expose the checked finite-dimensional scalar theorem in a
direct pointwise form, together with the exact two-dimensional sharpness
certificate.  The public endpoint below is obtained from Luo's complete
Blaschke--Fourier--recurrence route.  The pinned endpoint imported through
`IndependentEndpointBridge` remains available as a logically separate,
kernel-checked cross-check.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator Polynomial

namespace CrouzeixFormalization

/-- Crouzeix's polynomial inequality with the sharp constant `2`, for every
positive finite matrix size. -/
theorem crouzeixPolynomialBound (n : ℕ) (hn : 0 < n) (A : CMatrix n)
    (p : ℂ[X]) :
    ‖polynomialEval A p‖ ≤ 2 * polynomialSupOnNumericalRange A p :=
  luoCrouzeixEndpoint.1 n hn A p

/-- The reduced-rational spectral-set form, assuming precisely that the
canonical reduced denominator has no zero on the numerical range. -/
theorem crouzeixRationalBound (n : ℕ) (hn : 0 < n) (A : CMatrix n)
    (r : RatFunc ℂ) (hfree : polesOffNumericalRange A r) :
    ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r :=
  luoCrouzeixEndpoint.2 n hn A r hfree

/-- The full polynomial-plus-rational endpoint, in the exact packaged
proposition fixed by this project. -/
theorem crouzeixEndpoint : CrouzeixEndpoint :=
  luoCrouzeixEndpoint

/-- The Luo and pinned independent routes prove the same endpoint
proposition.  This equality uses only proof irrelevance; the two proof terms
retain distinct dependency graphs. -/
theorem luoAndIndependentEndpointsAgree :
    luoCrouzeixEndpoint = independentCrouzeixEndpoint :=
  Subsingleton.elim _ _

/-- The two-dimensional Jordan example attains ratio `2`, so the endpoint's
constant cannot be lowered. -/
theorem crouzeixConstantTwoAttained :
    ‖jordanOperator‖ / numericalRadius jordanOperator = 2 :=
  jordanSharpnessRatio

end CrouzeixFormalization
