import CrouzeixFormalization.MatrixFoundations
import CrouzeixConjecture.NumericalRangeConvexity

/-!
# Toeplitz--Hausdorff convexity

This module transports the kernel-checked finite-dimensional
Toeplitz--Hausdorff theorem from the pinned supporting formalization to the
matrix and numerical-range conventions fixed by this project.  The two
definitions are judgmentally equal; no endpoint estimate is imported here.
-/

noncomputable section

namespace CrouzeixFormalization

/-- The numerical range of every finite complex matrix is convex. -/
theorem numericalRange_convex {n : ℕ} (A : CMatrix n) :
    Convex ℝ (numericalRange A) := by
  exact CrouzeixConjecture.numericalRange_convex A

end CrouzeixFormalization
