import RMT4.Main
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Riemann maps for proper convex domains

This file connects Mathlib's Poincare lemma for convex subsets of `ℂ` to the
`has_primitives` hypothesis of the vendored RMT4 development.  Consequently,
RMT4's Riemann mapping theorem applies to every proper, nonempty, open convex
subset of the complex plane.

The RMT4 sources are vendored from
<https://github.com/vbeffara/RMT4> at revision
`69a9efe77e912647d651aa7368856955b24dca2f`; see `RMT4/UPSTREAM.md` and
`RMT4/LICENSE`.
-/

open Complex Metric Set

namespace CrouzeixFormalization

/-- Every differentiable scalar function on an open convex subset of `ℂ` has
a primitive there, in the precise sense required by RMT4. -/
theorem hasPrimitives_of_isOpen_convex {U : Set ℂ}
    (hUopen : IsOpen U) (hUconvex : Convex ℝ U) :
    has_primitives U := by
  intro f hf
  obtain ⟨g, hg⟩ := hUconvex.exists_forall_hasDerivWithinAt hf
  refine ⟨g, ?_, ?_⟩
  · intro z hz
    exact (hg z hz).differentiableWithinAt
  · intro z hz
    exact ((hg z hz).hasDerivAt (hUopen.mem_nhds hz)).deriv

/-- Riemann mapping theorem for a proper connected open convex domain.

The resulting map is complex differentiable on `U`, injective on `U`, and
maps `U` exactly onto the open unit disk. -/
theorem exists_riemannMap_of_isOpen_isConnected_convex {U : Set ℂ}
    (hUopen : IsOpen U) (hUconnected : IsConnected U)
    (hUproper : U ≠ Set.univ) (hUconvex : Convex ℝ U) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f U ∧ InjOn f U ∧
        f '' U = Metric.ball 0 1 :=
  RMT hUopen hUconnected hUproper
    (hasPrimitives_of_isOpen_convex hUopen hUconvex)

/-- A minimal convex-domain form of the Riemann mapping theorem: connectedness
is derived from convexity and nonemptiness. -/
theorem exists_riemannMap_of_isOpen_convex {U : Set ℂ}
    (hUopen : IsOpen U) (hUne : U.Nonempty)
    (hUproper : U ≠ Set.univ) (hUconvex : Convex ℝ U) :
    ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f U ∧ InjOn f U ∧
        f '' U = Metric.ball 0 1 := by
  apply exists_riemannMap_of_isOpen_isConnected_convex
      hUopen ⟨hUne, hUconvex.isPreconnected⟩ hUproper hUconvex

end CrouzeixFormalization
