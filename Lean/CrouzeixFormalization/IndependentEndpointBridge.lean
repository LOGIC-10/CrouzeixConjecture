import CrouzeixFormalization.NumericalRangeConvexity
import CrouzeixFormalization.RationalFunctionalCalculus
import CrouzeixConjecture.FinalTheorems

/-!
# Pinned independent endpoint bridge

This module connects the concrete conventions of this project to the complete
finite-dimensional endpoint proved in the pinned public formalization at
`jinshanmu/CrouzeixConjecture@f9d5c8d39bece41ceedf6346ef50ad1fb393260e`.

The bridge is intentionally kept separate from the Luo-specific
Blaschke--Fourier recurrence chain.  Its purpose is an independent kernel-
checked end-to-end cross-check of the final polynomial and rational theorem.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Polynomial

namespace CrouzeixFormalization

theorem independent_numericalRange_eq {n : ℕ} (A : CMatrix n) :
    CrouzeixConjecture.numericalRange A = numericalRange A := by
  rfl

theorem independent_polynomialEval_eq {n : ℕ} (A : CMatrix n)
    (p : ℂ[X]) :
    CrouzeixConjecture.polynomialEval p A = polynomialEval A p := by
  rfl

theorem independent_polynomialSup_eq {n : ℕ} (A : CMatrix n)
    (p : ℂ[X]) :
    CrouzeixConjecture.maxPolynomialModulusOnNumericalRange A p =
      polynomialSupOnNumericalRange A p := by
  rfl

theorem independent_polesOff_iff {n : ℕ} (A : CMatrix n)
    (r : RatFunc ℂ) :
    CrouzeixConjecture.RationalPoleFreeOn r
        (CrouzeixConjecture.numericalRange A) ↔
      polesOffNumericalRange A r := by
  rw [CrouzeixConjecture.rationalPoleFreeOn_iff]
  rfl

theorem independent_rationalEval_eq {n : ℕ} (A : CMatrix n)
    (r : RatFunc ℂ) :
    CrouzeixConjecture.rationalMatrixEval r A = rationalEval A r := by
  rfl

theorem independent_rationalSup_eq {n : ℕ} (A : CMatrix n)
    (r : RatFunc ℂ) :
    CrouzeixConjecture.maxRationalModulusOnNumericalRange A r =
      rationalSupOnNumericalRange A r := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, ?_, ?_⟩
    · exact hz
    · exact congrArg norm
        (CrouzeixConjecture.rationalScalarEval_eq_ratFuncEval r z).symm
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, ?_, ?_⟩
    · exact hz
    · exact congrArg norm
        (CrouzeixConjecture.rationalScalarEval_eq_ratFuncEval r z)

/-- Independent proof of the exact polynomial endpoint in this project's
conventions. -/
theorem independentPolynomialCrouzeixEndpoint : PolynomialCrouzeixEndpoint := by
  intro n hn A p
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [independent_polynomialEval_eq, independent_polynomialSup_eq] using
    (CrouzeixConjecture.crouzeixConjecture A p)

/-- Independent proof of the rational endpoint in this project's reduced-
denominator convention. -/
theorem independentRationalCrouzeixEndpoint :
    ∀ (n : ℕ), 0 < n → ∀ (A : CMatrix n) (r : RatFunc ℂ),
      polesOffNumericalRange A r →
        ‖rationalEval A r‖ ≤ 2 * rationalSupOnNumericalRange A r := by
  intro n hn A r hfree
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hrefFree : CrouzeixConjecture.RationalPoleFreeOn r
      (CrouzeixConjecture.numericalRange A) :=
    (independent_polesOff_iff A r).2 hfree
  simpa only [independent_rationalEval_eq, independent_rationalSup_eq] using
    (CrouzeixConjecture.crouzeixRationalBound A r hrefFree)

/-- A complete, kernel-checked independent endpoint, packaged in exactly the
target proposition fixed in `MatrixFoundations`. -/
theorem independentCrouzeixEndpoint : CrouzeixEndpoint :=
  ⟨independentPolynomialCrouzeixEndpoint,
    independentRationalCrouzeixEndpoint⟩

end CrouzeixFormalization
