import CrouzeixFormalization.FixedDomainAssembly
import Mathlib.Tactic

/-!
# Concrete matrix source of the operator SOS certificate

This module turns the literal matrix Cayley decomposition into the
`OperatorSOSData` consumed by the Fourier--recurrence assembly.  Thus the SOS
certificate in the fixed-domain theorem is not an independent assumption once
the matrix kernel and its positive real part have been constructed.
-/

noncomputable section

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator

namespace CrouzeixFormalization

private theorem operatorQuadraticForm_matrix_congruence {n : ℕ}
    (C H : CMatrix n) (v : CVector n) :
    operatorQuadraticForm (matrixOperator (Cᴴ * H * C)) v =
      operatorQuadraticForm (matrixOperator H) (matrixOperator C v) := by
  have hmul (A B : CMatrix n) :
      matrixOperator (A * B) =
        (matrixOperator A).comp (matrixOperator B) := by
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (A * B) =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A *
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) B
    exact map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A B
  have hCadj : matrixOperator Cᴴ = (matrixOperator C).adjoint := by
    simpa [matrixAdjoint] using matrixOperator_adjoint C
  apply congrArg Complex.re
  rw [hmul, hmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hCadj,
    ContinuousLinearMap.adjoint_inner_right]

/-- The exact matrix Cayley decomposition, transported without loss to the
Euclidean continuous-operator model. -/
noncomputable def matrixOperatorSOSData {n : ℕ}
    (F : CMatrix n) (K R : Circle → CMatrix n)
    (hdet : ∀ α : Circle, IsUnit (cayleyDifference F α).det)
    (hPKR : ∀ α : Circle, cayleyResolvent F α = K α + R α)
    (hK : ∀ α : Circle, (matrixRePart (K α)).PosSemidef) :
    OperatorSOSData (matrixOperator F) (fun α ↦ matrixOperator (R α)) where
  positivePart := fun α ↦ matrixOperator
    ((cayleyDifference F α)ᴴ * matrixRePart (K α) *
      cayleyDifference F α)
  positive := by
    intro α
    rw [matrixOperator_isPositive_iff]
    exact congruence_posSemidef (hK α)
  identity := by
    intro α v
    have hdecomp := sos_decomposition F (K α) (R α) α
      (hdet α) (hPKR α)
    have hCapply :
        matrixOperator (cayleyDifference F α) v =
          (α : ℂ) • v - matrixOperator F v := by
      simp [cayleyDifference, matrixOperator, Algebra.algebraMap_eq_smul_one]
    have hS :
        operatorQuadraticForm
            (matrixOperator
              ((cayleyDifference F α)ᴴ * matrixRePart (R α) *
                cayleyDifference F α)) v =
          operatorQuadraticForm
            (operatorRePart (matrixOperator (R α)))
            (matrixOperator (cayleyDifference F α) v) := by
      have hre :
          operatorRePart (matrixOperator (R α)) =
            matrixOperator (matrixRePart (R α)) := by
        rw [operatorRePart_matrixOperator]
        rfl
      rw [hre]
      exact operatorQuadraticForm_matrix_congruence
        (cayleyDifference F α) (matrixRePart (R α)) v
    have hleft :
        operatorQuadraticForm
            (matrixOperator
              (1 - matrixRePart
                (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F))) v =
          ‖v‖ ^ 2 -
            (circleConj α * inner ℂ v (matrixOperator F v)).re := by
      let T : CMatrix n :=
        algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F
      have hT :
          matrixOperator T = circleConj α • matrixOperator F := by
        simp [T, matrixOperator, circleConj_eq_conj,
          Algebra.algebraMap_eq_smul_one]
      have hop :
          matrixOperator
              (1 - matrixRePart
                (algebraMap ℂ (CMatrix n) (star (α : ℂ)) * F)) =
            ContinuousLinearMap.id ℂ (CVector n) -
              operatorRePart
                (circleConj α • matrixOperator F) := by
        change matrixOperator (1 - matrixRePart T) = _
        rw [← hT, operatorRePart_matrixOperator]
        simp [matrixRePart, accretiveRePart, matrixOperator]
        rfl
      rw [hop]
      calc
        operatorQuadraticForm
              (ContinuousLinearMap.id ℂ (CVector n) -
                operatorRePart (circleConj α • matrixOperator F)) v =
            operatorQuadraticForm (ContinuousLinearMap.id ℂ (CVector n)) v -
              operatorQuadraticForm
                (operatorRePart (circleConj α • matrixOperator F)) v := by
                  simp [operatorQuadraticForm, inner_sub_right]
        _ = ‖v‖ ^ 2 -
              operatorQuadraticForm
                (operatorRePart (circleConj α • matrixOperator F)) v := by
                  rw [operatorQuadraticForm_id]
        _ = ‖v‖ ^ 2 -
              (circleConj α * inner ℂ v (matrixOperator F v)).re := by
                  congr 1
                  simp [operatorQuadraticForm, inner_operatorRePart,
                    inner_smul_right]
    rw [← hleft]
    rw [← hCapply, ← hS]
    rw [hdecomp]
    simp [operatorQuadraticForm, matrixOperator, inner_add_right]

end CrouzeixFormalization
