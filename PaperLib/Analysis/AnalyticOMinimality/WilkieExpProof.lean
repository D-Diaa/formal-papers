/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
import PaperLib.Analysis.AnalyticOMinimality.ExpNonsingular
import PaperLib.Analysis.AnalyticOMinimality.ExpNoGhost
import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiComponents
import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic
import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

/-!
# Proof of Wilkie's Model Completeness and O-Minimality Theorem for $\mathbb{R}_{\exp}$

Assembles the full proof under standard Lean axioms of `Real.wilkie_exponential_oMinimal`:
1. Model completeness of `realExpansionTheory expFunctionFamily` follows from Wilkie's
   nonsingular reflection theorem (`Real.exists_preimage_of_nonsingular_exp_system`) via
   `Real.isModelComplete_exp_of_nonsingular_reflection`.
2. Existential definable-set elimination (`HasExistentialDefinableElimination expFunctionFamily`)
   and closure of existentially definable sets under complement follow from model completeness via
   `FirstOrder.Language.hasExistentialDefinableElimination_of_isModelComplete_realExpansionTheory`
   and `hasExistentialDefinableElimination_iff_compl_closed`.
3. O-minimality of `realExpansion expFunctionFamily` on `ℝ` follows by unnesting any
   `ℝ`-definable subset `s ⊆ ℝ` into a finite union of coordinate projections of
   exponential-polynomial zero sets (`Real.exists_expZeroBranches_of_isExistentialDefinableIn`),
   bounding the connected components of each zero set via Khovanskii's theorem
   (`Real.exists_khovanskii_system_component_bound`), projecting via
   `Real.ncard_connectedComponentIn_image_le`, and characterizing sets of finitely many connected
   components in `ℝ` via `Set.isFiniteUnionOfPointsAndIntervals_iff_finite_connectedComponentIn`.

## Main declarations

* `Real.wilkie_exponential_oMinimal_proof`: complete proof under standard Lean axioms of
  `Real.wilkie_exponential_oMinimal`.
-/

namespace Real

open FirstOrder FirstOrder.Language

/-- Complete proof under standard Lean axioms of Wilkie's Model Completeness and O-Minimality
Theorem for
$\mathbb{R}_{\exp}$:
1. existentially definable subsets of $\mathbb{R}^n$ in `Real.expFunctionFamily` are closed under
   complement;
2. `realExpansionTheory expFunctionFamily` is model-complete;
3. `realExpansion expFunctionFamily` is first-order o-minimal on `ℝ`. -/
public theorem wilkie_exponential_oMinimal_proof :
    (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn expFunctionFamily S →
        IsExistentialDefinableIn expFunctionFamily Sᶜ) ∧
    (realExpansionTheory expFunctionFamily).IsModelComplete ∧
    (realExpansion expFunctionFamily).IsOMinimal ℝ := by
  have hMC : (realExpansionTheory expFunctionFamily).IsModelComplete :=
    isModelComplete_exp_of_nonsingular_reflection exists_preimage_of_nonsingular_exp_system
  have hElim : HasExistentialDefinableElimination expFunctionFamily :=
    hasExistentialDefinableElimination_of_isModelComplete_realExpansionTheory hMC
  have hCompl : ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
      IsExistentialDefinableIn expFunctionFamily S →
        IsExistentialDefinableIn expFunctionFamily Sᶜ :=
    hasExistentialDefinableElimination_iff_compl_closed.mp hElim
  have hOmin : (realExpansion expFunctionFamily).IsOMinimal ℝ := by
    rw [isOMinimal_iff]
    intro s hs
    have hEx : IsExistentialDefinableIn expFunctionFamily {x : Fin 1 → ℝ | x 0 ∈ s} :=
      hElim 1 {x : Fin 1 → ℝ | x 0 ∈ s} hs
    obtain ⟨L, n, p, P, hS_eq⟩ := exists_expZeroBranches_of_isExistentialDefinableIn hEx
    let Z : ∀ l : Fin L, Set (Fin (1 + n l) → ℝ) := fun l ↦
      {z : Fin (1 + n l) → ℝ | ∀ i : Fin (p l), evalExpPoly le_rfl (P l i) z = 0}
    let proj : ∀ l : Fin L, (Fin (1 + n l) → ℝ) → ℝ := fun l z ↦ z (Fin.castAdd (n l) 0)
    have hs_eq : s = ⋃ l ∈ (Finset.univ : Finset (Fin L)), proj l '' Z l := by
      ext t
      have ht_iff :
          t ∈ s ↔ ![t] ∈ ({x : Fin 1 → ℝ | x 0 ∈ s} : Set (Fin 1 → ℝ)) := by
        simp
      rw [ht_iff, hS_eq]
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨l, w, hw⟩
        refine ⟨l, Fin.append ![t] w, hw, ?_⟩
        simp [proj]
      · rintro ⟨l, z, hz, hzt⟩
        refine ⟨l, fun j ↦ z (Fin.natAdd 1 j), ?_⟩
        have happ : Fin.append ![t] (fun j ↦ z (Fin.natAdd 1 j)) = z := by
          funext idx
          cases idx using Fin.addCases with
          | left i =>
            fin_cases i
            simpa [proj] using hzt.symm
          | right j => simp
        rw [happ]
        exact hz
    rw [hs_eq]
    refine Set.IsFiniteUnionOfPointsAndIntervals.biUnion_finset Finset.univ fun l _ ↦ ?_
    let d : ℕ := (Finset.univ : Finset (Fin (p l))).sup (fun i ↦ (P l i).totalDegree)
    obtain ⟨K, hK⟩ :=
      exists_khovanskii_system_component_bound (p l) (1 + n l) (1 + n l) d le_rfl
    have hdeg : ∀ i : Fin (p l), (P l i).totalDegree ≤ d := fun i ↦
      Finset.le_sup (f := fun j : Fin (p l) ↦ (P l j).totalDegree) (Finset.mem_univ i)
    have hZ_comp := hK (P l) hdeg
    have hproj_fin :
        ((fun t ↦ connectedComponentIn (proj l '' Z l) t) '' (proj l '' Z l)).Finite :=
      (ncard_connectedComponentIn_image_le (continuous_apply _).continuousOn
        hZ_comp.1 hZ_comp.2).1
    exact Set.isFiniteUnionOfPointsAndIntervals_iff_finite_connectedComponentIn.mpr hproj_fin
  exact ⟨hCompl, hMC, hOmin⟩

end Real
