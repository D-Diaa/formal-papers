module

public import PaperLib.Logic.ProofTheory.Resolution.Basic
public import PaperLib.Computability.Circuit.Formula
public import PaperLib.Computability.Circuit.Monotone

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Tree-Resolution and Krajíček–Pudlák Feasible Interpolation

This module extends `PropositionalResolution` (`PaperLib.Logic.ProofTheory.Resolution.Basic`)
with inductive Tree-Resolution derivations and formalizes Krajíček–Pudlák feasible interpolation
over straight-line De Morgan circuits (`BooleanCircuit.Circuit` from
`PaperLib.Computability.Circuit`):

1. **Tree-Resolution (`PropositionalResolution.TreeDerivation`)**: inductive tree-like Resolution
   derivations over `PropositionalResolution.CNFFormula` supporting axiom clauses, weakening
   (`C ⊆ D`), and binary resolution (`PropositionalResolution.IsResolvent`), with `leafSize`,
   `nodeSize`, `leafSize_le_nodeSize`, semantic soundness (`entailsClause`, `unsatisfiable`), and
   exact flattening to DAG `PropositionalResolution.Derivation` / `Refutation` (`toRefutation`).
2. **Krajíček–Pudlák Feasible Interpolation**: partitioned clauses (`IsLeftPartitionClause`,
   `IsRightPartitionClause`), shared-variable literal restriction (`restrictSharedLiteral`),
   general feasible interpolation (`treeResolution_feasible_interpolation`) extracting a
   `BooleanCircuit.Circuit γ` of size at most `6 * t.nodeSize`, Krajíček's monotone feasible
   interpolation (`treeResolution_monotone_feasible_interpolation`) producing a monotone circuit
   (`BooleanCircuit.Circuit.IsMonotone`), and an explicit non-degenerate witness
   (`exists_treeResolution_feasible_interpolation_witness`).

## Main declarations

- `PropositionalResolution.TreeDerivation`, `PropositionalResolution.TreeDerivation.leafSize`,
  `PropositionalResolution.TreeDerivation.nodeSize`,
  `PropositionalResolution.TreeDerivation.leafSize_le_nodeSize`,
  `PropositionalResolution.TreeDerivation.entailsClause`,
  `PropositionalResolution.TreeDerivation.sound`,
  `PropositionalResolution.TreeDerivation.unsatisfiable`,
  `PropositionalResolution.TreeDerivation.exists_derivation_subset`,
  `PropositionalResolution.TreeDerivation.toRefutation`: tree-like Resolution derivations,
  soundness, and flattening to DAG Resolution refutations.
- `ProofComplexity.restrictSharedLiteral`, `ProofComplexity.IsLeftPartitionClause`,
  `ProofComplexity.IsRightPartitionClause`,
  `ProofComplexity.treeResolution_feasible_interpolation`,
  `ProofComplexity.treeResolution_monotone_feasible_interpolation`,
  `ProofComplexity.exists_treeResolution_feasible_interpolation_witness`: variable-partitioned CNFs,
  Krajíček–Pudlák feasible interpolation (general and monotone) via `BooleanCircuit.Circuit`, and
  a concrete satisfiable-component refutation witness.
-/

@[expose] public section

namespace PropositionalResolution

section TreeResolution

variable {α : Type*} [DecidableEq α]

/-- Tree-like Resolution derivation tree over a CNF formula `F`, where every internal node
resolves two independent subtrees (and weakening may be applied at leaves or internal nodes). -/
inductive TreeDerivation (F : CNFFormula α) : Clause α → Type _ where
  /-- Input axiom clause from `F`. -/
  | axiomClause {C : Clause α} (hC : C ∈ F) : TreeDerivation F C
  /-- Weakening step `C ⊆ D`. -/
  | weaken {C D : Clause α} (hCD : C ⊆ D) (t : TreeDerivation F C) : TreeDerivation F D
  /-- Binary resolution step resolving `C₁` and `C₂` on variable `v`. -/
  | resolve {v : α} {C₁ C₂ C : Clause α} (hres : IsResolvent C₁ C₂ v C)
      (t₁ : TreeDerivation F C₁) (t₂ : TreeDerivation F C₂) : TreeDerivation F C

namespace TreeDerivation

variable {F : CNFFormula α}

/-- Number of leaves (input axiom occurrences) in a Tree-Resolution proof. -/
def leafSize : {C : Clause α} → TreeDerivation F C → ℕ
  | _, .axiomClause _ => 1
  | _, .weaken _ t => t.leafSize
  | _, .resolve _ t₁ t₂ => t₁.leafSize + t₂.leafSize

/-- Definitional unfolding of `TreeDerivation.leafSize` on an axiom leaf. -/
@[simp, grind =] theorem leafSize_axiom {C : Clause α} (hC : C ∈ F) :
    (TreeDerivation.axiomClause hC).leafSize = 1 := rfl

/-- Definitional unfolding of `TreeDerivation.leafSize` on a weakening step. -/
@[simp, grind =] theorem leafSize_weaken {C D : Clause α} (hCD : C ⊆ D)
    (t : TreeDerivation F C) : (t.weaken hCD).leafSize = t.leafSize := rfl

/-- Definitional unfolding of `TreeDerivation.leafSize` on a resolution node. -/
@[simp, grind =] theorem leafSize_resolve {v : α} {C₁ C₂ C : Clause α}
    (hres : IsResolvent C₁ C₂ v C) (t₁ : TreeDerivation F C₁)
    (t₂ : TreeDerivation F C₂) :
    (t₁.resolve hres t₂).leafSize = t₁.leafSize + t₂.leafSize := rfl

/-- Total number of nodes (axiom, weakening, and resolution steps) in a Tree-Resolution proof. -/
def nodeSize : {C : Clause α} → TreeDerivation F C → ℕ
  | _, .axiomClause _ => 1
  | _, .weaken _ t => t.nodeSize + 1
  | _, .resolve _ t₁ t₂ => t₁.nodeSize + t₂.nodeSize + 1

/-- Definitional unfolding of `TreeDerivation.nodeSize` on an axiom leaf. -/
@[simp, grind =] theorem nodeSize_axiom {C : Clause α} (hC : C ∈ F) :
    (TreeDerivation.axiomClause hC).nodeSize = 1 := rfl

/-- Definitional unfolding of `TreeDerivation.nodeSize` on a weakening step. -/
@[simp, grind =] theorem nodeSize_weaken {C D : Clause α} (hCD : C ⊆ D)
    (t : TreeDerivation F C) : (t.weaken hCD).nodeSize = t.nodeSize + 1 := rfl

/-- Definitional unfolding of `TreeDerivation.nodeSize` on a resolution node. -/
@[simp, grind =] theorem nodeSize_resolve {v : α} {C₁ C₂ C : Clause α}
    (hres : IsResolvent C₁ C₂ v C) (t₁ : TreeDerivation F C₁)
    (t₂ : TreeDerivation F C₂) :
    (t₁.resolve hres t₂).nodeSize = t₁.nodeSize + t₂.nodeSize + 1 := rfl

/-- Leaf count never exceeds total node count in a Tree-Resolution derivation. -/
theorem leafSize_le_nodeSize : {C : Clause α} → (t : TreeDerivation F C) →
    t.leafSize ≤ t.nodeSize
  | _, .axiomClause _ => le_rfl
  | _, .weaken _ t => Nat.le_succ_of_le t.leafSize_le_nodeSize
  | _, .resolve _ t₁ t₂ =>
    Nat.le_succ_of_le (Nat.add_le_add t₁.leafSize_le_nodeSize t₂.leafSize_le_nodeSize)

/-- Every Tree-Resolution derivation has at least one axiom leaf (`1 ≤ t.leafSize`). -/
theorem one_le_leafSize : {C : Clause α} → (t : TreeDerivation F C) → 1 ≤ t.leafSize
  | _, .axiomClause _ => le_rfl
  | _, .weaken _ t => t.one_le_leafSize
  | _, .resolve _ t₁ _ => le_trans t₁.one_le_leafSize (Nat.le_add_right _ _)

/-- Every Tree-Resolution derivation has positive node count (`1 ≤ t.nodeSize`). -/
theorem one_le_nodeSize : {C : Clause α} → (t : TreeDerivation F C) → 1 ≤ t.nodeSize
  | _, .axiomClause _ => le_rfl
  | _, .weaken _ _ => Nat.le_add_left 1 _
  | _, .resolve _ _ _ => Nat.le_add_left 1 _

/-- Every clause derived by a Tree-Resolution proof from `F` is semantically entailed by `F`. -/
theorem entailsClause : {C : Clause α} → TreeDerivation F C → EntailsClause F C
  | C, .axiomClause hC => (entailsClause_iff F C).mpr fun _ hσ ↦ ((satisfies_iff F _).mp hσ) _ hC
  | D, .weaken hCD t => (entailsClause_iff F D).mpr fun σ hσ ↦ by
    rcases (evalClause_eq_true_iff _ _).mp
      (((entailsClause_iff F _).mp t.entailsClause) σ hσ) with ⟨l, hl, hla⟩
    exact (evalClause_eq_true_iff _ _).mpr ⟨l, hCD hl, hla⟩
  | _, .resolve hres t₁ t₂ =>
    entailsClause_of_isResolvent t₁.entailsClause t₂.entailsClause hres

/-- Semantic soundness of Tree-Resolution derivations. -/
theorem sound {C : Clause α} (t : TreeDerivation F C) {σ : α → Bool}
    (hF : Satisfies F σ) : evalClause C σ = true :=
  ((entailsClause_iff F C).mp t.entailsClause) σ hF

/-- Soundness of Tree-Resolution refutations (`TreeDerivation F ∅`). -/
theorem unsatisfiable (t : TreeDerivation F ∅) : ¬ IsSatisfiable F :=
  (entailsClause_empty_iff F).mp t.entailsClause

private lemma getElem_combine_left {γ : Type*} (l₁ l₂ : List γ) (R : γ) {k : ℕ}
    (hk : k < l₁.length) :
    ((l₁ ++ l₂ ++ [R])[k]'(by simp only [List.length_append]; omega)) = l₁[k]'hk := by
  simp only [List.append_assoc, List.getElem_append_left hk]

private lemma getElem_combine_mid {γ : Type*} (l₁ l₂ : List γ) (R : γ) {k : ℕ}
    (hk1 : ¬ k < l₁.length) (hk2 : k < l₁.length + l₂.length) :
    ((l₁ ++ l₂ ++ [R])[k]'(by simp only [List.length_append]; omega)) =
      l₂[k - l₁.length]'(by omega) := by
  have hk12 : k < (l₁ ++ l₂).length := by rw [List.length_append]; exact hk2
  rw [List.getElem_append_left hk12, List.getElem_append_right (Nat.le_of_not_lt hk1)]

private lemma getElem_combine_add {γ : Type*} (l₁ l₂ : List γ) (R : γ) {k : ℕ}
    (hk : k < l₂.length) :
    ((l₁ ++ l₂ ++ [R])[l₁.length + k]'(by simp only [List.length_append]; omega)) =
      l₂[k]'hk := by
  rw [getElem_combine_mid l₁ l₂ R (by omega) (by omega)]
  simp

private def combineResolventDeriv (π₁ π₂ : Derivation F) {R : Clause α}
    (j₁ : Fin π₁.steps.length) (j₂ : Fin π₂.steps.length) (v : α)
    (hres : IsResolvent π₁.steps[j₁] π₂.steps[j₂] v R) : Derivation F where
  steps := π₁.steps ++ π₂.steps ++ [R]
  valid i := by
    change (π₁.steps ++ π₂.steps ++ [R])[i.1]'i.isLt ∈ F ∨
      ∃ (j k : Fin (π₁.steps ++ π₂.steps ++ [R]).length) (w : α),
        j.1 < i.1 ∧ k.1 < i.1 ∧
        IsResolvent ((π₁.steps ++ π₂.steps ++ [R])[j.1]'j.isLt)
          ((π₁.steps ++ π₂.steps ++ [R])[k.1]'k.isLt) w
          ((π₁.steps ++ π₂.steps ++ [R])[i.1]'i.isLt)
    by_cases hi1 : i.1 < π₁.steps.length
    · rw [getElem_combine_left π₁.steps π₂.steps R hi1]
      rcases π₁.valid ⟨i.1, hi1⟩ with hmem | ⟨a, b, w, ha, hb, h⟩
      · exact Or.inl hmem
      · refine Or.inr ⟨⟨a.1, by simp only [List.length_append]; omega⟩,
          ⟨b.1, by simp only [List.length_append]; omega⟩, w, ha, hb, ?_⟩
        rw [getElem_combine_left π₁.steps π₂.steps R a.isLt,
          getElem_combine_left π₁.steps π₂.steps R b.isLt]
        exact h
    · by_cases hi2 : i.1 < π₁.steps.length + π₂.steps.length
      · have hi2' : i.1 - π₁.steps.length < π₂.steps.length := by omega
        rw [getElem_combine_mid π₁.steps π₂.steps R hi1 hi2]
        rcases π₂.valid ⟨i.1 - π₁.steps.length, hi2'⟩ with hmem | ⟨a, b, w, ha, hb, h⟩
        · exact Or.inl hmem
        · have ha' : a.1 < i.1 - π₁.steps.length := ha
          have hb' : b.1 < i.1 - π₁.steps.length := hb
          refine Or.inr ⟨⟨π₁.steps.length + a.1, by simp only [List.length_append]; omega⟩,
            ⟨π₁.steps.length + b.1, by simp only [List.length_append]; omega⟩, w,
            by dsimp; omega, by dsimp; omega, ?_⟩
          rw [getElem_combine_add π₁.steps π₂.steps R a.isLt,
            getElem_combine_add π₁.steps π₂.steps R b.isLt]
          exact h
      · have hiEq : i.1 = π₁.steps.length + π₂.steps.length := by
          have hlt := i.isLt
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        have hget : ((π₁.steps ++ π₂.steps ++ [R])[i.1]'i.isLt) = R := by
          have hlen12 : (π₁.steps ++ π₂.steps).length = π₁.steps.length + π₂.steps.length :=
            List.length_append
          rw [List.getElem_append_right (by omega)]
          simp [hlen12, hiEq]
        rw [hget]
        refine Or.inr ⟨⟨j₁.1, by simp only [List.length_append]; omega⟩,
          ⟨π₁.steps.length + j₂.1, by simp only [List.length_append]; omega⟩, v,
          by dsimp; omega, by dsimp; omega, ?_⟩
        rw [getElem_combine_left π₁.steps π₂.steps R j₁.isLt,
          getElem_combine_add π₁.steps π₂.steps R j₂.isLt]
        exact hres

/-- Every Tree-Resolution derivation of `C` flattens to a DAG `PropositionalResolution.Derivation`
deriving a subclause `D ⊆ C` with step count at most `t.nodeSize`. -/
theorem exists_derivation_subset : {C : Clause α} → (t : TreeDerivation F C) →
    ∃ (D : Clause α) (π : Derivation F), D ⊆ C ∧ D ∈ π.steps ∧ π.size ≤ t.nodeSize
  | C, .axiomClause hC => by
    refine ⟨C, ⟨[C], fun _ ↦ Or.inl (by simp [hC])⟩, Finset.Subset.rfl, by simp, by simp⟩
  | _, .weaken hCD t => by
    rcases t.exists_derivation_subset with ⟨D', π, hD'C, hmem, hsz⟩
    exact ⟨D', π, hD'C.trans hCD, hmem, hsz.trans (Nat.le_succ _)⟩
  | C, .resolve (v := v) (C₁ := C₁) (C₂ := C₂) hres t₁ t₂ => by
    rcases t₁.exists_derivation_subset with ⟨D₁, π₁, hD₁C₁, hmem₁, hsz₁⟩
    rcases t₂.exists_derivation_subset with ⟨D₂, π₂, hD₂C₂, hmem₂, hsz₂⟩
    obtain ⟨_, _, hCeq⟩ := (isResolvent_iff C₁ C₂ v C).mp hres
    by_cases hv₁ : (⟨v, true⟩ : Literal α) ∈ D₁
    · by_cases hv₂ : (⟨v, false⟩ : Literal α) ∈ D₂
      · rcases List.mem_iff_getElem.mp hmem₁ with ⟨i₁, hi₁, hget₁⟩
        rcases List.mem_iff_getElem.mp hmem₂ with ⟨i₂, hi₂, hget₂⟩
        let idx₁ : Fin π₁.steps.length := ⟨i₁, hi₁⟩
        let idx₂ : Fin π₂.steps.length := ⟨i₂, hi₂⟩
        have hget₁' : π₁.steps[idx₁] = D₁ := hget₁
        have hget₂' : π₂.steps[idx₂] = D₂ := hget₂
        have hresD : IsResolvent π₁.steps[idx₁] π₂.steps[idx₂] v (resolvent D₁ D₂ v) := by
          rw [hget₁', hget₂']
          exact (isResolvent_iff D₁ D₂ v _).mpr ⟨hv₁, hv₂, rfl⟩
        let π := combineResolventDeriv π₁ π₂ idx₁ idx₂ v hresD
        refine ⟨resolvent D₁ D₂ v, π, ?_, ?_, ?_⟩
        · rw [hCeq, resolvent_apply, resolvent_apply]
          exact Finset.union_subset
            ((Finset.erase_subset_erase _ hD₁C₁).trans Finset.subset_union_left)
            ((Finset.erase_subset_erase _ hD₂C₂).trans Finset.subset_union_right)
        · simp [π, combineResolventDeriv]
        · have hlen : π.size = π₁.size + π₂.size + 1 := by
            simp [π, combineResolventDeriv, Nat.add_assoc]
          rw [hlen, nodeSize_resolve]
          omega
      · refine ⟨D₂, π₂, ?_, hmem₂, ?_⟩
        · rw [hCeq, resolvent_apply]
          intro l hl
          exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨fun h ↦ hv₂ (h ▸ hl), hD₂C₂ hl⟩)
        · rw [nodeSize_resolve]; omega
    · refine ⟨D₁, π₁, ?_, hmem₁, ?_⟩
      · rw [hCeq, resolvent_apply]
        intro l hl
        exact Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨fun h ↦ hv₁ (h ▸ hl), hD₁C₁ hl⟩)
      · rw [nodeSize_resolve]; omega

/-- Flatten any Tree-Resolution refutation into a DAG `PropositionalResolution.Refutation` of size
at most `t.nodeSize`. -/
theorem toRefutation (t : TreeDerivation F ∅) :
    ∃ π : Refutation F, π.size ≤ t.nodeSize := by
  rcases t.exists_derivation_subset with ⟨D, π, hD, hmem, hsz⟩
  obtain rfl : D = ∅ := Finset.subset_empty.mp hD
  exact ⟨⟨π, hmem⟩, hsz⟩

end TreeDerivation

end TreeResolution

end PropositionalResolution

/-! ### Krajíček–Pudlák Feasible Interpolation via `BooleanCircuit.Circuit` -/

namespace ProofComplexity

open PropositionalResolution BooleanCircuit

section FeasibleInterpolation

/-- Projection of a literal over partitioned variables `(α ⊕ β) ⊕ γ` onto the shared variables
`γ` (dropping literals whose variable lies in `α` or `β`). -/
def restrictSharedLiteral {α β γ : Type*} : Literal ((α ⊕ β) ⊕ γ) → Option (Literal γ)
  | ⟨Sum.inr z, p⟩ => some ⟨z, p⟩
  | ⟨Sum.inl _, _⟩ => none

/-- Definitional unfolding of `restrictSharedLiteral`. -/
theorem restrictSharedLiteral_def {α β γ : Type*} (l : Literal ((α ⊕ β) ⊕ γ)) :
    restrictSharedLiteral l =
      match l with
      | ⟨Sum.inr z, p⟩ => some ⟨z, p⟩
      | ⟨Sum.inl _, _⟩ => none := rfl

@[simp, grind =] theorem restrictSharedLiteral_inr {α β γ : Type*} (z : γ) (p : Bool) :
    restrictSharedLiteral (α := α) (β := β) ⟨Sum.inr z, p⟩ = some ⟨z, p⟩ := rfl

@[simp, grind =] theorem restrictSharedLiteral_inl {α β γ : Type*} (u : α ⊕ β) (p : Bool) :
    restrictSharedLiteral (α := α) (β := β) (γ := γ) ⟨Sum.inl u, p⟩ = none := rfl

/-- A clause over `(α ⊕ β) ⊕ γ` is an `A`-clause if it mentions no `β`-variables. -/
def IsLeftPartitionClause {α β γ : Type*} (C : Clause ((α ⊕ β) ⊕ γ)) : Prop :=
  ∀ l ∈ C, ∀ v : β, l.var ≠ Sum.inl (Sum.inr v)

/-- Definitional expansion of `IsLeftPartitionClause`. -/
theorem isLeftPartitionClause_def {α β γ : Type*} (C : Clause ((α ⊕ β) ⊕ γ)) :
    IsLeftPartitionClause C = ∀ l ∈ C, ∀ v : β, l.var ≠ Sum.inl (Sum.inr v) := rfl

/-- Characterization of `IsLeftPartitionClause`. -/
@[simp, grind =] theorem isLeftPartitionClause_iff {α β γ : Type*} {C : Clause ((α ⊕ β) ⊕ γ)} :
    IsLeftPartitionClause C ↔ ∀ l ∈ C, ∀ v : β, l.var ≠ Sum.inl (Sum.inr v) := Iff.rfl

/-- A clause over `(α ⊕ β) ⊕ γ` is a `B`-clause if it mentions no `α`-variables. -/
def IsRightPartitionClause {α β γ : Type*} (C : Clause ((α ⊕ β) ⊕ γ)) : Prop :=
  ∀ l ∈ C, ∀ u : α, l.var ≠ Sum.inl (Sum.inl u)

/-- Definitional expansion of `IsRightPartitionClause`. -/
theorem isRightPartitionClause_def {α β γ : Type*} (C : Clause ((α ⊕ β) ⊕ γ)) :
    IsRightPartitionClause C = ∀ l ∈ C, ∀ u : α, l.var ≠ Sum.inl (Sum.inl u) := rfl

/-- Characterization of `IsRightPartitionClause`. -/
@[simp, grind =] theorem isRightPartitionClause_iff {α β γ : Type*} {C : Clause ((α ⊕ β) ⊕ γ)} :
    IsRightPartitionClause C ↔ ∀ l ∈ C, ∀ u : α, l.var ≠ Sum.inl (Sum.inl u) := Iff.rfl

private lemma bool_eval_formula_bot {γ : Type*} (z : γ → Bool) :
    (BooleanCircuit.Formula.bot : BooleanCircuit.Formula γ).eval z = false := rfl

private lemma bool_eval_formula_top {γ : Type*} (z : γ → Bool) :
    (BooleanCircuit.Formula.top : BooleanCircuit.Formula γ).eval z = true := rfl

private lemma bool_eval_formula_compl {γ : Type*} (φ : BooleanCircuit.Formula γ) (z : γ → Bool) :
    φ.compl.eval z = !(φ.eval z) := by
  rw [BooleanCircuit.Formula.eval_compl]; cases φ.eval z <;> rfl

private lemma bool_eval_formula_inf {γ : Type*} (φ₁ φ₂ : BooleanCircuit.Formula γ)
    (z : γ → Bool) :
    (φ₁.inf φ₂).eval z = (φ₁.eval z && φ₂.eval z) := by
  rw [BooleanCircuit.Formula.eval_inf]; cases φ₁.eval z <;> cases φ₂.eval z <;> rfl

private lemma bool_eval_formula_sup {γ : Type*} (φ₁ φ₂ : BooleanCircuit.Formula γ)
    (z : γ → Bool) :
    (φ₁.sup φ₂).eval z = (φ₁.eval z || φ₂.eval z) := by
  rw [BooleanCircuit.Formula.eval_sup]; cases φ₁.eval z <;> cases φ₂.eval z <;> rfl

private def buildInterpFormula {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A B : CNFFormula ((α ⊕ β) ⊕ γ)) (posOnlyInB : Bool) :
    {C : Clause ((α ⊕ β) ⊕ γ)} → TreeDerivation (A ∪ B) C → BooleanCircuit.Formula γ
  | C, .axiomClause _ =>
      if _ : C ∈ A then .top else .bot
  | _, .weaken _ t => buildInterpFormula A B posOnlyInB t
  | _, .resolve (v := v) _ t₁ t₂ =>
      let J₁ := buildInterpFormula A B posOnlyInB t₁
      let J₂ := buildInterpFormula A B posOnlyInB t₂
      match v with
      | Sum.inl (Sum.inl _) => J₁.inf J₂
      | Sum.inl (Sum.inr _) => J₁.sup J₂
      | Sum.inr w =>
          if posOnlyInB then
            J₂.inf ((BooleanCircuit.Formula.var w).sup J₁)
          else
            ((BooleanCircuit.Formula.var w).inf J₂).sup
              ((BooleanCircuit.Formula.var w).compl.inf J₁)

private lemma gateSize_buildInterpFormula_le {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A B : CNFFormula ((α ⊕ β) ⊕ γ)) (posOnlyInB : Bool) :
    {C : Clause ((α ⊕ β) ⊕ γ)} → (t : TreeDerivation (A ∪ B) C) →
      (buildInterpFormula A B posOnlyInB t).gateSize ≤ 6 * t.nodeSize
  | C, .axiomClause _ => by
      dsimp only [buildInterpFormula, TreeDerivation.nodeSize]
      by_cases hA : C ∈ A <;> simp [hA]
  | _, .weaken _ t => by
      dsimp only [buildInterpFormula, TreeDerivation.nodeSize]
      exact (gateSize_buildInterpFormula_le A B posOnlyInB t).trans (by omega)
  | _, .resolve (v := v) _ t₁ t₂ => by
      dsimp only [TreeDerivation.nodeSize]
      rcases v with (u | u) | w
      · have h₁ := gateSize_buildInterpFormula_le A B posOnlyInB t₁
        have h₂ := gateSize_buildInterpFormula_le A B posOnlyInB t₂
        simp only [buildInterpFormula, BooleanCircuit.Formula.gateSize_inf]; omega
      · have h₁ := gateSize_buildInterpFormula_le A B posOnlyInB t₁
        have h₂ := gateSize_buildInterpFormula_le A B posOnlyInB t₂
        simp only [buildInterpFormula, BooleanCircuit.Formula.gateSize_sup]; omega
      · cases posOnlyInB
        · have h₁ := gateSize_buildInterpFormula_le A B false t₁
          have h₂ := gateSize_buildInterpFormula_le A B false t₂
          simp only [buildInterpFormula, Bool.false_eq_true, ↓reduceIte,
            BooleanCircuit.Formula.gateSize_sup, BooleanCircuit.Formula.gateSize_inf,
            BooleanCircuit.Formula.gateSize_compl, BooleanCircuit.Formula.gateSize_var]; omega
        · have h₁ := gateSize_buildInterpFormula_le A B true t₁
          have h₂ := gateSize_buildInterpFormula_le A B true t₂
          simp only [buildInterpFormula, ↓reduceIte,
            BooleanCircuit.Formula.gateSize_inf, BooleanCircuit.Formula.gateSize_sup,
            BooleanCircuit.Formula.gateSize_var]; omega

private lemma isMonotone_toCircuit_buildInterpFormula {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A B : CNFFormula ((α ⊕ β) ⊕ γ)) :
    {C : Clause ((α ⊕ β) ⊕ γ)} → (t : TreeDerivation (A ∪ B) C) →
      (buildInterpFormula A B true t).toCircuit.IsMonotone
  | C, .axiomClause _ => by
      dsimp only [buildInterpFormula]
      by_cases hA : C ∈ A <;> simp [hA]
  | _, .weaken _ t => isMonotone_toCircuit_buildInterpFormula A B t
  | _, .resolve (v := v) _ t₁ t₂ => by
      dsimp only [buildInterpFormula]
      have h₁ := isMonotone_toCircuit_buildInterpFormula A B t₁
      have h₂ := isMonotone_toCircuit_buildInterpFormula A B t₂
      rcases v with (u | u) | w
      · simpa using h₁.inf h₂
      · simpa using h₁.sup h₂
      · simpa using h₂.inf ((BooleanCircuit.Circuit.isMonotone_var w).sup h₁)

private lemma buildInterpFormula_left_inv {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A B : CNFFormula ((α ⊕ β) ⊕ γ))
    (hA_part : ∀ C ∈ A, IsLeftPartitionClause C)
    (posOnlyInB : Bool)
    (x : α → Bool) (y : β → Bool) (z : γ → Bool)
    (hAx : Satisfies A (Sum.elim (Sum.elim x y) z)) :
    {C : Clause ((α ⊕ β) ⊕ γ)} → (t : TreeDerivation (A ∪ B) C) →
      (buildInterpFormula A B posOnlyInB t).eval z = true →
      ∃ l ∈ C, (∀ v : β, l.var ≠ Sum.inl (Sum.inr v)) ∧
        l.eval (Sum.elim (Sum.elim x y) z) = true
  | C, .axiomClause _ => by
      dsimp only [buildInterpFormula]
      by_cases hCA : C ∈ A
      · rw [dite_eq_left hCA]; intro _
        have hC_true := (satisfies_iff A _).mp hAx C hCA
        rcases (evalClause_eq_true_iff C _).mp hC_true with ⟨l, hlC, hla⟩
        exact ⟨l, hlC, hA_part C hCA l hlC, hla⟩
      · rw [dite_eq_right hCA]
        rw [bool_eval_formula_bot]; intro hfalse; exact absurd hfalse Bool.false_ne_true
  | _, .weaken hCD t => fun hJ ↦ by
      rcases buildInterpFormula_left_inv A B hA_part posOnlyInB x y z hAx t hJ with
        ⟨l, hlC, hnotB, hla⟩
      exact ⟨l, hCD hlC, hnotB, hla⟩
  | _, .resolve (v := v) hres t₁ t₂ => fun hJ ↦ by
      rcases (isResolvent_iff _ _ _ _).mp hres with ⟨_, _, rfl⟩
      rw [resolvent_apply]
      rcases v with (u | vB) | w
      · dsimp only [buildInterpFormula] at hJ
        rw [bool_eval_formula_inf, Bool.and_eq_true] at hJ
        rcases buildInterpFormula_left_inv A B hA_part posOnlyInB x y z hAx t₁ hJ.1 with
          ⟨l₁, hl₁, hnotB₁, hla₁⟩
        rcases buildInterpFormula_left_inv A B hA_part posOnlyInB x y z hAx t₂ hJ.2 with
          ⟨l₂, hl₂, hnotB₂, hla₂⟩
        by_cases heq1 : l₁ = ⟨Sum.inl (Sum.inl u), true⟩
        · have hne2 : l₂ ≠ ⟨Sum.inl (Sum.inl u), false⟩ := by
            intro heq2; rw [heq1] at hla₁; rw [heq2] at hla₂
            simp only [Literal.eval_mk_true, Literal.eval_mk_false,
              Sum.elim_inl, Bool.not_eq_true'] at hla₁ hla₂
            exact Bool.false_ne_true (hla₂.symm.trans hla₁)
          exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩), hnotB₂, hla₂⟩
        · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq1, hl₁⟩), hnotB₁, hla₁⟩
      · dsimp only [buildInterpFormula] at hJ
        rw [bool_eval_formula_sup, Bool.or_eq_true] at hJ
        rcases hJ with hJ₁ | hJ₂
        · rcases buildInterpFormula_left_inv A B hA_part posOnlyInB x y z hAx t₁ hJ₁ with
            ⟨l₁, hl₁, hnotB₁, hla₁⟩
          have hne1 : l₁ ≠ ⟨Sum.inl (Sum.inr vB), true⟩ := by
            intro heq1; exact hnotB₁ vB (by simp [heq1])
          exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hl₁⟩), hnotB₁, hla₁⟩
        · rcases buildInterpFormula_left_inv A B hA_part posOnlyInB x y z hAx t₂ hJ₂ with
            ⟨l₂, hl₂, hnotB₂, hla₂⟩
          have hne2 : l₂ ≠ ⟨Sum.inl (Sum.inr vB), false⟩ := by
            intro heq2; exact hnotB₂ vB (by simp [heq2])
          exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩), hnotB₂, hla₂⟩
      · cases posOnlyInB
        · dsimp only [buildInterpFormula] at hJ
          rw [ite_eq_right (fun h ↦ absurd h Bool.false_ne_true), bool_eval_formula_sup,
            bool_eval_formula_inf, bool_eval_formula_inf, bool_eval_formula_compl,
            BooleanCircuit.Formula.eval_var, Bool.or_eq_true, Bool.and_eq_true,
            Bool.and_eq_true, Bool.not_eq_true'] at hJ
          rcases hJ with ⟨hzw, hJ₂⟩ | ⟨hzw, hJ₁⟩
          · rcases buildInterpFormula_left_inv A B hA_part false x y z hAx t₂ hJ₂ with
              ⟨l₂, hl₂, hnotB₂, hla₂⟩
            have hne2 : l₂ ≠ ⟨Sum.inr w, false⟩ := by
              intro heq2; rw [heq2] at hla₂; simp [hzw] at hla₂
            exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩), hnotB₂, hla₂⟩
          · rcases buildInterpFormula_left_inv A B hA_part false x y z hAx t₁ hJ₁ with
              ⟨l₁, hl₁, hnotB₁, hla₁⟩
            have hne1 : l₁ ≠ ⟨Sum.inr w, true⟩ := by
              intro heq1; rw [heq1] at hla₁; simp [hzw] at hla₁
            exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hl₁⟩), hnotB₁, hla₁⟩
        · dsimp only [buildInterpFormula] at hJ
          simp only [↓reduceIte] at hJ
          rw [bool_eval_formula_inf, bool_eval_formula_sup,
            BooleanCircuit.Formula.eval_var, Bool.and_eq_true, Bool.or_eq_true] at hJ
          rcases hJ with ⟨hJ₂, hzw | hJ₁⟩
          · rcases buildInterpFormula_left_inv A B hA_part true x y z hAx t₂ hJ₂ with
              ⟨l₂, hl₂, hnotB₂, hla₂⟩
            have hne2 : l₂ ≠ ⟨Sum.inr w, false⟩ := by
              intro heq2; rw [heq2] at hla₂; simp [hzw] at hla₂
            exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩), hnotB₂, hla₂⟩
          · rcases buildInterpFormula_left_inv A B hA_part true x y z hAx t₁ hJ₁ with
              ⟨l₁, hl₁, hnotB₁, hla₁⟩
            by_cases hzw : z w = true
            · rcases buildInterpFormula_left_inv A B hA_part true x y z hAx t₂ hJ₂ with
                ⟨l₂, hl₂, hnotB₂, hla₂⟩
              have hne2 : l₂ ≠ ⟨Sum.inr w, false⟩ := by
                intro heq2; rw [heq2] at hla₂; simp [hzw] at hla₂
              exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩),
                hnotB₂, hla₂⟩
            · have hzw' : z w = false := Bool.eq_false_iff.mpr hzw
              have hne1 : l₁ ≠ ⟨Sum.inr w, true⟩ := by
                intro heq1; rw [heq1] at hla₁; simp [hzw'] at hla₁
              exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hl₁⟩),
                hnotB₁, hla₁⟩

private lemma buildInterpFormula_right_inv {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A B : CNFFormula ((α ⊕ β) ⊕ γ))
    (hB_part : ∀ C ∈ B, IsRightPartitionClause C)
    (posOnlyInB : Bool)
    (hB_pos : posOnlyInB = true → ∀ C ∈ B, ∀ w : γ, (⟨Sum.inr w, false⟩ : Literal _) ∉ C)
    (x : α → Bool) (y : β → Bool) (z : γ → Bool)
    (hBy : Satisfies B (Sum.elim (Sum.elim x y) z)) :
    {C : Clause ((α ⊕ β) ⊕ γ)} → (t : TreeDerivation (A ∪ B) C) →
      (buildInterpFormula A B posOnlyInB t).eval z = false →
      ∃ l ∈ C, (∀ u : α, l.var ≠ Sum.inl (Sum.inl u)) ∧
        (posOnlyInB = true → ∀ w : γ, l ≠ ⟨Sum.inr w, false⟩) ∧
        l.eval (Sum.elim (Sum.elim x y) z) = true
  | C, .axiomClause hC => by
      dsimp only [buildInterpFormula]
      by_cases hCA : C ∈ A
      · rw [dite_eq_left hCA]
        rw [bool_eval_formula_top]; intro htrue; exact absurd htrue.symm Bool.false_ne_true
      · rw [dite_eq_right hCA]; intro _
        have hCB : C ∈ B := (Finset.mem_union.mp hC).resolve_left hCA
        have hC_true := (satisfies_iff B _).mp hBy C hCB
        rcases (evalClause_eq_true_iff C _).mp hC_true with ⟨l, hlC, hla⟩
        exact ⟨l, hlC, hB_part C hCB l hlC, fun hp w heq ↦ hB_pos hp C hCB w (heq ▸ hlC), hla⟩
  | _, .weaken hCD t => fun hJ ↦ by
      rcases buildInterpFormula_right_inv A B hB_part posOnlyInB hB_pos x y z hBy t hJ with
        ⟨l, hlC, hnotA, hnegW, hla⟩
      exact ⟨l, hCD hlC, hnotA, hnegW, hla⟩
  | _, .resolve (v := v) hres t₁ t₂ => fun hJ ↦ by
      rcases (isResolvent_iff _ _ _ _).mp hres with ⟨_, _, rfl⟩
      rw [resolvent_apply]
      rcases v with (uA | vB) | w
      · dsimp only [buildInterpFormula] at hJ
        rw [bool_eval_formula_inf, Bool.and_eq_false_iff] at hJ
        rcases hJ with hJ₁ | hJ₂
        · rcases buildInterpFormula_right_inv A B hB_part posOnlyInB hB_pos x y z hBy t₁ hJ₁
            with ⟨l₁, hl₁, hnotA₁, hnegW₁, hla₁⟩
          have hne1 : l₁ ≠ ⟨Sum.inl (Sum.inl uA), true⟩ := by
            intro heq1; exact hnotA₁ uA (by simp [heq1])
          exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hl₁⟩),
            hnotA₁, hnegW₁, hla₁⟩
        · rcases buildInterpFormula_right_inv A B hB_part posOnlyInB hB_pos x y z hBy t₂ hJ₂
            with ⟨l₂, hl₂, hnotA₂, hnegW₂, hla₂⟩
          have hne2 : l₂ ≠ ⟨Sum.inl (Sum.inl uA), false⟩ := by
            intro heq2; exact hnotA₂ uA (by simp [heq2])
          exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩),
            hnotA₂, hnegW₂, hla₂⟩
      · dsimp only [buildInterpFormula] at hJ
        rw [bool_eval_formula_sup, Bool.or_eq_false_iff] at hJ
        rcases buildInterpFormula_right_inv A B hB_part posOnlyInB hB_pos x y z hBy t₁ hJ.1
          with ⟨l₁, hl₁, hnotA₁, hnegW₁, hla₁⟩
        rcases buildInterpFormula_right_inv A B hB_part posOnlyInB hB_pos x y z hBy t₂ hJ.2
          with ⟨l₂, hl₂, hnotA₂, hnegW₂, hla₂⟩
        by_cases heq1 : l₁ = ⟨Sum.inl (Sum.inr vB), true⟩
        · have hne2 : l₂ ≠ ⟨Sum.inl (Sum.inr vB), false⟩ := by
            intro heq2; rw [heq1] at hla₁; rw [heq2] at hla₂
            simp only [Literal.eval_mk_true, Literal.eval_mk_false,
              Sum.elim_inl, Bool.not_eq_true'] at hla₁ hla₂
            exact Bool.false_ne_true (hla₂.symm.trans hla₁)
          exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩),
            hnotA₂, hnegW₂, hla₂⟩
        · exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq1, hl₁⟩),
            hnotA₁, hnegW₁, hla₁⟩
      · cases posOnlyInB
        · dsimp only [buildInterpFormula] at hJ
          rw [ite_eq_right (fun h ↦ absurd h Bool.false_ne_true), bool_eval_formula_sup,
            bool_eval_formula_inf, bool_eval_formula_inf, bool_eval_formula_compl,
            BooleanCircuit.Formula.eval_var, Bool.or_eq_false_iff] at hJ
          by_cases hzw : z w = true
          · have hJ₂ : (buildInterpFormula A B false t₂).eval z = false := by
              have h1 := hJ.1; rw [hzw, Bool.true_and] at h1; exact h1
            rcases buildInterpFormula_right_inv A B hB_part false hB_pos x y z hBy t₂ hJ₂
              with ⟨l₂, hl₂, hnotA₂, hnegW₂, hla₂⟩
            have hne2 : l₂ ≠ ⟨Sum.inr w, false⟩ := by
              intro heq2; rw [heq2] at hla₂; simp [hzw] at hla₂
            exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩),
              hnotA₂, hnegW₂, hla₂⟩
          · have hzw' : z w = false := Bool.eq_false_iff.mpr hzw
            have hJ₁ : (buildInterpFormula A B false t₁).eval z = false := by
              have h2 := hJ.2; rw [hzw', Bool.not_false, Bool.true_and] at h2; exact h2
            rcases buildInterpFormula_right_inv A B hB_part false hB_pos x y z hBy t₁ hJ₁
              with ⟨l₁, hl₁, hnotA₁, hnegW₁, hla₁⟩
            have hne1 : l₁ ≠ ⟨Sum.inr w, true⟩ := by
              intro heq1; rw [heq1] at hla₁; simp [hzw'] at hla₁
            exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hl₁⟩),
              hnotA₁, hnegW₁, hla₁⟩
        · dsimp only [buildInterpFormula] at hJ
          simp only [↓reduceIte] at hJ
          rw [bool_eval_formula_inf, bool_eval_formula_sup,
            BooleanCircuit.Formula.eval_var, Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hJ
          rcases hJ with hJ₂ | ⟨hzw, hJ₁⟩
          · rcases buildInterpFormula_right_inv A B hB_part true hB_pos x y z hBy t₂ hJ₂
              with ⟨l₂, hl₂, hnotA₂, hnegW₂, hla₂⟩
            have hne2 : l₂ ≠ ⟨Sum.inr w, false⟩ := hnegW₂ rfl w
            exact ⟨l₂, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne2, hl₂⟩),
              hnotA₂, hnegW₂, hla₂⟩
          · rcases buildInterpFormula_right_inv A B hB_part true hB_pos x y z hBy t₁ hJ₁
              with ⟨l₁, hl₁, hnotA₁, hnegW₁, hla₁⟩
            have hne1 : l₁ ≠ ⟨Sum.inr w, true⟩ := by
              intro heq1; rw [heq1] at hla₁; simp [hzw] at hla₁
            exact ⟨l₁, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne1, hl₁⟩),
              hnotA₁, hnegW₁, hla₁⟩

/-- **Krajíček–Pudlák Feasible Interpolation for Tree-Resolution**:
given a Tree-Resolution refutation `t` of `A(x, z) ∧ B(y, z)` with disjoint private variables
`x : α → Bool` and `y : β → Bool` and shared variables `z : γ → Bool`, there exists a straight-line
De Morgan Boolean circuit `I : BooleanCircuit.Circuit γ` of gate size at most `6 * t.nodeSize`
separating `∃ x, Satisfies A (x, y, z)` (where `I.eval z = false`) from `∃ y, Satisfies B (x, y, z)`
(where `I.eval z = true`). -/
theorem treeResolution_feasible_interpolation {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A B : CNFFormula ((α ⊕ β) ⊕ γ)}
    (hA_part : ∀ C ∈ A, IsLeftPartitionClause C)
    (hB_part : ∀ C ∈ B, IsRightPartitionClause C)
    (t : TreeDerivation (A ∪ B) ∅) :
    ∃ I : BooleanCircuit.Circuit γ, I.size ≤ 6 * t.nodeSize ∧
      (∀ (x : α → Bool) (y : β → Bool) (z : γ → Bool),
        Satisfies A (Sum.elim (Sum.elim x y) z) → I.eval z = false) ∧
      (∀ (x : α → Bool) (y : β → Bool) (z : γ → Bool),
        Satisfies B (Sum.elim (Sum.elim x y) z) → I.eval z = true) := by
  let φ := buildInterpFormula A B false t
  refine ⟨φ.toCircuit, (BooleanCircuit.Formula.size_toCircuit φ).le.trans
    (gateSize_buildInterpFormula_le A B false t), fun x y z hAx ↦ ?_, fun x y z hBy ↦ ?_⟩
  · rw [BooleanCircuit.Formula.eval_toCircuit]
    by_contra hnt
    have hJt : φ.eval z = true := Bool.eq_true_of_not_eq_false hnt
    rcases buildInterpFormula_left_inv A B hA_part false x y z hAx t hJt with ⟨l, hl, _⟩
    simp at hl
  · rw [BooleanCircuit.Formula.eval_toCircuit]
    by_contra hnf
    have hJf : φ.eval z = false := Bool.eq_false_iff.mpr hnf
    rcases buildInterpFormula_right_inv A B hB_part false (fun h ↦ by cases h) x y z hBy t hJf
      with ⟨l, hl, _⟩
    simp at hl

/-- **Krajíček's Monotone Feasible Interpolation for Tree-Resolution**:
if in addition every shared variable `w : γ` appears only positively (`⟨Sum.inr w, true⟩`) in `B`,
then the extracted interpolant `I : BooleanCircuit.Circuit γ` is monotone (`I.IsMonotone`, hence
`Monotone I.eval`) and has gate size at most `6 * t.nodeSize`. -/
theorem treeResolution_monotone_feasible_interpolation {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A B : CNFFormula ((α ⊕ β) ⊕ γ)}
    (hA_part : ∀ C ∈ A, IsLeftPartitionClause C)
    (hB_part : ∀ C ∈ B, IsRightPartitionClause C)
    (hB_pos : ∀ C ∈ B, ∀ w : γ, (⟨Sum.inr w, false⟩ : Literal _) ∉ C)
    (t : TreeDerivation (A ∪ B) ∅) :
    ∃ I : BooleanCircuit.Circuit γ, I.IsMonotone ∧ I.size ≤ 6 * t.nodeSize ∧
      (∀ (x : α → Bool) (y : β → Bool) (z : γ → Bool),
        Satisfies A (Sum.elim (Sum.elim x y) z) → I.eval z = false) ∧
      (∀ (x : α → Bool) (y : β → Bool) (z : γ → Bool),
        Satisfies B (Sum.elim (Sum.elim x y) z) → I.eval z = true) := by
  let φ := buildInterpFormula A B true t
  refine ⟨φ.toCircuit, isMonotone_toCircuit_buildInterpFormula A B t,
    (BooleanCircuit.Formula.size_toCircuit φ).le.trans
      (gateSize_buildInterpFormula_le A B true t),
    fun x y z hAx ↦ ?_, fun x y z hBy ↦ ?_⟩
  · rw [BooleanCircuit.Formula.eval_toCircuit]
    by_contra hnt
    have hJt : φ.eval z = true := Bool.eq_true_of_not_eq_false hnt
    rcases buildInterpFormula_left_inv A B hA_part true x y z hAx t hJt with ⟨l, hl, _⟩
    simp at hl
  · rw [BooleanCircuit.Formula.eval_toCircuit]
    by_contra hnf
    have hJf : φ.eval z = false := Bool.eq_false_iff.mpr hnf
    rcases buildInterpFormula_right_inv A B hB_part true (fun _ ↦ hB_pos) x y z hBy t hJf
      with ⟨l, hl, _⟩
    simp at hl

/-- Non-degenerate witness for Tree-Resolution refutation, DAG flattening, and monotone feasible
interpolation: on partitioned variables `(Unit ⊕ Unit) ⊕ Unit`,
`A = {{+x, -z}, {-x}}` (`z = false`) and `B = {{-y, +z}, {+y}}` (`z = true`) are each individually
satisfiable, admit a 4-leaf Tree-Resolution refutation (flattening to a DAG `Refutation`), and yield
a monotone circuit interpolant separating `z = false` from `z = true`. -/
theorem exists_treeResolution_feasible_interpolation_witness :
    ∃ (A B : CNFFormula ((Unit ⊕ Unit) ⊕ Unit)) (t : TreeDerivation (A ∪ B) ∅),
      t.leafSize = 4 ∧
      (∀ C ∈ A, IsLeftPartitionClause C) ∧
      (∀ C ∈ B, IsRightPartitionClause C) ∧
      (∀ C ∈ B, ∀ w : Unit, (⟨Sum.inr w, false⟩ : Literal _) ∉ C) ∧
      IsSatisfiable A ∧ IsSatisfiable B ∧ ¬ IsSatisfiable (A ∪ B) ∧
      (∃ π : Refutation (A ∪ B), π.size ≤ t.nodeSize) ∧
      ∃ I : BooleanCircuit.Circuit Unit, I.IsMonotone ∧ I.size ≤ 6 * t.nodeSize ∧
        I.eval (fun _ ↦ false) = false ∧ I.eval (fun _ ↦ true) = true := by
  let vx : (Unit ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inl ())
  let vy : (Unit ⊕ Unit) ⊕ Unit := Sum.inl (Sum.inr ())
  let vz : (Unit ⊕ Unit) ⊕ Unit := Sum.inr ()
  let C₁ : Clause ((Unit ⊕ Unit) ⊕ Unit) := {⟨vx, true⟩, ⟨vz, false⟩}
  let C₂ : Clause ((Unit ⊕ Unit) ⊕ Unit) := {⟨vx, false⟩}
  let C₃ : Clause ((Unit ⊕ Unit) ⊕ Unit) := {⟨vy, false⟩, ⟨vz, true⟩}
  let C₄ : Clause ((Unit ⊕ Unit) ⊕ Unit) := {⟨vy, true⟩}
  let A : CNFFormula ((Unit ⊕ Unit) ⊕ Unit) := {C₁, C₂}
  let B : CNFFormula ((Unit ⊕ Unit) ⊕ Unit) := {C₃, C₄}
  have hA_part : ∀ C ∈ A, IsLeftPartitionClause C := by
    intro C hC l hl v
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp only [C₁, C₂, Finset.mem_insert, Finset.mem_singleton] at hl
    · rcases hl with rfl | rfl <;> intro h <;> cases h
    · subst hl; intro h; cases h
  have hB_part : ∀ C ∈ B, IsRightPartitionClause C := by
    intro C hC l hl u
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl <;> simp only [C₃, C₄, Finset.mem_insert, Finset.mem_singleton] at hl
    · rcases hl with rfl | rfl <;> intro h <;> cases h
    · subst hl; intro h; cases h
  have hB_pos : ∀ C ∈ B, ∀ w : Unit, (⟨Sum.inr w, false⟩ : Literal _) ∉ C := by
    intro C hC w hmem
    simp only [B, C₃, C₄, vy, vz, Finset.mem_insert, Finset.mem_singleton] at hC hmem
    rcases hC with rfl | rfl <;> simp at hmem
  have hresA : IsResolvent C₁ C₂ vx {⟨vz, false⟩} := by
    refine (isResolvent_iff _ _ _ _).mpr ⟨by simp [C₁], by simp [C₂], ?_⟩
    rw [resolvent_apply]; ext l; simp [C₁, C₂, vx, vz]
  have hresB : IsResolvent C₄ C₃ vy {⟨vz, true⟩} := by
    refine (isResolvent_iff _ _ _ _).mpr ⟨by simp [C₄], by simp [C₃], ?_⟩
    rw [resolvent_apply]; ext l; simp [C₃, C₄, vy, vz]
  have hresZ : IsResolvent ({⟨vz, true⟩} : Clause _) {⟨vz, false⟩} vz ∅ := by
    refine (isResolvent_iff _ _ _ _).mpr ⟨by simp, by simp, ?_⟩
    rw [resolvent_apply]; ext l; simp
  let tA : TreeDerivation (A ∪ B) {⟨vz, false⟩} :=
    TreeDerivation.resolve hresA
      (TreeDerivation.axiomClause (Finset.mem_union_left _ (by simp [A])))
      (TreeDerivation.axiomClause (Finset.mem_union_left _ (by simp [A])))
  let tB : TreeDerivation (A ∪ B) {⟨vz, true⟩} :=
    TreeDerivation.resolve hresB
      (TreeDerivation.axiomClause (Finset.mem_union_right _ (by simp [B])))
      (TreeDerivation.axiomClause (Finset.mem_union_right _ (by simp [B])))
  let t : TreeDerivation (A ∪ B) ∅ := TreeDerivation.resolve hresZ tB tA
  obtain ⟨I, hImon, hIsize, hIA, hIB⟩ :=
    treeResolution_monotone_feasible_interpolation hA_part hB_part hB_pos t
  have hAsat : IsSatisfiable A := by
    refine (isSatisfiable_iff A).mpr ⟨fun _ ↦ false, (satisfies_iff A _).mpr fun C hC ↦ ?_⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vz, false⟩, by simp [C₁], by simp⟩
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vx, false⟩, by simp [C₂], by simp⟩
  have hBsat : IsSatisfiable B := by
    refine (isSatisfiable_iff B).mpr ⟨fun _ ↦ true, (satisfies_iff B _).mpr fun C hC ↦ ?_⟩
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vz, true⟩, by simp [C₃], by simp⟩
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vy, true⟩, by simp [C₄], by simp⟩
  refine ⟨A, B, t, rfl, hA_part, hB_part, hB_pos, hAsat, hBsat, t.unsatisfiable, t.toRefutation,
    I, hImon, hIsize, ?_, ?_⟩
  · refine hIA (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ false)
      ((satisfies_iff A _).mpr fun C hC ↦ ?_)
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vz, false⟩, by simp [C₁], by simp⟩
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vx, false⟩, by simp [C₂], by simp⟩
  · refine hIB (fun _ ↦ true) (fun _ ↦ true) (fun _ ↦ true) ((satisfies_iff B _).mpr fun C hC ↦ ?_)
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vz, true⟩, by simp [C₃], by simp⟩
    · exact (evalClause_eq_true_iff _ _).mpr ⟨⟨vy, true⟩, by simp [C₄], by simp⟩

end FeasibleInterpolation

end ProofComplexity
