module

public import PaperLib.Logic.ProofTheory.Resolution.Basic
public import PaperLib.Combinatorics.ExpanderRouting.Basic

import PaperLib.Logic.ProofTheory.Resolution.SizeWidth
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution Size–Width Tradeoffs, Pigeonhole Tree Lower Bounds, and Tseitin Expander Bounds

Propositional proof-complexity foundations under standard Lean axioms on canonical
`PropositionalResolution` and `SimpleGraph` carriers:

1. DAG and tree-like Resolution (`ResolutionRefutation`, `TreeResolutionDerivation`,
   `TreeResolutionRefutation`), exact DAG conversion, and joint soundness/completeness
   (`resolution_sound_and_refutationComplete`).
2. Ben-Sasson–Wigderson size–width tradeoffs (`benSassonWigderson_sizeWidth_tradeoff`) for
   both tree-like and general DAG Resolution (both $18|\alpha|$ and sharper $8|\alpha|$ forms).
3. Exponential $2^n$ leaf / $2^{n+1}-1$ node tree-resolution lower bounds for $\mathrm{PHP}_n^{n+1}$
   via the Pudlák–Buss Prover–Delayer game (`treeResolution_pigeonhole_expSizeLowerBound`).
4. Odd-charge Tseitin mod-2 parity formulas (`tseitinCNF`) over edge expanders: linear width
   lower bound and exponential DAG Resolution size lower bounds, plus concrete witnesses
   ($\mathrm{PHP}_2^3$ and $K_3$).
-/

public section

universe u

namespace Statistics.KrigingHorvitzResolution

open PropositionalResolution

/-! ### Section 1: DAG and Tree-Like Resolution, Soundness, and Completeness -/

section ResolutionFoundations

variable {α : Type u}

/-- A general (DAG) Resolution refutation of a CNF formula `F`. -/
abbrev ResolutionRefutation [DecidableEq α] (F : CNFFormula α) :=
  PropositionalResolution.Refutation F

/-- Inductive tree-like Resolution derivations of a clause `C` from a CNF formula `F`. -/
inductive TreeResolutionDerivation [DecidableEq α] (F : CNFFormula α) : Clause α → Type u
  /-- An initial (axiom) clause drawn from `F`. -/
  | axiom_clause {C : Clause α} (hC : C ∈ F) : TreeResolutionDerivation F C
  /-- A binary resolution inference on pivot variable `v`. -/
  | resolve {C₁ C₂ : Clause α} (v : α)
      (h₁ : (⟨v, true⟩ : Literal α) ∈ C₁) (h₂ : (⟨v, false⟩ : Literal α) ∈ C₂)
      (t₁ : TreeResolutionDerivation F C₁) (t₂ : TreeResolutionDerivation F C₂) :
      TreeResolutionDerivation F (resolvent C₁ C₂ v)

/-- A tree-like Resolution refutation of `F` is a tree derivation of the empty clause `∅`. -/
abbrev TreeResolutionRefutation [DecidableEq α] (F : CNFFormula α) :=
  TreeResolutionDerivation F ∅

section TreeMetrics

variable [DecidableEq α] {F : CNFFormula α}

/-- Number of leaves (axiom clause occurrences) in a tree-like Resolution derivation. -/
def TreeResolutionDerivation.leafCount : {C : Clause α} → TreeResolutionDerivation F C → ℕ
  | _, .axiom_clause _ => 1
  | _, .resolve _ _ _ t₁ t₂ => t₁.leafCount + t₂.leafCount

/-- Leaf count of an axiom leaf is `1`. -/
@[simp] theorem TreeResolutionDerivation.leafCount_axiom_clause {C : Clause α} (hC : C ∈ F) :
    (TreeResolutionDerivation.axiom_clause hC).leafCount = 1 := by rfl

/-- Leaf count of a resolution node is the sum of its children's leaf counts. -/
@[simp] theorem TreeResolutionDerivation.leafCount_resolve {C₁ C₂ : Clause α} (v : α)
    (h₁ : (⟨v, true⟩ : Literal α) ∈ C₁) (h₂ : (⟨v, false⟩ : Literal α) ∈ C₂)
    (t₁ : TreeResolutionDerivation F C₁) (t₂ : TreeResolutionDerivation F C₂) :
    (TreeResolutionDerivation.resolve v h₁ h₂ t₁ t₂).leafCount =
      t₁.leafCount + t₂.leafCount := by rfl

/-- Every tree-like Resolution derivation has at least one leaf. -/
theorem TreeResolutionDerivation.one_le_leafCount {C : Clause α}
    (t : TreeResolutionDerivation F C) : 1 ≤ t.leafCount := by
  induction t with
  | axiom_clause _ => exact le_rfl
  | resolve _ _ _ _ _ ih₁ _ => simp only [leafCount_resolve]; omega

/-- Total number of nodes (leaves plus internal resolution steps) in a tree derivation. -/
def TreeResolutionDerivation.nodeCount : {C : Clause α} → TreeResolutionDerivation F C → ℕ
  | _, .axiom_clause _ => 1
  | _, .resolve _ _ _ t₁ t₂ => t₁.nodeCount + t₂.nodeCount + 1

/-- Node count of an axiom leaf is `1`. -/
@[simp] theorem TreeResolutionDerivation.nodeCount_axiom_clause {C : Clause α} (hC : C ∈ F) :
    (TreeResolutionDerivation.axiom_clause hC).nodeCount = 1 := by rfl

/-- Node count of a resolution node is `t₁.nodeCount + t₂.nodeCount + 1`. -/
@[simp] theorem TreeResolutionDerivation.nodeCount_resolve {C₁ C₂ : Clause α} (v : α)
    (h₁ : (⟨v, true⟩ : Literal α) ∈ C₁) (h₂ : (⟨v, false⟩ : Literal α) ∈ C₂)
    (t₁ : TreeResolutionDerivation F C₁) (t₂ : TreeResolutionDerivation F C₂) :
    (TreeResolutionDerivation.resolve v h₁ h₂ t₁ t₂).nodeCount =
      t₁.nodeCount + t₂.nodeCount + 1 := by rfl

/-- Full binary tree identity relating node count and leaf count. -/
theorem TreeResolutionDerivation.nodeCount_eq_two_mul_leafCount_sub_one {C : Clause α}
    (t : TreeResolutionDerivation F C) : t.nodeCount = 2 * t.leafCount - 1 := by
  induction t with
  | axiom_clause _ => rfl
  | resolve _ _ _ t₁ t₂ ih₁ ih₂ =>
    have := t₁.one_le_leafCount; have := t₂.one_le_leafCount
    simp only [nodeCount_resolve, leafCount_resolve]; omega

/-- Leaf count never exceeds node count. -/
theorem TreeResolutionDerivation.leafCount_le_nodeCount {C : Clause α}
    (t : TreeResolutionDerivation F C) : t.leafCount ≤ t.nodeCount := by
  have := t.one_le_leafCount; rw [t.nodeCount_eq_two_mul_leafCount_sub_one]; omega

/-- Maximum clause cardinality occurring anywhere in a tree-like Resolution derivation. -/
def TreeResolutionDerivation.treeWidth : {C : Clause α} → TreeResolutionDerivation F C → ℕ
  | C, .axiom_clause _ => C.card
  | _, .resolve (C₁ := C₁) (C₂ := C₂) v _ _ t₁ t₂ =>
      max (resolvent C₁ C₂ v).card (max t₁.treeWidth t₂.treeWidth)

/-- Width of an axiom leaf is its clause cardinality. -/
@[simp] theorem TreeResolutionDerivation.treeWidth_axiom_clause {C : Clause α} (hC : C ∈ F) :
    (TreeResolutionDerivation.axiom_clause hC).treeWidth = C.card := by rfl

/-- Width of a resolution node is the maximum of the resolvent and subtree widths. -/
@[simp] theorem TreeResolutionDerivation.treeWidth_resolve {C₁ C₂ : Clause α} (v : α)
    (h₁ : (⟨v, true⟩ : Literal α) ∈ C₁) (h₂ : (⟨v, false⟩ : Literal α) ∈ C₂)
    (t₁ : TreeResolutionDerivation F C₁) (t₂ : TreeResolutionDerivation F C₂) :
    (TreeResolutionDerivation.resolve v h₁ h₂ t₁ t₂).treeWidth =
      max (resolvent C₁ C₂ v).card (max t₁.treeWidth t₂.treeWidth) := by rfl

private theorem foldr_max_append (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr max 0 = max (l₁.foldr max 0) (l₂.foldr max 0) := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, max_assoc]

private theorem valid_append_prefix (π : Derivation F) (l : List (Clause α))
    (i : Fin (π.steps ++ l).length) (hi : i.1 < π.steps.length) :
    (π.steps ++ l)[i] ∈ F ∨
      ∃ (j k : Fin (π.steps ++ l).length) (v : α),
        j < i ∧ k < i ∧ IsResolvent (π.steps ++ l)[j] (π.steps ++ l)[k] v (π.steps ++ l)[i] := by
  rw [show (π.steps ++ l)[i] = π.steps[i.1]'hi from List.getElem_append_left hi]
  rcases π.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
  · exact Or.inl h
  · refine Or.inr ⟨⟨j.1, by rw [List.length_append]; omega⟩,
      ⟨k.1, by rw [List.length_append]; omega⟩, v, hj, hk, ?_⟩
    simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres

private def derivationAppend (π₁ π₂ : Derivation F) : Derivation F where
  steps := π₁.steps ++ π₂.steps
  valid i := by
    by_cases hi : i.1 < π₁.steps.length
    · exact valid_append_prefix π₁ π₂.steps i hi
    · have hi' : i.1 - π₁.steps.length < π₂.steps.length := by
        have := i.2; simp only [List.length_append] at this; omega
      rw [show (π₁.steps ++ π₂.steps)[i] = π₂.steps[i.1 - π₁.steps.length]'hi' from
        List.getElem_append_right (by omega)]
      rcases π₂.valid ⟨i.1 - π₁.steps.length, hi'⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · have hjlt : j.1 < i.1 - π₁.steps.length := hj
        have hklt : k.1 < i.1 - π₁.steps.length := hk
        refine Or.inr ⟨⟨π₁.steps.length + j.1, by rw [List.length_append]; omega⟩,
          ⟨π₁.steps.length + k.1, by rw [List.length_append]; omega⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_right (by omega : π₁.steps.length ≤ π₁.steps.length + j.1),
          List.getElem_append_right (by omega : π₁.steps.length ≤ π₁.steps.length + k.1)] using hres

private def derivationSnoc (π : Derivation F) (C : Clause α)
    (hC : C ∈ F ∨ ∃ (j k : Fin π.steps.length) (v : α),
      IsResolvent π.steps[j] π.steps[k] v C) : Derivation F where
  steps := π.steps ++ [C]
  valid i := by
    by_cases hi : i.1 < π.steps.length
    · exact valid_append_prefix π [C] i hi
    · have hi_eq : i.1 = π.steps.length := by have := i.2; simp at this; omega
      rw [show (π.steps ++ [C])[i] = C by change (π.steps ++ [C])[i.1]'i.2 = C; simp [hi_eq]]
      rcases hC with h | ⟨j, k, v, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, by rw [List.length_append]; omega⟩,
          ⟨k.1, by rw [List.length_append]; omega⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres

private def toDerivationAux :
    {C : Clause α} → (t : TreeResolutionDerivation F C) →
      { π : Derivation F // C ∈ π.steps ∧ π.size = t.nodeCount ∧ π.width = t.treeWidth }
  | C, .axiom_clause hC =>
      ⟨⟨[C], fun _ ↦ Or.inl (by simp [hC])⟩, by simp, by simp [Derivation.size_eq_length],
        by rw [Derivation.width_apply, TreeResolutionDerivation.treeWidth_axiom_clause]; simp⟩
  | _, .resolve (C₁ := C₁) (C₂ := C₂) v h₁ h₂ t₁ t₂ =>
      let ⟨π₁, hm₁, hs₁, hw₁⟩ := toDerivationAux t₁
      let ⟨π₂, hm₂, hs₂, hw₂⟩ := toDerivationAux t₂
      let π₁₂ := derivationAppend π₁ π₂
      have hm₁' : C₁ ∈ π₁₂.steps := List.mem_append_left _ hm₁
      have hm₂' : C₂ ∈ π₁₂.steps := List.mem_append_right _ hm₂
      have hres : ∃ (j k : Fin π₁₂.steps.length) (v₀ : α),
          IsResolvent π₁₂.steps[j] π₁₂.steps[k] v₀ (resolvent C₁ C₂ v) := by
        rcases List.getElem_of_mem hm₁' with ⟨j, hj, hj_eq⟩
        rcases List.getElem_of_mem hm₂' with ⟨k, hk, hk_eq⟩
        exact ⟨⟨j, hj⟩, ⟨k, hk⟩, v, (isResolvent_iff _ _ _ _).mpr
          ⟨hj_eq.symm ▸ h₁, hk_eq.symm ▸ h₂,
            show resolvent C₁ C₂ v = resolvent π₁₂.steps[j] π₁₂.steps[k] v by rw [hj_eq, hk_eq]⟩⟩
      let π := derivationSnoc π₁₂ (resolvent C₁ C₂ v) (Or.inr hres)
      ⟨π, by simp [π, derivationSnoc], by
        simp only [π, π₁₂, derivationSnoc, derivationAppend, Derivation.size_eq_length,
          List.length_append, List.length_singleton, TreeResolutionDerivation.nodeCount_resolve]
        rw [← Derivation.size_eq_length, hs₁, ← Derivation.size_eq_length, hs₂], by
        simp only [π, π₁₂, Derivation.width_apply, derivationSnoc, derivationAppend,
          List.map_append, foldr_max_append, List.map_singleton, List.foldr_cons, List.foldr_nil,
          Nat.max_zero, TreeResolutionDerivation.treeWidth_resolve]
        rw [← Derivation.width_apply, hw₁, ← Derivation.width_apply, hw₂, max_comm]⟩

/-- Converts a tree-like Resolution derivation into a DAG `Derivation`. -/
def TreeResolutionDerivation.toDerivation {C : Clause α}
    (t : TreeResolutionDerivation F C) : Derivation F := (toDerivationAux t).1

/-- The derived clause `C` occurs in `t.toDerivation.steps`. -/
theorem TreeResolutionDerivation.mem_toDerivation_steps {C : Clause α}
    (t : TreeResolutionDerivation F C) : C ∈ t.toDerivation.steps := (toDerivationAux t).2.1

/-- Exact size preservation under tree-to-DAG conversion. -/
theorem TreeResolutionDerivation.toDerivation_size {C : Clause α}
    (t : TreeResolutionDerivation F C) : t.toDerivation.size = t.nodeCount :=
  (toDerivationAux t).2.2.1

/-- Exact width preservation under tree-to-DAG conversion. -/
theorem TreeResolutionDerivation.toDerivation_width {C : Clause α}
    (t : TreeResolutionDerivation F C) : t.toDerivation.width = t.treeWidth :=
  (toDerivationAux t).2.2.2

/-- Converts a tree-like Resolution refutation into a DAG `ResolutionRefutation`. -/
def TreeResolutionRefutation.toRefutation (T : TreeResolutionRefutation F) :
    ResolutionRefutation F where
  toDerivation := T.toDerivation
  empty_mem := T.mem_toDerivation_steps

/-- Size of `T.toRefutation` equals `T.nodeCount`. -/
theorem TreeResolutionRefutation.toRefutation_size (T : TreeResolutionRefutation F) :
    T.toRefutation.size = T.nodeCount := T.toDerivation_size

/-- Width of `T.toRefutation` equals `T.treeWidth`. -/
@[simp] theorem TreeResolutionRefutation.toRefutation_width (T : TreeResolutionRefutation F) :
    T.toRefutation.width = T.treeWidth := T.toDerivation_width

end TreeMetrics

private theorem lift_treeDerivation_restrict [DecidableEq α] {F : CNFFormula α}
    {x : α} {b : Bool} {C : Clause α} (t : TreeResolutionDerivation (restrictCNF F x b) C) :
    ∃ D : Clause α, (D = C ∨ D = insert ⟨x, !b⟩ C) ∧ Nonempty (TreeResolutionDerivation F D) := by
  induction t with
  | axiom_clause hD =>
    rcases mem_restrictCNF.mp hD with ⟨C₀, hC₀, _, hCer⟩
    refine ⟨C₀, ?_, ⟨.axiom_clause hC₀⟩⟩; rw [← hCer]
    exact if hm : (⟨x, !b⟩ : Literal α) ∈ C₀ then Or.inr (Finset.insert_erase hm).symm
      else Or.inl (Finset.erase_eq_of_notMem hm).symm
  | @resolve C₁ C₂ v h₁ h₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨D₁, hD₁, ⟨t₁'⟩⟩; rcases ih₂ with ⟨D₂, hD₂, ⟨t₂'⟩⟩
    have h₁' : (⟨v, true⟩ : Literal α) ∈ D₁ := by rcases hD₁ with rfl | rfl <;> simp [h₁]
    have h₂' : (⟨v, false⟩ : Literal α) ∈ D₂ := by rcases hD₂ with rfl | rfl <;> simp [h₂]
    refine ⟨resolvent D₁ D₂ v, ?_, ⟨.resolve v h₁' h₂' t₁' t₂'⟩⟩; simp only [resolvent_apply]
    rcases hD₁ with rfl | rfl <;> rcases hD₂ with rfl | rfl
    · exact Or.inl rfl
    · exact if h : (⟨x, !b⟩ : Literal α) = ⟨v, false⟩
        then Or.inl (by rw [h, Finset.erase_insert_eq_erase])
        else Or.inr (by rw [Finset.erase_insert_of_ne h, Finset.union_insert])
    · exact if h : (⟨x, !b⟩ : Literal α) = ⟨v, true⟩
        then Or.inl (by rw [h, Finset.erase_insert_eq_erase])
        else Or.inr (by rw [Finset.erase_insert_of_ne h, Finset.insert_union])
    · by_cases h1 : (⟨x, !b⟩ : Literal α) = ⟨v, true⟩
      · exact Or.inr (by rw [h1, Finset.erase_insert_eq_erase,
          Finset.erase_insert_of_ne (by simp), Finset.union_insert])
      · exact if h2 : (⟨x, !b⟩ : Literal α) = ⟨v, false⟩
          then Or.inr (by rw [h2, Finset.erase_insert_eq_erase,
            Finset.erase_insert_of_ne (by simp), Finset.insert_union])
          else Or.inr (by rw [Finset.erase_insert_of_ne h1, Finset.erase_insert_of_ne h2,
            Finset.insert_union, Finset.union_insert, Finset.insert_idem])

private theorem exists_treeRefutation_on_vars [DecidableEq α] :
    ∀ (n : ℕ) (V : Finset α), V.card = n →
      ∀ (F : CNFFormula α), (∀ C ∈ F, clauseVars C ⊆ V) → ¬ IsSatisfiable F →
        Nonempty (TreeResolutionRefutation F) := by
  intro n; induction n with
  | zero =>
    intro V hV F hFV hunsat; have hVe := Finset.card_eq_zero.mp hV; subst hVe
    by_cases hmem : (∅ : Clause α) ∈ F
    · exact ⟨.axiom_clause hmem⟩
    · exfalso; apply hunsat
      refine (isSatisfiable_iff F).mpr ⟨fun _ ↦ false, (satisfies_iff _ _).mpr fun C hC ↦ ?_⟩
      have hCe : C = ∅ := by
        by_contra hne; rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨l, hl⟩
        exact absurd (hFV C hC (mem_clauseVars.mpr ⟨l, hl, rfl⟩)) (by simp)
      exact absurd (hCe ▸ hC) hmem
  | succ n ih =>
    intro V hV F hFV hunsat; rcases Finset.card_pos.mp (by omega : 0 < V.card) with ⟨x, hx⟩
    have hcard_er : (V.erase x).card = n := by rw [Finset.card_erase_of_mem hx, hV]; omega
    have hunsat_b : ∀ b : Bool, ¬ IsSatisfiable (restrictCNF F x b) := fun b hsat ↦ by
      rcases (isSatisfiable_iff _).mp hsat with ⟨σ, hσ⟩
      exact hunsat ((isSatisfiable_iff F).mpr ⟨Function.update σ x b,
        satisfies_restrictCNF_iff.mp hσ⟩)
    rcases ih (V.erase x) hcard_er _ (clauseVars_restrictCNF_subset hFV x true)
      (hunsat_b true) with ⟨T₁⟩
    rcases ih (V.erase x) hcard_er _ (clauseVars_restrictCNF_subset hFV x false)
      (hunsat_b false) with ⟨T₀⟩
    rcases lift_treeDerivation_restrict T₁ with ⟨D₁, hD₁, ⟨t₁⟩⟩
    rcases lift_treeDerivation_restrict T₀ with ⟨D₀, hD₀, ⟨t₀⟩⟩
    rcases hD₁ with rfl | rfl
    · exact ⟨t₁⟩
    · rcases hD₀ with rfl | rfl
      · exact ⟨t₀⟩
      · have heq : resolvent ({⟨x, true⟩} : Clause α) ({⟨x, false⟩} : Clause α) x = ∅ := by
          simp [resolvent_apply]
        have t := TreeResolutionDerivation.resolve x
          (by simp : (⟨x, true⟩ : Literal α) ∈ ({⟨x, true⟩} : Clause α))
          (by simp : (⟨x, false⟩ : Literal α) ∈ ({⟨x, false⟩} : Clause α))
          (by simpa using t₀) (by simpa using t₁)
        rw [heq] at t; exact ⟨t⟩

/-- Soundness and refutational completeness of both general DAG Resolution and tree-like
Resolution on finite variable types. -/
theorem resolution_sound_and_refutationComplete [Finite α] [DecidableEq α] (F : CNFFormula α) :
    (Nonempty (ResolutionRefutation F) ↔ ¬ IsSatisfiable F) ∧
      (Nonempty (TreeResolutionRefutation F) ↔ ¬ IsSatisfiable F) := by
  have : Fintype α := Fintype.ofFinite α
  exact ⟨nonempty_refutation_iff_not_isSatisfiable,
    ⟨fun ⟨T⟩ ↦ not_isSatisfiable_of_refutation T.toRefutation, fun hunsat ↦
      exists_treeRefutation_on_vars (Fintype.card α) Finset.univ rfl F
        (fun _ _ _ _ ↦ Finset.mem_univ _) hunsat⟩⟩

end ResolutionFoundations

/-! ### Section 2: Ben-Sasson–Wigderson Size–Width Tradeoff -/

section SizeWidthTradeoff

variable {α : Type u}

private theorem mem_resolvent_left [DecidableEq α] {C₁ C₂ : Clause α} {v : α} {l : Literal α}
    (hne : l ≠ ⟨v, true⟩) (hl : l ∈ C₁) : l ∈ resolvent C₁ C₂ v := by
  rw [resolvent_apply]; exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hl⟩)

private theorem mem_resolvent_right [DecidableEq α] {C₁ C₂ : Clause α} {v : α} {l : Literal α}
    (hne : l ≠ ⟨v, false⟩) (hl : l ∈ C₂) : l ∈ resolvent C₁ C₂ v := by
  rw [resolvent_apply]; exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hl⟩)

private theorem restrict_treeDerivation [DecidableEq α] {F : CNFFormula α} {C : Clause α}
    (t : TreeResolutionDerivation F C) (x : α) (b : Bool) (hxb : (⟨x, b⟩ : Literal α) ∉ C) :
    ∃ (C' : Clause α) (t' : TreeResolutionDerivation (restrictCNF F x b) C'),
      C' ⊆ C.erase ⟨x, !b⟩ ∧ t'.leafCount ≤ t.leafCount := by
  induction t with
  | axiom_clause hC =>
    exact ⟨_, .axiom_clause (mem_restrictCNF.mpr ⟨_, hC, hxb, rfl⟩), Finset.Subset.rfl, le_rfl⟩
  | @resolve C₁ C₂ v h₁ h₂ t₁ t₂ ih₁ ih₂ =>
    by_cases hvx : v = x
    · subst hvx; cases b with
      | true =>
        rcases ih₂ (fun hm ↦ hxb (mem_resolvent_right (by simp) hm)) with ⟨C₂', t₂', hsub₂, hlc₂⟩
        refine ⟨C₂', t₂', fun l hl ↦ ?_, by simp; omega⟩
        rcases Finset.mem_erase.mp (hsub₂ hl) with ⟨h1, h2⟩
        exact Finset.mem_erase.mpr ⟨h1, mem_resolvent_right h1 h2⟩
      | false =>
        rcases ih₁ (fun hm ↦ hxb (mem_resolvent_left (by simp) hm)) with ⟨C₁', t₁', hsub₁, hlc₁⟩
        refine ⟨C₁', t₁', fun l hl ↦ ?_, by simp; omega⟩
        rcases Finset.mem_erase.mp (hsub₁ hl) with ⟨h1, h2⟩
        exact Finset.mem_erase.mpr ⟨h1, mem_resolvent_left h1 h2⟩
    · have hne_t : (⟨x, b⟩ : Literal α) ≠ ⟨v, true⟩ := fun h ↦ hvx (congrArg Literal.var h).symm
      have hne_f : (⟨x, b⟩ : Literal α) ≠ ⟨v, false⟩ := fun h ↦ hvx (congrArg Literal.var h).symm
      rcases ih₁ (fun hm ↦ hxb (mem_resolvent_left hne_t hm)) with ⟨C₁', t₁', hsub₁, hlc₁⟩
      rcases ih₂ (fun hm ↦ hxb (mem_resolvent_right hne_f hm)) with ⟨C₂', t₂', hsub₂, hlc₂⟩
      by_cases hp₁ : (⟨v, true⟩ : Literal α) ∈ C₁'
      · by_cases hp₂ : (⟨v, false⟩ : Literal α) ∈ C₂'
        · refine ⟨resolvent C₁' C₂' v, .resolve v hp₁ hp₂ t₁' t₂', fun l hl ↦ ?_, by simp; omega⟩
          rw [resolvent_apply, Finset.mem_union] at hl; rcases hl with hl | hl
          · rcases Finset.mem_erase.mp hl with ⟨hneq, hm'⟩
            rcases Finset.mem_erase.mp (hsub₁ hm') with ⟨h1, h2⟩
            exact Finset.mem_erase.mpr ⟨h1, mem_resolvent_left hneq h2⟩
          · rcases Finset.mem_erase.mp hl with ⟨hneq, hm'⟩
            rcases Finset.mem_erase.mp (hsub₂ hm') with ⟨h1, h2⟩
            exact Finset.mem_erase.mpr ⟨h1, mem_resolvent_right hneq h2⟩
        · refine ⟨C₂', t₂', fun l hl ↦ ?_, by simp; omega⟩
          rcases Finset.mem_erase.mp (hsub₂ hl) with ⟨h1, h2⟩
          exact Finset.mem_erase.mpr ⟨h1, mem_resolvent_right (fun heq ↦ hp₂ (heq ▸ hl)) h2⟩
      · refine ⟨C₁', t₁', fun l hl ↦ ?_, by simp; omega⟩
        rcases Finset.mem_erase.mp (hsub₁ hl) with ⟨h1, h2⟩
        exact Finset.mem_erase.mpr ⟨h1, mem_resolvent_left (fun heq ↦ hp₁ (heq ▸ hl)) h2⟩

private theorem minRefutationWidth_le_of_treeLeafCount_lt [DecidableEq α] :
    ∀ (m b : ℕ) (F : CNFFormula α) (C : Clause α) (T : TreeResolutionDerivation F C),
      C = ∅ → T.leafCount = m → T.leafCount < 2 ^ (b + 1) →
      minRefutationWidth F ≤ maxClauseWidth F + b := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro b F C T hC hTeq hTlt; cases T with
    | axiom_clause hEmpty =>
      subst hC
      have hw0 : (TreeResolutionRefutation.toRefutation (.axiom_clause hEmpty)).width = 0 := by simp
      exact (minRefutationWidth_le
        (TreeResolutionRefutation.toRefutation (.axiom_clause hEmpty))).trans (by omega)
    | @resolve C₁ C₂ v h₁ h₂ t₁ t₂ =>
      have hlc₁ := t₁.one_le_leafCount; have hlc₂ := t₂.one_le_leafCount
      have hsum : t₁.leafCount + t₂.leafCount = m := hTeq
      have hb_pos : 1 ≤ b := by
        by_contra hb0; have : b = 0 := by omega
        subst this; simp at hTlt; omega
      have hres_empty : (C₁.erase ⟨v, true⟩) ∪ (C₂.erase ⟨v, false⟩) = ∅ := by
        rw [← resolvent_apply]; exact hC
      have hC₁_er : C₁.erase ⟨v, true⟩ = ∅ :=
        Finset.subset_empty.mp (Finset.subset_union_left.trans hres_empty.subset)
      have hC₂_er : C₂.erase ⟨v, false⟩ = ∅ :=
        Finset.subset_empty.mp (Finset.subset_union_right.trans hres_empty.subset)
      have hnf₁ : (⟨v, false⟩ : Literal α) ∉ C₁ := fun hm ↦ by
        have : (⟨v, false⟩ : Literal α) ∈ C₁.erase ⟨v, true⟩ := Finset.mem_erase.mpr ⟨by simp, hm⟩
        simp [hC₁_er] at this
      have hnt₂ : (⟨v, true⟩ : Literal α) ∉ C₂ := fun hm ↦ by
        have : (⟨v, true⟩ : Literal α) ∈ C₂.erase ⟨v, false⟩ := Finset.mem_erase.mpr ⟨by simp, hm⟩
        simp [hC₂_er] at this
      rcases restrict_treeDerivation t₁ v false hnf₁ with ⟨C₁', T₁', hsub₁, hT₁_lc⟩
      have hC₁'_empty : C₁' = ∅ := Finset.subset_empty.mp (hsub₁.trans (by simp [hC₁_er]))
      subst hC₁'_empty
      rcases restrict_treeDerivation t₂ v true hnt₂ with ⟨C₂', T₂', hsub₂, hT₂_lc⟩
      have hC₂'_empty : C₂' = ∅ := Finset.subset_empty.mp (hsub₂.trans (by simp [hC₂_er]))
      subst hC₂'_empty
      have hcomb : ∀ (pol : Bool) (Ts : TreeResolutionRefutation (restrictCNF F v pol))
          (Tl : TreeResolutionRefutation (restrictCNF F v (!pol))),
          Ts.leafCount < m → Tl.leafCount < m → 2 * Ts.leafCount < 2 ^ (b + 1) →
          Tl.leafCount < 2 ^ (b + 1) → minRefutationWidth F ≤ maxClauseWidth F + b := by
        intro pol Ts Tl hs_lt hl_lt hs_pow hl_pow
        have hTs_pow : Ts.leafCount < 2 ^ ((b - 1) + 1) := by
          rw [Nat.sub_add_cancel hb_pos, pow_succ'] at *; omega
        have hw_s := (ih Ts.leafCount hs_lt (b - 1) _ _ Ts rfl rfl hTs_pow).trans
          (Nat.add_le_add_right (maxClauseWidth_restrictCNF_le F v pol) _)
        have hw_l := (ih Tl.leafCount hl_lt b _ _ Tl rfl rfl hl_pow).trans
          (Nat.add_le_add_right (maxClauseWidth_restrictCNF_le F v (!pol)) _)
        rcases exists_refutation_width_eq ⟨Ts.toRefutation⟩ with ⟨π_s, hπ_s⟩
        rcases exists_refutation_width_eq ⟨Tl.toRefutation⟩ with ⟨π_l, hπ_l⟩
        rcases combine_restrict_refutations (x := v) (b := pol) (w := maxClauseWidth F + b)
            (by omega) π_s (by omega) π_l (by omega) with ⟨π, hπ⟩
        exact (minRefutationWidth_le π).trans hπ
      exact if hcmp : t₁.leafCount ≤ t₂.leafCount
        then hcomb false T₁' T₂' (by omega) (by omega) (by omega) (by omega)
        else hcomb true T₂' T₁' (by omega) (by omega) (by omega) (by omega)

/-- Tree-like Ben-Sasson–Wigderson width–size inequality:
`2 ^ (minRefutationWidth F - maxClauseWidth F) ≤ T.leafCount`. -/
theorem two_pow_width_sub_le_treeLeafCount [DecidableEq α] {F : CNFFormula α}
    (T : TreeResolutionRefutation F) :
    2 ^ (minRefutationWidth F - maxClauseWidth F) ≤ T.leafCount := by
  have h1 := T.one_le_leafCount
  have hw := minRefutationWidth_le_of_treeLeafCount_lt T.leafCount (Nat.log 2 T.leafCount)
    F ∅ T rfl rfl (Nat.lt_pow_succ_log_self (by decide) T.leafCount)
  exact (Nat.pow_le_pow_right (by decide) (by omega)).trans (Nat.pow_log_le_self 2 (by omega))

/-- Real-logarithmic form of the tree-like Ben-Sasson–Wigderson width bound. -/
theorem minRefutationWidth_le_maxClauseWidth_add_log_treeLeafCount [DecidableEq α]
    {F : CNFFormula α} (T : TreeResolutionRefutation F) :
    (minRefutationWidth F : ℝ) ≤
      (maxClauseWidth F : ℝ) + Real.log (T.leafCount : ℝ) / Real.log 2 := by
  have h1 : (1 : ℝ) ≤ (T.leafCount : ℝ) := by exact_mod_cast T.one_le_leafCount
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hle : minRefutationWidth F ≤ maxClauseWidth F
  · have : (minRefutationWidth F : ℝ) ≤ (maxClauseWidth F : ℝ) := by exact_mod_cast hle
    linarith [div_nonneg (Real.log_nonneg h1) hlog2.le]
  · push Not at hle
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast two_pow_width_sub_le_treeLeafCount T :
        ((2 : ℝ) ^ (minRefutationWidth F - maxClauseWidth F)) ≤ (T.leafCount : ℝ))
    rw [Real.log_pow] at hlog; have := (le_div_iff₀ hlog2).mpr hlog
    have : ((minRefutationWidth F - maxClauseWidth F : ℕ) : ℝ) =
        (minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) := Nat.cast_sub hle.le
    linarith

private theorem two_le_card_and_four_le_size_of_width_gt [Fintype α] [DecidableEq α]
    (hcard : 1 ≤ Fintype.card α) {F : CNFFormula α} (hNT : ∀ C ∈ F, ¬ IsTautology C)
    (hRef : Nonempty (Refutation F)) (hW : maxClauseWidth F < minRefutationWidth F) :
    2 ≤ Fintype.card α ∧ 4 ≤ minRefutationSize F := by
  rcases exists_refutation_size_eq hRef with ⟨π₀, hπ₀_size⟩
  rcases exists_tautologyFree_refutation hNT π₀ with ⟨π, hπ_size, _, hπNT⟩
  have hEmptyNotMem : (∅ : Clause α) ∉ F := fun hEmpty ↦ by
    have hW0 : minRefutationWidth F = 0 := Nat.eq_zero_of_le_zero <|
      (minRefutationWidth_le (TreeResolutionRefutation.toRefutation (.axiom_clause hEmpty))).trans
        (by simp)
    omega
  refine ⟨?_, ?_⟩
  · by_contra hlt; have hN1 : Fintype.card α = 1 := by omega
    have hπw : π.width ≤ 1 := (Derivation.width_le_iff π.toDerivation).mpr fun C hC ↦ by
      rw [card_eq_card_clauseVars_of_not_isTautology (hπNT C hC)]
      exact (clauseVars C).card_le_univ.trans hN1.le
    have := (minRefutationWidth_le π).trans hπw; have hk0 : maxClauseWidth F = 0 := by omega
    have hFne : F.Nonempty := by
      by_contra hFe; rw [Finset.not_nonempty_iff_eq_empty] at hFe
      exact not_isSatisfiable_of_refutation π
        ((isSatisfiable_iff F).mpr ⟨fun _ ↦ false, (satisfies_iff _ _).mpr (by simp [hFe])⟩)
    rcases hFne with ⟨C, hC⟩
    have hCe : C = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((card_le_maxClauseWidth hC).trans hk0.le))
    exact hEmptyNotMem (hCe ▸ hC)
  · by_contra hlt
    have hlen : π.steps.length ≤ 3 := by
      rw [← Derivation.size_eq_length]; exact hπ_size.trans (by omega)
    have hstep0 : ∀ (h0 : 0 < π.steps.length), π.steps[0]'h0 ∈ F := fun h0 ↦ by
      rcases π.valid ⟨0, h0⟩ with hm | ⟨j, _, _, hj, _, _⟩
      · exact hm
      · change j.1 < 0 at hj; omega
    have hstep1 : ∀ (h1 : 1 < π.steps.length), π.steps[1]'h1 ∈ F := fun h1 ↦ by
      rcases π.valid ⟨1, h1⟩ with hm | ⟨j, k, v, hj, hk, hres⟩
      · exact hm
      · change j.1 < 1 at hj; change k.1 < 1 at hk
        have hj0 : j.1 = 0 := by omega
        have hk0 : k.1 = 0 := by omega
        rcases (isResolvent_iff _ _ _ _).mp hres with ⟨ht, hf, _⟩
        have h0 : 0 < π.steps.length := by omega
        exact absurd ((isTautology_iff (π.steps[0]'h0)).mpr
          ⟨v, by simpa [hj0] using ht, by simpa [hk0] using hf⟩) (hπNT _ (List.getElem_mem h0))
    have hπw_le : π.width ≤ maxClauseWidth F :=
      (Derivation.width_le_iff π.toDerivation).mpr fun C hC ↦ by
        rcases List.getElem_of_mem hC with ⟨i, hi, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact card_le_maxClauseWidth (hstep0 hi)
        · exact card_le_maxClauseWidth (hstep1 hi)
        · rcases List.getElem_of_mem π.empty_mem with ⟨j, hj, hj_eq⟩
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
          · exact absurd (hj_eq ▸ hstep0 hj) hEmptyNotMem
          · exact absurd (hj_eq ▸ hstep1 hj) hEmptyNotMem
          · simp [hj_eq]
    have := (minRefutationWidth_le π).trans hπw_le; omega

private theorem dag_width_le_two_L_add_two [Fintype α] [DecidableEq α]
    (hcard : 1 ≤ Fintype.card α) {F : CNFFormula α} (hNT : ∀ C ∈ F, ¬ IsTautology C)
    (hRef : Nonempty (Refutation F)) (hS2 : 2 ≤ minRefutationSize F) :
    (minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) ≤
      2 * Real.sqrt (2 * (Fintype.card α : ℝ) * Real.log (minRefutationSize F : ℝ)) + 2 := by
  let N := Fintype.card α; let S := minRefutationSize F
  let k := maxClauseWidth F; let W := minRefutationWidth F
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hcard
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hlog_pos : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast hS2)
  let L : ℝ := Real.sqrt (2 * (N : ℝ) * Real.log (S : ℝ))
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL_sq : L ^ 2 = 2 * (N : ℝ) * Real.log (S : ℝ) := Real.sq_sqrt (by positivity)
  let b : ℕ := Nat.ceil L; let d : ℕ := Nat.floor L + 1
  have hb_ge : L ≤ (b : ℝ) := Nat.le_ceil L; have hb_lt : (b : ℝ) < L + 1 :=
    Nat.ceil_lt_add_one hL_pos.le
  have hd_gt : L < (d : ℝ) := by have := Nat.lt_floor_add_one L; push_cast [d]; linarith
  have hd_le : (d : ℝ) ≤ L + 1 := by have := Nat.floor_le hL_pos.le; push_cast [d]; linarith
  rcases exists_refutation_size_eq hRef with ⟨π₀, hπ₀_size⟩
  rcases exists_tautologyFree_refutation hNT π₀ with ⟨π, hπ_size, _, hπNT⟩
  have hW_le : W ≤ k + b + d := by
    by_cases hbN : N ≤ b
    · have hπw : π.width ≤ N := (Derivation.width_le_iff π.toDerivation).mpr fun C hC ↦ by
        rw [card_eq_card_clauseVars_of_not_isTautology (hπNT C hC)]
        exact (clauseVars C).card_le_univ
      exact (minRefutationWidth_le π).trans (by omega)
    · have hfac_nonneg : (0 : ℝ) ≤ 1 - (b : ℝ) / (2 * (N : ℝ)) := by
        have : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : b ≤ N)
        have : (b : ℝ) / (2 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hbd_gt : Real.log (S : ℝ) < (b : ℝ) * (d : ℝ) / (2 * (N : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith [hL_sq]
      have hpow_le : (1 - (b : ℝ) / (2 * (N : ℝ))) ^ d ≤
          Real.exp (-((b : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) := by
        have h1exp : 1 - (b : ℝ) / (2 * (N : ℝ)) ≤ Real.exp (-((b : ℝ) / (2 * (N : ℝ)))) := by
          linarith [Real.add_one_le_exp (-((b : ℝ) / (2 * (N : ℝ))))]
        calc _ ≤ (Real.exp (-((b : ℝ) / (2 * (N : ℝ))))) ^ d := pow_le_pow_left₀ hfac_nonneg h1exp d
          _ = Real.exp ((d : ℝ) * -((b : ℝ) / (2 * (N : ℝ)))) := (Real.exp_nat_mul _ d).symm
          _ = Real.exp (-((b : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) := by congr 1; ring
      have hfat_card_le :
          ((π.steps.toFinset.filter (fun C ↦ k + b < C.card)).card : ℝ) ≤ (S : ℝ) := by
        have h2 : π.steps.length ≤ S := by
          rw [← Derivation.size_eq_length]; exact hπ_size.trans hπ₀_size.le
        exact_mod_cast ((Finset.card_filter_le _ _).trans (List.toFinset_card_le π.steps)).trans h2
      have hfat_lt : ((π.steps.toFinset.filter (fun C ↦ k + b < C.card)).card : ℝ) *
          (1 - (b : ℝ) / (2 * (N : ℝ))) ^ d < 1 := by
        calc _ ≤ (S : ℝ) * Real.exp (-((b : ℝ) * (d : ℝ) / (2 * (N : ℝ)))) :=
              mul_le_mul hfat_card_le hpow_le (pow_nonneg hfac_nonneg d) hSpos.le
          _ < (S : ℝ) * Real.exp (-Real.log (S : ℝ)) :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hSpos
          _ = 1 := by rw [Real.exp_neg, Real.exp_log hSpos, mul_inv_cancel₀ hSpos.ne']
      rcases width_le_of_fatClauses_lt (N + d) N d k b Finset.univ F rfl Finset.card_univ hcard
          (fun _ _ _ _ ↦ Finset.mem_univ _) hNT le_rfl π hπNT hfat_lt with ⟨π', hπ'w⟩
      exact (minRefutationWidth_le π').trans hπ'w
  have : (W : ℝ) ≤ (k : ℝ) + (b : ℝ) + (d : ℝ) := by exact_mod_cast hW_le
  linarith

private theorem dag_bsw_bounds [Fintype α] [DecidableEq α]
    (hcard : 1 ≤ Fintype.card α) {F : CNFFormula α} (hNT : ∀ C ∈ F, ¬ IsTautology C)
    (π : ResolutionRefutation F) :
    Real.exp ((max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ)) 0) ^ 2 /
      (18 * (Fintype.card α : ℝ))) ≤ (π.size : ℝ) ∧
    max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ)) 0 ≤
      Real.sqrt (18 * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) ∧
    Real.exp ((max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0) ^ 2 /
      (8 * (Fintype.card α : ℝ))) ≤ (π.size : ℝ) ∧
    max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0 ≤
      Real.sqrt (8 * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) := by
  have hRef : Nonempty (Refutation F) := ⟨π⟩
  have hNpos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hcard
  have hS_le_π : (minRefutationSize F : ℝ) ≤ (π.size : ℝ) := by
    exact_mod_cast minRefutationSize_le π
  have hS1 : (1 : ℝ) ≤ (minRefutationSize F : ℝ) := by exact_mod_cast one_le_minRefutationSize hRef
  have hπ1 : (1 : ℝ) ≤ (π.size : ℝ) := hS1.trans hS_le_π
  have hlog_le := Real.log_le_log (by linarith) hS_le_π
  have hfrom_sqrt : ∀ (A c : ℝ), 0 ≤ A → 0 < c →
      A ≤ Real.sqrt (c * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) →
      Real.exp (A ^ 2 / (c * (Fintype.card α : ℝ))) ≤ (π.size : ℝ) := fun A c hA hc hsq ↦ by
    have hlog_nn : 0 ≤ Real.log (π.size : ℝ) := Real.log_nonneg hπ1
    have hAsq : A ^ 2 ≤ c * (Fintype.card α : ℝ) * Real.log (π.size : ℝ) := by
      have h1 := sq_le_sq' (by linarith [Real.sqrt_nonneg (c * (Fintype.card α : ℝ) *
        Real.log (π.size : ℝ))]) hsq
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact (Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))).trans_eq
      (Real.exp_log (by linarith))
  by_cases hW : maxClauseWidth F < minRefutationWidth F
  · rcases two_le_card_and_four_le_size_of_width_gt hcard hNT hRef hW with ⟨hN2, hS4⟩
    have hdiff := dag_width_le_two_L_add_two hcard hNT hRef (by omega)
    let L : ℝ := Real.sqrt (2 * (Fintype.card α : ℝ) * Real.log (minRefutationSize F : ℝ))
    have hlogS_ge1 : (1 : ℝ) ≤ Real.log (minRefutationSize F : ℝ) := by
      have h4 : (4 : ℝ) ≤ (minRefutationSize F : ℝ) := by exact_mod_cast hS4
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_le_log (by norm_num) h4, SimpleGraph.half_le_log_two]
    have hN2R : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hN2
    have hL_ge2 : (2 : ℝ) ≤ L := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hscale : ∀ (m : ℝ), 0 ≤ m → m * L ≤
        Real.sqrt ((2 * m ^ 2) * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) := fun m hm ↦ by
      have hmL : m * L = Real.sqrt ((2 * m ^ 2) * (Fintype.card α : ℝ) *
          Real.log (minRefutationSize F : ℝ)) := by
        calc m * L = Real.sqrt (m ^ 2) * L := by rw [Real.sqrt_sq hm]
          _ = Real.sqrt (m ^ 2 * (2 * (Fintype.card α : ℝ) *
                Real.log (minRefutationSize F : ℝ))) := (Real.sqrt_mul (sq_nonneg m) _).symm
          _ = _ := by congr 1; ring
      rw [hmL]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    have hsq18 : max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ)) 0 ≤
        Real.sqrt (18 * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) :=
      (max_le (by linarith) (by positivity) : _ ≤ 3 * L).trans
        (by convert hscale 3 (by norm_num) using 2; ring)
    have hsq8 : max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0 ≤
        Real.sqrt (8 * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) :=
      (max_le (by linarith) (by positivity) : _ ≤ 2 * L).trans
        (by convert hscale 2 (by norm_num) using 2; ring)
    exact ⟨hfrom_sqrt _ 18 (le_max_right _ _) (by norm_num) hsq18, hsq18,
      hfrom_sqrt _ 8 (le_max_right _ _) (by norm_num) hsq8, hsq8⟩
  · push Not at hW
    have hWR : (minRefutationWidth F : ℝ) ≤ (maxClauseWidth F : ℝ) := by exact_mod_cast hW
    have h0 : ∀ (A c : ℝ), A ≤ 0 → Real.exp ((max A 0) ^ 2 / (c * (Fintype.card α : ℝ))) ≤
        (π.size : ℝ) ∧ max A 0 ≤ Real.sqrt (c * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) :=
      fun A c hA ↦ by
        rw [max_eq_right hA, zero_pow two_ne_zero, zero_div, Real.exp_zero]
        exact ⟨hπ1, Real.sqrt_nonneg _⟩
    have h1 := h0 ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ)) 18 (by linarith)
    have h2 := h0 ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 8 (by linarith)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Ben-Sasson–Wigderson size–width tradeoff theorem for both tree-like and general DAG
Resolution refutations of any tautology-free CNF formula over a nonempty finite variable type. -/
theorem benSassonWigderson_sizeWidth_tradeoff [Fintype α] [DecidableEq α]
    (hcard : 1 ≤ Fintype.card α) {F : CNFFormula α}
    (hNT : ∀ C ∈ F, ¬ IsTautology C) :
    (∀ T : TreeResolutionRefutation F,
      2 ^ (minRefutationWidth F - maxClauseWidth F) ≤ T.leafCount ∧
      (minRefutationWidth F : ℝ) ≤
        (maxClauseWidth F : ℝ) + Real.log (T.leafCount : ℝ) / Real.log 2) ∧
    (∀ π : ResolutionRefutation F,
      Real.exp ((max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ)) 0) ^ 2 /
        (18 * (Fintype.card α : ℝ))) ≤ (π.size : ℝ) ∧
      max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ)) 0 ≤
        Real.sqrt (18 * (Fintype.card α : ℝ) * Real.log (π.size : ℝ)) ∧
      Real.exp ((max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0) ^ 2 /
        (8 * (Fintype.card α : ℝ))) ≤ (π.size : ℝ) ∧
      max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0 ≤
        Real.sqrt (8 * (Fintype.card α : ℝ) * Real.log (π.size : ℝ))) :=
  ⟨fun T ↦ ⟨two_pow_width_sub_le_treeLeafCount T,
      minRefutationWidth_le_maxClauseWidth_add_log_treeLeafCount T⟩,
    fun π ↦ dag_bsw_bounds hcard hNT π⟩

end SizeWidthTradeoff

/-! ### Section 3: Pigeonhole Principle and Pudlák–Buss Tree-Resolution Lower Bound -/

section PigeonholeLowerBound

/-- Pigeon clause `P_i = ⋁_{j < n} x_{i,j}` asserting pigeon `i` occupies some hole. -/
def phpPigeonClause (n : ℕ) (i : Fin (n + 1)) : Clause (Fin (n + 1) × Fin n) :=
  Finset.univ.image fun j : Fin n ↦ (⟨(i, j), true⟩ : Literal (Fin (n + 1) × Fin n))

/-- Hole clause `H_{i₁,i₂,j} = ¬x_{i₁,j} ∨ ¬x_{i₂,j}` forbidding two pigeons in hole `j`. -/
def phpHoleClause (n : ℕ) (i₁ i₂ : Fin (n + 1)) (j : Fin n) : Clause (Fin (n + 1) × Fin n) :=
  {(⟨(i₁, j), false⟩ : Literal (Fin (n + 1) × Fin n)), ⟨(i₂, j), false⟩}

/-- The propositional pigeonhole principle CNF formula `PHP_n^{n+1}`. -/
def phpFormula (n : ℕ) : CNFFormula (Fin (n + 1) × Fin n) :=
  (Finset.univ.image (phpPigeonClause n)) ∪
    ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2).biUnion
      fun p ↦ Finset.univ.image fun j : Fin n ↦ phpHoleClause n p.1 p.2 j)

/-- Membership characterization for `phpPigeonClause`. -/
@[simp] theorem mem_phpPigeonClause {n : ℕ} {i : Fin (n + 1)}
    {l : Literal (Fin (n + 1) × Fin n)} :
    l ∈ phpPigeonClause n i ↔ ∃ j : Fin n, (⟨(i, j), true⟩ : Literal _) = l := by
  simp [phpPigeonClause]

/-- Membership characterization for `phpHoleClause`. -/
@[simp] theorem mem_phpHoleClause {n : ℕ} {i₁ i₂ : Fin (n + 1)} {j : Fin n}
    {l : Literal (Fin (n + 1) × Fin n)} :
    l ∈ phpHoleClause n i₁ i₂ j ↔ l = ⟨(i₁, j), false⟩ ∨ l = ⟨(i₂, j), false⟩ := by
  simp [phpHoleClause]

/-- Membership characterization for `phpFormula`. -/
@[simp] theorem mem_phpFormula {n : ℕ} {C : Clause (Fin (n + 1) × Fin n)} :
    C ∈ phpFormula n ↔
      (∃ i : Fin (n + 1), phpPigeonClause n i = C) ∨
        ∃ i₁ i₂ : Fin (n + 1), i₁ ≠ i₂ ∧ ∃ j : Fin n, phpHoleClause n i₁ i₂ j = C := by
  simp only [phpFormula, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_filter, Prod.exists]

/-- Every clause of `phpFormula n` is non-tautological. -/
theorem phpFormula_not_isTautology (n : ℕ) : ∀ C ∈ phpFormula n, ¬ IsTautology C := by
  intro C hC hT; rcases (isTautology_iff C).mp hT with ⟨_, ht, hf⟩
  rcases mem_phpFormula.mp hC with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · rcases mem_phpPigeonClause.mp hf with ⟨_, h⟩
    exact absurd (congrArg Literal.polarity h) (by simp)
  · rcases mem_phpHoleClause.mp ht with h | h <;>
      exact absurd (congrArg Literal.polarity h) (by simp)

/-- The pigeonhole principle formula `phpFormula n` is unsatisfiable for every `n : ℕ`. -/
theorem phpFormula_unsat (n : ℕ) : ¬ IsSatisfiable (phpFormula n) := by
  intro hsat; rcases (isSatisfiable_iff _).mp hsat with ⟨σ, hσ⟩
  have hsatF := (satisfies_iff _ _).mp hσ
  have hex : ∀ i : Fin (n + 1), ∃ j : Fin n, σ (i, j) = true := fun i ↦ by
    rcases (evalClause_eq_true_iff _ _).mp
      (hsatF _ (mem_phpFormula.mpr (Or.inl ⟨i, rfl⟩))) with ⟨l, hl, hval⟩
    rcases mem_phpPigeonClause.mp hl with ⟨j, rfl⟩; exact ⟨j, by simpa using hval⟩
  choose f hf using hex
  rcases Fintype.exists_ne_map_eq_of_card_lt f
      (by simp : Fintype.card (Fin n) < Fintype.card (Fin (n + 1))) with ⟨i₁, i₂, hne, heq⟩
  rcases (evalClause_eq_true_iff _ _).mp
      (hsatF _ (mem_phpFormula.mpr (Or.inr ⟨i₁, i₂, hne, f i₁, rfl⟩))) with ⟨l, hl, hval⟩
  rcases mem_phpHoleClause.mp hl with rfl | rfl
  · simp [hf i₁] at hval
  · simp [heq, hf i₂] at hval

private def FalsifiesClause {α : Type u} (ρ : α → Option Bool) (C : Clause α) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.polarity)

private def IsPartialMatchingAssign (n : ℕ) (ρ : Fin (n + 1) × Fin n → Option Bool) : Prop :=
  (∀ i j₁ j₂, ρ (i, j₁) = some true → ρ (i, j₂) = some true → j₁ = j₂) ∧
    (∀ i₁ i₂ j, ρ (i₁, j) = some true → ρ (i₂, j) = some true → i₁ = i₂)

private def matchedHoles (n : ℕ) (ρ : Fin (n + 1) × Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ ∃ i : Fin (n + 1), ρ (i, j) = some true

private def blockedUnmatchedHoles (n : ℕ) (ρ : Fin (n + 1) × Fin n → Option Bool)
    (i : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦
    ρ (i, j) = some false ∧ ∀ i' : Fin (n + 1), ρ (i', j) ≠ some true

private def DelayerInv (n : ℕ) (ρ : Fin (n + 1) × Fin n → Option Bool) (pts : ℕ) : Prop :=
  IsPartialMatchingAssign n ρ ∧
    ∀ i : Fin (n + 1), (∀ j : Fin n, ρ (i, j) ≠ some true) →
      (matchedHoles n ρ).card + (blockedUnmatchedHoles n ρ i).card ≤ pts

private theorem delayer_update_false {n : ℕ} {ρ : Fin (n + 1) × Fin n → Option Bool}
    {pts δ : ℕ} (hinv : DelayerInv n ρ pts) {i₀ : Fin (n + 1)} {j₀ : Fin n}
    (hnone : ρ (i₀, j₀) = none) (hδ : δ = 1 ∨ (∃ j₁ : Fin n, ρ (i₀, j₁) = some true) ∨
      (∃ i₁ : Fin (n + 1), ρ (i₁, j₀) = some true)) :
    DelayerInv n (Function.update ρ (i₀, j₀) (some false)) (pts + δ) := by
  have htf : ∀ p, Function.update ρ (i₀, j₀) (some false) p = some true ↔ ρ p = some true :=
    fun p ↦ if hp : p = (i₀, j₀) then by subst hp; simp [hnone]
      else by simp [Function.update_of_ne hp]
  have hmh_eq : matchedHoles n (Function.update ρ (i₀, j₀) (some false)) = matchedHoles n ρ := by
    ext j; simp [matchedHoles, htf]
  refine ⟨⟨fun i j₁ j₂ h₁ h₂ ↦ hinv.1.1 i j₁ j₂ ((htf _).mp h₁) ((htf _).mp h₂),
      fun i₁ i₂ j h₁ h₂ ↦ hinv.1.2 i₁ i₂ j ((htf _).mp h₁) ((htf _).mp h₂)⟩, fun i hi ↦ ?_⟩
  have hi_orig : ∀ j, ρ (i, j) ≠ some true := fun j h ↦ hi j ((htf _).mpr h)
  have hinv_i := hinv.2 i hi_orig; rw [hmh_eq]
  rcases hδ with rfl | hmatched
  · have hsub : blockedUnmatchedHoles n (Function.update ρ (i₀, j₀) (some false)) i ⊆
        insert j₀ (blockedUnmatchedHoles n ρ i) := fun j hj ↦ by
      simp only [blockedUnmatchedHoles, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      by_cases hjj : j = j₀
      · exact Finset.mem_insert.mpr (Or.inl hjj)
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          fun i' h ↦ hj.2 i' ((htf _).mpr h)⟩)
        have h1 := hj.1; rwa [Function.update_of_ne (fun h ↦ hjj (congrArg Prod.snd h))] at h1
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); omega
  · have hsub : blockedUnmatchedHoles n (Function.update ρ (i₀, j₀) (some false)) i ⊆
        blockedUnmatchedHoles n ρ i := fun j hj ↦ by
      simp only [blockedUnmatchedHoles, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hu' : ∀ i', ρ (i', j) ≠ some true := fun i' h ↦ hj.2 i' ((htf _).mpr h)
      refine ⟨?_, hu'⟩
      by_cases hij : (i, j) = (i₀, j₀)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        rcases hmatched with ⟨j₁, hj₁⟩ | ⟨i₁, hi₁⟩
        · exact absurd hj₁ (hi_orig j₁)
        · exact absurd hi₁ (hu' i₁)
      · have h1 := hj.1; rwa [Function.update_of_ne hij] at h1
    have := Finset.card_le_card hsub; omega

private theorem delayer_update_true_succ {n : ℕ} {ρ : Fin (n + 1) × Fin n → Option Bool}
    {pts : ℕ} (hinv : DelayerInv n ρ pts) {i₀ : Fin (n + 1)} {j₀ : Fin n}
    (hi₀ : ∀ j : Fin n, ρ (i₀, j) ≠ some true)
    (hj₀ : ∀ i : Fin (n + 1), ρ (i, j₀) ≠ some true) :
    DelayerInv n (Function.update ρ (i₀, j₀) (some true)) (pts + 1) := by
  have hmatch' : IsPartialMatchingAssign n (Function.update ρ (i₀, j₀) (some true)) := by
    refine ⟨fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
    · by_cases hp₁ : (i, j₁) = (i₀, j₀) <;> by_cases hp₂ : (i, j₂) = (i₀, j₀)
      · exact (congrArg Prod.snd hp₁).trans (congrArg Prod.snd hp₂).symm
      · rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩; rw [Function.update_of_ne hp₂] at h₂
        exact absurd h₂ (hi₀ j₂)
      · rcases Prod.mk.inj hp₂ with ⟨rfl, rfl⟩; rw [Function.update_of_ne hp₁] at h₁
        exact absurd h₁ (hi₀ j₁)
      · rw [Function.update_of_ne hp₁] at h₁; rw [Function.update_of_ne hp₂] at h₂
        exact hinv.1.1 i j₁ j₂ h₁ h₂
    · by_cases hp₁ : (i₁, j) = (i₀, j₀) <;> by_cases hp₂ : (i₂, j) = (i₀, j₀)
      · exact (congrArg Prod.fst hp₁).trans (congrArg Prod.fst hp₂).symm
      · rcases Prod.mk.inj hp₁ with ⟨rfl, rfl⟩; rw [Function.update_of_ne hp₂] at h₂
        exact absurd h₂ (hj₀ i₂)
      · rcases Prod.mk.inj hp₂ with ⟨rfl, rfl⟩; rw [Function.update_of_ne hp₁] at h₁
        exact absurd h₁ (hj₀ i₁)
      · rw [Function.update_of_ne hp₁] at h₁; rw [Function.update_of_ne hp₂] at h₂
        exact hinv.1.2 i₁ i₂ j h₁ h₂
  have hmh_sub : matchedHoles n (Function.update ρ (i₀, j₀) (some true)) ⊆
      insert j₀ (matchedHoles n ρ) := fun j hj ↦ by
    rcases (Finset.mem_filter.mp hj).2 with ⟨i, hi⟩
    by_cases hij : (i, j) = (i₀, j₀)
    · exact Finset.mem_insert.mpr (Or.inl (congrArg Prod.snd hij))
    · rw [Function.update_of_ne hij] at hi
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)
  have hmh_card := (Finset.card_le_card hmh_sub).trans (Finset.card_insert_le _ _)
  refine ⟨hmatch', fun i hi ↦ ?_⟩
  have hii₀ : i ≠ i₀ := fun heq ↦ hi j₀ (by subst heq; simp)
  have hi_orig : ∀ j, ρ (i, j) ≠ some true := fun j h ↦ by
    have hne : (i, j) ≠ (i₀, j₀) := fun heq ↦ hii₀ (congrArg Prod.fst heq)
    exact hi j (by simpa [Function.update_of_ne hne] using h)
  have hbu_sub : blockedUnmatchedHoles n (Function.update ρ (i₀, j₀) (some true)) i ⊆
      blockedUnmatchedHoles n ρ i := fun j hj ↦ by
    simp only [blockedUnmatchedHoles, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hne : (i, j) ≠ (i₀, j₀) := fun heq ↦ hii₀ (congrArg Prod.fst heq)
    have h1 := hj.1; rw [Function.update_of_ne hne] at h1
    refine ⟨h1, fun i' hi' ↦ ?_⟩
    by_cases hij' : (i', j) = (i₀, j₀)
    · rcases Prod.mk.inj hij' with ⟨rfl, rfl⟩; exact hi₀ j hi'
    · exact hj.2 i' (by simpa [Function.update_of_ne hij'] using hi')
  have hbu_card := Finset.card_le_card hbu_sub; have := hinv.2 i hi_orig; omega

private theorem falsifies_parent_of_resolvent {α : Type u} [DecidableEq α] {C₁ C₂ : Clause α}
    {v : α} {ρ ρ' : α → Option Bool} (hfals : FalsifiesClause ρ (resolvent C₁ C₂ v))
    (hagree : ∀ p, p ≠ v → ρ' p = ρ p) (b : Bool)
    (hρ' : ρ' v = some b) (hρ : ρ v = none ∨ ρ v = some b) :
    FalsifiesClause ρ' (if b then C₂ else C₁) := fun l hl ↦ by
  by_cases hlv : l.var = v
  · rcases l with ⟨p, pol⟩; dsimp only at hlv; subst hlv
    cases b <;> cases pol <;> simp_all only [Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true]
    · have hc := hfals ⟨p, false⟩ (mem_resolvent_left (by simp) hl)
      simp only [Bool.not_false] at hc; rcases hρ with h | h <;> rw [h] at hc <;> cases hc
    · have hc := hfals ⟨p, true⟩ (mem_resolvent_right (by simp) hl)
      simp only [Bool.not_true] at hc; rcases hρ with h | h <;> rw [h] at hc <;> cases hc
  · rw [hagree l.var hlv]; cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hl
      exact hfals l (mem_resolvent_left (fun h ↦ hlv (congrArg Literal.var h)) hl)
    | true =>
      simp only [↓reduceIte] at hl
      exact hfals l (mem_resolvent_right (fun h ↦ hlv (congrArg Literal.var h)) hl)

private theorem prover_delayer_php_lowerBound {n : ℕ} {C : Clause (Fin (n + 1) × Fin n)}
    (t : TreeResolutionDerivation (phpFormula n) C) :
    ∀ (ρ : Fin (n + 1) × Fin n → Option Bool) (pts : ℕ),
      FalsifiesClause ρ C → DelayerInv n ρ pts → 2 ^ (n - pts) ≤ t.leafCount := by
  induction t with
  | axiom_clause hC =>
    intro ρ pts hfals hinv
    rcases mem_phpFormula.mp hC with ⟨i, rfl⟩ | ⟨i₁, i₂, hne, j, rfl⟩
    · have hfa : ∀ j : Fin n, ρ (i, j) = some false := fun j ↦ by
        simpa using hfals ⟨(i, j), true⟩ (mem_phpPigeonClause.mpr ⟨j, rfl⟩)
      have hunm : ∀ j : Fin n, ρ (i, j) ≠ some true := fun j h ↦ by rw [hfa j] at h; cases h
      have hdisj : Disjoint (matchedHoles n ρ) (blockedUnmatchedHoles n ρ i) :=
        Finset.disjoint_left.mpr fun j hjm hjb ↦ by
          rcases (Finset.mem_filter.mp hjm).2 with ⟨i', hi'⟩
          exact (Finset.mem_filter.mp hjb).2.2 i' hi'
      have hunion : matchedHoles n ρ ∪ blockedUnmatchedHoles n ρ i = Finset.univ := by
        ext j; simp only [Finset.mem_union, matchedHoles, blockedUnmatchedHoles, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases hm : ∃ i', ρ (i', j) = some true; · exact Or.inl hm
        · push Not at hm; exact Or.inr ⟨hfa j, hm⟩
      have hcard_n : (matchedHoles n ρ).card + (blockedUnmatchedHoles n ρ i).card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hle_pts : n ≤ pts := hcard_n ▸ hinv.2 i hunm; rw [show n - pts = 0 by omega]; simp
    · exact absurd (hinv.1.2 i₁ i₂ j
        (by simpa using hfals ⟨(i₁, j), false⟩ (mem_phpHoleClause.mpr (Or.inl rfl)))
        (by simpa using hfals ⟨(i₂, j), false⟩ (mem_phpHoleClause.mpr (Or.inr rfl)))) hne
  | @resolve C₁ C₂ v h₁ h₂ t₁ t₂ ih₁ ih₂ =>
    intro ρ pts hfals hinv; rcases v with ⟨i₀, j₀⟩
    cases hval : ρ (i₀, j₀) with
    | some b =>
      cases b with
      | false =>
        have h1 := ih₁ ρ pts (by simpa using
          falsifies_parent_of_resolvent hfals (fun _ _ ↦ rfl) false hval (Or.inr hval)) hinv
        simp only [TreeResolutionDerivation.leafCount_resolve]; omega
      | true =>
        have h2 := ih₂ ρ pts (by simpa using
          falsifies_parent_of_resolvent hfals (fun _ _ ↦ rfl) true hval (Or.inr hval)) hinv
        simp only [TreeResolutionDerivation.leafCount_resolve]; omega
    | none =>
      let ρf := Function.update ρ (i₀, j₀) (some false)
      have hff : FalsifiesClause ρf C₁ := by
        simpa using falsifies_parent_of_resolvent hfals
          (fun p hp ↦ Function.update_of_ne hp _ _) false (by simp [ρf]) (Or.inl hval)
      by_cases hmatched : (∃ j₁ : Fin n, ρ (i₀, j₁) = some true) ∨
          (∃ i₁ : Fin (n + 1), ρ (i₁, j₀) = some true)
      · have hinv' : DelayerInv n ρf pts := by
          simpa using delayer_update_false (δ := 0) hinv hval (Or.inr hmatched)
        have h1 := ih₁ ρf pts hff hinv'
        simp only [TreeResolutionDerivation.leafCount_resolve]; omega
      · push Not at hmatched; let ρt := Function.update ρ (i₀, j₀) (some true)
        have hft : FalsifiesClause ρt C₂ := by
          simpa using falsifies_parent_of_resolvent hfals
            (fun p hp ↦ Function.update_of_ne hp _ _) true (by simp [ρt]) (Or.inl hval)
        have h1 := ih₁ ρf (pts + 1) hff (delayer_update_false (δ := 1) hinv hval (Or.inl rfl))
        have h2 := ih₂ ρt (pts + 1) hft (delayer_update_true_succ hinv hmatched.1 hmatched.2)
        have hpow : 2 ^ (n - pts) ≤ 2 ^ (n - (pts + 1)) + 2 ^ (n - (pts + 1)) := by
          by_cases hle : n ≤ pts
          · rw [Nat.sub_eq_zero_of_le hle, Nat.sub_eq_zero_of_le (by omega)]; omega
          · rw [show n - pts = (n - (pts + 1)) + 1 by omega, pow_succ']; omega
        simp only [TreeResolutionDerivation.leafCount_resolve]; omega

/-- Exponential tree-like Resolution size lower bound for the pigeonhole principle
`PHP_n^{n+1}`: `phpFormula n` is unsatisfiable, admits a tree-like Resolution refutation, and
every tree-like refutation has at least `2 ^ n` leaves and at least `2 ^ (n + 1) - 1` nodes. -/
theorem treeResolution_pigeonhole_expSizeLowerBound (n : ℕ) :
    ¬ IsSatisfiable (phpFormula n) ∧
      Nonempty (TreeResolutionRefutation (phpFormula n)) ∧
      ∀ T : TreeResolutionRefutation (phpFormula n),
        2 ^ n ≤ T.leafCount ∧ 2 ^ (n + 1) - 1 ≤ T.nodeCount := by
  have hunsat := phpFormula_unsat n
  refine ⟨hunsat, (resolution_sound_and_refutationComplete (phpFormula n)).2.mpr hunsat, fun T ↦ ?_⟩
  have hinv0 : DelayerInv n (fun _ ↦ none) 0 := by
    refine ⟨⟨fun _ _ _ h _ ↦ (by cases h), fun _ _ _ h _ ↦ (by cases h)⟩, fun i _ ↦ ?_⟩
    have hm : matchedHoles n (fun _ ↦ none) = ∅ := by ext j; simp [matchedHoles]
    have hb : blockedUnmatchedHoles n (fun _ ↦ none) i = ∅ := by ext j; simp [blockedUnmatchedHoles]
    simp [hm, hb]
  have hlc : 2 ^ n ≤ T.leafCount := by
    simpa using prover_delayer_php_lowerBound T (fun _ ↦ none) 0 (fun _ hl ↦ by simp at hl) hinv0
  exact ⟨hlc, by rw [T.nodeCount_eq_two_mul_leafCount_sub_one, pow_succ']; omega⟩

end PigeonholeLowerBound

/-! ### Section 4: Tseitin Mod-2 Parity Formulas over Edge Expanders -/

section TseitinExpander

variable {V : Type*} [Fintype V]

/-- Total charge of `χ : V → Bool` is odd. -/
def tseitinTotalChargeOdd (χ : V → Bool) : Prop :=
  (Finset.univ.filter fun v : V ↦ χ v = true).card % 2 = 1

/-- Definitional unfolding of `tseitinTotalChargeOdd`. -/
@[simp] theorem tseitinTotalChargeOdd_iff (χ : V → Bool) :
    tseitinTotalChargeOdd χ ↔ (Finset.univ.filter fun v : V ↦ χ v = true).card % 2 = 1 := Iff.rfl

variable [DecidableEq V]

/-- Edge variable type for Tseitin formulas on a finite graph `G`. -/
abbrev tseitinEdgeVar (G : SimpleGraph V) [DecidableRel G.Adj] :=
  { e : Sym2 V // e ∈ G.edgeFinset }

/-- Finite set of edge variables incident to a vertex `v` in `G`. -/
def incidentEdgeVars (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    Finset (tseitinEdgeVar G) := Finset.univ.filter fun e ↦ v ∈ e.1

/-- Membership characterization for `incidentEdgeVars`. -/
@[simp] theorem mem_incidentEdgeVars {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {e : tseitinEdgeVar G} : e ∈ incidentEdgeVars G v ↔ v ∈ e.1 := by
  simp [incidentEdgeVars]

/-- The number of incident edge variables at `v` equals `G.degree v`. -/
theorem card_incidentEdgeVars_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (incidentEdgeVars G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro e he
    exact SimpleGraph.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp e.2, mem_incidentEdgeVars.mp he⟩
  · intro e he; rw [SimpleGraph.mem_incidenceFinset] at he
    exact ⟨⟨e, G.mem_edgeFinset.mpr he.1⟩, mem_incidentEdgeVars.mpr he.2, rfl⟩

/-- Mod-2 parity of the `true`-assigned edges incident to `v` under `σ`. -/
def tseitinVertexParity (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : tseitinEdgeVar G → Bool) (v : V) : Bool :=
  (((incidentEdgeVars G v).filter fun e ↦ σ e = true).card % 2 == 1)

/-- Definitional unfolding of `tseitinVertexParity`. -/
theorem tseitinVertexParity_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : tseitinEdgeVar G → Bool) (v : V) :
    tseitinVertexParity G σ v =
      (((incidentEdgeVars G v).filter fun e ↦ σ e = true).card % 2 == 1) := by rfl

/-- Clause forbidding the exact local truth-set `A ⊆ incidentEdgeVars G v` at vertex `v`. -/
def tseitinForbidClause (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (A : Finset (tseitinEdgeVar G)) : Clause (tseitinEdgeVar G) :=
  (incidentEdgeVars G v).image fun e ↦ (⟨e, decide (e ∉ A)⟩ : Literal (tseitinEdgeVar G))

/-- Tseitin parity clauses enforcing `tseitinVertexParity G σ v = χ v` at vertex `v`. -/
def tseitinVertexClauses (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool) (v : V) :
    CNFFormula (tseitinEdgeVar G) :=
  ((incidentEdgeVars G v).powerset.filter fun A ↦ (A.card % 2 == 1) ≠ χ v).image
    (tseitinForbidClause G v)

/-- Tseitin CNF subformula restricted to a vertex subset `S : Finset V`. -/
def tseitinSubCNF (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool) (S : Finset V) :
    CNFFormula (tseitinEdgeVar G) := S.biUnion (tseitinVertexClauses G χ)

/-- Full Tseitin CNF formula `Tseitin(G, χ)` over all vertices of `G`. -/
def tseitinCNF (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool) :
    CNFFormula (tseitinEdgeVar G) := tseitinSubCNF G χ Finset.univ

private theorem evalClause_tseitinForbidClause_eq_false_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) {A : Finset (tseitinEdgeVar G)}
    (hA : A ⊆ incidentEdgeVars G v) (σ : tseitinEdgeVar G → Bool) :
    evalClause (tseitinForbidClause G v A) σ = false ↔
      ((incidentEdgeVars G v).filter fun e ↦ σ e = true) = A := by
  rw [evalClause_eq_false_iff]
  simp only [tseitinForbidClause, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Literal.eval_eq_false_iff]
  constructor
  · intro h; ext e; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨he, hσ⟩; by_contra hne; have := h e he; simp [hne, hσ] at this
    · intro heA; have hne := h e (hA heA)
      simp only [heA, not_true_eq_false, decide_false] at hne
      exact ⟨hA heA, Bool.eq_true_of_not_eq_false hne⟩
  · rintro rfl e he; cases hσ : σ e <;> simp [he, hσ]

/-- Satisfaction of `tseitinVertexClauses G χ v` is equivalent to the mod-2 parity equation
`tseitinVertexParity G σ v = χ v`. -/
theorem satisfies_tseitinVertexClauses_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → Bool) (v : V) (σ : tseitinEdgeVar G → Bool) :
    Satisfies (tseitinVertexClauses G χ v) σ ↔ tseitinVertexParity G σ v = χ v := by
  rw [satisfies_iff]; constructor
  · intro h; by_contra hne
    let A := (incidentEdgeVars G v).filter fun e ↦ σ e = true
    have hsat := h _ (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hne⟩, rfl⟩)
    rw [(evalClause_tseitinForbidClause_eq_false_iff G v (Finset.filter_subset _ _) σ).mpr rfl]
      at hsat; cases hsat
  · intro hpar C hC; rcases Finset.mem_image.mp hC with ⟨A, hAf, rfl⟩
    rcases Finset.mem_filter.mp hAf with ⟨hAp, hne⟩; by_contra hnt
    have hEq := (evalClause_tseitinForbidClause_eq_false_iff G v (Finset.mem_powerset.mp hAp) σ).mp
      (Bool.eq_false_iff.mpr hnt)
    rw [← hEq] at hne; exact hne hpar

/-- Satisfaction of `tseitinSubCNF G χ S` holds iff every `v ∈ S` satisfies its parity
constraint. -/
theorem satisfies_tseitinSubCNF_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → Bool) (S : Finset V) (σ : tseitinEdgeVar G → Bool) :
    Satisfies (tseitinSubCNF G χ S) σ ↔ ∀ v ∈ S, tseitinVertexParity G σ v = χ v := by
  rw [satisfies_iff]; simp only [tseitinSubCNF, Finset.mem_biUnion]; constructor
  · intro h v hv
    exact (satisfies_tseitinVertexClauses_iff G χ v σ).mp
      ((satisfies_iff _ _).mpr fun C hC ↦ h C ⟨v, hv, hC⟩)
  · rintro h C ⟨v, hv, hC⟩
    exact (satisfies_iff _ _).mp ((satisfies_tseitinVertexClauses_iff G χ v σ).mpr (h v hv)) C hC

/-- Satisfaction of `tseitinCNF G χ` holds iff every vertex satisfies its mod-2 parity
constraint. -/
theorem satisfies_tseitinCNF_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → Bool) (σ : tseitinEdgeVar G → Bool) :
    Satisfies (tseitinCNF G χ) σ ↔ ∀ v : V, tseitinVertexParity G σ v = χ v := by
  rw [tseitinCNF, satisfies_tseitinSubCNF_iff]; simp

/-- Every clause of `tseitinCNF G χ` is non-tautological. -/
theorem tseitinCNF_not_isTautology (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool) :
    ∀ C ∈ tseitinCNF G χ, ¬ IsTautology C := by
  intro C hC hT; rcases (isTautology_iff C).mp hT with ⟨_, ht, hf⟩
  simp only [tseitinCNF, tseitinSubCNF, tseitinVertexClauses, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hC
  rcases hC with ⟨v, A, _, rfl⟩; simp only [tseitinForbidClause, Finset.mem_image] at ht hf
  rcases ht with ⟨e₁, _, he₁⟩; rcases hf with ⟨e₂, _, he₂⟩
  have heq : e₁ = e₂ := (congrArg Literal.var he₁).trans (congrArg Literal.var he₂).symm; subst heq
  have hp1 : decide (e₁ ∉ A) = true := congrArg Literal.polarity he₁
  have hp2 : decide (e₁ ∉ A) = false := congrArg Literal.polarity he₂
  rw [hp1] at hp2; cases hp2

/-- Maximum clause width of `tseitinCNF G χ` is bounded above by `G.maxDegree`. -/
theorem maxClauseWidth_tseitinCNF_le (G : SimpleGraph V) [DecidableRel G.Adj] (χ : V → Bool) :
    maxClauseWidth (tseitinCNF G χ) ≤ G.maxDegree := by
  refine maxClauseWidth_le_iff.mpr fun C hC ↦ ?_
  simp only [tseitinCNF, tseitinSubCNF, tseitinVertexClauses, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image] at hC
  rcases hC with ⟨v, _, _, rfl⟩
  exact Finset.card_image_le.trans
    ((card_incidentEdgeVars_eq_degree G v).le.trans (G.degree_le_maxDegree v))

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem boolToZMod2_eq_iff (b₁ b₂ : Bool) :
    boolToZMod2 b₁ = boolToZMod2 b₂ ↔ b₁ = b₂ := by cases b₁ <;> cases b₂ <;> decide

private theorem boolToZMod2_not (b : Bool) :
    boolToZMod2 (!b) = boolToZMod2 b + 1 := by cases b <;> decide

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

private theorem boolToZMod2_add_one_eq_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    boolToZMod2 b₁ + 1 = boolToZMod2 b₂ := by cases b₁ <;> cases b₂ <;> simp at h <;> decide

private theorem boolToZMod2_card_mod_two {ι : Type*} (s : Finset ι) (f : ι → Bool) :
    boolToZMod2 ((s.filter fun x ↦ f x = true).card % 2 == 1) = ∑ x ∈ s, boolToZMod2 (f x) := by
  have hsum : (∑ x ∈ s, boolToZMod2 (f x)) = ((s.filter fun x ↦ f x = true).card : ZMod 2) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by cases f x <;> simp [boolToZMod2]
  rw [hsum, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (s.filter fun x ↦ f x = true).card with h | h <;>
    simp [h, boolToZMod2]

private theorem zmod2_parity_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : tseitinEdgeVar G → Bool) (v : V) :
    boolToZMod2 (tseitinVertexParity G σ v) =
      ∑ e ∈ incidentEdgeVars G v, boolToZMod2 (σ e) := boolToZMod2_card_mod_two _ σ

private theorem sum_zmod2_parity_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : tseitinEdgeVar G → Bool) : (∑ v : V, boolToZMod2 (tseitinVertexParity G σ v)) = 0 := by
  simp_rw [zmod2_parity_eq, incidentEdgeVars, Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
  induction e using Sym2.ind with
  | _ u w =>
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v; simp [Sym2.mem_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair (G.ne_of_adj (G.mem_edgeFinset.mp he))]
    exact zmod2_add_self _

/-- Every odd-charge Tseitin formula `tseitinCNF G χ` is unsatisfiable. -/
theorem tseitinCNF_unsat_of_odd_charge (G : SimpleGraph V) [DecidableRel G.Adj]
    {χ : V → Bool} (hodd : tseitinTotalChargeOdd χ) : ¬ IsSatisfiable (tseitinCNF G χ) := by
  intro hsat; rcases (isSatisfiable_iff _).mp hsat with ⟨σ, hσ⟩
  have hpar := (satisfies_tseitinCNF_iff G χ σ).mp hσ
  have h0 : (∑ v : V, boolToZMod2 (χ v)) = 0 :=
    (Finset.sum_congr rfl fun v _ ↦ by rw [hpar v]).trans (sum_zmod2_parity_eq_zero G σ)
  have h1 : (∑ v : V, boolToZMod2 (χ v)) = 1 := by
    rw [← boolToZMod2_card_mod_two Finset.univ χ]
    simp [(tseitinTotalChargeOdd_iff χ).mp hodd, boolToZMod2]
  rw [h0] at h1; exact zero_ne_one h1

private theorem flip_single_edge_parity (G : SimpleGraph V) [DecidableRel G.Adj]
    (σ : tseitinEdgeVar G → Bool) {u w : V} (hadj : G.Adj u w) (v : V) :
    let e₀ : tseitinEdgeVar G := ⟨s(u, w), G.mem_edgeFinset.mpr hadj⟩
    boolToZMod2 (tseitinVertexParity G (Function.update σ e₀ (!σ e₀)) v) =
      boolToZMod2 (tseitinVertexParity G σ v) +
        (if v = u then (1 : ZMod 2) else 0) + (if v = w then 1 else 0) := by
  intro e₀; simp_rw [zmod2_parity_eq]
  by_cases hv : v ∈ s(u, w)
  · have he₀_mem : e₀ ∈ incidentEdgeVars G v := mem_incidentEdgeVars.mpr hv
    rw [← Finset.add_sum_erase _ _ he₀_mem, ← Finset.add_sum_erase _ _ he₀_mem,
      Finset.sum_congr rfl fun e he ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp he).1],
      Function.update_self, boolToZMod2_not]
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · simp only [↓reduceIte, hadj.ne, add_zero]; ring
    · simp only [↓reduceIte, hadj.ne.symm, add_zero]; ring
  · rw [Finset.sum_congr rfl fun e he ↦ by
      rw [Function.update_of_ne (fun heq ↦ hv (mem_incidentEdgeVars.mp (heq ▸ he)))]]
    have hvu : v ≠ u := fun h ↦ hv (by subst h; simp)
    have hvw : v ≠ w := fun h ↦ hv (by subst h; simp)
    simp [hvu, hvw]

private theorem exists_walk_flip (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (p : G.Walk u w) (σ : tseitinEdgeVar G → Bool) :
    ∃ σ' : tseitinEdgeVar G → Bool, ∀ v : V,
      boolToZMod2 (tseitinVertexParity G σ' v) = boolToZMod2 (tseitinVertexParity G σ v) +
        (if v = u then (1 : ZMod 2) else 0) + (if v = w then 1 else 0) := by
  induction p with
  | nil => exact ⟨σ, fun v ↦ by rw [add_assoc, zmod2_add_self, add_zero]⟩
  | @cons a b c hadj _ ih =>
    rcases ih with ⟨σ₁, hσ₁⟩; let e₀ : tseitinEdgeVar G := ⟨s(a, b), G.mem_edgeFinset.mpr hadj⟩
    refine ⟨Function.update σ₁ e₀ (!σ₁ e₀), fun v ↦ ?_⟩
    rw [flip_single_edge_parity G σ₁ hadj v, hσ₁ v]
    have hc : (if v = b then (1 : ZMod 2) else 0) + (if v = b then 1 else 0) = 0 := zmod2_add_self _
    linear_combination hc

/-- On a connected graph `G`, every proper subset `S ⊂ Finset.univ` of Tseitin vertex constraints
is satisfiable. -/
theorem isSatisfiable_tseitinSubCNF_of_ssubset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (χ : V → Bool) {S : Finset V} (hS : S ≠ Finset.univ) :
    IsSatisfiable (tseitinSubCNF G χ S) := by
  have hcomp : ∃ v₀ : V, v₀ ∉ S := by
    by_contra hall; push Not at hall; exact hS (Finset.eq_univ_iff_forall.mpr hall)
  rcases hcomp with ⟨v₀, hv₀⟩
  suffices h : ∀ T : Finset V, v₀ ∉ T →
      ∃ σ : tseitinEdgeVar G → Bool, ∀ v ∈ T, tseitinVertexParity G σ v = χ v by
    rcases h S hv₀ with ⟨σ, hσ⟩
    exact (isSatisfiable_iff _).mpr ⟨σ, (satisfies_tseitinSubCNF_iff G χ S σ).mpr hσ⟩
  intro T; induction T using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ ↦ false, fun _ h ↦ by simp at h⟩
  | @insert u T' hu ih =>
    intro hv₀'; have hv₀_T' : v₀ ∉ T' := fun hm ↦ hv₀' (Finset.mem_insert_of_mem hm)
    have huv₀ : u ≠ v₀ := fun heq ↦ hv₀' (heq ▸ Finset.mem_insert_self u T')
    rcases ih hv₀_T' with ⟨σ, hσ⟩
    by_cases hpar : tseitinVertexParity G σ u = χ u
    · exact ⟨σ, fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact hpar
        · exact hσ v hv'⟩
    · rcases hconn u v₀ with ⟨p⟩; rcases exists_walk_flip G p σ with ⟨σ', hσ'⟩
      refine ⟨σ', fun v hv ↦ ?_⟩
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · rw [← boolToZMod2_eq_iff, hσ' v]; simp only [↓reduceIte, huv₀, add_zero]
        exact boolToZMod2_add_one_eq_of_ne hpar
      · have hvu : v ≠ u := fun heq ↦ hu (heq ▸ hv')
        have hvv₀ : v ≠ v₀ := fun heq ↦ hv₀_T' (heq ▸ hv')
        rw [← boolToZMod2_eq_iff, hσ' v]; simp only [hvu, hvv₀, ↓reduceIte, add_zero]
        exact congrArg boolToZMod2 (hσ v hv')

private theorem edgeBoundary_mem_clauseVars_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {χ : V → Bool} {S : Finset V} {C : Clause (tseitinEdgeVar G)}
    (hEnt : EntailsClause (tseitinSubCNF G χ S) C)
    (hMin : ∀ v ∈ S, ¬ EntailsClause (tseitinSubCNF G χ (S.erase v)) C)
    {a b : V} (hadj : G.Adj a b) (haS : a ∈ S) (hbS : b ∉ S) :
    (⟨s(a, b), G.mem_edgeFinset.mpr hadj⟩ : tseitinEdgeVar G) ∈ clauseVars C := by
  by_contra hnot; have hnotEnt := hMin a haS
  simp only [entailsClause_iff, not_forall, Bool.not_eq_true] at hnotEnt
  rcases hnotEnt with ⟨σ, hσ, hCfalse⟩
  have hpar_er := (satisfies_tseitinSubCNF_iff G χ (S.erase a) σ).mp hσ
  have hpar_a : tseitinVertexParity G σ a ≠ χ a := fun heq ↦ by
    have hT := (entailsClause_iff _ _).mp hEnt σ
      ((satisfies_tseitinSubCNF_iff G χ S σ).mpr fun v hv ↦
        if hva : v = a then hva ▸ heq else hpar_er v (Finset.mem_erase.mpr ⟨hva, hv⟩))
    rw [hCfalse] at hT; cases hT
  let e₀ : tseitinEdgeVar G := ⟨s(a, b), G.mem_edgeFinset.mpr hadj⟩
  let σ' := Function.update σ e₀ (!σ e₀)
  have hCfalse' : evalClause C σ' = false := by
    rw [evalClause_eq_false_iff] at hCfalse ⊢; intro l hl
    have hne : l.var ≠ e₀ := fun heq ↦ hnot (mem_clauseVars.mpr ⟨l, hl, heq⟩)
    simpa [Literal.eval_apply, σ', Function.update_of_ne hne] using hCfalse l hl
  have hsatS' : Satisfies (tseitinSubCNF G χ S) σ' :=
    (satisfies_tseitinSubCNF_iff G χ S σ').mpr fun v hv ↦ by
      have hflip := flip_single_edge_parity G σ hadj v
      by_cases hva : v = a
      · subst hva; rw [← boolToZMod2_eq_iff]; simp only [↓reduceIte, hadj.ne, add_zero] at hflip
        rw [show σ' = Function.update σ e₀ (!σ e₀) from rfl, hflip]
        exact boolToZMod2_add_one_eq_of_ne hpar_a
      · have hvb : v ≠ b := fun heq ↦ hbS (heq ▸ hv)
        simp only [hva, hvb, ↓reduceIte, add_zero] at hflip
        rw [← boolToZMod2_eq_iff, show σ' = Function.update σ e₀ (!σ e₀) from rfl, hflip]
        exact congrArg boolToZMod2 (hpar_er v (Finset.mem_erase.mpr ⟨hva, hv⟩))
  have hT := (entailsClause_iff _ _).mp hEnt σ' hsatS'; rw [hCfalse'] at hT; cases hT

/-- Edge-boundary lemma: if a vertex subset `S` minimally entails a clause `C` in `tseitinCNF`,
then every edge in `G.edgeBoundaryFinset S` appears among the variables of `C`. -/
theorem edgeBoundary_subset_clauseVars_of_minimal_tseitin {G : SimpleGraph V} [DecidableRel G.Adj]
    {χ : V → Bool} {S : Finset V} {C : Clause (tseitinEdgeVar G)}
    (hEnt : EntailsClause (tseitinSubCNF G χ S) C)
    (hMin : ∀ v ∈ S, ¬ EntailsClause (tseitinSubCNF G χ (S.erase v)) C) :
    (G.edgeBoundaryFinset S).card ≤ C.card := by
  have hsub : G.edgeBoundaryFinset S ⊆ (clauseVars C).image Subtype.val := fun e he ↦ by
    have hE := G.mem_edgeFinset.mpr (SimpleGraph.mem_edgeBoundaryFinset_iff.mp he).1
    refine Finset.mem_image.mpr ⟨⟨e, hE⟩, ?_, rfl⟩
    induction e using Sym2.ind with
    | _ a b =>
      rcases SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he with ⟨hadj, ⟨haS, hbS⟩ | ⟨hbS, haS⟩⟩
      · exact edgeBoundary_mem_clauseVars_of_adj hEnt hMin hadj haS hbS
      · simpa [Sym2.eq_swap] using edgeBoundary_mem_clauseVars_of_adj hEnt hMin hadj.symm hbS haS
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by rw [clauseVars_def]; exact Finset.card_image_le))

private noncomputable def tseitinMeasure (G : SimpleGraph V) [DecidableRel G.Adj]
    (χ : V → Bool) (C : Clause (tseitinEdgeVar G)) : ℕ :=
  sInf { k : ℕ | ∃ S : Finset V, S.card = k ∧ EntailsClause (tseitinSubCNF G χ S) C }

/-- Linear Resolution width lower bound for odd-charge Tseitin formulas on edge-expander graphs:
`β * ⌊|V| / 3⌋ ≤ minRefutationWidth (tseitinCNF G χ)`. -/
theorem tseitinCNF_minRefutationWidth_lowerBound {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 3 ≤ Fintype.card V)
    {χ : V → Bool} (hodd : tseitinTotalChargeOdd χ) :
    β * ((Fintype.card V / 3 : ℕ) : ℝ) ≤ (minRefutationWidth (tseitinCNF G χ) : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn := hexp.connected hβ
  have hRef : Nonempty (Refutation (tseitinCNF G χ)) :=
    nonempty_refutation_iff_not_isSatisfiable.mpr (tseitinCNF_unsat_of_odd_charge G hodd)
  rcases exists_refutation_width_eq hRef with ⟨π, hπw⟩; rw [← hπw]
  let L : ℕ := Fintype.card V / 3
  have hμ_mem : ∀ C ∈ π.steps,
      ∃ S : Finset V, S.card = tseitinMeasure G χ C ∧ EntailsClause (tseitinSubCNF G χ S) C :=
    fun C hC ↦ Nat.sInf_mem (s := { k : ℕ | ∃ S : Finset V, S.card = k ∧
      EntailsClause (tseitinSubCNF G χ S) C })
      ⟨Fintype.card V, Finset.univ, Finset.card_univ, π.toDerivation.entailsClause_of_mem hC⟩
  have hμ_le : ∀ {C : Clause (tseitinEdgeVar G)} {S : Finset V},
      EntailsClause (tseitinSubCNF G χ S) C → tseitinMeasure G χ C ≤ S.card :=
    fun hE ↦ Nat.sInf_le ⟨_, rfl, hE⟩
  have hμ_axiom : ∀ C ∈ tseitinCNF G χ, tseitinMeasure G χ C ≤ 1 := fun C hC ↦ by
    simp only [tseitinCNF, tseitinSubCNF, Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨v, hCv⟩
    exact (hμ_le (S := {v}) ((entailsClause_iff _ _).mpr fun σ hσ ↦
      (satisfies_iff _ _).mp hσ C (by simp [tseitinSubCNF, hCv]))).trans (by simp)
  have hμ_empty : tseitinMeasure G χ ∅ = Fintype.card V := by
    rcases hμ_mem ∅ π.empty_mem with ⟨S, hScard, hSEnt⟩
    have hSuniv : S = Finset.univ := by
      by_contra hne
      exact (entailsClause_empty_iff _).mp hSEnt
        (isSatisfiable_tseitinSubCNF_of_ssubset hconn χ hne)
    rw [← hScard, hSuniv, Finset.card_univ]
  have hPex : ∃ i, ∃ hi : i < π.steps.length, L < tseitinMeasure G χ (π.steps[i]'hi) := by
    rcases List.getElem_of_mem π.empty_mem with ⟨i, hi, hi_eq⟩
    exact ⟨i, hi, by rw [hi_eq, hμ_empty]; omega⟩
  classical
  let i₀ := Nat.find hPex; rcases Nat.find_spec hPex with ⟨hi₀, hgt₀⟩
  have hgt₀' : L < tseitinMeasure G χ (π.steps[i₀]'hi₀) := hgt₀
  have hmin₀ : ∀ j (hj : j < i₀), tseitinMeasure G χ (π.steps[j]'(hj.trans hi₀)) ≤ L := by
    intro j hj; by_contra hgt; push Not at hgt; exact Nat.find_min hPex hj ⟨hj.trans hi₀, hgt⟩
  have hmono : ∀ {A B : Finset V} {C : Clause (tseitinEdgeVar G)}, A ⊆ B →
      EntailsClause (tseitinSubCNF G χ A) C → EntailsClause (tseitinSubCNF G χ B) C :=
    fun hAB hEA ↦ (entailsClause_iff _ _).mpr fun σ hσ ↦ (entailsClause_iff _ _).mp hEA σ
      ((satisfies_iff _ _).mpr fun D hD ↦ (satisfies_iff _ _).mp hσ D (by
        simp only [tseitinSubCNF, Finset.mem_biUnion] at hD ⊢
        rcases hD with ⟨u, hu, hDu⟩; exact ⟨u, hAB hu, hDu⟩))
  have hle_2L : tseitinMeasure G χ (π.steps[i₀]'hi₀) ≤ 2 * L := by
    rcases π.valid ⟨i₀, hi₀⟩ with hax | ⟨j, k, _, hj, hk, hres⟩
    · have := hμ_axiom (π.steps[i₀]'hi₀) hax; omega
    · rcases hμ_mem _ (List.getElem_mem j.2) with ⟨S₁, hS₁c, hS₁e⟩
      rcases hμ_mem _ (List.getElem_mem k.2) with ⟨S₂, hS₂c, hS₂e⟩
      have hμR := (hμ_le (entailsClause_of_isResolvent
        (hmono Finset.subset_union_left hS₁e) (hmono Finset.subset_union_right hS₂e) hres)).trans
        (Finset.card_union_le S₁ S₂)
      change tseitinMeasure G χ (π.steps[i₀]'hi₀) ≤ S₁.card + S₂.card at hμR
      have := hmin₀ j.1 hj; have := hmin₀ k.1 hk; omega
  rcases hμ_mem _ (List.getElem_mem hi₀) with ⟨S, hScard, hSEnt⟩
  rw [← hScard] at hgt₀' hle_2L
  have hSmin : ∀ v ∈ S, ¬ EntailsClause (tseitinSubCNF G χ (S.erase v)) (π.steps[i₀]'hi₀) := by
    intro v hv hE; have hle := hμ_le hE; rw [← hScard] at hle
    have := Finset.card_erase_lt_of_mem hv; omega
  have hbd_le : (G.edgeBoundaryFinset S).card ≤ π.width :=
    (edgeBoundary_subset_clauseVars_of_minimal_tseitin hSEnt hSmin).trans
      (π.card_le_width_of_mem (List.getElem_mem hi₀))
  have hbd_ge : β * (L : ℝ) ≤ ((G.edgeBoundaryFinset S).card : ℝ) := by
    by_cases hhalf : 2 * S.card ≤ Fintype.card V
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : L ≤ S.card)) hβ.le).trans
        ((SimpleGraph.isEdgeExpander_iff.mp hexp) S (by omega) hhalf)
    · have hSc_card : Sᶜ.card = Fintype.card V - S.card := Finset.card_compl S
      have hexpSc := (SimpleGraph.isEdgeExpander_iff.mp hexp) Sᶜ
        (by omega) (by omega : 2 * Sᶜ.card ≤ Fintype.card V)
      rw [SimpleGraph.edgeBoundaryFinset_compl] at hexpSc
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : L ≤ Sᶜ.card)) hβ.le).trans
        hexpSc
  exact hbd_ge.trans (by exact_mod_cast hbd_le)

/-- Exponential general DAG Resolution size lower bound for odd-charge Tseitin formulas on
edge-expander graphs, together with the explicit `exp(Ω(|V|))` bound when `2 Δ ≤ β ⌊|V| / 3⌋`. -/
theorem tseitinCNF_dagResolution_expSizeLowerBound {G : SimpleGraph V} [DecidableRel G.Adj]
    {β : ℝ} (hexp : G.IsEdgeExpander β) (hβ : 0 < β) (hn : 3 ≤ Fintype.card V)
    {χ : V → Bool} (hodd : tseitinTotalChargeOdd χ)
    (π : ResolutionRefutation (tseitinCNF G χ)) :
    Real.exp ((max (β * ((Fintype.card V / 3 : ℕ) : ℝ) - (G.maxDegree : ℝ)) 0) ^ 2 /
      (18 * (Fintype.card (tseitinEdgeVar G) : ℝ))) ≤ (π.size : ℝ) ∧
    (2 * (G.maxDegree : ℝ) ≤ β * ((Fintype.card V / 3 : ℕ) : ℝ) →
      Real.exp (β ^ 2 * ((Fintype.card V / 3 : ℕ) : ℝ) ^ 2 /
        (36 * (G.maxDegree : ℝ) * (Fintype.card V : ℝ))) ≤ (π.size : ℝ)) := by
  have hEpos_nat : 0 < G.edgeFinset.card := hexp.card_edgeFinset_pos hβ (by omega)
  have hcard : 1 ≤ Fintype.card (tseitinEdgeVar G) := by rw [Fintype.card_coe]; omega
  have hbsw := (benSassonWigderson_sizeWidth_tradeoff hcard (tseitinCNF_not_isTautology G χ)).2 π
  have hW_lb := tseitinCNF_minRefutationWidth_lowerBound hexp hβ hn hodd
  have hk_ub : (maxClauseWidth (tseitinCNF G χ) : ℝ) ≤ (G.maxDegree : ℝ) := by
    exact_mod_cast maxClauseWidth_tseitinCNF_le G χ
  have hE_pos : (0 : ℝ) < (Fintype.card (tseitinEdgeVar G) : ℝ) := by exact_mod_cast hcard
  have hmain : Real.exp ((max (β * ((Fintype.card V / 3 : ℕ) : ℝ) - (G.maxDegree : ℝ)) 0) ^ 2 /
      (18 * (Fintype.card (tseitinEdgeVar G) : ℝ))) ≤ (π.size : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 (by linarith)) 2)
      (by positivity))).trans hbsw.1
  refine ⟨hmain, fun hgap ↦ ?_⟩
  have hhand : 2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
    calc 2 * G.edgeFinset.card = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : V, G.maxDegree := Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
      _ = Fintype.card V * G.maxDegree := by simp
  have hΔ_pos_nat : 1 ≤ G.maxDegree := by
    by_contra h0; have hΔ0 : G.maxDegree = 0 := by omega
    rw [hΔ0, mul_zero] at hhand; omega
  have hE_eq : (Fintype.card (tseitinEdgeVar G) : ℝ) = (G.edgeFinset.card : ℝ) := by
    exact_mod_cast Fintype.card_coe G.edgeFinset
  have hΔ_pos : (0 : ℝ) < (G.maxDegree : ℝ) := by exact_mod_cast hΔ_pos_nat
  have hV_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hE_ub : 18 * (Fintype.card (tseitinEdgeVar G) : ℝ) ≤
      9 * (G.maxDegree : ℝ) * (Fintype.card V : ℝ) := by
    have : 2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * (G.maxDegree : ℝ) := by
      exact_mod_cast hhand
    rw [hE_eq]; linarith
  have hnum_lb : β * ((Fintype.card V / 3 : ℕ) : ℝ) / 2 ≤
      max (β * ((Fintype.card V / 3 : ℕ) : ℝ) - (G.maxDegree : ℝ)) 0 :=
    le_trans (by linarith) (le_max_left _ _)
  have hsq_lb : β ^ 2 * ((Fintype.card V / 3 : ℕ) : ℝ) ^ 2 / 4 ≤
      (max (β * ((Fintype.card V / 3 : ℕ) : ℝ) - (G.maxDegree : ℝ)) 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hnum_lb 2; linarith
  refine (Real.exp_le_exp.mpr ?_).trans hmain
  rw [show β ^ 2 * ((Fintype.card V / 3 : ℕ) : ℝ) ^ 2 /
      (36 * (G.maxDegree : ℝ) * (Fintype.card V : ℝ)) =
      (β ^ 2 * ((Fintype.card V / 3 : ℕ) : ℝ) ^ 2 / 4) /
        (9 * (G.maxDegree : ℝ) * (Fintype.card V : ℝ)) by ring]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hE_ub).trans
    (div_le_div_of_nonneg_right hsq_lb (by positivity))

end TseitinExpander

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `PHP_2^3` non-vacuity witness: unsatisfiable, tree-refutable, with every tree
refutation having at least `4` leaves and `7` nodes. -/
theorem phpTwo_witness :
    ¬ IsSatisfiable (phpFormula 2) ∧
      Nonempty (TreeResolutionRefutation (phpFormula 2)) ∧
      ∀ T : TreeResolutionRefutation (phpFormula 2), 4 ≤ T.leafCount ∧ 7 ≤ T.nodeCount := by
  simpa using treeResolution_pigeonhole_expSizeLowerBound 2

/-- Concrete Tseitin witness on the complete graph `K_3` with all-odd charge: `K_3` is a
`1`-edge-expander, `tseitinCNF (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ true)` is unsatisfiable, and
its minimum Resolution refutation width is at least `1`. -/
theorem tseitin_k3_witness :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeExpander 1 ∧
      ¬ IsSatisfiable (tseitinCNF (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ true)) ∧
      1 ≤ minRefutationWidth (tseitinCNF (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ true)) := by
  have hexp : (⊤ : SimpleGraph (Fin 3)).IsEdgeExpander 1 :=
    SimpleGraph.isEdgeExpander_top_one (by decide)
  have hodd : tseitinTotalChargeOdd (fun _ : Fin 3 ↦ true) := by simp [tseitinTotalChargeOdd]
  have hlb := tseitinCNF_minRefutationWidth_lowerBound hexp zero_lt_one (by decide) hodd
  simp only [Fintype.card_fin, one_mul] at hlb
  exact ⟨hexp, tseitinCNF_unsat_of_odd_charge _ hodd, by exact_mod_cast hlb⟩

end Witnesses

end Statistics.KrigingHorvitzResolution
