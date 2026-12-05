module

public import PaperLib.Logic.ProofTheory.Resolution.Basic
public import PaperLib.Logic.ProofTheory.Resolution.SizeWidth
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Pigeonhole Principle, Tree-Like Resolution, and Affine-Plane Lower Bounds

Resolution lower-bound theory built on `PaperLib.Logic.ProofTheory.Resolution.Basic` and
`PaperLib.Logic.ProofTheory.Resolution.SizeWidth` under standard Lean axioms:

* Multi-variable partial restrictions (`PartialRestriction`, `restrictClause`, `restrictFormula`)
  and single-variable compatibility (`restrictFormula_single_eq_restrictCNF`).
* Tree-like Resolution (`TreeResolution`, `toDerivation`, `toRefutation`) and the
  Pudlák–Impagliazzo Prover–Delayer lower bound (`treeResolution_proverDelayer_sizeLowerBound`).
* Active-variable pullback of the Ben-Sasson–Wigderson size–width theorem
  (`benSasson_wigderson_size_width_activeVars`).
* Graph Pigeonhole Principle (`graphPigeonholeCNF`, `completePigeonholeCNF`), matching-complexity
  width and exponential DAG size lower bounds (`graphPigeonholeCNF_minRefutationWidth`,
  `graphPigeonholeCNF_resolutionSize_lowerBound`), and explicit `AG(2, p)` witnesses over `ZMod p`
  for primes `p ≥ 5` (`affinePlaneGraph`, `affinePlaneGraph_five_witness`).
-/

public section

universe u

namespace PropositionalResolution

/-! ### Multi-Variable Partial Restrictions -/

section PartialRestrictions

/-- A partial Boolean restriction assigning `Option Bool` values to variables. -/
@[ext]
structure PartialRestriction (V : Type u) where
  /-- The underlying partial Boolean assignment. -/
  assign : V → Option Bool

namespace PartialRestriction

variable {V : Type u}

/-- The empty partial restriction leaving every variable unset. -/
def empty : PartialRestriction V := ⟨fun _ ↦ none⟩

theorem empty_def : (empty : PartialRestriction V) = ⟨fun _ ↦ none⟩ := by rfl

@[simp] theorem empty_assign (v : V) : (empty : PartialRestriction V).assign v = none := by rfl

/-- Updates a partial restriction `ρ` by fixing variable `v` to `b`. -/
def set [DecidableEq V] (ρ : PartialRestriction V) (v : V) (b : Bool) : PartialRestriction V :=
  ⟨fun w ↦ if w = v then some b else ρ.assign w⟩

theorem set_def [DecidableEq V] :
    (set : PartialRestriction V → V → Bool → PartialRestriction V) =
      fun ρ v b ↦ ⟨fun w ↦ if w = v then some b else ρ.assign w⟩ := by rfl

@[simp] theorem set_assign_self [DecidableEq V] (ρ : PartialRestriction V) (v : V) (b : Bool) :
    (ρ.set v b).assign v = some b := by simp [set]

@[simp] theorem set_assign_ne [DecidableEq V] (ρ : PartialRestriction V) {v w : V} (h : w ≠ v)
    (b : Bool) : (ρ.set v b).assign w = ρ.assign w := by simp [set, h]

/-- Single-variable partial restriction fixing `v` to `b` and leaving all others unset. -/
def single [DecidableEq V] (v : V) (b : Bool) : PartialRestriction V := empty.set v b

theorem single_def [DecidableEq V] :
    (single : V → Bool → PartialRestriction V) = fun v b ↦ empty.set v b := by rfl

@[simp] theorem single_assign_self [DecidableEq V] (v : V) (b : Bool) :
    (single v b).assign v = some b := by simp [single]

@[simp] theorem single_assign_ne [DecidableEq V] {v w : V} (h : w ≠ v) (b : Bool) :
    (single v b).assign w = none := by simp [single, h]

/-- Extends a partial restriction `ρ` by a total assignment `σ` on unset variables. -/
def extend (ρ : PartialRestriction V) (σ : V → Bool) : V → Bool :=
  fun v ↦ (ρ.assign v).getD (σ v)

theorem extend_def :
    (extend : PartialRestriction V → (V → Bool) → V → Bool) =
      fun ρ σ v ↦ (ρ.assign v).getD (σ v) := by rfl

@[simp] theorem extend_apply (ρ : PartialRestriction V) (σ : V → Bool) (v : V) :
    ρ.extend σ v = (ρ.assign v).getD (σ v) := by rfl

/-- Evaluates a literal `l` partially under restriction `ρ`. -/
def evalLit (ρ : PartialRestriction V) (l : Literal V) : Option Bool :=
  (ρ.assign l.var).map (fun b ↦ b == l.polarity)

theorem evalLit_def :
    (evalLit : PartialRestriction V → Literal V → Option Bool) =
      fun ρ l ↦ (ρ.assign l.var).map (fun b ↦ b == l.polarity) := by rfl

theorem evalLit_apply (ρ : PartialRestriction V) (l : Literal V) :
    ρ.evalLit l = (ρ.assign l.var).map (fun b ↦ b == l.polarity) := by rfl

@[simp] theorem evalLit_empty (l : Literal V) :
    (empty : PartialRestriction V).evalLit l = none := by simp [evalLit]

@[simp] theorem evalLit_neg (ρ : PartialRestriction V) (l : Literal V) :
    ρ.evalLit l.neg = (ρ.evalLit l).map Bool.not := by
  cases ha : ρ.assign l.var with
  | none => simp [evalLit, ha]
  | some c => cases c <;> cases l.polarity <;> simp [evalLit, ha]

private theorem evalLit_single_some_iff [DecidableEq V] (v : V) (b : Bool) (l : Literal V)
    (c : Bool) : (single v b).evalLit l = some c ↔ l.var = v ∧ (b == l.polarity) = c := by
  by_cases hv : l.var = v <;> simp [evalLit, single, set, hv]

@[simp] theorem evalLit_single_eq_true_iff [DecidableEq V] (v : V) (b : Bool) (l : Literal V) :
    (single v b).evalLit l = some true ↔ l = ⟨v, b⟩ := by
  rw [evalLit_single_some_iff]; cases l; simp only [beq_iff_eq, Literal.mk.injEq]; tauto

@[simp] theorem evalLit_single_eq_false_iff [DecidableEq V] (v : V) (b : Bool) (l : Literal V) :
    (single v b).evalLit l = some false ↔ l = ⟨v, !b⟩ := by
  rw [evalLit_single_some_iff]; rcases l with ⟨w, p⟩; cases b <;> cases p <;> simp

end PartialRestriction

variable {V : Type u}

/-- A clause `C` is satisfied by partial restriction `ρ` if some literal evaluates to
`some true`. -/
def clauseSatisfiedBy (C : Clause V) (ρ : PartialRestriction V) : Prop :=
  ∃ l ∈ C, ρ.evalLit l = some true

theorem clauseSatisfiedBy_def :
    (clauseSatisfiedBy : Clause V → PartialRestriction V → Prop) =
      fun C ρ ↦ ∃ l ∈ C, ρ.evalLit l = some true := by rfl

@[simp] theorem clauseSatisfiedBy_iff (C : Clause V) (ρ : PartialRestriction V) :
    clauseSatisfiedBy C ρ ↔ ∃ l ∈ C, ρ.evalLit l = some true := by rfl

theorem not_clauseSatisfiedBy_empty (ρ : PartialRestriction V) :
    ¬ clauseSatisfiedBy (∅ : Clause V) ρ := by simp

/-- A clause `C` is falsified by `ρ` if every literal in `C` evaluates to `some false`. -/
def clauseFalsifiedBy (C : Clause V) (ρ : PartialRestriction V) : Prop :=
  ∀ l ∈ C, ρ.evalLit l = some false

theorem clauseFalsifiedBy_def :
    (clauseFalsifiedBy : Clause V → PartialRestriction V → Prop) =
      fun C ρ ↦ ∀ l ∈ C, ρ.evalLit l = some false := by rfl

@[simp] theorem clauseFalsifiedBy_iff (C : Clause V) (ρ : PartialRestriction V) :
    clauseFalsifiedBy C ρ ↔ ∀ l ∈ C, ρ.evalLit l = some false := by rfl

theorem clauseFalsifiedBy_empty (ρ : PartialRestriction V) :
    clauseFalsifiedBy (∅ : Clause V) ρ := by simp

/-- Restricts a clause `C` under `ρ` by deleting all literals falsified by `ρ`. -/
def restrictClause (C : Clause V) (ρ : PartialRestriction V) : Clause V :=
  C.filter (fun l ↦ ρ.evalLit l ≠ some false)

theorem restrictClause_def :
    (restrictClause : Clause V → PartialRestriction V → Clause V) =
      fun C ρ ↦ C.filter (fun l ↦ ρ.evalLit l ≠ some false) := by rfl

theorem restrictClause_apply (C : Clause V) (ρ : PartialRestriction V) :
    restrictClause C ρ = C.filter (fun l ↦ ρ.evalLit l ≠ some false) := by rfl

@[simp] theorem mem_restrictClause {C : Clause V} {ρ : PartialRestriction V} {l : Literal V} :
    l ∈ restrictClause C ρ ↔ l ∈ C ∧ ρ.evalLit l ≠ some false := by simp [restrictClause]

@[simp] theorem restrictClause_empty (ρ : PartialRestriction V) :
    restrictClause (∅ : Clause V) ρ = ∅ := by simp [restrictClause]

theorem restrictClause_subset (C : Clause V) (ρ : PartialRestriction V) :
    restrictClause C ρ ⊆ C := Finset.filter_subset _ C

theorem card_restrictClause_le (C : Clause V) (ρ : PartialRestriction V) :
    (restrictClause C ρ).card ≤ C.card := Finset.card_le_card (restrictClause_subset C ρ)

/-- Restricts a CNF formula `F` under a multi-variable partial restriction `ρ`. -/
noncomputable def restrictFormula [DecidableEq V] (F : CNFFormula V)
    (ρ : PartialRestriction V) : CNFFormula V := by
  classical
  exact (F.filter (fun C ↦ ¬ clauseSatisfiedBy C ρ)).image (fun C ↦ restrictClause C ρ)

theorem restrictFormula_def [DecidableEq V] :
    (restrictFormula : CNFFormula V → PartialRestriction V → CNFFormula V) =
      fun F ρ ↦ by
        classical
        exact (F.filter (fun C ↦ ¬ clauseSatisfiedBy C ρ)).image (fun C ↦ restrictClause C ρ) := by
  rfl

@[simp] theorem mem_restrictFormula [DecidableEq V] {F : CNFFormula V} {ρ : PartialRestriction V}
    {D : Clause V} :
    D ∈ restrictFormula F ρ ↔ ∃ C ∈ F, ¬ clauseSatisfiedBy C ρ ∧ restrictClause C ρ = D := by
  classical simp [restrictFormula, and_assoc]

theorem maxClauseWidth_restrictFormula_le [DecidableEq V] (F : CNFFormula V)
    (ρ : PartialRestriction V) : maxClauseWidth (restrictFormula F ρ) ≤ maxClauseWidth F :=
  maxClauseWidth_le_iff.mpr fun _ hD ↦ by
    rcases mem_restrictFormula.mp hD with ⟨C, hC, _, rfl⟩
    exact (card_restrictClause_le C ρ).trans (card_le_maxClauseWidth hC)

/-- Satisfaction of `restrictFormula F ρ` by `σ` is equivalent to satisfaction of `F` by
`ρ.extend σ`. -/
theorem satisfies_restrictFormula_iff [DecidableEq V] {F : CNFFormula V}
    {ρ : PartialRestriction V} {σ : V → Bool} :
    Satisfies (restrictFormula F ρ) σ ↔ Satisfies F (ρ.extend σ) := by
  have hcl : ∀ {C : Clause V}, ¬ clauseSatisfiedBy C ρ →
      (evalClause C (ρ.extend σ) = true ↔ evalClause (restrictClause C ρ) σ = true) := by
    intro C hns; simp only [evalClause_eq_true_iff, mem_restrictClause]
    refine ⟨fun ⟨l, hl, hval⟩ ↦ ?_, fun ⟨l, ⟨hl, hnf⟩, hval⟩ ↦ ?_⟩
    · cases ha : ρ.assign l.var with
      | none =>
        exact ⟨l, ⟨hl, by simp [PartialRestriction.evalLit_apply, ha]⟩,
          by simpa [Literal.eval_apply, ha] using hval⟩
      | some c =>
        cases hb : (c == l.polarity) with
        | true => exact absurd ⟨l, hl, by simp [PartialRestriction.evalLit_apply, ha, hb]⟩ hns
        | false => simp [Literal.eval_apply, ha, hb] at hval
    · have hnone : ρ.assign l.var = none := by
        cases ha : ρ.assign l.var with
        | none => rfl
        | some c =>
          cases hb : (c == l.polarity) with
          | true => exact absurd ⟨l, hl, by simp [PartialRestriction.evalLit_apply, ha, hb]⟩ hns
          | false => exact absurd (by simp [PartialRestriction.evalLit_apply, ha, hb]) hnf
      exact ⟨l, hl, by simpa [Literal.eval_apply, hnone] using hval⟩
  simp only [satisfies_iff]
  refine ⟨fun h C hC ↦ ?_, fun h D hD ↦ ?_⟩
  · by_cases hsat : clauseSatisfiedBy C ρ
    · rcases hsat with ⟨l, hl, ho⟩
      cases ha : ρ.assign l.var with
      | none => simp [PartialRestriction.evalLit_apply, ha] at ho
      | some c =>
        simp only [PartialRestriction.evalLit_apply, ha, Option.map_some, Option.some.injEq] at ho
        exact (evalClause_eq_true_iff _ _).mpr ⟨l, hl, by simp [Literal.eval_apply, ha, ho]⟩
    · exact (hcl hsat).mpr (h _ (mem_restrictFormula.mpr ⟨C, hC, hsat, rfl⟩))
  · rcases mem_restrictFormula.mp hD with ⟨C, hC, hns, rfl⟩; exact (hcl hns).mp (h C hC)

/-- Single-variable partial restriction agrees identically with `restrictCNF`. -/
theorem restrictFormula_single_eq_restrictCNF [DecidableEq V] (F : CNFFormula V) (v : V)
    (b : Bool) : restrictFormula F (PartialRestriction.single v b) = restrictCNF F v b := by
  ext D; rw [mem_restrictFormula, mem_restrictCNF]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  have hsat : ¬ clauseSatisfiedBy C (PartialRestriction.single v b) ↔
      (⟨v, b⟩ : Literal V) ∉ C := by simp [clauseSatisfiedBy_iff]
  have hcl : restrictClause C (PartialRestriction.single v b) = C.erase ⟨v, !b⟩ := by
    ext l; simp [Finset.mem_erase, and_comm]
  rw [hsat, hcl]

end PartialRestrictions

/-! ### Tree-Like Resolution and the Pudlák–Impagliazzo Prover–Delayer Game -/

section TreeResolutionSection

variable {V : Type u}

/-- A tree-like Resolution derivation of a clause `C` from a CNF formula `F`. -/
inductive TreeResolution [DecidableEq V] (F : CNFFormula V) : Clause V → Type u
  /-- An axiom leaf drawing a clause from `F`. -/
  | axiomClause {C : Clause V} (hC : C ∈ F) : TreeResolution F C
  /-- An internal Resolution step combining derivations of `C₁` and `C₂` on pivot `v`. -/
  | resolve {C₁ C₂ R : Clause V} {v : V} (hR : IsResolvent C₁ C₂ v R)
      (left : TreeResolution F C₁) (right : TreeResolution F C₂) : TreeResolution F R

/-- Number of axiom leaves in a tree-like Resolution derivation. -/
def TreeResolution.leafCount [DecidableEq V] {F : CNFFormula V} {C : Clause V} :
    TreeResolution F C → ℕ
  | .axiomClause _ => 1
  | .resolve _ left right => left.leafCount + right.leafCount

@[simp] theorem TreeResolution.leafCount_axiomClause [DecidableEq V] {F : CNFFormula V}
    {C : Clause V} (hC : C ∈ F) : (TreeResolution.axiomClause hC).leafCount = 1 := by rfl

@[simp] theorem TreeResolution.leafCount_resolve [DecidableEq V] {F : CNFFormula V}
    {C₁ C₂ R : Clause V} {v : V} (hR : IsResolvent C₁ C₂ v R) (left : TreeResolution F C₁)
    (right : TreeResolution F C₂) :
    (TreeResolution.resolve hR left right).leafCount = left.leafCount + right.leafCount := by rfl

/-- Total number of nodes (leaves and internal Resolution nodes) in a tree-like derivation. -/
def TreeResolution.size [DecidableEq V] {F : CNFFormula V} {C : Clause V} :
    TreeResolution F C → ℕ
  | .axiomClause _ => 1
  | .resolve _ left right => left.size + right.size + 1

@[simp] theorem TreeResolution.size_axiomClause [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (hC : C ∈ F) : (TreeResolution.axiomClause hC).size = 1 := by rfl

@[simp] theorem TreeResolution.size_resolve [DecidableEq V] {F : CNFFormula V}
    {C₁ C₂ R : Clause V} {v : V} (hR : IsResolvent C₁ C₂ v R) (left : TreeResolution F C₁)
    (right : TreeResolution F C₂) :
    (TreeResolution.resolve hR left right).size = left.size + right.size + 1 := by rfl

theorem TreeResolution.size_pos [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (T : TreeResolution F C) : 0 < T.size := by cases T <;> simp

theorem TreeResolution.leafCount_le_size [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (T : TreeResolution F C) : T.leafCount ≤ T.size := by
  induction T with
  | axiomClause _ => exact le_rfl
  | resolve _ _ _ ihl ihr => simp only [leafCount_resolve, size_resolve]; omega

private def derivationSnoc [DecidableEq V] {F : CNFFormula V} (π : Derivation F) (C : Clause V)
    (hC : C ∈ F ∨ ∃ (j k : Fin π.steps.length) (v : V),
      IsResolvent π.steps[j] π.steps[k] v C) : Derivation F where
  steps := π.steps ++ [C]
  valid i := by
    by_cases hi : i.1 < π.steps.length
    · rw [show (π.steps ++ [C])[i] = π.steps[i.1]'hi from List.getElem_append_left hi]
      rcases π.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hlen : i.1 < π.steps.length + 1 := by simpa using i.2
      have hi_eq : i.1 = π.steps.length := by omega
      rw [show (π.steps ++ [C])[i] = C by change (π.steps ++ [C])[i.1]'i.2 = C; simp [hi_eq]]
      rcases hC with h | ⟨j, k, v, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v,
          by dsimp only; omega, by dsimp only; omega, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres

private def derivationAppend [DecidableEq V] {F : CNFFormula V}
    (π₁ π₂ : Derivation F) : Derivation F where
  steps := π₁.steps ++ π₂.steps
  valid i := by
    by_cases hi : i.1 < π₁.steps.length
    · rw [show (π₁.steps ++ π₂.steps)[i] = π₁.steps[i.1]'hi from List.getElem_append_left hi]
      rcases π₁.valid ⟨i.1, hi⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · refine Or.inr ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 (by simp)⟩,
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (by simp)⟩, v, hj, hk, ?_⟩
        simpa [List.getElem_append_left j.2, List.getElem_append_left k.2] using hres
    · have hlen : i.1 < π₁.steps.length + π₂.steps.length := by simpa using i.2
      have hi' : i.1 - π₁.steps.length < π₂.steps.length := by omega
      rw [show (π₁.steps ++ π₂.steps)[i] = π₂.steps[i.1 - π₁.steps.length]'hi' from
        List.getElem_append_right (Nat.not_lt.mp hi)]
      rcases π₂.valid ⟨i.1 - π₁.steps.length, hi'⟩ with h | ⟨j, k, v, hj, hk, hres⟩
      · exact Or.inl h
      · have hj' : π₁.steps.length + j.1 < (π₁.steps ++ π₂.steps).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left j.2 _
        have hk' : π₁.steps.length + k.1 < (π₁.steps ++ π₂.steps).length := by
          rw [List.length_append]; exact Nat.add_lt_add_left k.2 _
        refine Or.inr ⟨⟨π₁.steps.length + j.1, hj'⟩, ⟨π₁.steps.length + k.1, hk'⟩, v,
          by dsimp only at hj ⊢; omega, by dsimp only at hk ⊢; omega, ?_⟩
        simpa [List.getElem_append_right (Nat.le_add_right _ _)] using hres

private theorem getElem_last_of_getLast?_eq_some {β : Type u} {l : List β} {x : β}
    (h : l.getLast? = some x) (hne : l ≠ []) :
    l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by omega)) = x := by
  have hgl := List.getLast?_eq_some_getLast hne
  rw [h, Option.some.injEq] at hgl
  rw [hgl, List.getLast_eq_getElem]

private def treeToDerivAux [DecidableEq V] {F : CNFFormula V} :
    ∀ {C : Clause V} (T : TreeResolution F C),
      { d : Derivation F // d.steps.length = T.size ∧ d.steps.getLast? = some C }
  | C, .axiomClause hC => ⟨⟨[C], fun _ ↦ Or.inl (by simp [hC])⟩, by simp, rfl⟩
  | R, .resolve (v := v) hR left right =>
    let res₁ := treeToDerivAux left
    let res₂ := treeToDerivAux right
    let d₁ := res₁.1; let d₂ := res₂.1
    have hlen₁ : d₁.steps.length = left.size := res₁.2.1
    have hlen₂ : d₂.steps.length = right.size := res₂.2.1
    have hpos₁ : 0 < d₁.steps.length := by have := left.size_pos; omega
    have hpos₂ : 0 < d₂.steps.length := by have := right.size_pos; omega
    let d₁₂ := derivationAppend d₁ d₂
    have hj : d₁.steps.length - 1 < d₁₂.steps.length := by
      simp only [d₁₂, derivationAppend, List.length_append]; omega
    have hk : d₁.steps.length + (d₂.steps.length - 1) < d₁₂.steps.length := by
      simp only [d₁₂, derivationAppend, List.length_append]; omega
    have hlast₁ : d₁.steps[d₁.steps.length - 1]'(by omega) = _ :=
      getElem_last_of_getLast?_eq_some res₁.2.2 (List.ne_nil_of_length_pos hpos₁)
    have hlast₂ : d₂.steps[d₂.steps.length - 1]'(by omega) = _ :=
      getElem_last_of_getLast?_eq_some res₂.2.2 (List.ne_nil_of_length_pos hpos₂)
    have hstep : IsResolvent (d₁₂.steps[d₁.steps.length - 1]'hj)
        (d₁₂.steps[d₁.steps.length + (d₂.steps.length - 1)]'hk) v R := by
      have e1 : d₁₂.steps[d₁.steps.length - 1]'hj = d₁.steps[d₁.steps.length - 1]'(by omega) :=
        List.getElem_append_left (by omega)
      have e2 : d₁₂.steps[d₁.steps.length + (d₂.steps.length - 1)]'hk =
          d₂.steps[d₂.steps.length - 1]'(by omega) := by simp [d₁₂, derivationAppend]
      rw [e1, e2, hlast₁, hlast₂]; exact hR
    let d := derivationSnoc d₁₂ R
      (Or.inr ⟨⟨d₁.steps.length - 1, hj⟩, ⟨d₁.steps.length + (d₂.steps.length - 1), hk⟩, v, hstep⟩)
    ⟨d, by
        simp only [d, derivationSnoc, d₁₂, derivationAppend, List.length_append,
          List.length_singleton, TreeResolution.size_resolve]
        omega,
      by simp [d, derivationSnoc]⟩

/-- Converts a tree-like Resolution derivation into a DAG `Derivation` of the same size. -/
def TreeResolution.toDerivation [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (T : TreeResolution F C) : Derivation F := (treeToDerivAux T).1

theorem TreeResolution.mem_toDerivation_steps [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (T : TreeResolution F C) : C ∈ T.toDerivation.steps :=
  List.mem_of_getLast? (treeToDerivAux T).2.2

@[simp] theorem TreeResolution.toDerivation_steps_length [DecidableEq V] {F : CNFFormula V}
    {C : Clause V} (T : TreeResolution F C) : T.toDerivation.steps.length = T.size :=
  (treeToDerivAux T).2.1

theorem TreeResolution.toDerivation_size [DecidableEq V] {F : CNFFormula V}
    {C : Clause V} (T : TreeResolution F C) : T.toDerivation.size = T.size := by
  rw [Derivation.size_eq_length, T.toDerivation_steps_length]

theorem TreeResolution.toDerivation_size_le [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (T : TreeResolution F C) : T.toDerivation.size ≤ T.size := (T.toDerivation_size).le

/-- Converts a tree-like Resolution refutation into a DAG `Refutation` of the same size. -/
def TreeResolution.toRefutation [DecidableEq V] {F : CNFFormula V}
    (T : TreeResolution F (∅ : Clause V)) : Refutation F :=
  ⟨T.toDerivation, T.mem_toDerivation_steps⟩

theorem TreeResolution.toRefutation_size [DecidableEq V] {F : CNFFormula V}
    (T : TreeResolution F (∅ : Clause V)) : T.toRefutation.size = T.size := T.toDerivation_size

theorem TreeResolution.toRefutation_size_le [DecidableEq V] {F : CNFFormula V}
    (T : TreeResolution F (∅ : Clause V)) : T.toRefutation.size ≤ T.size := T.toDerivation_size_le

/-- A Delayer strategy in the Pudlák–Impagliazzo Prover–Delayer game. -/
structure DelayerStrategy (V : Type u) where
  /-- Response at `ρ` when variable `v` is queried (`some b` forces, `none` defers). -/
  respond : PartialRestriction V → V → Option Bool

/-- Reachability of `ρ'` from `ρ` against Delayer `D` with `k` deferred moves. -/
inductive DelayerReachable [DecidableEq V] (D : DelayerStrategy V) :
    PartialRestriction V → ℕ → PartialRestriction V → Prop
  /-- Zero queries leave the restriction unchanged with `0` deferred moves. -/
  | refl (ρ : PartialRestriction V) : DelayerReachable D ρ 0 ρ
  /-- Forced move: Delayer answers `some b` on unset variable `v` at zero cost. -/
  | force {ρ ρ' : PartialRestriction V} {v : V} {b : Bool} {k : ℕ}
      (hunset : ρ.assign v = none) (hresp : D.respond ρ v = some b)
      (hnext : DelayerReachable D (ρ.set v b) k ρ') : DelayerReachable D ρ k ρ'
  /-- Deferred move: Delayer answers `none` on unset variable `v`, scoring `1` point. -/
  | defer {ρ ρ' : PartialRestriction V} {v : V} {b : Bool} {k : ℕ}
      (hunset : ρ.assign v = none) (hresp : D.respond ρ v = none)
      (hnext : DelayerReachable D (ρ.set v b) k ρ') : DelayerReachable D ρ (k + 1) ρ'

private theorem treeResolution_prover_play [DecidableEq V] {F : CNFFormula V} {C : Clause V}
    (D : DelayerStrategy V) (T : TreeResolution F C) :
    ∀ ρ : PartialRestriction V, clauseFalsifiedBy C ρ →
      ∃ k C₀ ρ', C₀ ∈ F ∧ DelayerReachable D ρ k ρ' ∧ clauseFalsifiedBy C₀ ρ' ∧
        2 ^ k ≤ T.leafCount := by
  have hset : ∀ {ρ : PartialRestriction V} {E : Clause V} {v : V} (b : Bool),
      ρ.assign v = none → clauseFalsifiedBy E ρ → clauseFalsifiedBy E (ρ.set v b) := by
    intro ρ E v b hu hE l hl; have hlval := hE l hl
    have hne : l.var ≠ v := fun h ↦ by simp [PartialRestriction.evalLit_apply, h, hu] at hlval
    simpa [PartialRestriction.evalLit_apply, hne] using hlval
  have hside : ∀ {ρ : PartialRestriction V} {C₁ C₂ R : Clause V} {v : V} (b : Bool),
      IsResolvent C₁ C₂ v R → clauseFalsifiedBy R ρ → ρ.assign v = some b →
      clauseFalsifiedBy (if b then C₂ else C₁) ρ := by
    intro ρ C₁ C₂ R v b hR hRf hv
    rcases (isResolvent_iff C₁ C₂ v R).mp hR with ⟨_, _, rfl⟩; rw [resolvent_apply] at hRf
    cases b
    · intro l hl; by_cases hlv : l = ⟨v, true⟩
      · subst hlv; simp [PartialRestriction.evalLit_apply, hv]
      · exact hRf l (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hlv, hl⟩))
    · intro l hl; by_cases hlv : l = ⟨v, false⟩
      · subst hlv; simp [PartialRestriction.evalLit_apply, hv]
      · exact hRf l (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hlv, hl⟩))
  induction T with
  | axiomClause hC => intro ρ hρ; exact ⟨0, _, ρ, hC, .refl ρ, hρ, by simp⟩
  | @resolve C₁ C₂ R v hR left right ihl ihr =>
    have hbr : ∀ (ρ : PartialRestriction V) (b : Bool), clauseFalsifiedBy R ρ →
        ρ.assign v = some b →
        ∃ k C₀ ρ', C₀ ∈ F ∧ DelayerReachable D ρ k ρ' ∧ clauseFalsifiedBy C₀ ρ' ∧
          2 ^ k ≤ left.leafCount + right.leafCount := fun ρ b hρ hv ↦ by
      have hs := hside b hR hρ hv
      cases b
      · rcases ihl ρ hs with ⟨k, C₀, ρ', hC₀, hr, hf, hsz⟩
        exact ⟨k, C₀, ρ', hC₀, hr, hf, hsz.trans (Nat.le_add_right _ _)⟩
      · rcases ihr ρ hs with ⟨k, C₀, ρ', hC₀, hr, hf, hsz⟩
        exact ⟨k, C₀, ρ', hC₀, hr, hf, hsz.trans (Nat.le_add_left _ _)⟩
    intro ρ hρ; cases hv : ρ.assign v with
    | some b => exact hbr ρ b hρ hv
    | none => cases hresp : D.respond ρ v with
      | some b =>
        rcases hbr (ρ.set v b) b (hset b hv hρ) (by simp) with ⟨k, C₀, ρ', hC₀, hr, hf, hsz⟩
        exact ⟨k, C₀, ρ', hC₀, .force hv hresp hr, hf, hsz⟩
      | none =>
        rcases ihl _ (hside false hR (hset false hv hρ) (by simp)) with ⟨k₁, C₁₀, ρ₁', h₁, hr₁,
          hfa₁, hs₁⟩
        rcases ihr _ (hside true hR (hset true hv hρ) (by simp)) with ⟨k₂, C₂₀, ρ₂', h₂, hr₂, hfa₂,
          hs₂⟩
        have hstep : ∀ {a b x y : ℕ}, a ≤ b → 2 ^ a ≤ x → 2 ^ b ≤ y → 2 ^ (a + 1) ≤ x + y :=
          fun hab ha hb ↦ by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) hab; rw [Nat.pow_succ]; omega
        by_cases hk : k₁ ≤ k₂
        · exact ⟨k₁ + 1, C₁₀, ρ₁', h₁, .defer hv hresp hr₁, hfa₁, hstep hk hs₁ hs₂⟩
        · exact ⟨k₂ + 1, C₂₀, ρ₂', h₂, .defer hv hresp hr₂, hfa₂,
            (hstep (by omega) hs₂ hs₁).trans_eq (Nat.add_comm _ _)⟩

/-- Pudlák–Impagliazzo Prover–Delayer leaf lower bound for tree-like Resolution. -/
theorem treeResolution_proverDelayer_sizeLowerBound [DecidableEq V] {F : CNFFormula V}
    (D : DelayerStrategy V) (k : ℕ)
    (hD : ∀ (m : ℕ) (ρ' : PartialRestriction V) (C : Clause V),
      C ∈ F → DelayerReachable D PartialRestriction.empty m ρ' →
      clauseFalsifiedBy C ρ' → k ≤ m)
    (T : TreeResolution F (∅ : Clause V)) : 2 ^ k ≤ T.leafCount :=
  let ⟨m, C₀, ρ', hC₀, hr, hf, hsz⟩ :=
    treeResolution_prover_play D T PartialRestriction.empty (clauseFalsifiedBy_empty _)
  (Nat.pow_le_pow_right (by omega) (hD m ρ' C₀ hC₀ hr hf)).trans hsz

/-- Total-node corollary of the Pudlák–Impagliazzo Prover–Delayer lower bound. -/
theorem treeResolution_proverDelayer_totalSizeLowerBound [DecidableEq V] {F : CNFFormula V}
    (D : DelayerStrategy V) (k : ℕ)
    (hD : ∀ (m : ℕ) (ρ' : PartialRestriction V) (C : Clause V),
      C ∈ F → DelayerReachable D PartialRestriction.empty m ρ' →
      clauseFalsifiedBy C ρ' → k ≤ m)
    (T : TreeResolution F (∅ : Clause V)) : 2 ^ k ≤ T.size :=
  (treeResolution_proverDelayer_sizeLowerBound D k hD T).trans T.leafCount_le_size

end TreeResolutionSection

/-! ### Active-Variable Pullback of the Ben-Sasson–Wigderson Size–Width Theorem -/

section ActiveVarsBSW

variable {α : Type u}

private def liftLit {V : Finset α} (l : Literal { v : α // v ∈ V }) : Literal α :=
  ⟨l.var.1, l.polarity⟩

private theorem liftLit_injective {V : Finset α} : Function.Injective (liftLit (V := V)) := by
  rintro ⟨⟨v₁, h₁⟩, p₁⟩ ⟨⟨v₂, h₂⟩, p₂⟩ heq
  simp only [liftLit, Literal.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl

private def liftClause [DecidableEq α] {V : Finset α}
    (C : Clause { v : α // v ∈ V }) : Clause α := C.image liftLit

private def projClause [DecidableEq α] (V : Finset α) (C : Clause α) :
    Clause { v : α // v ∈ V } :=
  C.biUnion fun l ↦ if h : l.var ∈ V then {⟨⟨l.var, h⟩, l.polarity⟩} else ∅

private theorem mem_projClause [DecidableEq α] {V : Finset α} {C : Clause α}
    {m : Literal { v : α // v ∈ V }} : m ∈ projClause V C ↔ liftLit m ∈ C := by
  simp only [projClause, Finset.mem_biUnion]
  refine ⟨fun ⟨l, hl, hm⟩ ↦ ?_, fun hm ↦ ⟨liftLit m, hm, by simp [liftLit, m.var.2]⟩⟩
  by_cases hlv : l.var ∈ V
  · simp only [hlv, ↓reduceDIte, Finset.mem_singleton] at hm; subst hm; simpa [liftLit] using hl
  · simp [hlv] at hm

private theorem liftClause_projClause [DecidableEq α] {V : Finset α} {C : Clause α}
    (hCV : clauseVars C ⊆ V) : liftClause (projClause V C) = C := by
  ext l; simp only [liftClause, Finset.mem_image, mem_projClause]
  exact ⟨fun ⟨_, hm, h⟩ ↦ h ▸ hm, fun hl ↦
    ⟨⟨⟨l.var, hCV (mem_clauseVars.mpr ⟨l, hl, rfl⟩)⟩, l.polarity⟩, hl, rfl⟩⟩

private theorem card_projClause_eq [DecidableEq α] {V : Finset α} {C : Clause α}
    (hCV : clauseVars C ⊆ V) : (projClause V C).card = C.card :=
  (Finset.card_image_of_injective _ liftLit_injective).symm.trans
    (congrArg Finset.card (liftClause_projClause hCV))

private theorem isResolvent_liftClause [DecidableEq α] {V : Finset α}
    {C₁ C₂ R : Clause { v : α // v ∈ V }} {v : { v : α // v ∈ V }}
    (hR : IsResolvent C₁ C₂ v R) :
    IsResolvent (liftClause C₁) (liftClause C₂) v.1 (liftClause R) := by
  rcases (isResolvent_iff C₁ C₂ v R).mp hR with ⟨h1, h2, rfl⟩; rw [isResolvent_iff]
  refine ⟨Finset.mem_image.mpr ⟨⟨v, true⟩, h1, rfl⟩,
    Finset.mem_image.mpr ⟨⟨v, false⟩, h2, rfl⟩, ?_⟩
  rw [resolvent_apply, resolvent_apply]; ext l
  simp only [liftClause, Finset.mem_image, Finset.mem_union, Finset.mem_erase]
  exact ⟨fun ⟨m, hm, hEq⟩ ↦ hEq ▸ hm.elim (fun ⟨hn, h⟩ ↦ Or.inl ⟨fun e ↦ hn (liftLit_injective e),
      m, h, rfl⟩) (fun ⟨hn, h⟩ ↦ Or.inr ⟨fun e ↦ hn (liftLit_injective e), m, h, rfl⟩),
    fun h ↦ h.elim
      (fun ⟨hn, m, hm, hEq⟩ ↦ ⟨m, Or.inl ⟨fun e ↦ hn (hEq.symm.trans (congrArg liftLit e)), hm⟩,
        hEq⟩)
      (fun ⟨hn, m, hm, hEq⟩ ↦ ⟨m, Or.inr ⟨fun e ↦ hn (hEq.symm.trans (congrArg liftLit e)), hm⟩,
        hEq⟩)⟩

private theorem lift_refutation_from_subtype [DecidableEq α] {V : Finset α} {F : CNFFormula α}
    (hFV : ∀ C ∈ F, clauseVars C ⊆ V) (π : Refutation (F.image (projClause V))) :
    ∃ π' : Refutation F, π'.width = π.width := by
  let d : Derivation F := {
    steps := π.steps.map liftClause
    valid := fun i ↦ by
      have hi : i.1 < π.steps.length := by simpa using i.2
      rw [show (π.steps.map liftClause)[i] = liftClause (π.steps[i.1]'hi) from List.getElem_map _]
      rcases π.valid ⟨i.1, hi⟩ with hmem | ⟨j, k, v, hj, hk, hres⟩
      · rcases Finset.mem_image.mp hmem with ⟨C, hC, hEq⟩
        have hEq' : projClause V C = π.steps[i.1]'hi := hEq
        exact Or.inl (by rw [← hEq', liftClause_projClause (hFV C hC)]; exact hC)
      · have hj' : j.1 < (π.steps.map liftClause).length := by simp
        have hk' : k.1 < (π.steps.map liftClause).length := by simp
        refine Or.inr ⟨⟨j.1, hj'⟩, ⟨k.1, hk'⟩, v.1, hj, hk, ?_⟩
        change IsResolvent ((π.steps.map liftClause)[j.1]'hj')
          ((π.steps.map liftClause)[k.1]'hk') v.1 (liftClause (π.steps[i.1]'hi))
        simp only [List.getElem_map]; exact isResolvent_liftClause hres }
  refine ⟨⟨d, List.mem_map.mpr ⟨∅, π.empty_mem, by simp [liftClause]⟩⟩, ?_⟩
  rw [Derivation.width_apply, Derivation.width_apply]; congr 1; rw [List.map_map]
  exact List.map_congr_left fun C _ ↦ Finset.card_image_of_injective C liftLit_injective

private theorem project_refutation_to_subtype [DecidableEq α] {V : Finset α} {F : CNFFormula α}
    (π : Refutation F) : ∃ π' : Refutation (F.image (projClause V)), π'.size ≤ π.size := by
  let FV := F.image (projClause V)
  suffices h : ∀ (n : ℕ) (hn : n ≤ π.steps.length),
      ∃ d : Derivation FV, d.steps.length ≤ n ∧
        ∀ i (hi : i < n), ∃ D ∈ d.steps, D ⊆ projClause V (π.steps[i]'(lt_of_lt_of_le hi hn)) by
    rcases h π.steps.length le_rfl with ⟨d, hlen, hcov⟩
    rcases List.getElem_of_mem π.empty_mem with ⟨i₀, hi₀, hi₀_eq⟩
    rcases hcov i₀ hi₀ with ⟨D, hDm, hDs⟩
    have hD0 : D = ∅ := Finset.subset_empty.mp fun m hm ↦ by
      have := mem_projClause.mp (hDs hm); simp [hi₀_eq] at this
    exact ⟨⟨d, hD0 ▸ hDm⟩, by simpa [Derivation.size_eq_length] using hlen⟩
  intro n; induction n with
  | zero => intro _; exact ⟨⟨[], fun i ↦ Fin.elim0 i⟩, le_rfl, fun _ hi ↦ absurd hi (by omega)⟩
  | succ n ih =>
    intro hn; rcases ih (Nat.le_of_succ_le hn) with ⟨d, hlen, hcov⟩
    have hn_lt : n < π.steps.length := hn; let C := π.steps[n]'hn_lt
    have keep : (∃ D ∈ d.steps, D ⊆ projClause V C) →
        ∃ d' : Derivation FV, d'.steps.length ≤ n + 1 ∧ ∀ i (hi : i < n + 1),
          ∃ D ∈ d'.steps, D ⊆ projClause V (π.steps[i]'(lt_of_lt_of_le hi hn)) := fun hc ↦
      ⟨d, by omega, fun i hi ↦ if hin : i < n then hcov i hin else by
        have : i = n := by omega
        subst this; exact hc⟩
    have push : ∀ (Dnew : Clause { v : α // v ∈ V }), Dnew ⊆ projClause V C →
        (Dnew ∈ FV ∨ ∃ (j₀ k₀ : Fin d.steps.length) (v₀ : { v : α // v ∈ V }),
          IsResolvent d.steps[j₀] d.steps[k₀] v₀ Dnew) →
        ∃ d' : Derivation FV, d'.steps.length ≤ n + 1 ∧ ∀ i (hi : i < n + 1),
          ∃ D ∈ d'.steps, D ⊆ projClause V (π.steps[i]'(lt_of_lt_of_le hi hn)) :=
      fun Dnew hsub hval ↦ ⟨derivationSnoc d Dnew hval, by simp [derivationSnoc]; omega,
        fun i hi ↦ if hin : i < n then
          let ⟨D, hDm, hDs⟩ := hcov i hin; ⟨D, by simp [derivationSnoc, hDm], hDs⟩
        else by
          have : i = n := by omega
          subst this; exact ⟨Dnew, by simp [derivationSnoc], hsub⟩⟩
    rcases π.valid ⟨n, hn_lt⟩ with hmem | ⟨j, k, v, hj, hk, hres⟩
    · exact push (projClause V C) Finset.Subset.rfl (Or.inl (Finset.mem_image.mpr ⟨C, hmem, rfl⟩))
    · rcases hcov j.1 hj with ⟨D₁, hD₁m, hD₁s⟩; rcases hcov k.1 hk with ⟨D₂, hD₂m, hD₂s⟩
      rcases (isResolvent_iff _ _ _ _).mp hres with ⟨_, _, hReq⟩
      have hReq' : C =
        (π.steps[j.1]'j.2).erase ⟨v, true⟩ ∪ (π.steps[k.1]'k.2).erase ⟨v, false⟩ := by
        simpa [resolvent_apply] using hReq
      by_cases hvV : v ∈ V
      · let v' : { v : α // v ∈ V } := ⟨v, hvV⟩
        by_cases h1 : (⟨v', true⟩ : Literal { v : α // v ∈ V }) ∈ D₁
        · by_cases h2 : (⟨v', false⟩ : Literal { v : α // v ∈ V }) ∈ D₂
          · rcases List.getElem_of_mem hD₁m with ⟨j', hj', hj'_eq⟩
            rcases List.getElem_of_mem hD₂m with ⟨k', hk', hk'_eq⟩
            refine push (resolvent D₁ D₂ v') (fun m hm ↦ ?_)
              (Or.inr ⟨⟨j', hj'⟩, ⟨k', hk'⟩, v', (isResolvent_iff _ _ _ _).mpr
                ⟨hj'_eq.symm ▸ h1, hk'_eq.symm ▸ h2, by
                  change resolvent D₁ D₂ v' = resolvent (d.steps[j']'hj') (d.steps[k']'hk') v'
                  rw [hj'_eq, hk'_eq]⟩⟩)
            rw [resolvent_apply, Finset.mem_union] at hm; rw [mem_projClause, hReq',
              Finset.mem_union]
            exact hm.elim (fun hm₁ ↦ let ⟨hn, h⟩ := Finset.mem_erase.mp hm₁
                Or.inl (Finset.mem_erase.mpr ⟨fun e ↦ hn (liftLit_injective e),
                  mem_projClause.mp (hD₁s h)⟩))
              (fun hm₂ ↦ let ⟨hn, h⟩ := Finset.mem_erase.mp hm₂
                Or.inr (Finset.mem_erase.mpr ⟨fun e ↦ hn (liftLit_injective e),
                  mem_projClause.mp (hD₂s h)⟩))
          · exact keep ⟨D₂, hD₂m, fun m hm ↦ by
              rw [mem_projClause, hReq']
              exact Finset.mem_union_right _ (Finset.mem_erase.mpr
                ⟨fun e ↦ h2 ((liftLit_injective e : m =
                  ⟨v', false⟩) ▸ hm), mem_projClause.mp (hD₂s hm)⟩)⟩
        · exact keep ⟨D₁, hD₁m, fun m hm ↦ by
            rw [mem_projClause, hReq']
            exact Finset.mem_union_left _ (Finset.mem_erase.mpr
              ⟨fun e ↦ h1 ((liftLit_injective e : m =
                ⟨v', true⟩) ▸ hm), mem_projClause.mp (hD₁s hm)⟩)⟩
      · exact keep ⟨D₁, hD₁m, fun m hm ↦ by
          rw [mem_projClause, hReq']
          exact Finset.mem_union_left _ (Finset.mem_erase.mpr
            ⟨fun e ↦ hvV (by
              have heqv : m.var.1 = v := congrArg Literal.var e
              exact heqv ▸ m.var.2), mem_projClause.mp (hD₁s hm)⟩)⟩

private theorem exp_sq_div_mono {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 < d) :
    Real.exp (a ^ 2 / d) ≤ Real.exp (b ^ 2 / d) :=
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) hd.le)

/-- Active-variable Ben-Sasson–Wigderson size–width lower bound over a nonempty variable set `V`. -/
theorem benSasson_wigderson_size_width_activeVars [DecidableEq α] {V : Finset α}
    (hV : 1 ≤ V.card) {F : CNFFormula α} (hFV : ∀ C ∈ F, clauseVars C ⊆ V)
    (hNT : ∀ C ∈ F, ¬ IsTautology C) (hRef : Nonempty (Refutation F)) :
    Real.exp ((max ((minRefutationWidth F : ℝ) - (maxClauseWidth F : ℝ) - 2) 0) ^ 2 /
      (18 * (V.card : ℝ))) ≤ (minRefutationSize F : ℝ) := by
  let FV : CNFFormula { v : α // v ∈ V } := F.image (projClause V)
  have hcard : 1 ≤ Fintype.card { v : α // v ∈ V } := by simpa using hV
  have hNT_V : ∀ D ∈ FV, ¬ IsTautology D := fun D hD hT ↦ by
    rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
    rcases (isTautology_iff _).mp hT with ⟨v, hv1, hv2⟩
    exact hNT C hC ((isTautology_iff C).mpr ⟨v.1, mem_projClause.mp hv1, mem_projClause.mp hv2⟩)
  rcases exists_refutation_size_eq hRef with ⟨π₀, hπ₀_size⟩
  rcases project_refutation_to_subtype (V := V) π₀ with ⟨πV, hπV_size⟩
  have hS_le : minRefutationSize FV ≤ minRefutationSize F :=
    (minRefutationSize_le πV).trans (hπV_size.trans hπ₀_size.le)
  have hW_le : minRefutationWidth F ≤ minRefutationWidth FV := by
    rcases exists_refutation_width_eq ⟨πV⟩ with ⟨πW, hπW⟩
    rcases lift_refutation_from_subtype hFV πW with ⟨π', hπ'⟩
    exact (minRefutationWidth_le π').trans (by rw [hπ', hπW])
  have hmax_eq : maxClauseWidth FV = maxClauseWidth F := le_antisymm
    (maxClauseWidth_le_iff.mpr fun D hD ↦ by
      rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
      rw [card_projClause_eq (hFV C hC)]; exact card_le_maxClauseWidth hC)
    (maxClauseWidth_le_iff.mpr fun C hC ↦ by
      rw [← card_projClause_eq (hFV C hC)]
      exact card_le_maxClauseWidth (Finset.mem_image.mpr ⟨C, hC, rfl⟩))
  have hbsw := benSasson_wigderson_size_width hcard hNT_V ⟨πV⟩
  have hcardR : (Fintype.card { v : α // v ∈ V } : ℝ) = (V.card : ℝ) := by simp
  rw [hcardR, hmax_eq] at hbsw
  have hWR : (minRefutationWidth F : ℝ) ≤ (minRefutationWidth FV : ℝ) := Nat.cast_le.mpr hW_le
  have hSR : (minRefutationSize FV : ℝ) ≤ (minRefutationSize F : ℝ) := Nat.cast_le.mpr hS_le
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
  exact ((exp_sq_div_mono (le_max_right _ _) (max_le_max_right 0 (by linarith))
    (by positivity)).trans hbsw).trans hSR

end ActiveVarsBSW

/-! ### Graph Pigeonhole Principle and Resolution Width/Size Lower Bounds -/

section GraphPigeonhole

/-- Pigeon clause asserting pigeon `i` enters at least one hole in `G i`. -/
def pigeonClause {m n : ℕ} (G : Fin m → Finset (Fin n)) (i : Fin m) : Clause (Fin m × Fin n) :=
  (G i).image (fun j ↦ (⟨(i, j), true⟩ : Literal (Fin m × Fin n)))

theorem pigeonClause_def {m n : ℕ} (G : Fin m → Finset (Fin n)) (i : Fin m) :
    pigeonClause G i = (G i).image (fun j ↦ (⟨(i, j), true⟩ : Literal (Fin m × Fin n))) := by rfl

@[simp] theorem mem_pigeonClause {m n : ℕ} {G : Fin m → Finset (Fin n)} {i : Fin m}
    {l : Literal (Fin m × Fin n)} :
    l ∈ pigeonClause G i ↔ ∃ j ∈ G i, (⟨(i, j), true⟩ : Literal (Fin m × Fin n)) = l := by
  simp [pigeonClause]

@[simp] theorem card_pigeonClause {m n : ℕ} (G : Fin m → Finset (Fin n)) (i : Fin m) :
    (pigeonClause G i).card = (G i).card :=
  Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (congrArg Literal.var h)).2

/-- Hole clause asserting distinct pigeons `i₁, i₂` cannot both occupy hole `j`. -/
def holeClause {m n : ℕ} (i₁ i₂ : Fin m) (j : Fin n) : Clause (Fin m × Fin n) :=
  {⟨(i₁, j), false⟩, ⟨(i₂, j), false⟩}

theorem holeClause_def {m n : ℕ} (i₁ i₂ : Fin m) (j : Fin n) :
    holeClause i₁ i₂ j = {⟨(i₁, j), false⟩, ⟨(i₂, j), false⟩} := by rfl

@[simp] theorem mem_holeClause {m n : ℕ} {i₁ i₂ : Fin m} {j : Fin n}
    {l : Literal (Fin m × Fin n)} :
    l ∈ holeClause i₁ i₂ j ↔ l = ⟨(i₁, j), false⟩ ∨ l = ⟨(i₂, j), false⟩ := by simp [holeClause]

/-- Graph pigeonhole CNF formula `G-PHP` associated with `G : Fin m → Finset (Fin n)`. -/
def graphPigeonholeCNF {m n : ℕ} (G : Fin m → Finset (Fin n)) : CNFFormula (Fin m × Fin n) :=
  (Finset.univ.image (pigeonClause G)) ∪
    (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) ×ˢ
      (Finset.univ : Finset (Fin n))).filter
      (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.2 ∈ G t.1 ∧ t.2.2 ∈ G t.2.1)).image
      (fun t ↦ holeClause t.1 t.2.1 t.2.2)

theorem graphPigeonholeCNF_def {m n : ℕ} (G : Fin m → Finset (Fin n)) :
    graphPigeonholeCNF G =
      (Finset.univ.image (pigeonClause G)) ∪
        (((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) ×ˢ
          (Finset.univ : Finset (Fin n))).filter
          (fun t ↦ t.1 ≠ t.2.1 ∧ t.2.2 ∈ G t.1 ∧ t.2.2 ∈ G t.2.1)).image
          (fun t ↦ holeClause t.1 t.2.1 t.2.2) := by rfl

/-- Complete pigeonhole principle `PHP_n^{n+1}`. -/
def completePigeonholeCNF (n : ℕ) : CNFFormula (Fin (n + 1) × Fin n) :=
  graphPigeonholeCNF (fun _ : Fin (n + 1) ↦ (Finset.univ : Finset (Fin n)))

theorem completePigeonholeCNF_def (n : ℕ) :
    completePigeonholeCNF n =
      graphPigeonholeCNF (fun _ : Fin (n + 1) ↦ (Finset.univ : Finset (Fin n))) := by rfl

/-- Unique-neighbor boundary of pigeon subset `I` in bipartite graph `G`. -/
def uniqueBoundary {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m)) : Finset (Fin n) :=
  (I.biUnion G).filter (fun j ↦ (I.filter (fun i ↦ j ∈ G i)).card = 1)

theorem uniqueBoundary_def {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    uniqueBoundary G I =
      (I.biUnion G).filter (fun j ↦ (I.filter (fun i ↦ j ∈ G i)).card = 1) := by rfl

@[simp] theorem mem_uniqueBoundary {m n : ℕ} {G : Fin m → Finset (Fin n)} {I : Finset (Fin m)}
    {j : Fin n} :
    j ∈ uniqueBoundary G I ↔ j ∈ I.biUnion G ∧ (I.filter (fun i ↦ j ∈ G i)).card = 1 := by
  simp [uniqueBoundary]

theorem pigeonClause_mem_graphPigeonholeCNF {m n : ℕ} (G : Fin m → Finset (Fin n)) (i : Fin m) :
    pigeonClause G i ∈ graphPigeonholeCNF G :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem holeClause_mem_graphPigeonholeCNF {m n : ℕ} (G : Fin m → Finset (Fin n))
    {i₁ i₂ : Fin m} {j : Fin n} (hne : i₁ ≠ i₂) (h₁ : j ∈ G i₁) (h₂ : j ∈ G i₂) :
    holeClause i₁ i₂ j ∈ graphPigeonholeCNF G :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i₁, i₂, j), by simp [hne, h₁, h₂], rfl⟩)

/-- Every clause of `graphPigeonholeCNF G` is non-tautological. -/
theorem graphPigeonholeCNF_not_isTautology {m n : ℕ} (G : Fin m → Finset (Fin n)) :
    ∀ C ∈ graphPigeonholeCNF G, ¬ IsTautology C := by
  intro C hC hT; rcases (isTautology_iff C).mp hT with ⟨v, hv1, hv2⟩
  rcases Finset.mem_union.mp hC with hp | hh
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases mem_pigeonClause.mp hv2 with ⟨_, _, hEq⟩
    exact Bool.noConfusion (congrArg Literal.polarity hEq)
  · rcases Finset.mem_image.mp hh with ⟨⟨i₁, i₂, j⟩, _, rfl⟩
    rcases mem_holeClause.mp hv1 with hEq | hEq <;>
      exact Bool.noConfusion (congrArg Literal.polarity hEq)

/-- Every clause of `graphPigeonholeCNF G` uses only edge variables `(i, j)` with `j ∈ G i`. -/
theorem graphPigeonholeCNF_clauseVars_subset {m n : ℕ} (G : Fin m → Finset (Fin n)) :
    ∀ C ∈ graphPigeonholeCNF G,
      clauseVars C ⊆ Finset.univ.biUnion (fun i : Fin m ↦ (G i).image (fun j ↦ (i, j))) := by
  intro C hC v hv; rcases mem_clauseVars.mp hv with ⟨l, hl, rfl⟩
  rcases Finset.mem_union.mp hC with hp | hh
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    rcases mem_pigeonClause.mp hl with ⟨j, hj, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
  · rcases Finset.mem_image.mp hh with ⟨⟨i₁, i₂, j⟩, ht, rfl⟩
    have ht' := (Finset.mem_filter.mp ht).2
    rcases mem_holeClause.mp hl with rfl | rfl
    · exact Finset.mem_biUnion.mpr ⟨i₁, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, ht'.2.1, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨i₂, Finset.mem_univ _, Finset.mem_image.mpr ⟨j, ht'.2.2, rfl⟩⟩

private theorem card_edgeVars_eq {m n : ℕ} (G : Fin m → Finset (Fin n)) :
    (Finset.univ.biUnion (fun i : Fin m ↦ (G i).image (fun j ↦ (i, j)))).card =
      ∑ i : Fin m, (G i).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
  · intro i₁ _ i₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq⟩; exact hne (Prod.mk.inj hEq).1.symm

/-- Whenever `n < m`, `graphPigeonholeCNF G` is unsatisfiable. -/
theorem graphPigeonholeCNF_unsatisfiable {m n : ℕ} (G : Fin m → Finset (Fin n)) (hnm : n < m) :
    ¬ IsSatisfiable (graphPigeonholeCNF G) := by
  intro hsat; rcases (isSatisfiable_iff _).mp hsat with ⟨σ, hσ⟩
  have hpig : ∀ i : Fin m, ∃ j ∈ G i, σ (i, j) = true := fun i ↦ by
    rcases (evalClause_eq_true_iff _ _).mp
        ((satisfies_iff _ _).mp hσ _ (pigeonClause_mem_graphPigeonholeCNF G i)) with ⟨_, hl, hval⟩
    rcases mem_pigeonClause.mp hl with ⟨j, hj, rfl⟩; exact ⟨j, hj, by simpa using hval⟩
  choose f hfG hftrue using hpig
  have hinj : Function.Injective f := fun i₁ i₂ heq ↦ by_contra fun hne ↦ by
    rcases (evalClause_eq_true_iff _ _).mp ((satisfies_iff _ _).mp hσ _
        (holeClause_mem_graphPigeonholeCNF G hne (hfG i₁) (heq ▸ hfG i₂))) with ⟨_, hl, hval⟩
    rcases mem_holeClause.mp hl with rfl | rfl <;> simp [hftrue i₁, heq ▸ hftrue i₂] at hval
  have := Fintype.card_le_of_injective f hinj; simp only [Fintype.card_fin] at this; omega

/-- Concrete non-vacuity: `PHP_n^{n+1}` is unsatisfiable for every `n : ℕ`. -/
theorem completePigeonholeCNF_unsatisfiable (n : ℕ) :
    ¬ IsSatisfiable (completePigeonholeCNF n) :=
  graphPigeonholeCNF_unsatisfiable _ (Nat.lt_succ_self n)

/-- Every Resolution refutation of `PHP_n^{n+1}` has width at least `n`. -/
theorem completePigeonholeCNF_minRefutationWidth (n : ℕ) :
    n ≤ minRefutationWidth (completePigeonholeCNF n) := by
  rcases exists_refutation_width_eq
      (nonempty_refutation_iff_not_isSatisfiable.mpr (completePigeonholeCNF_unsatisfiable n))
    with ⟨π, hπ⟩
  rw [← hπ]; by_contra hlt
  have hall : ∀ k (hk : k < π.steps.length),
      evalClause (π.steps[k]'hk) (fun _ ↦ false) = true := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rcases π.valid ⟨k, hk⟩ with hax | ⟨j, l, v, hj, hl, hres⟩
      · rcases Finset.mem_union.mp hax with hp | hh
        · rcases Finset.mem_image.mp hp with ⟨i, _, hi_eq⟩
          have hi_eq' : pigeonClause (fun _ : Fin (n + 1) ↦ (Finset.univ : Finset (Fin n))) i =
              π.steps[k]'hk := hi_eq
          have hcard : (π.steps[k]'hk).card = n := by rw [← hi_eq', card_pigeonClause]; simp
          have := π.card_le_width_of_mem (List.getElem_mem hk); omega
        · rcases Finset.mem_image.mp hh with ⟨⟨i₁, i₂, j⟩, _, hj_eq⟩
          have hj_eq' : holeClause i₁ i₂ j = π.steps[k]'hk := hj_eq
          rw [← hj_eq', evalClause_eq_true_iff]
          exact ⟨⟨(i₁, j), false⟩, mem_holeClause.mpr (Or.inl rfl), by simp⟩
      · exact evalClause_of_isResolvent (ih j.1 hj j.2) (ih l.1 hl l.2) hres
  rcases List.getElem_of_mem π.empty_mem with ⟨i, hi, hi_eq⟩
  have := hall i hi; simp [hi_eq] at this

private noncomputable def phpDelayer (n : ℕ) : DelayerStrategy (Fin (n + 1) × Fin n) where
  respond ρ v := by
    classical
    exact if (∃ j', ρ.assign (v.1, j') = some true) ∨ (∃ i', ρ.assign (i', v.2) = some true)
      then some false else none

private def IsPartialMatching {n : ℕ} (ρ : PartialRestriction (Fin (n + 1) × Fin n)) : Prop :=
  ∀ p₁ p₂, ρ.assign p₁ = some true → ρ.assign p₂ = some true →
    (p₁.1 = p₂.1 ∨ p₁.2 = p₂.2) → p₁ = p₂

private noncomputable def phpCovered {n : ℕ} (ρ : PartialRestriction (Fin (n + 1) × Fin n))
    (i : Fin (n + 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j : Fin n ↦
    (∃ i', ρ.assign (i', j) = some true) ∨ ρ.assign (i, j) = some false)

private theorem phpDelayer_invariant (n : ℕ)
    {ρ₁ ρ₂ : PartialRestriction (Fin (n + 1) × Fin n)} {m : ℕ}
    (hreach : DelayerReachable (phpDelayer n) ρ₁ m ρ₂) (hpm : IsPartialMatching ρ₁) :
    IsPartialMatching ρ₂ ∧ (∀ v b, ρ₁.assign v = some b → ρ₂.assign v = some b) ∧
    (∀ i : Fin (n + 1), (∀ j : Fin n, ρ₂.assign (i, j) ≠ some true) →
      (phpCovered ρ₂ i).card ≤ (phpCovered ρ₁ i).card + m) := by
  classical
  have hsm : ∀ {ρ : PartialRestriction (Fin (n + 1) × Fin n)} {v b}, ρ.assign v = none →
      ∀ w c, ρ.assign w = some c → (ρ.set v b).assign w = some c := fun {_ v _} hu w c hw ↦ by
    simpa [show w ≠ v from fun h ↦ by simp [h, hu] at hw] using hw
  have hpmF : ∀ {ρ : PartialRestriction (Fin (n + 1) × Fin n)} {v}, IsPartialMatching ρ →
      IsPartialMatching (ρ.set v false) := fun {_ v} h p₁ p₂ h₁ h₂ ↦
    h p₁ p₂ (by simpa [show p₁ ≠ v from fun e ↦ by simp [e] at h₁] using h₁)
      (by simpa [show p₂ ≠ v from fun e ↦ by simp [e] at h₂] using h₂)
  induction hreach with
  | refl _ => exact ⟨hpm, fun _ _ h ↦ h, fun _ _ ↦ by omega⟩
  | @force ρ _ v b k hunset hresp _ ih =>
    have hc : (∃ j', ρ.assign (v.1, j') = some true) ∨ (∃ i', ρ.assign (i', v.2) = some true) := by
      dsimp [phpDelayer] at hresp; split_ifs at hresp with h; exact h
    obtain rfl : b = false := by
      dsimp [phpDelayer] at hresp; simp only [hc, ↓reduceIte, Option.some.injEq] at hresp
      exact hresp.symm
    rcases ih (hpmF hpm) with ⟨hpm2, hmono, hpot⟩
    refine ⟨hpm2, fun w c hw ↦ hmono w c (hsm hunset w c hw), fun i hi ↦
      (hpot i hi).trans (Nat.add_le_add_right (Finset.card_le_card fun j hj ↦ ?_) k)⟩
    simp only [phpCovered, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨i', hi'⟩ | hf
    · exact Or.inl ⟨i', by simpa [show (i', j) ≠ v from fun h ↦ by simp [h] at hi'] using hi'⟩
    · by_cases hv : (i, j) = v
      · cases v; rcases Prod.mk.inj hv with ⟨rfl, rfl⟩
        exact hc.elim (fun ⟨j', hj'⟩ ↦ absurd (hmono _ true (hsm hunset _ _ hj')) (hi j')) Or.inl
      · exact Or.inr (by simpa [hv] using hf)
  | @defer ρ _ v b k hunset hresp _ ih =>
    have hnone : ¬ ((∃ j', ρ.assign (v.1, j') = some true) ∨
        (∃ i', ρ.assign (i', v.2) = some true)) := by
      dsimp [phpDelayer] at hresp; split_ifs at hresp with h; exact h
    push Not at hnone
    have hpm' : IsPartialMatching (ρ.set v b) := by
      cases b with
      | false => exact hpmF hpm
      | true =>
        intro p₁ p₂ h₁ h₂ hsh; by_cases hv1 : p₁ = v <;> by_cases hv2 : p₂ = v
        · exact hv1.trans hv2.symm
        · exact (hsh.elim
            (fun h ↦ hnone.1 p₂.2 (by subst hv1; rw [h]; simpa [hv2] using h₂))
            (fun h ↦ hnone.2 p₂.1 (by subst hv1; rw [h]; simpa [hv2] using h₂))).elim
        · exact (hsh.elim
            (fun h ↦ hnone.1 p₁.2 (by subst hv2; rw [← h]; simpa [hv1] using h₁))
            (fun h ↦ hnone.2 p₁.1 (by subst hv2; rw [← h]; simpa [hv1] using h₁))).elim
        · exact hpm p₁ p₂ (by simpa [hv1] using h₁) (by simpa [hv2] using h₂) hsh
    rcases ih hpm' with ⟨hpm2, hmono, hpot⟩
    refine ⟨hpm2, fun w c hw ↦ hmono w c (hsm hunset w c hw), fun i hi ↦ ?_⟩
    have hsub : phpCovered (ρ.set v b) i ⊆ insert v.2 (phpCovered ρ i) := fun j hj ↦ by
      by_cases hjv : j = v.2
      · exact hjv ▸ Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem ?_
        simp only [phpCovered, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hne : ∀ i', (i', j) ≠ v := fun _ h ↦ hjv (congrArg Prod.snd h)
        exact hj.elim (fun ⟨i', hi'⟩ ↦ Or.inl ⟨i', by simpa [hne i'] using hi'⟩)
          (fun hf ↦ Or.inr (by simpa [hne i] using hf))
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _); have := hpot i hi; omega

/-- Exponential `2 ^ n` tree-like Resolution leaf lower bound for `PHP_n^{n+1}`. -/
theorem completePigeonholeCNF_treeResolution_sizeLowerBound (n : ℕ)
    (T : TreeResolution (completePigeonholeCNF n) (∅ : Clause (Fin (n + 1) × Fin n))) :
    2 ^ n ≤ T.leafCount := by
  classical
  refine treeResolution_proverDelayer_sizeLowerBound (phpDelayer n) n
    (fun m ρ' C hC hr hf ↦ ?_) T
  rcases phpDelayer_invariant n hr (fun _ _ h ↦ by simp at h) with ⟨hpm, _, hpot⟩
  have hassign : ∀ (p : Fin (n + 1) × Fin n) (b : Bool),
      ρ'.evalLit ⟨p, b⟩ = some false → ρ'.assign p = some (!b) := fun p b ho ↦ by
    cases ha : ρ'.assign p with
    | none => simp [PartialRestriction.evalLit_apply, ha] at ho
    | some c => cases c <;> cases b <;> simp [PartialRestriction.evalLit_apply, ha] at ho ⊢
  rcases Finset.mem_union.mp hC with hpig | hhole
  · rcases Finset.mem_image.mp hpig with ⟨i, _, rfl⟩
    have hall : ∀ j : Fin n, ρ'.assign (i, j) = some false := fun j ↦
      hassign (i, j) true (hf _ (mem_pigeonClause.mpr ⟨j, Finset.mem_univ _, rfl⟩))
    have hb := hpot i (fun j h ↦ by simp [hall j] at h)
    rw [show phpCovered ρ' i = Finset.univ from by ext j; simp [phpCovered, hall j],
      show phpCovered PartialRestriction.empty i = ∅ from by ext j; simp [phpCovered]] at hb
    simpa using hb
  · rcases Finset.mem_image.mp hhole with ⟨⟨i₁, i₂, j⟩, ht, rfl⟩
    exact absurd (congrArg Prod.fst (hpm (i₁, j) (i₂, j)
      (hassign _ false (hf _ (mem_holeClause.mpr (Or.inl rfl))))
      (hassign _ false (hf _ (mem_holeClause.mpr (Or.inr rfl)))) (Or.inr rfl)))
      (Finset.mem_filter.mp ht).2.1

/-- Unique-neighbor boundary inequality: `2 |N(I)| ≤ |∂₁(I)| + ∑_{i ∈ I} deg(i)`. -/
theorem boundary_card_ge_two_mul_neighbor_sub {m n : ℕ} (G : Fin m → Finset (Fin n))
    (I : Finset (Fin m)) :
    2 * (I.biUnion G).card ≤ (uniqueBoundary G I).card + ∑ i ∈ I, (G i).card := by
  have hd : ∑ i ∈ I, (G i).card = ∑ j ∈ I.biUnion G, (I.filter (fun i ↦ j ∈ G i)).card := by
    calc ∑ i ∈ I, (G i).card
        = ∑ i ∈ I, ∑ j ∈ I.biUnion G, (if j ∈ G i then 1 else 0) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem G hi)]
      _ = ∑ j ∈ I.biUnion G, ∑ i ∈ I, (if j ∈ G i then 1 else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
  rw [hd, show (uniqueBoundary G I).card =
    ∑ j ∈ I.biUnion G, if (I.filter (fun i ↦ j ∈ G i)).card = 1 then 1 else 0 from by
      rw [Finset.sum_boole, Nat.cast_id]; rfl, ← Finset.sum_add_distrib]
  calc 2 * (I.biUnion G).card = ∑ _j ∈ I.biUnion G, 2 := by simp [Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
        rcases Finset.mem_biUnion.mp hj with ⟨i, hi, hji⟩
        have : 0 < (I.filter (fun i ↦ j ∈ G i)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hji⟩⟩
        split_ifs <;> omega

/-- Semantic satisfaction of pigeon clauses for `I` together with all hole clauses of `G`. -/
def SatisfiesSubset {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m))
    (σ : Fin m × Fin n → Bool) : Prop :=
  (∀ i ∈ I, evalClause (pigeonClause G i) σ = true) ∧
  (∀ i₁ i₂ j, i₁ ≠ i₂ → j ∈ G i₁ → j ∈ G i₂ → evalClause (holeClause i₁ i₂ j) σ = true)

theorem satisfiesSubset_def {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m)) :
    SatisfiesSubset G I =
      fun σ ↦ (∀ i ∈ I, evalClause (pigeonClause G i) σ = true) ∧
        (∀ i₁ i₂ j, i₁ ≠ i₂ → j ∈ G i₁ → j ∈ G i₂ →
          evalClause (holeClause i₁ i₂ j) σ = true) := by rfl

@[simp] theorem satisfiesSubset_iff {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m))
    (σ : Fin m × Fin n → Bool) :
    SatisfiesSubset G I σ ↔
      (∀ i ∈ I, evalClause (pigeonClause G i) σ = true) ∧
      (∀ i₁ i₂ j, i₁ ≠ i₂ → j ∈ G i₁ → j ∈ G i₂ →
        evalClause (holeClause i₁ i₂ j) σ = true) := by rfl

/-- Whether every assignment satisfying pigeon clauses for `I` and hole clauses satisfies `C`. -/
def SubsetImplies {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m))
    (C : Clause (Fin m × Fin n)) : Prop :=
  ∀ σ, SatisfiesSubset G I σ → evalClause C σ = true

theorem subsetImplies_def {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m))
    (C : Clause (Fin m × Fin n)) :
    SubsetImplies G I C = (∀ σ, SatisfiesSubset G I σ → evalClause C σ = true) := by rfl

@[simp] theorem subsetImplies_iff {m n : ℕ} (G : Fin m → Finset (Fin n)) (I : Finset (Fin m))
    (C : Clause (Fin m × Fin n)) :
    SubsetImplies G I C ↔ ∀ σ, SatisfiesSubset G I σ → evalClause C σ = true := by rfl

/-- Ben-Sasson–Wigderson matching complexity measure `μ_G(C)` for `graphPigeonholeCNF G`. -/
noncomputable def matchingComplexity {m n : ℕ} (G : Fin m → Finset (Fin n))
    (C : Clause (Fin m × Fin n)) : ℕ :=
  sInf { k : ℕ | ∃ I : Finset (Fin m), I.card = k ∧ SubsetImplies G I C }

theorem matchingComplexity_def {m n : ℕ} (G : Fin m → Finset (Fin n)) :
    matchingComplexity G =
      fun C ↦ sInf { k : ℕ | ∃ I : Finset (Fin m), I.card = k ∧ SubsetImplies G I C } := by rfl

private theorem exists_min_subset {m n : ℕ} (G : Fin m → Finset (Fin n)) (hnm : n < m)
    (C : Clause (Fin m × Fin n)) :
    ∃ I : Finset (Fin m), I.card = matchingComplexity G C ∧ SubsetImplies G I C := by
  refine Nat.sInf_mem (s := { k : ℕ | ∃ I : Finset (Fin m), I.card = k ∧ SubsetImplies G I C })
    ⟨m, Finset.univ, by simp, fun σ hσ ↦ False.elim (graphPigeonholeCNF_unsatisfiable G hnm
      ((isSatisfiable_iff _).mpr ⟨σ, (satisfies_iff _ _).mpr fun D hD ↦ ?_⟩))⟩
  rcases Finset.mem_union.mp hD with hp | hh
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hσ.1 i (Finset.mem_univ i)
  · rcases Finset.mem_image.mp hh with ⟨⟨i₁, i₂, j⟩, ht, rfl⟩
    simp only [Finset.mem_filter] at ht; exact hσ.2 i₁ i₂ j ht.2.1 ht.2.2.1 ht.2.2.2

private theorem matchingComplexity_resolve_le {m n : ℕ} (G : Fin m → Finset (Fin n)) (hnm : n < m)
    {C₁ C₂ R : Clause (Fin m × Fin n)} {v : Fin m × Fin n} (hR : IsResolvent C₁ C₂ v R) :
    matchingComplexity G R ≤ matchingComplexity G C₁ + matchingComplexity G C₂ := by
  rcases exists_min_subset G hnm C₁ with ⟨I₁, hI₁c, hI₁⟩
  rcases exists_min_subset G hnm C₂ with ⟨I₂, hI₂c, hI₂⟩
  exact (Nat.sInf_le (s := { k | ∃ I : Finset (Fin m), I.card = k ∧ SubsetImplies G I R })
    ⟨I₁ ∪ I₂, rfl, fun σ hσ ↦ evalClause_of_isResolvent
      (hI₁ σ ⟨fun i hi ↦ hσ.1 i (Finset.mem_union_left _ hi), hσ.2⟩)
      (hI₂ σ ⟨fun i hi ↦ hσ.1 i (Finset.mem_union_right _ hi), hσ.2⟩) hR⟩).trans
    ((Finset.card_union_le I₁ I₂).trans (by omega))

private theorem exists_satisfiesSubset_of_hall {m n : ℕ} (G : Fin m → Finset (Fin n))
    (I : Finset (Fin m)) (hHall : ∀ S ⊆ I, S.card ≤ (S.biUnion G).card) :
    ∃ σ : Fin m × Fin n → Bool, SatisfiesSubset G I σ := by
  classical
  have hsub : ∀ S : Finset I, S.card ≤ (S.biUnion (fun x : I ↦ G x.1)).card := fun S ↦ by
    let S' : Finset (Fin m) := S.map ⟨Subtype.val, Subtype.val_injective⟩
    rw [← show S'.biUnion G = S.biUnion (fun x : I ↦ G x.1) from by ext j; simp [S'],
      ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    exact hHall S' (fun x hx ↦ let ⟨a, _, ha⟩ := Finset.mem_map.mp hx; ha ▸ a.2)
  rcases (Finset.all_card_le_biUnion_card_iff_exists_injective (fun x : I ↦ G x.1)).mp hsub with
    ⟨f, hfinj, hfmem⟩
  refine ⟨fun p ↦ if h : p.1 ∈ I then decide (f ⟨p.1, h⟩ = p.2) else false,
    fun i hi ↦ (evalClause_eq_true_iff _ _).mpr ⟨⟨(i, f ⟨i, hi⟩), true⟩,
      mem_pigeonClause.mpr ⟨f ⟨i, hi⟩, hfmem ⟨i, hi⟩, rfl⟩, by simp [hi]⟩,
    fun i₁ i₂ j hne _ _ ↦ ?_⟩
  rw [evalClause_eq_true_iff]
  by_cases h1 : ∃ h : i₁ ∈ I, f ⟨i₁, h⟩ = j
  · rcases h1 with ⟨hi₁, hf₁⟩; refine ⟨⟨(i₂, j), false⟩, mem_holeClause.mpr (Or.inr rfl), ?_⟩
    by_cases hi₂ : i₂ ∈ I
    · simp [hi₂, show f ⟨i₂, hi₂⟩ ≠ j from fun hf₂ ↦
        hne (congrArg Subtype.val (hfinj (hf₁.trans hf₂.symm)))]
    · simp [hi₂]
  · refine ⟨⟨(i₁, j), false⟩, mem_holeClause.mpr (Or.inl rfl), ?_⟩
    by_cases hi₁ : i₁ ∈ I <;> simp_all

/-- Ben-Sasson–Wigderson Resolution width lower bound for `graphPigeonholeCNF G`. -/
theorem graphPigeonholeCNF_minRefutationWidth {m n r w : ℕ} (G : Fin m → Finset (Fin n))
    (hnm : n < m) (hr : 1 ≤ r)
    (hHall : ∀ I : Finset (Fin m), I.card ≤ r → ∀ S ⊆ I, S.card ≤ (S.biUnion G).card)
    (hBdry : ∀ I : Finset (Fin m), r / 2 < I.card ∧ I.card ≤ r →
      w ≤ (uniqueBoundary G I).card) :
    w ≤ minRefutationWidth (graphPigeonholeCNF G) := by
  classical
  rcases exists_refutation_width_eq
      (nonempty_refutation_iff_not_isSatisfiable.mpr (graphPigeonholeCNF_unsatisfiable G hnm))
    with ⟨π, hπ⟩
  rw [← hπ]
  have hempty_gt : r < matchingComplexity G (∅ : Clause (Fin m × Fin n)) := by
    rcases exists_min_subset G hnm ∅ with ⟨I, hIc, hI⟩; by_contra hle; push Not at hle
    rcases exists_satisfiesSubset_of_hall G I (hHall I (by omega)) with ⟨σ, hσ⟩
    have := hI σ hσ; simp at this
  have hax_le : ∀ C ∈ graphPigeonholeCNF G, matchingComplexity G C ≤ r := fun C hC ↦ by
    rcases Finset.mem_union.mp hC with hp | hh
    · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      have : matchingComplexity G (pigeonClause G i) ≤ 1 := Nat.sInf_le
        ⟨{i}, Finset.card_singleton i, fun σ hσ ↦ hσ.1 i (Finset.mem_singleton_self i)⟩; omega
    · rcases Finset.mem_image.mp hh with ⟨⟨i₁, i₂, j⟩, ht, rfl⟩
      simp only [Finset.mem_filter] at ht
      have h0 : matchingComplexity G (holeClause i₁ i₂ j) ≤ 0 := Nat.sInf_le
        ⟨∅, Finset.card_empty, fun σ hσ ↦ hσ.2 i₁ i₂ j ht.2.1 ht.2.2.1 ht.2.2.2⟩
      exact h0.trans (Nat.zero_le r)
  have hex : ∃ idx : ℕ, ∃ hidx : idx < π.steps.length,
      r < matchingComplexity G (π.steps[idx]'hidx) := by
    rcases List.getElem_of_mem π.empty_mem with ⟨i, hi, hi_eq⟩
    exact ⟨i, hi, hi_eq ▸ hempty_gt⟩
  obtain ⟨i₀, hi₀, hμi₀_gt, hmin⟩ :
      ∃ i₀, ∃ hi₀ : i₀ < π.steps.length,
        r < matchingComplexity G (π.steps[i₀]'hi₀) ∧
        ∀ j (hj : j < i₀), matchingComplexity G (π.steps[j]'(lt_trans hj hi₀)) ≤ r :=
    ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj ↦ by
      have hnot := Nat.find_min hex hj; push Not at hnot
      exact hnot (lt_trans hj (Nat.find_spec hex).1)⟩
  have hex_crit : ∃ C ∈ π.steps, r / 2 < matchingComplexity G C ∧ matchingComplexity G C ≤ r := by
    rcases π.valid ⟨i₀, hi₀⟩ with hax | ⟨j, k, v, hj, hk, hres⟩
    · have hax' : π.steps[i₀]'hi₀ ∈ graphPigeonholeCNF G := hax
      have := hax_le _ hax'; omega
    · have hsub : matchingComplexity G (π.steps[i₀]'hi₀) ≤
          matchingComplexity G (π.steps[j.1]'j.2) + matchingComplexity G (π.steps[k.1]'k.2) :=
        matchingComplexity_resolve_le G hnm hres
      have h1 := hmin j.1 hj; have h2 := hmin k.1 hk
      by_cases h1lo : r / 2 < matchingComplexity G (π.steps[j.1]'j.2)
      · exact ⟨π.steps[j.1]'j.2, List.getElem_mem j.2, h1lo, h1⟩
      · exact ⟨π.steps[k.1]'k.2, List.getElem_mem k.2, by omega, h2⟩
  rcases hex_crit with ⟨C, hCmem, hμlo, hμhi⟩
  rcases exists_min_subset G hnm C with ⟨I, hIc, hI⟩
  have hbd_sub : uniqueBoundary G I ⊆ C.image (fun l ↦ l.var.2) := fun j hj ↦ by
    rcases Finset.card_eq_one.mp (mem_uniqueBoundary.mp hj).2 with ⟨i, hi_eq⟩
    have hi_mem := Finset.mem_filter.mp (hi_eq ▸ Finset.mem_singleton_self i)
    have huniq : ∀ i' ∈ I, j ∈ G i' → i' = i := fun i' hi' hji' ↦
      Finset.mem_singleton.mp (hi_eq ▸ Finset.mem_filter.mpr ⟨hi', hji'⟩)
    by_contra hjnot
    have hnot : ¬ SubsetImplies G (I.erase i) C := fun himp ↦ by
      have : matchingComplexity G C ≤ (I.erase i).card := Nat.sInf_le ⟨I.erase i, rfl, himp⟩
      have := Finset.card_erase_lt_of_mem hi_mem.1; omega
    rw [subsetImplies_iff] at hnot; push Not at hnot; rcases hnot with ⟨σ, hσsat, hσnotC⟩
    let σ' : Fin m × Fin n → Bool := fun p ↦ if p.2 = j then decide (p.1 = i) else σ p
    have hCtrue := hI σ' ⟨fun i' hi' ↦ by
      rw [evalClause_eq_true_iff]; by_cases hi'eq : i' = i
      · exact ⟨⟨(i', j), true⟩, mem_pigeonClause.mpr ⟨j, hi'eq ▸ hi_mem.2, rfl⟩,
          by simp [σ', hi'eq]⟩
      · rcases (evalClause_eq_true_iff _ _).mp
            (hσsat.1 i' (Finset.mem_erase.mpr ⟨hi'eq, hi'⟩)) with ⟨_, hl, hle⟩
        rcases mem_pigeonClause.mp hl with ⟨j', hj', rfl⟩
        exact ⟨⟨(i', j'), true⟩, mem_pigeonClause.mpr ⟨j', hj', rfl⟩,
          by simpa [σ', show j' ≠ j from fun h ↦ hi'eq (huniq i' hi' (h ▸ hj'))] using hle⟩,
      fun i₁ i₂ j' hne h1 h2 ↦ by
      rw [evalClause_eq_true_iff]; by_cases hj' : j' = j
      · subst hj'; by_cases h1i : i₁ = i
        · exact ⟨⟨(i₂, j'), false⟩, mem_holeClause.mpr (Or.inr rfl),
            by simp [σ', show i₂ ≠ i by omega]⟩
        · exact ⟨⟨(i₁, j'), false⟩, mem_holeClause.mpr (Or.inl rfl), by simp [σ', h1i]⟩
      · rcases (evalClause_eq_true_iff _ _).mp (hσsat.2 i₁ i₂ j' hne h1 h2) with ⟨l, hl, hle⟩
        have hl2 : l.var.2 = j' := by rcases mem_holeClause.mp hl with rfl | rfl <;> rfl
        exact ⟨l, hl, by simpa [Literal.eval_apply, σ', hl2, hj'] using hle⟩⟩
    rcases (evalClause_eq_true_iff _ _).mp hCtrue with ⟨l, hl, hle⟩
    exact hσnotC ((evalClause_eq_true_iff C σ).mpr ⟨l, hl, by
      simpa [Literal.eval_apply, σ',
        show l.var.2 ≠ j from fun h ↦ hjnot (Finset.mem_image.mpr ⟨l, hl, h⟩)] using hle⟩)
  exact ((hBdry I ⟨hIc ▸ hμlo, hIc ▸ hμhi⟩).trans (Finset.card_le_card hbd_sub)).trans
    (Finset.card_image_le.trans (π.card_le_width_of_mem hCmem))

private theorem bsw_size_lower_of_width_bound {k W w N S πs : ℕ}
    (hN : 1 ≤ N) (hkw : k + 2 ≤ w) (hwW : w ≤ W) (hS : S ≤ πs)
    (hbsw : Real.exp ((max ((W : ℝ) - (k : ℝ) - 2) 0) ^ 2 / (18 * (N : ℝ))) ≤ (S : ℝ)) :
    Real.exp (((w : ℝ) - (k : ℝ) - 2) ^ 2 / (18 * (N : ℝ))) ≤ (πs : ℝ) := by
  have hkwR : (k : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hkw
  have hwWR : (w : ℝ) ≤ (W : ℝ) := Nat.cast_le.mpr hwW
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hSR : (S : ℝ) ≤ (πs : ℝ) := Nat.cast_le.mpr hS
  exact ((exp_sq_div_mono (by linarith) (le_trans (by linarith) (le_max_left _ _))
    (by positivity)).trans hbsw).trans hSR

/-- Exponential DAG Resolution size lower bound for the graph pigeonhole principle `G-PHP`. -/
theorem graphPigeonholeCNF_resolutionSize_lowerBound {m n r w : ℕ} (G : Fin m → Finset (Fin n))
    (hnm : n < m) (hr : 1 ≤ r)
    (hHall : ∀ I : Finset (Fin m), I.card ≤ r → ∀ S ⊆ I, S.card ≤ (S.biUnion G).card)
    (hBdry : ∀ I : Finset (Fin m), r / 2 < I.card ∧ I.card ≤ r →
      w ≤ (uniqueBoundary G I).card)
    (hw_gt : maxClauseWidth (graphPigeonholeCNF G) + 2 ≤ w)
    (π : Refutation (graphPigeonholeCNF G)) :
    Real.exp (((w : ℝ) - (maxClauseWidth (graphPigeonholeCNF G) : ℝ) - 2) ^ 2 /
      (18 * (∑ i : Fin m, (G i).card : ℝ))) ≤ (π.size : ℝ) := by
  let V : Finset (Fin m × Fin n) :=
    Finset.univ.biUnion (fun i : Fin m ↦ (G i).image (fun j ↦ (i, j)))
  have hVcard : V.card = ∑ i : Fin m, (G i).card := card_edgeVars_eq G
  have hVpos : 1 ≤ V.card := by
    let i₀ : Fin m := ⟨0, by omega⟩
    have h1 := hHall {i₀} (by simp; omega) {i₀} Finset.Subset.rfl
    simp only [Finset.card_singleton, Finset.singleton_biUnion] at h1
    rw [hVcard]
    exact h1.trans (Finset.single_le_sum (f := fun i : Fin m ↦ (G i).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  have hmain := bsw_size_lower_of_width_bound hVpos hw_gt
    (graphPigeonholeCNF_minRefutationWidth G hnm hr hHall hBdry) (minRefutationSize_le π)
    (benSasson_wigderson_size_width_activeVars hVpos
      (graphPigeonholeCNF_clauseVars_subset G) (graphPigeonholeCNF_not_isTautology G) ⟨π⟩)
  have hVR : (V.card : ℝ) = (∑ i : Fin m, (G i).card : ℝ) := by rw [hVcard, Nat.cast_sum]
  rwa [hVR] at hmain

end GraphPigeonhole

/-! ### Explicit Algebraic Family via Affine Planes over `ZMod p` -/

section AffinePlaneWitness

/-- Point-line incidence bipartite graph of `AG(2, p)`: `p^2 + p` affine lines and `p^2` points. -/
def affinePlaneGraph (p : ℕ) : Fin (p * p + p) → Finset (Fin (p * p)) := fun i ↦
  match finSumFinEquiv.symm i with
  | .inl ab =>
    let (a, b) := finProdFinEquiv.symm ab
    (Finset.univ : Finset (Fin p)).image fun x ↦
      finProdFinEquiv (x, ⟨(a.val * x.val + b.val) % p, Nat.mod_lt _ x.pos⟩)
  | .inr c => (Finset.univ : Finset (Fin p)).image fun y ↦ finProdFinEquiv (c, y)

theorem affinePlaneGraph_def (p : ℕ) :
    affinePlaneGraph p = fun i ↦
      match finSumFinEquiv.symm i with
      | .inl ab =>
        let (a, b) := finProdFinEquiv.symm ab
        (Finset.univ : Finset (Fin p)).image fun x ↦
          finProdFinEquiv (x, ⟨(a.val * x.val + b.val) % p, Nat.mod_lt _ x.pos⟩)
      | .inr c => (Finset.univ : Finset (Fin p)).image fun y ↦ finProdFinEquiv (c, y) := by rfl

private theorem affinePlaneGraph_card (p : ℕ) (i : Fin (p * p + p)) :
    (affinePlaneGraph p i).card = p := by
  unfold affinePlaneGraph; cases finSumFinEquiv.symm i with
  | inl ab =>
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).1]
    simp
  | inr c =>
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj (finProdFinEquiv.injective h)).2]
    simp

private theorem zmod_fin_eq {p : ℕ} {a b : Fin p} (h : (a.val : ZMod p) = (b.val : ZMod p)) :
    a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff' a.val b.val p).mp h
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hm; exact Fin.ext hm

private theorem affinePlaneGraph_inter_card_le_one {p : ℕ} (hp : Nat.Prime p)
    {i₁ i₂ : Fin (p * p + p)} (hne : i₁ ≠ i₂) :
    (affinePlaneGraph p i₁ ∩ affinePlaneGraph p i₂).card ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let eqOf (i : Fin (p * p + p)) (q : Fin (p * p)) : Prop :=
    let xy := finProdFinEquiv.symm q
    match finSumFinEquiv.symm i with
    | .inl ab =>
      let ab' := finProdFinEquiv.symm ab
      (xy.2.val : ZMod p) = (ab'.1.val : ZMod p) * xy.1.val + ab'.2.val
    | .inr c => xy.1 = c
  have heq : ∀ {i q}, q ∈ affinePlaneGraph p i → eqOf i q := fun {i q} h ↦ by
    dsimp only [eqOf]; unfold affinePlaneGraph at h; cases hs : finSumFinEquiv.symm i with
    | inl ab =>
      simp only [hs, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with ⟨x, rfl⟩; simp [ZMod.natCast_mod]
    | inr c =>
      simp only [hs, Finset.mem_image, Finset.mem_univ, true_and] at h
      rcases h with ⟨y, rfl⟩; simp
  rw [Finset.card_le_one]; intro q₁ hq₁ q₂ hq₂
  rcases Finset.mem_inter.mp hq₁ with ⟨h11, h12⟩; rcases Finset.mem_inter.mp hq₂ with ⟨h21, h22⟩
  have e11 := heq h11; have e12 := heq h12; have e21 := heq h21; have e22 := heq h22
  dsimp only [eqOf] at e11 e12 e21 e22
  cases hi₁ : finSumFinEquiv.symm i₁ with
  | inl ab₁ => cases hi₂ : finSumFinEquiv.symm i₂ with
    | inl ab₂ =>
      simp only [hi₁, hi₂] at e11 e12 e21 e22
      let p₁ := finProdFinEquiv.symm ab₁; let p₂ := finProdFinEquiv.symm ab₂
      let xy₁ := finProdFinEquiv.symm q₁; let xy₂ := finProdFinEquiv.symm q₂
      have hdiff :
          ((p₁.1.val : ZMod p) - p₂.1.val) * ((xy₁.1.val : ZMod p) - xy₂.1.val) = 0 := by
        linear_combination (e12 - e11) - (e22 - e21)
      rcases mul_eq_zero.mp hdiff with hsl | hxeq
      · have ha : p₁.1 = p₂.1 := zmod_fin_eq (sub_eq_zero.mp hsl)
        have hb : p₁.2 = p₂.2 := zmod_fin_eq (by
          linear_combination (e12 - e11) - sub_eq_zero.mp hsl * (xy₁.1.val : ZMod p))
        have hab := finProdFinEquiv.symm.injective (Prod.ext ha hb)
        exact absurd (finSumFinEquiv.symm.injective (hi₁.trans (hab ▸ hi₂.symm))) hne
      · have hx : xy₁.1 = xy₂.1 := zmod_fin_eq (sub_eq_zero.mp hxeq)
        exact finProdFinEquiv.symm.injective (Prod.ext hx (zmod_fin_eq (by rw [e11, e21, hx])))
    | inr c₂ =>
      simp only [hi₁, hi₂] at e11 e12 e21 e22
      exact finProdFinEquiv.symm.injective (Prod.ext (e12.trans e22.symm)
        (zmod_fin_eq (by rw [e11, e21, e12, e22])))
  | inr c₁ => cases hi₂ : finSumFinEquiv.symm i₂ with
    | inl ab₂ =>
      simp only [hi₁, hi₂] at e11 e12 e21 e22
      exact finProdFinEquiv.symm.injective (Prod.ext (e11.trans e21.symm)
        (zmod_fin_eq (by rw [e12, e22, e11, e21])))
    | inr c₂ =>
      simp only [hi₁, hi₂] at e11 e12
      exact absurd (finSumFinEquiv.symm.injective (hi₁.trans ((e11.symm.trans e12) ▸ hi₂.symm))) hne

private theorem affinePlaneGraph_uniqueBoundary_card {p : ℕ} (hp : Nat.Prime p)
    (I : Finset (Fin (p * p + p))) :
    I.card * (p + 1 - I.card) ≤ (uniqueBoundary (affinePlaneGraph p) I).card := by
  let G := affinePlaneGraph p
  let good := fun i ↦ G i \ (I.erase i).biUnion (fun i' ↦ G i ∩ G i')
  have hsub : I.biUnion good ⊆ uniqueBoundary G I := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨i, hi, hjg⟩
    rcases Finset.mem_sdiff.mp hjg with ⟨hji, hjnb⟩
    refine mem_uniqueBoundary.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, hji⟩, ?_⟩
    rw [show I.filter (fun i' ↦ j ∈ G i') = {i} from by
      ext i'; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hi', hji'⟩ ↦ by_contra fun hne ↦ hjnb (Finset.mem_biUnion.mpr
        ⟨i', Finset.mem_erase.mpr ⟨hne, hi'⟩, Finset.mem_inter.mpr ⟨hji, hji'⟩⟩),
        (· ▸ ⟨hi, hji⟩)⟩]; simp
  have hdisj : (I : Set (Fin (p * p + p))).PairwiseDisjoint good := fun i₁ _ i₂ hi₂ hne ↦ by
    change Disjoint (good i₁) (good i₂); rw [Finset.disjoint_left]; intro j hj₁ hj₂
    exact (Finset.mem_sdiff.mp hj₁).2 (Finset.mem_biUnion.mpr ⟨i₂,
      Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩,
      Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hj₁).1, (Finset.mem_sdiff.mp hj₂).1⟩⟩)
  calc I.card * (p + 1 - I.card) = ∑ _i ∈ I, (p + 1 - I.card) := by simp
    _ ≤ ∑ i ∈ I, (good i).card := Finset.sum_le_sum fun i hi ↦ by
        have hbad : ((I.erase i).biUnion (fun i' ↦ G i ∩ G i')).card ≤ I.card - 1 :=
          Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i' hi' ↦
            affinePlaneGraph_inter_card_le_one hp (Finset.ne_of_mem_erase hi').symm).trans
            (by simp [Finset.card_erase_of_mem hi]))
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨i, hi⟩
        have hGi : (G i).card = p := affinePlaneGraph_card p i
        have := Finset.le_card_sdiff ((I.erase i).biUnion (fun i' ↦ G i ∩ G i')) (G i)
        dsimp only [good]; omega
    _ = (I.biUnion good).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (uniqueBoundary G I).card := Finset.card_le_card hsub

private theorem affinePlaneGraph_hall {p : ℕ} (hp : Nat.Prime p)
    (I : Finset (Fin (p * p + p))) (hIr : I.card ≤ p / 2)
    (S : Finset (Fin (p * p + p))) (hSI : S ⊆ I) :
    S.card ≤ (S.biUnion (affinePlaneGraph p)).card := by
  have := (Finset.card_le_card hSI).trans hIr
  exact ((Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ (by omega))).trans
    ((affinePlaneGraph_uniqueBoundary_card hp S).trans
      (Finset.card_le_card (Finset.filter_subset _ _)))

private theorem affinePlaneGraph_width_gap {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p + 2 < (p / 4 + 1) * (p + 1 - p / 2) := by
  have hne6 : p ≠ 6 := fun h ↦ by subst h; exact absurd hp (by decide)
  by_cases h5 : p = 5
  · subst h5; decide
  · by_cases h7 : p = 7
    · subst h7; decide
    · have := Nat.mul_le_mul_right (p + 1 - p / 2) (show 3 ≤ p / 4 + 1 by omega); omega

/-- Every clause of `graphPigeonholeCNF (affinePlaneGraph p)` has width at most `p` for `p ≥ 2`. -/
theorem affinePlaneGraph_cnf_width_le {p : ℕ} (hp2 : 2 ≤ p) :
    maxClauseWidth (graphPigeonholeCNF (affinePlaneGraph p)) ≤ p :=
  maxClauseWidth_le_iff.mpr fun C hC ↦ by
    rcases Finset.mem_union.mp hC with hpig | hhole
    · rcases Finset.mem_image.mp hpig with ⟨i, _, rfl⟩
      rw [card_pigeonClause, affinePlaneGraph_card]
    · rcases Finset.mem_image.mp hhole with ⟨⟨_, _, _⟩, _, rfl⟩
      exact Finset.card_le_two.trans hp2

/-- Concrete width lower bound and strict width gap `p + 2 < w` for
`graphPigeonholeCNF (affinePlaneGraph p)` for prime `p ≥ 5`. -/
theorem affinePlaneGraph_minRefutationWidth {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (p / 4 + 1) * (p + 1 - p / 2) ≤
      minRefutationWidth (graphPigeonholeCNF (affinePlaneGraph p)) ∧
    p + 2 < (p / 4 + 1) * (p + 1 - p / 2) :=
  ⟨graphPigeonholeCNF_minRefutationWidth (affinePlaneGraph p) (r := p / 2)
    (by nlinarith) (by omega) (affinePlaneGraph_hall hp) fun I hI ↦
      (Nat.mul_le_mul (by omega) (by omega)).trans (affinePlaneGraph_uniqueBoundary_card hp I),
    affinePlaneGraph_width_gap hp hp5⟩

/-- Concrete exponential DAG Resolution size lower bound for `affinePlaneGraph p`
(`p ≥ 5` prime). -/
theorem affinePlaneGraph_resolutionSize_lowerBound {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (π : Refutation (graphPigeonholeCNF (affinePlaneGraph p))) :
    Real.exp (((((p / 4 + 1) * (p + 1 - p / 2) : ℕ) : ℝ) - (p : ℝ) - 2) ^ 2 /
      (18 * (((p * p + p) * p : ℕ) : ℝ))) ≤ (π.size : ℝ) := by
  let w := (p / 4 + 1) * (p + 1 - p / 2)
  have hw_gt : p + 2 < w := affinePlaneGraph_width_gap hp hp5
  have hFw := affinePlaneGraph_cnf_width_le (p := p) (by omega)
  have hmain := graphPigeonholeCNF_resolutionSize_lowerBound (affinePlaneGraph p) (r := p / 2)
    (w := w) (by nlinarith) (by omega) (affinePlaneGraph_hall hp)
    (fun I hI ↦ (Nat.mul_le_mul (by omega) (by omega)).trans
      (affinePlaneGraph_uniqueBoundary_card hp I)) (by omega) π
  have hsumR : (∑ i : Fin (p * p + p), (affinePlaneGraph p i).card : ℝ) =
      (((p * p + p) * p : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show ∑ i : Fin (p * p + p), (affinePlaneGraph p i).card = (p * p + p) * p by
      simp [affinePlaneGraph_card])
  rw [hsumR] at hmain
  have hw_gtR : (p : ℝ) + 2 ≤ (w : ℝ) := by exact_mod_cast hw_gt.le
  have hFwR : (maxClauseWidth (graphPigeonholeCNF (affinePlaneGraph p)) : ℝ) ≤ (p : ℝ) :=
    Nat.cast_le.mpr hFw
  have hpos : (0 : ℝ) < 18 * (((p * p + p) * p : ℕ) : ℝ) := by
    have : (0 : ℝ) < (((p * p + p) * p : ℕ) : ℝ) := Nat.cast_pos.mpr (by nlinarith)
    linarith
  exact (exp_sq_div_mono (by linarith) (by linarith) hpos).trans hmain

/-- Unconditional concrete `p = 5` non-vacuity witness: `AG(2, 5)-PHP` is unsatisfiable with
`maxClauseWidth ≤ 5`, `minRefutationWidth ≥ 8`, and DAG refutation size at least
`exp(1 / 2700)`. -/
theorem affinePlaneGraph_five_witness :
    ¬ IsSatisfiable (graphPigeonholeCNF (affinePlaneGraph 5)) ∧
    maxClauseWidth (graphPigeonholeCNF (affinePlaneGraph 5)) ≤ 5 ∧
    8 ≤ minRefutationWidth (graphPigeonholeCNF (affinePlaneGraph 5)) ∧
    ∀ π : Refutation (graphPigeonholeCNF (affinePlaneGraph 5)),
      Real.exp (1 / 2700 : ℝ) ≤ (π.size : ℝ) := by
  have hp5 : Nat.Prime 5 := by decide
  refine ⟨graphPigeonholeCNF_unsatisfiable _ (by omega),
    affinePlaneGraph_cnf_width_le (by omega),
    by simpa using (affinePlaneGraph_minRefutationWidth hp5 le_rfl).1, fun π ↦ ?_⟩
  convert affinePlaneGraph_resolutionSize_lowerBound hp5 le_rfl π using 2; norm_num

end AffinePlaneWitness

end PropositionalResolution
