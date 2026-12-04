module

public import PaperLib.ModelTheory.Algebra.ModelCompleteness
public import PaperLib.ModelTheory.Fraisse.AmalgamationLimit.FraisseAgeUltrahomogeneous

import PaperLib.ModelTheory.LinearOrder.AtomicDNF
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.ModelTheory.Complexity
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import TauCeti.ModelTheory.BackAndForth.Graph
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Rado Random Graph Quantifier Elimination, Completeness, and `ℵ₀`-Categoricity

This module formalizes quantifier elimination, completeness, `ℵ₀`-categoricity, and Fraïssé
properties of the Rado random graph under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Extension Axioms & `randomGraphTheory`**:
   We define `HasGraphExtensionProp`, `randomGraphAxiom m n`, and `randomGraphTheory`, proving the
   exact characterizations `models_randomGraphTheory_iff_hasGraphExtensionProp` and
   `models_randomGraphTheory_iff` in terms of `SimpleGraph.HasExtensionProperty`.
2. **Literal-Conjunction Quantifier Elimination**:
   We implement computable literal-conjunction elimination `elimGraphLitConj` via `collectGraphLits`
   and `graphSubstLast`, proving quantifier-freeness (`isQF_elimGraphLitConj`) and full
   quantifier elimination (`hasQuantifierElimination_randomGraphTheory`), together with model
   completeness and substructure completeness.
3. **`ℵ₀`-Categoricity, Completeness & Fraïssé Witnesses**:
   We deduce `categorical_aleph0_randomGraphTheory` in arbitrary universes, completeness via
   Łoś–Vaught (`isComplete_randomGraphTheory`), finite tuple-automorphism orbit finiteness on
   `TauCeti.radoGraph`, isomorphism with `SimpleGraph.radoPrimesGraph`, and non-extension
   separations.

## Main declarations

- `PaperLib.ModelTheory.ScottKPTCooper.HasGraphExtensionProp`,
  `PaperLib.ModelTheory.ScottKPTCooper.randomGraphAxiom`,
  `PaperLib.ModelTheory.ScottKPTCooper.randomGraphTheory`,
  `PaperLib.ModelTheory.ScottKPTCooper.elimGraphLitConj`,
  `PaperLib.ModelTheory.ScottKPTCooper.hasQuantifierElimination_randomGraphTheory`,
  `PaperLib.ModelTheory.ScottKPTCooper.categorical_aleph0_randomGraphTheory`,
  `PaperLib.ModelTheory.ScottKPTCooper.isComplete_randomGraphTheory`.
-/

public section

namespace PaperLib.ModelTheory.ScottKPTCooper

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure BoundedFormula
open scoped Cardinal

private lemma realize_alls_relabel_inr {L : Language.{0, 0}} (M : Type*) [L.Structure M]
    {k n : ℕ} (θ : L.BoundedFormula (Fin k) n) :
    M ⊨ (θ.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls ↔
      ∀ (w : Fin k → M) (xs : Fin n → M), θ.Realize w xs := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_relabel,
    Sum.elim_comp_inr]
  refine ⟨fun h w xs ↦ ?_, fun h tup ↦ h (tup ∘ Fin.castAdd n) (tup ∘ Fin.natAdd k)⟩
  have hwx := h (Fin.append w xs)
  rwa [show Fin.append w xs ∘ Fin.castAdd n = w from funext (Fin.append_left w xs),
    show Fin.append w xs ∘ Fin.natAdd k = xs from funext (Fin.append_right w xs)] at hwx

/-- Graph-language extension property for `Language.graph.Structure V`. -/
def HasGraphExtensionProp (V : Type*) [Language.graph.Structure V] : Prop :=
  ∀ (m n : ℕ) (a : Fin m → V) (b : Fin n → V), (∀ i j, a i ≠ b j) →
    ∃ z : V, (∀ i, RelMap adj ![z, a i]) ∧ (∀ j, z ≠ b j ∧ ¬ RelMap adj ![z, b j])

/-- Definitional unfolding of `HasGraphExtensionProp`. -/
theorem hasGraphExtensionProp_def (V : Type*) [Language.graph.Structure V] :
    HasGraphExtensionProp V = ∀ (m n : ℕ) (a : Fin m → V) (b : Fin n → V),
      (∀ i j, a i ≠ b j) →
        ∃ z : V, (∀ i, RelMap adj ![z, a i]) ∧ (∀ j, z ≠ b j ∧ ¬ RelMap adj ![z, b j]) := by
  unfold HasGraphExtensionProp; rfl

/-- Characterization of `HasGraphExtensionProp V` via finite disjoint tuples. -/
@[grind =] theorem hasGraphExtensionProp_iff (V : Type*) [Language.graph.Structure V] :
    HasGraphExtensionProp V ↔ ∀ (m n : ℕ) (a : Fin m → V) (b : Fin n → V),
      (∀ i j, a i ≠ b j) →
        ∃ z : V, (∀ i, RelMap adj ![z, a i]) ∧ (∀ j, z ≠ b j ∧ ¬ RelMap adj ![z, b j]) := by
  rw [hasGraphExtensionProp_def]

/-- First-order extension axiom `(m, n)` for the Rado random graph. -/
def randomGraphAxiom (m n : ℕ) : Language.graph.Sentence :=
  let vL₀ (i : Fin m) : Language.graph.Term (Fin (m + n) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.castAdd n i))
  let vR₀ (j : Fin n) : Language.graph.Term (Fin (m + n) ⊕ Fin 0) :=
    Term.var (Sum.inl (Fin.natAdd m j))
  let vL (i : Fin m) : Language.graph.Term (Fin (m + n) ⊕ Fin 1) :=
    Term.var (Sum.inl (Fin.castAdd n i))
  let vR (j : Fin n) : Language.graph.Term (Fin (m + n) ⊕ Fin 1) :=
    Term.var (Sum.inl (Fin.natAdd m j))
  let vz : Language.graph.Term (Fin (m + n) ⊕ Fin 1) := Term.var (Sum.inr 0)
  let disj := BoundedFormula.listInf ((List.finRange m).flatMap fun i ↦
    (List.finRange n).map fun j ↦ ∼((vL₀ i).bdEqual (vR₀ j)))
  let pos := BoundedFormula.listInf ((List.finRange m).map fun i ↦
    Relations.boundedFormula₂ adj vz (vL i))
  let neg := BoundedFormula.listInf ((List.finRange n).map fun j ↦
    ∼(vz.bdEqual (vR j)) ⊓ ∼(Relations.boundedFormula₂ adj vz (vR j)))
  ((disj ⟹ (pos ⊓ neg).ex).relabel Sum.inr).alls

/-- Theory of the Rado random graph: `Theory.simpleGraph` plus all `(m, n)` extension axioms. -/
def randomGraphTheory : Language.graph.Theory :=
  Theory.simpleGraph ∪ Set.range fun p : ℕ × ℕ ↦ randomGraphAxiom p.1 p.2

/-- Definitional unfolding of `randomGraphTheory`. -/
theorem randomGraphTheory_def : randomGraphTheory =
    Theory.simpleGraph ∪ Set.range fun p : ℕ × ℕ ↦ randomGraphAxiom p.1 p.2 := by
  unfold randomGraphTheory; rfl

private lemma realize_randomGraphAxiom_iff (V : Type*) [Language.graph.Structure V] (m n : ℕ) :
    V ⊨ randomGraphAxiom m n ↔
      ∀ (a : Fin m → V) (b : Fin n → V), (∀ i j, a i ≠ b j) →
        ∃ z : V, (∀ i, RelMap adj ![z, a i]) ∧ (∀ j, z ≠ b j ∧ ¬ RelMap adj ![z, b j]) := by
  dsimp only [randomGraphAxiom]; rw [realize_alls_relabel_inr]
  have hr : ∀ (w : Fin (m + n) → V) (xs : Fin 0 → V),
      BoundedFormula.Realize
        ((BoundedFormula.listInf ((List.finRange m).flatMap fun i ↦
            (List.finRange n).map fun j ↦ ∼((Term.var (Sum.inl (Fin.castAdd n i))).bdEqual
              (Term.var (Sum.inl (Fin.natAdd m j)))))) ⟹
          (BoundedFormula.listInf ((List.finRange m).map fun i ↦
            Relations.boundedFormula₂ adj (Term.var (Sum.inr 0))
              (Term.var (Sum.inl (Fin.castAdd n i)))) ⊓
           BoundedFormula.listInf ((List.finRange n).map fun j ↦
            ∼((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inl (Fin.natAdd m j)))) ⊓
            ∼(Relations.boundedFormula₂ adj (Term.var (Sum.inr 0))
              (Term.var (Sum.inl (Fin.natAdd m j)))))).ex) w xs ↔
        ((∀ i j, w (Fin.castAdd n i) ≠ w (Fin.natAdd m j)) →
          ∃ z : V, (∀ i, RelMap adj ![z, w (Fin.castAdd n i)]) ∧
            (∀ j, z ≠ w (Fin.natAdd m j) ∧ ¬ RelMap adj ![z, w (Fin.natAdd m j)])) := by
    intro w xs
    have h0 : ∀ z : V, (Fin.snoc xs z : Fin 1 → V) 0 = z := fun z ↦ rfl
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex]
    simp only [BoundedFormula.realize_listInf, List.mem_flatMap, List.mem_map,
      BoundedFormula.realize_inf]
    refine imp_congr ?_ (exists_congr fun z ↦ and_congr ?_ ?_)
    · constructor
      · intro h i j
        have h' := h _ ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
        simpa using h'
      · rintro h _ ⟨i, _, j, _, rfl⟩
        simpa using h i j
    · constructor
      · intro h i
        simpa [h0 z] using h _ ⟨i, List.mem_finRange i, rfl⟩
      · rintro h _ ⟨i, _, rfl⟩
        simpa [h0 z] using h i
    · constructor
      · intro h j
        simpa [h0 z] using h _ ⟨j, List.mem_finRange j, rfl⟩
      · rintro h _ ⟨j, _, rfl⟩
        simpa [h0 z] using h j
  constructor
  · intro h a b hab
    have hw := (hr (Fin.append a b) Fin.elim0).mp (h (Fin.append a b) Fin.elim0)
    simpa [Fin.append_left, Fin.append_right] using
      hw (fun i j ↦ by simpa [Fin.append_left, Fin.append_right] using hab i j)
  · intro h w xs; rw [hr w xs]; exact h (w ∘ Fin.castAdd n) (w ∘ Fin.natAdd m)

/-- A graph-language structure models `randomGraphTheory` iff it models `Theory.simpleGraph` and
satisfies `HasGraphExtensionProp`. -/
theorem models_randomGraphTheory_iff_hasGraphExtensionProp (V : Type*)
    [Language.graph.Structure V] :
    V ⊨ randomGraphTheory ↔ V ⊨ Theory.simpleGraph ∧ HasGraphExtensionProp V := by
  rw [randomGraphTheory, Theory.model_union_iff, Theory.model_iff (T := Set.range _)]
  refine and_congr Iff.rfl ⟨fun h m n a b hab ↦ ?_, fun h φ hφ ↦ ?_⟩
  · exact (realize_randomGraphAxiom_iff V m n).mp (h (randomGraphAxiom m n) ⟨(m, n), rfl⟩) a b hab
  · rcases hφ with ⟨⟨m, n⟩, rfl⟩; exact (realize_randomGraphAxiom_iff V m n).mpr (h m n)

/-- A graph-language structure models `randomGraphTheory` iff its induced `SimpleGraph` satisfies
`SimpleGraph.HasExtensionProperty`. -/
theorem models_randomGraphTheory_iff (V : Type*) [Language.graph.Structure V] :
    V ⊨ randomGraphTheory ↔
      ∃ h : V ⊨ Theory.simpleGraph,
        (@Language.simpleGraphOfStructure V _ h).HasExtensionProperty := by
  rw [models_randomGraphTheory_iff_hasGraphExtensionProp]
  constructor
  · rintro ⟨h, hext⟩; refine ⟨h, SimpleGraph.hasExtensionProperty_def.mpr fun s t hdisj ↦ ?_⟩
    classical
    let G := @Language.simpleGraphOfStructure V _ h
    have hS : G.structure = ‹Language.graph.Structure V› :=
      Language.structure_simpleGraphOfStructure (V := V)
    let es := s.equivFin; let et := t.equivFin
    let a : Fin s.card → V := fun i ↦ (es.symm i).1; let b : Fin t.card → V := fun j ↦ (et.symm j).1
    obtain ⟨z, ha, hb⟩ := hext s.card t.card a b fun i j hij ↦
      Finset.disjoint_left.mp hdisj (es.symm i).2
        (by rw [show (es.symm i : V) = (et.symm j : V) from hij]; exact (et.symm j).2)
    refine ⟨z, fun hzt ↦ (hb (et ⟨z, hzt⟩)).1 (by simp [b, et]), fun u hu ↦ ?_, fun w hw ↦ ?_⟩
    · have hadj := ha (es ⟨u, hu⟩); simp only [a, es, Equiv.symm_apply_apply] at hadj
      have hadj' : @RelMap Language.graph V G.structure 2 adj ![z, u] := by
        rw [hS]; exact hadj
      exact (SimpleGraph.relMap_adj G z u).mp hadj'
    · have hnad := (hb (et ⟨w, hw⟩)).2; simp only [b, et, Equiv.symm_apply_apply] at hnad
      have hnad' : ¬ @RelMap Language.graph V G.structure 2 adj ![z, w] := by
        rw [hS]; exact hnad
      exact fun hadj ↦ hnad' ((SimpleGraph.relMap_adj G z w).mpr hadj)
  · rintro ⟨h, hG⟩; refine ⟨h, fun m n a b hab ↦ ?_⟩
    classical
    let G := @Language.simpleGraphOfStructure V _ h
    have hS : G.structure = ‹Language.graph.Structure V› :=
      Language.structure_simpleGraphOfStructure (V := V)
    let s : Finset V := Finset.univ.image a; let t : Finset V := Finset.univ.image b
    have hdisj : Disjoint s t := Finset.disjoint_left.mpr fun x hxs hxt ↦ by
      rcases Finset.mem_image.mp hxs with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hxt with ⟨j, _, hj⟩; exact hab i j hj.symm
    obtain ⟨z, hznt, has, hnt⟩ := SimpleGraph.hasExtensionProperty_def.mp hG s t hdisj
    refine ⟨z, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hadj' : @RelMap Language.graph V G.structure 2 adj ![z, a i] :=
        (SimpleGraph.relMap_adj G z (a i)).mpr
          (has (a i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
      rw [← hS]; exact hadj'
    · have hbt : b j ∈ t := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      refine ⟨fun hzb ↦ hznt (hzb ▸ hbt), ?_⟩
      intro hadj
      have hadj' : @RelMap Language.graph V G.structure 2 adj ![z, b j] := by
        rw [hS]; exact hadj
      exact hnt (b j) hbt ((SimpleGraph.relMap_adj G z (b j)).mp hadj')

private def graphTermVar {β : Type*} : Language.graph.Term β → β
  | .var v => v
  | .func f _ => Empty.elim f

private lemma graphTermVar_realize {β V : Type*} [Language.graph.Structure V]
    (t : Language.graph.Term β) (f : β → V) : t.realize f = f (graphTermVar t) := by
  cases t with | var _ => rfl | func fn _ => exact Empty.elim fn

private def graphSubstVar {α : Type*} {n : ℕ} (u : α ⊕ Fin n) : α ⊕ Fin (n + 1) → α ⊕ Fin n
  | .inl a => .inl a
  | .inr i => if h : i.val < n then .inr ⟨i.val, h⟩ else u

private lemma realize_graphSubstVar {α V : Type*} {n : ℕ} (u : α ⊕ Fin n) (v : α → V)
    (xs : Fin n → V) (w : α ⊕ Fin (n + 1)) :
    Sum.elim v xs (graphSubstVar u w) = Sum.elim v (Fin.snoc xs (Sum.elim v xs u)) w := by
  cases w with
  | inl a => rfl
  | inr i =>
    dsimp only [graphSubstVar]; split_ifs with h
    · have hc : Fin.castSucc ⟨i.val, h⟩ = i := Fin.ext rfl
      rw [Sum.elim_inr, Sum.elim_inr]; conv_rhs => rw [← hc, Fin.snoc_castSucc]
    · have hi : i = Fin.last n := Fin.ext (by simp; omega)
      rw [Sum.elim_inr, hi, Fin.snoc_last]

private def graphSubstLast {α : Type*} {n : ℕ} (u : α ⊕ Fin n) :
    Language.graph.BoundedFormula α (n + 1) → Language.graph.BoundedFormula α n
  | .falsum => .falsum
  | .equal t₁ t₂ =>
    (Term.var (graphSubstVar u (graphTermVar t₁))).bdEqual
      (Term.var (graphSubstVar u (graphTermVar t₂)))
  | .rel R ts => R.boundedFormula fun i ↦ Term.var (graphSubstVar u (graphTermVar (ts i)))
  | .imp φ₁ φ₂ => (graphSubstLast u φ₁).imp (graphSubstLast u φ₂)
  | .all _ => ⊥

private lemma isQF_graphSubstLast {α : Type*} {n : ℕ} (u : α ⊕ Fin n) :
    ∀ φ : Language.graph.BoundedFormula α (n + 1), (graphSubstLast u φ).IsQF
  | .falsum => by rw [graphSubstLast]; exact isQF_bot
  | .equal _ _ => by rw [graphSubstLast]; exact (IsAtomic.equal _ _).isQF
  | .rel _ _ => by rw [graphSubstLast]; exact (IsAtomic.rel _ _).isQF
  | .imp φ₁ φ₂ => by
    rw [graphSubstLast]; exact (isQF_graphSubstLast u φ₁).imp (isQF_graphSubstLast u φ₂)
  | .all _ => by rw [graphSubstLast]; exact isQF_bot

private lemma realize_graphSubstLast {α V : Type*} [Language.graph.Structure V] {n : ℕ}
    (u : α ⊕ Fin n) {φ : Language.graph.BoundedFormula α (n + 1)} (hφ : φ.IsQF)
    (v : α → V) (xs : Fin n → V) :
    (graphSubstLast u φ).Realize v xs ↔ φ.Realize v (Fin.snoc xs (Sum.elim v xs u)) := by
  induction hφ with
  | falsum => simp [graphSubstLast, BoundedFormula.Realize]
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ =>
      simp [graphSubstLast, Term.bdEqual, BoundedFormula.Realize,
        graphTermVar, graphTermVar_realize, realize_graphSubstVar]
    | rel _ _ =>
      simp [graphSubstLast, Relations.boundedFormula, BoundedFormula.Realize,
        graphTermVar, graphTermVar_realize, realize_graphSubstVar]
  | imp _ _ ih₁ ih₂ => simp only [graphSubstLast, BoundedFormula.realize_imp, ih₁, ih₂]

private structure GraphLitAcc (α : Type*) (n : ℕ) where
  contra : Bool
  eqTargets : List (α ⊕ Fin n)
  neqVars : List (α ⊕ Fin n)
  posVars : List (α ⊕ Fin n)
  negAdjVars : List (α ⊕ Fin n)
  rest : List (Language.graph.BoundedFormula α n)

private def addGraphAtom {α : Type*} {n : ℕ} (isEq isNeg : Bool)
    (v₁ v₂ : α ⊕ Fin (n + 1)) (acc : GraphLitAcc α n) : GraphLitAcc α n :=
  match splitLastVar v₁, splitLastVar v₂ with
  | none, none =>
    if (isEq && !isNeg) || (!isEq && isNeg) then acc else { acc with contra := true }
  | none, some u | some u, none =>
    match isEq, isNeg with
    | true, false => { acc with eqTargets := u :: acc.eqTargets }
    | true, true => { acc with neqVars := u :: acc.neqVars }
    | false, false => { acc with posVars := u :: acc.posVars }
    | false, true => { acc with negAdjVars := u :: acc.negAdjVars }
  | some u₁, some u₂ =>
    let f := if isEq then (Term.var u₁).bdEqual (Term.var u₂)
      else Relations.boundedFormula₂ adj (Term.var u₁) (Term.var u₂)
    { acc with rest := (if isNeg then ∼f else f) :: acc.rest }

private def collectGraphLit {α : Type*} {n : ℕ} (acc : GraphLitAcc α n) :
    Language.graph.BoundedFormula α (n + 1) → GraphLitAcc α n
  | .equal t₁ t₂ => addGraphAtom true false (graphTermVar t₁) (graphTermVar t₂) acc
  | .imp (.equal t₁ t₂) .falsum => addGraphAtom true true (graphTermVar t₁) (graphTermVar t₂) acc
  | @BoundedFormula.rel _ _ _ 2 .adj ts =>
    addGraphAtom false false (graphTermVar (ts 0)) (graphTermVar (ts 1)) acc
  | .imp (@BoundedFormula.rel _ _ _ 2 .adj ts) .falsum =>
    addGraphAtom false true (graphTermVar (ts 0)) (graphTermVar (ts 1)) acc
  | _ => acc

private def collectGraphLits {α : Type*} {n : ℕ} :
    List (Language.graph.BoundedFormula α (n + 1)) → GraphLitAcc α n
  | [] => ⟨false, [], [], [], [], []⟩
  | δ :: ls => collectGraphLit (collectGraphLits ls) δ

private def graphAccHolds {α V : Type*} [Language.graph.Structure V] {n : ℕ}
    (acc : GraphLitAcc α n) (v : α → V) (xs : Fin n → V) (z : V) : Prop :=
  acc.contra = false ∧ (∀ u ∈ acc.eqTargets, z = Sum.elim v xs u) ∧
    (∀ w ∈ acc.neqVars, z ≠ Sum.elim v xs w) ∧
    (∀ u ∈ acc.posVars, RelMap adj ![z, Sum.elim v xs u]) ∧
    (∀ w ∈ acc.negAdjVars, ¬ RelMap adj ![z, Sum.elim v xs w]) ∧
    (∀ θ ∈ acc.rest, θ.Realize v xs)

private lemma isQF_addGraphAtom_rest {α : Type*} {n : ℕ} (isEq isNeg : Bool)
    (v₁ v₂ : α ⊕ Fin (n + 1)) (acc : GraphLitAcc α n) (h : ∀ θ ∈ acc.rest, θ.IsQF) :
    ∀ θ ∈ (addGraphAtom isEq isNeg v₁ v₂ acc).rest, θ.IsQF := by
  dsimp only [addGraphAtom]
  rcases splitLastVar v₁ with _ | u₁ <;> rcases splitLastVar v₂ with _ | u₂
  · cases isEq <;> cases isNeg <;> exact h
  · cases isEq <;> cases isNeg <;> exact h
  · cases isEq <;> cases isNeg <;> exact h
  · intro θ hθ; rcases List.mem_cons.mp hθ with rfl | ht
    · have hA : (if isEq then (Term.var u₁).bdEqual (Term.var u₂)
          else Relations.boundedFormula₂ adj (Term.var u₁) (Term.var u₂)).IsQF := by
        cases isEq
        · exact (IsAtomic.rel _ _).isQF
        · exact (IsAtomic.equal _ _).isQF
      cases isNeg
      · exact hA
      · exact hA.not
    · exact h θ ht

private lemma isQF_collectGraphLits_rest {α : Type*} {n : ℕ} :
    ∀ l : List (Language.graph.BoundedFormula α (n + 1)), ∀ θ ∈ (collectGraphLits l).rest, θ.IsQF
  | [] => fun _ h ↦ by simp [collectGraphLits] at h
  | δ :: ls => by
    have ih := isQF_collectGraphLits_rest ls
    cases δ with
    | equal _ _ => exact isQF_addGraphAtom_rest true false _ _ _ ih
    | rel R _ => cases R; exact isQF_addGraphAtom_rest false false _ _ _ ih
    | imp φ ψ =>
      cases ψ with
      | falsum =>
        cases φ with
        | equal _ _ => exact isQF_addGraphAtom_rest true true _ _ _ ih
        | rel R _ => cases R; exact isQF_addGraphAtom_rest false true _ _ _ ih
        | _ => simpa [collectGraphLits, collectGraphLit] using ih
      | _ => simpa [collectGraphLits, collectGraphLit] using ih
    | falsum | all _ => simpa [collectGraphLits, collectGraphLit] using ih

private lemma splitLastVar_eval_some {α V : Type*} {n : ℕ} (v : α → V) (xs : Fin n → V) (z : V)
    {w : α ⊕ Fin (n + 1)} {u : α ⊕ Fin n} (h : splitLastVar w = some u) :
    Sum.elim v (Fin.snoc xs z) w = Sum.elim v xs u := by
  rw [← (splitLastVar_eq_some_iff.mp h)]; exact sum_elim_snoc_map_castSucc v xs z u

private lemma splitLastVar_eval_none {α V : Type*} {n : ℕ} (v : α → V) (xs : Fin n → V) (z : V)
    {w : α ⊕ Fin (n + 1)} (h : splitLastVar w = none) :
    Sum.elim v (Fin.snoc xs z) w = z := by
  rw [splitLastVar_eq_none_iff.mp h, Sum.elim_inr, Fin.snoc_last]

private lemma addGraphAtom_spec {α V : Type*} [Language.graph.Structure V]
    (hSG : V ⊨ Theory.simpleGraph) {n : ℕ} (isEq isNeg : Bool)
    (v₁ v₂ : α ⊕ Fin (n + 1)) (acc : GraphLitAcc α n) (v : α → V) (xs : Fin n → V) (z : V) :
    let atomProp := if isEq then Sum.elim v (Fin.snoc xs z) v₁ = Sum.elim v (Fin.snoc xs z) v₂
      else RelMap adj ![Sum.elim v (Fin.snoc xs z) v₁, Sum.elim v (Fin.snoc xs z) v₂]
    graphAccHolds (addGraphAtom isEq isNeg v₁ v₂ acc) v xs z ↔
      (if isNeg then ¬ atomProp else atomProp) ∧ graphAccHolds acc v xs z := by
  have hirr : ∀ x : V, ¬ RelMap adj ![x, x] := (Theory.simpleGraph_model_iff.mp hSG).1.irrefl
  have hsymm : ∀ x y : V, RelMap adj ![x, y] ↔ RelMap adj ![y, x] := fun x y ↦
    ⟨fun h ↦ (Theory.simpleGraph_model_iff.mp hSG).2.symm x y h,
      fun h ↦ (Theory.simpleGraph_model_iff.mp hSG).2.symm y x h⟩
  dsimp only [addGraphAtom]
  rcases h1 : splitLastVar v₁ with _ | u₁ <;> rcases h2 : splitLastVar v₂ with _ | u₂
  · rw [splitLastVar_eval_none v xs z h1, splitLastVar_eval_none v xs z h2]
    cases isEq <;> cases isNeg <;> simp [graphAccHolds, hirr z]
  · rw [splitLastVar_eval_none v xs z h1, splitLastVar_eval_some v xs z h2]
    cases isEq <;> cases isNeg <;> simp [graphAccHolds] <;> tauto
  · rw [splitLastVar_eval_some v xs z h1, splitLastVar_eval_none v xs z h2]
    cases isEq <;> cases isNeg <;>
      simp [graphAccHolds, hsymm (Sum.elim v xs u₁) z,
        eq_comm (a := Sum.elim v xs u₁) (b := z)] <;> tauto
  · rw [splitLastVar_eval_some v xs z h1, splitLastVar_eval_some v xs z h2]
    cases isEq <;> cases isNeg <;> simp [graphAccHolds] <;> tauto

private lemma collectGraphLit_spec {α V : Type*} [Language.graph.Structure V]
    (hSG : V ⊨ Theory.simpleGraph) {n : ℕ} (acc : GraphLitAcc α n)
    {δ : Language.graph.BoundedFormula α (n + 1)} (hδ : δ.IsLiteral)
    (v : α → V) (xs : Fin n → V) (z : V) :
    graphAccHolds (collectGraphLit acc δ) v xs z ↔
      δ.Realize v (Fin.snoc xs z) ∧ graphAccHolds acc v xs z := by
  have hrel2 : ∀ (ts : Fin 2 → Language.graph.Term (α ⊕ Fin (n + 1))),
      (BoundedFormula.rel adj ts).Realize v (Fin.snoc xs z) ↔
        RelMap adj ![Sum.elim v (Fin.snoc xs z) (graphTermVar (ts 0)),
          Sum.elim v (Fin.snoc xs z) (graphTermVar (ts 1))] := fun ts ↦ by
    rw [BoundedFormula.Realize]
    refine iff_of_eq (congrArg (RelMap adj) ?_)
    ext i; fin_cases i <;> exact graphTermVar_realize _ _
  rcases (BoundedFormula.isLiteral_iff δ).mp hδ with hA | ⟨ψ, hψ, rfl⟩
  · cases hA with
    | equal t₁ t₂ =>
      simpa [collectGraphLit, Term.bdEqual, BoundedFormula.Realize, graphTermVar_realize] using
        addGraphAtom_spec hSG true false (graphTermVar t₁) (graphTermVar t₂) acc v xs z
    | @rel _ R ts =>
      cases R; simpa [collectGraphLit, Relations.boundedFormula, hrel2] using
        addGraphAtom_spec hSG false false (graphTermVar (ts 0)) (graphTermVar (ts 1)) acc v xs z
  · change graphAccHolds (collectGraphLit acc (ψ.imp .falsum)) v xs z ↔ _
    cases hψ with
    | equal t₁ t₂ =>
      simpa [collectGraphLit, Term.bdEqual, BoundedFormula.realize_imp, BoundedFormula.Realize,
        graphTermVar_realize] using
        addGraphAtom_spec hSG true true (graphTermVar t₁) (graphTermVar t₂) acc v xs z
    | @rel _ R ts =>
      cases R; simpa [collectGraphLit, Relations.boundedFormula, BoundedFormula.realize_imp,
        BoundedFormula.Realize, hrel2] using
        addGraphAtom_spec hSG false true (graphTermVar (ts 0)) (graphTermVar (ts 1)) acc v xs z

private lemma collectGraphLits_spec {α V : Type*} [Language.graph.Structure V]
    (hSG : V ⊨ Theory.simpleGraph) {n : ℕ} :
    ∀ (l : List (Language.graph.BoundedFormula α (n + 1))),
      (∀ δ ∈ l, δ.IsLiteral) → ∀ (v : α → V) (xs : Fin n → V) (z : V),
        graphAccHolds (collectGraphLits l) v xs z ↔ ∀ δ ∈ l, δ.Realize v (Fin.snoc xs z)
  | [], _, v, xs, z => by simp [collectGraphLits, graphAccHolds]
  | δ :: ls, hl, v, xs, z => by
    rw [collectGraphLits, collectGraphLit_spec hSG _ (hl δ List.mem_cons_self),
      collectGraphLits_spec hSG ls (fun θ hθ ↦ hl θ (.tail _ hθ)), List.forall_mem_cons]

/-- Computable single-variable literal-conjunction quantifier elimination for `randomGraphTheory`.
-/
def elimGraphLitConj {α : Type*} {n : ℕ} (l : List (Language.graph.BoundedFormula α (n + 1))) :
    Language.graph.BoundedFormula α n :=
  let d := collectGraphLits l
  if d.contra then ⊥ else match d.eqTargets with
    | u :: _ => BoundedFormula.listInf (l.map (graphSubstLast u))
    | [] => BoundedFormula.listInf d.rest ⊓ BoundedFormula.listInf (d.posVars.flatMap fun u ↦
        d.negAdjVars.map fun w ↦ ∼((Term.var u).bdEqual (Term.var w)))

private lemma isQF_listInf_graph {α : Type*} {n : ℕ} :
    ∀ ls : List (Language.graph.BoundedFormula α n),
      (∀ φ ∈ ls, φ.IsQF) → (BoundedFormula.listInf ls).IsQF
  | [], _ => IsQF.top
  | φ :: ls, h =>
    (h φ List.mem_cons_self).inf (isQF_listInf_graph ls fun ψ hψ ↦ h ψ (.tail _ hψ))

/-- Quantifier-freeness of `elimGraphLitConj l`. -/
theorem isQF_elimGraphLitConj {α : Type*} {n : ℕ}
    (l : List (Language.graph.BoundedFormula α (n + 1))) : (elimGraphLitConj l).IsQF := by
  dsimp only [elimGraphLitConj]; split_ifs
  · exact isQF_bot
  · cases (collectGraphLits l).eqTargets with
    | cons u _ =>
      exact isQF_listInf_graph _ fun _ hθ ↦ by
        rcases List.mem_map.mp hθ with ⟨_, _, rfl⟩
        exact isQF_graphSubstLast u _
    | nil =>
      refine (isQF_listInf_graph _ (isQF_collectGraphLits_rest l)).inf
        (isQF_listInf_graph _ fun _ hθ ↦ ?_)
      rcases List.mem_flatMap.mp hθ with ⟨_, _, hθ'⟩; rcases List.mem_map.mp hθ' with ⟨_, _, rfl⟩
      exact (IsAtomic.equal _ _).isQF.not

private lemma realize_elimGraphLitConj_iff {α V : Type*} [Language.graph.Structure V]
    (hV : V ⊨ randomGraphTheory) {n : ℕ}
    (l : List (Language.graph.BoundedFormula α (n + 1))) (hl : ∀ δ ∈ l, δ.IsLiteral)
    (v : α → V) (xs : Fin n → V) :
    (elimGraphLitConj l).Realize v xs ↔
      ∃ z : V, (BoundedFormula.listInf l).Realize v (Fin.snoc xs z) := by
  simp only [BoundedFormula.realize_listInf]
  obtain ⟨hSG, hG⟩ := (models_randomGraphTheory_iff V).mp hV
  let G := @Language.simpleGraphOfStructure V _ hSG
  have hS : G.structure = ‹Language.graph.Structure V› :=
    Language.structure_simpleGraphOfStructure (V := V)
  have hspec := fun z ↦ collectGraphLits_spec hSG l hl v xs z
  dsimp only [elimGraphLitConj]
  split_ifs with hc
  · simp only [BoundedFormula.realize_bot]; refine ⟨False.elim, fun ⟨z, hz⟩ ↦ ?_⟩
    exact absurd ((hspec z).mpr hz).1 (by simp [hc])
  · have hcf : (collectGraphLits l).contra = false := by simp [hc]
    cases heq : (collectGraphLits l).eqTargets with
    | cons u _ =>
      simp only [BoundedFormula.realize_listInf, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      constructor
      · intro h; refine ⟨Sum.elim v xs u, fun δ hδ ↦ ?_⟩
        exact (realize_graphSubstLast u (hl δ hδ).isQF v xs).mp (h δ hδ)
      · rintro ⟨z, hz⟩ δ hδ
        have hzu : z = Sum.elim v xs u := ((hspec z).mpr hz).2.1 u (by simp [heq])
        exact (realize_graphSubstLast u (hl δ hδ).isQF v xs).mpr (hzu ▸ hz δ hδ)
    | nil =>
      simp only [BoundedFormula.realize_inf, BoundedFormula.realize_listInf, List.mem_flatMap,
        List.mem_map]
      constructor
      · rintro ⟨hrest, hdisj⟩; classical
        let S : Finset V := ((collectGraphLits l).posVars.map (Sum.elim v xs)).toFinset
        let T : Finset V := (((collectGraphLits l).negAdjVars.map (Sum.elim v xs)).toFinset ∪
          ((collectGraphLits l).neqVars.map (Sum.elim v xs)).toFinset) \ S
        obtain ⟨z, hzT, hSadj, hTnadj⟩ := SimpleGraph.hasExtensionProperty_def.mp hG S T
          (Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 h1)
        refine ⟨z, (hspec z).mp ⟨hcf, fun _ h ↦ by simp [heq] at h, ?_, ?_, ?_, hrest⟩⟩
        · intro w hw; by_cases hwS : Sum.elim v xs w ∈ S
          · exact (G.ne_of_adj (hSadj _ hwS))
          · exact fun hzw ↦ hzT (hzw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)), hwS⟩)
        · intro u hu
          have hadj' : @RelMap Language.graph V G.structure 2 adj ![z, Sum.elim v xs u] :=
            (SimpleGraph.relMap_adj G z _).mpr
              (hSadj _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)))
          rw [← hS]; exact hadj'
        · intro w hw
          have hwNS : Sum.elim v xs w ∉ S := fun hwS ↦ by
            rcases List.mem_map.mp (List.mem_toFinset.mp hwS) with ⟨u, hu, huw⟩
            have hne : Sum.elim v xs u ≠ Sum.elim v xs w := by
              simpa using hdisj _ ⟨u, hu, w, hw, rfl⟩
            exact hne huw
          have hwT : Sum.elim v xs w ∈ T := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩)), hwNS⟩
          intro hadj
          have hadj' : @RelMap Language.graph V G.structure 2 adj ![z, Sum.elim v xs w] := by
            rw [hS]; exact hadj
          exact hTnadj _ hwT ((SimpleGraph.relMap_adj G z _).mp hadj')
      · rintro ⟨z, hz⟩; obtain ⟨_, _, _, hpos, hneg, hrest⟩ := (hspec z).mpr hz
        refine ⟨hrest, ?_⟩
        rintro θ ⟨u, hu, w, hw, rfl⟩
        simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, Term.realize_var]
        exact fun heqw ↦ hneg w hw (heqw ▸ hpos u hu)

/-- `randomGraphTheory` admits full quantifier elimination. -/
theorem hasQuantifierElimination_randomGraphTheory :
    randomGraphTheory.HasQuantifierElimination := by
  refine Theory.hasQuantifierElimination_iff_ex_listInf_isLiteral.mpr fun α n l hl ↦ ?_
  refine ⟨elimGraphLitConj l, isQF_elimGraphLitConj l, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  exact (realize_elimGraphLitConj_iff M.is_model l hl v xs).symm

/-- `randomGraphTheory` is `ℵ₀`-categorical in every universe `w`. -/
theorem categorical_aleph0_randomGraphTheory.{w} :
    (ℵ₀ : Cardinal.{w}).Categorical randomGraphTheory := by
  intro M N hM hN
  have hcM : Countable M := Cardinal.mk_le_aleph0_iff.mp hM.le
  have hcN : Countable N := Cardinal.mk_le_aleph0_iff.mp hN.le
  obtain ⟨hSM, hGM⟩ := (models_randomGraphTheory_iff (M : Type w)).mp M.is_model
  obtain ⟨hSN, hGN⟩ := (models_randomGraphTheory_iff (N : Type w)).mp N.is_model
  obtain ⟨e⟩ := SimpleGraph.HasExtensionProperty.nonempty_iso hGM hGN
  refine ⟨?_⟩; let eL := e.toLanguageEquiv
  rw [← Language.structure_simpleGraphOfStructure (V := (M : Type w)),
    ← Language.structure_simpleGraphOfStructure (V := (N : Type w))]; exact eL

/-- `randomGraphTheory` is a complete first-order theory (by Łoś–Vaught). -/
theorem isComplete_randomGraphTheory : randomGraphTheory.IsComplete := by
  let := TauCeti.radoGraph.structure
  have hRado : ℕ ⊨ randomGraphTheory := (models_randomGraphTheory_iff ℕ).mpr ⟨inferInstance, by
    rw [SimpleGraph.simpleGraphOfStructure]; exact TauCeti.hasExtensionProperty_radoGraph⟩
  have hcard : Cardinal.lift.{0, 0} Language.graph.card ≤
    Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) := by
    have : Finite (Σ l, Language.graph.Relations l) := Finite.of_equiv Unit
      ⟨fun _ ↦ ⟨2, .adj⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨_, r⟩ ↦ by cases r; rfl⟩
    have : Finite Language.graph.Symbols := inferInstance
    simpa only [Cardinal.lift_id, Language.card] using (Cardinal.lt_aleph0_iff_finite.mpr this).le
  refine categorical_aleph0_randomGraphTheory.{0}.isComplete ℵ₀ randomGraphTheory le_rfl hcard
    (Theory.Model.isSatisfiable ℕ) fun M ↦ ?_
  have hMT : (M : Type) ⊨ randomGraphTheory := M.is_model
  obtain ⟨_, hG⟩ := (models_randomGraphTheory_iff M).mp hMT; exact hG.infinite

/-- **Rado Random Graph QE, Completeness, `ℵ₀`-Categoricity & Fraïssé Witness**. -/
private theorem radoRandomGraph_fraisseAge_qe_witness.{w} :
    randomGraphTheory.HasQuantifierElimination ∧
    randomGraphTheory.IsModelComplete ∧
    randomGraphTheory.IsSubstructureComplete ∧
    randomGraphTheory.IsComplete ∧
    (ℵ₀ : Cardinal.{w}).Categorical randomGraphTheory ∧
    (let := TauCeti.radoGraph.structure;
      ℕ ⊨ randomGraphTheory ∧
      Language.graph.completeTheory ℕ = {φ : Language.graph.Sentence | randomGraphTheory ⊨ᵇ φ} ∧
      Structure.HasQuantifierElimination Language.graph ℕ ∧
      Language.IsFraisseLimit
        PaperLib.ModelTheory.UltraproductFraisse.finiteSimpleGraphClass ℕ ∧
      TauCeti.internalScottRank (L := Language.graph) ℕ = 1 ∧
      (∀ n : ℕ, ∃ F : Finset (Fin n → ℕ), ∀ a : Fin n → ℕ, ∃ b ∈ F,
        ∃ σ : ℕ ≃[Language.graph] ℕ, σ ∘ a = b)) ∧
    (let := SimpleGraph.radoPrimesGraph.structure;
      SimpleGraph.RadoPrime ⊨ randomGraphTheory ∧
      Nonempty (SimpleGraph.radoPrimesGraph ≃g TauCeti.radoGraph)) ∧
    (¬ PaperLib.ModelTheory.UltraproductFraisse.IsUltrahomogeneous
        Language.graph Language.PathThreeVertex ∧
      ¬ Language.IsFraisse (Language.graph.age Language.PathThreeVertex) ∧
      ¬ (⊥ : SimpleGraph ℕ).HasExtensionProperty ∧
      ¬ (let := (⊥ : SimpleGraph ℕ).structure; ℕ ⊨ randomGraphTheory)) := by
  have hQE := hasQuantifierElimination_randomGraphTheory
  have hComp := isComplete_randomGraphTheory
  let := TauCeti.radoGraph.structure
  have hRado : ℕ ⊨ randomGraphTheory := (models_randomGraphTheory_iff ℕ).mpr
    ⟨inferInstance, by
      rw [SimpleGraph.simpleGraphOfStructure]; exact TauCeti.hasExtensionProperty_radoGraph⟩
  have hPrimes : (let := SimpleGraph.radoPrimesGraph.structure;
      SimpleGraph.RadoPrime ⊨ randomGraphTheory) := by
    let := SimpleGraph.radoPrimesGraph.structure
    exact (models_randomGraphTheory_iff _).mpr ⟨inferInstance, by
      rw [SimpleGraph.simpleGraphOfStructure]
      exact SimpleGraph.hasExtensionProperty_radoPrimesGraph⟩
  have hmod : ∀ ψ : Language.graph.Sentence, randomGraphTheory ⊨ᵇ ψ → ℕ ⊨ ψ := fun ψ hψ ↦
    hψ (Theory.ModelType.of randomGraphTheory ℕ) default default
  have hTheory :
      Language.graph.completeTheory ℕ = {φ : Language.graph.Sentence | randomGraphTheory ⊨ᵇ φ} := by
    ext φ; change ℕ ⊨ φ ↔ randomGraphTheory ⊨ᵇ φ
    constructor
    · intro hN; rcases hComp.2 φ with h1 | h2
      · exact h1
      · exact absurd hN ((Sentence.realize_not ℕ).mp (hmod (∼φ) h2))
    · exact fun h ↦ hmod φ h
  have hFL := PaperLib.ModelTheory.UltraproductFraisse.radoRandomGraph_fraisseLimit
  have hHom : ∀ {n : ℕ} (a b : Fin n → ℕ),
      TauCeti.SameAtomicType (L := Language.graph) a b ↔
        ∃ σ : ℕ ≃[Language.graph] ℕ, σ ∘ a = b :=
    (PaperLib.ModelTheory.UltraproductFraisse.internalScottRank_and_tupleHomogeneity_of_fraisseLimit
      hFL.2.2.1).2
  have hOrbits : ∀ n : ℕ, ∃ F : Finset (Fin n → ℕ), ∀ a : Fin n → ℕ, ∃ b ∈ F,
      ∃ σ : ℕ ≃[Language.graph] ℕ, σ ∘ a = b := fun n ↦ by
    classical
    let sig (a : Fin n → ℕ) : (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) :=
      (fun i j ↦ decide (a i = a j), fun i j ↦ decide (TauCeti.radoGraph.Adj (a i) (a j)))
    let pick (p : (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)) : Fin n → ℕ :=
      if h : ∃ a : Fin n → ℕ, sig a = p then h.choose else fun _ ↦ 0
    refine ⟨Finset.univ.image pick,
      fun a ↦ ⟨pick (sig a), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
    have hex : ∃ b : Fin n → ℕ, sig b = sig a := ⟨a, rfl⟩
    have hpick : sig (pick (sig a)) = sig a := by
      dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex
    have hsame : TauCeti.SameAtomicType (L := Language.graph) a (pick (sig a)) := by
      rw [SimpleGraph.sameAtomicType_iff TauCeti.radoGraph TauCeti.radoGraph]
      have h1 := congrArg Prod.fst hpick; have h2 := congrArg Prod.snd hpick
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · have h1ij := congrFun (congrFun h1 i) j
        dsimp only [sig] at h1ij
        exact decide_eq_decide.mp h1ij.symm
      · have h2ij := congrFun (congrFun h2 i) j
        dsimp only [sig] at h2ij
        exact decide_eq_decide.mp h2ij.symm
    exact (hHom a (pick (sig a))).mp hsame
  have hNotBot : ¬ (⊥ : SimpleGraph ℕ).HasExtensionProperty := by
    intro h; obtain ⟨z, _, hadj, _⟩ := SimpleGraph.hasExtensionProperty_def.mp h {0} ∅ (by simp)
    exact hadj 0 (by simp)
  exact ⟨hQE, hQE.isModelComplete,
    Theory.hasQuantifierElimination_iff_isSubstructureComplete.mp hQE,
    hComp, categorical_aleph0_randomGraphTheory.{w},
    ⟨hRado, hTheory, hQE.structure_of_model ℕ, hFL.2.2.1, hFL.2.2.2, hOrbits⟩,
    ⟨hPrimes, SimpleGraph.nonempty_iso_radoPrimesGraph_radoGraph⟩,
    PaperLib.ModelTheory.UltraproductFraisse.not_isUltrahomogeneous_pathThreeVertex,
    Language.not_isFraisse_age_pathThreeVertex, hNotBot, fun hM ↦ hNotBot (by
      let := (⊥ : SimpleGraph ℕ).structure
      obtain ⟨_, hG⟩ := (models_randomGraphTheory_iff ℕ).mp hM
      rwa [SimpleGraph.simpleGraphOfStructure] at hG)⟩

end PaperLib.ModelTheory.ScottKPTCooper
