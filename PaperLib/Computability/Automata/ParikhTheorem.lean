module

public import PaperLib.Computability.Automata.PushdownAutomata
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parikh's Theorem and the Two-Letter Permutation-Closed Converse

This module develops Parikh vectors and images (`Language.parikhVec`, `Language.parikhImage`),
permutation-closed languages (`Language.IsPermClosed`), explicit parse trees and one-hole pump
context trees (`ContextFreeGrammar.DerivationTree`, `ContextFreeGrammar.PumpTree`), Parikh's theorem
(`ContextFreeGrammar.isSemilinearSet_parikhImage`), and the two-letter converse showing that every
permutation-closed language over `Bool` with semilinear Parikh image is PDA-recognizable and
context-free (`Language.isPDARecognizable_iff_isSemilinearSet_of_isPermClosed`).

## Main declarations

* `Language.parikhVec`, `Language.parikhImage`, `Language.IsPermClosed`: Parikh vectors, Parikh
  images, and permutation-invariance of formal languages.
* `ContextFreeGrammar.DerivationForest`, `ContextFreeGrammar.DerivationTree`,
  `ContextFreeGrammar.PumpTree`, `ContextFreeGrammar.isSemilinearSet_parikhImage`: parse trees,
  pump context trees, grafting, and Parikh's theorem for context-free grammars.
* `Language.IsContextFree.isSemilinearSet_parikhImage`,
  `Language.IsPDARecognizable.isSemilinearSet_parikhImage`: semilinearity of Parikh images.
* `Language.isPDARecognizable_preimage_parikhVec_of_isLinearSet`,
  `Language.isPDARecognizable_preimage_parikhVec_of_isSemilinearSet`,
  `Language.isPDARecognizable_of_isPermClosed_of_isSemilinearSet`,
  `Language.isContextFree_of_isPermClosed_of_isSemilinearSet`,
  `Language.isPDARecognizable_iff_isSemilinearSet_of_isPermClosed`,
  `Language.isContextFree_iff_isSemilinearSet_of_isPermClosed`: two-letter converse.
* `Language.balancedABLanguage`, `Language.majorityTrueLanguage`: concrete non-regular witnesses.
-/

public section
open scoped Pointwise
open Language (PushdownAutomaton)
universe u

/-! ### Part 1: Parikh Vectors, Parikh Images, and Permutation-Closed Languages -/

namespace Language
section ParikhBasic
variable {α : Type u}
section DecidableEq
variable [DecidableEq α]
/-- The Parikh vector of a word `w : List α`, mapping each `a : α` to `w.count a`. -/
def parikhVec (w : List α) : α → ℕ := fun a ↦ w.count a
theorem parikhVec_def (w : List α) : parikhVec w = fun a ↦ w.count a := by rfl
@[simp] theorem parikhVec_apply (w : List α) (a : α) : parikhVec w a = w.count a := by rfl
@[simp] theorem parikhVec_nil : parikhVec ([] : List α) = 0 := by ext a; simp [parikhVec]
theorem parikhVec_singleton (a : α) : parikhVec [a] = Pi.single a 1 := by
  ext b; by_cases h : b = a; · subst h; simp [parikhVec]
  · simp [parikhVec, h, Ne.symm h]
@[simp] theorem parikhVec_cons (a : α) (w : List α) :
    parikhVec (a :: w) = Pi.single a 1 + parikhVec w := by
  ext b; by_cases h : b = a; · subst h; simp [parikhVec, add_comm]
  · simp [parikhVec, h, Ne.symm h]
@[simp] theorem parikhVec_append (u v : List α) :
    parikhVec (u ++ v) = parikhVec u + parikhVec v := by ext b; simp [parikhVec, List.count_append]
@[simp] theorem parikhVec_replicate (n : ℕ) (a : α) :
    parikhVec (List.replicate n a) = Pi.single a n := by
  ext b; by_cases h : b = a; · subst h; simp [parikhVec]
  · simp [parikhVec, List.count_replicate, h, Ne.symm h]
/-- Permuted words have identical Parikh vectors. -/
theorem parikhVec_eq_of_perm {u v : List α} (h : u.Perm v) : parikhVec u = parikhVec v := by
  ext a; exact h.count_eq a
/-- Two words over `α` are permutations of one another iff they have the same Parikh vector. -/
theorem perm_iff_parikhVec_eq {u v : List α} : u.Perm v ↔ parikhVec u = parikhVec v := by
  rw [List.perm_iff_count, funext_iff]; rfl
/-- The Parikh image of a language `L : Language α` is `parikhVec '' L`. -/
def parikhImage (L : Language α) : Set (α → ℕ) := parikhVec '' L
theorem parikhImage_def (L : Language α) : parikhImage L = parikhVec '' L := by rfl
@[simp] theorem mem_parikhImage_iff {L : Language α} {v : α → ℕ} :
    v ∈ parikhImage L ↔ ∃ w ∈ L, parikhVec w = v := by rfl
theorem parikhVec_mem_parikhImage {L : Language α} {w : List α} (hw : w ∈ L) :
    parikhVec w ∈ parikhImage L := ⟨w, hw, rfl⟩
@[simp] theorem parikhImage_zero : parikhImage (0 : Language α) = ∅ := Set.image_empty parikhVec
@[simp] theorem parikhImage_one : parikhImage (1 : Language α) = {0} := by
  ext v; simp only [mem_parikhImage_iff, Language.mem_one, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨w, rfl, rfl⟩; simp, by rintro rfl; exact ⟨[], rfl, by simp⟩⟩
@[simp] theorem parikhImage_add (L₁ L₂ : Language α) :
    parikhImage (L₁ + L₂) = parikhImage L₁ ∪ parikhImage L₂ := Set.image_union parikhVec L₁ L₂
end DecidableEq
/-- A language `L` is permutation-closed if membership is invariant under `List.Perm`. -/
def IsPermClosed (L : Language α) : Prop := ∀ u v : List α, u.Perm v → (u ∈ L ↔ v ∈ L)
theorem isPermClosed_def (L : Language α) :
    L.IsPermClosed = ∀ u v : List α, u.Perm v → (u ∈ L ↔ v ∈ L) := by rfl
theorem isPermClosed_iff {L : Language α} :
    L.IsPermClosed ↔ ∀ u v : List α, u.Perm v → (u ∈ L ↔ v ∈ L) := by rfl
theorem IsPermClosed.mem_of_perm {L : Language α} (hL : L.IsPermClosed) {u v : List α}
    (hp : u.Perm v) (hu : u ∈ L) : v ∈ L := (hL u v hp).mp hu
/-- For a permutation-closed language `L`, `w ∈ L ↔ parikhVec w ∈ parikhImage L`. -/
theorem IsPermClosed.mem_iff_parikhVec_mem [DecidableEq α] {L : Language α}
    (hL : L.IsPermClosed) {w : List α} : w ∈ L ↔ parikhVec w ∈ parikhImage L :=
  ⟨parikhVec_mem_parikhImage, fun ⟨_, hu, heq⟩ ↦ hL.mem_of_perm (perm_iff_parikhVec_eq.mpr heq) hu⟩
/-- Any preimage language `{w | parikhVec w ∈ s}` is permutation-closed. -/
theorem isPermClosed_preimage_parikhVec [DecidableEq α] (s : Set (α → ℕ)) :
    IsPermClosed ({w : List α | parikhVec w ∈ s} : Language α) := fun u v hp ↦ by
  change parikhVec u ∈ s ↔ parikhVec v ∈ s; rw [parikhVec_eq_of_perm hp]
end ParikhBasic
end Language

/-! ### Part 2: Parse Trees, Pump Context Trees, and Parikh's Theorem -/
namespace ContextFreeGrammar
section ParseAndPumpTrees
variable {α : Type u}
/-- A terminal parse forest of a context-free grammar `g` expanding `s : List (Symbol α g.NT)`. -/
inductive DerivationForest (g : ContextFreeGrammar α) : List (Symbol α g.NT) → Type u
  | nil : DerivationForest g []
  | terminal (a : α) {s : List (Symbol α g.NT)} (rest : DerivationForest g s) :
      DerivationForest g (.terminal a :: s)
  | rule (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules) {s : List (Symbol α g.NT)}
      (children : DerivationForest g r.output) (rest : DerivationForest g s) :
      DerivationForest g (.nonterminal r.input :: s)
/-- A terminal parse tree of a context-free grammar `g` rooted at nonterminal `A : g.NT`. -/
structure DerivationTree (g : ContextFreeGrammar α) (A : g.NT) : Type u where
  /-- Production rule applied at the root. -/
  rule : ContextFreeRule α g.NT
  /-- Membership of `rule` in `g.rules`. -/
  ruleMem : rule ∈ g.rules
  /-- Agreement of `rule.input` with `A`. -/
  inputEq : rule.input = A
  /-- Parse forest expanding `rule.output`. -/
  children : DerivationForest g rule.output
namespace DerivationForest
variable {g : ContextFreeGrammar α}
/-- Terminal word yielded by a parse forest. -/
def yield : ∀ {s : List (Symbol α g.NT)}, DerivationForest g s → List α
  | _, .nil => [] | _, .terminal a rest => a :: rest.yield
  | _, .rule _ _ children rest => children.yield ++ rest.yield
/-- Maximum tree height among the trees in a parse forest. -/
def maxHeight : ∀ {s : List (Symbol α g.NT)}, DerivationForest g s → ℕ
  | _, .nil => 0 | _, .terminal _ rest => rest.maxHeight
  | _, .rule _ _ children rest => max (1 + children.maxHeight) rest.maxHeight
/-- Total number of rule applications in a parse forest. -/
def size : ∀ {s : List (Symbol α g.NT)}, DerivationForest g s → ℕ
  | _, .nil => 0 | _, .terminal _ rest => rest.size
  | _, .rule _ _ children rest => 1 + children.size + rest.size
/-- Finite set of nonterminals expanded anywhere in a parse forest. -/
def nonterminals [DecidableEq g.NT] : ∀ {s : List (Symbol α g.NT)}, DerivationForest g s →
    Finset g.NT
  | _, .nil => ∅ | _, .terminal _ rest => rest.nonterminals
  | _, .rule r _ children rest => insert r.input (children.nonterminals ∪ rest.nonterminals)
/-- Concatenate two parse forests. -/
def append : ∀ {s₁ s₂ : List (Symbol α g.NT)},
    DerivationForest g s₁ → DerivationForest g s₂ → DerivationForest g (s₁ ++ s₂)
  | _, _, .nil, f₂ => f₂ | _, _, .terminal a rest, f₂ => .terminal a (rest.append f₂)
  | _, _, .rule r hr children rest, f₂ => .rule r hr children (rest.append f₂)
/-- Transport a parse forest along an equality of symbol lists. -/
def castSym {s₁ s₂ : List (Symbol α g.NT)} (h : s₁ = s₂) (f : DerivationForest g s₁) :
    DerivationForest g s₂ := h ▸ f
@[simp] lemma yield_castSym {s₁ s₂ : List (Symbol α g.NT)} (h : s₁ = s₂)
    (f : DerivationForest g s₁) : (f.castSym h).yield = f.yield := by cases h; rfl
@[simp] lemma maxHeight_castSym {s₁ s₂ : List (Symbol α g.NT)} (h : s₁ = s₂)
    (f : DerivationForest g s₁) : (f.castSym h).maxHeight = f.maxHeight := by cases h; rfl
@[simp] lemma size_castSym {s₁ s₂ : List (Symbol α g.NT)} (h : s₁ =
  s₂) (f : DerivationForest g s₁) :
    (f.castSym h).size = f.size := by cases h; rfl
@[simp] lemma nonterminals_castSym [DecidableEq g.NT] {s₁ s₂ : List (Symbol α g.NT)} (h : s₁ = s₂)
    (f : DerivationForest g s₁) : (f.castSym h).nonterminals = f.nonterminals := by cases h; rfl
@[simp] lemma yield_append {s₁ s₂ : List (Symbol α g.NT)} (f₁ : DerivationForest g s₁)
    (f₂ : DerivationForest g s₂) : (f₁.append f₂).yield = f₁.yield ++ f₂.yield := by
  induction f₁ with
  | nil => rfl | terminal _ _ ih => simp [append, yield, ih]
  | rule _ _ _ _ _ ihr => simp [append, yield, ihr, List.append_assoc]
@[simp] lemma maxHeight_append {s₁ s₂ : List (Symbol α g.NT)} (f₁ : DerivationForest g s₁)
    (f₂ : DerivationForest g s₂) : (f₁.append f₂).maxHeight = max f₁.maxHeight f₂.maxHeight := by
  induction f₁ with
  | nil => simp [append, maxHeight] | terminal _ _ ih => simp [append, maxHeight, ih]
  | rule _ _ _ _ _ ihr => simp [append, maxHeight, ihr, max_assoc]
@[simp] lemma size_append {s₁ s₂ : List (Symbol α g.NT)} (f₁ : DerivationForest g s₁)
    (f₂ : DerivationForest g s₂) : (f₁.append f₂).size = f₁.size + f₂.size := by
  induction f₁ with
  | nil => simp [append, size] | terminal _ _ ih => simp [append, size, ih]
  | rule _ _ _ _ _ ihr => simp only [append, size, ihr]; omega
@[simp] lemma nonterminals_append [DecidableEq g.NT] {s₁ s₂ : List (Symbol α g.NT)}
    (f₁ : DerivationForest g s₁) (f₂ : DerivationForest g s₂) :
    (f₁.append f₂).nonterminals = f₁.nonterminals ∪ f₂.nonterminals := by
  induction f₁ with
  | nil => simp [append, nonterminals] | terminal _ _ ih => simp [append, nonterminals, ih]
  | rule _ _ _ _ _ ihr => simp [append, nonterminals, ihr, Finset.insert_union, Finset.union_assoc]
/-- Left half of a parse forest for `s₁ ++ s₂`. -/
def splitLeft : ∀ (s₁ : List (Symbol α g.NT)) {s₂ : List (Symbol α g.NT)},
    DerivationForest g (s₁ ++ s₂) → DerivationForest g s₁
  | [], _, _ => .nil | .terminal _ :: xs, _, .terminal a rest => .terminal a (splitLeft xs rest)
  | .nonterminal _ :: xs, _, .rule r hr children rest => .rule r hr children (splitLeft xs rest)
/-- Right half of a parse forest for `s₁ ++ s₂`. -/
def splitRight : ∀ (s₁ : List (Symbol α g.NT)) {s₂ : List (Symbol α g.NT)},
    DerivationForest g (s₁ ++ s₂) → DerivationForest g s₂
  | [], _, f => f | .terminal _ :: xs, _, .terminal _ rest => splitRight xs rest
  | .nonterminal _ :: xs, _, .rule _ _ _ rest => splitRight xs rest
@[simp] lemma append_splitLeft_splitRight :
    ∀ (s₁ : List (Symbol α g.NT)) {s₂ : List (Symbol α g.NT)} (f : DerivationForest g (s₁ ++ s₂)),
      (f.splitLeft s₁).append (f.splitRight s₁) = f
  | [], _, _ => rfl
  | .terminal _ :: xs, _, .terminal a r =>
    congrArg (DerivationForest.terminal a) (append_splitLeft_splitRight xs r)
  | .nonterminal _ :: xs, _, .rule r h c t =>
    congrArg (DerivationForest.rule r h c) (append_splitLeft_splitRight xs t)
lemma derives_yield {s : List (Symbol α g.NT)} (f : DerivationForest g s) :
    g.Derives s (f.yield.map Symbol.terminal) := by
  induction f with
  | nil => exact Derives.refl []
  | terminal a _ ih => simpa [yield, List.map_cons] using ih.append_left [Symbol.terminal a]
  | @rule r hr s₀ _ _ ihc ihr =>
    have h1 : g.Derives (.nonterminal r.input :: s₀) (r.output ++ s₀) :=
      Relation.ReflTransGen.single ⟨r, hr, ContextFreeRule.Rewrites.head s₀⟩
    simpa [yield, List.map_append] using h1.trans ((ihc.append_right s₀).trans (ihr.append_left _))
lemma nonterminals_subset_ruleInputs [DecidableEq g.NT] {s : List (Symbol α g.NT)}
    (f : DerivationForest g s) : f.nonterminals ⊆ g.rules.image ContextFreeRule.input := by
  induction f with
  | nil => simp [nonterminals] | terminal _ _ ih => exact ih
  | rule r hr _ _ ihc ihr =>
    intro x hx; simp only [nonterminals, Finset.mem_insert, Finset.mem_union] at hx
    exact hx.elim (fun h ↦ h ▸ Finset.mem_image_of_mem _ hr) (fun h ↦ h.elim (ihc ·) (ihr ·))
end DerivationForest

namespace DerivationTree
variable {g : ContextFreeGrammar α}
/-- Terminal word yielded at the leaves of a parse tree. -/
def yield {A : g.NT} (t : DerivationTree g A) : List α := t.children.yield
/-- Height of a parse tree (`1 + t.children.maxHeight`). -/
def height {A : g.NT} (t : DerivationTree g A) : ℕ := 1 + t.children.maxHeight
/-- Number of rule applications in a parse tree (`1 + t.children.size`). -/
def size {A : g.NT} (t : DerivationTree g A) : ℕ := 1 + t.children.size
/-- Finite set of nonterminals occurring in a parse tree. -/
def nonterminals [DecidableEq g.NT] {A : g.NT} (t : DerivationTree g A) : Finset g.NT :=
  insert A t.children.nonterminals
/-- Prepend a parse tree onto a parse forest. -/
def consForest {A : g.NT} (t : DerivationTree g A) {s : List (Symbol α g.NT)}
    (rest : DerivationForest g s) : DerivationForest g (.nonterminal A :: s) :=
  (DerivationForest.rule t.rule t.ruleMem t.children rest).castSym (by rw [t.inputEq])
/-- Extract the leading parse tree from a parse forest on `.nonterminal A :: s`. -/
def ofConsForest {A : g.NT} {s : List (Symbol α g.NT)}
    (f : DerivationForest g (.nonterminal A :: s)) :
    {p : DerivationTree g A × DerivationForest g s // p.1.consForest p.2 = f} :=
  match f with | .rule r hr children rest => ⟨(⟨r, hr, rfl, children⟩, rest), rfl⟩
@[simp] lemma yield_consForest {A : g.NT} (t : DerivationTree g A) {s : List (Symbol α g.NT)}
    (rest : DerivationForest g s) : (t.consForest rest).yield = t.yield ++ rest.yield := by
  rcases t with ⟨_, _, rfl, _⟩; rfl
@[simp] lemma maxHeight_consForest {A : g.NT} (t : DerivationTree g A) {s : List (Symbol α g.NT)}
    (rest : DerivationForest g s) : (t.consForest rest).maxHeight =
      max t.height rest.maxHeight := by
  rcases t with ⟨_, _, rfl, _⟩; rfl
@[simp] lemma size_consForest {A : g.NT} (t : DerivationTree g A) {s : List (Symbol α g.NT)}
    (rest : DerivationForest g s) : (t.consForest rest).size = t.size + rest.size := by
  rcases t with ⟨_, _, rfl, _⟩; rfl
@[simp] lemma nonterminals_consForest [DecidableEq g.NT] {A : g.NT} (t : DerivationTree g A)
    {s : List (Symbol α g.NT)} (rest : DerivationForest g s) :
    (t.consForest rest).nonterminals = t.nonterminals ∪ rest.nonterminals := by
  rcases t with ⟨_, _, rfl, _⟩
  simp [consForest, nonterminals, DerivationForest.nonterminals, Finset.insert_union]
lemma one_le_height {A : g.NT} (t : DerivationTree g A) : 1 ≤ t.height := Nat.le_add_right 1 _
lemma root_mem_nonterminals [DecidableEq g.NT] {A : g.NT} (t : DerivationTree g A) :
    A ∈ t.nonterminals := Finset.mem_insert_self A _
lemma nonterminals_subset_ruleInputs [DecidableEq g.NT] {A : g.NT} (t : DerivationTree g A) :
    t.nonterminals ⊆ g.rules.image ContextFreeRule.input := fun _ hx ↦
  (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ t.inputEq ▸ Finset.mem_image_of_mem _ t.ruleMem)
    (t.children.nonterminals_subset_ruleInputs ·)
/-- Every parse tree rooted at `A` witnesses `[A] ⇒* yield.map terminal`. -/
theorem derives_yield {A : g.NT} (t : DerivationTree g A) :
    g.Derives [.nonterminal A] (t.yield.map Symbol.terminal) := by
  simpa [DerivationForest.yield] using (t.consForest .nil).derives_yield
end DerivationTree

private lemma exists_forest_map_terminal {g : ContextFreeGrammar α} :
    ∀ w : List α, ∃ f : DerivationForest g (w.map Symbol.terminal), f.yield = w
  | [] => ⟨.nil, rfl⟩
  | a :: w => let ⟨f, hf⟩ := exists_forest_map_terminal w; ⟨.terminal a f, congrArg (a :: ·) hf⟩
private lemma exists_forest_of_derives {g : ContextFreeGrammar α}
    {u v : List (Symbol α g.NT)} (h : g.Derives u v) {w : List α}
    (hv : ∃ f : DerivationForest g v, f.yield = w) : ∃ f : DerivationForest g u, f.yield = w := by
  change Relation.ReflTransGen _ _ _ at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hprod _ ih =>
    obtain ⟨fv, hfv⟩ := ih; rcases hprod with ⟨r, hr, hrw⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    let fpm := fv.splitLeft (p ++ r.output); let fq := fv.splitRight (p ++ r.output)
    have h₁ : fpm.yield ++ fq.yield = fv.yield := by
      rw [← DerivationForest.yield_append, fv.append_splitLeft_splitRight]
    let fp := fpm.splitLeft p; let fmid := fpm.splitRight p
    have h₂ : fp.yield ++ fmid.yield = fpm.yield := by
      rw [← DerivationForest.yield_append, fpm.append_splitLeft_splitRight]
    refine ⟨(fp.append (.rule r hr fmid fq)).castSym (by simp [List.append_assoc]), ?_⟩
    simp [DerivationForest.yield, ← hfv, ← h₁, ← h₂, List.append_assoc]
/-- A nonterminal `A` derives `w.map Symbol.terminal` iff `w` is the yield of a parse tree. -/
theorem derives_terminal_iff_exists_derivationTree {g : ContextFreeGrammar α} {A : g.NT}
    {w : List α} :
    g.Derives [.nonterminal A] (w.map Symbol.terminal) ↔ ∃ t : DerivationTree g A, t.yield = w := by
  refine ⟨fun h ↦ ?_, by rintro ⟨t, rfl⟩; exact t.derives_yield⟩
  obtain ⟨f, hf⟩ := exists_forest_of_derives h (exists_forest_map_terminal w)
  obtain ⟨⟨t, rest⟩, htr⟩ := DerivationTree.ofConsForest f; cases rest
  exact ⟨t, by simpa [← htr, DerivationForest.yield] using hf⟩
/-- Membership `w ∈ g.language` iff `w` is the yield of a parse tree rooted at `g.initial`. -/
theorem mem_language_iff_exists_derivationTree {g : ContextFreeGrammar α} {w : List α} :
    w ∈ g.language ↔ ∃ t : DerivationTree g g.initial, t.yield = w :=
  derives_terminal_iff_exists_derivationTree

/-- A one-hole context tree of `g` rooted at `A` with a single unexpanded nonterminal hole `B`. -/
inductive PumpTree (g : ContextFreeGrammar α) : g.NT → g.NT → Type u
  | hole (A : g.NT) : PumpTree g A A
  | step (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
      (pre post : List (Symbol α g.NT)) (C : g.NT)
      (hSplit : pre ++ .nonterminal C :: post = r.output)
      {B : g.NT} (leftSide : DerivationForest g pre) (trunk : PumpTree g C B)
      (rightSide : DerivationForest g post) : PumpTree g r.input B

namespace PumpTree
variable {g : ContextFreeGrammar α}
/-- Graft a parse tree `t : DerivationTree g B` into the unique hole of `p : PumpTree g A B`. -/
def graft : ∀ {A B : g.NT}, PumpTree g A B → DerivationTree g B → DerivationTree g A
  | _, _, .hole _, t => t
  | _, _, .step r hr _ _ _ hSplit lS trunk rS, t =>
    ⟨r, hr, rfl, (lS.append ((trunk.graft t).consForest rS)).castSym hSplit⟩
/-- Compose two one-hole pump context trees by plugging `p₂` into the hole of `p₁`. -/
def comp : ∀ {A B C : g.NT}, PumpTree g A B → PumpTree g B C → PumpTree g A C
  | _, _, _, .hole _, p₂ => p₂
  | _, _, _, .step r hr pre post C' hSplit lS trunk rS, p₂ =>
    .step r hr pre post C' hSplit lS (trunk.comp p₂) rS
/-- Terminal yield contributed by a pump context tree around its hole. -/
def yield : ∀ {A B : g.NT}, PumpTree g A B → List α
  | _, _, .hole _ => [] | _, _, .step _ _ _ _ _ _ lS trunk rS => lS.yield ++ trunk.yield ++ rS.yield
/-- Height of a pump context tree. -/
def height : ∀ {A B : g.NT}, PumpTree g A B → ℕ
  | _, _, .hole _ => 0
  | _, _, .step _ _ _ _ _ _ lS trunk rS => 1 + max lS.maxHeight (max trunk.height rS.maxHeight)
/-- Number of rule applications in a pump context tree (`0` on `.hole`). -/
def size : ∀ {A B : g.NT}, PumpTree g A B → ℕ
  | _, _, .hole _ => 0 | _, _, .step _ _ _ _ _ _ lS trunk rS => 1 + lS.size + trunk.size + rS.size
/-- Finite set of nonterminals occurring in a pump context tree (including its hole). -/
def nonterminals [DecidableEq g.NT] : ∀ {A B : g.NT}, PumpTree g A B → Finset g.NT
  | _, _, .hole A => {A}
  | _, _, .step r _ _ _ _ _ lS trunk rS =>
    insert r.input (lS.nonterminals ∪ trunk.nonterminals ∪ rS.nonterminals)
@[simp] theorem graft_hole {A : g.NT} (t : DerivationTree g A) : (PumpTree.hole A).graft t = t := by
  rfl
@[simp] theorem graft_comp {A B C : g.NT} (p₁ : PumpTree g A B) (p₂ : PumpTree g B C)
    (t : DerivationTree g C) : (p₁.comp p₂).graft t = p₁.graft (p₂.graft t) := by
  induction p₁ with | hole => rfl | step _ _ _ _ _ _ _ _ _ ih => simp [comp, graft, ih p₂]
lemma root_mem_nonterminals [DecidableEq g.NT] {A B : g.NT} (p : PumpTree g A B) :
    A ∈ p.nonterminals := by cases p <;> simp [nonterminals]
lemma nonterminals_graft [DecidableEq g.NT] {A B : g.NT} (p : PumpTree g A B)
    (t : DerivationTree g B) : (p.graft t).nonterminals = p.nonterminals ∪ t.nonterminals := by
  induction p with
  | hole =>
    ext x; simp only [graft, nonterminals, Finset.singleton_union, Finset.mem_insert]
    exact ⟨Or.inr, fun hx ↦ hx.elim (fun h ↦ h ▸ t.root_mem_nonterminals) id⟩
  | step r _ _ _ _ hSplit lS trunk rS ih =>
    change insert r.input
      ((lS.append ((trunk.graft t).consForest rS)).castSym hSplit).nonterminals = _
    simp only [nonterminals, DerivationForest.nonterminals_castSym,
      DerivationForest.nonterminals_append,
      DerivationTree.nonterminals_consForest, ih t]
    ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
lemma nonterminals_comp [DecidableEq g.NT] {A B C : g.NT} (p₁ : PumpTree g A B)
    (p₂ : PumpTree g B C) : (p₁.comp p₂).nonterminals = p₁.nonterminals ∪ p₂.nonterminals := by
  induction p₁ with
  | hole =>
    ext x; simp only [comp, nonterminals, Finset.singleton_union, Finset.mem_insert]
    exact ⟨Or.inr, fun hx ↦ hx.elim (fun h ↦ h ▸ p₂.root_mem_nonterminals) id⟩
  | step _ _ _ _ _ _ _ _ _ ih =>
    simp only [comp, nonterminals, ih p₂]; ext x; simp only [Finset.mem_insert, Finset.mem_union]
    tauto
lemma size_graft {A B : g.NT} (p : PumpTree g A B) (t : DerivationTree g B) :
    (p.graft t).size = p.size + t.size := by
  induction p with
  | hole => simp [graft, size]
  | step _ _ _ _ _ hSplit lS trunk rS ih =>
    change 1 + ((lS.append ((trunk.graft t).consForest rS)).castSym hSplit).size = _
    simp only [size, DerivationForest.size_castSym, DerivationForest.size_append,
      DerivationTree.size_consForest, ih t]; omega
lemma size_comp {A B C : g.NT} (p₁ : PumpTree g A B) (p₂ : PumpTree g B C) :
    (p₁.comp p₂).size = p₁.size + p₂.size := by
  induction p₁ with | hole => simp [comp, size] | step _ _ _ _ _ _ _ _ _ ih =>
    simp only [comp, size, ih p₂]; omega
lemma height_le_graft {A B : g.NT} (p : PumpTree g A B) (t : DerivationTree g B) :
    p.height ≤ (p.graft t).height := by
  induction p with
  | hole => exact Nat.zero_le _
  | step _ _ _ _ _ hSplit lS trunk rS ih =>
    change _ ≤ 1 + ((lS.append ((trunk.graft t).consForest rS)).castSym hSplit).maxHeight
    simp only [height, DerivationForest.maxHeight_castSym, DerivationForest.maxHeight_append,
      DerivationTree.maxHeight_consForest]; have := ih t; omega
lemma graft_height_ge {A B : g.NT} (p : PumpTree g A B) (t : DerivationTree g B) :
    t.height ≤ (p.graft t).height := by
  induction p with
  | hole => exact le_rfl
  | step _ _ _ _ _ hSplit lS trunk rS ih =>
    change t.height ≤ 1 + ((lS.append ((trunk.graft t).consForest rS)).castSym hSplit).maxHeight
    simp only [DerivationForest.maxHeight_castSym, DerivationForest.maxHeight_append,
      DerivationTree.maxHeight_consForest]; have := ih t; omega
/-- Grafting a parse tree into a pump context tree adds their Parikh vectors. -/
theorem parikhVec_graft [DecidableEq α] {A B : g.NT} (p : PumpTree g A B) (t : DerivationTree g B) :
    Language.parikhVec (p.graft t).yield =
      Language.parikhVec p.yield + Language.parikhVec t.yield := by
  induction p with
  | hole => simp [graft, yield]
  | step _ _ _ _ _ hSplit lS trunk rS ih =>
    change Language.parikhVec ((lS.append ((trunk.graft t).consForest rS)).castSym hSplit).yield = _
    simp only [yield, DerivationForest.yield_castSym, DerivationForest.yield_append,
      DerivationTree.yield_consForest, Language.parikhVec_append, ih t]
    ext a; simp only [Pi.add_apply]; omega
end PumpTree

section ParikhProof
variable {g : ContextFreeGrammar α}
private lemma split_forest_at_nonterminal [DecidableEq g.NT] {s : List (Symbol α g.NT)}
    (f : DerivationForest g s) {X : g.NT} (hX : X ∈ f.nonterminals) :
    ∃ (pre post : List (Symbol α g.NT)) (C : g.NT) (hSplit : pre ++ .nonterminal C :: post = s)
      (lS : DerivationForest g pre) (ctx : PumpTree g C X) (sub : DerivationTree g X)
      (rS : DerivationForest g post),
      f = (lS.append ((ctx.graft sub).consForest rS)).castSym hSplit := by
  induction f with
  | nil => simp [DerivationForest.nonterminals] at hX
  | terminal a _ ih =>
    obtain ⟨pre, post, C, rfl, lS, ctx, sub, rS, hf⟩ := ih hX
    exact ⟨.terminal a :: pre, post, C, rfl, .terminal a lS, ctx, sub, rS,
      by simpa [DerivationForest.append,
        DerivationForest.castSym] using congrArg (DerivationForest.terminal a) hf⟩
  | @rule r hr s₀ children rest ihc ihr =>
    simp only [DerivationForest.nonterminals, Finset.mem_insert, Finset.mem_union] at hX
    rcases hX with rfl | hXc | hXr
    · exact ⟨[], s₀, r.input, rfl, .nil, .hole r.input, ⟨r, hr, rfl, children⟩, rest, rfl⟩
    · obtain ⟨pre, post, C, hSplit, lS, ctx, sub, rS, hf⟩ := ihc hXc
      exact ⟨[], s₀, r.input, rfl, .nil, .step r hr pre post C hSplit lS ctx rS, sub, rest,
        by rw [hf]; rfl⟩
    · obtain ⟨pre, post, C, rfl, lS, ctx, sub, rS, hf⟩ := ihr hXr
      exact ⟨.nonterminal r.input :: pre, post, C, rfl, .rule r hr children lS, ctx, sub, rS,
        by simpa [DerivationForest.append, DerivationForest.castSym] using
          congrArg (DerivationForest.rule r hr children) hf⟩
private lemma exists_decomp_of_mem_nonterminals [DecidableEq g.NT] {R X : g.NT}
    (t : DerivationTree g R) (hX : X ∈ t.nonterminals) :
    ∃ (ctx : PumpTree g R X) (sub : DerivationTree g X), t = ctx.graft sub := by
  rcases t with ⟨r, hr, rfl, children⟩; rcases Finset.mem_insert.mp hX with rfl | hXc
  · exact ⟨.hole r.input, ⟨r, hr, rfl, children⟩, rfl⟩
  · obtain ⟨pre, post, C, hSplit, lS, ctx, sub, rS, hf⟩ := split_forest_at_nonterminal children hXc
    exact ⟨.step r hr pre post C hSplit lS ctx rS, sub, by simp [PumpTree.graft, hf]⟩
private lemma split_forest_at_maxHeight {s : List (Symbol α g.NT)} {h : ℕ} (hh : 1 ≤ h)
    (f : DerivationForest g s) (hf : f.maxHeight = h) :
    ∃ (pre post : List (Symbol α g.NT)) (B : g.NT) (hSplit : pre ++ .nonterminal B :: post = s)
      (lS : DerivationForest g pre) (t' : DerivationTree g B) (rS : DerivationForest g post),
      t'.height = h ∧ f = (lS.append (t'.consForest rS)).castSym hSplit := by
  induction f with
  | nil => simp [DerivationForest.maxHeight] at hf; omega
  | terminal a _ ih =>
    obtain ⟨pre, post, B, rfl, lS, t', rS, ht', hrest⟩ := ih hf
    exact ⟨.terminal a :: pre, post, B, rfl, .terminal a lS, t', rS, ht', by
      simpa [DerivationForest.append,
        DerivationForest.castSym] using congrArg (DerivationForest.terminal a) hrest⟩
  | @rule r hr s₀ children rest _ ihr =>
    simp only [DerivationForest.maxHeight] at hf
    rcases max_choice (1 + children.maxHeight) rest.maxHeight with hmax | hmax <;> rw [hmax] at hf
    · exact ⟨[], s₀, r.input, rfl, .nil, ⟨r, hr, rfl, children⟩, rest, hf, rfl⟩
    · obtain ⟨pre, post, B, rfl, lS, t', rS, ht', hrest⟩ := ihr hf
      exact ⟨.nonterminal r.input :: pre, post, B, rfl, .rule r hr children lS, t', rS, ht',
        by simpa [DerivationForest.append, DerivationForest.castSym] using
          congrArg (DerivationForest.rule r hr children) hrest⟩
private lemma peel_one_step {A : g.NT} {h : ℕ} (hh : 1 ≤ h) (t : DerivationTree g A)
    (ht : t.height = h + 1) : ∃ (B : g.NT) (s : PumpTree g A B) (t' : DerivationTree g B),
      0 < s.size ∧ t = s.graft t' ∧ t'.height = h := by
  rcases t with ⟨r, hr, rfl, children⟩; simp only [DerivationTree.height] at ht
  obtain ⟨pre, post, B, hSplit, lS, t', rS, ht', hch⟩ :=
    split_forest_at_maxHeight hh children (by omega)
  exact ⟨B, .step r hr pre post B hSplit lS (.hole B) rS, t', by simp [PumpTree.size],
    by simp [PumpTree.graft, hch], ht'⟩
private inductive PumpChain (g : ContextFreeGrammar α) : ℕ → g.NT → g.NT → Type u
  | nil (A : g.NT) : PumpChain g 0 A A
  | cons {n : ℕ} {A B C : g.NT} (head : PumpTree g A B) (hpos : 0 < head.size)
      (tail : PumpChain g n B C) : PumpChain g (n + 1) A C
private def pumpChainToTree : ∀ {n : ℕ} {A B : g.NT}, PumpChain g n A B → PumpTree g A B
  | _, _, _, .nil A => .hole A
  | _, _, _, .cons head _ tail => head.comp (pumpChainToTree tail)
private def pumpChainNodes : ∀ {n : ℕ} {A B : g.NT}, PumpChain g n A B → List g.NT
  | _, _, _, .nil A => [A] | _, A, _, .cons _ _ tail => A :: pumpChainNodes tail
private lemma pumpChainNodes_length {n : ℕ} {A B : g.NT} (c : PumpChain g n A B) :
    (pumpChainNodes c).length = n + 1 := by
  induction c with | nil => rfl | cons _ _ _ ih => simp [pumpChainNodes, ih]
private lemma pumpChainNodes_subset_nonterminals [DecidableEq g.NT] {n : ℕ} {A B : g.NT}
    (c : PumpChain g n A B) : ∀ x ∈ pumpChainNodes c, x ∈ (pumpChainToTree c).nonterminals := by
  induction c with
  | nil => intro x hx; rw [pumpChainNodes, List.mem_singleton] at hx; subst hx
           simp [pumpChainToTree, PumpTree.nonterminals]
  | cons head _ tail ih =>
    intro x hx; rw [pumpChainNodes, List.mem_cons] at hx
    rw [pumpChainToTree, PumpTree.nonterminals_comp, Finset.mem_union]
    exact hx.elim (fun h ↦ Or.inl (h ▸ head.root_mem_nonterminals)) (Or.inr ∘ ih x)
private lemma split_pumpChain_at_mem {n : ℕ} {A B D : g.NT} (c : PumpChain g n A B)
    (hD : D ∈ pumpChainNodes c) : ∃ (p₁ : PumpTree g A D) (p₂ : PumpTree g D B),
      ∀ t : DerivationTree g B, (pumpChainToTree c).graft t = p₁.graft (p₂.graft t) := by
  induction c with
  | nil =>
    rw [pumpChainNodes, List.mem_singleton] at hD; subst hD; exact ⟨.hole D, .hole D, fun _ ↦ rfl⟩
  | cons head _ tail ih =>
    rcases List.mem_cons.mp hD with rfl | hD
    · exact ⟨.hole D, head.comp (pumpChainToTree tail), fun _ ↦ rfl⟩
    · obtain ⟨p₁, p₂, hp⟩ := ih hD; exact ⟨head.comp p₁, p₂, fun t ↦ by simp [pumpChainToTree, hp]⟩
private lemma split_pumpChain_of_not_nodup {n : ℕ} {A B : g.NT} (c : PumpChain g n A B)
    (hnd : ¬ (pumpChainNodes c).Nodup) :
    ∃ (D : g.NT) (pre : PumpTree g A D) (mid : PumpTree g D D) (post : PumpTree g D B),
      0 < mid.size ∧
      ∀ t : DerivationTree g B, (pumpChainToTree c).graft t =
        pre.graft (mid.graft (post.graft t)) := by
  induction c with
  | nil A => exact (hnd (List.nodup_singleton A)).elim
  | @cons _ A₀ _ _ head _ tail ih =>
    rw [pumpChainNodes, List.nodup_cons, not_and_or] at hnd; rcases hnd with hmem | hnd'
    · push Not at hmem; obtain ⟨p₁, p₂, hp⟩ := split_pumpChain_at_mem tail hmem
      exact ⟨A₀, .hole A₀, head.comp p₁, p₂, by rw [PumpTree.size_comp]; omega,
        fun t ↦ by simp [pumpChainToTree, hp]⟩
    · obtain ⟨D, pre', mid, post, hmid, hp⟩ := ih hnd'
      exact ⟨D, head.comp pre', mid, post, hmid, fun t ↦ by simp [pumpChainToTree, hp]⟩
private lemma peel_pumpChain (n : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    ∀ {A : g.NT} (t : DerivationTree g A), t.height = h + n →
      ∃ (B : g.NT) (c : PumpChain g n A B) (t' : DerivationTree g B),
        t = (pumpChainToTree c).graft t' ∧ t'.height = h := by
  induction n with
  | zero => intro A t ht; exact ⟨A, .nil A, t, rfl, ht⟩
  | succ n ih =>
    intro _ t ht
    obtain ⟨_, s, t₁, hs, hts, ht₁⟩ := peel_one_step (h := h + n) (by omega) t (by omega)
    obtain ⟨B, c', t', hc', ht'⟩ := ih t₁ ht₁
    exact ⟨B, .cons s hs c', t', by rw [pumpChainToTree, PumpTree.graft_comp, ← hc', ← hts], ht'⟩
private lemma down_pump_redundant [DecidableEq α] [DecidableEq g.NT] {R A B : g.NT}
    (U : Finset g.NT) (H : ℕ) (outer : PumpTree g R A) (sub : DerivationTree g A)
    (blk : PumpChain g U.card A B) (rest : DerivationTree g B)
    (hblk : sub = (pumpChainToTree blk).graft rest) (hU : (outer.graft sub).nonterminals = U)
    (hleH : sub.height ≤ H) (hcov : U ⊆ outer.nonterminals ∪ rest.nonterminals) :
    ∃ (t' : DerivationTree g R) (D : g.NT) (pump : PumpTree g D D),
      t'.size < (outer.graft sub).size ∧ t'.nonterminals = U ∧ D ∈ U ∧
      pump.nonterminals ⊆ U ∧ pump.height ≤ H ∧
      Language.parikhVec (outer.graft sub).yield =
        Language.parikhVec pump.yield + Language.parikhVec t'.yield := by
  have hnotNd : ¬ (pumpChainNodes blk).Nodup := fun hnd ↦ by
    have hlen := (hnd.subperm (l₂ := U.toList) fun x hx ↦ by
      rw [Finset.mem_toList, ← hU, hblk, PumpTree.nonterminals_graft, PumpTree.nonterminals_graft]
      exact Finset.mem_union_right _
        (Finset.mem_union_left _ (pumpChainNodes_subset_nonterminals blk x hx))).length_le
    rw [pumpChainNodes_length, Finset.length_toList] at hlen; omega
  obtain ⟨D, preC, mid, postC, _, hsplitC⟩ := split_pumpChain_of_not_nodup blk hnotNd
  have hsubEq : sub = preC.graft (mid.graft (postC.graft rest)) := by rw [hblk, hsplitC]
  have hpU : mid.nonterminals ⊆ U := fun x hx ↦ by
    rw [← hU, hsubEq]; simp only [PumpTree.nonterminals_graft, Finset.mem_union]; tauto
  let t' := outer.graft (preC.graft (postC.graft rest))
  refine ⟨t', D, mid, by rw [hsubEq]; simp only [t', PumpTree.size_graft]; omega, ?_,
    hpU mid.root_mem_nonterminals, hpU,
    (mid.height_le_graft _).trans ((hsubEq ▸ preC.graft_height_ge _).trans hleH),
    by rw [hsubEq]; simp only [t', PumpTree.parikhVec_graft]; ext a
       simp only [Pi.add_apply]; omega⟩
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hU, hsubEq]; simp only [t', PumpTree.nonterminals_graft, Finset.mem_union] at hx ⊢; tauto
  · simp only [t', PumpTree.nonterminals_graft, Finset.mem_union]
    rcases Finset.mem_union.mp (hcov hx) with ho | hr <;> tauto
private lemma down_pump_blocks [DecidableEq α] [DecidableEq g.NT] {R : g.NT} (U : Finset g.NT)
    (H : ℕ) : ∀ (m : ℕ) {A : g.NT} (outer : PumpTree g R A) (sub : DerivationTree g A),
      (outer.graft sub).nonterminals = U → (U \ outer.nonterminals).card ≤ m →
      sub.height = 1 + (m + 1) * U.card → sub.height ≤ H →
      ∃ (t' : DerivationTree g R) (D : g.NT) (pump : PumpTree g D D),
        t'.size < (outer.graft sub).size ∧ t'.nonterminals = U ∧ D ∈ U ∧
        pump.nonterminals ⊆ U ∧ pump.height ≤ H ∧
        Language.parikhVec (outer.graft sub).yield =
          Language.parikhVec pump.yield + Language.parikhVec t'.yield
  | 0, _, outer, sub, hU, hdiff, hsubH, hleH => by
    obtain ⟨_, blk, rest, hblk, _⟩ :=
      peel_pumpChain U.card (h := 1) le_rfl sub (by simpa using hsubH)
    exact down_pump_redundant U H outer sub blk rest hblk hU hleH
      ((Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hdiff))).trans Finset.subset_union_left)
  | m + 1, _, outer, sub, hU, hdiff, hsubH, hleH => by
    obtain ⟨_, blk, rest, hblk, hrestH⟩ := peel_pumpChain U.card (h := 1 + (m + 1) * U.card)
      (by omega) sub (by rw [hsubH, Nat.add_mul, Nat.one_mul, Nat.add_assoc])
    by_cases hcov : U ⊆ outer.nonterminals ∪ rest.nonterminals
    · exact down_pump_redundant U H outer sub blk rest hblk hU hleH hcov
    · obtain ⟨x, hxU, hxnot⟩ := Finset.not_subset.mp hcov
      rw [Finset.mem_union, not_or] at hxnot
      have hxBlk : x ∈ (pumpChainToTree blk).nonterminals := by
        have hxAll : x ∈ (outer.graft sub).nonterminals := hU.symm ▸ hxU
        rw [hblk, PumpTree.nonterminals_graft, PumpTree.nonterminals_graft] at hxAll
        simp only [Finset.mem_union] at hxAll; tauto
      let outer' := outer.comp (pumpChainToTree blk)
      have hgraftEq : outer'.graft rest = outer.graft sub := by simp [outer', hblk]
      have hcardLt : (U \ outer'.nonterminals).card < (U \ outer.nonterminals).card :=
        Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl
              (by simp [outer', PumpTree.nonterminals_comp]),
            fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ Finset.mem_sdiff.mpr ⟨hxU, hxnot.1⟩)).2
              (by simp [outer', PumpTree.nonterminals_comp, hxBlk])⟩
      obtain ⟨t', D, pump, hsz, ht'U, hDU, hpU, hpH, hvec⟩ := down_pump_blocks U H m outer' rest
        (hgraftEq ▸ hU) (by omega) hrestH
        ((hblk ▸ (pumpChainToTree blk).graft_height_ge rest).trans hleH)
      exact ⟨t', D, pump, hgraftEq ▸ hsz, ht'U, hDU, hpU, hpH, hgraftEq ▸ hvec⟩
private lemma down_pump_step [DecidableEq α] [DecidableEq g.NT] {R : g.NT} (U : Finset g.NT)
    (t : DerivationTree g R) (hU : t.nonterminals = U) (hH : (U.card + 1) * U.card + 1 < t.height) :
    ∃ (t' : DerivationTree g R) (D : g.NT) (pump : PumpTree g D D),
      t'.size < t.size ∧ t'.nonterminals = U ∧ D ∈ U ∧
      pump.nonterminals ⊆ U ∧ pump.height ≤ (U.card + 1) * U.card + 1 ∧
      Language.parikhVec t.yield = Language.parikhVec pump.yield + Language.parikhVec t'.yield := by
  let H := (U.card + 1) * U.card + 1
  obtain ⟨_, topC, t₀, htop, ht₀H⟩ := peel_pumpChain (t.height - H) (h := H) (by omega) t (by omega)
  obtain ⟨t', D, pump, hsz, ht'U, hDU, hpU, hpH, hvec⟩ := down_pump_blocks U H U.card
    (pumpChainToTree topC) t₀ (htop ▸ hU) (Finset.card_le_card Finset.sdiff_subset)
    (by omega) ht₀H.le
  exact ⟨t', D, pump, htop.symm ▸ hsz, ht'U, hDU, hpU, hpH, htop.symm ▸ hvec⟩
private lemma finite_add_set {M : Type*} [Add M] {s₁ s₂ : Set M}
    (h₁ : s₁.Finite) (h₂ : s₂.Finite) : (s₁ + s₂).Finite :=
  ((h₁.prod h₂).image fun p : M × M ↦ p.1 + p.2).subset fun _ ⟨a, ha, b, hb, hab⟩ ↦
    ⟨(a, b), ⟨ha, hb⟩, hab⟩
private def forestVecs [DecidableEq α] (g : ContextFreeGrammar α) (h : ℕ)
    (s : List (Symbol α g.NT)) : Set (α → ℕ) :=
  {v | ∃ f : DerivationForest g s, f.maxHeight ≤ h ∧ Language.parikhVec f.yield = v}
private def treeVecs [DecidableEq α] (g : ContextFreeGrammar α) (h : ℕ) : Set (α → ℕ) :=
  {v | ∃ (A : g.NT) (t : DerivationTree g A), t.height ≤ h ∧ Language.parikhVec t.yield = v}
private def pumpVecs [DecidableEq α] (g : ContextFreeGrammar α) (h : ℕ) : Set (α → ℕ) :=
  {v | ∃ (A B : g.NT) (p : PumpTree g A B), p.height ≤ h ∧ Language.parikhVec p.yield = v}
private lemma finite_forestVecs_of_treeVecs [DecidableEq α] {h : ℕ}
    (ih : (treeVecs g h).Finite) : ∀ s : List (Symbol α g.NT), (forestVecs g h s).Finite
  | [] => (Set.finite_singleton 0).subset fun _ ⟨f, _, hv⟩ ↦ by
      cases f; simpa [DerivationForest.yield] using hv.symm
  | .terminal a :: s => (finite_add_set (Set.finite_singleton (Language.parikhVec [a]))
      (finite_forestVecs_of_treeVecs ih s)).subset fun _ ⟨f, hht, hv⟩ ↦ by
      cases f with | terminal _ rest =>
        exact ⟨_, rfl, _, ⟨rest, hht, rfl⟩, by simpa [DerivationForest.yield] using hv⟩
  | .nonterminal A :: s =>
    (finite_add_set ih (finite_forestVecs_of_treeVecs ih s)).subset fun _ ⟨f, hht, hv⟩ ↦ by
      obtain ⟨⟨t, rest⟩, htr⟩ := DerivationTree.ofConsForest f
      rw [← htr, DerivationTree.maxHeight_consForest, max_le_iff] at hht
      exact ⟨_, ⟨A, t, hht.1, rfl⟩, _, ⟨rest, hht.2, rfl⟩,
        by simpa [← htr, DerivationTree.yield_consForest, Language.parikhVec_append] using hv⟩
private lemma finite_treeVecs [DecidableEq α] (g : ContextFreeGrammar α) :
    ∀ h : ℕ, (treeVecs g h).Finite
  | 0 => Set.finite_empty.subset fun _ ⟨_, t, ht, _⟩ ↦ absurd (t.one_le_height.trans ht) (by omega)
  | h + 1 => (g.rules.finite_toSet.biUnion fun r _ ↦
      finite_forestVecs_of_treeVecs (finite_treeVecs g h) r.output).subset
      fun _ ⟨_, ⟨r, hr, _, children⟩, hht, hv⟩ ↦
        Set.mem_biUnion hr ⟨children, by simp [DerivationTree.height] at hht; omega, hv⟩
private lemma list_splits_finite {β : Type*} :
    ∀ l : List β, {p : List β × β × List β | p.1 ++ p.2.1 :: p.2.2 = l}.Finite
  | [] => Set.finite_empty.subset fun ⟨pre, _, _⟩ h ↦ by cases pre <;> simp at h
  | x :: xs => ((Set.finite_singleton ([], x, xs)).union ((list_splits_finite xs).image
      fun p ↦ (x :: p.1, p.2.1, p.2.2))).subset fun ⟨pre, c, post⟩ h ↦ by
    change pre ++ c :: post = x :: xs at h; cases pre with
    | nil => rcases List.cons.inj h with ⟨rfl, rfl⟩; exact .inl rfl
    | cons _ ys => rcases List.cons.inj h with ⟨rfl, htl⟩; exact .inr ⟨(ys, c, post), htl, rfl⟩
private lemma finite_pumpVecs [DecidableEq α] (g : ContextFreeGrammar α) :
    ∀ h : ℕ, (pumpVecs g h).Finite
  | 0 => (Set.finite_singleton 0).subset fun _ ⟨_, _, p, _, hv⟩ ↦ by
      cases p with
      | hole => simpa [PumpTree.yield] using hv.symm | step => simp [PumpTree.height] at *
  | h + 1 => by
    have ihP := finite_pumpVecs g h; have ihT := finite_treeVecs g h
    refine ((Set.finite_singleton 0).union (g.rules.finite_toSet.biUnion fun r _ ↦
      (list_splits_finite r.output).biUnion fun sp _ ↦
        finite_add_set (finite_add_set (finite_forestVecs_of_treeVecs ihT sp.1) ihP)
          (finite_forestVecs_of_treeVecs ihT sp.2.2))).subset ?_
    rintro _ ⟨_, _, p, hht, rfl⟩; cases p with
    | hole => exact Or.inl (by simp [PumpTree.yield])
    | step r hr pre post C' hSplit lS trunk rS =>
      simp only [PumpTree.height] at hht
      exact Or.inr (Set.mem_biUnion hr (Set.mem_biUnion (x := (pre, Symbol.nonterminal C', post))
        hSplit ⟨_, ⟨_, ⟨lS, by omega, rfl⟩, _, ⟨_, _, trunk, by omega, rfl⟩, rfl⟩,
          _, ⟨rS, by omega, rfl⟩, by simp [PumpTree.yield, Language.parikhVec_append, add_assoc]⟩))
private def baseParikhSet [DecidableEq α] [DecidableEq g.NT] (U : Finset g.NT) : Set (α → ℕ) :=
  {v | ∃ b : DerivationTree g g.initial,
    b.nonterminals = U ∧ b.height ≤ (U.card + 1) * U.card + 1 ∧ Language.parikhVec b.yield = v}
private def pumpParikhSet [DecidableEq α] [DecidableEq g.NT] (U : Finset g.NT) : Set (α → ℕ) :=
  {v | ∃ (D : g.NT) (p : PumpTree g D D), D ∈ U ∧ p.nonterminals ⊆ U ∧
    p.height ≤ (U.card + 1) * U.card + 1 ∧ Language.parikhVec p.yield = v}
private lemma down_pump_decomp [DecidableEq α] [DecidableEq g.NT] (U : Finset g.NT) :
    ∀ (n : ℕ) (t : DerivationTree g g.initial), t.size = n → t.nonterminals = U →
      Language.parikhVec t.yield ∈ ⋃ b ∈ baseParikhSet (g := g) U,
        b +ᵥ (AddSubmonoid.closure (pumpParikhSet (g := g) U) : Set (α → ℕ)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hsz hU; by_cases hH : t.height ≤ (U.card + 1) * U.card + 1
    · exact Set.mem_biUnion ⟨t, hU, hH, rfl⟩ ⟨0, AddSubmonoid.zero_mem _, by simp⟩
    · push Not at hH
      obtain ⟨t', D, pump, hlt, ht'U, hDU, hpU, hpH, hvec⟩ := down_pump_step U t hU hH
      obtain ⟨b, hb, w, hw, hbw⟩ := Set.mem_iUnion₂.mp (ih t'.size (hsz ▸ hlt) t' rfl ht'U)
      refine Set.mem_biUnion hb ⟨Language.parikhVec pump.yield + w,
        AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ⟨D, pump, hDU, hpU, hpH, rfl⟩) hw, ?_⟩
      change b + (Language.parikhVec pump.yield + w) = Language.parikhVec t.yield
      have hbw' : b + w = Language.parikhVec t'.yield := hbw; rw [hvec, ← hbw', add_left_comm]
private lemma up_pump_realize [DecidableEq α] [DecidableEq g.NT] (U : Finset g.NT)
    {w : α → ℕ} (hw : w ∈ AddSubmonoid.closure (pumpParikhSet (g := g) U)) :
    ∀ (b : DerivationTree g g.initial), b.nonterminals = U → ∃ t : DerivationTree g g.initial,
      t.nonterminals = U ∧ Language.parikhVec t.yield = Language.parikhVec b.yield + w := by
  induction hw using AddSubmonoid.closure_induction with
  | mem x hx =>
    intro b hbU; obtain ⟨D, p, hDU, hpU, _, rfl⟩ := hx
    obtain ⟨ctx, sub, hdecomp⟩ := exists_decomp_of_mem_nonterminals b (hbU ▸ hDU)
    refine ⟨ctx.graft (p.graft sub), ?_, by
      rw [hdecomp, PumpTree.parikhVec_graft, PumpTree.parikhVec_graft, PumpTree.parikhVec_graft]
      ext a; simp only [Pi.add_apply]; omega⟩
    have hbEq : ctx.nonterminals ∪ sub.nonterminals = U := by
      rw [← PumpTree.nonterminals_graft, ← hdecomp, hbU]
    ext z; simp only [PumpTree.nonterminals_graft, Finset.mem_union]
    exact ⟨fun h ↦ h.elim (fun hc ↦ hbEq ▸ Finset.mem_union_left _ hc)
      (fun h ↦ h.elim (hpU ·) (fun hs ↦ hbEq ▸ Finset.mem_union_right _ hs)),
      fun hz ↦ by rw [← hbEq, Finset.mem_union] at hz; tauto⟩
  | zero => intro b hbU; exact ⟨b, hbU, by simp⟩
  | add _ _ _ _ ihx ihy =>
    intro b hbU; obtain ⟨t₁, ht₁U, ht₁v⟩ := ihx b hbU; obtain ⟨t₂, ht₂U, ht₂v⟩ := ihy t₁ ht₁U
    exact ⟨t₂, ht₂U, by rw [ht₂v, ht₁v, add_assoc]⟩

/-- **Parikh's Theorem** for context-free grammars: the Parikh image of `g.language` is
semilinear. -/
theorem isSemilinearSet_parikhImage [DecidableEq α] (g : ContextFreeGrammar α) :
    IsSemilinearSet (Language.parikhImage g.language) := by
  classical
  have hpart : Language.parikhImage g.language =
      ⋃ U ∈ (g.rules.image ContextFreeRule.input).powerset, ⋃ b ∈ baseParikhSet (g := g) U,
        b +ᵥ (AddSubmonoid.closure (pumpParikhSet (g := g) U) : Set (α → ℕ)) := by
    ext v; simp only [Language.mem_parikhImage_iff, mem_language_iff_exists_derivationTree,
      Set.mem_iUnion, Finset.mem_powerset]
    exact ⟨fun ⟨_, ⟨t, rfl⟩, hv⟩ ↦ hv ▸ ⟨t.nonterminals, t.nonterminals_subset_ruleInputs,
        Set.mem_iUnion₂.mp (down_pump_decomp t.nonterminals t.size t rfl rfl)⟩,
      fun ⟨U, _, _, ⟨tb, htbU, _, rfl⟩, w, hw, hv⟩ ↦ hv ▸
        let ⟨t, _, htv⟩ := up_pump_realize U hw tb htbU; ⟨t.yield, ⟨t, rfl⟩, htv⟩⟩
  rw [hpart]; refine IsSemilinearSet.biUnion_finset fun U _ ↦ IsSemilinearSet.biUnion
    ((finite_treeVecs g ((U.card + 1) * U.card + 1)).subset fun _ ⟨b, _, hbH, hbv⟩ ↦
      ⟨g.initial, b, hbH, hbv⟩)
    fun b _ ↦ IsLinearSet.isSemilinearSet ⟨b, pumpParikhSet (g := g) U,
      (finite_pumpVecs g ((U.card + 1) * U.card + 1)).subset fun _ ⟨D, p, _, _, hpH, hpv⟩ ↦
        ⟨D, D, p, hpH, hpv⟩, rfl⟩
end ParikhProof
end ParseAndPumpTrees
end ContextFreeGrammar

namespace Language
/-- **Parikh's Theorem** for context-free languages: the Parikh image of every context-free
language is semilinear. -/
theorem IsContextFree.isSemilinearSet_parikhImage {α : Type u} [DecidableEq α] {L : Language α}
    (hL : L.IsContextFree) : IsSemilinearSet (parikhImage L) := by
  rcases hL with ⟨g, rfl⟩; exact g.isSemilinearSet_parikhImage
/-- Over a finite alphabet `α`, the Parikh image of every PDA-recognizable language is
semilinear. -/
theorem IsPDARecognizable.isSemilinearSet_parikhImage {α : Type u} [Finite α] [DecidableEq α]
    {L : Language α} (hL : L.IsPDARecognizable) : IsSemilinearSet (parikhImage L) :=
  hL.isContextFree.isSemilinearSet_parikhImage

/-! ### Part 3: Two-Letter Permutation-Closed Converse -/

section TwoLetterConverse
private lemma isPDARecognizable_congr {L₁ L₂ : Language Bool} (h : ∀ w, w ∈ L₁ ↔ w ∈ L₂)
    (h₁ : L₁.IsPDARecognizable) : L₂.IsPDARecognizable := by
  convert h₁; ext w; exact (h w).symm
private def encodeCounter (c : ℤ) : List (Fin 3) :=
  if 0 ≤ c then List.replicate c.toNat 1 ++ [0] else List.replicate (-c).toNat 2 ++ [0]
private def pushOneStack (g : Fin 3) : List (Fin 3) :=
  if g = 0 then [1, 0] else if g = 1 then [1, 1] else []
private def pushNegOneStack (g : Fin 3) : List (Fin 3) :=
  if g = 0 then [2, 0] else if g = 2 then [2, 2] else []
private lemma encodeCounter_spec (c : ℤ) :
    ∃ g s, encodeCounter c = g :: s ∧ (g = 0 ↔ c = 0) ∧
      pushOneStack g ++ s = encodeCounter (c + 1) ∧
      pushNegOneStack g ++ s = encodeCounter (c - 1) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · refine ⟨2, List.replicate (-c - 1).toNat 2 ++ [0],
      by simp only [encodeCounter, show ¬ 0 ≤ c by omega, ↓reduceIte,
        show (-c).toNat = (-c - 1).toNat + 1 by omega, List.replicate_succ, List.cons_append],
      ⟨fun h ↦ absurd h (by decide), by omega⟩, ?_,
      by simp only [pushNegOneStack, encodeCounter, show ¬ 0 ≤ c - 1 by omega, ↓reduceIte,
        show (-(c - 1)).toNat = (-c - 1).toNat + 2 by omega, List.replicate_succ]; rfl⟩
    rcases eq_or_lt_of_le (show c ≤ -1 by omega) with rfl | hlt; · decide
    simp only [pushOneStack, encodeCounter, show ¬ 0 ≤ c + 1 by omega, ↓reduceIte,
      show (-(c + 1)).toNat = (-c - 1).toNat by omega]; rfl
  · exact ⟨0, [], rfl, by simp, by decide, by decide⟩
  · refine ⟨1, List.replicate (c - 1).toNat 1 ++ [0],
      by simp only [encodeCounter, show 0 ≤ c by omega, ↓reduceIte,
        show c.toNat = (c - 1).toNat + 1 by omega, List.replicate_succ, List.cons_append],
      ⟨fun h ↦ absurd h (by decide), by omega⟩,
      by simp only [pushOneStack, encodeCounter, show 0 ≤ c + 1 by omega, ↓reduceIte,
        show (c + 1).toNat = (c - 1).toNat + 2 by omega, List.replicate_succ]; rfl,
      by simp only [pushNegOneStack, encodeCounter, show 0 ≤ c - 1 by omega, ↓reduceIte]; rfl⟩
private inductive CounterRun {Q : Type} (tr : Q → Bool → Finset (Q × ℤ)) (acc : Finset Q) :
    Q → List Bool → ℤ → Prop
  | done {q : Q} {c : ℤ} (hq : q ∈ acc) (hc : c = 0) : CounterRun tr acc q [] c
  | step {q q' : Q} {a : Bool} {w : List Bool} {c δ : ℤ}
      (ht : (q', δ) ∈ tr q a) (hr : CounterRun tr acc q' w (c + δ)) : CounterRun tr acc q (a :: w) c
private def oneCounterStep {Q : Type} [DecidableEq Q] (tr : Q → Bool → Finset (Q × ℤ))
    (acc : Finset Q) (B : ℕ) (hB : ∀ q a p, p ∈ tr q a → p.2.natAbs ≤ B) :
    Option (Q × Fin (2 * B + 1)) → Option Bool → Fin 3 →
      Finset (Option (Q × Fin (2 * B + 1)) × List (Fin 3))
  | none, _, _ => ∅
  | some (q, r), inp, g =>
    if hgt : B < r.1 then
      match inp with | none => {(some (q, ⟨r.1 - 1, by omega⟩), pushOneStack g)} | some _ => ∅
    else if hlt : r.1 < B then
      match inp with | none => {(some (q, ⟨r.1 + 1, by omega⟩), pushNegOneStack g)} | some _ => ∅
    else match inp with
      | none => if q ∈ acc ∧ g = 0 then {(none, [0])} else ∅
      | some a => (tr q a).attach.image fun ⟨⟨q', δ⟩, hm⟩ ↦
          have := hB q a _ hm; (some (q', ⟨(δ + B).toNat, by omega⟩), [g])
private def oneCounterPDA {Q : Type} [DecidableEq Q] (tr : Q → Bool → Finset (Q × ℤ))
    (acc : Finset Q) (q₀ : Q) (B : ℕ) (hB : ∀ q a p, p ∈ tr q a → p.2.natAbs ≤ B) :
    PushdownAutomaton Bool (Option (Q × Fin (2 * B + 1))) (Fin 3) :=
  ⟨some (q₀, ⟨B, by omega⟩), 0, {none}, fun q a g ↦ (oneCounterStep tr acc B hB q a g : Set _)⟩
private lemma drain_oneCounterPDA {Q : Type} [DecidableEq Q] (tr : Q → Bool → Finset (Q × ℤ))
    (acc : Finset Q) (q₀ : Q) (B : ℕ) (hB : ∀ q a p, p ∈ tr q a → p.2.natAbs ≤ B)
    (q : Q) (w : List Bool) : ∀ (k : ℕ) (r : Fin (2 * B + 1)) (c : ℤ), ((r.1 : ℤ) - B).natAbs = k →
      (oneCounterPDA tr acc q₀ B hB).Steps (some (q, r), w, encodeCounter c)
        (some (q, ⟨B, by omega⟩), w, encodeCounter (c + ((r.1 : ℤ) - B)))
  | 0, r, c, hk => by
    rw [show r = ⟨B, by omega⟩ from Fin.ext (by dsimp; omega)]; simpa using .refl _
  | k + 1, r, c, hk => by
    obtain ⟨g, s, hcs, _, hp1, hm1⟩ := encodeCounter_spec c
    rcases lt_trichotomy r.1 B with hlt | _ | hgt
    · rw [show c + ((r.1 : ℤ) - B) = c - 1 + (((r.1 + 1 : ℕ) : ℤ) - B) by omega, hcs]
      exact (PushdownAutomaton.Step.eps (P := oneCounterPDA tr acc q₀ B hB) (g := g) (s := s)
        (q' := some (q, ⟨r.1 + 1, by omega⟩)) (γ := pushNegOneStack g) (by
          simp [oneCounterPDA, oneCounterStep, show ¬ B < r.1 by omega, hlt])).head (hm1 ▸
            drain_oneCounterPDA tr acc q₀ B hB q w k ⟨r.1 + 1, by omega⟩ (c - 1) (by dsimp; omega))
    · omega
    · rw [show c + ((r.1 : ℤ) - B) = c + 1 + (((r.1 - 1 : ℕ) : ℤ) - B) by omega, hcs]
      exact (PushdownAutomaton.Step.eps (P := oneCounterPDA tr acc q₀ B hB) (g := g) (s := s)
        (q' := some (q, ⟨r.1 - 1, by omega⟩)) (γ := pushOneStack g) (by
          simp [oneCounterPDA, oneCounterStep, hgt])).head (hp1 ▸
            drain_oneCounterPDA tr acc q₀ B hB q w k ⟨r.1 - 1, by omega⟩ (c + 1) (by dsimp; omega))
private lemma oneCounterPDA_fwd {Q : Type} [DecidableEq Q] (tr : Q → Bool → Finset (Q × ℤ))
    (acc : Finset Q) (q₀ : Q) (B : ℕ) (hB : ∀ q a p, p ∈ tr q a → p.2.natAbs ≤ B)
    {q : Q} {w : List Bool} {c : ℤ} (h : CounterRun tr acc q w c) :
    (oneCounterPDA tr acc q₀ B hB).Steps (some (q, ⟨B, by omega⟩), w, encodeCounter c)
      (none, [], [0]) := by
  induction h with
  | @done q _ hq hc =>
    subst hc; exact PushdownAutomaton.Steps.single (PushdownAutomaton.Step.eps (γ := [0]) (s := [])
      (by simp [oneCounterPDA, oneCounterStep, hq]))
  | @step q q' a w c δ ht _ ih =>
    obtain ⟨g, s, hcs, _, _, _⟩ := encodeCounter_spec c; have hδB := hB q a _ ht
    have h1 : (oneCounterPDA tr acc q₀ B hB).Step (some (q, ⟨B, by omega⟩), a :: w, encodeCounter c)
        (some (q', ⟨(δ + B).toNat, by omega⟩), w, encodeCounter c) := by
      rw [hcs]; refine PushdownAutomaton.Step.read (P := oneCounterPDA tr acc q₀ B hB)
        (γ := [g]) (s := s) ?_
      simp only [oneCounterPDA, oneCounterStep, lt_irrefl, ↓reduceDIte, Finset.mem_coe,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]; exact ⟨(q', δ), ht, rfl⟩
    have hdr := drain_oneCounterPDA tr acc q₀ B hB q' w
      (((δ + B).toNat : ℤ) - B).natAbs ⟨(δ + B).toNat, by omega⟩ c rfl
    rw [show c + ((((δ + B).toNat : ℕ) : ℤ) - B) = c + δ by omega] at hdr
    exact (h1.head hdr).trans ih
private lemma oneCounterPDA_bwd {Q : Type} [DecidableEq Q] (tr : Q → Bool → Finset (Q × ℤ))
    (acc : Finset Q) (q₀ : Q) (B : ℕ) (hB : ∀ q a p, p ∈ tr q a → p.2.natAbs ≤ B)
    {cfg : Option (Q × Fin (2 * B + 1)) × List Bool × List (Fin 3)} {γ : List (Fin 3)}
    (h : (oneCounterPDA tr acc q₀ B hB).Steps cfg (none, [], γ)) :
    ∀ (q : Q) (r : Fin (2 * B + 1)) (w : List Bool) (c : ℤ),
      cfg = (some (q, r), w, encodeCounter c) → CounterRun tr acc q w (c + ((r.1 : ℤ) - B)) := by
  rw [PushdownAutomaton.steps_def] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _ _ _ hcfg; cases hcfg
  | head hstep hrest ih =>
    intro q r w c hcfg; subst hcfg
    obtain ⟨g, s, hcs, hg0, hp1, hm1⟩ := encodeCounter_spec c; rw [hcs] at hstep
    rcases lt_trichotomy r.1 B with hlt | heq | hgt
    · cases hstep with
      | eps ht =>
        simp only [oneCounterPDA, oneCounterStep, show ¬ B < r.1 by omega, hlt, ↓reduceDIte,
          Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩; rw [hm1] at ih
        rw [show c + ((r.1 : ℤ) - B) = c - 1 + (((r.1 + 1 : ℕ) : ℤ) - B) by omega]
        exact ih q ⟨r.1 + 1, by omega⟩ w (c - 1) rfl
      | read ht => simp [oneCounterPDA, oneCounterStep, show ¬ B < r.1 by omega, hlt] at ht
    · have hng : ¬ B < r.1 := Nat.not_lt.mpr heq.le; have hnl : ¬ r.1 < B := Nat.not_lt.mpr heq.ge
      cases hstep with
      | eps ht =>
        simp only [oneCounterPDA, oneCounterStep, hng, hnl, ↓reduceDIte] at ht
        split_ifs at ht with hacc
        · simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl⟩
          rcases Relation.ReflTransGen.cases_head hrest with hnil | ⟨_, hst2, _⟩
          · rcases Prod.mk.inj hnil with ⟨_, hnil⟩; rcases Prod.mk.inj hnil with ⟨rfl, _⟩
            exact CounterRun.done hacc.1 (by have := hg0.mp hacc.2; omega)
          · cases hst2 <;> simp [oneCounterPDA, oneCounterStep] at *
        · simp at ht
      | @read _ _ a w' _ _ _ ht =>
        simp only [oneCounterPDA, oneCounterStep, hng, hnl, ↓reduceDIte, Finset.mem_coe,
          Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ht
        rcases ht with ⟨⟨q', δ⟩, hmem, heq'⟩; rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
        have hδB := hB q a _ hmem; simp only [List.singleton_append, ← hcs] at ih
        have hres := ih q' ⟨(δ + B).toNat, by omega⟩ w' c rfl
        rw [show c + ((((δ + B).toNat : ℕ) : ℤ) - B) = c + ((r.1 : ℤ) - B) + δ by omega] at hres
        exact CounterRun.step hmem hres
    · cases hstep with
      | eps ht =>
        simp only [oneCounterPDA, oneCounterStep, hgt, ↓reduceDIte, Finset.coe_singleton,
          Set.mem_singleton_iff, Prod.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl⟩; rw [hp1] at ih
        rw [show c + ((r.1 : ℤ) - B) = c + 1 + (((r.1 - 1 : ℕ) : ℤ) - B) by omega]
        exact ih q ⟨r.1 - 1, by omega⟩ w (c + 1) rfl
      | read ht => simp [oneCounterPDA, oneCounterStep, hgt] at ht
private lemma isPDARecognizable_counterRun {Q : Type} [Finite Q]
    (tr : Q → Bool → Finset (Q × ℤ)) (acc : Finset Q) (q₀ : Q) :
    IsPDARecognizable ({w : List Bool | CounterRun tr acc q₀ w 0} : Language Bool) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let B := Finset.univ.sup fun q : Q ↦ (tr q false ∪ tr q true).sup fun p ↦ p.2.natAbs
  have hB : ∀ q a p, p ∈ tr q a → p.2.natAbs ≤ B := fun q a p hp ↦
    (Finset.le_sup (f := fun r : Q × ℤ ↦ r.2.natAbs) (by cases a <;> simp [hp])).trans
      (Finset.le_sup (f := fun q' : Q ↦ (tr q' false ∪ tr q' true).sup fun r ↦ r.2.natAbs)
        (Finset.mem_univ q))
  refine isPDARecognizable_iff.mpr ⟨_, Fin 3, inferInstance, inferInstance,
    oneCounterPDA tr acc q₀ B hB, fun q a g ↦ (oneCounterStep tr acc B hB q a g).finite_toSet, ?_⟩
  ext w; simp only [PushdownAutomaton.mem_accepts_iff]
  refine ⟨fun ⟨q, hq, _, hs⟩ ↦ ?_, fun h ↦ ⟨none, rfl, [0], oneCounterPDA_fwd tr acc q₀ B hB h⟩⟩
  have hq0 : q = none := hq; subst hq0; change CounterRun tr acc q₀ w 0
  simpa using oneCounterPDA_bwd tr acc q₀ B hB hs q₀ ⟨B, by omega⟩ w 0 rfl
private def MStep {M : Type} [AddCommMonoid M] (S : Finset (M × ℤ)) : ℕ → M × ℤ → Prop
  | 0, x => x = 0 | n + 1, x => ∃ p ∈ S, ∃ y, MStep S n y ∧ x = p + y
private lemma counterRun_step_sing {Q : Type} {tr : Q → Bool → Finset (Q × ℤ)} {acc : Finset Q}
    {q q' : Q} {a : Bool} {w : List Bool} {c : ℤ} (htr : tr q a = {(q', 0)}) :
    CounterRun tr acc q (a :: w) c ↔ CounterRun tr acc q' w c :=
  ⟨fun h ↦ by
    cases h with | step ht hr =>
      rw [htr, Finset.mem_singleton, Prod.mk.injEq] at ht; rcases ht with ⟨rfl, rfl⟩
      simpa using hr,
    fun hr ↦ .step (q' := q') (δ := 0) (by rw [htr]; simp) (by simpa using hr)⟩
private lemma counterRun_step_img {Q M : Type} [DecidableEq Q] {tr : Q → Bool → Finset (Q × ℤ)}
    {acc : Finset Q} {q : Q} {a : Bool} {w : List Bool} {c : ℤ} {S : Finset (M × ℤ)} {f : M → Q}
    (htr : tr q a = S.image fun p ↦ (f p.1, p.2)) :
    CounterRun tr acc q (a :: w) c ↔ ∃ p ∈ S, CounterRun tr acc (f p.1) w (c + p.2) :=
  ⟨fun h ↦ by
    cases h with | step ht hr =>
      rw [htr, Finset.mem_image] at ht; rcases ht with ⟨p, hp, he⟩
      rcases Prod.mk.inj he with ⟨rfl, rfl⟩; exact ⟨p, hp, hr⟩,
    fun ⟨p, hp, hr⟩ ↦ .step (q' := f p.1) (δ := p.2)
      (by rw [htr]; exact Finset.mem_image_of_mem _ hp) hr⟩
private lemma isPDARecognizable_thresholdMStep (b₀ b₁ : ℕ) {M : Type} [Finite M]
    [AddCommMonoid M] (S₀ S₁ : Finset (M × ℤ)) :
    IsPDARecognizable ({w : List Bool | b₀ ≤ w.count false ∧ b₁ ≤ w.count true ∧
      ∃ x y : M × ℤ, MStep S₀ (w.count false - b₀) x ∧ MStep S₁ (w.count true - b₁) y ∧
        x + y = 0} : Language Bool) := by
  classical
  let Q := Fin (b₀ + 1) × Fin (b₁ + 1) × M
  let tr : Q → Bool → Finset (Q × ℤ) := fun ⟨i, j, m⟩ a ↦ match a with
    | false => if h : i.1 < b₀ then {((⟨i.1 + 1, by omega⟩, j, m), 0)}
        else S₀.image fun p ↦ ((i, j, m + p.1), p.2)
    | true => if h : j.1 < b₁ then {((i, ⟨j.1 + 1, by omega⟩, m), 0)}
        else S₁.image fun p ↦ ((i, j, m + p.1), p.2)
  let acc : Finset Q := {(Fin.last b₀, Fin.last b₁, 0)}
  have key : ∀ (w : List Bool) (i : Fin (b₀ + 1)) (j : Fin (b₁ + 1)) (m : M) (c : ℤ),
      CounterRun tr acc (i, j, m) w c ↔ b₀ ≤ i.1 + w.count false ∧ b₁ ≤ j.1 + w.count true ∧
        ∃ x y : M × ℤ, MStep S₀ (i.1 + w.count false - b₀) x ∧
          MStep S₁ (j.1 + w.count true - b₁) y ∧ (m, c) + x + y = 0 := by
    intro w; induction w with
    | nil =>
      intro i j m c; refine ⟨fun h ↦ ?_, fun ⟨hi, hj, x, y, hx, hy, hxy⟩ ↦ ?_⟩
      · cases h with | done hq hc =>
          subst hc; simp only [acc, Finset.mem_singleton] at hq
          rcases Prod.mk.inj hq with ⟨rfl, hjm⟩; rcases Prod.mk.inj hjm with ⟨rfl, rfl⟩
          exact ⟨by simp, by simp, 0, 0, by simp [MStep], by simp [MStep], by simp⟩
      · simp only [List.count_nil, add_zero] at hi hj hx hy
        obtain rfl : i = Fin.last b₀ := Fin.ext (by dsimp; omega)
        obtain rfl : j = Fin.last b₁ := Fin.ext (by dsimp; omega)
        simp only [Fin.val_last, Nat.sub_self, MStep] at hx hy; subst hx hy
        simp only [add_zero, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hxy
        rcases hxy with ⟨rfl, rfl⟩; exact CounterRun.done (Finset.mem_singleton_self _) rfl
    | cons a w' ih =>
      intro i j m c; cases a
      · by_cases hlt : i.1 < b₀
        · rw [List.count_cons_self, List.count_cons_of_ne (by decide),
            show i.1 + (w'.count false + 1) = (⟨i.1 + 1, by omega⟩ : Fin (b₀ + 1)).1 +
              w'.count false by dsimp; omega, ← ih _ j m c]
          exact counterRun_step_sing (by simp only [tr, hlt, ↓reduceDIte])
        · have hi : i.1 = b₀ := by omega
          rw [List.count_cons_self, List.count_cons_of_ne (by decide),
            show i.1 + (w'.count false + 1) - b₀ = w'.count false + 1 by omega,
            counterRun_step_img (S := S₀) (f := fun m' ↦ (i, j, m + m'))
              (by simp only [tr, hlt, ↓reduceDIte])]
          simp only [ih, hi, Nat.add_sub_cancel_left, ← Prod.mk_add_mk]
          exact ⟨fun ⟨p, hp, _, hb1, x, y, hx, hy, hxy⟩ ↦
              ⟨by omega, hb1, p + x, y, ⟨p, hp, x, hx, rfl⟩, hy, by rwa [← add_assoc (m, c)]⟩,
            fun ⟨_, hb1, _, y, ⟨p, hp, x', hx', rfl⟩, hy, hxy⟩ ↦
              ⟨p, hp, by omega, hb1, x', y, hx', hy, by rwa [add_assoc (m, c)]⟩⟩
      · by_cases hlt : j.1 < b₁
        · rw [List.count_cons_self, List.count_cons_of_ne (by decide),
            show j.1 + (w'.count true + 1) = (⟨j.1 + 1, by omega⟩ : Fin (b₁ + 1)).1 +
              w'.count true by dsimp; omega, ← ih i _ m c]
          exact counterRun_step_sing (by simp only [tr, hlt, ↓reduceDIte])
        · have hj : j.1 = b₁ := by omega
          rw [List.count_cons_self, List.count_cons_of_ne (by decide),
            show j.1 + (w'.count true + 1) - b₁ = w'.count true + 1 by omega,
            counterRun_step_img (S := S₁) (f := fun m' ↦ (i, j, m + m'))
              (by simp only [tr, hlt, ↓reduceDIte])]
          simp only [ih, hj, Nat.add_sub_cancel_left, ← Prod.mk_add_mk]
          exact ⟨fun ⟨p, hp, hb0, _, x, y, hx, hy, hxy⟩ ↦ ⟨hb0, by omega, x, p + y, hx,
              ⟨p, hp, y, hy, rfl⟩, by rwa [add_right_comm _ p x, add_assoc ((m, c) + x)] at hxy⟩,
            fun ⟨hb0, _, x, _, hx, ⟨p, hp, y', hy', rfl⟩, hxy⟩ ↦ ⟨p, hp, hb0, by omega, x, y', hx,
              hy', by rwa [add_right_comm _ p x, add_assoc ((m, c) + x)]⟩⟩
  exact isPDARecognizable_congr (fun w ↦ by
      change CounterRun _ _ _ _ _ ↔ _ ∧ _ ∧ _; simpa [Prod.mk_zero_zero] using key w 0 0 0 0)
    (isPDARecognizable_counterRun tr acc (0, 0, 0))
private lemma mStep_singleton {M : Type} [AddCommMonoid M] (p : M × ℤ) :
    ∀ n x, MStep {p} n x ↔ x = n • p
  | 0, _ => by simp [MStep]
  | n + 1, x => by
    simp only [MStep, Finset.mem_singleton, exists_eq_left, mStep_singleton p n, add_nsmul,
      one_nsmul, add_comm]
private lemma mStep_empty {M : Type} [AddCommMonoid M] :
    ∀ n x, MStep (∅ : Finset (M × ℤ)) n x ↔ n = 0 ∧ x = 0
  | 0, _ => by simp [MStep] | n + 1, _ => by simp [MStep]
private lemma mStep_interval {M : Type} [DecidableEq M] [AddCommMonoid M] {L U : ℕ} (hLU : L ≤ U)
    (mF : M) : ∀ n (x : M × ℤ),
      MStep (((Finset.range (U + 1)).filter (L ≤ ·)).image fun (d : ℕ) ↦ (mF, (d : ℤ))) n x ↔
        ∃ S : ℕ, L * n ≤ S ∧ S ≤ U * n ∧ x = (n • mF, (S : ℤ))
  | 0, x => by simp [MStep, Prod.mk_zero_zero]
  | n + 1, x => by
    simp only [MStep, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      mStep_interval hLU mF n, Nat.mul_succ]
    refine ⟨fun ⟨_, ⟨d, ⟨hdU, hdL⟩, rfl⟩, _, ⟨S', h1, h2, rfl⟩, hx⟩ ↦ ⟨d + S', by omega, by omega,
        hx.trans (Prod.ext (by dsimp; rw [add_nsmul, one_nsmul, add_comm])
          (Nat.cast_add d S').symm)⟩, fun ⟨S, h1, h2, hx⟩ ↦ ?_⟩
    let d := min U (S - L * n)
    have hS2 : S - d ≤ U * n := by
      rcases le_total U (S - L * n) with hm | hm
      · rw [show d = U from min_eq_left hm]; omega
      · rw [show d = S - L * n from min_eq_right hm]; have := Nat.mul_le_mul_right n hLU; omega
    refine ⟨(mF, (d : ℤ)), ⟨d, ⟨by have := min_le_left U (S - L * n); omega, le_min hLU (by omega)⟩,
      rfl⟩, (n • mF, ((S - d : ℕ) : ℤ)), ⟨S - d, by have := min_le_right U (S - L * n); omega, hS2,
      rfl⟩, hx.trans (Prod.ext (by dsimp; rw [add_nsmul, one_nsmul, add_comm])
        (by dsimp; have := min_le_right U (S - L * n); omega))⟩
private lemma mStep_pair {M : Type} [DecidableEq M] [AddCommMonoid M] (p₁ p₂ : M × ℤ) :
    ∀ n x, MStep ({p₁, p₂} : Finset (M × ℤ)) n x ↔
      ∃ t₁ t₂ : ℕ, t₁ + t₂ = n ∧ x = t₁ • p₁ + t₂ • p₂
  | 0, x => by simp [MStep, Nat.add_eq_zero_iff]
  | n + 1, x => by
    simp only [MStep, Finset.mem_insert, Finset.mem_singleton, mStep_pair p₁ p₂ n]
    refine ⟨fun ⟨p, hp, _, ⟨t₁, t₂, ht, rfl⟩, hx⟩ ↦ ?_, fun ⟨t₁, t₂, ht, hx⟩ ↦ ?_⟩
    · rcases hp with rfl | rfl
      · exact ⟨t₁ + 1, t₂, by omega,
          by rw [hx, add_nsmul, one_nsmul, add_comm (t₁ • p) p, add_assoc]⟩
      · exact ⟨t₁, t₂ + 1, by omega, by rw [hx, add_nsmul, one_nsmul, add_left_comm, add_comm p]⟩
    · rcases t₁ with _ | t₁
      · rcases t₂ with _ | t₂; · omega
        exact ⟨p₂, .inr rfl, _, ⟨0, t₂, by omega, rfl⟩,
          by rw [hx, zero_smul, zero_add, zero_add, add_nsmul, one_nsmul, add_comm]⟩
      · exact ⟨p₁, .inl rfl, _, ⟨t₁, t₂, by omega, rfl⟩,
          by rw [hx, add_nsmul, one_nsmul, add_comm (t₁ • p₁) p₁, add_assoc]⟩
private def vecBool (p q : ℕ) : Bool → ℕ := fun b ↦ if b then q else p
@[simp] private lemma vecBool_false (p q : ℕ) : vecBool p q false = p := rfl
@[simp] private lemma vecBool_true (p q : ℕ) : vecBool p q true = q := rfl
private lemma eq_vecBool (v : Bool → ℕ) : v = vecBool (v false) (v true) := by
  ext b; cases b <;> rfl
private lemma parikhVec_eq_iff_counts {w : List Bool} {v : Bool → ℕ} :
    parikhVec w = v ↔ w.count false = v false ∧ w.count true = v true :=
  ⟨fun h ↦ ⟨congrFun h false, congrFun h true⟩, fun ⟨_, _⟩ ↦ by ext b; cases b <;> assumption⟩
private lemma isPDARecognizable_rayOne (b₀ b₁ p q : ℕ) :
    IsPDARecognizable ({w : List Bool |
      ∃ k : ℕ, parikhVec w = vecBool b₀ b₁ + k • vecBool p q} : Language Bool) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine isPDARecognizable_congr (fun w ↦ ?_)
        (isPDARecognizable_thresholdMStep b₀ b₁ (M := ZMod 1) ∅ ∅)
      change (_ ∧ _ ∧ _) ↔ _
      simp only [mStep_empty, parikhVec_eq_iff_counts, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vecBool_false, vecBool_true, mul_zero, add_zero]
      exact ⟨fun ⟨h0, h1, _, _, ⟨h2, _⟩, ⟨h3, _⟩, _⟩ ↦ ⟨0, by omega, by omega⟩,
        fun ⟨_, hf, ht⟩ ↦ ⟨by omega, by omega, 0, 0, ⟨by omega, rfl⟩, ⟨by omega, rfl⟩, zero_add 0⟩⟩
    · have : NeZero q := ⟨by omega⟩
      refine isPDARecognizable_congr (fun w ↦ ?_)
        (isPDARecognizable_thresholdMStep b₀ b₁ (M := ZMod q) ∅ {(1, 0)})
      change (_ ∧ _ ∧ _) ↔ _
      simp only [mStep_empty, mStep_singleton, parikhVec_eq_iff_counts, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, vecBool_false, vecBool_true, mul_zero, add_zero, Prod.smul_mk, nsmul_one,
        smul_zero]
      refine ⟨fun ⟨h0, h1, _, _, ⟨h2, rfl⟩, rfl, hsum⟩ ↦ ?_, fun ⟨k, hf, ht⟩ ↦ ?_⟩
      · have hm : ((w.count true - b₁ : ℕ) : ZMod q) = 0 := by simpa using congrArg Prod.fst hsum
        rw [ZMod.natCast_eq_zero_iff] at hm; rcases hm with ⟨k, hk⟩
        exact ⟨k, by omega, by rw [mul_comm] at hk; omega⟩
      · exact ⟨by omega, by omega, 0, _, ⟨by omega, rfl⟩, rfl, Prod.ext
          (by simp only [zero_add, Prod.fst_zero, ZMod.natCast_eq_zero_iff]
              exact ⟨k, by rw [mul_comm]; omega⟩) (by simp)⟩
  · have : NeZero p := ⟨by omega⟩
    refine isPDARecognizable_congr (fun w ↦ ?_)
      (isPDARecognizable_thresholdMStep b₀ b₁ (M := ZMod p) {(1, (q : ℤ))} {(0, -(p : ℤ))})
    change (_ ∧ _ ∧ _) ↔ _
    simp only [parikhVec_eq_iff_counts, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecBool_false,
      vecBool_true]
    simp only [mStep_singleton, Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero]
    refine ⟨fun ⟨hb₀, hb₁, _, _, rfl, rfl, hsum⟩ ↦ ?_, fun ⟨k, hf, ht⟩ ↦ ?_⟩
    · have hm : ((w.count false - b₀ : ℕ) : ZMod p) = 0 := by simpa using congrArg Prod.fst hsum
      have hc : ↑(w.count false - b₀) * (q : ℤ) + ↑(w.count true - b₁) * -(p : ℤ) = 0 := by
        simpa using congrArg Prod.snd hsum
      rw [ZMod.natCast_eq_zero_iff] at hm; rcases hm with ⟨k, hk⟩
      have hmul : (p : ℤ) * (w.count true - b₁ : ℕ) = (p : ℤ) * (k * q : ℕ) := by
        have : (p : ℤ) * (w.count true - b₁ : ℕ) = ↑(w.count false - b₀) * q -
          (↑(w.count false - b₀) * q + ↑(w.count true - b₁) * -(p : ℤ)) := by ring
        rw [this, hc]; push_cast [hk]; ring
      have hdy := Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega) hmul)
      exact ⟨k, by rw [mul_comm] at hk; omega, by omega⟩
    · have hdx : w.count false - b₀ = p * k := by rw [mul_comm]; omega
      have hdy : w.count true - b₁ = k * q := by omega
      refine ⟨by omega, by omega, _, _, rfl, rfl, Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_add, Prod.fst_zero, add_zero, ZMod.natCast_eq_zero_iff]; exact ⟨k, hdx⟩
      · simp only [Prod.snd_add, Prod.snd_zero]; rw [hdx, hdy]; push_cast; ring
private lemma isPDARecognizable_rayTwo_pos (b₀ b₁ p₁ q₁ p₂ q₂ : ℕ)
    (hp₂ : 0 < p₂) (hdet : p₂ * q₁ < p₁ * q₂) :
    IsPDARecognizable ({w : List Bool | ∃ u₁ u₂ : ℕ,
      parikhVec w = vecBool b₀ b₁ + u₁ • vecBool p₁ q₁ + u₂ • vecBool p₂ q₂} : Language Bool) := by
  have hp₁ : 0 < p₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdet
  let D := p₁ * q₂ - p₂ * q₁; have : NeZero D := ⟨by omega⟩
  let mF : ZMod D × ZMod D := ((q₂ : ZMod D), -(q₁ : ZMod D))
  let mT : ZMod D × ZMod D := (-(p₂ : ZMod D), (p₁ : ZMod D))
  have hLU : q₁ * p₂ ≤ q₂ * p₁ := by rw [mul_comm q₁ p₂, mul_comm q₂ p₁]; exact hdet.le
  refine isPDARecognizable_congr (fun w ↦ ?_) (isPDARecognizable_thresholdMStep b₀ b₁
    (((Finset.range (q₂ * p₁ + 1)).filter (q₁ * p₂ ≤ ·)).image fun (d : ℕ) ↦ (mF, (d : ℤ)))
    {(mT, -(p₁ * p₂ : ℤ))})
  change (_ ∧ _ ∧ _) ↔ _
  simp only [parikhVec_eq_iff_counts, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecBool_false,
    vecBool_true]
  simp only [mStep_interval hLU mF, mStep_singleton, Prod.smul_mk, mF, mT, nsmul_eq_mul]
  refine ⟨fun ⟨hb₀, hb₁, _, _, ⟨S, hS1, hS2, rfl⟩, rfl, hsum⟩ ↦ ?_, fun ⟨u₁, u₂, hf, ht⟩ ↦ ?_⟩
  · have hm1 : (↑(w.count false - b₀) : ZMod D) * q₂ + ↑(w.count true - b₁) * -(p₂ : ZMod D) =
        0 := by simpa using congrArg (fun p ↦ p.1.1) hsum
    have hm2 : (↑(w.count false - b₀) : ZMod D) * -(q₁ : ZMod D) + ↑(w.count true - b₁) * p₁ =
        0 := by simpa using congrArg (fun p ↦ p.1.2) hsum
    have hc : (S : ℤ) + ↑(w.count true - b₁) * -((p₁ : ℤ) * p₂) = 0 := by
      simpa using congrArg Prod.snd hsum
    let dx := w.count false - b₀; let dy := w.count true - b₁
    have hSeq : S = p₁ * p₂ * dy := Nat.cast_injective (R := ℤ) (by
      linarith [show ((p₁ * p₂ * dy : ℕ) : ℤ) = (p₁ : ℤ) * p₂ * dy by push_cast; ring])
    rw [hSeq] at hS1 hS2
    have hle1 : q₁ * dx ≤ p₁ * dy := Nat.le_of_mul_le_mul_left (by linarith) hp₂
    have hle2 : p₂ * dy ≤ q₂ * dx := Nat.le_of_mul_le_mul_left (by linarith) hp₁
    have hdvd {a b : ℕ} (hle : b ≤ a) (hmod : (a : ZMod D) - (b : ZMod D) = 0) : D ∣ a - b := by
      rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle]
    obtain ⟨u₁, hu₁⟩ := hdvd hle2 (by convert hm1 using 1; push_cast; ring)
    obtain ⟨u₂, hu₂⟩ := hdvd hle1 (by convert hm2 using 1; push_cast; ring)
    have hsol (a b c : ℕ) (hrel : ((q₂ : ℤ) * dx - p₂ * dy) * a + ((p₁ : ℤ) * dy - q₁ * dx) * b =
        (D : ℤ) * c) : u₁ * a + u₂ * b = c :=
      Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (show (D : ℤ) ≠ 0 by omega) (by
        have h1 : (q₂ : ℤ) * dx - p₂ * dy = D * u₁ := by omega
        have h2 : (p₁ : ℤ) * dy - q₁ * dx = D * u₂ := by omega
        push_cast; calc (D : ℤ) * ((u₁ : ℤ) * a + u₂ * b) = (D * u₁) * a + (D * u₂) * b := by ring
          _ = (D : ℤ) * c := by rw [← h1, ← h2, hrel]))
    have hD' : (D : ℤ) = (p₁ : ℤ) * q₂ - p₂ * q₁ := by omega
    have hdxEq := hsol p₁ p₂ dx (by rw [hD']; ring); have hdyEq := hsol q₁ q₂ dy (by rw [hD']; ring)
    exact ⟨u₁, u₂, by omega, by omega⟩
  · let dx := w.count false - b₀; let dy := w.count true - b₁
    have hdx : dx = u₁ * p₁ + u₂ * p₂ := by omega
    have hdy : dy = u₁ * q₁ + u₂ * q₂ := by omega
    refine ⟨by omega, by omega, _, _, ⟨p₁ * p₂ * dy,
      by change q₁ * p₂ * dx ≤ _; rw [hdx, hdy]; nlinarith [Nat.mul_le_mul_left (p₂ * u₂) hdet.le],
      by change _ ≤ q₂ * p₁ * dx; rw [hdx, hdy]; nlinarith [Nat.mul_le_mul_left (p₁ * u₁) hdet.le],
      rfl⟩, rfl, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · simp only [Prod.fst_add, Prod.fst_zero]
      rw [show (dx : ZMod D) * q₂ + (dy : ZMod D) * -(p₂ : ZMod D) =
        u₁ * ((p₁ * q₂ - p₂ * q₁ : ℕ) : ZMod D) by
          rw [Nat.cast_sub hdet.le]; push_cast [hdx, hdy]; ring, ZMod.natCast_self, mul_zero]
    · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
      rw [show (dx : ZMod D) * -(q₁ : ZMod D) + (dy : ZMod D) * p₁ =
        u₂ * ((p₁ * q₂ - p₂ * q₁ : ℕ) : ZMod D) by
          rw [Nat.cast_sub hdet.le]; push_cast [hdx, hdy]; ring, ZMod.natCast_self, mul_zero]
    · simp only [Prod.snd_add, Prod.snd_zero]; push_cast; ring
private lemma isPDARecognizable_rayTwo_indep (b₀ b₁ p₁ q₁ p₂ q₂ : ℕ)
    (hdet : p₂ * q₁ < p₁ * q₂) :
    IsPDARecognizable ({w : List Bool | ∃ u₁ u₂ : ℕ,
      parikhVec w = vecBool b₀ b₁ + u₁ • vecBool p₁ q₁ + u₂ • vecBool p₂ q₂} : Language Bool) := by
  have hp₁ : 0 < p₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdet
  have hq₂ : 0 < q₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hdet
  rcases Nat.eq_zero_or_pos p₂ with rfl | hp₂
  · have : NeZero p₁ := ⟨by omega⟩; have : NeZero q₂ := ⟨by omega⟩
    refine isPDARecognizable_congr (fun w ↦ ?_) (isPDARecognizable_thresholdMStep b₀ b₁
      (M := ZMod p₁ × ZMod q₂) {((1, 0), (q₁ : ℤ))} {((0, 0), -(p₁ : ℤ)), ((0, 1), 0)})
    change (_ ∧ _ ∧ _) ↔ _
    simp only [parikhVec_eq_iff_counts, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecBool_false,
      vecBool_true, mul_zero, add_zero]
    simp only [mStep_singleton, mStep_pair, Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero]
    refine ⟨fun ⟨hb₀, hb₁, _, _, rfl, ⟨t₁, t₂, ht, rfl⟩, hsum⟩ ↦ ?_, fun ⟨u₁, u₂, hf, ht⟩ ↦ ?_⟩
    · have hm1 : ((w.count false - b₀ : ℕ) : ZMod p₁) = 0 := by
        simpa using congrArg (fun p ↦ p.1.1) hsum
      have hm2 : (t₂ : ZMod q₂) = 0 := by simpa using congrArg (fun p ↦ p.1.2) hsum
      have hc : ↑(w.count false - b₀) * (q₁ : ℤ) + (t₁ : ℤ) * -(p₁ : ℤ) = 0 := by
        simpa using congrArg Prod.snd hsum
      rw [ZMod.natCast_eq_zero_iff] at hm1; rcases hm1 with ⟨u₁, hu₁⟩
      rw [ZMod.natCast_eq_zero_iff] at hm2; rcases hm2 with ⟨u₂, hu₂⟩
      have hmul : (p₁ : ℤ) * t₁ = (p₁ : ℤ) * (u₁ * q₁ : ℕ) := by
        have hu₁' : ((w.count false - b₀ : ℕ) : ℤ) = (p₁ : ℤ) * u₁ := by exact_mod_cast hu₁
        rw [hu₁'] at hc; linarith [show (p₁ : ℤ) * t₁ - (p₁ : ℤ) * (u₁ * q₁ : ℕ) =
          -((p₁ : ℤ) * u₁ * q₁ + t₁ * -p₁) by push_cast; ring]
      have ht₁ := Nat.cast_injective (R := ℤ) (mul_left_cancel₀ (show (p₁ : ℤ) ≠ 0 by omega) hmul)
      exact ⟨u₁, u₂, by rw [mul_comm] at hu₁; omega, by rw [mul_comm] at hu₂; omega⟩
    · have hdx : w.count false - b₀ = p₁ * u₁ := by rw [mul_comm]; omega
      refine ⟨by omega, by omega, _, _, rfl, ⟨u₁ * q₁, u₂ * q₂, by omega, rfl⟩,
        Prod.ext (Prod.ext ?_ ?_) ?_⟩
      · simp only [Prod.fst_add, Prod.fst_zero, add_zero, ZMod.natCast_eq_zero_iff]; exact ⟨u₁, hdx⟩
      · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add,
          ZMod.natCast_eq_zero_iff]; exact ⟨u₂, by rw [mul_comm]⟩
      · simp only [Prod.snd_add, Prod.snd_zero]; rw [hdx]; push_cast; ring
  · exact isPDARecognizable_rayTwo_pos b₀ b₁ p₁ q₁ p₂ q₂ hp₂ hdet
private lemma zero_notMem_of_linearIndep {P : Finset (Bool → ℕ)}
    (hP : LinearIndepOn ℕ id (P : Set (Bool → ℕ))) : (0 : Bool → ℕ) ∉ P := fun h0 ↦ by
  have h := linearIndepOn_finset_iffₛ.mp hP (fun x ↦ if x = 0 then 1 else 0) 0
    (Finset.sum_congr rfl fun x _ ↦ by split_ifs with hx <;> simp [hx]) 0 h0
  simp at h
private lemma sum_pos_of_mem_linearIndep {P : Finset (Bool → ℕ)}
    (hP : LinearIndepOn ℕ id (P : Set (Bool → ℕ))) {v : Bool → ℕ} (hv : v ∈ P) :
    0 < v false + v true := by
  by_contra h
  exact zero_notMem_of_linearIndep hP ((show v = 0 by ext b; cases b <;> (simp; omega)) ▸ hv)
private lemma slope_ne_of_linearIndep {P : Finset (Bool → ℕ)}
    (hP : LinearIndepOn ℕ id (P : Set (Bool → ℕ))) {u v : Bool → ℕ}
    (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) : u false * v true ≠ v false * u true := fun heq ↦ by
  have hvpos := sum_pos_of_mem_linearIndep hP hv
  have hrel : (v false + v true) • u = (u false + u true) • v := by
    ext b; cases b <;> simp only [Pi.smul_apply, smul_eq_mul] <;> nlinarith
  have hlin := linearIndepOn_finset_iffₛ.mp hP (fun x ↦ if x = u then v false + v true else 0)
    (fun x ↦ if x = v then u false + u true else 0)
    (by simp only [id_eq, ite_smul, zero_smul, Finset.sum_ite_eq', hu, hv, ↓reduceIte, hrel]) u hu
  simp [huv] at hlin; omega
private lemma not_three_of_linearIndep {P : Finset (Bool → ℕ)}
    (hP : LinearIndepOn ℕ id (P : Set (Bool → ℕ))) {u m v : Bool → ℕ}
    (hu : u ∈ P) (hm : m ∈ P) (hv : v ∈ P) (hum : u ≠ m) (hmv : m ≠ v) (huv : u ≠ v)
    (h1 : m false * u true ≤ u false * m true) (h2 : v false * m true ≤ m false * v true) :
    False := by
  have hlt := lt_of_le_of_ne
    (Nat.le_of_mul_le_mul_right (by nlinarith) (sum_pos_of_mem_linearIndep hP hm))
    (slope_ne_of_linearIndep hP hu hv huv).symm
  let D := u false * v true - v false * u true
  let α := m false * v true - v false * m true; let β := u false * m true - m false * u true
  have hrel : D • m = α • u + β • v := by
    ext b; cases b <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      exact Nat.cast_injective (R := ℤ) (by push_cast [D, α, β, hlt.le, h1, h2]; ring)
  have hlin := linearIndepOn_finset_iffₛ.mp hP (fun x ↦ if x = m then D else 0)
    (fun x ↦ (if x = u then α else 0) + (if x = v then β else 0))
    (by simp only [id_eq, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
          Finset.sum_ite_eq', hu, hm, hv, ↓reduceIte, hrel]) m hm
  simp [hum.symm, hmv] at hlin; omega
private lemma card_le_two_of_linearIndep {P : Finset (Bool → ℕ)}
    (hP : LinearIndepOn ℕ id (P : Set (Bool → ℕ))) : P.card ≤ 2 := by
  by_contra hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < P.card); have := Finset.card_erase_of_mem ha
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (P.erase a).card)
  obtain ⟨hba, hbP⟩ := Finset.mem_erase.mp hb; have := Finset.card_erase_of_mem hb
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((P.erase a).erase b).card)
  obtain ⟨hcb, hca⟩ := Finset.mem_erase.mp hc; obtain ⟨hca', hcP⟩ := Finset.mem_erase.mp hca
  have hord (x y : Bool → ℕ) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hyc : y ≠ c) (hxc : x ≠ c)
      (hxyS : y false * x true ≤ x false * y true) : False := by
    rcases le_total (x false * c true) (c false * x true) with hcx | hxcS
    · exact not_three_of_linearIndep hP hcP hx hy hxc.symm hxy hyc.symm hcx hxyS
    · rcases le_total (y false * c true) (c false * y true) with hcy | hycS
      · exact not_three_of_linearIndep hP hx hcP hy hxc hyc.symm hxy hxcS hcy
      · exact not_three_of_linearIndep hP hx hy hcP hxy hyc hxc hxyS hycS
  rcases le_total (b false * a true) (a false * b true) with hab | hbaS
  · exact hord a b ha hbP hba.symm hcb.symm hca'.symm hab
  · exact hord b a hbP ha hba hca'.symm hcb.symm hbaS
private lemma mem_closure_pair (v₁ v₂ x : Bool → ℕ) :
    x ∈ AddSubmonoid.closure ({v₁, v₂} : Set (Bool → ℕ)) ↔
      ∃ u₁ u₂ : ℕ, x = u₁ • v₁ + u₂ • v₂ := by
  refine ⟨fun hx ↦ ?_, fun ⟨u₁, u₂, hx⟩ ↦ hx ▸ AddSubmonoid.add_mem _
    (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert _ _)) u₁)
    (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton v₂))) u₂)⟩
  induction hx using AddSubmonoid.closure_induction with
  | mem _ hz =>
    exact (Set.mem_insert_iff.mp hz).elim (fun h ↦ ⟨1, 0, by simp [h]⟩)
      (fun h ↦ ⟨0, 1, by simp [Set.mem_singleton_iff.mp h]⟩)
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₁, a₂, rfl⟩; rcases ih2 with ⟨b₁, b₂, rfl⟩
    exact ⟨a₁ + b₁, a₂ + b₂, by ext d; simp; ring⟩
private lemma isPDARecognizable_of_isProperLinearSet {s : Set (Bool → ℕ)}
    (hs : IsProperLinearSet s) :
    IsPDARecognizable ({w : List Bool | parikhVec w ∈ s} : Language Bool) := by
  rcases isProperLinearSet_iff.mp hs with ⟨b, P, hP, rfl⟩
  have hcard := card_le_two_of_linearIndep hP
  rcases h : P.card with _ | _ | m
  · rw [Finset.card_eq_zero.mp h]
    refine isPDARecognizable_congr (fun w ↦ ?_) (isPDARecognizable_rayOne (b false) (b true) 0 0)
    have hv0 : vecBool 0 0 = 0 := by ext d; cases d <;> rfl
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨0, AddSubmonoid.zero_mem _, by simpa [hv0, ← eq_vecBool b] using hk.symm⟩,
      fun ⟨y, hy, hyb⟩ ↦ ⟨0, by
        simp only [SetLike.mem_coe, Finset.coe_empty, AddSubmonoid.closure_empty,
          AddSubmonoid.mem_bot] at hy
        subst hy; simpa [hv0, ← eq_vecBool b] using hyb.symm⟩⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    refine isPDARecognizable_congr (fun w ↦ ?_)
      (isPDARecognizable_rayOne (b false) (b true) (v false) (v true))
    change (∃ k : ℕ, parikhVec w = vecBool (b false) (b true) + k • vecBool (v false) (v true)) ↔ _
    simp only [Finset.coe_singleton, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add,
      AddSubmonoid.mem_closure_singleton, ← eq_vecBool b, ← eq_vecBool v]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k • v, ⟨k, rfl⟩, hk.symm⟩, fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  · obtain rfl : m = 0 := by omega
    obtain ⟨v₁, v₂, hvne, rfl⟩ := Finset.card_eq_two.mp h
    let S₂ : Set (Bool → ℕ) :=
      b +ᵥ (AddSubmonoid.closure (({v₁, v₂} : Finset (Bool → ℕ)) : Set (Bool → ℕ)) : Set _)
    have hpair (u v : Bool → ℕ) (huv : ({u, v} : Set (Bool → ℕ)) = {v₁, v₂})
        (hd : v false * u true < u false * v true) :
        IsPDARecognizable ({w : List Bool | parikhVec w ∈ S₂} : Language Bool) := by
      refine isPDARecognizable_congr (fun w ↦ ?_)
        (isPDARecognizable_rayTwo_indep (b false) (b true) (u false) (u true) (v false) (v true) hd)
      change (∃ u₁ u₂ : ℕ, parikhVec w = vecBool (b false) (b true) +
        u₁ • vecBool (u false) (u true) + u₂ • vecBool (v false) (v true)) ↔ parikhVec w ∈ S₂
      simp only [S₂, Finset.coe_insert, Finset.coe_singleton, ← huv, Set.mem_vadd_set,
        SetLike.mem_coe, vadd_eq_add, mem_closure_pair, ← eq_vecBool b, ← eq_vecBool u,
        ← eq_vecBool v]
      exact ⟨fun ⟨u₁, u₂, hk⟩ ↦ ⟨u₁ • u + u₂ • v, ⟨u₁, u₂, rfl⟩, by rw [← add_assoc, ← hk]⟩,
        fun ⟨_, ⟨u₁, u₂, rfl⟩, hk⟩ ↦ ⟨u₁, u₂, by rw [← hk, add_assoc]⟩⟩
    rcases lt_or_gt_of_ne (slope_ne_of_linearIndep hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hvne) with hlt | hgt
    · exact hpair v₂ v₁ (Set.pair_comm v₂ v₁) hlt
    · exact hpair v₁ v₂ rfl hgt
/-- For any linear set `s : Set (Bool → ℕ)`, `{w : List Bool | parikhVec w ∈ s}` is
PDA-recognizable. -/
theorem isPDARecognizable_preimage_parikhVec_of_isLinearSet {s : Set (Bool → ℕ)}
    (hs : IsLinearSet s) :
    IsPDARecognizable ({w : List Bool | parikhVec w ∈ s} : Language Bool) := by
  rcases isProperSemilinearSet_iff.mp hs.isProperSemilinearSet with ⟨S, hS, rfl⟩
  refine isPDARecognizable_congr (fun w ↦ ?_)
    (IsPDARecognizable.biUnion_finset S fun t ht ↦ isPDARecognizable_of_isProperLinearSet (hS t ht))
  change (w ∈ ⋃ i ∈ S, ({u : List Bool | parikhVec u ∈ i} : Set (List Bool))) ↔
    parikhVec w ∈ ⋃₀ (S : Set (Set (Bool → ℕ))); simp
/-- For any semilinear set `s : Set (Bool → ℕ)`, `{w : List Bool | parikhVec w ∈ s}` is
PDA-recognizable. -/
theorem isPDARecognizable_preimage_parikhVec_of_isSemilinearSet {s : Set (Bool → ℕ)}
    (hs : IsSemilinearSet s) :
    IsPDARecognizable ({w : List Bool | parikhVec w ∈ s} : Language Bool) := by
  rcases isSemilinearSet_iff.mp hs with ⟨S, hS, rfl⟩
  refine isPDARecognizable_congr (fun w ↦ ?_)
    (IsPDARecognizable.biUnion_finset S fun t ht ↦
      isPDARecognizable_preimage_parikhVec_of_isLinearSet (hS t ht))
  change (w ∈ ⋃ i ∈ S, ({u : List Bool | parikhVec u ∈ i} : Set (List Bool))) ↔
    parikhVec w ∈ ⋃₀ (S : Set (Set (Bool → ℕ))); simp
/-- **Two-Letter Permutation-Closed Converse** (pushdown automata): every permutation-closed
language `L : Language Bool` whose Parikh image is semilinear is PDA-recognizable. -/
theorem isPDARecognizable_of_isPermClosed_of_isSemilinearSet {L : Language Bool}
    (hperm : L.IsPermClosed) (hsemi : IsSemilinearSet (parikhImage L)) : L.IsPDARecognizable :=
  isPDARecognizable_congr (fun _ ↦ hperm.mem_iff_parikhVec_mem.symm)
    (isPDARecognizable_preimage_parikhVec_of_isSemilinearSet hsemi)
/-- Every permutation-closed language `L : Language Bool` whose Parikh image is semilinear is
context-free. -/
theorem isContextFree_of_isPermClosed_of_isSemilinearSet {L : Language Bool}
    (hperm : L.IsPermClosed) (hsemi : IsSemilinearSet (parikhImage L)) : L.IsContextFree :=
  (isPDARecognizable_of_isPermClosed_of_isSemilinearSet hperm hsemi).isContextFree
/-- A permutation-closed language `L : Language Bool` is PDA-recognizable iff its Parikh image is
semilinear. -/
theorem isPDARecognizable_iff_isSemilinearSet_of_isPermClosed {L : Language Bool}
    (hperm : L.IsPermClosed) : L.IsPDARecognizable ↔ IsSemilinearSet (parikhImage L) :=
  ⟨IsPDARecognizable.isSemilinearSet_parikhImage,
    isPDARecognizable_of_isPermClosed_of_isSemilinearSet hperm⟩
/-- A permutation-closed language `L : Language Bool` is context-free iff its Parikh image is
semilinear. -/
theorem isContextFree_iff_isSemilinearSet_of_isPermClosed {L : Language Bool}
    (hperm : L.IsPermClosed) : L.IsContextFree ↔ IsSemilinearSet (parikhImage L) :=
  ⟨IsContextFree.isSemilinearSet_parikhImage,
    isContextFree_of_isPermClosed_of_isSemilinearSet hperm⟩
end TwoLetterConverse

/-! ### Part 4: Concrete Non-Regular Witnesses -/
section Witnesses
/-- The canonical balanced context-free language `{falseⁿ ++ trueⁿ | n : ℕ}` over `Bool`. -/
def balancedABLanguage : Language Bool :=
  {w : List Bool | ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true}
theorem balancedABLanguage_def :
    balancedABLanguage =
      {w : List Bool | ∃ n : ℕ, w = List.replicate n false ++ List.replicate n true} := by rfl
private def balancedABGrammar : ContextFreeGrammar Bool :=
  ⟨Unit, (), {⟨(), []⟩, ⟨(), [.terminal false, .nonterminal (), .terminal true]⟩}⟩
private lemma mem_balancedABGrammar_rules :
    ∀ r : ContextFreeRule Bool balancedABGrammar.NT, r ∈ balancedABGrammar.rules ↔
      r = ⟨balancedABGrammar.initial, []⟩ ∨ r = ⟨balancedABGrammar.initial,
        [.terminal false, .nonterminal balancedABGrammar.initial, .terminal true]⟩ := by
  unfold balancedABGrammar; simp
/-- `balancedABLanguage` is context-free. -/
theorem isContextFree_balancedABLanguage : balancedABLanguage.IsContextFree := by
  refine ⟨balancedABGrammar, ?_⟩
  have hwrap (k : ℕ) : false :: ((List.replicate k false ++ List.replicate k true) ++ [true]) =
      List.replicate (k + 1) false ++ List.replicate (k + 1) true := by
    rw [List.replicate_succ, List.replicate_succ', List.cons_append, List.append_assoc]
  have hfwd : ∀ n
      (t : ContextFreeGrammar.DerivationTree balancedABGrammar balancedABGrammar.initial),
      t.size = n → ∃ k, t.yield = List.replicate k false ++ List.replicate k true := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨r, hr, _, ch⟩ rfl; rcases (mem_balancedABGrammar_rules r).mp hr with rfl | rfl
      · cases ch; exact ⟨0, rfl⟩
      · cases ch with | terminal _ f1 =>
          obtain ⟨⟨t', f2⟩, hf1⟩ :=
            ContextFreeGrammar.DerivationTree.ofConsForest f1; dsimp only at hf1
          cases f2 with | terminal _ f3 =>
            cases f3
            obtain ⟨k, hk⟩ := ih t'.size (by
              change t'.size < 1 + f1.size
              rw [← hf1, ContextFreeGrammar.DerivationTree.size_consForest]; omega) t' rfl
            refine ⟨k + 1, ?_⟩; change false :: f1.yield = _
            rw [← hf1, ContextFreeGrammar.DerivationTree.yield_consForest, hk]; exact hwrap k
  have hbwd : ∀ k,
    ∃ t : ContextFreeGrammar.DerivationTree balancedABGrammar balancedABGrammar.initial,
      t.yield = List.replicate k false ++ List.replicate k true := by
    intro k; induction k with
    | zero => exact ⟨⟨⟨_, []⟩, (mem_balancedABGrammar_rules _).mpr (.inl rfl), rfl, .nil⟩, rfl⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨⟨⟨_, [.terminal false, .nonterminal balancedABGrammar.initial, .terminal true]⟩,
        (mem_balancedABGrammar_rules _).mpr (.inr rfl), rfl,
        .terminal false (t.consForest (.terminal true .nil))⟩, ?_⟩
      change false :: (t.consForest (.terminal true .nil)).yield = _
      rw [ContextFreeGrammar.DerivationTree.yield_consForest, ht]; exact hwrap k
  ext w; rw [ContextFreeGrammar.mem_language_iff_exists_derivationTree, balancedABLanguage_def]
  exact ⟨fun ⟨t, hw⟩ ↦ hw ▸ hfwd t.size t rfl, fun ⟨k, hk⟩ ↦ let ⟨t, ht⟩ := hbwd k; ⟨t, hk ▸ ht⟩⟩
/-- `balancedABLanguage` is PDA-recognizable. -/
theorem isPDARecognizable_balancedABLanguage : balancedABLanguage.IsPDARecognizable :=
  isContextFree_balancedABLanguage.isPDARecognizable
/-- The Parikh image of `balancedABLanguage` is semilinear. -/
theorem isSemilinearSet_parikhImage_balancedABLanguage :
    IsSemilinearSet (parikhImage balancedABLanguage) :=
  isContextFree_balancedABLanguage.isSemilinearSet_parikhImage
/-- `balancedABLanguage` is not permutation-closed (`[false, true]` vs `[true, false]`). -/
theorem not_isPermClosed_balancedABLanguage : ¬ balancedABLanguage.IsPermClosed := fun hperm ↦ by
  rcases hperm.mem_of_perm (List.Perm.swap true false []) ⟨1, rfl⟩ with ⟨_ | _ | n, hn⟩ <;>
    simp [List.replicate_succ] at hn
/-- The permutation-closed majority language `{w : List Bool | w.count false < w.count true}`. -/
def majorityTrueLanguage : Language Bool := {w : List Bool | w.count false < w.count true}
theorem majorityTrueLanguage_def :
    majorityTrueLanguage = {w : List Bool | w.count false < w.count true} := by rfl
/-- `majorityTrueLanguage` is permutation-closed. -/
theorem isPermClosed_majorityTrueLanguage : majorityTrueLanguage.IsPermClosed := fun u v hp ↦ by
  change u.count false < u.count true ↔ v.count false < v.count true
  rw [hp.count_eq false, hp.count_eq true]
/-- The Parikh image of `majorityTrueLanguage` is semilinear. -/
theorem isSemilinearSet_parikhImage_majorityTrueLanguage :
    IsSemilinearSet (parikhImage majorityTrueLanguage) := by
  refine IsLinearSet.isSemilinearSet ⟨vecBool 0 1, {vecBool 1 1, vecBool 0 1},
    (Set.finite_singleton _).insert _, ?_⟩
  ext v; simp only [mem_parikhImage_iff, Set.mem_vadd_set, SetLike.mem_coe, vadd_eq_add,
    mem_closure_pair]
  refine ⟨fun ⟨w, hw, hvw⟩ ↦ ?_, fun ⟨_, ⟨u₁, u₂, rfl⟩, hv⟩ ↦ ?_⟩
  · subst hvw; have hlt : w.count false < w.count true := hw
    exact ⟨_, ⟨w.count false, w.count true - 1 - w.count false, rfl⟩,
      by ext b; cases b <;> simp [vecBool]; omega⟩
  · subst hv; refine ⟨List.replicate u₁ false ++ List.replicate (1 + u₁ + u₂) true, ?_, ?_⟩
    · change List.count false _ < List.count true _
      simp [List.count_append, List.count_replicate]; omega
    · ext b; cases b <;> simp [vecBool, List.count_append, List.count_replicate]; omega
/-- `majorityTrueLanguage` is PDA-recognizable. -/
theorem isPDARecognizable_majorityTrueLanguage : majorityTrueLanguage.IsPDARecognizable :=
  isPDARecognizable_of_isPermClosed_of_isSemilinearSet
    isPermClosed_majorityTrueLanguage isSemilinearSet_parikhImage_majorityTrueLanguage
/-- `majorityTrueLanguage` is context-free. -/
theorem isContextFree_majorityTrueLanguage : majorityTrueLanguage.IsContextFree :=
  isContextFree_of_isPermClosed_of_isSemilinearSet
    isPermClosed_majorityTrueLanguage isSemilinearSet_parikhImage_majorityTrueLanguage
end Witnesses
end Language
