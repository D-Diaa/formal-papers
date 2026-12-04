module

public import PaperLib.GroupTheory.Presentation.BMWPresentation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.Group.End
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Burger--Mozes--Wise Groups and Cayley Graphs as Products of Trees

Geometric characterization of Burger--Mozes--Wise (BMW) groups and their Cayley graphs
(Caprace 2019, Prop. 4.2), proved under standard Lean axioms.
Documented.
-/

public section

namespace Group

private lemma act_mul_smul {G V : Type*} [Group G] (act : MulAction G V) (g h : G) (v : V) :
    act.smul (g * h) v = act.smul g (act.smul h v) := act.mul_smul g h v

private lemma act_one_smul {G V : Type*} [Group G] (act : MulAction G V) (v : V) :
    act.smul 1 v = v := act.one_smul v

/-! ### 1. Burger--Mozes--Wise Groups -/

/-- A group `G` is a **Burger--Mozes--Wise (BMW) group** if it admits a factor-preserving,
free, vertex-transitive action by graph automorphisms on the Cartesian product `T₁ □ T₂` of
two locally finite simplicial trees. -/
@[expose] def IsBMWGroup (G : Type*) [Group G] : Prop :=
  ∃ (V₁ V₂ : Type) (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (_ : T₁.LocallyFinite) (_ : T₂.LocallyFinite)
    (act₁ : MulAction G V₁) (act₂ : MulAction G V₂),
    T₁.IsTree ∧ T₂.IsTree ∧
      (∀ (g : G) {u v : V₁}, T₁.Adj u v → T₁.Adj (act₁.smul g u) (act₁.smul g v)) ∧
      (∀ (g : G) {u v : V₂}, T₂.Adj u v → T₂.Adj (act₂.smul g u) (act₂.smul g v)) ∧
      (∀ g : G, (∃ p : V₁ × V₂, (act₁.smul g p.1, act₂.smul g p.2) = p) → g = 1) ∧
      (∀ p q : V₁ × V₂, ∃ g : G, (act₁.smul g p.1, act₂.smul g p.2) = q)

/-- Definitional expansion of `Group.IsBMWGroup`. -/
lemma isBMWGroup_def (G : Type*) [Group G] :
    IsBMWGroup G =
      (∃ (V₁ V₂ : Type) (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
        (_ : T₁.LocallyFinite) (_ : T₂.LocallyFinite)
        (act₁ : MulAction G V₁) (act₂ : MulAction G V₂),
        T₁.IsTree ∧ T₂.IsTree ∧
          (∀ (g : G) {u v : V₁}, T₁.Adj u v → T₁.Adj (act₁.smul g u) (act₁.smul g v)) ∧
          (∀ (g : G) {u v : V₂}, T₂.Adj u v → T₂.Adj (act₂.smul g u) (act₂.smul g v)) ∧
          (∀ g : G, (∃ p : V₁ × V₂, (act₁.smul g p.1, act₂.smul g p.2) = p) → g = 1) ∧
          (∀ p q : V₁ × V₂, ∃ g : G, (act₁.smul g p.1, act₂.smul g p.2) = q)) := rfl

/-- The property of being a BMW group is invariant under group isomorphism. -/
theorem IsBMWGroup.of_mulEquiv {G H : Type*} [Group G] [Group H]
    (hG : IsBMWGroup G) (e : G ≃* H) : IsBMWGroup H := by
  obtain ⟨V₁, V₂, T₁, T₂, hLF₁, hLF₂, act₁, act₂, hT₁, hT₂, hAdj₁, hAdj₂, hFree, hTrans⟩ := hG
  refine ⟨V₁, V₂, T₁, T₂, hLF₁, hLF₂, MulAction.compHom V₁ e.symm.toMonoidHom,
    MulAction.compHom V₂ e.symm.toMonoidHom, hT₁, hT₂,
    fun h _ _ huv ↦ hAdj₁ (e.symm h) huv, fun h _ _ huv ↦ hAdj₂ (e.symm h) huv,
    fun h hp ↦ by simpa using congrArg e (hFree (e.symm h) hp), fun p q ↦ ?_⟩
  obtain ⟨g, hg⟩ := hTrans p q
  exact ⟨e g, by
    change (act₁.smul (e.symm (e g)) p.1, act₂.smul (e.symm (e g)) p.2) = q; simpa using hg⟩

/-! ### 2. Reduced-Word Simplicial Trees over an Involutive Alphabet -/

section ReducedWordTree

/-- A reduced word over `Group.BMWSignedLetter S'`: a finite list with no adjacent cancelling
pair `a, a.inv`. -/
@[ext] structure BMWReducedWord {S : Type*} (S' : Set S) : Type _ where
  /-- The underlying list of signed letters. -/
  toList : List (BMWSignedLetter S')
  /-- Adjacent letters do not cancel under `BMWSignedLetter.inv`. -/
  isChain : toList.IsChain (fun a b ↦ b ≠ a.inv)

namespace BMWReducedWord
variable {S : Type*} {S' : Set S}

/-- The empty reduced word. -/
@[expose] def nil : BMWReducedWord S' := ⟨[], List.IsChain.nil⟩

instance instNonempty (S' : Set S) : Nonempty (BMWReducedWord S') := ⟨nil⟩

/-- Definitional expansion of `Group.BMWReducedWord.nil`. -/
@[simp, grind =] lemma toList_nil : (nil (S' := S')).toList = [] := rfl

/-- Reversing the underlying list of a reduced word preserves reducedness. -/
@[expose] def rev (w : BMWReducedWord S') : BMWReducedWord S' :=
  ⟨w.toList.reverse, List.isChain_reverse.mpr
    (w.isChain.imp fun _ _ h heq ↦ h (by rw [heq, BMWSignedLetter.inv_inv]))⟩

/-- Underlying list of `Group.BMWReducedWord.rev`. -/
@[simp, grind =] lemma toList_rev (w : BMWReducedWord S') : w.rev.toList = w.toList.reverse := rfl

/-- Reversal of reduced words is an involution. -/
@[simp, grind =] lemma rev_rev (w : BMWReducedWord S') : w.rev.rev = w :=
  BMWReducedWord.ext (List.reverse_reverse w.toList)

/-- Reversal fixes the empty reduced word. -/
@[simp, grind =] lemma rev_nil : (nil (S' := S')).rev = nil := BMWReducedWord.ext rfl

/-- Left reduced multiplication of a reduced word by a signed letter `u`. -/
@[expose] noncomputable def consRed (u : BMWSignedLetter S') (w : BMWReducedWord S') :
    BMWReducedWord S' := by
  classical
  exact match hw : w.toList with
    | [] => ⟨[u], List.IsChain.singleton u⟩
    | a :: rest =>
      if h : a = u.inv then ⟨rest, List.IsChain.tail (hw ▸ w.isChain)⟩
      else ⟨u :: a :: rest, List.IsChain.cons_cons h (hw ▸ w.isChain)⟩

private noncomputable def consRedList (u : BMWSignedLetter S') :
    List (BMWSignedLetter S') → List (BMWSignedLetter S')
  | [] => [u]
  | a :: rest => by classical exact if a = u.inv then rest else u :: a :: rest
private lemma toList_consRed (u : BMWSignedLetter S') (w : BMWReducedWord S') :
    (consRed u w).toList = consRedList u w.toList := by
  classical
  rcases w with ⟨_ | ⟨a, rest⟩, hl⟩
  · rfl
  · change (if h : a = u.inv then (⟨rest, _⟩ : BMWReducedWord S') else ⟨u :: a :: rest, _⟩).toList =
      if a = u.inv then rest else u :: a :: rest
    split_ifs <;> rfl

/-- Definitional expansion of `Group.BMWReducedWord.consRed`. -/
lemma consRed_def (u : BMWSignedLetter S') (w : BMWReducedWord S') :
    (consRed u w).toList = match w.toList with
      | [] => [u]
      | a :: rest => by classical exact if a = u.inv then rest else u :: a :: rest := by
  rw [toList_consRed]; cases w.toList <;> rfl

/-- Left reduced multiplication on the empty word yields the singleton `[u]`. -/
@[simp, grind =] lemma toList_consRed_nil (u : BMWSignedLetter S') :
    (consRed u (nil (S' := S'))).toList = [u] := by rw [toList_consRed]; rfl

/-- Left reduced multiplication by `u` followed by `u.inv` is the identity. -/
@[simp, grind =] theorem consRed_inv_consRed (u : BMWSignedLetter S') (w : BMWReducedWord S') :
    consRed u.inv (consRed u w) = w := by
  classical
  apply BMWReducedWord.ext; rw [toList_consRed, toList_consRed]
  rcases w with ⟨_ | ⟨a, rest⟩, hl⟩
  · change (if u = u.inv.inv then [] else [u.inv, u]) = []; simp [BMWSignedLetter.inv_inv]
  · change consRedList u.inv (if a = u.inv then rest else u :: a :: rest) = a :: rest
    split_ifs with h
    · subst h; cases rest with
      | nil => rfl
      | cons b rest' =>
        change (if b = u.inv.inv then rest' else u.inv :: b :: rest') = u.inv :: b :: rest'
        rw [List.isChain_cons_cons] at hl; simp only [hl.1, ↓reduceIte]
    · change (if u = u.inv.inv then a :: rest else u.inv :: u :: a :: rest) = a :: rest
      simp [BMWSignedLetter.inv_inv]

/-- Right reduced multiplication of a reduced word by a signed letter `u`. -/
@[expose] noncomputable def snocRed (w : BMWReducedWord S') (u : BMWSignedLetter S') :
    BMWReducedWord S' := (consRed u w.rev).rev

/-- Definitional expansion of `Group.BMWReducedWord.snocRed`. -/
lemma snocRed_def (w : BMWReducedWord S') (u : BMWSignedLetter S') :
    snocRed w u = (consRed u w.rev).rev := rfl

private noncomputable def snocRedList :
    List (BMWSignedLetter S') → BMWSignedLetter S' → List (BMWSignedLetter S')
  | [], u => [u]
  | [a], u => by classical exact if u = a.inv then [] else [a, u]
  | a :: b :: rest, u => a :: snocRedList (b :: rest) u
private lemma rev_consRedList_rev :
    ∀ (l : List (BMWSignedLetter S')) (u : BMWSignedLetter S'),
      (consRedList u l.reverse).reverse = snocRedList l u
  | [], _ => rfl
  | [a], u => by
    classical
    change (if a = u.inv then [] else [u, a]).reverse = if u = a.inv then [] else [a, u]
    by_cases h1 : a = u.inv
    · subst h1; simp [BMWSignedLetter.inv_inv]
    · simp only [h1, show u ≠ a.inv from fun h ↦ h1 (by rw [h, BMWSignedLetter.inv_inv]),
        ↓reduceIte]; rfl
  | a :: b :: rest, u => by
    classical
    have ih := rev_consRedList_rev (b :: rest) u
    obtain ⟨hd, tl, hrev⟩ := List.exists_cons_of_ne_nil (show (b :: rest).reverse ≠ [] by simp)
    rw [show (a :: b :: rest).reverse = hd :: (tl ++ [a]) by
      rw [List.reverse_cons, hrev, List.cons_append]]
    rw [hrev] at ih
    change (if hd = u.inv then tl ++ [a] else u :: hd :: (tl ++ [a])).reverse =
      a :: snocRedList (b :: rest) u
    change (if hd = u.inv then tl else u :: hd :: tl).reverse = snocRedList (b :: rest) u at ih
    by_cases h : hd = u.inv <;> simp only [h, ↓reduceIte] at ih ⊢
    · rw [List.reverse_append, ← ih]; rfl
    · rw [← ih]; simp
private lemma toList_snocRed (w : BMWReducedWord S') (u : BMWSignedLetter S') :
    (snocRed w u).toList = snocRedList w.toList u := by
  rw [snocRed_def, toList_rev, toList_consRed, toList_rev, rev_consRedList_rev]

/-- Right reduced multiplication on the empty word yields the singleton `[u]`. -/
@[simp, grind =] lemma toList_snocRed_nil (u : BMWSignedLetter S') :
    (snocRed (nil (S' := S')) u).toList = [u] := by rw [toList_snocRed]; rfl

/-- Right reduced multiplication by `u` followed by `u.inv` is the identity. -/
@[simp, grind =] theorem snocRed_snocRed_inv (w : BMWReducedWord S') (u : BMWSignedLetter S') :
    snocRed (snocRed w u) u.inv = w := by simp only [snocRed_def, rev_rev, consRed_inv_consRed]

/-- Right reduced multiplication on a fixed reduced word is injective in the letter. -/
theorem snocRed_injective (w : BMWReducedWord S') : Function.Injective (snocRed w) := by
  intro u₁ u₂ h
  have hlist : consRedList u₁ w.toList.reverse = consRedList u₂ w.toList.reverse := by
    simpa [snocRed_def, toList_consRed] using congrArg (fun x : BMWReducedWord S' ↦ x.rev.toList) h
  cases hrev : w.toList.reverse with
  | nil => rw [hrev] at hlist; exact (List.cons.inj hlist).1
  | cons a rest =>
    classical
    rw [hrev] at hlist
    change (if a = u₁.inv then rest else u₁ :: a :: rest) =
      (if a = u₂.inv then rest else u₂ :: a :: rest) at hlist
    by_cases h1 : a = u₁.inv <;> by_cases h2 : a = u₂.inv
    · exact BMWSignedLetter.inv_injective (h1.symm.trans h2)
    · simp only [h2, ↓reduceIte] at hlist; simp only [h1, ↓reduceIte] at hlist
      have := congrArg List.length hlist; simp at this; omega
    · simp only [h1, ↓reduceIte] at hlist; simp only [h2, ↓reduceIte] at hlist
      have := congrArg List.length hlist; simp at this; omega
    · simp only [h1, h2, ↓reduceIte] at hlist; exact (List.cons.inj hlist).1

private lemma snocRedList_length_cases :
    ∀ (l : List (BMWSignedLetter S')) (u : BMWSignedLetter S'),
      (snocRedList l u).length = l.length + 1 ∨
        ((snocRedList l u).length + 1 = l.length ∧ snocRedList l u = l.dropLast)
  | [], _ => Or.inl rfl
  | [a], u => by
    classical
    change (if u = a.inv then [] else [a, u]).length = 2 ∨
      ((if u = a.inv then [] else [a, u]).length + 1 = 1 ∧ (if u = a.inv then [] else [a, u]) = [])
    split_ifs <;> simp
  | a :: b :: rest, u => (snocRedList_length_cases (b :: rest) u).imp
      (fun h ↦ by simp [snocRedList, h]) (fun ⟨h1, h2⟩ ↦ ⟨by simp [snocRedList, h1], by
        simp [snocRedList, h2]⟩)
private lemma consRedList_snocRedList (u : BMWSignedLetter S') :
    ∀ (l : List (BMWSignedLetter S')) (c : BMWSignedLetter S'),
      consRedList u (snocRedList l c) = snocRedList (consRedList u l) c
  | [], _ => rfl
  | [a], c => by
    classical
    change consRedList u (if c = a.inv then [] else [a, c]) =
      snocRedList (if a = u.inv then [] else [u, a]) c
    by_cases hca : c = a.inv <;> by_cases hau : a = u.inv
    · subst hca hau; simp [consRedList, snocRedList, BMWSignedLetter.inv_inv]
    · subst hca; simp [consRedList, snocRedList, hau]
    · subst hau; simp [consRedList, snocRedList,
        show c ≠ u from fun h ↦ hca (by rw [h, BMWSignedLetter.inv_inv])]
    · simp [consRedList, snocRedList, hau, hca]
  | a :: b :: rest, c => by
    classical
    change (if a = u.inv then snocRedList (b :: rest) c else u :: a :: snocRedList (b :: rest) c) =
      snocRedList (if a = u.inv then b :: rest else u :: a :: b :: rest) c
    split_ifs <;> rfl

/-- Left and right reduced multiplication commute on `Group.BMWReducedWord`. -/
theorem consRed_snocRed (u : BMWSignedLetter S') (w : BMWReducedWord S')
    (c : BMWSignedLetter S') : consRed u (snocRed w c) = snocRed (consRed u w) c := by
  apply BMWReducedWord.ext; rw [toList_consRed, toList_snocRed, toList_snocRed, toList_consRed]
  exact consRedList_snocRedList u w.toList c

end BMWReducedWord

/-- The reduced-word simplicial graph on `Group.BMWReducedWord S'`, where two reduced words
are adjacent if and only if they differ by right reduced multiplication by one signed letter. -/
@[expose] noncomputable def bmwReducedWordTree {S : Type*} (S' : Set S) :
    SimpleGraph (BMWReducedWord S') where
  Adj w₁ w₂ := ∃ u : BMWSignedLetter S', w₂ = w₁.snocRed u
  symm := ⟨fun _ _ ⟨u, hu⟩ ↦ ⟨u.inv, by rw [hu, BMWReducedWord.snocRed_snocRed_inv]⟩⟩
  loopless := ⟨fun w ⟨u, hu⟩ ↦ by
    have hlen := congrArg (fun x : BMWReducedWord S' ↦ x.toList.length) hu
    rw [BMWReducedWord.toList_snocRed] at hlen
    rcases BMWReducedWord.snocRedList_length_cases w.toList u with h | ⟨h, _⟩ <;> omega⟩

/-- Adjacency characterization for `Group.bmwReducedWordTree`. -/
@[simp, grind =] theorem bmwReducedWordTree_adj {S : Type*} {S' : Set S}
    {w₁ w₂ : BMWReducedWord S'} :
    (bmwReducedWordTree S').Adj w₁ w₂ ↔ ∃ u : BMWSignedLetter S', w₂ = w₁.snocRed u := Iff.rfl

private lemma bmwReducedWordTree_reachable_nil {S : Type*} {S' : Set S} :
    ∀ (n : ℕ) (w : BMWReducedWord S'),
      w.toList.length = n → (bmwReducedWordTree S').Reachable BMWReducedWord.nil w
  | 0, w, hw => by
    rw [show w = BMWReducedWord.nil from BMWReducedWord.ext (List.eq_nil_of_length_eq_zero hw)]
  | n + 1, w, hw => by
    have hne : w.toList ≠ [] := fun h ↦ by simp [h] at hw
    let u := w.toList.getLast hne
    let w' : BMWReducedWord S' := ⟨w.toList.dropLast, List.IsChain.dropLast w.isChain⟩
    have hstep : ∀ (l : List (BMWSignedLetter S')) (a : BMWSignedLetter S'),
        (l ++ [a]).IsChain (fun x y ↦ y ≠ x.inv) →
        BMWReducedWord.snocRedList l a = l ++ [a] := fun l a hch ↦ by
      induction l with
      | nil => rfl
      | cons x rest ih => cases rest with
        | nil =>
          classical
          rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at hch
          change (if a = x.inv then [] else [x, a]) = [x, a]; simp [hch.1]
        | cons y rest' =>
          rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hch
          exact congrArg (x :: ·) (ih hch.2)
    have hadj : (bmwReducedWordTree S').Adj w' w := ⟨u, BMWReducedWord.ext (by
      have hcat := List.dropLast_append_getLast hne
      rw [BMWReducedWord.toList_snocRed]
      exact ((hstep _ u (hcat.symm ▸ w.isChain)).trans hcat).symm)⟩
    exact (bmwReducedWordTree_reachable_nil n w' (by simp [w', hw])).trans hadj.reachable
private lemma edges_head_ne_of_isChain {V : Type*} {G : SimpleGraph V} {u v w : V}
    {hadj : G.Adj u v} {p : G.Walk v w} (hch : (SimpleGraph.Walk.cons hadj p).edges.IsChain (· ≠ ·))
    {e : Sym2 V} (he : p.edges.head? = some e) : s(u, v) ≠ e := by
  cases hp : p.edges with
  | nil => simp [hp] at he
  | cons e₀ es =>
    rw [hp, List.head?_cons] at he; obtain rfl := Option.some.inj he
    rw [SimpleGraph.Walk.edges_cons, hp, List.isChain_cons_cons] at hch; exact hch.1
private lemma bmwReducedWordTree_upward_walk {S : Type*} {S' : Set S} :
    ∀ {a b : BMWReducedWord S'} (p : (bmwReducedWordTree S').Walk a b),
      p.edges.IsChain (· ≠ ·) → ∀ {c : BMWReducedWord S'}, (bmwReducedWordTree S').Adj c a →
        c.toList.length < a.toList.length →
        (∀ e, p.edges.head? = some e → s(c, a) ≠ e) → c.toList.length < b.toList.length
  | _, _, .nil, _, _, _, hlt, _ => hlt
  | a, _, .cons hadj' p', hch, c, hadj, hlt, hhead => by
    rename_i d
    have hdc : d ≠ c := fun h ↦ by
      subst h; exact hhead s(a, d) (by simp [SimpleGraph.Walk.edges_cons]) Sym2.eq_swap
    have hdrop_c : c.toList = a.toList.dropLast := by
      have ⟨u, hu⟩ := hadj.symm; rw [hu, BMWReducedWord.toList_snocRed] at hlt ⊢
      rcases BMWReducedWord.snocRedList_length_cases a.toList u with _ | ⟨_, hdrop⟩
      · omega
      · exact hdrop
    have hlt' : a.toList.length < d.toList.length := by
      have ⟨u', hu'⟩ := hadj'
      have hdl : d.toList = BMWReducedWord.snocRedList a.toList u' := by
        rw [hu', BMWReducedWord.toList_snocRed]
      rcases BMWReducedWord.snocRedList_length_cases a.toList u' with _ | ⟨_, hdrop⟩
      · rw [hdl]; omega
      · exact False.elim (hdc (BMWReducedWord.ext (by rw [hdl, hdrop_c]; exact hdrop)))
    exact lt_trans hlt (bmwReducedWordTree_upward_walk p' (List.IsChain.tail hch) hadj' hlt'
      (fun _ he ↦ edges_head_ne_of_isChain hch he))

/-- The reduced-word graph `Group.bmwReducedWordTree S'` is a simplicial tree. -/
theorem isTree_bmwReducedWordTree {S : Type*} (S' : Set S) :
    (bmwReducedWordTree S').IsTree where
  connected := ⟨fun w₁ w₂ ↦
    (bmwReducedWordTree_reachable_nil w₁.toList.length w₁ rfl).symm.trans
      (bmwReducedWordTree_reachable_nil w₂.toList.length w₂ rfl)⟩
  isAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    cases c with
    | nil => exact hc.ne_nil rfl
    | cons hadj p =>
      rename_i w₁
      have htrail := hc.isTrail; have hch := htrail.edges_nodup.isChain
      have ⟨u₁, hu₁⟩ := hadj
      have hw₁l : w₁.toList = BMWReducedWord.snocRedList v.toList u₁ := by
        rw [hu₁, BMWReducedWord.toList_snocRed]
      rcases BMWReducedWord.snocRedList_length_cases v.toList u₁ with hlen | ⟨_, hdrop₁⟩
      · have := bmwReducedWordTree_upward_walk p (List.IsChain.tail hch) hadj
          (by rw [hw₁l]; omega) (fun _ he ↦ edges_head_ne_of_isChain hch he); omega
      · have hrev_cyc := hc.reverse
        cases hrev : (SimpleGraph.Walk.cons hadj p).reverse with
        | nil => exact hrev_cyc.ne_nil hrev
        | cons hadj₂ q =>
          rename_i w₂
          have hw₂_ne : w₂ ≠ w₁ := fun heq ↦ by
            subst heq
            have hlen3 : 3 ≤ (SimpleGraph.Walk.cons hadj p).length := hc.three_le_length
            have hp_ne : p.edges ≠ [] := fun hp0 ↦ by
              have : p.length = 0 := by rw [← SimpleGraph.Walk.length_edges, hp0, List.length_nil]
              simp only [SimpleGraph.Walk.length_cons] at hlen3; omega
            have hhr := congrArg List.head? (by rw [← hrev, SimpleGraph.Walk.edges_reverse] :
              (SimpleGraph.Walk.cons hadj₂ q).edges = (SimpleGraph.Walk.cons hadj p).edges.reverse)
            rw [SimpleGraph.Walk.edges_cons, List.head?_cons, List.head?_reverse,
              SimpleGraph.Walk.edges_cons,
              List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hhr
            have hnotmem : s(v, w₂) ∉ p.edges := (List.nodup_cons.mp htrail.edges_nodup).1
            have hlast_p : p.edges.getLast hp_ne = s(v, w₂) := by
              rw [← List.getLast_cons hp_ne]; exact Option.some.inj hhr.symm
            exact hnotmem (hlast_p ▸ List.getLast_mem hp_ne)
          have ⟨u₂, hu₂⟩ := hadj₂
          have hw₂l : w₂.toList = BMWReducedWord.snocRedList v.toList u₂ := by
            rw [hu₂, BMWReducedWord.toList_snocRed]
          have hlt₂ : v.toList.length < w₂.toList.length := by
            rcases BMWReducedWord.snocRedList_length_cases v.toList u₂ with _ | ⟨_, hdrop₂⟩
            · rw [hw₂l]; omega
            · exact False.elim (hw₂_ne (BMWReducedWord.ext
                (by rw [hw₂l, hw₁l]; exact hdrop₂.trans hdrop₁.symm)))
          have hch₂ : (SimpleGraph.Walk.cons hadj₂ q).edges.IsChain (· ≠ ·) :=
            hrev ▸ hrev_cyc.isTrail.edges_nodup.isChain
          have := bmwReducedWordTree_upward_walk q (List.IsChain.tail hch₂) hadj₂ hlt₂
            (fun _ he ↦ edges_head_ne_of_isChain hch₂ he); omega

/-- Equivalence between `BMWSignedLetter S'` and the neighbor set of any vertex `w` in
`Group.bmwReducedWordTree S'`. -/
@[expose] noncomputable def bmwReducedWordTreeNeighborEquiv {S : Type*} (S' : Set S)
    (w : BMWReducedWord S') : BMWSignedLetter S' ≃ (bmwReducedWordTree S').neighborSet w :=
  Equiv.ofBijective (fun u ↦ ⟨w.snocRed u, ⟨u, rfl⟩⟩)
    ⟨fun _ _ h ↦ BMWReducedWord.snocRed_injective w (congrArg Subtype.val h),
     fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu.symm⟩⟩

/-- When `S` is finite, `Group.bmwReducedWordTree S'` is locally finite. -/
@[expose, instance_reducible]
noncomputable def locallyFiniteBMWReducedWordTree {S : Type*} (S' : Set S)
    [Finite S] : (bmwReducedWordTree S').LocallyFinite := fun w ↦
  have : Finite ((bmwReducedWordTree S').neighborSet w) :=
    Finite.of_equiv (BMWSignedLetter S') (bmwReducedWordTreeNeighborEquiv S' w)
  Fintype.ofFinite _

/-- Every vertex of `Group.bmwReducedWordTree S'` has `2 * |S \ S'| + |S'|` neighbors. -/
theorem card_neighborSet_bmwReducedWordTree {S : Type*} (S' : Set S) [Finite S]
    (w : BMWReducedWord S') :
    Nat.card ((bmwReducedWordTree S').neighborSet w) =
      2 * Nat.card {t : S // t ∉ S'} + Nat.card S' := by
  rw [← Nat.card_congr (bmwReducedWordTreeNeighborEquiv S' w), BMWSignedLetter.card_eq]

/-- For finite `S`, `Group.bmwReducedWordTree S'` is regular of degree `2 * |S \ S'| + |S'|`. -/
theorem isRegularOfDegree_bmwReducedWordTree {S : Type*} (S' : Set S) [Finite S]
    [hLF : (bmwReducedWordTree S').LocallyFinite] :
    (bmwReducedWordTree S').IsRegularOfDegree
      (2 * Nat.card {t : S // t ∉ S'} + Nat.card S') := fun w ↦ by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    card_neighborSet_bmwReducedWordTree]

end ReducedWordTree

/-! ### 3. Square-Completion Bijection, Factor Actions, and Cayley Graph Isomorphism -/

section DirectionTwo

private structure BMWSwapData {S₁ S₂ : Type*} (S₁' : Set S₁) (S₂' : Set S₂) where
  s₁ : BMWSignedLetter S₂' → BMWSignedLetter S₁' → BMWSignedLetter S₁'
  s₂ : BMWSignedLetter S₂' → BMWSignedLetter S₁' → BMWSignedLetter S₂'
  inv_left : ∀ v u, s₁ v.inv (s₁ v u) = u ∧ s₂ v.inv (s₁ v u) = (s₂ v u).inv
  inv_right : ∀ v u, s₁ (s₂ v u) u.inv = (s₁ v u).inv ∧ s₂ (s₂ v u) u.inv = v

section SwapDataAPI
variable {S₁ S₂ : Type*} {S₁' : Set S₁} {S₂' : Set S₂}
private lemma BMWSwapData.s₁_injective (d : BMWSwapData S₁' S₂') (v : BMWSignedLetter S₂') :
    Function.Injective (d.s₁ v) := fun u₁ u₂ h ↦ by
  rw [← (d.inv_left v u₁).1, ← (d.inv_left v u₂).1, h]
private def BMWSwapData.pushList (d : BMWSwapData S₁' S₂') :
    BMWSignedLetter S₂' → List (BMWSignedLetter S₁') → List (BMWSignedLetter S₁')
  | _, [] => []
  | v, u :: rest => d.s₁ v u :: d.pushList (d.s₂ v u) rest
private def BMWSwapData.tail (d : BMWSwapData S₁' S₂') :
    BMWSignedLetter S₂' → List (BMWSignedLetter S₁') → BMWSignedLetter S₂'
  | v, [] => v
  | v, u :: rest => d.tail (d.s₂ v u) rest
private lemma BMWSwapData.pushList_isChain (d : BMWSwapData S₁' S₂') :
    ∀ (v : BMWSignedLetter S₂') (l : List (BMWSignedLetter S₁')),
      l.IsChain (fun a b ↦ b ≠ a.inv) → (d.pushList v l).IsChain (fun a b ↦ b ≠ a.inv)
  | _, [], _ => List.IsChain.nil
  | v, [u], _ => List.IsChain.singleton (d.s₁ v u)
  | v, u₁ :: u₂ :: rest, hl => by
    rw [List.isChain_cons_cons] at hl
    refine List.IsChain.cons_cons (fun heq ↦ ?_) (d.pushList_isChain (d.s₂ v u₁) (u₂ :: rest) hl.2)
    rw [← (d.inv_right v u₁).1] at heq; exact hl.1 (d.s₁_injective (d.s₂ v u₁) heq)
private lemma BMWSwapData.pushList_inv_left (d : BMWSwapData S₁' S₂') :
    ∀ (v : BMWSignedLetter S₂') (l : List (BMWSignedLetter S₁')),
      d.pushList v.inv (d.pushList v l) = l
  | _, [] => rfl
  | v, u :: rest => by
    simp only [pushList, (d.inv_left v u).1, (d.inv_left v u).2,
      d.pushList_inv_left (d.s₂ v u) rest]
private lemma BMWSwapData.pushList_consRedList (d : BMWSwapData S₁' S₂')
    (v : BMWSignedLetter S₂') (u : BMWSignedLetter S₁') (l : List (BMWSignedLetter S₁')) :
    d.pushList v (BMWReducedWord.consRedList u l) =
      BMWReducedWord.consRedList (d.s₁ v u) (d.pushList (d.s₂ v u) l) := by
  classical
  cases l with
  | nil => rfl
  | cons a rest =>
    change d.pushList v (if a = u.inv then rest else u :: a :: rest) =
      if d.s₁ (d.s₂ v u) a = (d.s₁ v u).inv then d.pushList (d.s₂ (d.s₂ v u) a) rest
      else d.s₁ v u :: d.s₁ (d.s₂ v u) a :: d.pushList (d.s₂ (d.s₂ v u) a) rest
    have hiff : d.s₁ (d.s₂ v u) a = (d.s₁ v u).inv ↔ a = u.inv := by
      rw [← (d.inv_right v u).1]; exact (d.s₁_injective (d.s₂ v u)).eq_iff
    by_cases h1 : a = u.inv
    · subst h1; simp only [↓reduceIte, hiff.mpr rfl, (d.inv_right v u).2]
    · simp only [h1, mt hiff.mp h1, ↓reduceIte]; rfl
private lemma BMWSwapData.pushList_snocRedList (d : BMWSwapData S₁' S₂') :
    ∀ (v : BMWSignedLetter S₂') (l : List (BMWSignedLetter S₁')) (c : BMWSignedLetter S₁'),
      d.pushList v (BMWReducedWord.snocRedList l c) =
        BMWReducedWord.snocRedList (d.pushList v l) (d.s₁ (d.tail v l) c)
  | _, [], _ => rfl
  | v, [a], c => by
    classical
    change d.pushList v (if c = a.inv then [] else [a, c]) =
      if d.s₁ (d.s₂ v a) c = (d.s₁ v a).inv then [] else [d.s₁ v a, d.s₁ (d.s₂ v a) c]
    have hiff : d.s₁ (d.s₂ v a) c = (d.s₁ v a).inv ↔ c = a.inv := by
      rw [← (d.inv_right v a).1]; exact (d.s₁_injective (d.s₂ v a)).eq_iff
    by_cases h1 : c = a.inv
    · simp only [hiff.mpr h1, ↓reduceIte]; simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, mt hiff.mp h1, ↓reduceIte]; rfl
  | v, a :: b :: rest, c =>
    congrArg (d.s₁ v a :: ·) (d.pushList_snocRedList (d.s₂ v a) (b :: rest) c)
private def BMWSwapData.push (d : BMWSwapData S₁' S₂')
    (v : BMWSignedLetter S₂') (w : BMWReducedWord S₁') : BMWReducedWord S₁' :=
  ⟨d.pushList v w.toList, d.pushList_isChain v w.toList w.isChain⟩
private lemma BMWSwapData.push_inv_left (d : BMWSwapData S₁' S₂')
    (v : BMWSignedLetter S₂') (w : BMWReducedWord S₁') :
    d.push v.inv (d.push v w) = w := BMWReducedWord.ext (d.pushList_inv_left v w.toList)
private lemma BMWSwapData.push_consRed (d : BMWSwapData S₁' S₂')
    (v : BMWSignedLetter S₂') (u : BMWSignedLetter S₁') (w : BMWReducedWord S₁') :
    d.push v (BMWReducedWord.consRed u w) =
      BMWReducedWord.consRed (d.s₁ v u) (d.push (d.s₂ v u) w) := by
  apply BMWReducedWord.ext
  change d.pushList v (BMWReducedWord.consRed u w).toList =
    (BMWReducedWord.consRed (d.s₁ v u) (d.push (d.s₂ v u) w)).toList
  rw [BMWReducedWord.toList_consRed, BMWReducedWord.toList_consRed]
  exact d.pushList_consRedList v u w.toList
private noncomputable def BMWSwapData.pushPerm (d : BMWSwapData S₁' S₂')
    (v : BMWSignedLetter S₂') : Equiv.Perm (BMWReducedWord S₁') :=
  ⟨d.push v, d.push v.inv, d.push_inv_left v,
    fun w ↦ by simpa [BMWSignedLetter.inv_inv] using d.push_inv_left v.inv w⟩
private lemma BMWSwapData.pushPerm_inv (d : BMWSwapData S₁' S₂') (v : BMWSignedLetter S₂') :
    (d.pushPerm v)⁻¹ = d.pushPerm v.inv := Equiv.ext fun _ ↦ rfl
end SwapDataAPI

private noncomputable def bmwConsPerm {S : Type*} {S' : Set S} (u : BMWSignedLetter S') :
    Equiv.Perm (BMWReducedWord S') :=
  ⟨BMWReducedWord.consRed u, BMWReducedWord.consRed u.inv, BMWReducedWord.consRed_inv_consRed u,
    fun w ↦ by simpa [BMWSignedLetter.inv_inv] using BMWReducedWord.consRed_inv_consRed u.inv w⟩
private lemma bmwConsPerm_inv {S : Type*} {S' : Set S} (u : BMWSignedLetter S') :
    (bmwConsPerm u)⁻¹ = bmwConsPerm u.inv := Equiv.ext fun _ ↦ rfl
private lemma freeGroup_lift_signed {α S G : Type*} [Group G] {S' : Set S} (inj : S → α)
    (sigGen : S → Bool → FreeGroup α) (ht : ∀ s, sigGen s true = FreeGroup.of (inj s))
    (hf : ∀ s, sigGen s false = (FreeGroup.of (inj s))⁻¹) (f : α → G) (e : BMWSignedLetter S' → G)
    (hpos : ∀ s, f (inj s) = e (BMWSignedLetter.mkPos s))
    (hinv : ∀ u, (e u)⁻¹ = e u.inv) (u : BMWSignedLetter S') :
    FreeGroup.lift f (sigGen u.gen u.sign) = e u := by
  cases hs : u.sign
  · have hu : u.gen ∉ S' := fun h ↦ Bool.false_ne_true (hs ▸ u.sign_of_mem h)
    have hiu : (BMWSignedLetter.mkPos (S' := S') u.gen).inv = u := BMWSignedLetter.ext rfl
      (by rw [BMWSignedLetter.inv_sign_of_notMem (u := BMWSignedLetter.mkPos u.gen) hu, hs]; rfl)
    rw [hf, map_inv, FreeGroup.lift_apply_of, hpos, hinv, hiu]
  · rw [ht, FreeGroup.lift_apply_of, hpos,
      show BMWSignedLetter.mkPos (S' := S') u.gen = u from BMWSignedLetter.ext rfl hs.symm]
private lemma liftSignedA {A X G : Type*} [Group G] {RA : Set A} (f : A ⊕ X → G)
    (eA : BMWSignedLetter RA → G) (hpos : ∀ a, f (Sum.inl a) = eA (.mkPos a))
    (hinv : ∀ u, (eA u)⁻¹ = eA u.inv) (u : BMWSignedLetter RA) :
    FreeGroup.lift f (bmwSignedGenA u.gen u.sign) = eA u :=
  freeGroup_lift_signed Sum.inl bmwSignedGenA (fun _ ↦ bmwSignedGenA_true _)
    (fun _ ↦ bmwSignedGenA_false _) f eA hpos hinv u
private lemma liftSignedX {A X G : Type*} [Group G] {RX : Set X} (f : A ⊕ X → G)
    (eX : BMWSignedLetter RX → G) (hpos : ∀ x, f (Sum.inr x) = eX (.mkPos x))
    (hinv : ∀ v, (eX v)⁻¹ = eX v.inv) (v : BMWSignedLetter RX) :
    FreeGroup.lift f (bmwSignedGenX v.gen v.sign) = eX v :=
  freeGroup_lift_signed Sum.inr bmwSignedGenX (fun _ ↦ bmwSignedGenX_true _)
    (fun _ ↦ bmwSignedGenX_false _) f eX hpos hinv v
private lemma bmw_square_eq_one_of_four {G : Type*} [Group G] {a a' x x' : G}
    (h : a * x * a' * x' = 1 ∨ a' * x' * a * x = 1 ∨
      a⁻¹ * x'⁻¹ * a'⁻¹ * x⁻¹ = 1 ∨ a'⁻¹ * x⁻¹ * a⁻¹ * x'⁻¹ = 1) :
    a * x * a' * x' = 1 := by
  rcases h with h | h | h | h
  · exact h
  · calc a * x * a' * x' = (a' * x')⁻¹ * (a' * x' * a * x) * (a' * x') := by group
      _ = 1 := by rw [h]; group
  · have h2 : x * a' * x' * a = 1 := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv h
    calc a * x * a' * x' = a * (x * a' * x' * a) * a⁻¹ := by group
      _ = 1 := by rw [h2]; group
  · have h2 : x' * a * x * a' = 1 := by
      simpa [mul_inv_rev, mul_assoc] using congrArg Inv.inv h
    calc a * x * a' * x' = x'⁻¹ * (x' * a * x * a') * x' := by group
      _ = 1 := by rw [h2]; group

section PresentedBMW
variable {A X : Type*} {R : Set (FreeGroup (A ⊕ X))}
private def bmwSquareRelProp (R : Set (FreeGroup (A ⊕ X)))
    (u u' : BMWSignedLetter (bmwOrderTwoGensA R)) (v v' : BMWSignedLetter (bmwOrderTwoGensX R)) :
    Prop :=
  bmwSquareWord u u' v v' ∈ R ∨ bmwSquareWord u' u v' v ∈ R ∨
  bmwSquareWord u.inv u'.inv v'.inv v.inv ∈ R ∨ bmwSquareWord u'.inv u.inv v.inv v'.inv ∈ R
private lemma bmwSquareRelProp_swap {u u' : BMWSignedLetter (bmwOrderTwoGensA R)}
    {v v' : BMWSignedLetter (bmwOrderTwoGensX R)} (h : bmwSquareRelProp R u u' v v') :
    bmwSquareRelProp R u' u v' v := by simp only [bmwSquareRelProp] at h ⊢; tauto
private lemma bmwSquareRelProp_inv {u u' : BMWSignedLetter (bmwOrderTwoGensA R)}
    {v v' : BMWSignedLetter (bmwOrderTwoGensX R)} (h : bmwSquareRelProp R u u' v v') :
    bmwSquareRelProp R u.inv u'.inv v'.inv v.inv := by
  simp only [bmwSquareRelProp, BMWSignedLetter.inv_inv] at h ⊢; tauto
private noncomputable def bmwCorner (hR : IsBMWPresentation R)
    (u : BMWSignedLetter (bmwOrderTwoGensA R)) (v : BMWSignedLetter (bmwOrderTwoGensX R)) :=
  (hR.2.2.2 u v).choose
private lemma bmwCorner_spec (hR : IsBMWPresentation R) (u v) :
    bmwSquareRelProp R u (bmwCorner hR u v).1 v (bmwCorner hR u v).2 := (hR.2.2.2 u v).choose_spec.1
private lemma bmwCorner_unique (hR : IsBMWPresentation R)
    {u u' : BMWSignedLetter (bmwOrderTwoGensA R)} {v v' : BMWSignedLetter (bmwOrderTwoGensX R)}
    (h : bmwSquareRelProp R u u' v v') : (u', v') = bmwCorner hR u v :=
  (hR.2.2.2 u v).choose_spec.2 (u', v') h
private noncomputable def bmwSwapDataA (hR : IsBMWPresentation R) :
    BMWSwapData (bmwOrderTwoGensA R) (bmwOrderTwoGensX R) where
  s₁ v u := (bmwCorner hR u.inv v.inv).1
  s₂ v u := (bmwCorner hR u.inv v.inv).2
  inv_left v u := by
    have h3 := bmwCorner_unique hR (u := (bmwCorner hR u.inv v.inv).1.inv) (v := v.inv.inv)
      (by simpa [BMWSignedLetter.inv_inv] using
        bmwSquareRelProp_swap (bmwSquareRelProp_inv (bmwCorner_spec hR u.inv v.inv)))
    exact Prod.ext_iff.mp h3.symm
  inv_right v u := by
    have h3 := bmwCorner_unique hR (u := u.inv.inv) (v := (bmwCorner hR u.inv v.inv).2.inv)
      (by simpa [BMWSignedLetter.inv_inv] using
        bmwSquareRelProp_inv (bmwCorner_spec hR u.inv v.inv))
    exact Prod.ext_iff.mp h3.symm
private noncomputable def bmwSwapDataX (hR : IsBMWPresentation R) :
    BMWSwapData (bmwOrderTwoGensX R) (bmwOrderTwoGensA R) where
  s₁ u v := (bmwCorner hR u v).2.inv
  s₂ u v := (bmwCorner hR u v).1.inv
  inv_left u v := by
    have h3 := bmwCorner_unique hR (bmwSquareRelProp_inv (bmwCorner_spec hR u v))
    exact ⟨by rw [← congrArg Prod.snd h3, BMWSignedLetter.inv_inv], by rw [← congrArg Prod.fst h3]⟩
  inv_right u v := by
    have h3 := bmwCorner_unique hR
      (bmwSquareRelProp_swap (bmwSquareRelProp_inv (bmwCorner_spec hR u v)))
    exact ⟨by rw [← congrArg Prod.snd h3, BMWSignedLetter.inv_inv],
      by rw [← congrArg Prod.fst h3, BMWSignedLetter.inv_inv]⟩
private noncomputable def bmwActAGen (hR : IsBMWPresentation R) :
    A ⊕ X → Equiv.Perm (BMWReducedWord (bmwOrderTwoGensA R))
  | Sum.inl a => bmwConsPerm (.mkPos a) | Sum.inr x => (bmwSwapDataA hR).pushPerm (.mkPos x)
private noncomputable def bmwActXGen (hR : IsBMWPresentation R) :
    A ⊕ X → Equiv.Perm (BMWReducedWord (bmwOrderTwoGensX R))
  | Sum.inl a => (bmwSwapDataX hR).pushPerm (.mkPos a) | Sum.inr x => bmwConsPerm (.mkPos x)
private lemma perm_sq_one_of_inv_eq {S α : Type*} {S' : Set S}
    (p : BMWSignedLetter S' → Equiv.Perm α) (hinv : ∀ u, (p u)⁻¹ = p u.inv) {s : S} (hs : s ∈ S') :
    (p (BMWSignedLetter.mkPos s)) ^ 2 = 1 := by
  rw [sq, ← mul_inv_cancel (p (.mkPos s)), hinv, BMWSignedLetter.inv_of_mem hs]
private lemma bmwActAGen_rels (hR : IsBMWPresentation R) :
    ∀ r ∈ R, FreeGroup.lift (bmwActAGen hR) r = 1 := fun r hr ↦ by
  have hA := liftSignedA (bmwActAGen hR) bmwConsPerm (fun _ ↦ rfl) bmwConsPerm_inv
  have hX := liftSignedX (bmwActAGen hR) (bmwSwapDataA hR).pushPerm (fun _ ↦ rfl)
    (bmwSwapDataA hR).pushPerm_inv
  rcases hR.2.2.1 r hr with ⟨a | x, rfl⟩ | ⟨u, u', v, v', rfl⟩
  · rw [map_pow, FreeGroup.lift_apply_of]; exact perm_sq_one_of_inv_eq _ bmwConsPerm_inv hr
  · rw [map_pow, FreeGroup.lift_apply_of]
    exact perm_sq_one_of_inv_eq _ (bmwSwapDataA hR).pushPerm_inv hr
  · rw [bmwSquareWord_def, bmwSquareRel_def, map_mul, map_mul, map_mul, hA u, hX v, hA u', hX v']
    have hcor := bmwCorner_unique hR (bmwSquareRelProp_swap (bmwSquareRelProp_inv (Or.inl hr)))
    ext1 w; change BMWReducedWord.consRed u ((bmwSwapDataA hR).push v
      (BMWReducedWord.consRed u' ((bmwSwapDataA hR).push v' w))) = w
    rw [(bmwSwapDataA hR).push_consRed v u', show (bmwSwapDataA hR).s₁ v u' = u.inv from
      (congrArg Prod.fst hcor).symm, show (bmwSwapDataA hR).s₂ v u' = v'.inv from
      (congrArg Prod.snd hcor).symm, (bmwSwapDataA hR).push_inv_left v']
    simpa [BMWSignedLetter.inv_inv] using BMWReducedWord.consRed_inv_consRed u.inv w
private lemma bmwActXGen_rels (hR : IsBMWPresentation R) :
    ∀ r ∈ R, FreeGroup.lift (bmwActXGen hR) r = 1 := fun r hr ↦ by
  have hA := liftSignedA (bmwActXGen hR) (bmwSwapDataX hR).pushPerm (fun _ ↦ rfl)
    (bmwSwapDataX hR).pushPerm_inv
  have hX := liftSignedX (bmwActXGen hR) bmwConsPerm (fun _ ↦ rfl) bmwConsPerm_inv
  rcases hR.2.2.1 r hr with ⟨a | x, rfl⟩ | ⟨u, u', v, v', rfl⟩
  · rw [map_pow, FreeGroup.lift_apply_of]
    exact perm_sq_one_of_inv_eq _ (bmwSwapDataX hR).pushPerm_inv hr
  · rw [map_pow, FreeGroup.lift_apply_of]; exact perm_sq_one_of_inv_eq _ bmwConsPerm_inv hr
  · rw [bmwSquareWord_def, bmwSquareRel_def, map_mul, map_mul, map_mul, hA u, hX v, hA u', hX v']
    have hcor := bmwCorner_unique hR (Or.inl hr)
    ext1 w; change (bmwSwapDataX hR).push u (BMWReducedWord.consRed v
      ((bmwSwapDataX hR).push u' (BMWReducedWord.consRed v' w))) = w
    rw [(bmwSwapDataX hR).push_consRed u v,
      show (bmwSwapDataX hR).s₁ u v = v'.inv from
        congrArg BMWSignedLetter.inv (congrArg Prod.snd hcor).symm,
      show (bmwSwapDataX hR).s₂ u v = u'.inv from
        congrArg BMWSignedLetter.inv (congrArg Prod.fst hcor).symm,
      (bmwSwapDataX hR).push_inv_left u', BMWReducedWord.consRed_inv_consRed v' w]
private noncomputable def bmwActAHom (hR : IsBMWPresentation R) :
    PresentedGroup R →* Equiv.Perm (BMWReducedWord (bmwOrderTwoGensA R)) :=
  PresentedGroup.toGroup (bmwActAGen_rels hR)
private noncomputable def bmwActXHom (hR : IsBMWPresentation R) :
    PresentedGroup R →* Equiv.Perm (BMWReducedWord (bmwOrderTwoGensX R)) :=
  PresentedGroup.toGroup (bmwActXGen_rels hR)
private lemma bmwPerm_preserves_adj_of_gen {α S : Type*} {S' : Set S}
    {R' : Set (FreeGroup α)} (hom : PresentedGroup R' →* Equiv.Perm (BMWReducedWord S'))
    (hgen : ∀ t w₁ w₂, (bmwReducedWordTree S').Adj w₁ w₂ ↔
      (bmwReducedWordTree S').Adj (hom (PresentedGroup.of t) w₁) (hom (PresentedGroup.of t) w₂))
    (g : PresentedGroup R') {w₁ w₂ : BMWReducedWord S'}
    (hadj : (bmwReducedWordTree S').Adj w₁ w₂) :
    (bmwReducedWordTree S').Adj (hom g w₁) (hom g w₂) :=
  (PresentedGroup.generated_by R'
    { carrier := {k | ∀ w₁ w₂, (bmwReducedWordTree S').Adj w₁ w₂ ↔
        (bmwReducedWordTree S').Adj (hom k w₁) (hom k w₂)}
      mul_mem' := fun ha hb w₁ w₂ ↦ by simpa [map_mul] using (hb w₁ w₂).trans (ha _ _)
      one_mem' := fun _ _ ↦ by simp
      inv_mem' := fun {k} hk w₁ w₂ ↦ by
        have h1 w : hom k (hom k⁻¹ w) = w := by
          rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
        simpa [h1] using (hk (hom k⁻¹ w₁) (hom k⁻¹ w₂)).symm }
    hgen g w₁ w₂).mp hadj
private lemma bmwConsPerm_adj_iff {S : Type*} {S' : Set S} (u : BMWSignedLetter S')
    (w₁ w₂ : BMWReducedWord S') :
    (bmwReducedWordTree S').Adj w₁ w₂ ↔
      (bmwReducedWordTree S').Adj (bmwConsPerm u w₁) (bmwConsPerm u w₂) := by
  simp only [bmwConsPerm, Equiv.coe_fn_mk, bmwReducedWordTree_adj]
  exact ⟨fun ⟨c, h⟩ ↦ ⟨c, h ▸ BMWReducedWord.consRed_snocRed u w₁ c⟩, fun ⟨c, hc⟩ ↦
    ⟨c, by simpa [BMWReducedWord.consRed_snocRed, BMWReducedWord.consRed_inv_consRed]
      using congrArg (BMWReducedWord.consRed u.inv) hc⟩⟩
private lemma bmwPushPerm_adj_iff {S₁ S₂ : Type*} {S₁' : Set S₁} {S₂' : Set S₂}
    (d : BMWSwapData S₁' S₂') (v : BMWSignedLetter S₂') (w₁ w₂ : BMWReducedWord S₁') :
    (bmwReducedWordTree S₁').Adj w₁ w₂ ↔
      (bmwReducedWordTree S₁').Adj (d.pushPerm v w₁) (d.pushPerm v w₂) := by
  have hstep (v' : BMWSignedLetter S₂') (w : BMWReducedWord S₁') (c : BMWSignedLetter S₁') :
      d.push v' (w.snocRed c) = (d.push v' w).snocRed (d.s₁ (d.tail v' w.toList) c) :=
    BMWReducedWord.ext (by
      change d.pushList v' (w.snocRed c).toList = ((d.push v' w).snocRed _).toList
      rw [BMWReducedWord.toList_snocRed, BMWReducedWord.toList_snocRed]
      exact d.pushList_snocRedList v' w.toList c)
  simp only [BMWSwapData.pushPerm, Equiv.coe_fn_mk, bmwReducedWordTree_adj]
  refine ⟨fun ⟨c, h⟩ ↦ ⟨d.s₁ (d.tail v w₁.toList) c, h ▸ hstep v w₁ c⟩,
    fun ⟨c, hc⟩ ↦ ⟨d.s₁ (d.tail v.inv (d.push v w₁).toList) c, ?_⟩⟩
  have h1 := congrArg (d.push v.inv) hc; rwa [d.push_inv_left, hstep, d.push_inv_left] at h1
private lemma bmwActAHom_preserves_adj (hR : IsBMWPresentation R) (g : PresentedGroup R)
    {w₁ w₂} (hadj : (bmwReducedWordTree (bmwOrderTwoGensA R)).Adj w₁ w₂) :
    (bmwReducedWordTree (bmwOrderTwoGensA R)).Adj (bmwActAHom hR g w₁) (bmwActAHom hR g w₂) :=
  bmwPerm_preserves_adj_of_gen (bmwActAHom hR) (fun t w₁ w₂ ↦ by
    rw [bmwActAHom, PresentedGroup.toGroup.of]
    cases t with
    | inl _ => exact bmwConsPerm_adj_iff _ w₁ w₂
    | inr _ => exact bmwPushPerm_adj_iff _ _ w₁ w₂) g hadj
private lemma bmwActXHom_preserves_adj (hR : IsBMWPresentation R) (g : PresentedGroup R)
    {w₁ w₂} (hadj : (bmwReducedWordTree (bmwOrderTwoGensX R)).Adj w₁ w₂) :
    (bmwReducedWordTree (bmwOrderTwoGensX R)).Adj (bmwActXHom hR g w₁) (bmwActXHom hR g w₂) :=
  bmwPerm_preserves_adj_of_gen (bmwActXHom hR) (fun t w₁ w₂ ↦ by
    rw [bmwActXHom, PresentedGroup.toGroup.of]
    cases t with
    | inl _ => exact bmwPushPerm_adj_iff _ _ w₁ w₂
    | inr _ => exact bmwConsPerm_adj_iff _ w₁ w₂) g hadj
private def bmwEvalA (u : BMWSignedLetter (bmwOrderTwoGensA R)) : PresentedGroup R :=
  PresentedGroup.mk R (bmwSignedGenA u.gen u.sign)
private def bmwEvalX (v : BMWSignedLetter (bmwOrderTwoGensX R)) : PresentedGroup R :=
  PresentedGroup.mk R (bmwSignedGenX v.gen v.sign)
private lemma bmwEvalA_inv (u : BMWSignedLetter (bmwOrderTwoGensA R)) :
    bmwEvalA u.inv = (bmwEvalA u)⁻¹ := by
  by_cases hu : u.gen ∈ bmwOrderTwoGensA R
  · rw [BMWSignedLetter.inv_of_mem hu]; exact eq_inv_of_mul_eq_one_left (by
      simpa [bmwEvalA, u.sign_of_mem hu, bmwSignedGenA_true, sq, map_pow] using
        PresentedGroup.one_of_mem hu)
  · cases hs : u.sign <;> simp [bmwEvalA, BMWSignedLetter.inv_sign_of_notMem hu, hs]
private lemma bmwEvalX_inv (v : BMWSignedLetter (bmwOrderTwoGensX R)) :
    bmwEvalX v.inv = (bmwEvalX v)⁻¹ := by
  by_cases hv : v.gen ∈ bmwOrderTwoGensX R
  · rw [BMWSignedLetter.inv_of_mem hv]; exact eq_inv_of_mul_eq_one_left (by
      simpa [bmwEvalX, v.sign_of_mem hv, bmwSignedGenX_true, sq, map_pow] using
        PresentedGroup.one_of_mem hv)
  · cases hs : v.sign <;> simp [bmwEvalX, BMWSignedLetter.inv_sign_of_notMem hv, hs]
private lemma bmwEvalX_mul_bmwEvalA (hR : IsBMWPresentation R)
    (v : BMWSignedLetter (bmwOrderTwoGensX R)) (u : BMWSignedLetter (bmwOrderTwoGensA R)) :
    bmwEvalX v * bmwEvalA u =
      bmwEvalA ((bmwSwapDataA hR).s₁ v u) * bmwEvalX ((bmwSwapDataA hR).s₂ v u) := by
  set u' := (bmwCorner hR u.inv v.inv).1; set v' := (bmwCorner hR u.inv v.inv).2
  have hmk : ∀ a a' x x', bmwSquareWord a a' x x' ∈ R →
      bmwEvalA a * bmwEvalX x * bmwEvalA a' * bmwEvalX x' = 1 := fun _ _ _ _ h ↦ by
    simpa [bmwEvalA, bmwEvalX, bmwSquareWord_def, bmwSquareRel_def, map_mul] using
      PresentedGroup.one_of_mem h
  have hrel0 : bmwEvalA u.inv * bmwEvalX v.inv * bmwEvalA u' * bmwEvalX v' = 1 := by
    apply bmw_square_eq_one_of_four
    rcases bmwCorner_spec hR u.inv v.inv with h | h | h | h
    · exact Or.inl (hmk _ _ _ _ h)
    · exact Or.inr (Or.inl (hmk _ _ _ _ h))
    · exact Or.inr (Or.inr (Or.inl (by simpa [bmwEvalA_inv, bmwEvalX_inv] using hmk _ _ _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [bmwEvalA_inv, bmwEvalX_inv] using hmk _ _ _ _ h)))
  rw [bmwEvalA_inv, bmwEvalX_inv] at hrel0
  calc bmwEvalX v * bmwEvalA u
      = bmwEvalX v * bmwEvalA u * ((bmwEvalA u)⁻¹ * (bmwEvalX v)⁻¹ * bmwEvalA u' * bmwEvalX v') :=
        by rw [hrel0, mul_one]
    _ = bmwEvalA u' * bmwEvalX v' := by group
private lemma bmwEval_mul_word {S G : Type*} [Group G] {S' : Set S} (ev : BMWSignedLetter S' → G)
    (hinv : ∀ u, ev u.inv = (ev u)⁻¹) (u : BMWSignedLetter S') (w : BMWReducedWord S') :
    ev u * (w.toList.map ev).prod = ((BMWReducedWord.consRed u w).toList.map ev).prod := by
  classical
  rw [BMWReducedWord.toList_consRed]; cases w.toList with
  | nil => simp [BMWReducedWord.consRedList]
  | cons a rest =>
    change ev u * (ev a * (rest.map ev).prod) =
      ((if a = u.inv then rest else u :: a :: rest).map ev).prod
    split_ifs with h
    · subst h; rw [hinv, ← mul_assoc, mul_inv_cancel, one_mul]
    · rfl
private lemma bmwEvalX_mul_wordAList (hR : IsBMWPresentation R) :
    ∀ (v : BMWSignedLetter (bmwOrderTwoGensX R)) (l : List (BMWSignedLetter (bmwOrderTwoGensA R))),
      bmwEvalX v * (l.map bmwEvalA).prod =
        (((bmwSwapDataA hR).pushList v l).map bmwEvalA).prod *
          bmwEvalX ((bmwSwapDataA hR).tail v l)
  | v, [] => by simp [BMWSwapData.pushList, BMWSwapData.tail]
  | v, u :: rest => by
    simp only [List.map_cons, List.prod_cons, BMWSwapData.pushList, BMWSwapData.tail]
    rw [← mul_assoc, bmwEvalX_mul_bmwEvalA hR v u, mul_assoc,
      bmwEvalX_mul_wordAList hR ((bmwSwapDataA hR).s₂ v u) rest, mul_assoc]
private lemma bmwNormalForm (hR : IsBMWPresentation R) (g : PresentedGroup R) :
    ∃ (wA : BMWReducedWord (bmwOrderTwoGensA R)) (wX : BMWReducedWord (bmwOrderTwoGensX R)),
      g = (wA.toList.map bmwEvalA).prod * (wX.toList.map bmwEvalX).prod := by
  let S : Set (PresentedGroup R) :=
    {k | ∃ (wA : BMWReducedWord (bmwOrderTwoGensA R)) (wX : BMWReducedWord (bmwOrderTwoGensX R)),
      k = (wA.toList.map bmwEvalA).prod * (wX.toList.map bmwEvalX).prod}
  have h1 : (1 : PresentedGroup R) ∈ S := ⟨BMWReducedWord.nil, BMWReducedWord.nil, by simp⟩
  have hA : ∀ (u : BMWSignedLetter (bmwOrderTwoGensA R)) {k}, k ∈ S → bmwEvalA u * k ∈ S :=
    fun u _ ⟨wA, wX, h⟩ ↦ ⟨BMWReducedWord.consRed u wA, wX,
      by rw [h, ← mul_assoc, bmwEval_mul_word _ bmwEvalA_inv]⟩
  have hX : ∀ (v : BMWSignedLetter (bmwOrderTwoGensX R)) {k}, k ∈ S → bmwEvalX v * k ∈ S :=
    fun v _ ⟨wA, wX, h⟩ ↦ ⟨(bmwSwapDataA hR).push v wA,
      BMWReducedWord.consRed ((bmwSwapDataA hR).tail v wA.toList) wX, by
        rw [h, ← mul_assoc, bmwEvalX_mul_wordAList hR v wA.toList, mul_assoc,
          bmwEval_mul_word _ bmwEvalX_inv]; rfl⟩
  have hmul : ∀ z : FreeGroup (A ⊕ X), ∀ {k : PresentedGroup R},
      k ∈ S → PresentedGroup.mk R z * k ∈ S := fun z ↦
    FreeGroup.induction_on (motive := fun z ↦ ∀ {k : PresentedGroup R},
        k ∈ S → PresentedGroup.mk R z * k ∈ S) z
      (fun hk ↦ by simpa using hk)
      (fun t _ hk ↦ by
        cases t with | inl a => exact hA (.mkPos a) hk | inr x => exact hX (.mkPos x) hk)
      (fun t _ _ hk ↦ by cases t with
        | inl a =>
          rw [show PresentedGroup.mk R (FreeGroup.of (Sum.inl a))⁻¹ =
            bmwEvalA (BMWSignedLetter.mkPos a).inv by rw [map_inv, bmwEvalA_inv]; rfl]
          exact hA _ hk
        | inr x =>
          rw [show PresentedGroup.mk R (FreeGroup.of (Sum.inr x))⁻¹ =
            bmwEvalX (BMWSignedLetter.mkPos x).inv by rw [map_inv, bmwEvalX_inv]; rfl]
          exact hX _ hk)
      (fun _ _ ha hb _ hk ↦ by rw [map_mul, mul_assoc]; exact ha (hb hk))
  exact PresentedGroup.induction_on (C := (· ∈ S)) g fun z ↦ by simpa using hmul z h1
private lemma bmwAct_evalWord_nil {S G : Type*} [Group G] {S' : Set S}
    (hom : G →* Equiv.Perm (BMWReducedWord S')) (ev : BMWSignedLetter S' → G)
    (hev : ∀ u w, hom (ev u) w = BMWReducedWord.consRed u w) :
    ∀ (l : List (BMWSignedLetter S')) (hl : l.IsChain (fun a b ↦ b ≠ a.inv)),
      hom (l.map ev).prod BMWReducedWord.nil = ⟨l, hl⟩
  | [], _ => BMWReducedWord.ext (by simp)
  | [u], _ => BMWReducedWord.ext (by simp [hev])
  | u :: a :: rest, hl => by
    rw [List.isChain_cons_cons] at hl
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply,
      bmwAct_evalWord_nil hom ev hev (a :: rest) hl.2, hev]
    apply BMWReducedWord.ext; rw [BMWReducedWord.toList_consRed]; classical
    change (if a = u.inv then rest else u :: a :: rest) = u :: a :: rest; simp [hl.1]
private lemma bmwActAHom_evalA (hR : IsBMWPresentation R) (u w) :
    bmwActAHom hR (bmwEvalA u) w = BMWReducedWord.consRed u w :=
  DFunLike.congr_fun (liftSignedA (bmwActAGen hR) bmwConsPerm (fun _ ↦ rfl) bmwConsPerm_inv u) w
private lemma bmwActAHom_evalX (hR : IsBMWPresentation R) (v w) :
    bmwActAHom hR (bmwEvalX v) w = (bmwSwapDataA hR).push v w :=
  DFunLike.congr_fun (liftSignedX (bmwActAGen hR) (bmwSwapDataA hR).pushPerm (fun _ ↦ rfl)
    (bmwSwapDataA hR).pushPerm_inv v) w
private lemma bmwActXHom_evalA (hR : IsBMWPresentation R) (u w) :
    bmwActXHom hR (bmwEvalA u) w = (bmwSwapDataX hR).push u w :=
  DFunLike.congr_fun (liftSignedA (bmwActXGen hR) (bmwSwapDataX hR).pushPerm (fun _ ↦ rfl)
    (bmwSwapDataX hR).pushPerm_inv u) w
private lemma bmwActXHom_evalX (hR : IsBMWPresentation R) (v w) :
    bmwActXHom hR (bmwEvalX v) w = BMWReducedWord.consRed v w :=
  DFunLike.congr_fun (liftSignedX (bmwActXGen hR) bmwConsPerm (fun _ ↦ rfl) bmwConsPerm_inv v) w
private lemma bmwActAHom_evalWordX_nil (hR : IsBMWPresentation R) :
    ∀ (l : List (BMWSignedLetter (bmwOrderTwoGensX R))),
      bmwActAHom hR (l.map bmwEvalX).prod BMWReducedWord.nil = BMWReducedWord.nil
  | [] => by simp
  | v :: rest => by
    rw [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply,
      bmwActAHom_evalWordX_nil hR rest, bmwActAHom_evalX]; rfl
private noncomputable def bmwOrbitEquiv (hR : IsBMWPresentation R) :
    PresentedGroup R ≃
      BMWReducedWord (bmwOrderTwoGensA R) × BMWReducedWord (bmwOrderTwoGensX R) :=
  Equiv.ofBijective
    (fun g ↦ (bmwActAHom hR g BMWReducedWord.nil, bmwActXHom hR g BMWReducedWord.nil))
    ⟨fun g h hgh ↦ by
      have h1A : bmwActAHom hR (h⁻¹ * g) .nil = .nil := by simp [map_mul, (Prod.mk.inj hgh).1]
      have h1X : bmwActXHom hR (h⁻¹ * g) .nil = .nil := by simp [map_mul, (Prod.mk.inj hgh).2]
      obtain ⟨wA, wX, hnf⟩ := bmwNormalForm hR (h⁻¹ * g)
      have hwA : wA = .nil := by
        rwa [hnf, map_mul, Equiv.Perm.mul_apply, bmwActAHom_evalWordX_nil hR wX.toList,
          bmwAct_evalWord_nil (bmwActAHom hR) bmwEvalA (bmwActAHom_evalA hR)] at h1A
      have hwX : wX = .nil := by
        rwa [hnf, hwA, BMWReducedWord.toList_nil, List.map_nil, List.prod_nil, one_mul,
          bmwAct_evalWord_nil (bmwActXHom hR) bmwEvalX (bmwActXHom_evalX hR)] at h1X
      exact (inv_mul_eq_one.mp (by rw [hnf, hwA, hwX]; simp)).symm,
     fun ⟨wA, wX⟩ ↦ by
      let wX' := (bmwActXHom hR (wA.toList.map bmwEvalA).prod)⁻¹ wX
      refine ⟨(wA.toList.map bmwEvalA).prod * (wX'.toList.map bmwEvalX).prod, Prod.ext ?_ ?_⟩
      · dsimp only; rw [map_mul, Equiv.Perm.mul_apply, bmwActAHom_evalWordX_nil hR wX'.toList,
          bmwAct_evalWord_nil (bmwActAHom hR) bmwEvalA (bmwActAHom_evalA hR)]
      · dsimp only; rw [map_mul, Equiv.Perm.mul_apply,
          bmwAct_evalWord_nil (bmwActXHom hR) bmwEvalX (bmwActXHom_evalX hR)]
        exact Equiv.apply_symm_apply _ wX⟩
private lemma bmwOrbitEquiv_mul (hR : IsBMWPresentation R) (g h : PresentedGroup R) :
    bmwOrbitEquiv hR (g * h) =
      (bmwActAHom hR g (bmwOrbitEquiv hR h).1, bmwActXHom hR g (bmwOrbitEquiv hR h).2) :=
  Prod.ext (by change bmwActAHom hR (g * h) _ = bmwActAHom hR g (bmwActAHom hR h _); simp)
    (by change bmwActXHom hR (g * h) _ = bmwActXHom hR g (bmwActXHom hR h _); simp)
private lemma bmw_mem_gen_or_inv_iff (k : PresentedGroup R) :
    (k ∈ Set.range (PresentedGroup.of (rels := R)) ∨
      k⁻¹ ∈ Set.range (PresentedGroup.of (rels := R))) ↔
    (∃ u : BMWSignedLetter (bmwOrderTwoGensA R), k = bmwEvalA u) ∨
    (∃ v : BMWSignedLetter (bmwOrderTwoGensX R), k = bmwEvalX v) :=
  ⟨by rintro (⟨a | x, ht⟩ | ⟨a | x, ht⟩)
      · exact Or.inl ⟨.mkPos a, ht.symm⟩
      · exact Or.inr ⟨.mkPos x, ht.symm⟩
      · exact Or.inl ⟨(BMWSignedLetter.mkPos a).inv, by
          rw [bmwEvalA_inv]; exact inv_eq_iff_eq_inv.mp ht.symm⟩
      · exact Or.inr ⟨(BMWSignedLetter.mkPos x).inv, by
          rw [bmwEvalX_inv]; exact inv_eq_iff_eq_inv.mp ht.symm⟩,
   by rintro (⟨u, rfl⟩ | ⟨v, rfl⟩)
      · cases hs : u.sign
        · exact Or.inr ⟨.inl u.gen, by rw [bmwEvalA, hs, bmwSignedGenA_false]; simp; rfl⟩
        · exact Or.inl ⟨.inl u.gen, by rw [bmwEvalA, hs, bmwSignedGenA_true]; rfl⟩
      · cases hs : v.sign
        · exact Or.inr ⟨.inr v.gen, by rw [bmwEvalX, hs, bmwSignedGenX_false]; simp; rfl⟩
        · exact Or.inl ⟨.inr v.gen, by rw [bmwEvalX, hs, bmwSignedGenX_true]; rfl⟩⟩
private noncomputable def bmwCayleyIsoRaw (hR : IsBMWPresentation R) :
    SimpleGraph.mulCayley (Set.range (PresentedGroup.of (rels := R))) ≃g
      (bmwReducedWordTree (bmwOrderTwoGensA R)).boxProd
        (bmwReducedWordTree (bmwOrderTwoGensX R)) where
  toEquiv := bmwOrbitEquiv hR
  map_rel_iff' := fun {g h} ↦ by
    have h1_eq : bmwOrbitEquiv hR 1 = (.nil, .nil) :=
      Prod.ext (by change bmwActAHom hR 1 _ = _; simp) (by change bmwActXHom hR 1 _ = _; simp)
    have heq_cay : (SimpleGraph.mulCayley (Set.range (PresentedGroup.of (rels := R)))).Adj g h ↔
        (SimpleGraph.mulCayley (Set.range (PresentedGroup.of (rels := R)))).Adj 1 (g⁻¹ * h) := by
      simpa using @SimpleGraph.mulCayley_adj_mul_iff_right (PresentedGroup R) _ _
        (Set.range (PresentedGroup.of (rels := R))) 1 (g⁻¹ * h) g
    have heq_box : ((bmwReducedWordTree _).boxProd (bmwReducedWordTree _)).Adj
          (bmwOrbitEquiv hR g) (bmwOrbitEquiv hR h) ↔
        ((bmwReducedWordTree _).boxProd (bmwReducedWordTree _)).Adj
          (.nil, .nil) (bmwOrbitEquiv hR (g⁻¹ * h)) := by
      have hh1 : bmwOrbitEquiv hR h = (bmwActAHom hR g (bmwOrbitEquiv hR (g⁻¹ * h)).1,
          bmwActXHom hR g (bmwOrbitEquiv hR (g⁻¹ * h)).2) := by
        rw [← bmwOrbitEquiv_mul, mul_inv_cancel_left]
      rw [show bmwOrbitEquiv hR g = (bmwActAHom hR g .nil, bmwActXHom hR g .nil) from rfl, hh1,
        SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj]
      exact ⟨fun h' ↦ h'.imp
        (fun ⟨h1, h2⟩ ↦ ⟨by simpa [← Equiv.Perm.mul_apply, ← map_mul] using
          bmwActAHom_preserves_adj hR g⁻¹ h1, (bmwActXHom hR g).injective h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by simpa [← Equiv.Perm.mul_apply, ← map_mul] using
          bmwActXHom_preserves_adj hR g⁻¹ h1, (bmwActAHom hR g).injective h2⟩),
        fun h' ↦ h'.imp
        (fun ⟨h1, h2⟩ ↦ ⟨bmwActAHom_preserves_adj hR g h1, congrArg (bmwActXHom hR g) h2⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨bmwActXHom_preserves_adj hR g h1, congrArg (bmwActAHom hR g) h2⟩)⟩
    rw [heq_cay, heq_box]; set k := g⁻¹ * h
    rw [SimpleGraph.mulCayley_adj, SimpleGraph.boxProd_adj]
    simp only [inv_one, one_mul, mul_one, bmw_mem_gen_or_inv_iff]
    have hA_eq u : bmwOrbitEquiv hR (bmwEvalA u) = (BMWReducedWord.nil.snocRed u, .nil) :=
      Prod.ext (by change bmwActAHom hR (bmwEvalA u) _ = _; rw [bmwActAHom_evalA]
                   exact BMWReducedWord.ext (by simp))
        (by change bmwActXHom hR (bmwEvalA u) _ = _; rw [bmwActXHom_evalA]; rfl)
    have hX_eq v : bmwOrbitEquiv hR (bmwEvalX v) = (.nil, BMWReducedWord.nil.snocRed v) :=
      Prod.ext (by change bmwActAHom hR (bmwEvalX v) _ = _; rw [bmwActAHom_evalX]; rfl)
        (by change bmwActXHom hR (bmwEvalX v) _ = _; rw [bmwActXHom_evalX]
            exact BMWReducedWord.ext (by simp))
    refine ⟨?_, fun ⟨_, h⟩ ↦ h.imp (fun ⟨u, hk⟩ ↦ by rw [hk, hA_eq]; exact ⟨⟨u, rfl⟩, rfl⟩)
      (fun ⟨v, hk⟩ ↦ by rw [hk, hX_eq]; exact ⟨⟨v, rfl⟩, rfl⟩)⟩
    rintro (⟨⟨u, hu⟩, hX⟩ | ⟨⟨v, hv⟩, hA⟩)
    · have hku : k = bmwEvalA u :=
        (bmwOrbitEquiv hR).injective (by rw [hA_eq]; exact Prod.ext hu hX.symm)
      exact ⟨fun hk1 ↦ by
        have := congrArg (fun p ↦ p.1.toList.length) (h1_eq.symm.trans (by rw [hk1, hku, hA_eq]))
        simp at this, Or.inl ⟨u, hku⟩⟩
    · have hkv : k = bmwEvalX v :=
        (bmwOrbitEquiv hR).injective (by rw [hX_eq]; exact Prod.ext hA.symm hv)
      exact ⟨fun hk1 ↦ by
        have := congrArg (fun p ↦ p.2.toList.length) (h1_eq.symm.trans (by rw [hk1, hkv, hX_eq]))
        simp at this, Or.inr ⟨v, hkv⟩⟩
end PresentedBMW

private lemma exists_small_equiv_bmwReducedWord {S : Type*} (S' : Set S) [Finite S] :
    ∃ (V : Type), Nonempty (V ≃ BMWReducedWord S') := by
  obtain ⟨n, ⟨eL⟩⟩ := Finite.exists_equiv_fin (BMWSignedLetter S')
  exact ⟨{l : List (Fin n) // (l.map eL.symm).IsChain (fun a b ↦ b ≠ a.inv)}, ⟨⟨
    fun w ↦ ⟨w.1.map eL.symm, w.2⟩,
    fun w ↦ ⟨w.toList.map eL, by simpa using w.isChain⟩,
    fun _ ↦ Subtype.ext (by simp), fun _ ↦ BMWReducedWord.ext (by simp)⟩⟩⟩
private def comapNeighborEquiv {W₁ W₂ : Type*} {G : SimpleGraph W₂} (e : W₁ ≃ W₂) (v : W₁) :
    (G.comap e).neighborSet v ≃ G.neighborSet (e v) :=
  ⟨fun w ↦ ⟨e w.1, w.2⟩,
   fun w ↦ ⟨e.symm w.1, show G.Adj (e v) (e (e.symm w.1)) by rw [e.apply_symm_apply]; exact w.2⟩,
   fun _ ↦ Subtype.ext (e.symm_apply_apply _), fun _ ↦ Subtype.ext (e.apply_symm_apply _)⟩

/-- **Caprace (2019), Prop. 4.2 (converse)**: If `R` is a BMW presentation on finite alphabets
`A` and `X`, then the Cayley graph of `PresentedGroup R` with respect to `A ⊕ X` is
`PresentedGroup R`-equivariantly isomorphic to `T₁ □ T₂` for locally finite trees of regular
degrees `2 * |A \ A'| + |A'|` and `2 * |X \ X'| + |X'|`. -/
theorem IsBMWPresentation.cayleyGraph_iso_boxProd {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsBMWPresentation R) :
    ∃ (V₁ V₂ : Type) (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
      (_ : T₁.LocallyFinite) (_ : T₂.LocallyFinite)
      (act₁ : MulAction (PresentedGroup R) V₁) (act₂ : MulAction (PresentedGroup R) V₂)
      (φ : SimpleGraph.mulCayley (Set.range (PresentedGroup.of (rels := R))) ≃g T₁.boxProd T₂),
      T₁.IsTree ∧ T₂.IsTree ∧
      (∀ v : V₁, Nat.card (T₁.neighborSet v) =
        2 * Nat.card {a : A // a ∉ bmwOrderTwoGensA R} + Nat.card (bmwOrderTwoGensA R)) ∧
      (∀ v : V₂, Nat.card (T₂.neighborSet v) =
        2 * Nat.card {x : X // x ∉ bmwOrderTwoGensX R} + Nat.card (bmwOrderTwoGensX R)) ∧
      (∀ (g : PresentedGroup R) {u v : V₁},
        T₁.Adj u v → T₁.Adj (act₁.smul g u) (act₁.smul g v)) ∧
      (∀ (g : PresentedGroup R) {u v : V₂},
        T₂.Adj u v → T₂.Adj (act₂.smul g u) (act₂.smul g v)) ∧
      (∀ g : PresentedGroup R,
        (∃ p : V₁ × V₂, (act₁.smul g p.1, act₂.smul g p.2) = p) → g = 1) ∧
      (∀ p q : V₁ × V₂, ∃ g : PresentedGroup R, (act₁.smul g p.1, act₂.smul g p.2) = q) ∧
      (∀ g h : PresentedGroup R, φ (g * h) = (act₁.smul g (φ h).1, act₂.smul g (φ h).2)) := by
  have : Finite A := hR.1; have : Finite X := hR.2.1
  obtain ⟨V₁, ⟨e₁⟩⟩ := exists_small_equiv_bmwReducedWord (bmwOrderTwoGensA R)
  obtain ⟨V₂, ⟨e₂⟩⟩ := exists_small_equiv_bmwReducedWord (bmwOrderTwoGensX R)
  let T₁ := (bmwReducedWordTree (bmwOrderTwoGensA R)).comap e₁
  let T₂ := (bmwReducedWordTree (bmwOrderTwoGensX R)).comap e₂
  let act₁ : MulAction (PresentedGroup R) V₁ :=
    MulAction.compHom V₁ ((Equiv.permCongrHom e₁.symm).toMonoidHom.comp (bmwActAHom hR))
  let act₂ : MulAction (PresentedGroup R) V₂ :=
    MulAction.compHom V₂ ((Equiv.permCongrHom e₂.symm).toMonoidHom.comp (bmwActXHom hR))
  let φ := (bmwCayleyIsoRaw hR).trans
    (⟨Equiv.prodCongr e₁.symm e₂.symm, fun {_ _} ↦ by simp [SimpleGraph.boxProd_adj, T₁, T₂]⟩ :
      (bmwReducedWordTree _).boxProd (bmwReducedWordTree _) ≃g T₁.boxProd T₂)
  have hphi g h : φ (g * h) = (act₁.smul g (φ h).1, act₂.smul g (φ h).2) := Prod.ext
    (by change e₁.symm (bmwOrbitEquiv hR (g * h)).1 =
          e₁.symm (bmwActAHom hR g (e₁ (e₁.symm (bmwOrbitEquiv hR h).1)))
        rw [bmwOrbitEquiv_mul, e₁.apply_symm_apply])
    (by change e₂.symm (bmwOrbitEquiv hR (g * h)).2 =
          e₂.symm (bmwActXHom hR g (e₂ (e₂.symm (bmwOrbitEquiv hR h).2)))
        rw [bmwOrbitEquiv_mul, e₂.apply_symm_apply])
  refine ⟨V₁, V₂, T₁, T₂,
    fun v ↦ @Fintype.ofEquiv _ _ (locallyFiniteBMWReducedWordTree _ (e₁ v))
      (comapNeighborEquiv e₁ v).symm,
    fun v ↦ @Fintype.ofEquiv _ _ (locallyFiniteBMWReducedWordTree _ (e₂ v))
      (comapNeighborEquiv e₂ v).symm,
    act₁, act₂, φ, SimpleGraph.Iso.isTree_iff ⟨e₁, Iff.rfl⟩ |>.mpr (isTree_bmwReducedWordTree _),
    SimpleGraph.Iso.isTree_iff ⟨e₂, Iff.rfl⟩ |>.mpr (isTree_bmwReducedWordTree _),
    fun v ↦ by rw [Nat.card_congr (comapNeighborEquiv e₁ v), card_neighborSet_bmwReducedWordTree],
    fun v ↦ by rw [Nat.card_congr (comapNeighborEquiv e₂ v), card_neighborSet_bmwReducedWordTree],
    fun g _ _ huv ↦ by
      change (bmwReducedWordTree _).Adj (e₁ (e₁.symm _)) (e₁ (e₁.symm _))
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply]; exact bmwActAHom_preserves_adj hR g huv,
    fun g _ _ huv ↦ by
      change (bmwReducedWordTree _).Adj (e₂ (e₂.symm _)) (e₂ (e₂.symm _))
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply]; exact bmwActXHom_preserves_adj hR g huv,
    fun g ⟨p, hp⟩ ↦ mul_right_cancel ((φ.injective (by
      rw [hphi, φ.apply_symm_apply]; exact hp)).trans (one_mul _).symm),
    fun p q ↦ ⟨φ.symm q * (φ.symm p)⁻¹, by
      have h1 := hphi (φ.symm q * (φ.symm p)⁻¹) (φ.symm p)
      rw [inv_mul_cancel_right, φ.apply_symm_apply, φ.apply_symm_apply] at h1; exact h1.symm⟩,
    hphi⟩

/-- Every group admitting a BMW presentation is a BMW group. -/
theorem IsBMWPresentation.isBMWGroup {A X : Type*}
    {R : Set (FreeGroup (A ⊕ X))} (hR : IsBMWPresentation R) :
    IsBMWGroup (PresentedGroup R) := by
  obtain ⟨V₁, V₂, T₁, T₂, hLF₁, hLF₂, act₁, act₂, _, hT₁, hT₂, _, _,
    hAdj₁, hAdj₂, hFree, hTrans, _⟩ := hR.cayleyGraph_iso_boxProd
  exact ⟨V₁, V₂, T₁, T₂, hLF₁, hLF₂, act₁, act₂, hT₁, hT₂, hAdj₁, hAdj₂, hFree, hTrans⟩

end DirectionTwo

/-! ### 4. From a BMW Group to a BMW Presentation -/

section DirectionOne

private lemma bmw_orbit_inj {G V₁ V₂ : Type*} [Group G] (act₁ : MulAction G V₁)
    (act₂ : MulAction G V₂) (v₁ : V₁) (v₂ : V₂)
    (hFree : ∀ g : G, (∃ p : V₁ × V₂, (act₁.smul g p.1, act₂.smul g p.2) = p) → g = 1) :
    Function.Injective (fun g : G ↦ (act₁.smul g v₁, act₂.smul g v₂)) := fun g h hgh ↦
  inv_mul_eq_one.mp (hFree _ ⟨(v₁, v₂), Prod.ext
    (by change act₁.smul (g⁻¹ * h) v₁ = v₁
        rw [act_mul_smul, ← (Prod.mk.inj hgh).1, ← act_mul_smul, inv_mul_cancel, act_one_smul])
    (by change act₂.smul (g⁻¹ * h) v₂ = v₂
        rw [act_mul_smul, ← (Prod.mk.inj hgh).2, ← act_mul_smul, inv_mul_cancel, act_one_smul])⟩)
private lemma sq_ne_bmwSquareWord {A X : Type*} {RA : Set A} {RX : Set X}
    (t : A ⊕ X) (u u' : BMWSignedLetter RA) (v v' : BMWSignedLetter RX) :
    (FreeGroup.of t) ^ 2 ≠ bmwSquareWord u u' v v' := fun h ↦ by
  classical
  let _ : DecidableEq (A ⊕ X) := @instDecidableEqSum A X (Classical.decEq A) (Classical.decEq X)
  have hA (b : A) (s : Bool) : (bmwSignedGenA (X := X) b s).toWord = [(.inl b, s)] := by
    cases s <;> rfl
  have hX (y : X) (s : Bool) : (bmwSignedGenX (A := A) y s).toWord = [(.inr y, s)] := by
    cases s <;> rfl
  have hlen := congrArg (fun w : FreeGroup (A ⊕ X) ↦ w.toWord.length) h
  rw [FreeGroup.toWord_of_pow, bmwSquareWord_def, bmwSquareRel_def, FreeGroup.toWord_mul,
    FreeGroup.toWord_mul, FreeGroup.toWord_mul, hA, hX, hA, hX] at hlen; simp at hlen
private lemma of_sq_inj {S : Type*} {s t : S}
    (h : (FreeGroup.of s) ^ 2 = (FreeGroup.of t) ^ 2) : s = t := by
  classical
  have hw := congrArg FreeGroup.toWord h
  rw [FreeGroup.toWord_of_pow, FreeGroup.toWord_of_pow] at hw
  simpa using congrArg List.head? hw
private def castLetter {S : Type*} {S₁ S₂ : Set S} (h : S₁ = S₂) :
    BMWSignedLetter S₁ ≃ BMWSignedLetter S₂ :=
  ⟨fun u ↦ ⟨u.gen, u.sign, fun hu ↦ u.sign_of_mem (h ▸ hu)⟩,
   fun u ↦ ⟨u.gen, u.sign, fun hu ↦ u.sign_of_mem (h.symm ▸ hu)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
private lemma castLetter_inv {S : Type*} {S₁ S₂ : Set S} (h : S₁ = S₂)
    (u : BMWSignedLetter S₁) : (castLetter h u).inv = castLetter h u.inv := by subst h; rfl
private lemma bmw_quotient_alphabet {G : Type*} [Group G]
    {N : Type} [Finite N] {S : Set G} (e : N ≃ S) (hinv : ∀ g ∈ S, g⁻¹ ∈ S) :
    ∃ (A : Type) (_ : Finite A) (A' : Set A) (eval : BMWSignedLetter A' → G),
      (∀ u, eval u ∈ S) ∧ (∀ u, eval u.inv = (eval u)⁻¹) ∧ Function.Injective eval ∧
      (∀ g ∈ S, ∃ u, eval u = g) ∧
      (∀ a : A, a ∈ A' ↔ (eval (BMWSignedLetter.mkPos a)) ^ 2 = 1) := by
  let ι : N → N := fun w ↦ e.symm ⟨(e w : G)⁻¹, hinv _ (e w).2⟩
  have hι_eval w : (e (ι w) : G) = (e w : G)⁻¹ := by simp [ι]
  have hι_inv w : ι (ι w) = w := e.injective (Subtype.ext (by simp [hι_eval]))
  let setoid : Setoid N := ⟨fun w₁ w₂ ↦ w₁ = w₂ ∨ w₁ = ι w₂, ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (h ▸ (hι_inv _).symm)),
    fun h1 h2 ↦ by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (hι_inv _)]⟩⟩
  let A : Type := Quotient setoid; let A' : Set A := {a | ι (Quotient.out a) = Quotient.out a}
  let eval : BMWSignedLetter A' → G := fun u ↦
    if u.sign then (e (Quotient.out u.gen) : G) else (e (Quotient.out u.gen) : G)⁻¹
  refine ⟨A, Quotient.finite setoid, A', eval,
    fun u ↦ by dsimp only [eval]; split_ifs; exacts [(e _).2, hinv _ (e _).2],
    fun u ↦ by
      by_cases hu : u.gen ∈ A'
      · rw [BMWSignedLetter.inv_of_mem hu]
        simp only [eval, u.sign_of_mem hu, ↓reduceIte, ← hι_eval]
        exact congrArg (fun w ↦ (e w : G)) hu.symm
      · cases hs : u.sign <;>
          simp [eval, BMWSignedLetter.inv_gen, BMWSignedLetter.inv_sign_of_notMem hu, hs],
    fun u₁ u₂ h ↦ ?_, fun g hg ↦ ?_, fun a ↦ ?_⟩
  · have he : ∀ {x y}, (e x : G) = (e y : G) → x = y := fun h ↦ e.injective (Subtype.ext h)
    have hrel : setoid.r (Quotient.out u₁.gen) (Quotient.out u₂.gen) := by
      cases hs1 : u₁.sign <;> cases hs2 : u₂.sign <;>
        simp only [eval, hs1, hs2, Bool.false_eq_true, ↓reduceIte] at h
      exacts [Or.inl (he (inv_inj.mp h)), Or.inr (he (by rw [hι_eval, ← h, inv_inv])),
        Or.inr (he (by rw [hι_eval, h])), Or.inl (he h)]
    have hgen : u₁.gen = u₂.gen := by
      rw [← Quotient.out_eq u₁.gen, ← Quotient.out_eq u₂.gen]; exact Quotient.sound hrel
    apply BMWSignedLetter.ext hgen
    by_cases hu : u₁.gen ∈ A'
    · rw [u₁.sign_of_mem hu, u₂.sign_of_mem (hgen ▸ hu)]
    · cases hs1 : u₁.sign <;> cases hs2 : u₂.sign <;> try rfl
      · exfalso; simp only [eval, hs1, hs2, hgen, Bool.false_eq_true, ↓reduceIte] at h
        exact hu (hgen ▸ he (by rw [hι_eval]; exact h))
      · exfalso; simp only [eval, hs1, hs2, hgen, Bool.false_eq_true, ↓reduceIte] at h
        exact hu (hgen ▸ he (by rw [hι_eval]; exact h.symm))
  · let w := e.symm ⟨g, hg⟩; let a : A := Quotient.mk setoid w
    rcases Quotient.exact (Quotient.out_eq a) with h1 | h1
    · exact ⟨.mkPos a, by change (e (Quotient.out a) : G) = g; rw [h1]; simp [w]⟩
    · by_cases ha : a ∈ A'
      · exact ⟨.mkPos a, by
          change (e (Quotient.out a) : G) = g
          rw [show Quotient.out a = w by have := congrArg ι h1; rwa [ha, hι_inv] at this]; simp [w]⟩
      · exact ⟨.mkOfNotMem a ha false, by
          change (e (Quotient.out a) : G)⁻¹ = g; rw [h1, hι_eval, inv_inv]; simp [w]⟩
  · change ι (Quotient.out a) = Quotient.out a ↔ (e (Quotient.out a) : G) ^ 2 = 1
    rw [sq]
    exact ⟨fun h ↦ by
        have h1 : (e (Quotient.out a) : G)⁻¹ = (e (Quotient.out a) : G) := by rw [← hι_eval, h]
        conv_lhs => arg 1; rw [← h1]
        exact inv_mul_cancel _,
      fun h ↦ e.injective (Subtype.ext (by rw [hι_eval]; exact (eq_inv_of_mul_eq_one_left h).symm))⟩

section TreeWalk
variable {G V : Type*} [Group G] {T : SimpleGraph V} (act : MulAction G V)
  (hAdj : ∀ (g : G) {u v : V}, T.Adj u v → T.Adj (act.smul g u) (act.smul g v)) (v₀ : V)
include hAdj
private def bmwTreeWalkOfList {α : Type*} (eval : α → G)
    (heval : ∀ u, T.Adj v₀ (act.smul (eval u) v₀)) :
    ∀ (k : G) (l : List α), T.Walk (act.smul k v₀) (act.smul (k * (l.map eval).prod) v₀)
  | k, [] => (SimpleGraph.Walk.nil (G := T) (u := act.smul k v₀)).copy rfl (by simp)
  | k, u :: rest => SimpleGraph.Walk.cons (by rw [act_mul_smul]; exact hAdj k (heval u))
      ((bmwTreeWalkOfList eval heval (k * eval u) rest).copy rfl
        (by rw [List.map_cons, List.prod_cons, mul_assoc]))
private lemma bmwTreeWalkOfList_length {α : Type*} (eval : α → G)
    (heval : ∀ u, T.Adj v₀ (act.smul (eval u) v₀)) :
    ∀ (k : G) (l : List α), (bmwTreeWalkOfList act hAdj v₀ eval heval k l).length = l.length
  | _, [] => by simp [bmwTreeWalkOfList]
  | k, u :: rest => by
    simp [bmwTreeWalkOfList, bmwTreeWalkOfList_length eval heval (k * eval u) rest]
private lemma bmwTreeWalkOfList_edges_cons {α : Type*} (eval : α → G)
    (heval : ∀ u, T.Adj v₀ (act.smul (eval u) v₀)) (k : G) (u : α) (rest : List α) :
    (bmwTreeWalkOfList act hAdj v₀ eval heval k (u :: rest)).edges =
      s(act.smul k v₀, act.smul (k * eval u) v₀) ::
        (bmwTreeWalkOfList act hAdj v₀ eval heval (k * eval u) rest).edges := by
  conv_lhs => unfold bmwTreeWalkOfList
  rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy]
private lemma bmwTreeWalkOfList_edges_isChain {S : Type*} {S' : Set S}
    (eval : BMWSignedLetter S' → G) (heval : ∀ u, T.Adj v₀ (act.smul (eval u) v₀))
    (hnb : ∀ u₁ u₂, u₂ ≠ u₁.inv → act.smul (eval u₁ * eval u₂) v₀ ≠ v₀) :
    ∀ (k : G) (l : List (BMWSignedLetter S')), l.IsChain (fun a b ↦ b ≠ a.inv) →
      (bmwTreeWalkOfList act hAdj v₀ eval heval k l).edges.IsChain (· ≠ ·)
  | _, [], _ => by unfold bmwTreeWalkOfList; simp
  | k, [u], _ => by
    rw [bmwTreeWalkOfList_edges_cons, show (bmwTreeWalkOfList act hAdj v₀ eval heval
      (k * eval u) []).edges = [] by unfold bmwTreeWalkOfList; simp]
    exact List.IsChain.singleton _
  | k, u₁ :: u₂ :: rest, hl => by
    rw [List.isChain_cons_cons] at hl
    have ih := bmwTreeWalkOfList_edges_isChain eval heval hnb (k * eval u₁) (u₂ :: rest) hl.2
    rw [bmwTreeWalkOfList_edges_cons, bmwTreeWalkOfList_edges_cons]
    rw [bmwTreeWalkOfList_edges_cons] at ih
    refine List.IsChain.cons_cons (fun heq ↦ ?_) ih
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h2, _⟩
    · have := hAdj k (heval u₁); rw [← act_mul_smul] at this; exact this.ne h1
    · have hstep := congrArg (act.smul k⁻¹) h2
      rw [← act_mul_smul, inv_mul_cancel, act_one_smul, ← act_mul_smul, mul_assoc,
        inv_mul_cancel_left] at hstep
      exact hnb u₁ u₂ hl.1 hstep.symm
private lemma bmwTreeWalk_eq_nil_of_end_eq (hTree : T.IsTree) {S : Type*} {S' : Set S}
    (eval : BMWSignedLetter S' → G) (heval : ∀ u, T.Adj v₀ (act.smul (eval u) v₀))
    (hnb : ∀ u₁ u₂, u₂ ≠ u₁.inv → act.smul (eval u₁ * eval u₂) v₀ ≠ v₀)
    (l : List (BMWSignedLetter S')) (hl : l.IsChain (fun a b ↦ b ≠ a.inv))
    (hend : act.smul (l.map eval).prod v₀ = v₀) : l = [] := by
  let w' : T.Walk v₀ v₀ :=
    (bmwTreeWalkOfList act hAdj v₀ eval heval 1 l).copy (act_one_smul act v₀) (by simpa using hend)
  have hpath : w'.IsPath := (hTree.isAcyclic.isPath_iff_isChain w').mpr (by
    rw [SimpleGraph.Walk.edges_copy]
    exact bmwTreeWalkOfList_edges_isChain act hAdj v₀ eval heval hnb 1 l hl)
  have hlen := congrArg (fun p : T.Path v₀ v₀ ↦ p.1.length)
    ((hTree.isAcyclic.subsingleton_path v₀ v₀).elim ⟨w', hpath⟩ ⟨.nil, .nil⟩)
  rw [SimpleGraph.Walk.length_copy, bmwTreeWalkOfList_length] at hlen
  exact List.eq_nil_of_length_eq_zero hlen
end TreeWalk

private lemma bmw_walk_in_subgroup {G V₁ V₂ : Type*} [Group G] {T₁ : SimpleGraph V₁}
    (act₁ : MulAction G V₁) (act₂ : MulAction G V₂) (v₁ : V₁) (v₂ : V₂)
    (hAdj₁ : ∀ (g : G) {u v : V₁}, T₁.Adj u v → T₁.Adj (act₁.smul g u) (act₁.smul g v))
    (H : Subgroup G)
    (hstep : ∀ w, T₁.Adj v₁ w → ∃ s ∈ H, act₁.smul s v₁ = w ∧ act₂.smul s v₂ = v₂) :
    ∀ {w : V₁}, T₁.Walk w v₁ → ∃ h ∈ H, act₁.smul h v₁ = w ∧ act₂.smul h v₂ = v₂
  | _, .nil => ⟨1, H.one_mem, act_one_smul act₁ v₁, act_one_smul act₂ v₂⟩
  | _, .cons hadj p => by
    rename_i w₁ w₂
    obtain ⟨h₂, hh₂, h21, h22⟩ := bmw_walk_in_subgroup act₁ act₂ v₁ v₂ hAdj₁ H hstep p
    obtain ⟨s, hsH, hs1, hs2⟩ := hstep _ (show T₁.Adj v₁ (act₁.smul h₂⁻¹ w₁) by
      have := hAdj₁ h₂⁻¹ hadj.symm; rwa [← h21, ← act_mul_smul, inv_mul_cancel,
        act_one_smul] at this)
    exact ⟨h₂ * s, H.mul_mem hh₂ hsH,
      by rw [act_mul_smul, hs1, ← act_mul_smul, mul_inv_cancel, act_one_smul],
      by rw [act_mul_smul, hs2, h22]⟩
private lemma bmw_factor_step_inv {G V₁ V₂ : Type*} [Group G] {T₁ : SimpleGraph V₁}
    (act₁ : MulAction G V₁) (act₂ : MulAction G V₂) (v₁ : V₁) (v₂ : V₂)
    (hAdj₁ : ∀ (g : G) {u v : V₁}, T₁.Adj u v → T₁.Adj (act₁.smul g u) (act₁.smul g v))
    {g : G} (h1 : T₁.Adj v₁ (act₁.smul g v₁)) (h2 : act₂.smul g v₂ = v₂) :
    T₁.Adj v₁ (act₁.smul g⁻¹ v₁) ∧ act₂.smul g⁻¹ v₂ = v₂ :=
  ⟨by have := hAdj₁ g⁻¹ h1; rw [← act_mul_smul, inv_mul_cancel, act_one_smul] at this
      exact this.symm,
   by conv_lhs => rw [← h2]; rw [← act_mul_smul, inv_mul_cancel, act_one_smul]⟩
private noncomputable def bmw_neighbor_equiv {G V₁ V₂ : Type*} [Group G] {T₁ : SimpleGraph V₁}
    (act₁ : MulAction G V₁) (act₂ : MulAction G V₂) (v₁ : V₁) (v₂ : V₂)
    (horbit_inj : Function.Injective (fun g : G ↦ (act₁.smul g v₁, act₂.smul g v₂)))
    (hTrans : ∀ w : V₁, ∃ g : G, act₁.smul g v₁ = w ∧ act₂.smul g v₂ = v₂) :
    T₁.neighborSet v₁ ≃ {g : G | T₁.Adj v₁ (act₁.smul g v₁) ∧ act₂.smul g v₂ = v₂} :=
  (Equiv.ofBijective (fun g : {g : G | T₁.Adj v₁ (act₁.smul g v₁) ∧ act₂.smul g v₂ = v₂} ↦
      (⟨act₁.smul g.1 v₁, g.2.1⟩ : T₁.neighborSet v₁))
    ⟨fun g₁ g₂ h ↦ Subtype.ext (horbit_inj (Prod.ext (congrArg Subtype.val h)
        (g₁.2.2.trans g₂.2.2.symm))),
     fun ⟨w, hw⟩ ↦ by
      obtain ⟨g, h1, h2⟩ := hTrans w; exact ⟨⟨g, h1.symm ▸ hw, h2⟩, Subtype.ext h1⟩⟩).symm

/-- **Caprace (2019), Prop. 4.2 (forward direction)**: Every BMW group admits a BMW presentation
on finite alphabets `A, X : Type`. -/
theorem IsBMWGroup.exists_bmwPresentation {G : Type*} [Group G] (hG : IsBMWGroup G) :
    ∃ (A X : Type) (R : Set (FreeGroup (A ⊕ X))),
      IsBMWPresentation R ∧ Nonempty (G ≃* PresentedGroup R) := by
  obtain ⟨V₁, V₂, T₁, T₂, hLF₁, hLF₂, act₁, act₂, hT₁, hT₂, hAdj₁, hAdj₂, hFree, hTrans⟩ := hG
  let _ := hLF₁; let _ := hLF₂
  obtain ⟨v₁⟩ := hT₁.connected.nonempty; obtain ⟨v₂⟩ := hT₂.connected.nonempty
  have horbit_inj := bmw_orbit_inj act₁ act₂ v₁ v₂ hFree
  have horbit_inj' := bmw_orbit_inj act₂ act₁ v₂ v₁
    (fun g ⟨p, hp⟩ ↦ hFree g ⟨(p.2, p.1), Prod.ext (Prod.mk.inj hp).2 (Prod.mk.inj hp).1⟩)
  let eA_S := bmw_neighbor_equiv (T₁ := T₁) act₁ act₂ v₁ v₂ horbit_inj (fun w ↦ by
    obtain ⟨g, hg⟩ := hTrans (v₁, v₂) (w, v₂); exact ⟨g, (Prod.mk.inj hg).1, (Prod.mk.inj hg).2⟩)
  let eX_S := bmw_neighbor_equiv (T₁ := T₂) act₂ act₁ v₂ v₁ horbit_inj' (fun w ↦ by
    obtain ⟨g, hg⟩ := hTrans (v₁, v₂) (v₁, w); exact ⟨g, (Prod.mk.inj hg).2, (Prod.mk.inj hg).1⟩)
  obtain ⟨A, hfinA, A', evalA_G, hA_mem, hA_inv, hA_inj, hA_surj, hA_sq⟩ :=
    bmw_quotient_alphabet eA_S (fun _ h ↦ bmw_factor_step_inv act₁ act₂ v₁ v₂ hAdj₁ h.1 h.2)
  obtain ⟨X, hfinX, X', evalX_G, hX_mem, hX_inv, hX_inj, hX_surj, hX_sq⟩ :=
    bmw_quotient_alphabet eX_S (fun _ h ↦ bmw_factor_step_inv act₂ act₁ v₂ v₁ hAdj₂ h.1 h.2)
  have hcorner : ∀ (u : BMWSignedLetter A') (v : BMWSignedLetter X'),
      ∃! p : BMWSignedLetter A' × BMWSignedLetter X',
        evalA_G u * evalX_G v * evalA_G p.1 * evalX_G p.2 = 1 := fun u v ↦ by
    let g := (evalA_G u * evalX_G v)⁻¹
    have hg' : g = evalX_G v.inv * evalA_G u.inv := by simp [g, mul_inv_rev, hA_inv, hX_inv]
    have hg_adj₁ : T₁.Adj v₁ (act₁.smul g v₁) := by
      rw [hg', act_mul_smul]; simpa [(hX_mem v.inv).2] using hAdj₁ (evalX_G v.inv) (hA_mem u.inv).1
    have hg_adj₂ : T₂.Adj v₂ (act₂.smul g v₂) := by
      rw [hg', act_mul_smul, (hA_mem u.inv).2]; exact (hX_mem v.inv).1
    obtain ⟨g₁, hg₁⟩ := hTrans (v₁, v₂) (act₁.smul g v₁, v₂)
    obtain ⟨u', hu'⟩ := hA_surj g₁ ⟨(Prod.mk.inj hg₁).1.symm ▸ hg_adj₁, (Prod.mk.inj hg₁).2⟩
    let g₂ := (evalA_G u')⁻¹ * g
    obtain ⟨v', hv'⟩ := hX_surj g₂ ⟨by
        simp only [g₂, ← hA_inv]; rw [act_mul_smul]
        simpa [(hA_mem u'.inv).2] using hAdj₂ (evalA_G u'.inv) hg_adj₂,
      by simp only [g₂, hu']; rw [act_mul_smul, ← (Prod.mk.inj hg₁).1, ← act_mul_smul,
          inv_mul_cancel, act_one_smul]⟩
    refine ⟨(u', v'), by dsimp only; rw [mul_assoc, hv']; simp [g₂, g], fun ⟨u₁, v₁'⟩ hrel ↦ ?_⟩
    have hprod : evalA_G u₁ * evalX_G v₁' = g :=
      eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hrel)
    have hu₁_eq : u₁ = u' := hA_inj (horbit_inj (Prod.ext
      (by change act₁.smul (evalA_G u₁) v₁ = act₁.smul (evalA_G u') v₁
          rw [show act₁.smul (evalA_G u₁) v₁ = act₁.smul g v₁ by
            rw [← hprod, act_mul_smul, (hX_mem v₁').2], hu', (Prod.mk.inj hg₁).1])
      (by change act₂.smul (evalA_G u₁) v₂ = act₂.smul (evalA_G u') v₂
          rw [(hA_mem u₁).2, (hA_mem u').2])))
    subst hu₁_eq; exact Prod.ext rfl (hX_inj (by rw [hv']; exact eq_inv_mul_of_mul_eq hprod))
  let R : Set (FreeGroup (A ⊕ X)) :=
    (fun a : A ↦ (FreeGroup.of (Sum.inl a)) ^ 2) '' A' ∪
    (fun x : X ↦ (FreeGroup.of (Sum.inr x)) ^ 2) '' X' ∪
    {r | ∃ (u u' : BMWSignedLetter A') (v v' : BMWSignedLetter X'),
        evalA_G u * evalX_G v * evalA_G u' * evalX_G v' = 1 ∧ r = bmwSquareWord u u' v v'}
  have hRA : bmwOrderTwoGensA R = A' := Set.ext fun a ↦
    ⟨by rintro ((⟨_, hb, h⟩ | ⟨_, _, h⟩) | ⟨u, u', v, v', _, h⟩)
        exacts [(Sum.inl.inj (of_sq_inj h)) ▸ hb, False.elim (Sum.inr_ne_inl (of_sq_inj h)),
          False.elim (sq_ne_bmwSquareWord (.inl a) u u' v v' h)],
     fun ha ↦ Or.inl (Or.inl ⟨a, ha, rfl⟩)⟩
  have hRX : bmwOrderTwoGensX R = X' := Set.ext fun x ↦
    ⟨by rintro ((⟨_, _, h⟩ | ⟨_, hy, h⟩) | ⟨u, u', v, v', _, h⟩)
        exacts [False.elim (Sum.inl_ne_inr (of_sq_inj h)), (Sum.inr.inj (of_sq_inj h)) ▸ hy,
          False.elim (sq_ne_bmwSquareWord (.inr x) u u' v v' h)],
     fun hx ↦ Or.inl (Or.inr ⟨x, hx, rfl⟩)⟩
  have hmem_sq : ∀ {u u' : BMWSignedLetter A'} {v v' : BMWSignedLetter X'},
      bmwSquareWord u u' v v' ∈ R ↔ evalA_G u * evalX_G v * evalA_G u' * evalX_G v' = 1 :=
    fun {u u' v v'} ↦ ⟨by
      rintro ((⟨a, _, h⟩ | ⟨x, _, h⟩) | ⟨_, _, _, _, hrel, h⟩)
      · exact False.elim (sq_ne_bmwSquareWord (.inl a) u u' v v' h)
      · exact False.elim (sq_ne_bmwSquareWord (.inr x) u u' v v' h)
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := bmwSquareWord_inj h; exact hrel,
     fun hrel ↦ Or.inr ⟨u, u', v, v', hrel, rfl⟩⟩
  let eA_L := castLetter hRA; let eX_L := castLetter hRX
  have hsq_cast_inv : ∀ (u₁ u₂ : BMWSignedLetter (bmwOrderTwoGensA R))
      (v₁' v₂' : BMWSignedLetter (bmwOrderTwoGensX R)),
      bmwSquareWord u₁.inv u₂.inv v₁'.inv v₂'.inv =
        bmwSquareWord (eA_L u₁).inv (eA_L u₂).inv (eX_L v₁').inv (eX_L v₂').inv := fun _ _ _ _ ↦ by
    rw [bmwSquareWord_def, bmwSquareWord_def, bmwSquareRel_def, bmwSquareRel_def,
      castLetter_inv hRA, castLetter_inv hRA, castLetter_inv hRX, castLetter_inv hRX]; rfl
  have hBMW : IsBMWPresentation R := ⟨hfinA, hfinX, by
      rintro r ((⟨a, _, rfl⟩ | ⟨x, _, rfl⟩) | ⟨u, u', v, v', _, rfl⟩)
      exacts [Or.inl ⟨.inl a, rfl⟩, Or.inl ⟨.inr x, rfl⟩,
        Or.inr ⟨eA_L.symm u, eA_L.symm u', eX_L.symm v, eX_L.symm v', rfl⟩],
    fun u v ↦ by
      obtain ⟨p₀, hp₀, hp₀_uniq⟩ := hcorner (eA_L u) (eX_L v)
      refine ⟨(eA_L.symm p₀.1, eX_L.symm p₀.2), Or.inl (hmem_sq.mpr hp₀), fun q hq ↦ ?_⟩
      have hqp := hp₀_uniq (eA_L q.1, eX_L q.2) (bmw_square_eq_one_of_four (by
        rcases hq with h | h | h | h
        · exact Or.inl (hmem_sq.mp h)
        · exact Or.inr (Or.inl (hmem_sq.mp h))
        · exact Or.inr (Or.inr (Or.inl (by
            have h' := hmem_sq.mp ((hsq_cast_inv u q.1 q.2 v) ▸ h)
            rwa [hA_inv, hA_inv, hX_inv, hX_inv] at h')))
        · exact Or.inr (Or.inr (Or.inr (by
            have h' := hmem_sq.mp ((hsq_cast_inv q.1 u v q.2) ▸ h)
            rwa [hA_inv, hA_inv, hX_inv, hX_inv] at h')))))
      exact Prod.ext (eA_L.injective (by simpa using (Prod.mk.inj hqp).1))
        (eX_L.injective (by simpa using (Prod.mk.inj hqp).2))⟩
  let fGen : A ⊕ X → G | Sum.inl a => evalA_G (.mkPos a) | Sum.inr x => evalX_G (.mkPos x)
  have hf_evalA := liftSignedA fGen evalA_G (fun _ ↦ rfl) (fun u ↦ (hA_inv u).symm)
  have hf_evalX := liftSignedX fGen evalX_G (fun _ ↦ rfl) (fun v ↦ (hX_inv v).symm)
  let φ : PresentedGroup R →* G := PresentedGroup.toGroup (f := fGen) fun r hr ↦ by
    rcases hr with (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨u, u', v, v', hrel, rfl⟩
    · rw [map_pow, FreeGroup.lift_apply_of]; exact (hA_sq a).mp ha
    · rw [map_pow, FreeGroup.lift_apply_of]; exact (hX_sq x).mp hx
    · rw [bmwSquareWord_def, bmwSquareRel_def, map_mul, map_mul, map_mul,
        hf_evalA u, hf_evalX v, hf_evalA u', hf_evalX v']; exact hrel
  have hφ_evalA : ∀ u, φ (bmwEvalA u) = evalA_G (eA_L u) := fun u ↦ hf_evalA (eA_L u)
  have hφ_evalX : ∀ v, φ (bmwEvalX v) = evalX_G (eX_L v) := fun v ↦ hf_evalX (eX_L v)
  have hφ_surj : Function.Surjective φ := fun g ↦ by
    let H := φ.range
    obtain ⟨p₁⟩ := hT₁.connected (act₁.smul g v₁) v₁
    obtain ⟨h, hh, hh1, _⟩ := bmw_walk_in_subgroup act₁ act₂ v₁ v₂ hAdj₁ H (fun w hw ↦ by
      obtain ⟨s, hs⟩ := hTrans (v₁, v₂) (w, v₂)
      obtain ⟨u, hu⟩ := hA_surj s ⟨(Prod.mk.inj hs).1.symm ▸ hw, (Prod.mk.inj hs).2⟩
      exact ⟨s, ⟨bmwEvalA (eA_L.symm u), by rw [hφ_evalA, eA_L.apply_symm_apply, hu]⟩,
        (Prod.mk.inj hs).1, (Prod.mk.inj hs).2⟩) p₁
    obtain ⟨p₂⟩ := hT₂.connected (act₂.smul (h⁻¹ * g) v₂) v₂
    obtain ⟨k, hk, hk2, hk1⟩ := bmw_walk_in_subgroup act₂ act₁ v₂ v₁ hAdj₂ H (fun w hw ↦ by
      obtain ⟨s, hs⟩ := hTrans (v₁, v₂) (v₁, w)
      obtain ⟨v, hv⟩ := hX_surj s ⟨(Prod.mk.inj hs).2.symm ▸ hw, (Prod.mk.inj hs).1⟩
      exact ⟨s, ⟨bmwEvalX (eX_L.symm v), by rw [hφ_evalX, eX_L.apply_symm_apply, hv]⟩,
        (Prod.mk.inj hs).2, (Prod.mk.inj hs).1⟩) p₂
    have heq : h⁻¹ * g = k := horbit_inj (Prod.ext
      (by change act₁.smul (h⁻¹ * g) v₁ = act₁.smul k v₁
          rw [act_mul_smul, ← hh1, ← act_mul_smul, inv_mul_cancel, act_one_smul, hk1]) hk2.symm)
    exact show g ∈ H by rw [← mul_inv_cancel_left h g, heq]; exact H.mul_mem hh hk
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro x hx; obtain ⟨wA, wX, rfl⟩ := bmwNormalForm hBMW x
    have hmap {α β : Type} (e : α → β) (f : α → PresentedGroup R) (g : β → G)
        (h : ∀ u, φ (f u) = g (e u)) (l : List α) : φ (l.map f).prod = ((l.map e).map g).prod := by
      rw [map_list_prod, List.map_map, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun u _ ↦ h u)
    have hfixX₁ (l : List (BMWSignedLetter X')) : act₁.smul (l.map evalX_G).prod v₁ = v₁ := by
      induction l with
      | nil => exact act_one_smul act₁ v₁
      | cons v _ ih => rw [List.map_cons, List.prod_cons, act_mul_smul, ih, (hX_mem v).2]
    have hnilA : wA.toList = [] := List.map_eq_nil_iff.mp (bmwTreeWalk_eq_nil_of_end_eq act₁ hAdj₁
      v₁ hT₁ evalA_G (fun u ↦ (hA_mem u).1)
      (fun u₁ u₂ hne hfix ↦ hne (hA_inj (by
        rw [hA_inv]; exact eq_inv_of_mul_eq_one_right (hFree _ ⟨(v₁, v₂), Prod.ext hfix
          (by dsimp only; rw [act_mul_smul, (hA_mem u₂).2, (hA_mem u₁).2])⟩))))
      (wA.toList.map eA_L)
      (by rw [List.isChain_map]
          exact wA.isChain.imp fun a _ h q ↦ h (eA_L.injective (q.trans (castLetter_inv hRA a))))
      (by have h1 : act₁.smul (φ ((wA.toList.map bmwEvalA).prod *
            (wX.toList.map bmwEvalX).prod)) v₁ = v₁ := by rw [hx, act_one_smul]
          rwa [map_mul, act_mul_smul, hmap eA_L bmwEvalA evalA_G hφ_evalA,
            hmap eX_L bmwEvalX evalX_G hφ_evalX, hfixX₁] at h1))
    have hnilX : wX.toList = [] := List.map_eq_nil_iff.mp (bmwTreeWalk_eq_nil_of_end_eq act₂ hAdj₂
      v₂ hT₂ evalX_G (fun v ↦ (hX_mem v).1)
      (fun v₁' v₂' hne hfix ↦ hne (hX_inj (by
        rw [hX_inv]; exact eq_inv_of_mul_eq_one_right (hFree _ ⟨(v₁, v₂), Prod.ext
          (by dsimp only; rw [act_mul_smul, (hX_mem v₂').2, (hX_mem v₁').2]) hfix⟩))))
      (wX.toList.map eX_L)
      (by rw [List.isChain_map]
          exact wX.isChain.imp fun a _ h q ↦ h (eX_L.injective (q.trans (castLetter_inv hRX a))))
      (by rw [hnilA, List.map_nil, List.prod_nil, one_mul,
            hmap eX_L bmwEvalX evalX_G hφ_evalX] at hx; rw [hx, act_one_smul]))
    rw [hnilA, hnilX]; simp
  exact ⟨A, X, R, hBMW, ⟨(MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩).symm⟩⟩

/-- **Caprace (2019), Prop. 4.2**: A group is a BMW group if and only if it is isomorphic to
the group presented by a BMW presentation on finite alphabets `A, X : Type`. -/
theorem isBMWGroup_iff_exists_bmwPresentation (G : Type*) [Group G] :
    IsBMWGroup G ↔
      ∃ (A X : Type) (R : Set (FreeGroup (A ⊕ X))),
        IsBMWPresentation R ∧ Nonempty (G ≃* PresentedGroup R) :=
  ⟨fun hG ↦ hG.exists_bmwPresentation, fun ⟨_, _, _, hR, ⟨e⟩⟩ ↦ hR.isBMWGroup.of_mulEquiv e.symm⟩
end DirectionOne

/-! ### 5. Positive, Boundary, and Negative Witnesses -/
section Witnesses

/-- Positive witness: `PresentedGroup Group.bmwCommRelators` (`≃ ℤ × ℤ`) is a BMW group. -/
theorem isBMWGroup_presentedGroup_bmwCommRelators :
    IsBMWGroup (PresentedGroup bmwCommRelators) :=
  isBalancedPositiveBMWPresentation_bmwCommRelators.1.isBMWGroup

/-- Positive witness with order-two generators: `PresentedGroup Group.bmwZ2ProdZ2Relators`
(`≃ ℤ/2ℤ × ℤ/2ℤ`) is a BMW group. -/
theorem isBMWGroup_presentedGroup_bmwZ2ProdZ2Relators :
    IsBMWGroup (PresentedGroup bmwZ2ProdZ2Relators) :=
  isBMWPresentation_bmwZ2ProdZ2Relators.isBMWGroup

/-- Boundary witness: the trivial group `PUnit` is a BMW group (acting on the product of two
one-vertex trees). -/
theorem isBMWGroup_punit : IsBMWGroup PUnit :=
  let act : MulAction PUnit Unit :=
    { smul := fun _ _ ↦ (), one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  ⟨Unit, Unit, ⊥, ⊥, fun _ ↦ inferInstance, fun _ ↦ inferInstance, act, act,
    .of_subsingleton, .of_subsingleton, fun _ _ _ h ↦ h, fun _ _ _ h ↦ h,
    fun _ _ ↦ rfl, fun _ _ ↦ ⟨.unit, rfl⟩⟩

/-- Negative adjacency witness on `Group.bmwReducedWordTree`: the empty word is not adjacent
to a reduced word of length two. -/
theorem not_adj_nil_two_bmwReducedWordTree :
    ¬ (bmwReducedWordTree (∅ : Set Unit)).Adj BMWReducedWord.nil
      ⟨[BMWSignedLetter.mkPos (), BMWSignedLetter.mkPos ()],
        List.IsChain.cons_cons (fun h ↦ by
          have hs := congrArg BMWSignedLetter.sign h
          rw [BMWSignedLetter.inv_sign_of_notMem (Set.notMem_empty ())] at hs; cases hs)
          (List.IsChain.singleton _)⟩ := by
  rintro ⟨u, hu⟩
  simpa using congrArg (fun w : BMWReducedWord (∅ : Set Unit) ↦ w.toList.length) hu

private lemma not_exists_transitive_three_tree {G V : Type*} [Group G]
    (T : SimpleGraph V) [Fintype V] (hcard : Fintype.card V = 3) (hTree : T.IsTree)
    (act : MulAction G V)
    (hAdj : ∀ (g : G) {u v : V}, T.Adj u v → T.Adj (act.smul g u) (act.smul g v))
    (hTrans : ∀ u v : V, ∃ g : G, act.smul g u = v) : False := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hTree.exists_vert_degree_one_of_nontrivial
  have hdeg : ∀ v : V, T.degree v = 1 := fun v ↦ by
    obtain ⟨g, rfl⟩ := hTrans v₀ v
    let iso : T ≃g T := ⟨⟨act.smul g, act.smul g⁻¹,
      fun _ ↦ by rw [← act_mul_smul, inv_mul_cancel, act_one_smul],
      fun _ ↦ by rw [← act_mul_smul, mul_inv_cancel, act_one_smul]⟩,
      fun {a b} ↦ ⟨fun h ↦ by
        have h1 : T.Adj (act.smul g⁻¹ (act.smul g a)) (act.smul g⁻¹ (act.smul g b)) := hAdj g⁻¹ h
        rwa [← act_mul_smul, ← act_mul_smul, inv_mul_cancel, act_one_smul, act_one_smul] at h1,
        fun h ↦ hAdj g h⟩⟩
    simpa [iso, hv₀] using iso.degree_eq v₀
  have := T.sum_degrees_eq_twice_card_edges; have : ∑ v : V, T.degree v = 3 := by simp [hdeg, hcard]
  omega

/-- Negative witness: the cyclic group of order 3 (`Multiplicative (ZMod 3)`) is not a BMW
group, because a tree on 3 vertices cannot admit a vertex-transitive automorphism group. -/
theorem not_isBMWGroup_zmod_three : ¬ IsBMWGroup (Multiplicative (ZMod 3)) := by
  classical
  rintro ⟨V₁, V₂, T₁, T₂, _, _, act₁, act₂, hT₁, hT₂, hAdj₁, hAdj₂, hFree, hTrans⟩
  obtain ⟨v₁⟩ := hT₁.connected.nonempty; obtain ⟨v₂⟩ := hT₂.connected.nonempty
  let e : Multiplicative (ZMod 3) ≃ V₁ × V₂ :=
    Equiv.ofBijective (fun g ↦ (act₁.smul g v₁, act₂.smul g v₂))
      ⟨bmw_orbit_inj act₁ act₂ v₁ v₂ hFree, fun q ↦ hTrans (v₁, v₂) q⟩
  have : Finite (V₁ × V₂) := Finite.of_equiv _ e
  have : Finite V₁ := Finite.of_surjective Prod.fst (fun x ↦ ⟨(x, v₂), rfl⟩)
  have : Finite V₂ := Finite.of_surjective Prod.snd (fun y ↦ ⟨(v₁, y), rfl⟩)
  let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
  have hcard : Fintype.card V₁ * Fintype.card V₂ = 3 := by
    simpa only [Nat.card_eq_fintype_card] using (show Nat.card V₁ * Nat.card V₂ = 3 by
      rw [← Nat.card_prod, ← Nat.card_congr e, Nat.card_eq_fintype_card]; decide)
  have : 0 < Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨v₁⟩
  have : Fintype.card V₁ ≤ 3 := Nat.le_of_dvd (by decide) ⟨Fintype.card V₂, hcard.symm⟩
  set c := Fintype.card V₁
  obtain h1 | h1 | h1 : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  · exact not_exists_transitive_three_tree T₂ (by rwa [h1, one_mul] at hcard) hT₂ act₂ hAdj₂
      fun u v ↦ by obtain ⟨g, hg⟩ := hTrans (v₁, u) (v₁, v); exact ⟨g, (Prod.mk.inj hg).2⟩
  · rw [h1] at hcard; omega
  · exact not_exists_transitive_three_tree T₁ h1 hT₁ act₁ hAdj₁ fun u v ↦ by
      obtain ⟨g, hg⟩ := hTrans (u, v₂) (v, v₂); exact ⟨g, (Prod.mk.inj hg).1⟩
end Witnesses
end Group
end
