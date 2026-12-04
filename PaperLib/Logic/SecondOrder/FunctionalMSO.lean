module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import PaperLib.Logic.SecondOrder.HintikkaType

import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Bottom-Up Hintikka Type Assembly for Finite Functional Digraphs

This module proves that the `MSO1` Hintikka type of any finite functional digraph
`D_f = (Fin N, {(x, f x)})` can be computed bottom-up from its rooted trees, periodic cycles, and
disjoint components via the five finite operations of `PaperLib.Logic.SecondOrder.HintikkaType`.

## Main definitions

* `PaperLib.FunctionalMSO.isPeriodicFin`, `isOrbitMinFin`: Boolean tests for periodicity and
  canonical orbit representatives on `Fin N`.
* `PaperLib.FunctionalMSO.treeStep`, `orbitComponentType`, `assembleFunctionalType`: explicit
  finite-table bottom-up computation of the `MSO1` Hintikka type of `f : Fin N → Fin N`.

## Main results

* `PaperLib.FunctionalMSO.isPeriodicFin_eq_true_iff`: exact characterization of `isPeriodicFin`.
* `PaperLib.FunctionalMSO.typeOf_functional_eq_assemble`: for every `f : Fin N → Fin N`,
  `assembleFunctionalType q N f = typeOf q 0 (fun x y ↦ f x = y) Fin.elim0`.

## References

* B. Courcelle, *The monadic second-order logic of graphs. I. Recognizable sets of finite graphs*,
  Inform. and Comput. 85 (1990), 12–75. doi:10.1016/0890-5401(90)90043-H
* R. G. Downey, M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  Chapter 13. doi:10.1007/978-1-4471-5559-1
-/

public section

namespace PaperLib.FunctionalMSO

open Function

universe u v

/-! ### Bottom-up Hintikka type assembly for finite functional digraphs -/

/-- Boolean test for whether `u : Fin N` is periodic under `f : Fin N → Fin N`. -/
@[expose] def isPeriodicFin {N : ℕ} (f : Fin N → Fin N) (u : Fin N) : Bool :=
  (List.range N).any fun t ↦ decide (f^[t + 1] u = u)

/-- One bottom-up DP step updating the tree Hintikka types of all vertices in `Fin N`. -/
@[expose] def treeStep {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (tbl : Fin N → HintikkaType q 3) (u : Fin N) : HintikkaType q 3 :=
  let acc := (List.finRange N).foldl
    (fun a v ↦ if !isPeriodicFin f v && decide (f v = u) then disjointUnion q 3 a (tbl v) else a)
    (emptyType q 3)
  let withRoot := disjointUnion q 3 acc (singletonType q 3 (fun i ↦ i == 1))
  let withEdges := addEdges q 3 2 1 withRoot
  relabel q (fun i ↦ if i == 2 then some 1 else none) withEdges

/-- Whether `u : Fin N` is the minimum element of its periodic orbit under `f`. -/
@[expose] def isOrbitMinFin {N : ℕ} (f : Fin N → Fin N) (u : Fin N) : Bool :=
  isPeriodicFin f u && (List.range N).all fun t ↦ decide (u.val ≤ (f^[t] u).val)

/-- Inner orbit-walk loop for `orbitComponentType`, marching around the periodic orbit of `u`. -/
@[expose] def orbitComponentTypeLoop {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (treeTbl : Fin N → HintikkaType q 3) (u : Fin N) :
    ℕ → Fin N → HintikkaType q 3 → HintikkaType q 3
  | 0, _, seg => relabel q (fun _ ↦ none) (addEdges q 3 1 0 seg)
  | rem' + 1, cur, seg =>
    let nxt := f cur
    if nxt = u then relabel q (fun _ ↦ none) (addEdges q 3 1 0 seg)
    else
      let seg' := relabel q (fun i ↦ if i == 0 then some 0 else if i == 1 then some 2 else none)
        (addEdges q 3 1 2 (disjointUnion q 3 seg (treeTbl nxt)))
      orbitComponentTypeLoop q f treeTbl u rem' nxt seg'

@[simp] theorem orbitComponentTypeLoop_zero {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (treeTbl : Fin N → HintikkaType q 3) (u cur : Fin N) (seg : HintikkaType q 3) :
    orbitComponentTypeLoop q f treeTbl u 0 cur seg =
      relabel q (fun _ ↦ none) (addEdges q 3 1 0 seg) := rfl

theorem orbitComponentTypeLoop_succ {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (treeTbl : Fin N → HintikkaType q 3) (u : Fin N) (rem' : ℕ) (cur : Fin N)
    (seg : HintikkaType q 3) :
    orbitComponentTypeLoop q f treeTbl u (rem' + 1) cur seg =
      let nxt := f cur
      if nxt = u then relabel q (fun _ ↦ none) (addEdges q 3 1 0 seg)
      else
        let seg' := relabel q (fun i ↦ if i == 0 then some 0 else if i == 1 then some 2 else none)
          (addEdges q 3 1 2 (disjointUnion q 3 seg (treeTbl nxt)))
        orbitComponentTypeLoop q f treeTbl u rem' nxt seg' := rfl

/-- Assemble the Hintikka type of the periodic orbit component rooted at `u`. -/
@[expose] def orbitComponentType {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (treeTbl : Fin N → HintikkaType q 3) (u : Fin N) : HintikkaType q 3 :=
  let seg0 := relabel q (fun i ↦ if i == 2 then none else some 2) (treeTbl u)
  orbitComponentTypeLoop q f treeTbl u N u seg0

theorem orbitComponentType_eq_loop {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (treeTbl : Fin N → HintikkaType q 3) (u : Fin N) :
    orbitComponentType q f treeTbl u =
      orbitComponentTypeLoop q f treeTbl u N u
        (relabel q (fun i ↦ if i == 2 then none else some 2) (treeTbl u)) := rfl

theorem treeStep_eq_foldl_range {N : ℕ} (q : ℕ) (f : Fin N → Fin N)
    (tbl : Fin N → HintikkaType q 3) (u : Fin N) :
    treeStep q f tbl u =
      let acc := (List.range N).foldl
        (fun a v ↦
          if hv : v < N then
            if !isPeriodicFin f ⟨v, hv⟩ && decide (f ⟨v, hv⟩ = u) then
              disjointUnion q 3 a (tbl ⟨v, hv⟩)
            else a
          else a)
        (emptyType q 3)
      relabel q (fun i ↦ if i == 2 then some 1 else none)
        (addEdges q 3 2 1 (disjointUnion q 3 acc (singletonType q 3 (fun i ↦ i == 1)))) := by
  dsimp only [treeStep]
  congr 3
  suffices ∀ (L : List ℕ) (hL : ∀ v ∈ L, v < N) (a : HintikkaType q 3),
      (L.pmap (fun i hi ↦ (⟨i, hi⟩ : Fin N)) hL).foldl (fun a v ↦
        if !isPeriodicFin f v && decide (f v = u) then disjointUnion q 3 a (tbl v) else a) a =
      L.foldl (fun a v ↦
        if hv : v < N then
          if !isPeriodicFin f ⟨v, hv⟩ && decide (f ⟨v, hv⟩ = u) then
            disjointUnion q 3 a (tbl ⟨v, hv⟩)
          else a
        else a) a by
    rw [List.finRange_eq_pmap_range]
    exact this (List.range N) (fun _ h ↦ List.mem_range.1 h) (emptyType q 3)
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons v vs ih =>
    intro hL a
    have hv : v < N := hL v List.mem_cons_self
    simp only [List.pmap, List.foldl_cons, hv, ↓reduceDIte]
    exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem v hz)) _

/-- Explicit finite-table bottom-up assembly of the `MSO1` Hintikka type of a finite functional
digraph `f : Fin N → Fin N`. -/
@[expose] def assembleFunctionalType (q N : ℕ) (f : Fin N → Fin N) : HintikkaType q 0 :=
  let treeTbl := (treeStep q f)^[N] (fun _ ↦ emptyType q 3)
  let total := (List.finRange N).foldl
    (fun acc u ↦
      if isOrbitMinFin f u then disjointUnion q 3 acc (orbitComponentType q f treeTbl u)
      else acc)
    (emptyType q 3)
  relabel q Fin.elim0 total

theorem assembleFunctionalType_eq_foldl_range (q N : ℕ) (f : Fin N → Fin N) :
    assembleFunctionalType q N f =
      let treeTbl := (treeStep q f)^[N] (fun _ ↦ emptyType q 3)
      relabel q Fin.elim0 ((List.range N).foldl
        (fun acc u ↦
          if hu : u < N then
            if isOrbitMinFin f ⟨u, hu⟩ then
              disjointUnion q 3 acc (orbitComponentType q f treeTbl ⟨u, hu⟩)
            else acc
          else acc)
        (emptyType q 3)) := by
  dsimp only [assembleFunctionalType]
  congr 1
  let treeTbl := (treeStep q f)^[N] (fun _ ↦ emptyType q 3)
  suffices ∀ (L : List ℕ) (hL : ∀ u ∈ L, u < N) (a : HintikkaType q 3),
      (L.pmap (fun i hi ↦ (⟨i, hi⟩ : Fin N)) hL).foldl (fun acc u ↦
        if isOrbitMinFin f u then disjointUnion q 3 acc (orbitComponentType q f treeTbl u)
        else acc) a =
      L.foldl (fun acc u ↦
        if hu : u < N then
          if isOrbitMinFin f ⟨u, hu⟩ then
            disjointUnion q 3 acc (orbitComponentType q f treeTbl ⟨u, hu⟩)
          else acc
        else acc) a by
    rw [List.finRange_eq_pmap_range]
    exact this (List.range N) (fun _ h ↦ List.mem_range.1 h) (emptyType q 3)
  intro L
  induction L with
  | nil => intro _ _; rfl
  | cons u us ih =>
    intro hL a
    have hu : u < N := hL u List.mem_cons_self
    simp only [List.pmap, List.foldl_cons, hu, ↓reduceDIte]
    exact ih (fun z hz ↦ hL z (List.mem_cons_of_mem u hz)) _

/-! ### Correctness proof of `assembleFunctionalType` -/

private theorem minimalPeriod_le_fin {N : ℕ} (f : Fin N → Fin N) (u : Fin N) :
    Function.minimalPeriod f u ≤ N := by
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := u)
  have hcard : (Finset.range (Function.minimalPeriod f u)).card ≤ Fintype.card (Fin N) :=
    Finset.card_le_card_of_injOn (fun t ↦ f^[t] u) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ hinj (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab)
  simpa using hcard

theorem isPeriodicFin_eq_true_iff {N : ℕ} (f : Fin N → Fin N) (u : Fin N) :
    isPeriodicFin f u = true ↔ u ∈ Function.periodicPts f := by
  simp only [isPeriodicFin, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨t, -, ht⟩
    exact ⟨t + 1, Nat.succ_pos t, ht⟩
  · intro hu
    let p := Function.minimalPeriod f u
    have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hu
    have hp_le : p ≤ N := minimalPeriod_le_fin f u
    refine ⟨p - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hp_pos]
    exact Function.isPeriodicPt_minimalPeriod f u

private def setEqEquiv {α : Type u} {S T : Set α} (h : S = T) : ↥S ≃ ↥T where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
private theorem setEqEquiv_coe {α : Type u} {S T : Set α} (h : S = T) (x : ↥S) :
    (setEqEquiv h x).1 = x.1 := rfl

private theorem typeOf_subset_union {V : Type u} [Finite V] {Adj : V → V → Prop}
    {S₁ S₂ : Set V} (hdisj : Disjoint S₁ S₂)
    (hno12 : ∀ x ∈ S₁, ∀ y ∈ S₂, ¬ Adj x y) (hno21 : ∀ x ∈ S₂, ∀ y ∈ S₁, ¬ Adj x y)
    (q p : ℕ) (env : Fin p → V → Bool) :
    typeOf q p (fun x y : ↥(S₁ ∪ S₂) ↦ Adj x.1 y.1) (fun i x ↦ env i x.1) =
      disjointUnion q p
        (typeOf q p (fun x y : S₁ ↦ Adj x.1 y.1) (fun i x ↦ env i x.1))
        (typeOf q p (fun x y : S₂ ↦ Adj x.1 y.1) (fun i x ↦ env i x.1)) := by
  classical
  let e : ↥S₁ ⊕ ↥S₂ ≃ ↥(S₁ ∪ S₂) :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      invFun := fun x ↦ if h : x.1 ∈ S₁ then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1, x.2.resolve_left h⟩
      left_inv := fun x ↦ by
        cases x with
        | inl x => simp [x.2]
        | inr x =>
          have hnot : x.1 ∉ S₁ := fun h ↦ hdisj.le_bot ⟨h, x.2⟩
          simp [hnot]
      right_inv := fun x ↦ by
        by_cases h : x.1 ∈ S₁ <;> simp [h] }
  have hAdj : ∀ x y : ↥S₁ ⊕ ↥S₂,
      sumAdj (fun a b : S₁ ↦ Adj a.1 b.1) (fun a b : S₂ ↦ Adj a.1 b.1) x y ↔
        (fun a b : ↥(S₁ ∪ S₂) ↦ Adj a.1 b.1) (e x) (e y) := by
    rintro (x | x) (y | y)
    · exact Iff.rfl
    · simp only [sumAdj_inl_inr, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hno12 x.1 x.2 y.1 y.2
    · simp only [sumAdj_inr_inl, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, false_iff]
      exact hno21 x.1 x.2 y.1 y.2
    · exact Iff.rfl
  have h1 := typeOf_iso (AdjW := fun a b : ↥(S₁ ∪ S₂) ↦ Adj a.1 b.1) e hAdj q p
    (fun i x ↦ env i x.1)
  rw [← h1]
  have henv : (fun i (x : ↥S₁ ⊕ ↥S₂) ↦ env i (e x).1) =
      fun i ↦ Sum.elim (fun x : S₁ ↦ env i x.1) (fun x : S₂ ↦ env i x.1) := by
    funext i x; cases x <;> rfl
  rw [henv]
  exact typeOf_disjointUnion _ _ q p _ _

private theorem typeOf_empty_set {V : Type u} [Finite V] {Adj : V → V → Prop}
    {S : Set V} (hS : S = ∅) (q p : ℕ) (env : Fin p → S → Bool) :
    typeOf q p (fun x y : S ↦ Adj x.1 y.1) env = emptyType q p := by
  let e : Empty ≃ S :=
    { toFun := Empty.elim
      invFun := fun x ↦ by have hx : x.1 ∈ (∅ : Set V) := hS ▸ x.2; exact False.elim hx
      left_inv := fun x ↦ x.elim
      right_inv := fun x ↦ by have hx : x.1 ∈ (∅ : Set V) := hS ▸ x.2; exact False.elim hx }
  rw [← typeOf_iso e (AdjV := fun _ _ ↦ False) (AdjW := fun x y : S ↦ Adj x.1 y.1)
    (fun x ↦ x.elim) q p env]
  exact typeOf_empty q p _ _

private theorem typeOf_singleton_set {V : Type u} [Finite V] {Adj : V → V → Prop}
    {u : V} (hno : ¬ Adj u u) (q p : ℕ) (env : Fin p → V → Bool) :
    typeOf q p (fun x y : ({u} : Set V) ↦ Adj x.1 y.1) (fun i x ↦ env i x.1) =
      singletonType q p (fun i ↦ env i u) := by
  let e : Unit ≃ ({u} : Set V) :=
    { toFun := fun _ ↦ ⟨u, rfl⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext x.2.symm }
  have hAdj : ∀ x y : Unit, False ↔ Adj (e x).1 (e y).1 := fun _ _ ↦ ⟨False.elim, hno⟩
  rw [← typeOf_iso e hAdj q p (fun i x ↦ env i x.1)]
  exact typeOf_singleton q p _

private def treeSetBelow {N : ℕ} (f : Fin N → Fin N) : ℕ → Fin N → Set (Fin N)
  | 0, _ => ∅
  | k + 1, u => {u} ∪ ⋃ (v : Fin N) (_ : v ∉ Function.periodicPts f ∧ f v = u), treeSetBelow f k v

private theorem self_mem_treeSetBelow {N : ℕ} (f : Fin N → Fin N) (u : Fin N) :
    u ∈ treeSetBelow f N u := by
  cases N with
  | zero => exact Fin.elim0 u
  | succ n => exact Or.inl rfl

private theorem mem_treeSetBelow_path {N : ℕ} (f : Fin N → Fin N) :
    ∀ (k : ℕ) (v x : Fin N), x ∈ treeSetBelow f k v →
      (v ∉ Function.periodicPts f →
        ∃ j : ℕ, j < k ∧ (∀ t ≤ j, f^[t] x ∉ Function.periodicPts f) ∧ f^[j] x = v) ∧
      (x ≠ v → ∃ j : ℕ, 1 ≤ j ∧ j < k ∧
        (∀ t < j, f^[t] x ∉ Function.periodicPts f) ∧ f^[j] x = v) := by
  intro k
  induction k with
  | zero =>
    intro _ _ hx; exact False.elim hx
  | succ k ih =>
    intro v x hx
    simp only [treeSetBelow, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
      exists_prop] at hx
    rcases hx with rfl | ⟨w, ⟨hw_np, hfw⟩, hxw⟩
    · refine ⟨fun hnp ↦ ⟨0, Nat.succ_pos k, fun t ht ↦ ?_, rfl⟩, fun hne ↦ (hne rfl).elim⟩
      have : t = 0 := by omega
      subst this; exact hnp
    · obtain ⟨j, hjlt, hjn, hjf⟩ := (ih w x hxw).1 hw_np
      have hne_xv : x ≠ v := by
        intro hxv; subst hxv
        have hper : x ∈ Function.periodicPts f := ⟨j + 1, Nat.succ_pos j, by
          change f^[j + 1] x = x; rw [Function.iterate_succ_apply', hjf, hfw]⟩
        exact hjn 0 (Nat.zero_le j) hper
      refine ⟨fun hnp ↦ ⟨j + 1, Nat.succ_lt_succ hjlt, fun t ht ↦ ?_, ?_⟩,
        fun _ ↦ ⟨j + 1, by omega, Nat.succ_lt_succ hjlt, fun t ht ↦ hjn t (by omega), ?_⟩⟩
      · by_cases htj : t ≤ j
        · exact hjn t htj
        · have : t = j + 1 := by omega
          subst this; rw [Function.iterate_succ_apply', hjf, hfw]; exact hnp
      · rw [Function.iterate_succ_apply', hjf, hfw]
      · rw [Function.iterate_succ_apply', hjf, hfw]

private theorem treeSetBelow_disjoint {N : ℕ} (f : Fin N → Fin N) (k : ℕ) (u : Fin N) :
    (∀ v : Fin N, v ∉ Function.periodicPts f → f v = u →
      Disjoint (treeSetBelow f k v) ({u} : Set (Fin N))) ∧
    (∀ v₁ v₂ : Fin N, v₁ ∉ Function.periodicPts f → f v₁ = u →
      v₂ ∉ Function.periodicPts f → f v₂ = u → v₁ ≠ v₂ →
      Disjoint (treeSetBelow f k v₁) (treeSetBelow f k v₂)) := by
  constructor
  · intro v hv hfv
    rw [Set.disjoint_singleton_right]
    intro hu
    obtain ⟨j, -, hjn, hjf⟩ := (mem_treeSetBelow_path f k v u hu).1 hv
    have hper : u ∈ Function.periodicPts f := ⟨j + 1, Nat.succ_pos j, by
      change f^[j + 1] u = u; rw [Function.iterate_succ_apply', hjf, hfv]⟩
    exact hjn 0 (Nat.zero_le j) hper
  · intro v₁ v₂ hv₁ hfv₁ hv₂ hfv₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j₁, -, hjn₁, hjf₁⟩ := (mem_treeSetBelow_path f k v₁ x hx₁).1 hv₁
    obtain ⟨j₂, -, hjn₂, hjf₂⟩ := (mem_treeSetBelow_path f k v₂ x hx₂).1 hv₂
    by_cases h12 : j₁ = j₂
    · subst h12; exact hne (hjf₁.symm.trans hjf₂)
    · wlog hlt : j₁ < j₂ generalizing v₁ v₂ j₁ j₂
      · exact this v₂ v₁ hv₂ hfv₂ hv₁ hfv₁ hne.symm hx₂ hx₁ j₂ hjn₂ hjf₂ j₁ hjn₁ hjf₁
          (Ne.symm h12) (by omega)
      · have hfu : f^[j₁ + 1] x = u := by rw [Function.iterate_succ_apply', hjf₁, hfv₁]
        have hu_per : u ∈ Function.periodicPts f := by
          refine ⟨j₂ - j₁, by omega, ?_⟩
          have hstep : f^[j₂ - j₁ - 1] u = v₂ := by
            rw [← hfu, ← Function.iterate_add_apply,
              show j₂ - j₁ - 1 + (j₁ + 1) = j₂ by omega, hjf₂]
          change f^[j₂ - j₁] u = u
          rw [show j₂ - j₁ = (j₂ - j₁ - 1) + 1 by omega, Function.iterate_succ_apply',
            hstep, hfv₂]
        exact hjn₂ (j₁ + 1) (by omega) (hfu ▸ hu_per)

private theorem treeSetBelow_closed_edges {N : ℕ} (f : Fin N → Fin N) (k : ℕ) (u : Fin N)
    {v : Fin N} (hv : v ∉ Function.periodicPts f) (hfv : f v = u) :
    (∀ x ∈ treeSetBelow f k v, x ≠ v → f x ∈ treeSetBelow f k v) ∧
    (∀ x ∈ treeSetBelow f k v, f x = u → x = v) ∧
    (∀ x ∈ treeSetBelow f k v, f u ≠ x) := by
  have h1 : ∀ x ∈ treeSetBelow f k v, x ≠ v → f x ∈ treeSetBelow f k v := by
    intro x hx hxv
    induction k generalizing u v x with
    | zero => exact False.elim hx
    | succ k ih =>
      simp only [treeSetBelow, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
        exists_prop] at hx ⊢
      rcases hx with rfl | ⟨w, ⟨hw_np, hfw⟩, hxw⟩
      · exact (hxv rfl).elim
      · by_cases hxw_eq : x = w
        · subst hxw_eq; rw [hfw]; exact Or.inl rfl
        · exact Or.inr ⟨w, ⟨hw_np, hfw⟩, ih v hw_np hfw x hxw hxw_eq⟩
  have h2 : ∀ x ∈ treeSetBelow f k v, f x = u → x = v := by
    intro x hx hfx
    by_contra hxv
    have hfx_mem : f x ∈ treeSetBelow f k v := h1 x hx hxv
    rw [hfx] at hfx_mem
    exact ((treeSetBelow_disjoint f k u).1 v hv hfv).le_bot ⟨hfx_mem, rfl⟩
  have h3 : ∀ x ∈ treeSetBelow f k v, f u ≠ x := by
    intro x hx hfu
    obtain ⟨j, -, hjn, hjf⟩ := (mem_treeSetBelow_path f k v x hx).1 hv
    have hu_per : u ∈ Function.periodicPts f := ⟨j + 2, by omega, by
      change f^[j + 2] u = u
      rw [show j + 2 = (j + 1) + 1 by omega, Function.iterate_succ_apply,
        Function.iterate_succ_apply', hfu, hjf, hfv]⟩
    have hx_per : x ∈ Function.periodicPts f := by
      rw [← hfu]
      obtain ⟨p, hp, hpt⟩ := hu_per
      exact ⟨p, hp, by
        change f^[p] (f u) = f u
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hpt]⟩
    exact hjn 0 (Nat.zero_le j) hx_per
  exact ⟨h1, h2, h3⟩

private theorem treeStep_iterate_eq {N : ℕ} (q : ℕ) (f : Fin N → Fin N) :
    ∀ (k : ℕ) (u : Fin N),
      ((treeStep q f)^[k] (fun _ ↦ emptyType q 3)) u =
        typeOf q 3 (fun x y : ↥(treeSetBelow f k u) ↦ f x.1 = y.1 ∧ x.1 ≠ u)
          (fun i x ↦ (i == 2) && decide (x.1 = u)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro u
    exact (typeOf_empty_set (Adj := fun x y : Fin N ↦ f x = y ∧ x ≠ u) rfl q 3 _).symm
  | succ k ih =>
    intro u
    rw [Function.iterate_succ_apply']
    dsimp only [treeStep]
    have hfold : ∀ (L : List (Fin N)), L.Nodup →
        L.foldl (fun a v ↦ if !isPeriodicFin f v && decide (f v = u) then
          disjointUnion q 3 a (((treeStep q f)^[k] (fun _ ↦ emptyType q 3)) v) else a)
          (emptyType q 3) =
        typeOf q 3
          (fun x y : ↥(⋃ (v : Fin N) (_ : v ∈ L ∧ v ∉ Function.periodicPts f ∧ f v = u),
            treeSetBelow f k v) ↦ f x.1 = y.1 ∧ x.1 ≠ u ∧ y.1 ≠ u)
          (fun i x ↦ (i == 2) && decide (x.1 ∈ L ∧ x.1 ∉ Function.periodicPts f ∧ f x.1 = u)) := by
      intro L
      induction L using List.reverseRecOn with
      | nil =>
        intro _
        simp only [List.foldl_nil]
        have hE : (⋃ (v : Fin N) (_ : v ∈ ([] : List (Fin N)) ∧
            v ∉ Function.periodicPts f ∧ f v = u), treeSetBelow f k v) = ∅ := by
          ext x; simp
        exact (typeOf_empty_set (Adj := fun x y : Fin N ↦ f x = y ∧ x ≠ u ∧ y ≠ u) hE q 3 _).symm
      | append_singleton L v ihL =>
        intro hnd
        have hndL : L.Nodup := hnd.of_append_left
        have hv_notL : v ∉ L := fun hvL ↦ by
          rw [List.nodup_append] at hnd
          exact hnd.2.2 v hvL v (List.mem_singleton_self v) rfl
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ihL hndL]
        have hcond : (!isPeriodicFin f v && decide (f v = u)) = true ↔
            (v ∉ Function.periodicPts f ∧ f v = u) := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            ← isPeriodicFin_eq_true_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨by cases h : isPeriodicFin f v <;> simp_all, h2⟩⟩
        let S₁ : Set (Fin N) :=
          ⋃ (w : Fin N) (_ : w ∈ L ∧ w ∉ Function.periodicPts f ∧ f w = u), treeSetBelow f k w
        by_cases hv : v ∉ Function.periodicPts f ∧ f v = u
        · have hv_true : (!isPeriodicFin f v && decide (f v = u)) = true := hcond.2 hv
          simp only [hv_true, ↓reduceIte]
          rw [ih v]
          have hset_eq : (⋃ (w : Fin N) (_ : w ∈ L ++ [v] ∧ w ∉ Function.periodicPts f ∧ f w = u),
              treeSetBelow f k w) = S₁ ∪ treeSetBelow f k v := by
            ext x; simp only [S₁, Set.mem_union, Set.mem_iUnion, List.mem_append,
              List.mem_singleton, exists_prop]
            constructor
            · rintro ⟨w, ⟨hwL | rfl, hwnp, hfw⟩, hxw⟩
              · exact Or.inl ⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩
              · exact Or.inr hxw
            · rintro (⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩ | hxv)
              · exact ⟨w, ⟨Or.inl hwL, hwnp, hfw⟩, hxw⟩
              · exact ⟨v, ⟨Or.inr rfl, hv.1, hv.2⟩, hxv⟩
          have hdisj_Sv : Disjoint S₁ (treeSetBelow f k v) := by
            rw [Set.disjoint_left]
            intro x hx1 hxv
            simp only [S₁, Set.mem_iUnion, exists_prop] at hx1
            obtain ⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩ := hx1
            exact ((treeSetBelow_disjoint f k u).2 w v hwnp hfw hv.1 hv.2
              (fun h ↦ hv_notL (h ▸ hwL))).le_bot ⟨hxw, hxv⟩
          have hno12 : ∀ x ∈ S₁, ∀ y ∈ treeSetBelow f k v, ¬ (f x = y ∧ x ≠ u ∧ y ≠ u) := by
            intro x hx y hy ⟨hxy, _, _⟩
            simp only [S₁, Set.mem_iUnion, exists_prop] at hx
            obtain ⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩ := hx
            by_cases hxw_eq : x = w
            · subst hxw_eq; rw [hfw] at hxy
              exact ((treeSetBelow_disjoint f k u).1 v hv.1 hv.2).le_bot ⟨hxy ▸ hy, rfl⟩
            · have hfx := (treeSetBelow_closed_edges f k u hwnp hfw).1 x hxw hxw_eq
              rw [hxy] at hfx
              exact ((treeSetBelow_disjoint f k u).2 w v hwnp hfw hv.1 hv.2
                (fun h ↦ hv_notL (h ▸ hwL))).le_bot ⟨hfx, hy⟩
          have hno21 : ∀ x ∈ treeSetBelow f k v, ∀ y ∈ S₁, ¬ (f x = y ∧ x ≠ u ∧ y ≠ u) := by
            intro x hx y hy ⟨hxy, _, _⟩
            simp only [S₁, Set.mem_iUnion, exists_prop] at hy
            obtain ⟨w, ⟨hwL, hwnp, hfw⟩, hyw⟩ := hy
            by_cases hxv_eq : x = v
            · subst hxv_eq; rw [hv.2] at hxy
              exact ((treeSetBelow_disjoint f k u).1 w hwnp hfw).le_bot ⟨hxy ▸ hyw, rfl⟩
            · have hfx := (treeSetBelow_closed_edges f k u hv.1 hv.2).1 x hx hxv_eq
              rw [hxy] at hfx
              exact ((treeSetBelow_disjoint f k u).2 v w hv.1 hv.2 hwnp hfw
                (fun h ↦ hv_notL (h ▸ hwL))).le_bot ⟨hfx, hyw⟩
          -- On `treeSetBelow f k v`, `f x = y ∧ x ≠ v` coincides with `f x = y ∧ x ≠ u ∧ y ≠ u`.
          have hv_adj : typeOf q 3 (fun x y : ↥(treeSetBelow f k v) ↦ f x.1 = y.1 ∧ x.1 ≠ v)
              (fun i x ↦ (i == 2) && decide (x.1 = v)) =
            typeOf q 3 (fun x y : ↥(treeSetBelow f k v) ↦ f x.1 = y.1 ∧ x.1 ≠ u ∧ y.1 ≠ u)
              (fun i x ↦ (i == 2) && decide (x.1 = v)) := by
            have hA : ∀ x y : ↥(treeSetBelow f k v),
                (f x.1 = y.1 ∧ x.1 ≠ v) ↔
                  (fun a b : ↥(treeSetBelow f k v) ↦ f a.1 = b.1 ∧ a.1 ≠ u ∧ b.1 ≠ u)
                    (Equiv.refl _ x) (Equiv.refl _ y) := by
              intro x y
              constructor
              · rintro ⟨hxy, _⟩
                have hxu : x.1 ≠ u :=
                  fun h ↦ ((treeSetBelow_disjoint f k u).1 v hv.1 hv.2).le_bot ⟨h ▸ x.2, rfl⟩
                have hyu : y.1 ≠ u :=
                  fun h ↦ ((treeSetBelow_disjoint f k u).1 v hv.1 hv.2).le_bot ⟨h ▸ y.2, rfl⟩
                exact ⟨hxy, hxu, hyu⟩
              · rintro ⟨hxy, _, hyu⟩
                dsimp only [Equiv.refl_apply] at hxy hyu
                refine ⟨hxy, fun hxv ↦ hyu ?_⟩
                rw [← hxy, hxv, hv.2]
            exact typeOf_iso (Equiv.refl ↥(treeSetBelow f k v)) hA q 3
              (fun i x ↦ (i == 2) && decide (x.1 = v))
          let e : ↥(S₁ ∪ treeSetBelow f k v) ≃
              ↥(⋃ (w : Fin N) (_ : w ∈ L ++ [v] ∧ w ∉ Function.periodicPts f ∧ f w = u),
                treeSetBelow f k w) := setEqEquiv hset_eq.symm
          rw [hv_adj, ← typeOf_iso e (fun _ _ ↦ Iff.rfl) q 3]
          let env_tot : Fin 3 → Fin N → Bool := fun i y ↦
            (i == 2) && decide (y ∈ L ++ [v] ∧ y ∉ Function.periodicPts f ∧ f y = u)
          have h1_col : (fun i (x : S₁) ↦ env_tot i x.1) =
              (fun i (x : S₁) ↦ (i == 2) && decide (x.1 ∈ L ∧ x.1 ∉ Function.periodicPts f ∧
                f x.1 = u)) := by
            funext i x
            have hxv : x.1 ≠ v := fun h ↦ by
              have hx1 := x.2
              simp only [S₁, Set.mem_iUnion, exists_prop] at hx1
              obtain ⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩ := hx1
              by_cases hwv : w = v
              · exact hv_notL (hwv ▸ hwL)
              · cases k with
                | zero => exact False.elim hxw
                | succ k' =>
                  exact ((treeSetBelow_disjoint f (k' + 1) u).2 w v hwnp hfw hv.1 hv.2 hwv).le_bot
                    ⟨hxw, h ▸ Or.inl rfl⟩
            simp [env_tot, hxv]
          have h2_col : (fun i (x : ↥(treeSetBelow f k v)) ↦ env_tot i x.1) =
              (fun i (x : ↥(treeSetBelow f k v)) ↦ (i == 2) && decide (x.1 = v)) := by
            funext i x
            by_cases hxv : x.1 = v
            · simp [env_tot, hxv, hv.1, hv.2]
            · have hne_u : f x.1 ≠ u := fun hfx ↦
                hxv ((treeSetBelow_closed_edges f k u hv.1 hv.2).2.1 x.1 x.2 hfx)
              simp [env_tot, hxv, hne_u]
          have hunion := typeOf_subset_union hdisj_Sv hno12 hno21 q 3 env_tot
          rw [h1_col, h2_col] at hunion
          exact hunion.symm
        · have hv_false : (!isPeriodicFin f v && decide (f v = u)) = false := by
            cases h : (!isPeriodicFin f v && decide (f v = u))
            · rfl
            · exact (hv (hcond.1 h)).elim
          rw [hv_false]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hset_eq : (⋃ (w : Fin N) (_ : w ∈ L ++ [v] ∧ w ∉ Function.periodicPts f ∧ f w = u),
              treeSetBelow f k w) = S₁ := by
            ext x; simp only [S₁, Set.mem_iUnion, List.mem_append, List.mem_singleton,
              exists_prop]
            constructor
            · rintro ⟨w, ⟨hwL | rfl, hwnp, hfw⟩, hxw⟩
              · exact ⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩
              · exact (hv ⟨hwnp, hfw⟩).elim
            · rintro ⟨w, ⟨hwL, hwnp, hfw⟩, hxw⟩
              exact ⟨w, ⟨Or.inl hwL, hwnp, hfw⟩, hxw⟩
          let e : ↥S₁ ≃
              ↥(⋃ (w : Fin N) (_ : w ∈ L ++ [v] ∧ w ∉ Function.periodicPts f ∧ f w = u),
                treeSetBelow f k w) := setEqEquiv hset_eq.symm
          rw [← typeOf_iso e (fun _ _ ↦ Iff.rfl) q 3]
          congr 1
          funext i x
          have hdec : (x.1 ∈ L ++ [v] ∧ x.1 ∉ Function.periodicPts f ∧ f x.1 = u) ↔
              (x.1 ∈ L ∧ x.1 ∉ Function.periodicPts f ∧ f x.1 = u) := by
            simp only [List.mem_append, List.mem_singleton]
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.resolve_right (fun heq ↦ hv (heq ▸ ⟨h2, h3⟩)), h2, h3⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨Or.inl h1, h2, h3⟩⟩
          dsimp only [e, setEqEquiv]
          congr 1
          exact decide_eq_decide.2 hdec.symm
    have hacc := hfold (List.finRange N) (List.nodup_finRange N)
    rw [hacc]
    let S₁ : Set (Fin N) :=
      ⋃ (v : Fin N) (_ : v ∈ List.finRange N ∧ v ∉ Function.periodicPts f ∧ f v = u),
        treeSetBelow f k v
    have hdisj : Disjoint S₁ ({u} : Set (Fin N)) := by
      rw [Set.disjoint_singleton_right]
      intro hu
      simp only [S₁, Set.mem_iUnion, exists_prop] at hu
      obtain ⟨v, ⟨_, hvn, hfv⟩, huv⟩ := hu
      exact ((treeSetBelow_disjoint f k u).1 v hvn hfv).le_bot ⟨huv, rfl⟩
    let Adj_sub : Fin N → Fin N → Prop := fun x y ↦ f x = y ∧ x ≠ u ∧ y ≠ u
    have hno12_sub : ∀ x ∈ S₁, ∀ y ∈ ({u} : Set (Fin N)), ¬ Adj_sub x y := fun _ _ y hy h ↦
      h.2.2 hy
    have hno21_sub : ∀ x ∈ ({u} : Set (Fin N)), ∀ y ∈ S₁, ¬ Adj_sub x y := fun x hx _ _ h ↦
      h.2.1 hx
    have hu_eq : singletonType q 3 (fun i ↦ i == 1) =
        typeOf q 3 (fun x y : ({u} : Set (Fin N)) ↦ Adj_sub x.1 y.1)
          (fun i x ↦ (i == 1) && decide (x.1 = u)) := by
      simpa using (typeOf_singleton_set (Adj := Adj_sub) (fun h ↦ h.2.1 rfl) q 3
        (fun i y ↦ (i == 1) && decide (y = u))).symm
    let env_root : Fin 3 → Fin N → Bool := fun i y ↦
      if y = u then i == 1
      else (i == 2) && decide (y ∈ List.finRange N ∧ y ∉ Function.periodicPts f ∧ f y = u)
    have hroot_1 : (fun i (x : S₁) ↦ env_root i x.1) =
        (fun i (x : S₁) ↦ (i == 2) && decide (x.1 ∈ List.finRange N ∧ x.1 ∉ Function.periodicPts f ∧
          f x.1 = u)) := by
      funext i x
      have hne : x.1 ≠ u := fun h ↦ hdisj.le_bot ⟨x.2, h⟩
      simp [env_root, hne]
    have hroot_2 : (fun i (x : ({u} : Set (Fin N))) ↦ env_root i x.1) =
        (fun i (x : ({u} : Set (Fin N))) ↦ (i == 1) && decide (x.1 = u)) := by
      funext i x
      have heq : x.1 = u := x.2
      simp [env_root, heq]
    have hwithRoot : disjointUnion q 3
        (typeOf q 3 (fun x y : S₁ ↦ Adj_sub x.1 y.1)
          (fun i x ↦ (i == 2) && decide (x.1 ∈ List.finRange N ∧ x.1 ∉ Function.periodicPts f ∧
            f x.1 = u)))
        (singletonType q 3 (fun i ↦ i == 1)) =
      typeOf q 3 (fun x y : ↥(S₁ ∪ {u}) ↦ Adj_sub x.1 y.1) (fun i x ↦ env_root i x.1) := by
      rw [hu_eq, ← hroot_1, ← hroot_2]
      exact (typeOf_subset_union hdisj hno12_sub hno21_sub q 3 env_root).symm
    rw [hwithRoot, ← typeOf_addEdges, ← typeOf_relabel]
    have hset_final : S₁ ∪ {u} = treeSetBelow f (k + 1) u := by
      ext x
      simp only [S₁, treeSetBelow, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff,
        List.mem_finRange, true_and, exists_prop]
      exact or_comm
    let e_fin : ↥(S₁ ∪ {u}) ≃ ↥(treeSetBelow f (k + 1) u) := setEqEquiv hset_final
    have hAdj_final : ∀ x y : ↥(S₁ ∪ {u}),
        (Adj_sub x.1 y.1 ∨ (env_root 2 x.1 = true ∧ env_root 1 y.1 = true)) ↔
          (f (e_fin x).1 = (e_fin y).1 ∧ (e_fin x).1 ≠ u) := by
      intro x y
      simp only [e_fin, setEqEquiv_coe]
      dsimp only [Adj_sub, env_root]
      constructor
      · rintro (⟨hxy, hxu, _⟩ | ⟨hx2, hy1⟩)
        · exact ⟨hxy, hxu⟩
        · by_cases hyu : y.1 = u
          · by_cases hxu : x.1 = u
            · simp [hxu] at hx2
            · simp only [hxu, ↓reduceIte, beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hx2
              exact ⟨by rw [hyu]; exact hx2.2.2, hxu⟩
          · simp [hyu] at hy1
      · rintro ⟨hxy, hxu⟩
        by_cases hyu : y.1 = u
        · right
          have hxS₁ : x.1 ∈ S₁ := x.2.resolve_right hxu
          simp only [hxu, ↓reduceIte, hyu]
          simp only [S₁, Set.mem_iUnion, exists_prop] at hxS₁
          obtain ⟨v, ⟨_, hvn, hfv⟩, hxv⟩ := hxS₁
          have hx_eq_v : x.1 = v :=
            (treeSetBelow_closed_edges f k u hvn hfv).2.1 x.1 hxv (hxy.trans hyu)
          rw [hx_eq_v]
          simp [hvn, hfv]
        · left; exact ⟨hxy, hxu, hyu⟩
    rw [← typeOf_iso e_fin hAdj_final q 3]
    congr 1
    funext j x
    simp only [e_fin, setEqEquiv_coe]
    dsimp only [env_root]
    by_cases hxu : x.1 = u
    · by_cases hj : j = 2
      · subst hj; simp [hxu]
      · simp [hj, hxu]
    · by_cases hj : j = 2
      · subst hj; simp [hxu]
      · simp [hj]

private theorem exists_reach_periodic {N : ℕ} (f : Fin N → Fin N) (x : Fin N) :
    ∃ (j : ℕ) (u : Fin N), j < N ∧ u ∈ Function.periodicPts f ∧
      (∀ t < j, f^[t] x ∉ Function.periodicPts f) ∧ f^[j] x = u := by
  classical
  have hex : ∃ j : ℕ, f^[j] x ∈ Function.periodicPts f := by
    have hlt_card : Fintype.card (Fin N) < (Finset.range (N + 1)).card := by
      simp
    obtain ⟨m₁, -, m₂, -, hne, hEq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card
        (f := fun t ↦ f^[t] x) (fun _ _ ↦ Finset.mem_univ _)
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact this m₂ m₁ hne.symm hEq.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    refine ⟨m₁, m₂ - m₁, by omega, ?_⟩
    change f^[m₂ - m₁] (f^[m₁] x) = f^[m₁] x
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
    exact hEq.symm
  let j := Nat.find hex
  have hj_per : f^[j] x ∈ Function.periodicPts f := Nat.find_spec hex
  have hj_min : ∀ t < j, f^[t] x ∉ Function.periodicPts f := fun t ht ↦ Nat.find_min hex ht
  have hj_lt : j < N := by
    by_contra hge
    have hcard : N + 1 ≤ j + 1 := by omega
    have hinj : Set.InjOn (fun t ↦ f^[t] x) (Finset.range (j + 1)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      by_contra hne
      wlog hlt : a < b generalizing a b
      · exact this hb ha hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
      have ha_per : f^[a] x ∈ Function.periodicPts f := by
        refine ⟨b - a, by omega, ?_⟩
        change f^[b - a] (f^[a] x) = f^[a] x
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
        exact hab.symm
      exact hj_min a (by omega) ha_per
    have hle := Finset.card_le_card_of_injOn (fun t ↦ f^[t] x) (fun _ _ ↦ Finset.mem_univ _) hinj
    simp at hle; omega
  exact ⟨j, f^[j] x, hj_lt, hj_per, hj_min, rfl⟩

private theorem mem_treeSetBelow_N_of_periodic {N : ℕ} (f : Fin N → Fin N) {u : Fin N}
    (hu : u ∈ Function.periodicPts f) (x : Fin N) :
    x ∈ treeSetBelow f N u ↔
      ∃ j : ℕ, (∀ t < j, f^[t] x ∉ Function.periodicPts f) ∧ f^[j] x = u := by
  constructor
  · intro hx
    by_cases hxu : x = u
    · subst hxu; exact ⟨0, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim, rfl⟩
    · obtain ⟨j, -, -, hmin, hjf⟩ := (mem_treeSetBelow_path f N u x hx).2 hxu
      exact ⟨j, hmin, hjf⟩
  · rintro ⟨j, hmin, hjf⟩
    -- Prove `j < N` (same injectivity argument on non-periodic prefix).
    have hj_lt : j < N := by
      obtain ⟨j', u', hj'lt, hu'per, hj'min, hj'eq⟩ := exists_reach_periodic f x
      by_cases hjj' : j = j'
      · omega
      · by_cases hlt : j < j'
        · exact (hj'min j hlt (hjf.symm ▸ hu)).elim
        · exact (hmin j' (by omega) (hj'eq.symm ▸ hu'per)).elim
    -- Now prove by induction on `j` that `x ∈ treeSetBelow f (j + 1) u` and monotonicity in `k`.
    have hmono : ∀ (k₁ k₂ : ℕ) (w : Fin N), k₁ ≤ k₂ →
      treeSetBelow f k₁ w ⊆ treeSetBelow f k₂ w := by
      intro k₁
      induction k₁ with
      | zero => intro _ _ _ _ hx; exact False.elim hx
      | succ k₁ ih =>
        intro k₂ w hle y hy
        cases k₂ with
        | zero => omega
        | succ k₂ =>
          simp only [treeSetBelow, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
            exists_prop] at hy ⊢
          rcases hy with rfl | ⟨v, hv, hyv⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨v, hv, ih k₂ v (by omega) hyv⟩
    have hmem : ∀ (j : ℕ) (x : Fin N), (∀ t < j, f^[t] x ∉ Function.periodicPts f) →
        f^[j] x = u → x ∈ treeSetBelow f (j + 1) u := by
      intro j
      induction j with
      | zero => intro x _ hx; subst hx; exact Or.inl rfl
      | succ j ih =>
        intro x hmin hjf
        cases j with
        | zero =>
          change f x = u at hjf
          have hnp : x ∉ Function.periodicPts f := hmin 0 Nat.one_pos
          exact Or.inr (Set.mem_iUnion₂.2 ⟨x, ⟨hnp, hjf⟩, Or.inl rfl⟩)
        | succ j =>
          have hnp_fx : ∀ t < j + 1, f^[t] (f x) ∉ Function.periodicPts f := fun t ht ↦ by
            rw [← Function.iterate_succ_apply f t x]; exact hmin (t + 1) (by omega)
          have hfx_eq : f^[j + 1] (f x) = u := by
            rw [← Function.iterate_succ_apply f (j + 1) x]; exact hjf
          have hmem_fx := ih (f x) hnp_fx hfx_eq
          -- Actually simpler: induct on `j` with `u` generalized, stepping from `f^[j] x`!
          have : ∀ (k : ℕ) (x v : Fin N), (∀ t < k, f^[t] x ∉ Function.periodicPts f) →
              f^[k] x = v → x ∈ treeSetBelow f (k + 1) v := by
            intro k
            induction k with
            | zero => intro x v _ h; subst h; exact Or.inl rfl
            | succ k ihk =>
              intro x v hmin' hkv
              have hlast_np : f^[k] x ∉ Function.periodicPts f := hmin' k (Nat.lt_succ_self k)
              have hstep_v : f (f^[k] x) = v := by
                rw [← Function.iterate_succ_apply' f k x]; exact hkv
              -- Wait: `x ∈ treeSetBelow f (k + 1) (f^[k] x)` doesn't directly step to `v` unless we
              -- push `x` into the child `f x`!
              have hfx_np : ∀ t < k, f^[t] (f x) ∉ Function.periodicPts f := fun t ht ↦ by
                rw [← Function.iterate_succ_apply f t x]; exact hmin' (t + 1) (by omega)
              have hfx_v : f^[k] (f x) = v := by rw [← Function.iterate_succ_apply f k x]; exact hkv
              have hrec := ihk (f x) v hfx_np hfx_v
              -- Since `f x ∈ treeSetBelow f (k + 1) v`, add `x` one level below `f x`!
              have hadd : ∀ (m : ℕ) (y z : Fin N), y ∈ treeSetBelow f m z →
                  ∀ x', x' ∉ Function.periodicPts f → f x' = y → x' ∈ treeSetBelow f (m + 1) z := by
                intro m
                induction m with
                | zero => intro _ _ hy; exact False.elim hy
                | succ m ihm =>
                  intro y z hy x' hx' hfx'
                  simp only [treeSetBelow, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
                    exists_prop] at hy
                  rcases hy with rfl | ⟨w, hw, hyw⟩
                  · exact Or.inr (Set.mem_iUnion₂.2 ⟨x', ⟨hx', hfx'⟩, Or.inl rfl⟩)
                  · exact Or.inr (Set.mem_iUnion₂.2 ⟨w, hw, ihm y w hyw x' hx' hfx'⟩)
              exact hadd (k + 1) (f x) v hrec x (hmin' 0 (Nat.succ_pos k)) rfl
          exact this (j + 2) x u hmin hjf
    exact hmono (j + 1) N u (by omega) (hmem j x hmin hjf)

private def orbitCompSet {N : ℕ} (f : Fin N → Fin N) (u : Fin N) : Set (Fin N) :=
  ⋃ (t : ℕ) (_ : t < Function.minimalPeriod f u), treeSetBelow f N (f^[t] u)

private theorem orbitComponentType_eq {N : ℕ} (q : ℕ) (f : Fin N → Fin N) {u : Fin N}
    (hu : u ∈ Function.periodicPts f) :
    orbitComponentType q f ((treeStep q f)^[N] (fun _ ↦ emptyType q 3)) u =
      typeOf q 3 (fun x y : ↥(orbitCompSet f u) ↦ f x.1 = y.1) (fun _ _ ↦ false) := by
  classical
  let p := Function.minimalPeriod f u
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hu
  have hp_le : p ≤ N := minimalPeriod_le_fin f u
  have hper_iter : ∀ t, f^[t] u ∈ Function.periodicPts f := fun t ↦ by
    obtain ⟨m, hm, hpt⟩ := hu
    exact ⟨m, hm, by
      change f^[m] (f^[t] u) = f^[t] u
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpt]⟩
  have hdisj_orb : ∀ s t : ℕ, s < p → t < p → s ≠ t →
      Disjoint (treeSetBelow f N (f^[s] u)) (treeSetBelow f N (f^[t] u)) := by
    intro s t hs ht hst
    rw [Set.disjoint_left]
    intro x hxs hxt
    rw [mem_treeSetBelow_N_of_periodic f (hper_iter s)] at hxs
    rw [mem_treeSetBelow_N_of_periodic f (hper_iter t)] at hxt
    obtain ⟨js, hmins, hjs⟩ := hxs
    obtain ⟨jt, hmint, hjt⟩ := hxt
    have hj_eq : js = jt := by
      by_contra hne
      by_cases hlt : js < jt
      · exact hmint js hlt (hjs.symm ▸ hper_iter s)
      · exact hmins jt (by omega) (hjt.symm ▸ hper_iter t)
    subst hj_eq
    exact hst (Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := u) hs ht
      (hjs.symm.trans hjt))
  have hno_cross : ∀ s t : ℕ, s < p → t < p → s ≠ t →
      ∀ x ∈ treeSetBelow f N (f^[s] u), ∀ y ∈ treeSetBelow f N (f^[t] u),
        f x = y → x = f^[s] u ∧ y = f^[t] u := by
    intro s t hs ht hst x hx y hy hxy
    by_cases hxs : x = f^[s] u
    · subst hxs
      have hy_per : y ∈ Function.periodicPts f := by
        rw [← hxy, ← Function.iterate_succ_apply' f s u]; exact hper_iter (s + 1)
      have hyt : y = f^[t] u := by
        by_contra hne
        obtain ⟨j, hj1, -, hmin, -⟩ := (mem_treeSetBelow_path f N (f^[t] u) y hy).2 hne
        exact hmin 0 hj1 hy_per
      exact ⟨rfl, hyt⟩
    · exfalso
      obtain ⟨j, hj1, -, hmin, hjf⟩ := (mem_treeSetBelow_path f N (f^[s] u) x hx).2 hxs
      have hfx_mem : f x ∈ treeSetBelow f N (f^[s] u) := by
        rw [mem_treeSetBelow_N_of_periodic f (hper_iter s)]
        refine ⟨j - 1, fun r hr ↦ ?_, ?_⟩
        · rw [← Function.iterate_succ_apply f r x]; exact hmin (r + 1) (by omega)
        · rw [← Function.iterate_succ_apply f (j - 1) x, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hj1]
          exact hjf
      rw [hxy] at hfx_mem
      exact (hdisj_orb s t hs ht hst).le_bot ⟨hfx_mem, hy⟩
  -- Prove the loop invariant by induction on `rem`.
  let segSet (t : ℕ) : Set (Fin N) := ⋃ (s : ℕ) (_ : s ≤ t), treeSetBelow f N (f^[s] u)
  have h10 : ((1 : Fin 3) == 0) = false := rfl
  have h01 : ((0 : Fin 3) == 1) = false := rfl
  have hloop : ∀ (rem t : ℕ) (seg : HintikkaType q 3),
      t < p → p - 1 - t ≤ rem →
      seg = typeOf q 3 (fun x y : ↥(segSet t) ↦ f x.1 = y.1 ∧ x.1 ≠ f^[t] u)
        (fun i x ↦ (i == 0) && decide (x.1 = u) || (i == 1) && decide (x.1 = f^[t] u)) →
      orbitComponentTypeLoop q f ((treeStep q f)^[N] (fun _ ↦ emptyType q 3)) u rem (f^[t] u)
        seg =
        typeOf q 3 (fun x y : ↥(orbitCompSet f u) ↦ f x.1 = y.1) (fun _ _ ↦ false) := by
    intro rem
    induction rem with
    | zero =>
      intro t seg ht hrem hseg
      have htp : t = p - 1 := by omega
      have hset_eq : segSet t = orbitCompSet f u := by
        ext x; simp only [segSet, orbitCompSet, Set.mem_iUnion, exists_prop]
        exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, by omega, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, by omega, h⟩⟩
      rw [orbitComponentTypeLoop, hseg, ← typeOf_addEdges, ← typeOf_relabel]
      let e : ↥(segSet t) ≃ ↥(orbitCompSet f u) := setEqEquiv hset_eq
      have hAdj : ∀ x y : ↥(segSet t),
          ((f x.1 = y.1 ∧ x.1 ≠ f^[t] u) ∨
            (((1 : Fin 3) == 0 && decide (x.1 = u) || (1 : Fin 3) == 1 && decide (x.1 = f^[t] u)) =
              true ∧
             ((0 : Fin 3) == 0 && decide (y.1 = u) || (0 : Fin 3) == 1 && decide (y.1 = f^[t] u)) =
               true)) ↔
          f (e x).1 = (e y).1 := by
        intro x y
        simp only [e, setEqEquiv_coe]
        simp only [h10, h01, beq_self_eq_true, Bool.true_and, Bool.false_and,
          Bool.false_or, Bool.or_false, decide_eq_true_eq]
        constructor
        · rintro (⟨hxy, _⟩ | ⟨hx, hy⟩)
          · exact hxy
          · rw [hx, hy, ← Function.iterate_succ_apply' f t u, Nat.succ_eq_add_one,
              show t + 1 = p by omega]
            exact Function.isPeriodicPt_minimalPeriod f u
        · intro hxy
          by_cases hxt : x.1 = f^[t] u
          · right
            have hfu : f x.1 = u := by
              rw [hxt, ← Function.iterate_succ_apply' f t u, Nat.succ_eq_add_one,
                show t + 1 = p by omega]
              exact Function.isPeriodicPt_minimalPeriod f u
            exact ⟨hxt, hxy.symm.trans hfu⟩
          · left; exact ⟨hxy, hxt⟩
      rw [← typeOf_iso e hAdj q 3]
      congr 1
    | succ rem' ih =>
      intro t seg ht hrem hseg
      rw [orbitComponentTypeLoop]
      have hnxt : f (f^[t] u) = f^[t + 1] u := (Function.iterate_succ_apply' f t u).symm
      by_cases hdone : f (f^[t] u) = u
      · simp only [hdone, ↓reduceIte]
        rw [hseg, ← typeOf_addEdges, ← typeOf_relabel]
        have htp : t + 1 = p := by
          have hdvd : p ∣ t + 1 := Function.IsPeriodicPt.minimalPeriod_dvd (by rwa [hnxt] at hdone)
          have hle := Nat.le_of_dvd (Nat.succ_pos t) hdvd
          omega
        have hset_eq : segSet t = orbitCompSet f u := by
          ext x; simp only [segSet, orbitCompSet, Set.mem_iUnion, exists_prop]
          exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, by omega, h⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, by omega, h⟩⟩
        let e : ↥(segSet t) ≃ ↥(orbitCompSet f u) := setEqEquiv hset_eq
        have hAdj : ∀ x y : ↥(segSet t),
            ((f x.1 = y.1 ∧ x.1 ≠ f^[t] u) ∨
              (((1 : Fin 3) == 0 && decide (x.1 = u) || (1 : Fin 3) == 1 && decide (x.1 =
                f^[t] u)) = true ∧
               ((0 : Fin 3) == 0 && decide (y.1 = u) || (0 : Fin 3) == 1 && decide (y.1 =
                 f^[t] u)) = true)) ↔
            f (e x).1 = (e y).1 := by
          intro x y
          simp only [e, setEqEquiv_coe]
          simp only [h10, h01, beq_self_eq_true, Bool.true_and, Bool.false_and,
            Bool.false_or, Bool.or_false, decide_eq_true_eq]
          constructor
          · rintro (⟨hxy, _⟩ | ⟨hx, hy⟩)
            · exact hxy
            · rw [hx, hy]; exact hdone
          · intro hxy
            by_cases hxt : x.1 = f^[t] u
            · right; exact ⟨hxt, hxy.symm.trans (hxt ▸ hdone)⟩
            · left; exact ⟨hxy, hxt⟩
        rw [← typeOf_iso e hAdj q 3]
        congr 1
      · simp only [hdone, ↓reduceIte]
        have ht1 : t + 1 < p := by
          by_contra hge
          have htp : t + 1 = p := by omega
          apply hdone
          rw [hnxt, htp]
          exact Function.isPeriodicPt_minimalPeriod f u
        rw [hnxt]
        apply ih (t + 1) _ ht1 (by omega)
        rw [hseg, treeStep_iterate_eq q f N (f^[t + 1] u)]
        have hdisj_step : Disjoint (segSet t) (treeSetBelow f N (f^[t + 1] u)) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [segSet, Set.mem_iUnion, exists_prop] at hx1
          obtain ⟨s, hs, hxs⟩ := hx1
          exact (hdisj_orb s (t + 1) (by omega) ht1 (by omega)).le_bot ⟨hxs, hx2⟩
        let Adj_u : Fin N → Fin N → Prop := fun x y ↦
          f x = y ∧ x ≠ f^[t] u ∧ x ≠ f^[t + 1] u
        have h1_adj : typeOf q 3 (fun x y : ↥(segSet t) ↦ f x.1 = y.1 ∧ x.1 ≠ f^[t] u)
            (fun i x ↦ (i == 0) && decide (x.1 = u) || (i == 1) && decide (x.1 = f^[t] u)) =
          typeOf q 3 (fun x y : ↥(segSet t) ↦ Adj_u x.1 y.1)
            (fun i x ↦ (i == 0) && decide (x.1 = u) || (i == 1) && decide (x.1 = f^[t] u)) := by
          have hA : ∀ x y : ↥(segSet t),
              (f x.1 = y.1 ∧ x.1 ≠ f^[t] u) ↔
                (fun a b : ↥(segSet t) ↦ Adj_u a.1 b.1) (Equiv.refl _ x) (Equiv.refl _ y) := by
            intro x y; constructor
            · rintro ⟨hxy, hxt⟩
              refine ⟨hxy, hxt, fun hxt1 ↦ hdisj_step.le_bot ⟨x.2, ?_⟩⟩
              dsimp only [Equiv.refl_apply] at hxt1
              rw [hxt1]; exact self_mem_treeSetBelow f _
            · rintro ⟨hxy, hxt, _⟩; exact ⟨hxy, hxt⟩
          exact typeOf_iso (Equiv.refl ↥(segSet t)) hA q 3
            (fun i x ↦ (i == 0) && decide (x.1 = u) || (i == 1) && decide (x.1 = f^[t] u))
        have h2_adj : typeOf q 3 (fun x y : ↥(treeSetBelow f N (f^[t + 1] u)) ↦ f x.1 = y.1 ∧
          x.1 ≠ f^[t + 1] u)
            (fun i x ↦ (i == 2) && decide (x.1 = f^[t + 1] u)) =
          typeOf q 3 (fun x y : ↥(treeSetBelow f N (f^[t + 1] u)) ↦ Adj_u x.1 y.1)
            (fun i x ↦ (i == 2) && decide (x.1 = f^[t + 1] u)) := by
          have hA : ∀ x y : ↥(treeSetBelow f N (f^[t + 1] u)),
              (f x.1 = y.1 ∧ x.1 ≠ f^[t + 1] u) ↔
                (fun a b : ↥(treeSetBelow f N (f^[t + 1] u)) ↦ Adj_u a.1 b.1)
                  (Equiv.refl _ x) (Equiv.refl _ y) := by
            intro x y; constructor
            · rintro ⟨hxy, hxt1⟩
              refine ⟨hxy, fun hxt ↦ hdisj_step.le_bot ⟨Set.mem_iUnion₂.2 ⟨t, le_rfl, ?_⟩, x.2⟩,
                hxt1⟩
              dsimp only [Equiv.refl_apply] at hxt
              rw [hxt]; exact self_mem_treeSetBelow f _
            · rintro ⟨hxy, _, hxt1⟩; exact ⟨hxy, hxt1⟩
          exact typeOf_iso (Equiv.refl ↥(treeSetBelow f N (f^[t + 1] u))) hA q 3
            (fun i x ↦ (i == 2) && decide (x.1 = f^[t + 1] u))
        have hno12 : ∀ x ∈ segSet t, ∀ y ∈ treeSetBelow f N (f^[t + 1] u), ¬ Adj_u x y := by
          intro x hx y hy ⟨hxy, hxt, _⟩
          simp only [segSet, Set.mem_iUnion, exists_prop] at hx
          obtain ⟨s, hs, hxs⟩ := hx
          obtain ⟨hxs_eq, -⟩ := hno_cross s (t + 1) (by omega) ht1 (by omega) x hxs y hy hxy
          have hst : s = t := by
            by_contra hne
            have hy_mem : y ∈ treeSetBelow f N (f^[s + 1] u) := by
              rw [← hxy, hxs_eq, ← Function.iterate_succ_apply' f s u]
              exact self_mem_treeSetBelow f _
            exact (hdisj_orb (s + 1) (t + 1) (by omega) ht1 (by omega)).le_bot ⟨hy_mem, hy⟩
          exact hxt (hxs_eq.trans (congrArg (fun k ↦ f^[k] u) hst))
        have hno21 : ∀ x ∈ treeSetBelow f N (f^[t + 1] u), ∀ y ∈ segSet t, ¬ Adj_u x y := by
          intro x hx y hy ⟨hxy, _, hxt1⟩
          simp only [segSet, Set.mem_iUnion, exists_prop] at hy
          obtain ⟨s, hs, hys⟩ := hy
          obtain ⟨hxt1', -⟩ := hno_cross (t + 1) s ht1 (by omega) (by omega) x hx y hys hxy
          exact hxt1 hxt1'
        let env_u : Fin 3 → Fin N → Bool := fun i x ↦
          if x ∈ segSet t then (i == 0) && decide (x = u) || (i == 1) && decide (x = f^[t] u)
          else (i == 2) && decide (x = f^[t + 1] u)
        have he1 : (fun i (x : ↥(segSet t)) ↦ env_u i x.1) =
            (fun i (x : ↥(segSet t)) ↦ (i == 0) && decide (x.1 = u) || (i == 1) && decide (x.1 =
              f^[t] u)) := by
          funext i x; simp [env_u, x.2]
        have he2 : (fun i (x : ↥(treeSetBelow f N (f^[t + 1] u))) ↦ env_u i x.1) =
            (fun i (x : ↥(treeSetBelow f N (f^[t + 1] u))) ↦ (i == 2) && decide (x.1 =
              f^[t + 1] u)) := by
          funext i x
          have hnot : x.1 ∉ segSet t := fun h ↦ hdisj_step.le_bot ⟨h, x.2⟩
          simp [env_u, hnot]
        rw [h1_adj, h2_adj, ← he1, ← he2, ← typeOf_subset_union hdisj_step hno12 hno21,
          ← typeOf_addEdges, ← typeOf_relabel]
        have hset_step : segSet t ∪ treeSetBelow f N (f^[t + 1] u) = segSet (t + 1) := by
          ext x
          simp only [segSet, Set.mem_union, Set.mem_iUnion, exists_prop]
          constructor
          · rintro (⟨s, hs, h⟩ | h)
            · exact ⟨s, by omega, h⟩
            · exact ⟨t + 1, le_rfl, h⟩
          · rintro ⟨s, hs, h⟩
            by_cases hst : s = t + 1
            · exact Or.inr (hst ▸ h)
            · exact Or.inl ⟨s, by omega, h⟩
        let e_step : ↥(segSet t ∪ treeSetBelow f N (f^[t + 1] u)) ≃ ↥(segSet (t + 1)) :=
          setEqEquiv hset_step
        have hAdj_step : ∀ x y : ↥(segSet t ∪ treeSetBelow f N (f^[t + 1] u)),
            (Adj_u x.1 y.1 ∨ (env_u 1 x.1 = true ∧ env_u 2 y.1 = true)) ↔
              (f (e_step x).1 = (e_step y).1 ∧ (e_step x).1 ≠ f^[t + 1] u) := by
          intro x y
          simp only [e_step, setEqEquiv_coe]
          dsimp only [Adj_u, env_u]
          constructor
          · rintro (⟨hxy, _, hxt1⟩ | ⟨hx1, hy2⟩)
            · exact ⟨hxy, hxt1⟩
            · have hx_in : x.1 ∈ segSet t := by
                by_contra hnot; simp [hnot] at hx1
              have hy_not : y.1 ∉ segSet t := by
                intro h; simp [h] at hy2
              simp only [hx_in, ↓reduceIte, hy_not] at hx1 hy2
              have hxt : x.1 = f^[t] u := by
                simp only [h10, beq_self_eq_true, Bool.true_and, Bool.false_and,
                  Bool.false_or, decide_eq_true_eq] at hx1
                exact hx1
              have hyt1 : y.1 = f^[t + 1] u := by
                simp only [beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at hy2
                exact hy2
              have hxt1 : x.1 ≠ f^[t + 1] u := fun h ↦ hdisj_step.le_bot ⟨hx_in, by
                rw [h]; exact self_mem_treeSetBelow f _⟩
              exact ⟨by rw [hxt, hyt1, Function.iterate_succ_apply'], hxt1⟩
          · rintro ⟨hxy, hxt1⟩
            by_cases hxt : x.1 = f^[t] u
            · right
              have hx_in : x.1 ∈ segSet t := Set.mem_iUnion₂.2 ⟨t, le_rfl, by
                rw [hxt]; exact self_mem_treeSetBelow f _⟩
              have hyt1 : y.1 = f^[t + 1] u := by rw [← hxy, hxt, Function.iterate_succ_apply']
              have hy_not : y.1 ∉ segSet t := fun h ↦ hdisj_step.le_bot ⟨h, by
                rw [hyt1]; exact self_mem_treeSetBelow f _⟩
              simp only [hx_in, ↓reduceIte, hy_not]
              simp only [hxt, hyt1, h10, beq_self_eq_true, Bool.true_and, Bool.false_and,
                Bool.false_or, decide_true, and_self]
            · left; exact ⟨hxy, hxt, hxt1⟩
        rw [← typeOf_iso e_step hAdj_step q 3]
        congr 1
        funext j x
        simp only [e_step, setEqEquiv_coe]
        dsimp only [env_u]
        have hu_mem : u ∈ segSet t :=
          Set.mem_iUnion₂.2 ⟨0, Nat.zero_le t, self_mem_treeSetBelow f _⟩
        have hft1_not : f^[t + 1] u ∉ segSet t :=
          fun h ↦ hdisj_step.le_bot ⟨h, self_mem_treeSetBelow f _⟩
        have h02 : ((0 : Fin 3) == 2) = false := rfl
        have h20 : ((2 : Fin 3) == 0) = false := rfl
        have h21 : ((2 : Fin 3) == 1) = false := rfl
        by_cases hxin : x.1 ∈ segSet t
        · have hne1 : x.1 ≠ f^[t + 1] u := fun h ↦ hft1_not (h ▸ hxin)
          match hj : j.val with
          | 0 =>
            have hj0 : j = 0 := Fin.ext hj
            subst hj0
            simp only [hxin, ↓reduceIte, beq_self_eq_true, Option.elim_some, Bool.true_and,
              h01, Bool.false_and, Bool.or_false]
            exact decide_eq_decide.2 Iff.rfl
          | 1 =>
            have hj1 : j = 1 := Fin.ext hj
            subst hj1
            simp only [hxin, ↓reduceIte, h10, Bool.false_eq_true, beq_self_eq_true,
              Option.elim_some, h20, h21, Bool.false_and, Bool.false_or, Bool.true_and,
              hne1, decide_false]
          | 2 =>
            have hj2 : j = 2 := Fin.ext hj
            subst hj2
            simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, Option.elim_none, Bool.false_and,
              Bool.false_or]
          | _ + 3 => omega
        · have hneu : x.1 ≠ u := fun h ↦ by rw [← h] at hu_mem; exact hxin hu_mem
          match hj : j.val with
          | 0 =>
            have hj0 : j = 0 := Fin.ext hj
            subst hj0
            simp only [hxin, ↓reduceIte, beq_self_eq_true, Option.elim_some, h02, h01,
              Bool.false_and, Bool.true_and, Bool.or_false, hneu, decide_false]
          | 1 =>
            have hj1 : j = 1 := Fin.ext hj
            subst hj1
            simp only [hxin, ↓reduceIte, h10, Bool.false_eq_true, beq_self_eq_true,
              Option.elim_some, Bool.true_and, Bool.false_and, Bool.false_or]
            exact decide_eq_decide.2 Iff.rfl
          | 2 =>
            have hj2 : j = 2 := Fin.ext hj
            subst hj2
            simp only [h20, h21, Bool.false_eq_true, ↓reduceIte, Option.elim_none, Bool.false_and,
              Bool.false_or]
          | _ + 3 => omega
  -- Apply `hloop` at `rem = N`, `t = 0`.
  dsimp only [orbitComponentType]
  apply hloop N 0 _ hp_pos (by omega)
  rw [treeStep_iterate_eq q f N u, ← typeOf_relabel]
  have hseg0 : segSet 0 = treeSetBelow f N u := by
    ext x; simp [segSet]
  let e0 : ↥(treeSetBelow f N u) ≃ ↥(segSet 0) := setEqEquiv hseg0.symm
  rw [← typeOf_iso e0 (fun _ _ ↦ Iff.rfl) q 3]
  congr 1
  funext j x
  simp only [e0, setEqEquiv_coe]
  have h01' : ((0 : Fin 3) == 1) = false := rfl
  have h02' : ((0 : Fin 3) == 2) = false := rfl
  have h10' : ((1 : Fin 3) == 0) = false := rfl
  have h12' : ((1 : Fin 3) == 2) = false := rfl
  have h20' : ((2 : Fin 3) == 0) = false := rfl
  have h21' : ((2 : Fin 3) == 1) = false := rfl
  match hj : j.val with
  | 0 =>
    have hj0 : j = 0 := Fin.ext hj
    subst hj0
    simp only [h02', Bool.false_eq_true, ↓reduceIte, Option.elim_some, beq_self_eq_true,
      Bool.true_and, h01', Bool.false_and, Bool.or_false, Function.iterate_zero, id_eq]
    exact decide_eq_decide.2 Iff.rfl
  | 1 =>
    have hj1 : j = 1 := Fin.ext hj
    subst hj1
    simp only [h12', h10', Bool.false_eq_true, ↓reduceIte, Option.elim_some, beq_self_eq_true,
      Bool.true_and, Bool.false_and, Bool.false_or, Function.iterate_zero, id_eq]
    exact decide_eq_decide.2 Iff.rfl
  | 2 =>
    have hj2 : j = 2 := Fin.ext hj
    subst hj2
    simp only [beq_self_eq_true, ↓reduceIte, Option.elim_none, h20', h21', Bool.false_and,
      Bool.false_or]
  | _ + 3 => omega

theorem isOrbitMinFin_eq_true_iff {N : ℕ} (f : Fin N → Fin N) (u : Fin N) :
    isOrbitMinFin f u = true ↔
      u ∈ Function.periodicPts f ∧ ∀ t : ℕ, u.val ≤ (f^[t] u).val := by
  simp only [isOrbitMinFin, Bool.and_eq_true, isPeriodicFin_eq_true_iff, List.all_eq_true,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hle⟩
    refine ⟨hu, fun t ↦ ?_⟩
    let p := Function.minimalPeriod f u
    have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hu
    have hp_le : p ≤ N := minimalPeriod_le_fin f u
    have hmod : f^[t] u = f^[t % p] u := by
      conv_lhs => rw [← Nat.div_add_mod t p]
      rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul,
        Function.IsFixedPt.iterate (Function.isPeriodicPt_minimalPeriod f u)]
    rw [hmod]
    exact hle (t % p) (lt_of_lt_of_le (Nat.mod_lt t hp_pos) hp_le)
  · rintro ⟨hu, hle⟩
    exact ⟨hu, fun t _ ↦ hle t⟩

/-- **Main Functional-MSO Assembly Theorem**: for every `f : Fin N → Fin N`,
`assembleFunctionalType q N f` equals the true `MSO1` Hintikka type of the functional digraph
`D_f = (Fin N, {(x, f x)})`. -/
theorem typeOf_functional_eq_assemble (q N : ℕ) (f : Fin N → Fin N) :
    assembleFunctionalType q N f = typeOf q 0 (fun x y : Fin N ↦ f x = y) Fin.elim0 := by
  classical
  dsimp only [assembleFunctionalType]
  have hfold : ∀ (L : List (Fin N)), L.Nodup →
      L.foldl (fun acc u ↦
        if isOrbitMinFin f u then
          disjointUnion q 3 acc
            (orbitComponentType q f ((treeStep q f)^[N] (fun _ ↦ emptyType q 3)) u)
        else acc) (emptyType q 3) =
      typeOf q 3
        (fun x y : ↥(⋃ (u : Fin N) (_ : u ∈ L ∧
          isOrbitMinFin f u = true), orbitCompSet f u) ↦ f x.1 = y.1)
        (fun _ _ ↦ false) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _
      simp only [List.foldl_nil]
      have hE : (⋃ (u : Fin N) (_ : u ∈ ([] : List (Fin N)) ∧ isOrbitMinFin f u = true),
          orbitCompSet f u) = ∅ := by ext x; simp
      exact (typeOf_empty_set (Adj := fun x y : Fin N ↦ f x = y) hE q 3 _).symm
    | append_singleton L u ihL =>
      intro hnd
      have hndL : L.Nodup := hnd.of_append_left
      have hu_notL : u ∉ L := fun huL ↦ by
        rw [List.nodup_append] at hnd
        exact hnd.2.2 u huL u (List.mem_singleton_self u) rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ihL hndL]
      let S₁ : Set (Fin N) := ⋃ (w : Fin N) (_ : w ∈ L ∧ isOrbitMinFin f w = true), orbitCompSet f w
      by_cases hu : isOrbitMinFin f u = true
      · simp only [hu, ↓reduceIte]
        have hu_min := (isOrbitMinFin_eq_true_iff f u).1 hu
        rw [orbitComponentType_eq q f hu_min.1]
        have hdisj : Disjoint S₁ (orbitCompSet f u) := by
          rw [Set.disjoint_left]
          intro x hx1 hx2
          simp only [S₁, orbitCompSet, Set.mem_iUnion, exists_prop] at hx1 hx2
          obtain ⟨w, ⟨hwL, hwmin⟩, sw, -, hxw⟩ := hx1
          obtain ⟨su, -, hxu⟩ := hx2
          have hw_min := (isOrbitMinFin_eq_true_iff f w).1 hwmin
          have hper_w : f^[sw] w ∈ Function.periodicPts f := by
            obtain ⟨m, hm, hpt⟩ := hw_min.1
            exact ⟨m, hm, by
              change f^[m] (f^[sw] w) = f^[sw] w
              rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpt]⟩
          have hper_u : f^[su] u ∈ Function.periodicPts f := by
            obtain ⟨m, hm, hpt⟩ := hu_min.1
            exact ⟨m, hm, by
              change f^[m] (f^[su] u) = f^[su] u
              rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpt]⟩
          rw [mem_treeSetBelow_N_of_periodic f hper_w] at hxw
          rw [mem_treeSetBelow_N_of_periodic f hper_u] at hxu
          obtain ⟨jw, hmw, hjw⟩ := hxw
          obtain ⟨ju, hmu, hju⟩ := hxu
          have hj_eq : jw = ju := by
            by_contra hne
            by_cases hlt : jw < ju
            · exact hmu jw hlt (hjw.symm ▸ hper_w)
            · exact hmw ju (by omega) (hju.symm ▸ hper_u)
          subst hj_eq
          have hsame : f^[sw] w = f^[su] u := hjw.symm.trans hju
          -- `u` and `w` lie on the same periodic orbit, so both are minimum → `u = w`!
          have hu_on_w : ∃ t, f^[t] w = u := by
            obtain ⟨m, hm, hpt⟩ := hu_min.1
            have hle_su : su ≤ m * (su + 1) :=
              Nat.le_trans (Nat.le_succ su) (Nat.le_mul_of_pos_left (su + 1) hm)
            refine ⟨sw + (m * (su + 1) - su), ?_⟩
            rw [Nat.add_comm, Function.iterate_add_apply, hsame, ← Function.iterate_add_apply,
              Nat.sub_add_cancel hle_su, Function.iterate_mul]
            exact Function.IsFixedPt.iterate hpt (su + 1)
          have hw_on_u : ∃ t, f^[t] u = w := by
            obtain ⟨m, hm, hpt⟩ := hw_min.1
            have hle_sw : sw ≤ m * (sw + 1) :=
              Nat.le_trans (Nat.le_succ sw) (Nat.le_mul_of_pos_left (sw + 1) hm)
            refine ⟨su + (m * (sw + 1) - sw), ?_⟩
            rw [Nat.add_comm, Function.iterate_add_apply, ← hsame, ← Function.iterate_add_apply,
              Nat.sub_add_cancel hle_sw, Function.iterate_mul]
            exact Function.IsFixedPt.iterate hpt (sw + 1)
          obtain ⟨t1, ht1⟩ := hu_on_w
          obtain ⟨t2, ht2⟩ := hw_on_u
          have hle1 : w.val ≤ u.val := ht1 ▸ hw_min.2 t1
          have hle2 : u.val ≤ w.val := ht2 ▸ hu_min.2 t2
          have huw : u = w := Fin.ext (by omega)
          exact hu_notL (huw ▸ hwL)
        have hcomp_closed : ∀ v ∈ Function.periodicPts f, ∀ x ∈ orbitCompSet f v,
          f x ∈ orbitCompSet f v := by
          intro v hv x hx
          simp only [orbitCompSet, Set.mem_iUnion, exists_prop] at hx ⊢
          obtain ⟨t, ht, hxt⟩ := hx
          have hper_t : f^[t] v ∈ Function.periodicPts f := by
            obtain ⟨m, hm, hpt⟩ := hv
            exact ⟨m, hm, by
              change f^[m] (f^[t] v) = f^[t] v
              rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpt]⟩
          rw [mem_treeSetBelow_N_of_periodic f hper_t] at hxt
          obtain ⟨j, hmin, hjf⟩ := hxt
          cases j with
          | zero =>
            simp only [Function.iterate_zero, id_eq] at hjf
            subst hjf
            let pv := Function.minimalPeriod f v
            have hpv : 0 < pv := Function.minimalPeriod_pos_of_mem_periodicPts hv
            refine ⟨(t + 1) % pv, Nat.mod_lt _ hpv, ?_⟩
            have hstep : f (f^[t] v) = f^[(t + 1) % pv] v := by
              rw [← Function.iterate_succ_apply' f t v, Nat.succ_eq_add_one]
              conv_lhs => rw [← Nat.div_add_mod (t + 1) pv]
              rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul,
                Function.IsFixedPt.iterate (Function.isPeriodicPt_minimalPeriod f v)]
            rw [hstep]
            exact self_mem_treeSetBelow f _
          | succ j =>
            refine ⟨t, ht, ?_⟩
            rw [mem_treeSetBelow_N_of_periodic f hper_t]
            exact ⟨j, fun r hr ↦ (by
                rw [← Function.iterate_succ_apply f r x]
                exact hmin (r + 1) (by omega)),
              by rw [← Function.iterate_succ_apply f j x]; exact hjf⟩
        have hno12 : ∀ x ∈ S₁, ∀ y ∈ orbitCompSet f u, f x ≠ y := by
          intro x hx y hy hxy
          simp only [S₁, Set.mem_iUnion, exists_prop] at hx
          obtain ⟨w, ⟨hwL, hwmin⟩, hxw⟩ := hx
          have hfx := hcomp_closed w ((isOrbitMinFin_eq_true_iff f w).1 hwmin).1 x hxw
          exact hdisj.le_bot ⟨Set.mem_iUnion₂.2 ⟨w, ⟨hwL, hwmin⟩, hxy ▸ hfx⟩, hy⟩
        have hno21 : ∀ x ∈ orbitCompSet f u, ∀ y ∈ S₁, f x ≠ y := by
          intro x hx y hy hxy
          have hfx := hcomp_closed u hu_min.1 x hx
          exact hdisj.le_bot ⟨hxy ▸ hy, hfx⟩
        have hset_eq : (⋃ (w : Fin N) (_ : w ∈ L ++ [u] ∧
          isOrbitMinFin f w = true), orbitCompSet f w) =
            S₁ ∪ orbitCompSet f u := by
          ext x; simp only [S₁, Set.mem_union, Set.mem_iUnion, List.mem_append,
            List.mem_singleton, exists_prop]
          constructor
          · rintro ⟨w, ⟨hwL | rfl, hwmin⟩, hxw⟩
            · exact Or.inl ⟨w, ⟨hwL, hwmin⟩, hxw⟩
            · exact Or.inr hxw
          · rintro (⟨w, ⟨hwL, hwmin⟩, hxw⟩ | hxu)
            · exact ⟨w, ⟨Or.inl hwL, hwmin⟩, hxw⟩
            · exact ⟨u, ⟨Or.inr rfl, hu⟩, hxu⟩
        let e : ↥(S₁ ∪ orbitCompSet f u) ≃
            ↥(⋃ (w : Fin N) (_ : w ∈ L ++ [u] ∧ isOrbitMinFin f w = true), orbitCompSet f w) :=
          setEqEquiv hset_eq.symm
        rw [← typeOf_iso e (fun _ _ ↦ Iff.rfl) q 3]
        exact (typeOf_subset_union hdisj hno12 hno21 q 3 (fun _ _ ↦ false)).symm
      · have huf : isOrbitMinFin f u = false := by cases h : isOrbitMinFin f u <;> simp_all
        rw [huf]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hset_eq : (⋃ (w : Fin N) (_ : w ∈ L ++ [u] ∧
          isOrbitMinFin f w = true), orbitCompSet f w) = S₁ := by
          ext x; simp only [S₁, Set.mem_iUnion, List.mem_append, List.mem_singleton,
            exists_prop]
          constructor
          · rintro ⟨w, ⟨hwL | rfl, hwmin⟩, hxw⟩
            · exact ⟨w, ⟨hwL, hwmin⟩, hxw⟩
            · exact (hu hwmin).elim
          · rintro ⟨w, ⟨hwL, hwmin⟩, hxw⟩
            exact ⟨w, ⟨Or.inl hwL, hwmin⟩, hxw⟩
        let e : ↥S₁ ≃ ↥(⋃ (w : Fin N) (_ : w ∈ L ++ [u] ∧
          isOrbitMinFin f w = true), orbitCompSet f w) :=
          setEqEquiv hset_eq.symm
        rw [← typeOf_iso e (fun _ _ ↦ Iff.rfl) q 3]
        rfl
  rw [hfold (List.finRange N) (List.nodup_finRange N), ← typeOf_relabel]
  -- Finally, the union over all orbit minima equals `Set.univ : Set (Fin N)`!
  have huniv : (⋃ (u : Fin N) (_ : u ∈ List.finRange N ∧
    isOrbitMinFin f u = true), orbitCompSet f u) =
      Set.univ := by
    ext x
    simp only [Set.mem_iUnion, List.mem_finRange, true_and, exists_prop, Set.mem_univ, iff_true]
    obtain ⟨j, v, -, hv_per, hj_min, hj_eq⟩ := exists_reach_periodic f x
    -- Find the minimum element `u` of the orbit of `v`.
    let pv := Function.minimalPeriod f v
    have hpv : 0 < pv := Function.minimalPeriod_pos_of_mem_periodicPts hv_per
    let orb : Finset (Fin N) := (Finset.range pv).image (fun t ↦ f^[t] v)
    have horb_ne : orb.Nonempty := ⟨v, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hpv, rfl⟩⟩
    let u := orb.min' horb_ne
    have hu_mem : u ∈ orb := Finset.min'_mem orb horb_ne
    obtain ⟨tu, htu, hfu_eq⟩ := Finset.mem_image.1 hu_mem
    have hu_per : u ∈ Function.periodicPts f := by
      rw [← hfu_eq]
      obtain ⟨m, hm, hpt⟩ := hv_per
      exact ⟨m, hm, by
        change f^[m] (f^[tu] v) = f^[tu] v
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hpt]⟩
    have hu_min : isOrbitMinFin f u = true := by
      rw [isOrbitMinFin_eq_true_iff]
      refine ⟨hu_per, fun t ↦ ?_⟩
      have hmem : f^[t] u ∈ orb := by
        rw [← hfu_eq, ← Function.iterate_add_apply]
        have hmod : f^[t + tu] v = f^[(t + tu) % pv] v := by
          conv_lhs => rw [← Nat.div_add_mod (t + tu) pv]
          rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul,
            Function.IsFixedPt.iterate (Function.isPeriodicPt_minimalPeriod f v)]
        rw [hmod]
        exact Finset.mem_image.2 ⟨(t + tu) % pv, Finset.mem_range.2 (Nat.mod_lt _ hpv), rfl⟩
      exact Finset.min'_le orb _ hmem
    -- And `v = f^[s] u` for some `s < Function.minimalPeriod f u`!
    have hv_on_u : ∃ s < Function.minimalPeriod f u, f^[s] u = v := by
      let pu := Function.minimalPeriod f u
      have hpu : 0 < pu := Function.minimalPeriod_pos_of_mem_periodicPts hu_per
      obtain ⟨m, hm, hpt⟩ := hv_per
      let s := (m * (tu + 1) - tu) % pu
      refine ⟨s, Nat.mod_lt _ hpu, ?_⟩
      have hmod : f^[s] u = f^[m * (tu + 1) - tu] u := by
        conv_rhs => rw [← Nat.div_add_mod (m * (tu + 1) - tu) pu]
        rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_mul,
          Function.IsFixedPt.iterate (Function.isPeriodicPt_minimalPeriod f u)]
      have hle_tu : tu ≤ m * (tu + 1) :=
        Nat.le_trans (Nat.le_succ tu) (Nat.le_mul_of_pos_left (tu + 1) hm)
      rw [hmod, ← hfu_eq, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hle_tu, Function.iterate_mul]
      exact Function.IsFixedPt.iterate hpt (tu + 1)
    obtain ⟨s, hs, hsu⟩ := hv_on_u
    refine ⟨u, hu_min, Set.mem_iUnion₂.2 ⟨s, hs, ?_⟩⟩
    rw [hsu, mem_treeSetBelow_N_of_periodic f hv_per]
    exact ⟨j, hj_min, hj_eq⟩
  let e_univ : ↥(⋃ (u : Fin N) (_ : u ∈ List.finRange N ∧
    isOrbitMinFin f u = true), orbitCompSet f u) ≃
      Fin N :=
    (setEqEquiv huniv).trans (Equiv.Set.univ (Fin N))
  rw [← typeOf_iso e_univ (fun _ _ ↦ Iff.rfl) q 0]
  congr 1
  funext i; exact Fin.elim0 i

end PaperLib.FunctionalMSO

