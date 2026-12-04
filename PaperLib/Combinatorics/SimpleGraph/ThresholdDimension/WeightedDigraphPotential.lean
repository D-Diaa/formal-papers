module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Finite.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Potentials on Finite Weighted Directed Graphs

This module establishes the finite weighted-digraph strict potential theorem (Bellman–Ford /
Gallai): on a finite vertex type `W`, a finite list `E` of weighted directed edges `(q, p, w)`
admits a strict potential `pot : W → ℝ` satisfying `w < pot p - pot q` for every `(q, p, w) ∈ E`
whenever every nonempty closed directed walk in `E` has strictly negative total weight. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.IsDirectedWalk`: directed walk predicate along a finite weighted edge list.
* `PaperLib.SimpleGraph.directedWalkWeight`: sum of edge weights along a directed walk.
* `PaperLib.SimpleGraph.directedWalkVertex`: vertex visited at step `k` along a directed walk.

## Main results

* `PaperLib.SimpleGraph.isDirectedWalk_append`: concatenation of directed walks.
* `PaperLib.SimpleGraph.isDirectedWalk_take_drop`: splitting a directed walk at an intermediate
  vertex.
* `PaperLib.SimpleGraph.exists_strict_potential_of_neg_cycles`: strict potential existence under
  strictly negative closed directed walks.

## References

* R. Bellman, *On a routing problem*, Quart. Appl. Math. **16** (1958), 87–90,
  doi:10.1090/qam/102435.
* L. R. Ford, Jr., *Network Flow Theory*, Paper P-923, RAND Corporation, Santa Monica, CA, 1956.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Vol. A, Springer, Berlin,
  2003, Theorem 8.2, ISBN 978-3-540-44389-6.

## Tags

weighted directed graph, potential function, Bellman-Ford, negative cycle, difference constraints
-/

public section

namespace PaperLib.SimpleGraph

/-- A list `l` of weighted directed edges `(q, p, w)` forms a **directed walk** from `s` to `t`
in the edge list `E`. -/
def IsDirectedWalk {W : Type*} (E : List (W × W × ℝ)) :
    W → W → List (W × W × ℝ) → Prop
  | s, t, [] => s = t
  | s, t, e :: es => e ∈ E ∧ e.1 = s ∧ IsDirectedWalk E e.2.1 t es

/-- Characterization of an empty directed walk. -/
@[simp, grind =]
theorem isDirectedWalk_nil {W : Type*} {E : List (W × W × ℝ)} {s t : W} :
    IsDirectedWalk E s t [] ↔ s = t := Iff.rfl

/-- Characterization of a nonempty directed walk. -/
@[simp, grind =]
theorem isDirectedWalk_cons {W : Type*} {E : List (W × W × ℝ)} {s t : W}
    {e : W × W × ℝ} {es : List (W × W × ℝ)} :
    IsDirectedWalk E s t (e :: es) ↔ e ∈ E ∧ e.1 = s ∧ IsDirectedWalk E e.2.1 t es := Iff.rfl

/-- Total edge weight of a list of weighted directed edges. -/
def directedWalkWeight {W : Type*} (l : List (W × W × ℝ)) : ℝ :=
  (l.map fun e ↦ e.2.2).sum

/-- The empty directed walk has weight `0`. -/
@[simp, grind =]
theorem directedWalkWeight_nil {W : Type*} :
    directedWalkWeight ([] : List (W × W × ℝ)) = 0 := by
  simp [directedWalkWeight]

/-- Weight of prepending a single directed edge. -/
@[simp, grind =]
theorem directedWalkWeight_cons {W : Type*} (e : W × W × ℝ) (es : List (W × W × ℝ)) :
    directedWalkWeight (e :: es) = e.2.2 + directedWalkWeight es := by
  simp [directedWalkWeight]

/-- Weight is additive under walk concatenation. -/
@[simp, grind =]
theorem directedWalkWeight_append {W : Type*} (l₁ l₂ : List (W × W × ℝ)) :
    directedWalkWeight (l₁ ++ l₂) = directedWalkWeight l₁ + directedWalkWeight l₂ := by
  simp [directedWalkWeight]

/-- Concatenation of two directed walks sharing an intermediate vertex. -/
theorem isDirectedWalk_append {W : Type*} {E : List (W × W × ℝ)} {s u t : W}
    {l₁ l₂ : List (W × W × ℝ)} (h₁ : IsDirectedWalk E s u l₁) (h₂ : IsDirectedWalk E u t l₂) :
    IsDirectedWalk E s t (l₁ ++ l₂) := by
  induction l₁ generalizing s with
  | nil => rw [isDirectedWalk_nil] at h₁; subst h₁; exact h₂
  | cons e es ih =>
    rcases isDirectedWalk_cons.mp h₁ with ⟨he, hs, htail⟩
    exact isDirectedWalk_cons.mpr ⟨he, hs, ih htail⟩

private lemma isDirectedWalk_mem {W : Type*} {E : List (W × W × ℝ)} {s t : W}
    {l : List (W × W × ℝ)} (h : IsDirectedWalk E s t l) : ∀ e ∈ l, e ∈ E := by
  induction l generalizing s with
  | nil => simp
  | cons e es ih =>
    rcases isDirectedWalk_cons.mp h with ⟨he, _, htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact he
    · exact ih htail x hx'

/-- Vertex reached after `k` steps of a directed edge list starting from `s`. -/
def directedWalkVertex {W : Type*} : W → List (W × W × ℝ) → ℕ → W
  | s, [], _ => s
  | s, _ :: _, 0 => s
  | _, e :: es, k + 1 => directedWalkVertex e.2.1 es k

/-- Any step along the empty edge list stays at the starting vertex. -/
@[simp, grind =]
theorem directedWalkVertex_nil {W : Type*} (s : W) (k : ℕ) :
    directedWalkVertex s [] k = s := by rfl

/-- Step `0` of any directed walk is its starting vertex. -/
@[simp, grind =]
theorem directedWalkVertex_zero {W : Type*} (s : W) (l : List (W × W × ℝ)) :
    directedWalkVertex s l 0 = s := by
  cases l <;> rfl

/-- Stepping once along `e :: es` advances to `e.2.1` and continues along `es`. -/
@[simp, grind =]
theorem directedWalkVertex_cons_succ {W : Type*} (s : W) (e : W × W × ℝ)
    (es : List (W × W × ℝ)) (k : ℕ) :
    directedWalkVertex s (e :: es) (k + 1) = directedWalkVertex e.2.1 es k := by rfl

/-- Splitting a directed walk at step `k ≤ l.length` yields prefix and suffix directed walks
meeting at `directedWalkVertex s l k`. -/
theorem isDirectedWalk_take_drop {W : Type*} {E : List (W × W × ℝ)} {s t : W}
    {l : List (W × W × ℝ)} (h : IsDirectedWalk E s t l) :
    ∀ k ≤ l.length,
      IsDirectedWalk E s (directedWalkVertex s l k) (l.take k) ∧
      IsDirectedWalk E (directedWalkVertex s l k) t (l.drop k) := by
  induction l generalizing s with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0; rw [isDirectedWalk_nil] at h; subst h; simp
  | cons e es ih =>
    rcases isDirectedWalk_cons.mp h with ⟨he, hs, htail⟩
    intro k hk
    cases k with
    | zero => exact ⟨by simp, isDirectedWalk_cons.mpr ⟨he, hs, htail⟩⟩
    | succ k' =>
      have hk' : k' ≤ es.length := by simpa using hk
      obtain ⟨h1, h2⟩ := ih htail k' hk'
      exact ⟨isDirectedWalk_cons.mpr ⟨he, hs, h1⟩, h2⟩

private lemma directedWalkVertex_drop {W : Type*} (s : W) (l : List (W × W × ℝ)) (i j : ℕ) :
    directedWalkVertex (directedWalkVertex s l i) (l.drop i) j =
      directedWalkVertex s l (i + j) := by
  induction l generalizing s i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simpa [Nat.succ_add] using ih e.2.1 i'

private lemma split_walk_at_repeat {W : Type*} {E : List (W × W × ℝ)} {s t : W}
    {l : List (W × W × ℝ)} (h : IsDirectedWalk E s t l) {i j : ℕ}
    (hij : i < j) (hj : j ≤ l.length)
    (heq : directedWalkVertex s l i = directedWalkVertex s l j) :
    ∃ lRem lMid : List (W × W × ℝ),
      IsDirectedWalk E s t lRem ∧
      IsDirectedWalk E (directedWalkVertex s l i) (directedWalkVertex s l i) lMid ∧
      lMid.length = j - i ∧
      lRem.length + lMid.length = l.length ∧
      directedWalkWeight l = directedWalkWeight lRem + directedWalkWeight lMid := by
  obtain ⟨hTakeI, hDropI⟩ := isDirectedWalk_take_drop h i (le_trans hij.le hj)
  have hji : j - i ≤ (l.drop i).length := by simp; omega
  obtain ⟨hMid, hDropJ⟩ := isDirectedWalk_take_drop hDropI (j - i) hji
  have hv : directedWalkVertex (directedWalkVertex s l i) (l.drop i) (j - i) =
      directedWalkVertex s l i := by
    rw [directedWalkVertex_drop, Nat.add_sub_cancel' hij.le, ← heq]
  rw [hv] at hMid hDropJ
  have hdrop : (l.drop i).drop (j - i) = l.drop j := by
    rw [List.drop_drop, Nat.add_sub_cancel' hij.le]
  rw [hdrop] at hDropJ
  refine ⟨l.take i ++ l.drop j, (l.drop i).take (j - i),
    isDirectedWalk_append hTakeI hDropJ, hMid, ?_, ?_, ?_⟩
  · simp; omega
  · simp; omega
  · have hl : l = l.take i ++ ((l.drop i).take (j - i) ++ l.drop j) := by
      conv_lhs => rw [← List.take_append_drop i l]
      congr 1
      conv_lhs => rw [← List.take_append_drop (j - i) (l.drop i)]
      rw [hdrop]
    conv_lhs => rw [hl]
    simp only [directedWalkWeight_append]
    ring

private def walksOfLength {W : Type*} (E : List (W × W × ℝ)) :
    ℕ → List (List (W × W × ℝ))
  | 0 => [[]]
  | k + 1 => (walksOfLength E k).flatMap fun l ↦ E.map fun e ↦ e :: l

private lemma mem_walksOfLength {W : Type*} (E : List (W × W × ℝ)) :
    ∀ {k : ℕ} {l : List (W × W × ℝ)},
      l.length = k → (∀ e ∈ l, e ∈ E) → l ∈ walksOfLength E k
  | 0, [], _, _ => by simp [walksOfLength]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, e :: es, hlen, hmem => by
    simp only [walksOfLength, List.mem_flatMap, List.mem_map]
    refine ⟨es, mem_walksOfLength E (by simpa using hlen)
      (fun x hx ↦ hmem x (List.mem_cons_of_mem e hx)),
      e, hmem e (List.mem_cons_self ..), rfl⟩

private lemma length_eq_of_mem_walksOfLength {W : Type*} {E : List (W × W × ℝ)} :
    ∀ {k : ℕ} {l : List (W × W × ℝ)}, l ∈ walksOfLength E k → l.length = k
  | 0, l, hwl => by
    simp only [walksOfLength, List.mem_singleton] at hwl
    subst hwl
    rfl
  | k + 1, l, hwl => by
    simp only [walksOfLength, List.mem_flatMap, List.mem_map] at hwl
    rcases hwl with ⟨es, hes, e, _, rfl⟩
    simp [length_eq_of_mem_walksOfLength hes]

/-- **Finite weighted-digraph strict potential theorem** (Bellman–Ford):
if every nonempty closed directed walk in a finite edge list `E` over a finite vertex type `W`
has strictly negative weight, then there exists `pot : W → ℝ` satisfying
`w < pot p - pot q` for every edge `(q, p, w) ∈ E`. -/
theorem exists_strict_potential_of_neg_cycles {W : Type*} [Finite W]
    (E : List (W × W × ℝ))
    (hneg : ∀ (v : W) (l : List (W × W × ℝ)),
      l ≠ [] → IsDirectedWalk E v v l → directedWalkWeight l < 0) :
    ∃ pot : W → ℝ, ∀ e ∈ E, e.2.2 < pot e.2.1 - pot e.1 := by
  let _ := Fintype.ofFinite W
  classical
  rcases isEmpty_or_nonempty W with hEmpty | hNe
  · exact ⟨isEmptyElim, fun e _ ↦ isEmptyElim e.1⟩
  let N : ℕ := Fintype.card W
  have hNpos : 0 < N := Fintype.card_pos
  let allLe : Finset (List (W × W × ℝ)) :=
    ((List.range (N + 1)).flatMap (walksOfLength E)).toFinset
  let cycSet : Finset (List (W × W × ℝ)) :=
    allLe.filter fun l ↦ l ≠ [] ∧ ∃ v : W, IsDirectedWalk E v v l
  have hmem_cyc : ∀ l, l ∈ cycSet ↔
      l.length ≤ N ∧ l ≠ [] ∧ ∃ v : W, IsDirectedWalk E v v l := fun l ↦ by
    simp only [cycSet, Finset.mem_filter, allLe, List.mem_toFinset, List.mem_flatMap,
      List.mem_range]
    constructor
    · rintro ⟨⟨k, hk, hwl⟩, hne, hv⟩
      have hlen : l.length = k := length_eq_of_mem_walksOfLength hwl
      exact ⟨by omega, hne, hv⟩
    · rintro ⟨hlen, hne, v, hv⟩
      exact ⟨⟨l.length, by omega, mem_walksOfLength E rfl (isDirectedWalk_mem hv)⟩, hne, v, hv⟩
  obtain ⟨ε, hεpos, hεcyc⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ (v : W) (l : List (W × W × ℝ)), l ≠ [] → l.length ≤ N →
        IsDirectedWalk E v v l → directedWalkWeight l + ε * (l.length : ℝ) < 0 := by
    by_cases hC : cycSet.Nonempty
    · let ratios : Finset ℝ := cycSet.image fun l ↦ (-directedWalkWeight l) / (l.length : ℝ)
      let M : ℝ := ratios.min' (hC.image _)
      have hMpos : 0 < M := by
        obtain ⟨l, hl, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios (hC.image _))
        dsimp only [M]
        rw [← hEq]
        obtain ⟨_, hne, v, hv⟩ := (hmem_cyc l).mp hl
        have hlenPos : (0 : ℝ) < (l.length : ℝ) := by
          exact_mod_cast List.length_pos_of_ne_nil hne
        have hwNeg : directedWalkWeight l < 0 := hneg v l hne hv
        exact div_pos (by linarith) hlenPos
      refine ⟨M / 2, by linarith, fun v l hne hlen hv ↦ ?_⟩
      have hl : l ∈ cycSet := (hmem_cyc l).mpr ⟨hlen, hne, v, hv⟩
      have hMle : M ≤ (-directedWalkWeight l) / (l.length : ℝ) :=
        Finset.min'_le ratios _ (Finset.mem_image_of_mem _ hl)
      have hlenPos : (0 : ℝ) < (l.length : ℝ) := by
        exact_mod_cast List.length_pos_of_ne_nil hne
      have hmul : M * (l.length : ℝ) ≤ -directedWalkWeight l :=
        (le_div_iff₀ hlenPos).mp hMle
      have hwNeg : directedWalkWeight l < 0 := hneg v l hne hv
      nlinarith
    · refine ⟨1, zero_lt_one, fun v l hne hlen hv ↦ ?_⟩
      exfalso
      exact hC ⟨l, (hmem_cyc l).mpr ⟨hlen, hne, v, hv⟩⟩
  have hshift_neg : ∀ (m : ℕ) (v : W) (l : List (W × W × ℝ)),
      l.length = m → l ≠ [] → IsDirectedWalk E v v l →
        directedWalkWeight l + ε * (l.length : ℝ) < 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro v l hlen hne hv
      by_cases hm : m ≤ N
      · exact hεcyc v l hne (hlen ▸ hm) hv
      · have hcardLt : Fintype.card W < Fintype.card (Fin (N + 1)) := by
          simp [N]
        obtain ⟨a, b, hab, heq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt
            (fun k : Fin (N + 1) ↦ directedWalkVertex v l k.1) hcardLt
        wlog hlt : a.1 < b.1 generalizing a b
        · exact this b a hab.symm heq.symm (by omega)
        have hbj : b.1 ≤ l.length := by omega
        obtain ⟨lRem, lMid, hRem, hMid, hMidLen, hSumLen, hSumW⟩ :=
          split_walk_at_repeat hv hlt hbj heq
        have hMidPos : 0 < lMid.length := by omega
        have hRemPos : 0 < lRem.length := by omega
        have h1 := ih lRem.length (by omega) v lRem rfl
          (List.ne_nil_of_length_pos hRemPos) hRem
        have h2 := ih lMid.length (by omega) (directedWalkVertex v l a.1) lMid rfl
          (List.ne_nil_of_length_pos hMidPos) hMid
        have hlenR : (l.length : ℝ) = (lRem.length : ℝ) + (lMid.length : ℝ) := by
          exact_mod_cast hSumLen.symm
        rw [hSumW, hlenR]
        linarith
  let allLt : Finset (List (W × W × ℝ)) :=
    ((List.range N).flatMap (walksOfLength E)).toFinset
  let walkSet (v : W) : Finset (List (W × W × ℝ)) :=
    allLt.filter fun l ↦ ∃ s : W, IsDirectedWalk E s v l
  have hmem_walkSet : ∀ (v : W) (l : List (W × W × ℝ)), l ∈ walkSet v ↔
      l.length < N ∧ ∃ s : W, IsDirectedWalk E s v l := fun v l ↦ by
    simp only [walkSet, Finset.mem_filter, allLt, List.mem_toFinset, List.mem_flatMap,
      List.mem_range]
    constructor
    · rintro ⟨⟨k, hk, hwl⟩, hs⟩
      have hlen : l.length = k := length_eq_of_mem_walksOfLength hwl
      exact ⟨by omega, hs⟩
    · rintro ⟨hlen, s, hs⟩
      exact ⟨⟨l.length, hlen, mem_walksOfLength E rfl (isDirectedWalk_mem hs)⟩, s, hs⟩
  have hwalkSet_ne : ∀ v : W, (walkSet v).Nonempty := fun v ↦
    ⟨[], (hmem_walkSet v []).mpr ⟨hNpos, v, isDirectedWalk_nil.mpr rfl⟩⟩
  let shiftW (l : List (W × W × ℝ)) : ℝ := directedWalkWeight l + ε * (l.length : ℝ)
  let pot (v : W) : ℝ :=
    ((walkSet v).image shiftW).max' ((hwalkSet_ne v).image _)
  refine ⟨pot, fun e he ↦ ?_⟩
  obtain ⟨l, hlMem, hlMax⟩ := Finset.mem_image.mp (Finset.max'_mem ((walkSet e.1).image shiftW)
    ((hwalkSet_ne e.1).image _))
  obtain ⟨hlen, s, hs⟩ := (hmem_walkSet e.1 l).mp hlMem
  have hstep : IsDirectedWalk E e.1 e.2.1 [e] :=
    isDirectedWalk_cons.mpr ⟨he, rfl, isDirectedWalk_nil.mpr rfl⟩
  have hApp : IsDirectedWalk E s e.2.1 (l ++ [e]) := isDirectedWalk_append hs hstep
  have hAppW : shiftW (l ++ [e]) = pot e.1 + e.2.2 + ε := by
    dsimp only [pot]
    rw [← hlMax]
    simp only [shiftW, directedWalkWeight_append, directedWalkWeight_cons, directedWalkWeight_nil,
      List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    ring
  have hpot_ge : ∀ l' : List (W × W × ℝ), l' ∈ walkSet e.2.1 → shiftW l' ≤ pot e.2.1 :=
    fun l' hl' ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem shiftW hl')
  by_cases hltN : (l ++ [e]).length < N
  · have hle := hpot_ge (l ++ [e]) ((hmem_walkSet e.2.1 _).mpr ⟨hltN, s, hApp⟩)
    linarith
  · have hEqN : (l ++ [e]).length = N := by simp at hltN ⊢; omega
    have hcardLt : Fintype.card W < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (N + 1) ↦ directedWalkVertex s (l ++ [e]) k.1) hcardLt
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := by omega
    obtain ⟨i, j, hij, hjle, heq'⟩ :
        ∃ i j : ℕ, i < j ∧ j ≤ (l ++ [e]).length ∧
          directedWalkVertex s (l ++ [e]) i = directedWalkVertex s (l ++ [e]) j := by
      rcases hlt_or with h | h
      · exact ⟨a.1, b.1, h, by omega, heq⟩
      · exact ⟨b.1, a.1, h, by omega, heq.symm⟩
    obtain ⟨lRem, lMid, hRem, hMid, hMidLen, hSumLen, hSumW⟩ :=
      split_walk_at_repeat hApp hij hjle heq'
    have hMidPos : 0 < lMid.length := by omega
    have hMidNeg : shiftW lMid < 0 :=
      hshift_neg lMid.length (directedWalkVertex s (l ++ [e]) i) lMid rfl
        (List.ne_nil_of_length_pos hMidPos) hMid
    have hRemLt : lRem.length < N := by omega
    have hle := hpot_ge lRem ((hmem_walkSet e.2.1 lRem).mpr ⟨hRemLt, s, hRem⟩)
    have hSumShift : shiftW (l ++ [e]) = shiftW lRem + shiftW lMid := by
      have hlenR : ((l ++ [e]).length : ℝ) = (lRem.length : ℝ) + (lMid.length : ℝ) := by
        exact_mod_cast hSumLen.symm
      dsimp only [shiftW]
      rw [hSumW, hlenR]
      ring
    linarith

end PaperLib.SimpleGraph
