/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Dimension.Product
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Extension.Linear
import Mathlib.Tactic.FinCases

/-!
# Critical Pairs, Alternating Cycles, and Graph Incidence Posets

This module develops critical-pair order-dimension theory and vertex–edge incidence posets of
simple graphs in `namespace PaperLib.Order.Dimension` unconditionally under standard Lean axioms:

1. **Critical pairs and alternating cycles**: characterization of finite Dushnik–Miller realizers
   via critical pairs, the Trotter–Moore alternating-cycle criterion for simultaneous reversibility,
   and the critical-pair partition criterion for finite order dimension.
2. **Standard examples**: alternating-cycle proof that `posetDim (StandardExample n) = n` for
   `2 ≤ n`.
3. **Graph incidence posets**: the height-`2` vertex–edge incidence poset `IncidencePoset G` of a
   simple graph `G`, functoriality along injective graph homomorphisms, monotonicity under spanning
   subgraphs, copies, induced subgraphs, and isomorphisms, and Schnyder's vertex-order criterion
   for `posetDim (IncidencePoset G) ≤ d`.
4. **Nonplanar obstructions**: exact incidence poset dimension `4` for `K_5` and `K_{3,3}`.

## Main definitions

* `PaperLib.Order.Dimension.IsCriticalPair`: critical pairs `(x, y)` in a partial order `P`.
* `PaperLib.Order.Dimension.IsAlternatingCycle`: alternating cycles of length `k ≥ 2` in
  `S ⊆ P × P`.
* `PaperLib.Order.Dimension.IncidencePoset`: the vertex–edge incidence poset `V ⊕ G.edgeSet` of a
  simple graph `G : SimpleGraph V`, with `equivSum`, `PartialOrder`, decidable order/equality,
  finiteness, and `orderEmbeddingOfHom`.

## Main results

* `PaperLib.Order.Dimension.isRealizer_iff_reverses_criticalPairs`: a nonempty family of linear
  extensions of a finite partial order is a realizer iff it reverses every critical pair.
* `PaperLib.Order.Dimension.simultaneouslyReversible_iff_no_alternatingCycle`: the Trotter–Moore
  theorem characterizing simultaneous reversibility by absence of alternating cycles.
* `PaperLib.Order.Dimension.posetDim_le_iff_criticalPairs_partition_alternatingCycleFree`:
  critical-pair partition characterization of finite order dimension.
* `PaperLib.Order.Dimension.standardExampleSn_orderDimension_exactN`: exact dimension
  `posetDim (StandardExample n) = n` (`2 ≤ n`).
* `PaperLib.Order.Dimension.IncidencePoset.posetDim_le_of_le`,
  `PaperLib.Order.Dimension.IncidencePoset.posetDim_le_of_copy`,
  `PaperLib.Order.Dimension.IncidencePoset.posetDim_induce_le`,
  `PaperLib.Order.Dimension.IncidencePoset.posetDim_congr`: monotonicity and invariance of
  incidence poset dimension.
* `PaperLib.Order.Dimension.IncidencePoset.posetDim_le_iff_vertexOrders`: Schnyder's vertex-order
  characterization of `posetDim (IncidencePoset G) ≤ d` (`1 ≤ d`).
* `PaperLib.Order.Dimension.four_le_posetDim_incidencePoset_completeGraph_fin5`,
  `PaperLib.Order.Dimension.posetDim_incidencePoset_completeGraph_fin5`,
  `PaperLib.Order.Dimension.four_le_posetDim_incidencePoset_completeBipartiteGraph_fin3`,
  `PaperLib.Order.Dimension.posetDim_incidencePoset_completeBipartiteGraph_fin3`: exact incidence
  poset dimension `4` for `K_5` and `K_{3,3}`.

## References

* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Ch. 1 & Ch. 2, doi:10.1017/cbo9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1 & Ch.
  4, doi:10.1007/978-3-662-70107-2.
* D. Kelly and W. T. Trotter, Jr., *Dimension theory for ordered sets*, in *Ordered Sets (Banff,
  1981)*, NATO Adv. Study Inst. Ser. C, vol. 83 (1982), pp. 171–211.

## Tags

order dimension, critical pair, alternating cycle, incidence poset, Schnyder criterion
-/

public section

namespace PaperLib.Order.Dimension

open _root_.Order SimpleGraph

/-! ### 1. Critical Pairs and Alternating-Cycle Characterization -/

section CriticalPairs

/-- An ordered pair `(x, y)` in a partial order `P` is a **critical pair** if `x` and `y` are
incomparable, every strict predecessor of `x` lies strictly below `y`, and every strict successor of
`y` lies strictly above `x`. -/
@[expose] def IsCriticalPair {P : Type*} [PartialOrder P] (x y : P) : Prop :=
  ¬ x ≤ y ∧ ¬ y ≤ x ∧ (∀ z : P, z < x → z < y) ∧ (∀ w : P, y < w → x < w)

/-- Definitional unfolding of `IsCriticalPair`. -/
theorem isCriticalPair_def {P : Type*} [PartialOrder P] (x y : P) :
    IsCriticalPair x y =
      (¬ x ≤ y ∧ ¬ y ≤ x ∧ (∀ z : P, z < x → z < y) ∧ (∀ w : P, y < w → x < w)) :=
  rfl

/-- Characterization of `IsCriticalPair`. -/
theorem isCriticalPair_iff {P : Type*} [PartialOrder P] {x y : P} :
    IsCriticalPair x y ↔
      ¬ x ≤ y ∧ ¬ y ≤ x ∧ (∀ z : P, z < x → z < y) ∧ (∀ w : P, y < w → x < w) :=
  Iff.rfl

/-- First component of a critical pair `(x, y)` is not below the second (`¬ x ≤ y`). -/
theorem IsCriticalPair.not_le {P : Type*} [PartialOrder P] {x y : P}
    (h : IsCriticalPair x y) : ¬ x ≤ y :=
  h.1

/-- Second component of a critical pair `(x, y)` is not below the first (`¬ y ≤ x`). -/
theorem IsCriticalPair.not_ge {P : Type*} [PartialOrder P] {x y : P}
    (h : IsCriticalPair x y) : ¬ y ≤ x :=
  h.2.1

/-- Every strict predecessor of `x` lies strictly below `y` for a critical pair `(x, y)`. -/
theorem IsCriticalPair.lt_of_lt_left {P : Type*} [PartialOrder P] {x y z : P}
    (h : IsCriticalPair x y) (hz : z < x) : z < y :=
  h.2.2.1 z hz

/-- Every strict successor of `y` lies strictly above `x` for a critical pair `(x, y)`. -/
theorem IsCriticalPair.lt_of_lt_right {P : Type*} [PartialOrder P] {x y w : P}
    (h : IsCriticalPair x y) (hw : y < w) : x < w :=
  h.2.2.2 w hw

private lemma exists_criticalPair_sandwich {P : Type*} [PartialOrder P] [Finite P]
    {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x) :
    ∃ x' y' : P, x' ≤ x ∧ y ≤ y' ∧ IsCriticalPair x' y' := by
  classical
  let _ := Fintype.ofFinite P
  -- Step 1: Choose a minimal element `x' ≤ x` with `¬ x' ≤ y`.
  let A : Finset P := Finset.univ.filter (fun u ↦ u ≤ x ∧ ¬ u ≤ y)
  obtain ⟨x', hx'A, hx'min⟩ := A.exists_min_image (fun u ↦ (Finset.univ.filter (· < u)).card)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩⟩
  obtain ⟨hx'le, hx'nle⟩ := (Finset.mem_filter.mp hx'A).2
  have hnyx' : ¬ y ≤ x' := fun h ↦ hyx (h.trans hx'le)
  have hdown : ∀ z : P, z < x' → z < y := fun z hzx' ↦ by
    have hz_le_y : z ≤ y := by
      by_contra hzn
      have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx'.le.trans hx'le, hzn⟩
      have hss : Finset.univ.filter (· < z) ⊂ Finset.univ.filter (· < x') := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.trans hzx'
        · have hzmem : z ∈ Finset.univ.filter (· < x') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx'⟩
          rw [← heq, Finset.mem_filter] at hzmem; exact lt_irrefl z hzmem.2
      exact (Finset.card_lt_card hss).not_ge (hx'min z hzA)
    exact (eq_or_lt_of_le hz_le_y).elim (fun h ↦ (hnyx' (h ▸ hzx'.le)).elim) id
  -- Step 2: Choose a maximal element `y' ≥ y` with `¬ x' ≤ y'`.
  let B : Finset P := Finset.univ.filter (fun v ↦ y ≤ v ∧ ¬ x' ≤ v)
  obtain ⟨y', hy'B, hy'max⟩ := B.exists_min_image (fun v ↦ (Finset.univ.filter (v < ·)).card)
    ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hx'nle⟩⟩
  obtain ⟨hyy', hx'ny'⟩ := (Finset.mem_filter.mp hy'B).2
  have hny'x' : ¬ y' ≤ x' := fun h ↦ hyx ((hyy'.trans h).trans hx'le)
  refine ⟨x', y', hx'le, hyy', hx'ny', hny'x', fun z hz ↦ (hdown z hz).trans_le hyy', fun w hw ↦ ?_⟩
  have hx'w : x' ≤ w := by
    by_contra hx'nw
    have hwB : w ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyy'.trans hw.le, hx'nw⟩
    have hss : Finset.univ.filter (w < ·) ⊂ Finset.univ.filter (y' < ·) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun heq ↦ ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact hw.trans ht
      · have hwmem : w ∈ Finset.univ.filter (y' < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
        rw [← heq, Finset.mem_filter] at hwmem; exact lt_irrefl w hwmem.2
    exact (Finset.card_lt_card hss).not_ge (hy'max w hwB)
  exact (eq_or_lt_of_le hx'w).elim (fun h ↦ (hny'x' (h ▸ hw.le)).elim) id

/-- A nonempty family `L` of linear extensions of a finite partial order `P` is a realizer if and
only if every critical pair `(x, y)` of `P` is reversed (`L i y x`) in some coordinate `i`. -/
theorem isRealizer_iff_reverses_criticalPairs {P : Type*} [PartialOrder P] [Finite P]
    {ι : Type*} [Nonempty ι] {L : ι → P → P → Prop}
    (hL : ∀ i, IsLinearOrder P (L i) ∧ (· ≤ ·) ≤ L i) :
    IsRealizer L ↔ ∀ x y : P, IsCriticalPair x y → ∃ i : ι, L i y x := by
  refine ⟨fun hr x y hcrit ↦ ?_, fun hrev ↦ ?_⟩
  · obtain ⟨i, hi, _⟩ := hr.exists_swap_of_not_le hcrit.not_le
    exact ⟨i, hi⟩
  · refine ⟨hL, fun x y ↦ ⟨fun hxy i ↦ (hL i).2 x y hxy, fun hall ↦ ?_⟩⟩
    by_contra hxy
    by_cases hyx : y ≤ x
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have heq : x = y := (hL i₀).1.antisymm x y (hall i₀) ((hL i₀).2 y x hyx)
      exact hxy (le_of_eq heq)
    · obtain ⟨x', y', hx'x, hyy', hcrit⟩ := exists_criticalPair_sandwich hxy hyx
      obtain ⟨i, hi⟩ := hrev x' y' hcrit
      have hyx_L : L i y x :=
        (hL i).1.trans y y' x ((hL i).2 y y' hyy')
          ((hL i).1.trans y' x' x hi ((hL i).2 x' x hx'x))
      have heq : x = y := (hL i).1.antisymm x y (hall i) hyx_L
      exact hxy (le_of_eq heq)

/-- An **alternating cycle** of length `k ≥ 2` in a set of ordered pairs `S : Set (P × P)` is a
map `c : Fin k → P × P` taking values in `S` such that `(c i).1 ≤ (c (i + 1 mod k)).2` for every
`i : Fin k`. -/
@[expose] def IsAlternatingCycle {P : Type*} [LE P] (S : Set (P × P)) {k : ℕ}
    (c : Fin k → P × P) : Prop :=
  2 ≤ k ∧ (∀ i : Fin k, c i ∈ S) ∧
    ∀ i : Fin k, (c i).1 ≤ (c ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ i.pos⟩).2

/-- Definitional unfolding of `IsAlternatingCycle`. -/
theorem isAlternatingCycle_def {P : Type*} [LE P] (S : Set (P × P)) {k : ℕ}
    (c : Fin k → P × P) :
    IsAlternatingCycle S c = (2 ≤ k ∧ (∀ i : Fin k, c i ∈ S) ∧
      ∀ i : Fin k, (c i).1 ≤ (c ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ i.pos⟩).2) :=
  rfl

/-- Characterization of `IsAlternatingCycle`. -/
theorem isAlternatingCycle_iff {P : Type*} [LE P] {S : Set (P × P)} {k : ℕ}
    {c : Fin k → P × P} :
    IsAlternatingCycle S c ↔ 2 ≤ k ∧ (∀ i : Fin k, c i ∈ S) ∧
      ∀ i : Fin k, (c i).1 ≤ (c ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ i.pos⟩).2 :=
  Iff.rfl

/-- Length lower bound `2 ≤ k` of an alternating cycle `c : Fin k → P × P`. -/
theorem IsAlternatingCycle.two_le {P : Type*} [LE P] {S : Set (P × P)} {k : ℕ}
    {c : Fin k → P × P} (h : IsAlternatingCycle S c) : 2 ≤ k :=
  h.1

/-- Every entry `c i` of an alternating cycle belongs to `S`. -/
theorem IsAlternatingCycle.mem {P : Type*} [LE P] {S : Set (P × P)} {k : ℕ}
    {c : Fin k → P × P} (h : IsAlternatingCycle S c) (i : Fin k) : c i ∈ S :=
  h.2.1 i

/-- Cyclic step inequality `(c i).1 ≤ (c (i + 1 mod k)).2` of an alternating cycle. -/
theorem IsAlternatingCycle.le_succ {P : Type*} [LE P] {S : Set (P × P)} {k : ℕ}
    {c : Fin k → P × P} (h : IsAlternatingCycle S c) (i : Fin k) :
    (c i).1 ≤ (c ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ i.pos⟩).2 :=
  h.2.2 i

private lemma not_le_of_altCycle {P : Type*} [PartialOrder P] {S : Set (P × P)}
    {L : P → P → Prop} (hlin : IsLinearOrder P L) (hle : (· ≤ ·) ≤ L)
    (hrev : ∀ p ∈ S, L p.2 p.1 ∧ ¬ L p.1 p.2) {k : ℕ} (c : Fin k → P × P)
    (hc : IsAlternatingCycle S c) : False := by
  have h2 : 2 ≤ k := hc.two_le
  have hstep : ∀ i : Fin k,
      L (c i).2 (c ⟨((i : ℕ) + 1) % k, Nat.mod_lt _ i.pos⟩).2 := fun i ↦
    hlin.trans _ _ _ (hrev _ (hc.mem i)).1 (hle _ _ (hc.le_succ i))
  have hreach : ∀ t : ℕ, t ≤ k →
      L (c ⟨0, by omega⟩).2 (c ⟨t % k, Nat.mod_lt _ (by omega)⟩).2 := by
    intro t ht
    induction t with
    | zero => simp [hlin.refl]
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      have hnxt := hstep ⟨t % k, Nat.mod_lt _ (by omega)⟩
      have hmod : (t % k + 1) % k = (t + 1) % k := by simp [Nat.add_mod]
      have hfin : (⟨(t % k + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
          ⟨(t + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
      rw [hfin] at hnxt
      exact hlin.trans _ _ _ ih' hnxt
  have hloop := hreach (k - 1) (by omega)
  have hk1 : (k - 1) % k = k - 1 := Nat.mod_eq_of_lt (by omega)
  have hlast := hle _ _ (hc.le_succ ⟨k - 1, by omega⟩)
  have hmod0 : ((k - 1) + 1) % k = 0 := by
    rw [show k - 1 + 1 = k by omega, Nat.mod_self]
  have hfin0 : (⟨(k - 1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ :=
    Fin.ext hmod0
  have hfin1 : (⟨(k - 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext hk1
  rw [hfin0] at hlast
  rw [hfin1] at hloop
  exact (hrev _ (hc.mem ⟨k - 1, by omega⟩)).2 (hlin.trans _ _ _ hlast hloop)

private def AltChain {P : Type*} [PartialOrder P] (S : Set (P × P)) (x y : P) : Prop :=
  ∃ (ps : List (P × P)) (h : ps ≠ []),
    (∀ p ∈ ps, p ∈ S) ∧ x ≤ (ps.head h).2 ∧
      List.IsChain (fun a b ↦ a.1 ≤ b.2) ps ∧ (ps.getLast h).1 ≤ y

private def altOrder {P : Type*} [PartialOrder P] (S : Set (P × P)) (x y : P) : Prop :=
  x ≤ y ∨ AltChain S x y

private lemma altChain_append {P : Type*} [PartialOrder P] {S : Set (P × P)}
    {x y z : P} (h1 : AltChain S x y) (h2 : AltChain S y z) : AltChain S x z := by
  obtain ⟨ps₁, hne₁, hS₁, hhd₁, hch₁, hlt₁⟩ := h1
  obtain ⟨ps₂, hne₂, hS₂, hhd₂, hch₂, hlt₂⟩ := h2
  have hne : ps₁ ++ ps₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne₁ _
  refine ⟨ps₁ ++ ps₂, hne, fun p hp ↦ ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hp with hp1 | hp2
    · exact hS₁ p hp1
    · exact hS₂ p hp2
  · rw [List.head_append_of_ne_nil hne₁]
    exact hhd₁
  · exact hch₁.append hch₂ fun a ha b hb ↦ by
      rw [List.getLast?_eq_some_getLast hne₁] at ha
      rw [List.head?_eq_some_head hne₂] at hb
      injection ha with ha'; injection hb with hb'
      subst ha'; subst hb'
      exact hlt₁.trans hhd₂
  · rw [List.getLast_append_of_ne_nil _ hne₂]
    exact hlt₂

private lemma altOrder_trans {P : Type*} [PartialOrder P] {S : Set (P × P)}
    {x y z : P} (hxy : altOrder S x y) (hyz : altOrder S y z) : altOrder S x z := by
  rcases hxy with h1 | ⟨ps₁, hne₁, hS₁, hhd₁, hch₁, hlt₁⟩
  · rcases hyz with h2 | ⟨ps₂, hne₂, hS₂, hhd₂, hch₂, hlt₂⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inr ⟨ps₂, hne₂, hS₂, h1.trans hhd₂, hch₂, hlt₂⟩
  · rcases hyz with h2 | h2
    · exact Or.inr ⟨ps₁, hne₁, hS₁, hhd₁, hch₁, hlt₁.trans h2⟩
    · exact Or.inr (altChain_append ⟨ps₁, hne₁, hS₁, hhd₁, hch₁, hlt₁⟩ h2)

private lemma exists_altCycle_of_altChain_self {P : Type*} [PartialOrder P] {S : Set (P × P)}
    (hS : ∀ p ∈ S, ¬ p.1 ≤ p.2) {x : P} (h : AltChain S x x) :
    ∃ (k : ℕ) (c : Fin k → P × P), IsAlternatingCycle S c := by
  obtain ⟨ps, hne, hmem, hhd, hch, hlt⟩ := h
  have hlen : ps.length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
  rcases Nat.lt_trichotomy ps.length 1 with h0 | h1 | h2
  · omega
  · obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [List.head_cons, List.getLast_singleton] at hhd hlt
    exact (hS p (hmem p (List.mem_singleton_self p)) (hlt.trans hhd)).elim
  · refine ⟨ps.length, fun i ↦ ps[i], h2, fun i ↦ hmem _ (List.getElem_mem ..), fun i ↦ ?_⟩
    by_cases hi : (i : ℕ) + 1 < ps.length
    · have hmod : ((i : ℕ) + 1) % ps.length = (i : ℕ) + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod]
      exact (List.isChain_iff_getElem.mp hch) (i : ℕ) hi
    · have hilast : (i : ℕ) = ps.length - 1 := by omega
      have hmod : ((i : ℕ) + 1) % ps.length = 0 := by
        rw [hilast, show ps.length - 1 + 1 = ps.length by omega, Nat.mod_self]
      simp only [hmod]
      have hlast_eq : ps[(i : ℕ)] = ps.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      have hhead_eq : ps[0] = ps.head hne := (List.head_eq_getElem_zero hne).symm
      change ps[(i : ℕ)].1 ≤ ps[0].2
      rw [hlast_eq, hhead_eq]
      exact hlt.trans hhd

/-- **Trotter–Moore Theorem**: a set `S` of pairs `(x, y)` with `x ≰ y` is simultaneously
reversible by a linear extension of `P` if and only if `S` admits no alternating cycle. -/
theorem simultaneouslyReversible_iff_no_alternatingCycle {P : Type*} [PartialOrder P]
    {S : Set (P × P)} (hS : ∀ p ∈ S, ¬ p.1 ≤ p.2) :
    (∃ L : P → P → Prop, IsLinearOrder P L ∧ (· ≤ ·) ≤ L ∧
        ∀ p ∈ S, L p.2 p.1 ∧ ¬ L p.1 p.2) ↔
      ¬ ∃ (k : ℕ) (c : Fin k → P × P), IsAlternatingCycle S c := by
  constructor
  · rintro ⟨L, hlin, hle, hrev⟩ ⟨k, c, hc⟩
    exact not_le_of_altCycle hlin hle hrev c hc
  · intro hno
    -- Step 1: Close `(· ≤ ·)` together with reversed pairs of `S` into a partial order.
    have hpart : IsPartialOrder P (altOrder S) :=
      { refl := fun _ ↦ Or.inl le_rfl
        trans := fun _ _ _ ↦ altOrder_trans
        antisymm := fun x y hxy hyx ↦ by
          rcases hxy with h1 | ⟨ps, hne, hmem, hhd, hch, hlt⟩
          · rcases hyx with h2 | ⟨ps, hne, hmem, hhd, hch, hlt⟩
            · exact le_antisymm h1 h2
            · exact (hno (exists_altCycle_of_altChain_self hS
                ⟨ps, hne, hmem, h1.trans hhd, hch, hlt⟩)).elim
          · rcases hyx with h2 | h2
            · exact (hno (exists_altCycle_of_altChain_self hS
                ⟨ps, hne, hmem, hhd, hch, hlt.trans h2⟩)).elim
            · exact (hno (exists_altCycle_of_altChain_self hS
                (altChain_append ⟨ps, hne, hmem, hhd, hch, hlt⟩ h2))).elim }
    -- Step 2: Apply Szpilrajn's theorem (`extend_partialOrder`) to reverse every pair in `S`.
    obtain ⟨L, hlin, hleR⟩ := extend_partialOrder (altOrder S)
    refine ⟨L, hlin, fun x y hxy ↦ hleR x y (Or.inl hxy), fun p hp ↦ ?_⟩
    have hpL : L p.2 p.1 := hleR p.2 p.1 <| Or.inr ⟨[p], List.cons_ne_nil p [],
      fun q hq ↦ (List.mem_singleton.mp hq) ▸ hp, le_rfl, List.isChain_singleton p, le_rfl⟩
    exact ⟨hpL, fun h12 ↦ hS p hp (le_of_eq (hlin.antisymm p.1 p.2 h12 hpL))⟩

/-- A finite partial order `P` has dimension at most `d` (`1 ≤ d`) if and only if its critical
pairs can be covered by `d` sets `S : Fin d → Set (P × P)` of non-`≤`-pairs each admitting no
alternating cycle. -/
theorem posetDim_le_iff_criticalPairs_partition_alternatingCycleFree
    {P : Type*} [PartialOrder P] [Finite P] {d : ℕ} (hd : 1 ≤ d) :
    posetDim P ≤ d ↔
      ∃ S : Fin d → Set (P × P),
        (∀ x y : P, IsCriticalPair x y → ∃ i : Fin d, (x, y) ∈ S i) ∧
        ∀ i : Fin d, (∀ p ∈ S i, ¬ p.1 ≤ p.2) ∧
          ¬ ∃ (k : ℕ) (c : Fin k → P × P), IsAlternatingCycle (S i) c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [posetDim_le_iff_exists_isRealizer]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun i ↦ {p : P × P | ¬ p.1 ≤ p.2 ∧ L i p.2 p.1}, ?_, fun i ↦ ⟨fun _ h ↦ h.1, ?_⟩⟩
    · intro x y hcrit
      obtain ⟨i, hi, _⟩ := hL.exists_swap_of_not_le hcrit.not_le
      exact ⟨i, hcrit.not_le, hi⟩
    · exact ((simultaneouslyReversible_iff_no_alternatingCycle (P := P)
        (S := {p | ¬ p.1 ≤ p.2 ∧ L i p.2 p.1}) (fun _ h ↦ h.1)).mp
        ⟨L i, hL.isLinearOrder i, fun _ _ ↦ hL.le_of_le i, fun p hp ↦
          ⟨hp.2, fun h12 ↦ hp.1 (le_of_eq ((hL.isLinearOrder i).antisymm _ _ h12 hp.2))⟩⟩)
  · rintro ⟨S, hcov, hfree⟩
    have hL := fun i : Fin d ↦
      ((simultaneouslyReversible_iff_no_alternatingCycle (hS := (hfree i).1)).mpr (hfree i).2)
    choose L hlin hle hrev using hL
    refine ⟨L, (isRealizer_iff_reverses_criticalPairs (fun i ↦ ⟨hlin i, hle i⟩)).mpr ?_⟩
    intro x y hcrit
    obtain ⟨i, hi⟩ := hcov x y hcrit
    exact ⟨i, (hrev i (x, y) hi).1⟩

end CriticalPairs

/-! ### 2. Standard Examples via Alternating Cycles -/

section StandardExample

/-- **Standard Example Dimension**: for `2 ≤ n`, the alternating-cycle lower bound and
standard realizer give `posetDim (StandardExample n) = n`. -/
theorem standardExampleSn_orderDimension_exactN {n : ℕ} (hn : 2 ≤ n) :
    posetDim (StandardExample n) = n := by
  have hlow : n ≤ posetDim (StandardExample n) := by
    set d := posetDim (StandardExample n)
    have : NeZero n := ⟨by omega⟩
    have hd : 1 ≤ d := Nat.succ_le_of_lt (posetDim_pos_iff.mpr inferInstance)
    obtain ⟨S, hcov, hfree⟩ :=
      (posetDim_le_iff_criticalPairs_partition_alternatingCycleFree hd).mp le_rfl
    have hcrit : ∀ i : Fin n,
        IsCriticalPair (StandardExample.atom i) (StandardExample.coatom i) :=
      fun i ↦ ⟨by simp [StandardExample.atom_le_coatom_iff],
        StandardExample.not_coatom_le_atom i i,
        fun z hz ↦ False.elim (by
          rcases StandardExample.eq_atom_or_coatom z with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact StandardExample.not_atom_lt_atom j i hz
          · exact StandardExample.not_coatom_lt_atom j i hz),
        fun w hw ↦ False.elim (by
          rcases StandardExample.eq_atom_or_coatom w with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · exact StandardExample.not_coatom_lt_atom i j hw
          · exact StandardExample.not_coatom_lt_coatom i j hw)⟩
    have hmap : ∀ i : Fin n, ∃ c : Fin d,
        (StandardExample.atom i, StandardExample.coatom i) ∈ S c := fun i ↦ hcov _ _ (hcrit i)
    choose f hf using hmap
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hc : IsAlternatingCycle (S (f i)) (fun t : Fin 2 ↦
          if t = 0 then (StandardExample.atom i, StandardExample.coatom i)
          else (StandardExample.atom j, StandardExample.coatom j)) := by
        refine ⟨le_rfl, fun t ↦ by fin_cases t; exacts [hf i, hij ▸ hf j], fun t ↦ ?_⟩
        fin_cases t
        · simp [StandardExample.atom_le_coatom_iff, hne]
        · simp [StandardExample.atom_le_coatom_iff, Ne.symm hne]
      exact (hfree (f i)).2 ⟨2, _, hc⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  exact le_antisymm (_root_.Order.posetDim_standardExample hn).le hlow

end StandardExample

/-! ### 3. Graph Incidence Posets and Schnyder's Vertex-Order Criterion -/

section IncidencePoset

/-- The **vertex–edge incidence poset** of a simple graph `G : SimpleGraph V`: vertices `v : V`
and edges `e : G.edgeSet`, ordered by `vertex v < edge e ↔ v ∈ (e : Sym2 V)`. -/
inductive IncidencePoset {V : Type*} (G : SimpleGraph V)
  /-- Minimal-layer element corresponding to a vertex `v : V`. -/
  | vertex : V → IncidencePoset G
  /-- Maximal-layer element corresponding to an edge `e : G.edgeSet`. -/
  | edge : G.edgeSet → IncidencePoset G

namespace IncidencePoset

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Equivalence between `IncidencePoset G` and the disjoint sum `V ⊕ G.edgeSet`. -/
@[expose] def equivSum (G : SimpleGraph V) : IncidencePoset G ≃ V ⊕ G.edgeSet where
  toFun
    | vertex v => Sum.inl v
    | edge e => Sum.inr e
  invFun
    | Sum.inl v => vertex v
    | Sum.inr e => edge e
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Evaluation of `equivSum G` on a vertex element. -/
@[simp]
theorem equivSum_vertex (v : V) : equivSum G (vertex v) = Sum.inl v := rfl

/-- Evaluation of `equivSum G` on an edge element. -/
@[simp]
theorem equivSum_edge (e : G.edgeSet) : equivSum G (edge e) = Sum.inr e := rfl

/-- Evaluation of `(equivSum G).symm` on `Sum.inl v`. -/
@[simp]
theorem equivSum_symm_inl (v : V) : (equivSum G).symm (Sum.inl v) = vertex v := rfl

/-- Evaluation of `(equivSum G).symm` on `Sum.inr e`. -/
@[simp]
theorem equivSum_symm_inr (e : G.edgeSet) : (equivSum G).symm (Sum.inr e) = edge e := rfl

/-- Injectivity of the vertex constructor `IncidencePoset.vertex`. -/
theorem vertex_inj {u v : V} : (vertex u : IncidencePoset G) = vertex v ↔ u = v :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ rfl⟩

/-- Injectivity of the edge constructor `IncidencePoset.edge`. -/
theorem edge_inj {e₁ e₂ : G.edgeSet} : (edge e₁ : IncidencePoset G) = edge e₂ ↔ e₁ = e₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ rfl⟩

/-- Vertex and edge constructors of `IncidencePoset G` are disjoint. -/
@[simp]
theorem vertex_ne_edge (v : V) (e : G.edgeSet) : (vertex v : IncidencePoset G) ≠ edge e :=
  fun h ↦ by cases h

/-- Edge and vertex constructors of `IncidencePoset G` are disjoint. -/
@[simp]
theorem edge_ne_vertex (e : G.edgeSet) (v : V) : (edge e : IncidencePoset G) ≠ vertex v :=
  fun h ↦ by cases h

instance instDecidableEq [DecidableEq V] : DecidableEq (IncidencePoset G) :=
  fun x y ↦ match x, y with
  | vertex u, vertex v => decidable_of_iff (u = v) vertex_inj.symm
  | vertex u, edge e => isFalse (vertex_ne_edge u e)
  | edge e, vertex v => isFalse (edge_ne_vertex e v)
  | edge e₁, edge e₂ => decidable_of_iff (e₁ = e₂) edge_inj.symm

instance instFinite [Finite V] : Finite (IncidencePoset G) :=
  Finite.of_equiv _ (equivSum G).symm

instance instFintype [Fintype V] [DecidableRel G.Adj] : Fintype (IncidencePoset G) :=
  Fintype.ofEquiv _ (equivSum G).symm

instance instNonempty [Nonempty V] : Nonempty (IncidencePoset G) :=
  ⟨vertex (Classical.arbitrary V)⟩

instance instNontrivial [Nontrivial V] : Nontrivial (IncidencePoset G) :=
  let ⟨u, v, huv⟩ := exists_pair_ne V
  ⟨⟨vertex u, vertex v, fun h ↦ huv (vertex_inj.mp h)⟩⟩

instance instPartialOrder (G : SimpleGraph V) : PartialOrder (IncidencePoset G) where
  le x y := x = y ∨ ∃ (v : V) (e : G.edgeSet), x = vertex v ∧ y = edge e ∧ v ∈ (e : Sym2 V)
  lt x y := ∃ (v : V) (e : G.edgeSet), x = vertex v ∧ y = edge e ∧ v ∈ (e : Sym2 V)
  le_refl _ := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨v, e, rfl, rfl, hve⟩
    · exact hyz
    · rcases hyz with rfl | ⟨v', e', h1, _, _⟩
      · exact Or.inr ⟨v, e, rfl, rfl, hve⟩
      · exact (edge_ne_vertex e v' h1).elim
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨v, e, rfl, rfl, _⟩
    · rfl
    · rcases hyx with h | ⟨v', e', h1, _, _⟩
      · exact h.symm
      · exact (edge_ne_vertex e v' h1).elim
  lt_iff_le_not_ge x y := by
    constructor
    · rintro ⟨v, e, rfl, rfl, hve⟩
      refine ⟨Or.inr ⟨v, e, rfl, rfl, hve⟩, fun hyx ↦ ?_⟩
      rcases hyx with h | ⟨v', e', h1, _, _⟩
      · exact edge_ne_vertex e v h
      · exact edge_ne_vertex e v' h1
    · rintro ⟨hxy, hyx⟩
      rcases hxy with rfl | ⟨v, e, rfl, rfl, hve⟩
      · exact (hyx (Or.inl rfl)).elim
      · exact ⟨v, e, rfl, rfl, hve⟩

/-- Definitional characterization of `(· ≤ ·)` on `IncidencePoset G`. -/
theorem le_def {x y : IncidencePoset G} :
    x ≤ y ↔ x = y ∨ ∃ (v : V) (e : G.edgeSet), x = vertex v ∧ y = edge e ∧ v ∈ (e : Sym2 V) :=
  Iff.rfl

/-- Definitional characterization of `(· < ·)` on `IncidencePoset G`. -/
theorem lt_def {x y : IncidencePoset G} :
    x < y ↔ ∃ (v : V) (e : G.edgeSet), x = vertex v ∧ y = edge e ∧ v ∈ (e : Sym2 V) :=
  Iff.rfl

/-- Vertex-to-vertex order comparison in `IncidencePoset G` reduces to equality. -/
@[simp, grind =]
theorem vertex_le_vertex_iff {u v : V} :
    (vertex u : IncidencePoset G) ≤ vertex v ↔ u = v := by
  simp [le_def]

/-- Edge-to-edge order comparison in `IncidencePoset G` reduces to equality. -/
@[simp, grind =]
theorem edge_le_edge_iff {e₁ e₂ : G.edgeSet} :
    (edge e₁ : IncidencePoset G) ≤ edge e₂ ↔ e₁ = e₂ := by
  simp [le_def]

/-- A vertex lies below an edge in `IncidencePoset G` iff the vertex is an endpoint of the edge. -/
@[simp, grind =]
theorem vertex_le_edge_iff {v : V} {e : G.edgeSet} :
    (vertex v : IncidencePoset G) ≤ edge e ↔ v ∈ (e : Sym2 V) := by
  simp [le_def]

/-- No edge lies below a vertex in `IncidencePoset G`. -/
@[simp]
theorem not_edge_le_vertex (e : G.edgeSet) (v : V) :
    ¬ (edge e : IncidencePoset G) ≤ vertex v := by
  simp [le_def]

/-- Strict vertex-to-edge comparison in `IncidencePoset G` holds iff `v ∈ e`. -/
@[simp, grind =]
theorem vertex_lt_edge_iff {v : V} {e : G.edgeSet} :
    (vertex v : IncidencePoset G) < edge e ↔ v ∈ (e : Sym2 V) := by
  simp [lt_def]

/-- No vertex is strictly below another vertex in `IncidencePoset G`. -/
@[simp]
theorem not_vertex_lt_vertex (u v : V) :
    ¬ (vertex u : IncidencePoset G) < vertex v := by
  simp [lt_def]

/-- No edge is strictly below another edge in `IncidencePoset G`. -/
@[simp]
theorem not_edge_lt_edge (e₁ e₂ : G.edgeSet) :
    ¬ (edge e₁ : IncidencePoset G) < edge e₂ := by
  simp [lt_def]

/-- No edge is strictly below a vertex in `IncidencePoset G`. -/
@[simp]
theorem not_edge_lt_vertex (e : G.edgeSet) (v : V) :
    ¬ (edge e : IncidencePoset G) < vertex v := by
  simp [lt_def]

instance instDecidableLE [DecidableEq V] :
    DecidableRel ((· ≤ ·) : IncidencePoset G → IncidencePoset G → Prop) :=
  fun x y ↦ match x, y with
  | vertex u, vertex v => decidable_of_iff (u = v) vertex_le_vertex_iff.symm
  | vertex v, edge e => decidable_of_iff (v ∈ (e : Sym2 V)) vertex_le_edge_iff.symm
  | edge e, vertex v => isFalse (not_edge_le_vertex e v)
  | edge e₁, edge e₂ => decidable_of_iff (e₁ = e₂) edge_le_edge_iff.symm

instance instDecidableLT [DecidableEq V] :
    DecidableRel ((· < ·) : IncidencePoset G → IncidencePoset G → Prop) :=
  fun x y ↦ match x, y with
  | vertex _, vertex _ => isFalse (not_vertex_lt_vertex _ _)
  | vertex v, edge e => decidable_of_iff (v ∈ (e : Sym2 V)) vertex_lt_edge_iff.symm
  | edge e, vertex v => isFalse (not_edge_lt_vertex e v)
  | edge _, edge _ => isFalse (not_edge_lt_edge _ _)

/-- Order embedding of incidence posets induced by an injective graph homomorphism `f : H →g G`. -/
@[expose] def orderEmbeddingOfHom (f : H →g G) (hf : Function.Injective f) :
    IncidencePoset H ↪o IncidencePoset G where
  toFun
    | vertex v => vertex (f v)
    | edge e => edge (f.mapEdgeSet e)
  inj' x y h := by
    cases x <;> cases y <;> dsimp only at h
    · exact congrArg vertex (hf (vertex_inj.mp h))
    · exact (vertex_ne_edge _ _ h).elim
    · exact (edge_ne_vertex _ _ h).elim
    · exact congrArg edge (SimpleGraph.Hom.mapEdgeSet.injective f hf (edge_inj.mp h))
  map_rel_iff' {x y} := by
    cases x with
    | vertex u =>
      cases y with
      | vertex v => change vertex (f u) ≤ vertex (f v) ↔ _; simp [hf.eq_iff]
      | edge e =>
        change vertex (f u) ≤ edge (f.mapEdgeSet e) ↔ _
        simp only [vertex_le_edge_iff]
        change f u ∈ e.1.map f ↔ u ∈ e.1
        simp only [Sym2.mem_map]
        exact ⟨fun ⟨z, hz, heq⟩ ↦ hf heq ▸ hz, fun hz ↦ ⟨_, hz, rfl⟩⟩
    | edge e =>
      cases y with
      | vertex v => change edge (f.mapEdgeSet e) ≤ vertex (f v) ↔ _; simp
      | edge e₂ =>
        change edge (f.mapEdgeSet e) ≤ edge (f.mapEdgeSet e₂) ↔ _
        simp [(SimpleGraph.Hom.mapEdgeSet.injective f hf).eq_iff]

/-- Action of `orderEmbeddingOfHom` on a vertex element. -/
@[simp]
theorem orderEmbeddingOfHom_vertex (f : H →g G) (hf : Function.Injective f) (v : W) :
    orderEmbeddingOfHom f hf (vertex v) = vertex (f v) :=
  rfl

/-- Action of `orderEmbeddingOfHom` on an edge element. -/
@[simp]
theorem orderEmbeddingOfHom_edge (f : H →g G) (hf : Function.Injective f) (e : H.edgeSet) :
    orderEmbeddingOfHom f hf (edge e) = edge (f.mapEdgeSet e) :=
  rfl

/-- Spanning subgraphs induce smaller-or-equal incidence poset dimension. -/
theorem posetDim_le_of_le [Finite V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    posetDim (IncidencePoset G₁) ≤ posetDim (IncidencePoset G₂) :=
  (orderEmbeddingOfHom (Hom.id.comp ⟨id, fun hab ↦ h hab⟩) Function.injective_id).posetDim_le

/-- Subgraph copies (`H.Copy G`) induce smaller-or-equal incidence poset dimension. -/
theorem posetDim_le_of_copy [Finite W] [Finite V] (f : H.Copy G) :
    posetDim (IncidencePoset H) ≤ posetDim (IncidencePoset G) :=
  (orderEmbeddingOfHom f.toHom f.injective).posetDim_le

/-- Induced subgraphs have incidence poset dimension at most that of the ambient graph. -/
theorem posetDim_induce_le [Finite V] (G : SimpleGraph V) (S : Set V) :
    posetDim (IncidencePoset (G.induce S)) ≤ posetDim (IncidencePoset G) :=
  (orderEmbeddingOfHom ⟨Subtype.val, fun {_ _} h ↦ h⟩ Subtype.val_injective).posetDim_le

/-- Graph isomorphisms preserve incidence poset dimension. -/
theorem posetDim_congr [Finite W] [Finite V] (e : H ≃g G) :
    posetDim (IncidencePoset H) = posetDim (IncidencePoset G) :=
  le_antisymm (posetDim_le_of_copy e.toCopy) (posetDim_le_of_copy e.symm.toCopy)

private noncomputable def sym2Max (R : V → V → Prop) (hR : IsLinearOrder V R)
    (e : G.edgeSet) : V :=
  let _ := Classical.decRel R
  Sym2.lift ⟨fun u w ↦ if R u w then w else u, fun u w ↦ by
    dsimp only
    by_cases heq : u = w
    · subst heq; simp
    · split_ifs with h1 h2 h2
      · exact hR.antisymm w u h2 h1
      · rfl
      · rfl
      · exact ((hR.total u w).elim h1 h2).elim⟩ e.1

private lemma le_sym2Max_of_mem {R : V → V → Prop} (hR : IsLinearOrder V R)
    {e : G.edgeSet} {v : V} (hv : v ∈ (e : Sym2 V)) : R v (sym2Max R hR e) := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
    simp only [sym2Max, Sym2.lift_mk]
    simp only [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · split_ifs with h1
      · exact h1
      · exact hR.refl v
    · split_ifs with h1
      · exact hR.refl v
      · exact (hR.total a v).resolve_left h1

private lemma sym2Max_mem {R : V → V → Prop} (hR : IsLinearOrder V R) (e : G.edgeSet) :
    sym2Max R hR e ∈ (e : Sym2 V) := by
  classical
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | hf a b =>
    simp only [sym2Max, Sym2.lift_mk, Sym2.mem_iff]
    split_ifs <;> simp

private lemma sym2Max_lt_of_forall {R : V → V → Prop} (hR : IsLinearOrder V R)
    {e : G.edgeSet} {v : V} (hv : ∀ u ∈ (e : Sym2 V), R u v ∧ u ≠ v) :
    R (sym2Max R hR e) v ∧ sym2Max R hR e ≠ v :=
  hv _ (sym2Max_mem hR e)

private lemma isLinearOrder_comap {α β : Type*} {R : β → β → Prop} (hR : IsLinearOrder β R)
    (f : α → β) (hf : Function.Injective f) : IsLinearOrder α (fun x y ↦ R (f x) (f y)) where
  refl _ := hR.refl _
  trans _ _ _ h1 h2 := hR.trans _ _ _ h1 h2
  antisymm _ _ h1 h2 := hf (hR.antisymm _ _ h1 h2)
  total x y := hR.total (f x) (f y)

private lemma exists_vertex_mem_not_mem_of_edge_ne (e₁ e₂ : G.edgeSet) (hne : e₁ ≠ e₂) :
    ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∉ (e₂ : Sym2 V) := by
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.inductionOn with
  | hf a b =>
    induction e₂ using Sym2.inductionOn with
    | hf c d =>
      by_contra hall
      push Not at hall
      have ha := Sym2.mem_iff.mp (hall a (by simp))
      have hb := Sym2.mem_iff.mp (hall b (by simp))
      have hab : a ≠ b := (G.mem_edgeSet.mp he₁).ne
      apply hne
      apply Subtype.ext
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab rfl).elim

private lemma vertexOrders_of_isRealizer {G : SimpleGraph V} {d : ℕ}
    {L : Fin d → IncidencePoset G → IncidencePoset G → Prop} (hL : IsRealizer L) :
    ∃ R : Fin d → V → V → Prop,
      (∀ k : Fin d, IsLinearOrder V (R k)) ∧
      (∀ u v : V, u ≠ v → ∃ k : Fin d, R k v u ∧ ¬ R k u v) ∧
      (∀ u w v : V, G.Adj u w → v ≠ u → v ≠ w →
        ∃ k : Fin d, R k u v ∧ ¬ R k v u ∧ R k w v ∧ ¬ R k v w) := by
  refine ⟨fun k u v ↦ L k (vertex u) (vertex v),
    fun k ↦ isLinearOrder_comap (hL.isLinearOrder k) vertex (fun _ _ ↦ vertex_inj.mp),
    fun u v huv ↦ ?_, ?_⟩
  · have hnle : ¬ (vertex u : IncidencePoset G) ≤ vertex v := by simp [huv]
    exact hL.exists_swap_of_not_le hnle
  · intro u w v hadj hvu hvw
    let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
    have hnle : ¬ (vertex v : IncidencePoset G) ≤ edge e := by simp [e, hvu, hvw]
    obtain ⟨k, h1, _⟩ := hL.exists_swap_of_not_le hnle
    have hlin := hL.isLinearOrder k
    have hu_e : (vertex u : IncidencePoset G) ≤ edge e := by simp [e]
    have hw_e : (vertex w : IncidencePoset G) ≤ edge e := by simp [e]
    have hu_L : L k (vertex u) (vertex v) := hlin.trans _ _ _ (hL.le_of_le k hu_e) h1
    have hw_L : L k (vertex w) (vertex v) := hlin.trans _ _ _ (hL.le_of_le k hw_e) h1
    exact ⟨k, hu_L, fun h ↦ hvu.symm (vertex_inj.mp (hlin.antisymm _ _ hu_L h)),
      hw_L, fun h ↦ hvw.symm (vertex_inj.mp (hlin.antisymm _ _ hw_L h))⟩

private lemma isRealizer_of_vertexOrders [Finite V] {G : SimpleGraph V} {d : ℕ}
    {R : Fin d → V → V → Prop} (hR : ∀ k : Fin d, IsLinearOrder V (R k))
    (hvv : ∀ u v : V, u ≠ v → ∃ k : Fin d, R k v u ∧ ¬ R k u v)
    (hev : ∀ u w v : V, G.Adj u w → v ≠ u → v ≠ w →
      ∃ k : Fin d, R k u v ∧ ¬ R k v u ∧ R k w v ∧ ¬ R k v w) :
    ∃ L : Fin d → IncidencePoset G → IncidencePoset G → Prop, IsRealizer L := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  let eFin := Fintype.equivFin G.edgeSet
  -- Step 1: Turn each vertex order `R k` into a `LinearOrder` and lift to `V ×ₗ WithBot E`.
  let ordV : Fin d → LinearOrder V := fun k ↦
    { le := R k
      lt := fun u v ↦ R k u v ∧ ¬ R k v u
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_refl := (hR k).refl
      le_trans := (hR k).trans
      le_antisymm := (hR k).antisymm
      le_total := (hR k).total
      toDecidableLE := Classical.decRel (R k) }
  let toPair : Fin d → IncidencePoset G → V ×ₗ WithBot (Fin (Fintype.card G.edgeSet)) :=
    fun k x ↦ match x with
    | vertex v => toLex (v, (⊥ : WithBot (Fin (Fintype.card G.edgeSet))))
    | edge e => toLex (sym2Max (R k) (hR k) e, (eFin e : WithBot (Fin (Fintype.card G.edgeSet))))
  have htoPair_inj : ∀ k, Function.Injective (toPair k) := by
    rintro k (u | e₁) (v | e₂) h <;> simp only [toPair, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq] at h
    · exact congrArg vertex h.1
    · exact absurd h.2 WithBot.bot_ne_coe
    · exact absurd h.2.symm WithBot.bot_ne_coe
    · exact congrArg edge (eFin.injective (WithBot.coe_injective h.2))
  let L : Fin d → IncidencePoset G → IncidencePoset G → Prop := fun k x y ↦
    let _inst := ordV k
    toPair k x ≤ toPair k y
  have hlin : ∀ k : Fin d, IsLinearOrder (IncidencePoset G) (L k) := fun k ↦ by
    let _inst := ordV k
    have h : IsLinearOrder (V ×ₗ WithBot (Fin (Fintype.card G.edgeSet))) (· ≤ ·) :=
      { refl := fun _ ↦ le_rfl
        trans := fun _ _ _ ↦ le_trans
        antisymm := fun _ _ ↦ le_antisymm
        total := fun a b ↦ by
          simp only [Prod.Lex.le_iff]
          rcases lt_trichotomy (ofLex a).1 (ofLex b).1 with h | heq | h
          · exact Or.inl (Or.inl h)
          · rcases le_total (ofLex a).2 (ofLex b).2 with h2 | h2
            · exact Or.inl (Or.inr ⟨heq, h2⟩)
            · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
          · exact Or.inr (Or.inl h) }
    exact isLinearOrder_comap h (toPair k) (htoPair_inj k)
  -- Step 2: Characterize `L k` on vertex-vertex, vertex-edge, and edge-vertex pairs.
  have hvv_L : ∀ (k : Fin d) (u v : V), L k (vertex u) (vertex v) ↔ R k u v := fun k u v ↦ by
    let _ := ordV k
    dsimp only [L, toPair]
    exact (@Prod.Lex.toLex_le_toLex' V (WithBot (Fin (Fintype.card G.edgeSet))) _ _
      (u, ⊥) (v, ⊥)).trans (and_iff_left fun _ ↦ le_rfl)
  have hve_L : ∀ (k : Fin d) (u : V) (e : G.edgeSet),
      L k (vertex u) (edge e) ↔ R k u (sym2Max (R k) (hR k) e) := fun k u e ↦ by
    let _ := ordV k
    dsimp only [L, toPair]
    exact (@Prod.Lex.toLex_le_toLex' V (WithBot (Fin (Fintype.card G.edgeSet))) _ _
      (u, ⊥) (sym2Max (R k) (hR k) e, ↑(eFin e))).trans (and_iff_left fun _ ↦ bot_le)
  have hev_L : ∀ (k : Fin d) (e : G.edgeSet) (v : V),
      L k (edge e) (vertex v) ↔ R k (sym2Max (R k) (hR k) e) v ∧ sym2Max (R k) (hR k) e ≠ v :=
    fun k e v ↦ by
    let _ := ordV k
    dsimp only [L, toPair]
    rw [@Prod.Lex.toLex_le_toLex V (WithBot (Fin (Fintype.card G.edgeSet))) _ _
      (sym2Max (R k) (hR k) e, ↑(eFin e)) (v, ⊥)]
    simp only [iff_false_intro (WithBot.bot_lt_coe (eFin e)).not_ge, and_false, or_false,
      lt_iff_le_not_ge]
    exact ⟨fun h ↦ ⟨h.1, fun h' ↦ h.2 (h' ▸ (hR k).refl _)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ((hR k).antisymm _ _ h1 h3)⟩⟩
  have hle_all : ∀ (k : Fin d) (x y : IncidencePoset G), x ≤ y → L k x y := by
    intro k x y hxy
    rcases le_def.mp hxy with rfl | ⟨v, e, rfl, rfl, hve⟩
    · exact (hlin k).refl _
    · exact (hve_L k v e).mpr (le_sym2Max_of_mem (hR k) hve)
  -- Step 3: Verify `L` reverses every incomparable pair in `IncidencePoset G`.
  refine ⟨L, fun k ↦ ⟨hlin k, fun _ _ ↦ hle_all k _ _⟩, fun x y ↦
      ⟨fun hxy k ↦ hle_all k x y hxy, fun hall ↦ ?_⟩⟩
  by_contra hnle
  suffices hex : ∃ k : Fin d, L k y x ∧ ¬ L k x y by
    obtain ⟨k, _, hnot⟩ := hex; exact hnot (hall k)
  have hswap_ev : ∀ (u : V) (e : G.edgeSet), u ∉ (e : Sym2 V) →
      ∃ k : Fin d, L k (edge e) (vertex u) ∧ ¬ L k (vertex u) (edge e) := by
    intro u ⟨e, he⟩ hu
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.mem_iff, not_or] at hu
      obtain ⟨k, ha1, ha2, hb1, hb2⟩ := hev a b u (G.mem_edgeSet.mp he) hu.1 hu.2
      have hlt := sym2Max_lt_of_forall (R := R k) (hR k) (e := ⟨s(a, b), he⟩) (v := u)
        fun z hz ↦ by
          rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact ⟨ha1, fun h ↦ ha2 (h ▸ (hR k).refl _)⟩
          · exact ⟨hb1, fun h ↦ hb2 (h ▸ (hR k).refl _)⟩
      exact ⟨k, (hev_L k _ u).mpr hlt, fun h ↦
        hlt.2 ((hR k).antisymm _ _ hlt.1 ((hve_L k u _).mp h))⟩
  rcases x with u | e₁ <;> rcases y with v | e₂
  · obtain ⟨k, hk1, hk2⟩ := hvv u v (fun h ↦ hnle (by simp [h]))
    exact ⟨k, (hvv_L k v u).mpr hk1, fun h ↦ hk2 ((hvv_L k u v).mp h)⟩
  · exact hswap_ev u e₂ (fun h ↦ hnle (by simp [h]))
  · rcases e₁ with ⟨e₁, he₁⟩
    induction e₁ using Sym2.inductionOn with
    | hf a b =>
      have hab : a ≠ b := (G.mem_edgeSet.mp he₁).ne
      obtain ⟨w, hwa, hwb⟩ : ∃ w : V, (w = a ∨ w = b) ∧ w ≠ v :=
        if hva : v = a then ⟨b, Or.inr rfl, hva ▸ hab.symm⟩ else ⟨a, Or.inl rfl, Ne.symm hva⟩
      obtain ⟨k, hk1, hk2⟩ := hvv w v hwb
      let ew : G.edgeSet := ⟨s(a, b), he₁⟩
      have hw_le : L k (vertex w) (edge ew) := hle_all k (vertex w) (edge ew) (by simp [ew, hwa])
      exact ⟨k, (hlin k).trans (vertex v) (vertex w) (edge ew) ((hvv_L k v w).mpr hk1) hw_le,
        fun h ↦ hk2 ((hvv_L k w v).mp ((hlin k).trans (vertex w) (edge ew) (vertex v) hw_le h))⟩
  · obtain ⟨v, hv1, hv2⟩ := exists_vertex_mem_not_mem_of_edge_ne e₁ e₂ (fun h ↦ hnle (by simp [h]))
    obtain ⟨k, hk1, hk2⟩ := hswap_ev v e₂ hv2
    have hv_le : L k (vertex v) (edge e₁) := hle_all k (vertex v) (edge e₁) (by simp [hv1])
    exact ⟨k, (hlin k).trans (edge e₂) (vertex v) (edge e₁) hk1 hv_le,
      fun h ↦ hk2 ((hlin k).trans (vertex v) (edge e₁) (edge e₂) hv_le h)⟩

/-- **Schnyder Vertex-Order Criterion**: a finite graph `G` satisfies
`posetDim (IncidencePoset G) ≤ d` (`1 ≤ d`) if and only if there exist `d` linear orders on `V`
reversing every vertex–vertex pair and putting both endpoints of every edge `s(u, w)` strictly
below every non-incident vertex `v` in at least one coordinate. -/
theorem posetDim_le_iff_vertexOrders [Finite V] (G : SimpleGraph V) {d : ℕ} (hd : 1 ≤ d) :
    posetDim (IncidencePoset G) ≤ d ↔
      ∃ R : Fin d → V → V → Prop,
        (∀ k : Fin d, IsLinearOrder V (R k)) ∧
        (∀ u v : V, u ≠ v → ∃ k : Fin d, R k v u ∧ ¬ R k u v) ∧
        (∀ u w v : V, G.Adj u w → v ≠ u → v ≠ w →
          ∃ k : Fin d, R k u v ∧ ¬ R k v u ∧ R k w v ∧ ¬ R k v w) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [posetDim_le_iff_exists_isRealizer]
  exact ⟨fun ⟨_, hL⟩ ↦ vertexOrders_of_isRealizer hL,
    fun ⟨_, hR, hvv, hev⟩ ↦ isRealizer_of_vertexOrders hR hvv hev⟩

end IncidencePoset

end IncidencePoset

/-! ### 4. Nonplanar Obstructions: $K_5$ and $K_{3,3}$ -/

section NonplanarObstructions

open IncidencePoset

private lemma rank_lt_of_lt {V : Type*} [Fintype V] {R : V → V → Prop}
    (hR : IsLinearOrder V R) [DecidableRel R] {a b : V} (hab : R a b ∧ ¬ R b a) :
    (Finset.univ.filter (fun x : V ↦ R x a ∧ ¬ R a x)).card <
      (Finset.univ.filter (fun x : V ↦ R x b ∧ ¬ R b x)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hR.trans _ _ _ hx.1 hab.1, fun hba ↦ hab.2 (hR.trans _ _ _ hba hx.1)⟩
  · have ha : a ∈ Finset.univ.filter (fun x : V ↦ R x b ∧ ¬ R b x) := by simp [hab]
    rw [← heq, Finset.mem_filter] at ha
    exact ha.2.2 (hR.refl a)

private lemma isLinearOrder_rank_lt_injective {V : Type*} [Fintype V] {R : V → V → Prop}
    (hR : IsLinearOrder V R) [DecidableRel R] :
    Function.Injective (fun v : V ↦ (Finset.univ.filter (fun u : V ↦ R u v ∧ ¬ R v u)).card) := by
  intro u v huv
  by_contra hne
  rcases hR.total u v with h | h
  · exact (rank_lt_of_lt hR ⟨h, fun h' ↦ hne (hR.antisymm _ _ h h')⟩).ne huv
  · exact (rank_lt_of_lt hR ⟨h, fun h' ↦ hne (hR.antisymm _ _ h' h)⟩).ne huv.symm

private lemma isLinearOrder_rank_lt_card {V : Type*} [Fintype V] {R : V → V → Prop}
    (hR : IsLinearOrder V R) [DecidableRel R] (v : V) :
    (Finset.univ.filter (fun u : V ↦ R u v ∧ ¬ R v u)).card < Fintype.card V := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩)
  have hv : v ∈ Finset.univ.filter (fun u : V ↦ R u v ∧ ¬ R v u) := by
    rw [h]; exact Finset.mem_univ v
  exact (Finset.mem_filter.mp hv).2.2 (hR.refl v)

private lemma isLinearOrder_of_lt_map {V : Type*} (f : V → ℕ) (hf : Function.Injective f) :
    IsLinearOrder V (fun u v ↦ f u ≤ f v) :=
  isLinearOrder_comap
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun _ _ ↦ le_antisymm
      total := le_total }
    f hf

/-- **Schnyder Lower Bound for $K_5$**: `4 ≤ posetDim (IncidencePoset (completeGraph (Fin 5)))`. -/
theorem four_le_posetDim_incidencePoset_completeGraph_fin5 :
    4 ≤ posetDim (IncidencePoset (completeGraph (Fin 5))) := by
  classical
  by_contra hlt
  have hle : posetDim (IncidencePoset (completeGraph (Fin 5))) ≤ 3 := by omega
  obtain ⟨R, hR, _, hev⟩ :=
    (posetDim_le_iff_vertexOrders (completeGraph (Fin 5)) (by decide)).mp hle
  let rk : Fin 3 → Fin 5 → ℕ := fun k v ↦
    (Finset.univ.filter (fun u : Fin 5 ↦ R k u v ∧ ¬ R k v u)).card
  -- Step 1: Each vertex `v` lies above `6` non-incident edges, so `∑ k, choose (rk k v) 2 ≥ 6`.
  have hcover : ∀ v : Fin 5, 6 ≤ ∑ k : Fin 3, (rk k v).choose 2 := by
    intro v
    let E_v : Finset (Finset (Fin 5)) := (Finset.univ.erase v).powersetCard 2
    have hcard_Ev : E_v.card = 6 := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      decide
    let cov : Fin 3 → Finset (Finset (Fin 5)) := fun k ↦
      (Finset.univ.filter (fun u : Fin 5 ↦ R k u v ∧ ¬ R k v u)).powersetCard 2
    have hsub : E_v ⊆ Finset.univ.biUnion cov := by
      intro p hp
      obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.mp hp_card
      obtain ⟨k, hu1, hu2, hw1, hw2⟩ := hev u w v huw
        (Finset.ne_of_mem_erase (hp_sub (by simp))).symm
        (Finset.ne_of_mem_erase (hp_sub (by simp))).symm
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · simp [Finset.mem_filter, hu1, hu2]
        · rw [Finset.mem_singleton.mp hz']; simp [Finset.mem_filter, hw1, hw2]
      · exact Finset.card_pair huw
    have hbound := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    rw [hcard_Ev] at hbound
    exact hbound.trans_eq (Finset.sum_congr rfl fun k _ ↦ Finset.card_powersetCard _ _)
  -- Step 2: At most 3 vertices reach rank 4 in some order `R k`.
  let A : Finset (Fin 5) := Finset.univ.filter (fun v : Fin 5 ↦ ∃ k : Fin 3, rk k v = 4)
  have hA_card : A.card ≤ 3 := by
    let fA : Fin 3 → Fin 5 := fun k ↦ if h : ∃ v : Fin 5, rk k v = 4 then h.choose else 0
    have hsubA : A ⊆ Finset.univ.image fA := by
      intro v hv
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_image.mpr ⟨k, Finset.mem_univ k, ?_⟩
      have hex : ∃ w : Fin 5, rk k w = 4 := ⟨v, hk⟩
      simp only [fA, hex, ↓reduceDIte]
      exact isLinearOrder_rank_lt_injective (hR k) (hex.choose_spec.trans hk.symm)
    exact (Finset.card_le_card hsubA).trans (Finset.card_image_le.trans (by simp))
  have hcompl_card : 2 ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  -- Step 3: Remaining ≥ 2 vertices each attain rank 3 at least twice, exceeding 3 rank-3 slots.
  have hge2 : ∀ v ∈ Finset.univ \ A,
      2 ≤ (Finset.univ.filter (fun k : Fin 3 ↦ rk k v = 3)).card := by
    intro v hv
    have hvA : ∀ k : Fin 3, rk k v ≤ 3 := fun k ↦ by
      have hlt5 : rk k v < 5 := by
        simpa [Fintype.card_fin] using isLinearOrder_rank_lt_card (hR k) v
      have hne4 : rk k v ≠ 4 := fun h ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, k, h⟩)
      omega
    have hterm : ∀ k : Fin 3, (rk k v).choose 2 ≤ if rk k v = 3 then 3 else 1 := fun k ↦ by
      have hk := hvA k
      rcases (by omega : rk k v = 0 ∨ rk k v = 1 ∨ rk k v = 2 ∨ rk k v = 3) with
        h | h | h | h <;> rw [h] <;> decide
    have hsum := (hcover v).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
    have hsimp : (∑ k : Fin 3, if rk k v = 3 then 3 else 1) =
        2 * (Finset.univ.filter (fun k : Fin 3 ↦ rk k v = 3)).card + 3 := by
      have hsplit : (∑ k : Fin 3, if rk k v = 3 then 3 else 1) =
          ∑ k : Fin 3, (2 * (if rk k v = 3 then 1 else 0) + 1) :=
        Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> rfl
      rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
      simp only [Finset.card_filter]
    omega
  have hsum_ge4 : 4 ≤ ∑ v ∈ Finset.univ \ A,
      (Finset.univ.filter (fun k : Fin 3 ↦ rk k v = 3)).card := by
    have hle2 := Finset.sum_le_sum hge2
    simp only [Finset.sum_const, smul_eq_mul] at hle2; omega
  have hsum_le_all : (∑ v ∈ Finset.univ \ A,
      (Finset.univ.filter (fun k : Fin 3 ↦ rk k v = 3)).card) ≤
      ∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 5 ↦ rk k v = 3)).card := by
    calc ∑ v ∈ Finset.univ \ A, (Finset.univ.filter (fun k : Fin 3 ↦ rk k v = 3)).card
        ≤ ∑ v : Fin 5, (Finset.univ.filter (fun k : Fin 3 ↦ rk k v = 3)).card :=
          Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ = ∑ v : Fin 5, ∑ k : Fin 3, if rk k v = 3 then 1 else 0 := by simp only [Finset.card_filter]
      _ = ∑ k : Fin 3, ∑ v : Fin 5, if rk k v = 3 then 1 else 0 := Finset.sum_comm
      _ = ∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 5 ↦ rk k v = 3)).card := by
          simp only [Finset.card_filter]
  have hsum_le3 : (∑ k : Fin 3, (Finset.univ.filter (fun v : Fin 5 ↦ rk k v = 3)).card) ≤ 3 :=
    (Finset.sum_le_sum fun k _ ↦ Finset.card_le_one.mpr fun u hu w hw ↦
      isLinearOrder_rank_lt_injective (hR k)
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hw).2.symm)).trans_eq (by simp)
  omega

/-- Exact incidence poset dimension of $K_5$:
`posetDim (IncidencePoset (completeGraph (Fin 5))) = 4`. -/
theorem posetDim_incidencePoset_completeGraph_fin5 :
    posetDim (IncidencePoset (completeGraph (Fin 5))) = 4 := by
  refine le_antisymm ?_ four_le_posetDim_incidencePoset_completeGraph_fin5
  rw [posetDim_le_iff_vertexOrders _ (by decide)]
  let r : Fin 4 → Fin 5 → ℕ
    | 0 => ![0, 1, 2, 3, 4]
    | 1 => ![4, 1, 0, 3, 2]
    | 2 => ![1, 4, 3, 2, 0]
    | 3 => ![3, 2, 4, 1, 0]
  refine ⟨fun k u v ↦ r k u ≤ r k v,
    fun k ↦ isLinearOrder_of_lt_map (r k) (by fin_cases k <;> decide),
    by decide, by decide⟩

private lemma exists_max_isLinearOrder {V : Type*} [Finite V] [Nonempty V] {R : V → V → Prop}
    (hR : IsLinearOrder V R) : ∃ m : V, ∀ v : V, R v m := by
  classical
  let _ := Fintype.ofFinite V
  let rk : V → ℕ := fun v ↦ (Finset.univ.filter (fun u : V ↦ R u v ∧ ¬ R v u)).card
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image rk Finset.univ_nonempty
  refine ⟨m, fun v ↦ (hR.total v m).elim id fun h ↦ ?_⟩
  by_cases heq : v = m
  · exact heq ▸ hR.refl m
  · exact ((rank_lt_of_lt hR ⟨h, fun hvm ↦ heq (hR.antisymm _ _ hvm h)⟩).not_ge
      (hm v (Finset.mem_univ v))).elim

private lemma k33_distinct_max {R : Fin 3 → Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop}
    (_hR : ∀ k : Fin 3, IsLinearOrder (Fin 3 ⊕ Fin 3) (R k))
    (hev : ∀ (a b : Fin 3) (v : Fin 3 ⊕ Fin 3), v ≠ Sum.inl a → v ≠ Sum.inr b →
      ∃ k : Fin 3, (R k (Sum.inl a) v ∧ ¬ R k v (Sum.inl a)) ∧
        (R k (Sum.inr b) v ∧ ¬ R k v (Sum.inr b)))
    {m : Fin 3 → Fin 3 ⊕ Fin 3} (hm : ∀ (k : Fin 3) (v : Fin 3 ⊕ Fin 3), R k v (m k)) :
    Function.Injective m := by
  intro i j hij
  by_contra hne
  let k : Fin 3 := ⟨3 - (i : ℕ) - (j : ℕ), by omega⟩
  have hnot : ∀ c u, ¬ (R c (m c) u ∧ ¬ R c u (m c)) := fun c u h ↦ h.2 (hm c u)
  have elim : ∀ {a b : Fin 3} {v : Fin 3 ⊕ Fin 3}, v ≠ Sum.inl a → v ≠ Sum.inr b →
      (∀ c, c = i ∨ c = j → ¬ (R c (Sum.inl a) v ∧ ¬ R c v (Sum.inl a)) ∨
        ¬ (R c (Sum.inr b) v ∧ ¬ R c v (Sum.inr b))) →
      (R k (Sum.inl a) v ∧ ¬ R k v (Sum.inl a)) ∧ (R k (Sum.inr b) v ∧ ¬ R k v (Sum.inr b)) := by
    intro a b v hva hvb hij'
    obtain ⟨c, hc⟩ := hev a b v hva hvb
    have hci : c ≠ i := by
      rintro rfl
      rcases hij' c (Or.inl rfl) with h | h
      · exact h hc.1
      · exact h hc.2
    have hcj : c ≠ j := by
      rintro rfl
      rcases hij' c (Or.inr rfl) with h | h
      · exact h hc.1
      · exact h hc.2
    have hck : c = k := by
      have : (i : ℕ) ≠ (j : ℕ) := fun h1 ↦ hne (Fin.ext h1)
      ext; dsimp [k]; omega
    exact hck ▸ hc
  rcases hmi : m i with a₀ | b₀
  · have hmj := hij.symm.trans hmi
    have h01 := (elim (a := a₀) (b := 0) (v := Sum.inr 1) (by simp) (by simp) fun c hc ↦
      Or.inl (hc.elim (fun h ↦ h ▸ hmi ▸ hnot i _) (fun h ↦ h ▸ hmj ▸ hnot j _))).2
    have h10 := (elim (a := a₀) (b := 1) (v := Sum.inr 0) (by simp) (by simp) fun c hc ↦
      Or.inl (hc.elim (fun h ↦ h ▸ hmi ▸ hnot i _) (fun h ↦ h ▸ hmj ▸ hnot j _))).2
    exact h01.2 h10.1
  · have hmj := hij.symm.trans hmi
    have h01 := (elim (a := 0) (b := b₀) (v := Sum.inl 1) (by simp) (by simp) fun c hc ↦
      Or.inr (hc.elim (fun h ↦ h ▸ hmi ▸ hnot i _) (fun h ↦ h ▸ hmj ▸ hnot j _))).1
    have h10 := (elim (a := 1) (b := b₀) (v := Sum.inl 0) (by simp) (by simp) fun c hc ↦
      Or.inr (hc.elim (fun h ↦ h ▸ hmi ▸ hnot i _) (fun h ↦ h ▸ hmj ▸ hnot j _))).1
    exact h01.2 h10.1

private lemma k33_impossible_two_left {R : Fin 3 → Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop}
    (hR : ∀ k : Fin 3, IsLinearOrder (Fin 3 ⊕ Fin 3) (R k))
    (hev : ∀ (a b : Fin 3) (v : Fin 3 ⊕ Fin 3), v ≠ Sum.inl a → v ≠ Sum.inr b →
      ∃ k : Fin 3, (R k (Sum.inl a) v ∧ ¬ R k v (Sum.inl a)) ∧
        (R k (Sum.inr b) v ∧ ¬ R k v (Sum.inr b)))
    {m : Fin 3 → Fin 3 ⊕ Fin 3} (hm : ∀ (k : Fin 3) (v : Fin 3 ⊕ Fin 3), R k v (m k))
    (_hm_inj : Function.Injective m)
    {a₁ a₂ : Fin 3} (_ha12 : a₁ ≠ a₂) (hm1 : m 1 = Sum.inl a₁) (hm2 : m 2 = Sum.inl a₂) :
    False := by
  have hnot_top : ∀ c u, ¬ (R c (m c) u ∧ ¬ R c u (m c)) := fun c u h ↦ h.2 (hm c u)
  -- Step 1: Pick two right-part vertices `b₁ ≠ b₂` distinct from `m 0`.
  have hex_b : ∃ b₁ b₂ : Fin 3, b₁ ≠ b₂ ∧ Sum.inr b₁ ≠ m 0 ∧ Sum.inr b₂ ≠ m 0 := by
    rcases hm0 : m 0 with a₀ | b₀
    · exact ⟨0, 1, by decide, by simp, by simp⟩
    · fin_cases b₀ <;> decide
  obtain ⟨b₁, b₂, hb12, hb1_ne0, hb2_ne0⟩ := hex_b
  suffices hord : ∀ x₁ x₂ : Fin 3, x₁ ≠ x₂ → Sum.inr x₁ ≠ m 0 → Sum.inr x₂ ≠ m 0 →
      R 0 (Sum.inr x₁) (Sum.inr x₂) → ¬ R 0 (Sum.inr x₂) (Sum.inr x₁) → False by
    rcases (hR 0).total (Sum.inr b₁) (Sum.inr b₂) with h | h
    · exact hord b₁ b₂ hb12 hb1_ne0 hb2_ne0 h fun h' ↦ hb12 (Sum.inr.inj ((hR 0).antisymm _ _ h h'))
    · exact hord b₂ b₁ hb12.symm hb2_ne0 hb1_ne0 h
        fun h' ↦ hb12.symm (Sum.inr.inj ((hR 0).antisymm _ _ h h'))
  intro x₁ x₂ hx12 _ hx2_ne0 _ hx0_nlt
  have pick12 : ∀ (c c' : Fin 3) {a : Fin 3}, c ≠ 0 → c' ≠ 0 → c ≠ c' → m c = Sum.inl a →
      ∀ (v : Fin 3 ⊕ Fin 3), v ≠ Sum.inl a → v ≠ Sum.inr x₂ →
      ¬ R 0 (Sum.inr x₂) v →
      (R c' (Sum.inl a) v ∧ ¬ R c' v (Sum.inl a)) ∧
        (R c' (Sum.inr x₂) v ∧ ¬ R c' v (Sum.inr x₂)) := by
    intro c c' a hc0 hc'0 hcc hmc v hva hvx2 h0
    obtain ⟨d, hd⟩ := hev a x₂ v hva hvx2
    have hd0 : d ≠ 0 := fun hd_eq ↦ h0 (hd_eq ▸ hd.2.1)
    have hdc : d ≠ c := fun hd_eq ↦ hnot_top c v (hmc ▸ hd_eq ▸ hd.1)
    have hdc' : d = c' := by omega
    exact hdc' ▸ hd
  -- Step 2: Force `Sum.inr x₂ < Sum.inr x₁` in both orders `R 1` and `R 2`.
  have h2_12 : R 2 (Sum.inr x₂) (Sum.inr x₁) ∧ ¬ R 2 (Sum.inr x₁) (Sum.inr x₂) :=
    (pick12 1 2 (by decide) (by decide) (by decide) hm1
      (Sum.inr x₁) (by simp) (by simp [hx12]) hx0_nlt).2
  have h1_12 : R 1 (Sum.inr x₂) (Sum.inr x₁) ∧ ¬ R 1 (Sum.inr x₁) (Sum.inr x₂) :=
    (pick12 2 1 (by decide) (by decide) (by decide) hm2
      (Sum.inr x₁) (by simp) (by simp [hx12]) hx0_nlt).2
  -- Step 3: Split on `m 0` to obstruct separating an edge from `Sum.inr x₂`.
  rcases hm0 : m 0 with a₀ | b₀
  · obtain ⟨c, ⟨ha1, ha2⟩, ⟨hb1, _⟩⟩ := hev a₀ x₁ (Sum.inr x₂) (by simp) (by simp [hx12.symm])
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · exact hnot_top 0 _ ⟨hm0 ▸ ha1, hm0 ▸ ha2⟩
    · exact h1_12.2 hb1
    · exact h2_12.2 hb1
  · obtain ⟨a_star, ha_s1, ha_s2⟩ : ∃ a_star : Fin 3, a_star ≠ a₁ ∧ a_star ≠ a₂ := by
      fin_cases a₁ <;> fin_cases a₂ <;> decide
    rcases (hR 0).total (Sum.inr x₂) (Sum.inl a_star) with hle | hle
    · obtain ⟨c, ⟨ha1, _⟩, ⟨hb1, _⟩⟩ := hev a_star x₁ (Sum.inr x₂) (by simp) (by simp [hx12.symm])
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
      · exact absurd ((hR 0).antisymm _ _ ha1 hle) (by simp)
      · exact h1_12.2 hb1
      · exact h2_12.2 hb1
    · have h2_as := (pick12 1 2 (by decide) (by decide) (by decide) hm1
        (Sum.inl a_star) (mt Sum.inl.inj ha_s1) (by simp)
        fun h ↦ absurd ((hR 0).antisymm _ _ h hle) (by simp)).2
      have h1_as := (pick12 2 1 (by decide) (by decide) (by decide) hm2
        (Sum.inl a_star) (mt Sum.inl.inj ha_s2) (by simp)
        fun h ↦ absurd ((hR 0).antisymm _ _ h hle) (by simp)).2
      have hb0_ne : x₂ ≠ b₀ := fun h ↦ hx2_ne0 (hm0 ▸ congrArg Sum.inr h)
      obtain ⟨c, ⟨ha1, _⟩, ⟨hb1, hb2⟩⟩ := hev a_star b₀ (Sum.inr x₂) (by simp) (by simp [hb0_ne])
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
      · exact hnot_top 0 _ ⟨hm0 ▸ hb1, hm0 ▸ hb2⟩
      · exact h1_as.2 ha1
      · exact h2_as.2 ha1

/-- **Schnyder Lower Bound for $K_{3,3}$**:
`4 ≤ posetDim (IncidencePoset (completeBipartiteGraph (Fin 3) (Fin 3)))`. -/
theorem four_le_posetDim_incidencePoset_completeBipartiteGraph_fin3 :
    4 ≤ posetDim (IncidencePoset (completeBipartiteGraph (Fin 3) (Fin 3))) := by
  classical
  by_contra hlt
  have hle : posetDim (IncidencePoset (completeBipartiteGraph (Fin 3) (Fin 3))) ≤ 3 := by omega
  obtain ⟨R, hR, _, hev⟩ :=
    (posetDim_le_iff_vertexOrders (completeBipartiteGraph (Fin 3) (Fin 3)) (by decide)).mp hle
  have hev' : ∀ (a b : Fin 3) (v : Fin 3 ⊕ Fin 3), v ≠ Sum.inl a → v ≠ Sum.inr b →
      ∃ k : Fin 3, (R k (Sum.inl a) v ∧ ¬ R k v (Sum.inl a)) ∧
        (R k (Sum.inr b) v ∧ ¬ R k v (Sum.inr b)) := fun a b v hva hvb ↦
    let ⟨k, h1, h2, h3, h4⟩ := hev (Sum.inl a) (Sum.inr b) v (by simp) hva hvb
    ⟨k, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  choose m hm using fun k : Fin 3 ↦ exists_max_isLinearOrder (hR k)
  have hm_inj := k33_distinct_max hR hev' hm
  have perm_reduce : ∀ (σ : Equiv.Perm (Fin 3)) (a₁ a₂ : Fin 3), a₁ ≠ a₂ →
      m (σ 1) = Sum.inl a₁ → m (σ 2) = Sum.inl a₂ → False := fun σ a₁ a₂ ha hm1 hm2 ↦
    k33_impossible_two_left (fun k ↦ hR (σ k))
      (fun a b v h1 h2 ↦ let ⟨k, hk⟩ := hev' a b v h1 h2; ⟨σ.symm k, by simpa using hk⟩)
      (fun k v ↦ hm (σ k) v) (hm_inj.comp σ.injective) ha hm1 hm2
  have swap_reduce : ∀ (σ : Equiv.Perm (Fin 3)) (b₁ b₂ : Fin 3), b₁ ≠ b₂ →
      m (σ 1) = Sum.inr b₁ → m (σ 2) = Sum.inr b₂ → False := fun σ b₁ b₂ hb hm1 hm2 ↦ by
    let R' : Fin 3 → Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → Prop := fun k x y ↦ R (σ k) x.swap y.swap
    have hswap_inj : Function.Injective (Sum.swap : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3) :=
      fun _ _ h ↦ by simpa using congrArg Sum.swap h
    refine k33_impossible_two_left (fun k ↦ isLinearOrder_comap (hR (σ k)) Sum.swap hswap_inj)
      (fun a b v hva hvb ↦ by
        obtain ⟨k, ha, hb'⟩ := hev' b a v.swap
          (fun h ↦ hvb (by simpa using congrArg Sum.swap h))
          (fun h ↦ hva (by simpa using congrArg Sum.swap h))
        exact ⟨σ.symm k, by dsimp [R']; rw [σ.apply_symm_apply]; exact hb',
          by dsimp [R']; rw [σ.apply_symm_apply]; exact ha⟩)
      (m := fun k ↦ (m (σ k)).swap)
      (fun k v ↦ by simpa using hm (σ k) v.swap)
      (hswap_inj.comp (hm_inj.comp σ.injective)) hb (by simp [hm1]) (by simp [hm2])
  rcases h0 : m 0 with a₀ | b₀ <;> rcases h1 : m 1 with a₁ | b₁ <;> rcases h2 : m 2 with a₂ | b₂
  · exact perm_reduce 1 a₁ a₂ (fun h ↦ (by decide : (1 : Fin 3) ≠ 2)
      (hm_inj (h1.trans (h ▸ h2.symm)))) h1 h2
  · exact perm_reduce (Equiv.swap 0 2) a₁ a₀ (fun h ↦ (by decide : (1 : Fin 3) ≠ 0)
      (hm_inj (h1.trans (h ▸ h0.symm)))) h1 (by simpa using h0)
  · exact perm_reduce (Equiv.swap 0 1) a₀ a₂ (fun h ↦ (by decide : (0 : Fin 3) ≠ 2)
      (hm_inj (h0.trans (h ▸ h2.symm)))) (by simpa using h0) h2
  · exact swap_reduce 1 b₁ b₂ (fun h ↦ (by decide : (1 : Fin 3) ≠ 2)
      (hm_inj (h1.trans (h ▸ h2.symm)))) h1 h2
  · exact perm_reduce 1 a₁ a₂ (fun h ↦ (by decide : (1 : Fin 3) ≠ 2)
      (hm_inj (h1.trans (h ▸ h2.symm)))) h1 h2
  · exact swap_reduce (Equiv.swap 0 1) b₀ b₂ (fun h ↦ (by decide : (0 : Fin 3) ≠ 2)
      (hm_inj (h0.trans (h ▸ h2.symm)))) (by simpa using h0) h2
  · exact swap_reduce (Equiv.swap 0 2) b₁ b₀ (fun h ↦ (by decide : (1 : Fin 3) ≠ 0)
      (hm_inj (h1.trans (h ▸ h0.symm)))) h1 (by simpa using h0)
  · exact swap_reduce 1 b₁ b₂ (fun h ↦ (by decide : (1 : Fin 3) ≠ 2)
      (hm_inj (h1.trans (h ▸ h2.symm)))) h1 h2

/-- Exact incidence poset dimension of $K_{3,3}$:
`posetDim (IncidencePoset (completeBipartiteGraph (Fin 3) (Fin 3))) = 4`. -/
theorem posetDim_incidencePoset_completeBipartiteGraph_fin3 :
    posetDim (IncidencePoset (completeBipartiteGraph (Fin 3) (Fin 3))) = 4 := by
  refine le_antisymm ?_ four_le_posetDim_incidencePoset_completeBipartiteGraph_fin3
  rw [posetDim_le_iff_vertexOrders _ (by decide)]
  let r : Fin 4 → Fin 3 ⊕ Fin 3 → ℕ
    | 0, Sum.inl i => ![0, 1, 3] i
    | 0, Sum.inr j => ![2, 4, 5] j
    | 1, Sum.inl i => ![0, 5, 2] i
    | 1, Sum.inr j => ![4, 3, 1] j
    | 2, Sum.inl i => ![5, 0, 3] i
    | 2, Sum.inr j => ![4, 2, 1] j
    | 3, Sum.inl i => ![3, 2, 5] i
    | 3, Sum.inr j => ![1, 4, 0] j
  have h_vv : ∀ u v : Fin 3 ⊕ Fin 3, u ≠ v → ∃ k : Fin 4, r k v < r k u := by decide
  have h_ev : ∀ (a b : Fin 3) (v : Fin 3 ⊕ Fin 3), v ≠ Sum.inl a → v ≠ Sum.inr b →
      ∃ k : Fin 4, r k (Sum.inl a) < r k v ∧ r k (Sum.inr b) < r k v := by decide
  refine ⟨fun k u v ↦ r k u ≤ r k v,
    fun k ↦ isLinearOrder_of_lt_map (r k) (by fin_cases k <;> decide),
    fun u v huv ↦ let ⟨k, hk⟩ := h_vv u v huv; ⟨k, hk.le, hk.not_ge⟩,
    fun u w v hadj hvu hvw ↦ ?_⟩
  rcases u with a | b <;> rcases w with a' | b'
  · simp at hadj
  · obtain ⟨k, h1, h2⟩ := h_ev a b' v hvu hvw
    exact ⟨k, h1.le, h1.not_ge, h2.le, h2.not_ge⟩
  · obtain ⟨k, h1, h2⟩ := h_ev a' b v hvw hvu
    exact ⟨k, h2.le, h2.not_ge, h1.le, h1.not_ge⟩
  · simp at hadj

end NonplanarObstructions

end PaperLib.Order.Dimension
