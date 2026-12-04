/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Digital.Category
public import PaperLib.Topology.Digital.Continuity
public import PaperLib.Topology.Digital.GridAdjacency
public import PaperLib.Topology.Digital.LocalIsomorphism
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Algebraic Digital Topology: Box Products, Digital Groups, Rings, and Fields

Reusable infrastructure for box-product (`SimpleGraph.boxProd`, $G_{k^*}$) continuity and
neighborhoods, lattice embeddings of $G \mathbin{\square} G$ into $k(t, 2n)$-adjacent grids,
digital-topological algebraic structures (`SimpleGraph.IsDigitalAddGroup`,
`SimpleGraph.IsDigitalGroup`, `SimpleGraph.IsDigitalRing`, `SimpleGraph.IsDigitalField`,
`SimpleGraph.IsPseudoDigitalRing`, `SimpleGraph.IsPseudoDigitalField`, digital subrings/subfields,
and digital algebraic isomorphisms with transfer theorems), and concrete grid, cyclic, and binary
hypercube algebraic realizations.

## Main declarations

* **Box-product continuity & neighborhoods**: `SimpleGraph.boxProd_adj_iff_digitalNeighborhood`,
  `SimpleGraph.boxProd_digitalNeighborhood_one`,
  `SimpleGraph.ncard_boxProd_digitalNeighborhood_one`, `SimpleGraph.digitalContinuous_fst_boxProd`,
  `SimpleGraph.digitalContinuous_snd_boxProd`, `SimpleGraph.DigitalContinuous.boxProdMap`,
  `SimpleGraph.digitalContinuous_boxProd_left_iff`,
  `SimpleGraph.digitalContinuous_boxProd_right_iff`.
* **Lattice $G_{k^*}$ vs $k(t, 2n)$**: `DigitalTopology.pairToGrid`,
  `DigitalTopology.boxProd_digitalGridGraph_adj_imp`,
  `DigitalTopology.boxProd_digitalGridGraph_one_iff`,
  `DigitalTopology.boxProd_induce_digitalGridGraph_le`,
  `DigitalTopology.boxProd_induce_digitalGridGraph_one_iff`.
* **Digital algebraic classes & isomorphisms**: `SimpleGraph.IsDigitalAddGroup`,
  `SimpleGraph.IsDigitalGroup`, `SimpleGraph.IsDigitalRing`, `SimpleGraph.IsDigitalField`,
  `SimpleGraph.IsPseudoDigitalRing`, `SimpleGraph.IsPseudoDigitalField`,
  `SimpleGraph.IsDigitalSubring`, `SimpleGraph.IsConnectedDigitalSubring`,
  `SimpleGraph.IsDigitalSubfield`, `SimpleGraph.IsConnectedDigitalSubfield`,
  `SimpleGraph.IsDigitalGroupIso`, `SimpleGraph.IsDigitalAddGroupIso`,
  `SimpleGraph.IsDigitalRingIso`, `SimpleGraph.IsDigitalFieldIso`, and transfer theorems.
* **Grid, cyclic & binary cube instances**: `SimpleGraph.isDigitalAddGroup_digitalGridGraph_one`,
  `SimpleGraph.not_isDigitalRing_digitalGridGraph_one`, `SimpleGraph.zmodFinEquiv`,
  `SimpleGraph.cycleGraphZMod`, `SimpleGraph.isDigitalAddGroup_cycleGraphZMod`,
  `SimpleGraph.isPseudoDigitalRing_cycleGraphZMod`, `SimpleGraph.not_isDigitalRing_cycleGraphZMod`,
  `SimpleGraph.not_isDigitalField_cycleGraphZMod`, `DigitalTopology.binaryCubeCarrier`,
  `DigitalTopology.binaryCubeEquivZMod`, `DigitalTopology.isDigitalRing_induce_binaryCubeCarrier`,
  `DigitalTopology.isDigitalField_induce_binaryCubeCarrier_one`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Box-Product $G_{k^*}$-Adjacency, Neighborhoods, and Continuity -/

section BoxProdContinuity

variable {V W U V' W' : Type*}

/-- In `G □ H`, `(x₁, x₂)` and `(y₁, y₂)` are adjacent iff they are distinct and `(y₁, y₂)` lies
in `(G.digitalNeighborhood x₁ 1 ×ˢ {x₂}) ∪ ({x₁} ×ˢ H.digitalNeighborhood x₂ 1)`. -/
theorem boxProd_adj_iff_digitalNeighborhood {G : SimpleGraph V} {H : SimpleGraph W}
    {x₁ y₁ : V} {x₂ y₂ : W} :
    (G □ H).Adj (x₁, x₂) (y₁, y₂) ↔
      (x₁, x₂) ≠ (y₁, y₂) ∧
        (y₁, y₂) ∈
          (G.digitalNeighborhood x₁ 1 ×ˢ {x₂}) ∪ ({x₁} ×ˢ H.digitalNeighborhood x₂ 1) := by
  rw [boxProd_adj, Set.mem_union, Set.mem_prod, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_singleton_iff, digitalNeighborhood_one, digitalNeighborhood_one,
    Set.mem_insert_iff, Set.mem_insert_iff, mem_neighborSet, mem_neighborSet]
  constructor
  · rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩)
    · exact ⟨fun h ↦ h1.ne (congrArg Prod.fst h), Or.inl ⟨Or.inr h1, rfl⟩⟩
    · exact ⟨fun h ↦ h2.ne (congrArg Prod.snd h), Or.inr ⟨rfl, Or.inr h2⟩⟩
  · rintro ⟨hne, (⟨rfl | h1, rfl⟩ | ⟨rfl, rfl | h2⟩)⟩
    · exact False.elim (hne rfl)
    · exact Or.inl ⟨h1, rfl⟩
    · exact False.elim (hne rfl)
    · exact Or.inr ⟨h2, rfl⟩

/-- The unit digital neighborhood of `p` in `G □ H` equals
`(G.digitalNeighborhood p.1 1 ×ˢ {p.2}) ∪ ({p.1} ×ˢ H.digitalNeighborhood p.2 1)`. -/
theorem boxProd_digitalNeighborhood_one (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G □ H).digitalNeighborhood p 1 =
      (G.digitalNeighborhood p.1 1 ×ˢ {p.2}) ∪ ({p.1} ×ˢ H.digitalNeighborhood p.2 1) := by
  ext ⟨y₁, y₂⟩
  rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet,
    boxProd_adj_iff_digitalNeighborhood]
  refine ⟨?_, fun hmem ↦ ?_⟩
  · rintro (rfl | ⟨_, hmem⟩)
    · exact Or.inl ⟨G.self_mem_digitalNeighborhood y₁ 1, rfl⟩
    · exact hmem
  · by_cases hne : (y₁, y₂) = p
    · exact Or.inl hne
    · exact Or.inr ⟨fun h ↦ hne h.symm, hmem⟩

/-- Cardinality of the unit digital neighborhood in `G □ H` when both factor unit neighborhoods
are finite. -/
theorem ncard_boxProd_digitalNeighborhood_one {G : SimpleGraph V} {H : SimpleGraph W} {p : V × W}
    (hG : (G.digitalNeighborhood p.1 1).Finite) (hH : (H.digitalNeighborhood p.2 1).Finite) :
    ((G □ H).digitalNeighborhood p 1).ncard =
      (G.digitalNeighborhood p.1 1).ncard + (H.digitalNeighborhood p.2 1).ncard - 1 := by
  rw [boxProd_digitalNeighborhood_one]
  set A : Set (V × W) := G.digitalNeighborhood p.1 1 ×ˢ {p.2}
  set B : Set (V × W) := {p.1} ×ˢ H.digitalNeighborhood p.2 1
  have hAB : A ∩ B = {p} := by
    ext ⟨y₁, y₂⟩
    simp only [A, B, Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Prod.ext_iff]
    refine ⟨fun ⟨⟨_, hy₂⟩, ⟨hy₁, _⟩⟩ ↦ ⟨hy₁, hy₂⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact ⟨⟨G.self_mem_digitalNeighborhood _ _, rfl⟩, ⟨rfl, H.self_mem_digitalNeighborhood _ _⟩⟩
  have hAcard : A.ncard = (G.digitalNeighborhood p.1 1).ncard := by simp [A]
  have hBcard : B.ncard = (H.digitalNeighborhood p.2 1).ncard := by simp [B]
  have hsum := Set.ncard_union_add_ncard_inter A B
    (hG.prod (Set.finite_singleton p.2)) ((Set.finite_singleton p.1).prod hH)
  rw [hAB, Set.ncard_singleton, hAcard, hBcard] at hsum
  omega

/-- First coordinate projection `Prod.fst` is digitally continuous from `G □ H` to `G`. -/
lemma digitalContinuous_fst_boxProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).DigitalContinuous G Prod.fst := fun _ _ hpq ↦
  (boxProd_adj.mp hpq).elim (fun ⟨hG, _⟩ ↦ Or.inr hG) (fun ⟨_, hfst⟩ ↦ Or.inl hfst)

/-- Second coordinate projection `Prod.snd` is digitally continuous from `G □ H` to `H`. -/
lemma digitalContinuous_snd_boxProd (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).DigitalContinuous H Prod.snd := fun _ _ hpq ↦
  (boxProd_adj.mp hpq).elim (fun ⟨_, hsnd⟩ ↦ Or.inl hsnd) (fun ⟨hH, _⟩ ↦ Or.inr hH)

/-- Product map `Prod.map f g` of digitally continuous maps is digitally continuous between box
products. -/
lemma DigitalContinuous.boxProdMap {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {H₁ : SimpleGraph V'} {H₂ : SimpleGraph W'} {f : V → V'} {g : W → W'}
    (hf : G₁.DigitalContinuous H₁ f) (hg : G₂.DigitalContinuous H₂ g) :
    (G₁ □ G₂).DigitalContinuous (H₁ □ H₂) (Prod.map f g) := fun _ _ hpq ↦ by
  rcases boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact (hf h1).elim (fun e ↦ Or.inl (Prod.ext e (congrArg g h2)))
      (fun a ↦ Or.inr (boxProd_adj.mpr (Or.inl ⟨a, congrArg g h2⟩)))
  · exact (hg h2).elim (fun e ↦ Or.inl (Prod.ext (congrArg f h1) e))
      (fun a ↦ Or.inr (boxProd_adj.mpr (Or.inr ⟨a, congrArg f h1⟩)))

/-- Graph isomorphism between a horizontal slice `(G □ H).induce (Set.univ ×ˢ {y})` and `G`. -/
def boxProdSliceLeftIso (G : SimpleGraph V) (H : SimpleGraph W) (y : W) :
    (G □ H).induce (Set.univ ×ˢ ({y} : Set W)) ≃g G where
  toFun p := p.1.1
  invFun u := ⟨(u, y), Set.mem_univ u, Set.mem_singleton y⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.2.symm)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    change G.Adj p.1.1 q.1.1 ↔ (G □ H).Adj p.1 q.1
    have hp2 : p.1.2 = y := p.2.2
    have hq2 : q.1.2 = y := q.2.2
    rw [boxProd_adj, hp2, hq2]
    simp

/-- Graph isomorphism between a vertical slice `(G □ H).induce ({x} ×ˢ Set.univ)` and `H`. -/
def boxProdSliceRightIso (G : SimpleGraph V) (H : SimpleGraph W) (x : V) :
    (G □ H).induce (({x} : Set V) ×ˢ Set.univ) ≃g H where
  toFun p := p.1.2
  invFun v := ⟨(x, v), Set.mem_singleton x, Set.mem_univ v⟩
  left_inv p := Subtype.ext (Prod.ext p.2.1.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    change H.Adj p.1.2 q.1.2 ↔ (G □ H).Adj p.1 q.1
    have hp1 : p.1.1 = x := p.2.1
    have hq1 : q.1.1 = x := q.2.1
    rw [boxProd_adj, hp1, hq1]
    simp

/-- Slice-restriction equivalence for digital continuity on `Set.univ ×ˢ {y}` of `G □ H`. -/
theorem digitalContinuous_boxProd_left_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {f : V × W → U} (y : W) :
    ((G □ H).induce (Set.univ ×ˢ ({y} : Set W))).DigitalContinuous K (fun p ↦ f p.1) ↔
      G.DigitalContinuous K (fun u ↦ f (u, y)) := by
  constructor
  · intro h u₁ u₂ hu
    have hadj : ((G □ H).induce (Set.univ ×ˢ ({y} : Set W))).Adj
        ⟨(u₁, y), Set.mem_univ u₁, Set.mem_singleton y⟩
        ⟨(u₂, y), Set.mem_univ u₂, Set.mem_singleton y⟩ :=
      boxProd_adj_left.mpr hu
    exact h hadj
  · intro h p q hpq
    have hG : G.Adj p.1.1 q.1.1 := (boxProdSliceLeftIso G H y).map_adj_iff.mpr hpq
    have hp2 : p.1.2 = y := p.2.2
    have hq2 : q.1.2 = y := q.2.2
    change f p.1 = f q.1 ∨ K.Adj (f p.1) (f q.1)
    rw [show p.1 = (p.1.1, y) from Prod.ext rfl hp2, show q.1 = (q.1.1, y) from Prod.ext rfl hq2]
    exact h hG

/-- Slice-restriction equivalence for digital continuity on `{x} ×ˢ Set.univ` of `G □ H`. -/
theorem digitalContinuous_boxProd_right_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {K : SimpleGraph U} {f : V × W → U} (x : V) :
    ((G □ H).induce (({x} : Set V) ×ˢ Set.univ)).DigitalContinuous K (fun p ↦ f p.1) ↔
      H.DigitalContinuous K (fun v ↦ f (x, v)) := by
  constructor
  · intro h v₁ v₂ hv
    have hadj : ((G □ H).induce (({x} : Set V) ×ˢ Set.univ)).Adj
        ⟨(x, v₁), Set.mem_singleton x, Set.mem_univ v₁⟩
        ⟨(x, v₂), Set.mem_singleton x, Set.mem_univ v₂⟩ :=
      boxProd_adj_right.mpr hv
    exact h hadj
  · intro h p q hpq
    have hH : H.Adj p.1.2 q.1.2 := (boxProdSliceRightIso G H x).map_adj_iff.mpr hpq
    have hp1 : p.1 = (x, p.1.2) := Prod.ext p.2.1 rfl
    have hq1 : q.1 = (x, q.1.2) := Prod.ext q.2.1 rfl
    change f p.1 = f q.1 ∨ K.Adj (f p.1) (f q.1)
    rw [hp1, hq1]
    exact h hH

end BoxProdContinuity

end SimpleGraph

namespace DigitalTopology

open Combinatorics.Grid

/-! ### 2. Lattice Box Products $G_{k^*}$ versus $k(t, 2n)$-Adjacency -/

section LatticeProduct

/-- Canonical concatenation equivalence identifying `(Fin n → ℤ) × (Fin n → ℤ)` with
`Fin (2 * n) → ℤ`. -/
def pairToGrid (n : ℕ) : (Fin n → ℤ) × (Fin n → ℤ) ≃ (Fin (2 * n) → ℤ) where
  toFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
  invFun q := (fun i ↦ q ⟨i.val, by omega⟩, fun i ↦ q ⟨n + i.val, by omega⟩)
  left_inv p := by
    ext i
    · change (if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 _) = p.1 i
      rw [dite_eq_left i.isLt]
    · change (if h : n + i.val < n then p.1 _ else p.2 ⟨n + i.val - n, _⟩) = p.2 i
      rw [dite_eq_right (by omega)]
      exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left n i.val))
  right_inv q := by
    ext i; dsimp only
    by_cases h : i.val < n
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      exact congrArg q (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))

/-- Definitional expansion of `DigitalTopology.pairToGrid`. -/
lemma pairToGrid_def (n : ℕ) :
    (pairToGrid n : (Fin n → ℤ) × (Fin n → ℤ) → (Fin (2 * n) → ℤ)) =
      fun p i ↦ if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩ :=
  rfl

/-- Evaluation of `DigitalTopology.pairToGrid` on a first-half coordinate `⟨i.val, _⟩`. -/
@[simp, grind =]
lemma pairToGrid_apply_left (n : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) (i : Fin n)
    (hi : i.val < 2 * n := by omega) :
    pairToGrid n p ⟨i.val, hi⟩ = p.1 i := by
  change (if h : i.val < n then p.1 ⟨i.val, h⟩ else _) = p.1 i
  rw [dite_eq_left i.isLt]

/-- Evaluation of `DigitalTopology.pairToGrid` on a second-half coordinate `⟨n + i.val, _⟩`. -/
@[simp, grind =]
lemma pairToGrid_apply_right (n : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) (i : Fin n)
    (hi : n + i.val < 2 * n := by omega) :
    pairToGrid n p ⟨n + i.val, hi⟩ = p.2 i := by
  change (if h : n + i.val < n then _ else p.2 ⟨n + i.val - n, _⟩) = p.2 i
  rw [dite_eq_right (by omega)]
  exact congrArg p.2 (Fin.ext (Nat.add_sub_cancel_left n i.val))

/-- First component of `(pairToGrid n).symm q`. -/
@[simp, grind =]
lemma pairToGrid_symm_apply_fst (n : ℕ) (q : Fin (2 * n) → ℤ) (i : Fin n) :
    ((pairToGrid n).symm q).1 i = q ⟨i.val, by omega⟩ :=
  rfl

/-- Second component of `(pairToGrid n).symm q`. -/
@[simp, grind =]
lemma pairToGrid_symm_apply_snd (n : ℕ) (q : Fin (2 * n) → ℤ) (i : Fin n) :
    ((pairToGrid n).symm q).2 i = q ⟨n + i.val, by omega⟩ :=
  rfl

private lemma pairToGrid_sub (n : ℕ) (p q : (Fin n → ℤ) × (Fin n → ℤ)) :
    pairToGrid n (p - q) = pairToGrid n p - pairToGrid n q := by
  ext i
  change (if h : i.val < n then (p.1 - q.1) ⟨i.val, h⟩ else (p.2 - q.2) ⟨i.val - n, _⟩) =
    (if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, _⟩) -
      (if h : i.val < n then q.1 ⟨i.val, h⟩ else q.2 ⟨i.val - n, _⟩)
  split_ifs <;> rfl

private lemma intL1Norm_pairToGrid (n : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    intL1Norm (pairToGrid n p) = intL1Norm p.1 + intL1Norm p.2 := by
  rw [intL1Norm_def, intL1Norm_def, intL1Norm_def]
  have hcast :
      (∑ i : Fin (2 * n), (pairToGrid n p i).natAbs) =
        ∑ j : Fin (n + n), (pairToGrid n p ⟨j.val, by omega⟩).natAbs :=
    Fintype.sum_equiv (finCongr (two_mul n)) _ _ fun _ ↦ rfl
  rw [hcast, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  · simp [Fin.val_castAdd]
  · rw [show (⟨(Fin.natAdd n i).val, by omega⟩ : Fin (2 * n)) = ⟨n + i.val, by omega⟩ from
        Fin.ext (by simp [Nat.add_comm]), pairToGrid_apply_right]

private lemma intL1Dist_pairToGrid (n : ℕ) (p q : (Fin n → ℤ) × (Fin n → ℤ)) :
    intL1Dist (pairToGrid n p) (pairToGrid n q) = intL1Dist p.1 q.1 + intL1Dist p.2 q.2 := by
  rw [intL1Dist_def, ← pairToGrid_sub, intL1Norm_pairToGrid]; rfl

private lemma intLInfNorm_pairToGrid_le_iff (n r : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    intLInfNorm (pairToGrid n p) ≤ r ↔ intLInfNorm p.1 ≤ r ∧ intLInfNorm p.2 ≤ r := by
  simp only [intLInfNorm_le_iff]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
  · have hi := h ⟨i.val, by omega⟩; rw [pairToGrid_apply_left] at hi; exact hi
  · have hi := h ⟨n + i.val, by omega⟩; rw [pairToGrid_apply_right] at hi; exact hi
  · change (if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, _⟩).natAbs ≤ r
    split_ifs <;> [exact h1 _; exact h2 _]

private lemma intLInfDist_pairToGrid_le_iff (n r : ℕ) (p q : (Fin n → ℤ) × (Fin n → ℤ)) :
    intLInfDist (pairToGrid n p) (pairToGrid n q) ≤ r ↔
      intLInfDist p.1 q.1 ≤ r ∧ intLInfDist p.2 q.2 ≤ r := by
  rw [intLInfDist_def, ← pairToGrid_sub, intLInfNorm_pairToGrid_le_iff]; rfl

/-- Box-product adjacency on `digitalGridGraph n t □ digitalGridGraph n t` implies
`k(t, 2n)`-adjacency under `DigitalTopology.pairToGrid n`. -/
theorem boxProd_digitalGridGraph_adj_imp {n t : ℕ} {p q : (Fin n → ℤ) × (Fin n → ℤ)}
    (hpq : (SimpleGraph.digitalGridGraph n t □ SimpleGraph.digitalGridGraph n t).Adj p q) :
    (SimpleGraph.digitalGridGraph (2 * n) t).Adj (pairToGrid n p) (pairToGrid n q) := by
  rw [SimpleGraph.digitalGridGraph_adj]
  rcases SimpleGraph.boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · rw [SimpleGraph.digitalGridGraph_adj] at h1
    refine ⟨(pairToGrid n).injective.ne (fun heq ↦ h1.1 (congrArg Prod.fst heq)), ?_, ?_⟩
    · rw [intLInfDist_pairToGrid_le_iff, h2, intLInfDist_self]; exact ⟨h1.2.1, Nat.zero_le 1⟩
    · rw [intL1Dist_pairToGrid, h2, intL1Dist_self, add_zero]; exact h1.2.2
  · rw [SimpleGraph.digitalGridGraph_adj] at h2
    refine ⟨(pairToGrid n).injective.ne (fun heq ↦ h2.1 (congrArg Prod.snd heq)), ?_, ?_⟩
    · rw [intLInfDist_pairToGrid_le_iff, h1, intLInfDist_self]; exact ⟨Nat.zero_le 1, h2.2.1⟩
    · rw [intL1Dist_pairToGrid, h1, intL1Dist_self, zero_add]; exact h2.2.2

/-- Exact equivalence for `t = 1`: `digitalGridGraph n 1 □ digitalGridGraph n 1` coincides via
`pairToGrid n` with `digitalGridGraph (2 * n) 1`. -/
theorem boxProd_digitalGridGraph_one_iff {n : ℕ} (p q : (Fin n → ℤ) × (Fin n → ℤ)) :
    (SimpleGraph.digitalGridGraph n 1 □ SimpleGraph.digitalGridGraph n 1).Adj p q ↔
      (SimpleGraph.digitalGridGraph (2 * n) 1).Adj (pairToGrid n p) (pairToGrid n q) := by
  refine ⟨boxProd_digitalGridGraph_adj_imp, fun hadj ↦ ?_⟩
  rw [SimpleGraph.digitalGridGraph_adj, intLInfDist_pairToGrid_le_iff,
    intL1Dist_pairToGrid] at hadj
  rcases hadj with ⟨hne, ⟨hinf1, hinf2⟩, hl1⟩
  have hpq : p ≠ q := fun heq ↦ hne (congrArg (pairToGrid n) heq)
  rw [SimpleGraph.boxProd_adj, SimpleGraph.digitalGridGraph_adj, SimpleGraph.digitalGridGraph_adj]
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h)
    have hl1_1 : intL1Dist p.1 q.1 = 0 := by simp [h1]
    rw [hl1_1, zero_add] at hl1
    exact Or.inr ⟨⟨h2, hinf2, hl1⟩, h1⟩
  · have hl1_pos : 0 < intL1Dist p.1 q.1 := Nat.pos_of_ne_zero (mt intL1Dist_eq_zero_iff.mp h1)
    exact Or.inl ⟨⟨h1, hinf1, by omega⟩, intL1Dist_eq_zero_iff.mp (by omega)⟩

/-- For any `X ⊆ ℤ^n`, box-product adjacency on `(digitalGridGraph n t).induce X` implies
`k(t, 2n)`-adjacency under `pairToGrid n`. -/
theorem boxProd_induce_digitalGridGraph_le {n t : ℕ} (X : Set (Fin n → ℤ)) {p q : X × X}
    (hpq : ((SimpleGraph.digitalGridGraph n t).induce X □
      (SimpleGraph.digitalGridGraph n t).induce X).Adj p q) :
    (SimpleGraph.digitalGridGraph (2 * n) t).Adj
      (pairToGrid n (p.1.1, p.2.1)) (pairToGrid n (q.1.1, q.2.1)) := by
  apply boxProd_digitalGridGraph_adj_imp
  rcases SimpleGraph.boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact SimpleGraph.boxProd_adj.mpr (Or.inl ⟨h1, congrArg Subtype.val h2⟩)
  · exact SimpleGraph.boxProd_adj.mpr (Or.inr ⟨h2, congrArg Subtype.val h1⟩)

/-- Exact equivalence for `t = 1` on any subset `X ⊆ ℤ^n`. -/
theorem boxProd_induce_digitalGridGraph_one_iff {n : ℕ} (X : Set (Fin n → ℤ)) (p q : X × X) :
    ((SimpleGraph.digitalGridGraph n 1).induce X □
      (SimpleGraph.digitalGridGraph n 1).induce X).Adj p q ↔
      (SimpleGraph.digitalGridGraph (2 * n) 1).Adj
        (pairToGrid n (p.1.1, p.2.1)) (pairToGrid n (q.1.1, q.2.1)) := by
  rw [← boxProd_digitalGridGraph_one_iff, SimpleGraph.boxProd_adj, SimpleGraph.boxProd_adj]
  simp [Subtype.ext_iff]

/-- Graph isomorphism identifying `digitalGridGraph n 1 □ digitalGridGraph n 1` with
`digitalGridGraph (2 * n) 1`. -/
def pairToGridOneIso (n : ℕ) :
    (SimpleGraph.digitalGridGraph n 1 □ SimpleGraph.digitalGridGraph n 1) ≃g
      SimpleGraph.digitalGridGraph (2 * n) 1 where
  toEquiv := pairToGrid n
  map_rel_iff' := (boxProd_digitalGridGraph_one_iff _ _).symm

/-- Definitional evaluation of `DigitalTopology.pairToGridOneIso`. -/
@[simp, grind =]
lemma pairToGridOneIso_apply (n : ℕ) (p : (Fin n → ℤ) × (Fin n → ℤ)) :
    pairToGridOneIso n p = pairToGrid n p := rfl

/-- Strictness witness for `t = 2`: `(0, 0)` and `(1, 1)` are `k(2, 2)`-adjacent via `pairToGrid`
without being box-product adjacent in `digitalGridGraph 1 2 □ digitalGridGraph 1 2`. -/
theorem not_boxProd_digitalGridGraph_two_iff :
    (SimpleGraph.digitalGridGraph (2 * 1) 2).Adj
        (pairToGrid 1 (0, 0)) (pairToGrid 1 (fun _ ↦ 1, fun _ ↦ 1)) ∧
      ¬ (SimpleGraph.digitalGridGraph 1 2 □ SimpleGraph.digitalGridGraph 1 2).Adj
        ((0 : Fin 1 → ℤ), (0 : Fin 1 → ℤ)) (fun _ ↦ 1, fun _ ↦ 1) := by
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.digitalGridGraph_adj_iff_coords]
    refine ⟨fun h ↦ ?_, (Finset.card_filter_le _ _).trans (by simp), fun i ↦ Or.inr ?_⟩
    · have h0 := congrFun h 0
      change pairToGrid 1 (0, 0) ⟨(0 : Fin 1).val, by decide⟩ =
          pairToGrid 1 (fun _ ↦ 1, fun _ ↦ 1) ⟨(0 : Fin 1).val, by decide⟩ at h0
      rw [pairToGrid_apply_left 1 _ (0 : Fin 1), pairToGrid_apply_left 1 _ (0 : Fin 1)] at h0
      norm_num at h0
    · fin_cases i
      · change |pairToGrid 1 (0, 0) ⟨(0 : Fin 1).val, by decide⟩ -
            pairToGrid 1 (fun _ ↦ 1, fun _ ↦ 1) ⟨(0 : Fin 1).val, by decide⟩| = 1
        rw [pairToGrid_apply_left 1 _ (0 : Fin 1), pairToGrid_apply_left 1 _ (0 : Fin 1)]
        norm_num
      · change |pairToGrid 1 (0, 0) ⟨1 + (0 : Fin 1).val, by decide⟩ -
            pairToGrid 1 (fun _ ↦ 1, fun _ ↦ 1) ⟨1 + (0 : Fin 1).val, by decide⟩| = 1
        rw [pairToGrid_apply_right 1 _ (0 : Fin 1), pairToGrid_apply_right 1 _ (0 : Fin 1)]
        norm_num
  · rw [SimpleGraph.boxProd_adj]
    rintro (⟨_, h2⟩ | ⟨_, h1⟩)
    · have h0 := congrFun h2 0; simp at h0
    · have h0 := congrFun h1 0; simp at h0

end LatticeProduct

end DigitalTopology

namespace SimpleGraph

/-! ### 3. Digital-Topological Algebraic Structures and Isomorphism Transfers -/

section DigitalAlgebraClasses

variable {V W U : Type*}

/-- A graph `G : SimpleGraph V` on an additive group `V` makes `V` a **digital additive group**
if addition on `G □ G` and negation on `G` are digitally continuous. -/
class IsDigitalAddGroup (G : SimpleGraph V) [AddGroup V] : Prop where
  /-- Addition `(x, y) ↦ x + y` is digitally continuous on `G □ G`. -/
  continuous_add : (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 + p.2)
  /-- Negation `x ↦ -x` is digitally continuous on `G`. -/
  continuous_neg : G.DigitalContinuous G (fun x : V ↦ -x)

/-- A graph `G : SimpleGraph V` on a group `V` makes `V` a **digital group** if multiplication on
`G □ G` and inversion on `G` are digitally continuous. -/
@[to_additive]
class IsDigitalGroup (G : SimpleGraph V) [Group V] : Prop where
  /-- Multiplication `(x, y) ↦ x * y` is digitally continuous on `G □ G`. -/
  continuous_mul : (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 * p.2)
  /-- Inversion `x ↦ x⁻¹` is digitally continuous on `G`. -/
  continuous_inv : G.DigitalContinuous G (fun x : V ↦ x⁻¹)

/-- Definitional unfolding of `SimpleGraph.IsDigitalGroup`. -/
@[to_additive /-- Definitional unfolding of `SimpleGraph.IsDigitalAddGroup`. -/]
lemma isDigitalGroup_def (G : SimpleGraph V) [Group V] :
    G.IsDigitalGroup =
      ((G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 * p.2) ∧
        G.DigitalContinuous G (fun x : V ↦ x⁻¹)) :=
  propext ⟨fun h ↦ ⟨h.continuous_mul, h.continuous_inv⟩, fun ⟨hm, hi⟩ ↦ ⟨hm, hi⟩⟩

/-- Logical characterization of `SimpleGraph.IsDigitalGroup`. -/
@[to_additive /-- Logical characterization of `SimpleGraph.IsDigitalAddGroup`. -/]
lemma isDigitalGroup_iff {G : SimpleGraph V} [Group V] :
    G.IsDigitalGroup ↔
      (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 * p.2) ∧
        G.DigitalContinuous G (fun x : V ↦ x⁻¹) :=
  ⟨fun h ↦ ⟨h.continuous_mul, h.continuous_inv⟩, fun ⟨hm, hi⟩ ↦ ⟨hm, hi⟩⟩

/-- Left multiplication `y ↦ a * y` is digitally continuous in any digital group. -/
@[to_additive /-- Left addition `y ↦ a + y` is digitally continuous in any digital additive
group. -/]
lemma IsDigitalGroup.continuous_mul_left {G : SimpleGraph V} [Group V] (hG : G.IsDigitalGroup)
    (a : V) : G.DigitalContinuous G (fun y : V ↦ a * y) :=
  (digitalContinuous_boxProd_iff.mp hG.continuous_mul).2 a

/-- Right multiplication `x ↦ x * a` is digitally continuous in any digital group. -/
@[to_additive /-- Right addition `x ↦ x + a` is digitally continuous in any digital additive
group. -/]
lemma IsDigitalGroup.continuous_mul_right {G : SimpleGraph V} [Group V] (hG : G.IsDigitalGroup)
    (a : V) : G.DigitalContinuous G (fun x : V ↦ x * a) :=
  (digitalContinuous_boxProd_iff.mp hG.continuous_mul).1 a

/-- Division `(x, y) ↦ x / y` is digitally continuous on `G □ G` in any digital group. -/
@[to_additive /-- Subtraction `(x, y) ↦ x - y` is digitally continuous on `G □ G` in any digital
additive group. -/]
lemma IsDigitalGroup.continuous_div {G : SimpleGraph V} [Group V] (hG : G.IsDigitalGroup) :
    (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 / p.2) := by
  have hcomp : (fun p : V × V ↦ p.1 / p.2) =
      (fun p : V × V ↦ p.1 * p.2) ∘ Prod.map id (fun x : V ↦ x⁻¹) := by
    ext ⟨x, y⟩; simp [div_eq_mul_inv]
  rw [hcomp]
  exact hG.continuous_mul.comp ((digitalContinuous_id G).boxProdMap hG.continuous_inv)

/-- A graph `G : SimpleGraph V` on a ring `V` makes `V` a **digital ring** if `G` is a digital
additive group and multiplication `(x, y) ↦ x * y` is digitally continuous on `G □ G`. -/
class IsDigitalRing (G : SimpleGraph V) [Ring V] : Prop extends IsDigitalAddGroup G where
  /-- Multiplication `(x, y) ↦ x * y` is digitally continuous on `G □ G`. -/
  continuous_mul : (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 * p.2)

/-- Definitional unfolding of `SimpleGraph.IsDigitalRing`. -/
lemma isDigitalRing_def (G : SimpleGraph V) [Ring V] :
    G.IsDigitalRing =
      (G.IsDigitalAddGroup ∧ (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 * p.2)) :=
  propext ⟨fun h ↦ ⟨h.toIsDigitalAddGroup, h.continuous_mul⟩, fun ⟨_ha, hm⟩ ↦ ⟨hm⟩⟩

/-- Logical characterization of `SimpleGraph.IsDigitalRing`. -/
lemma isDigitalRing_iff {G : SimpleGraph V} [Ring V] :
    G.IsDigitalRing ↔
      G.IsDigitalAddGroup ∧ (G □ G).DigitalContinuous G (fun p : V × V ↦ p.1 * p.2) :=
  ⟨fun h ↦ ⟨h.toIsDigitalAddGroup, h.continuous_mul⟩, fun ⟨_ha, hm⟩ ↦ ⟨hm⟩⟩

/-- Left multiplication `y ↦ a * y` is digitally continuous in any digital ring. -/
lemma IsDigitalRing.continuous_mul_left {G : SimpleGraph V} [Ring V] (hG : G.IsDigitalRing)
    (a : V) : G.DigitalContinuous G (fun y : V ↦ a * y) :=
  (digitalContinuous_boxProd_iff.mp hG.continuous_mul).2 a

/-- Right multiplication `x ↦ x * a` is digitally continuous in any digital ring. -/
lemma IsDigitalRing.continuous_mul_right {G : SimpleGraph V} [Ring V] (hG : G.IsDigitalRing)
    (a : V) : G.DigitalContinuous G (fun x : V ↦ x * a) :=
  (digitalContinuous_boxProd_iff.mp hG.continuous_mul).1 a

/-- A graph `G : SimpleGraph V` on a field `V` makes `V` a **digital field** if `G` is a digital
ring and inversion `x ↦ x⁻¹` is digitally continuous on `G.induce {x : V | x ≠ 0}`. -/
class IsDigitalField (G : SimpleGraph V) [Field V] : Prop extends IsDigitalRing G where
  /-- Multiplicative inversion is digitally continuous on `G.induce {x : V | x ≠ 0}`. -/
  continuous_inv_ne_zero :
    (G.induce {x : V | x ≠ 0}).DigitalContinuous (G.induce {x : V | x ≠ 0})
      (fun x ↦ ⟨x.1⁻¹, inv_ne_zero x.2⟩)

/-- Definitional unfolding of `SimpleGraph.IsDigitalField`. -/
lemma isDigitalField_def (G : SimpleGraph V) [Field V] :
    G.IsDigitalField =
      (G.IsDigitalRing ∧
        (G.induce {x : V | x ≠ 0}).DigitalContinuous (G.induce {x : V | x ≠ 0})
          (fun x ↦ ⟨x.1⁻¹, inv_ne_zero x.2⟩)) :=
  propext ⟨fun h ↦ ⟨h.toIsDigitalRing, h.continuous_inv_ne_zero⟩, fun ⟨_hr, hi⟩ ↦ ⟨hi⟩⟩

/-- Logical characterization of `SimpleGraph.IsDigitalField`. -/
lemma isDigitalField_iff {G : SimpleGraph V} [Field V] :
    G.IsDigitalField ↔
      G.IsDigitalRing ∧
        (G.induce {x : V | x ≠ 0}).DigitalContinuous (G.induce {x : V | x ≠ 0})
          (fun x ↦ ⟨x.1⁻¹, inv_ne_zero x.2⟩) :=
  ⟨fun h ↦ ⟨h.toIsDigitalRing, h.continuous_inv_ne_zero⟩, fun ⟨_hr, hi⟩ ↦ ⟨hi⟩⟩

/-- A **pseudo-digital ring** is a graph `G : SimpleGraph V` on a ring `V` whose underlying
additive group is a digital additive group. -/
class IsPseudoDigitalRing (G : SimpleGraph V) [Ring V] : Prop extends IsDigitalAddGroup G

/-- Definitional unfolding of `SimpleGraph.IsPseudoDigitalRing`. -/
lemma isPseudoDigitalRing_def (G : SimpleGraph V) [Ring V] :
    G.IsPseudoDigitalRing = G.IsDigitalAddGroup :=
  propext ⟨fun h ↦ h.toIsDigitalAddGroup, fun _h ↦ ⟨⟩⟩

/-- Logical characterization of `SimpleGraph.IsPseudoDigitalRing`. -/
lemma isPseudoDigitalRing_iff {G : SimpleGraph V} [Ring V] :
    G.IsPseudoDigitalRing ↔ G.IsDigitalAddGroup :=
  ⟨fun h ↦ h.toIsDigitalAddGroup, fun _h ↦ ⟨⟩⟩

/-- Every digital ring is a pseudo-digital ring. -/
lemma IsDigitalRing.toIsPseudoDigitalRing {G : SimpleGraph V} [Ring V] (_ : G.IsDigitalRing) :
    G.IsPseudoDigitalRing :=
  ⟨⟩

/-- A **pseudo-digital field** is a graph `G : SimpleGraph V` on a field `V` that is a digital
ring. -/
class IsPseudoDigitalField (G : SimpleGraph V) [Field V] : Prop extends IsDigitalRing G

/-- Definitional unfolding of `SimpleGraph.IsPseudoDigitalField`. -/
lemma isPseudoDigitalField_def (G : SimpleGraph V) [Field V] :
    G.IsPseudoDigitalField = G.IsDigitalRing :=
  propext ⟨fun h ↦ h.toIsDigitalRing, fun _h ↦ ⟨⟩⟩

/-- Logical characterization of `SimpleGraph.IsPseudoDigitalField`. -/
lemma isPseudoDigitalField_iff {G : SimpleGraph V} [Field V] :
    G.IsPseudoDigitalField ↔ G.IsDigitalRing :=
  ⟨fun h ↦ h.toIsDigitalRing, fun _h ↦ ⟨⟩⟩

/-- Every digital field is a pseudo-digital field. -/
lemma IsDigitalField.toIsPseudoDigitalField {G : SimpleGraph V} [Field V] (_ : G.IsDigitalField) :
    G.IsPseudoDigitalField :=
  ⟨⟩

/-- A subring `R : Subring V` is a **digital subring** of `(V, G)` if `G.induce (R : Set V)`
satisfies `IsDigitalRing`. -/
def IsDigitalSubring (G : SimpleGraph V) [Ring V] (R : Subring V) : Prop :=
  (G.induce (R : Set V) : SimpleGraph R).IsDigitalRing

/-- Definitional unfolding of `SimpleGraph.IsDigitalSubring`. -/
lemma isDigitalSubring_def (G : SimpleGraph V) [Ring V] (R : Subring V) :
    G.IsDigitalSubring R = (G.induce (R : Set V) : SimpleGraph R).IsDigitalRing := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalSubring`. -/
lemma isDigitalSubring_iff {G : SimpleGraph V} [Ring V] {R : Subring V} :
    G.IsDigitalSubring R ↔ (G.induce (R : Set V) : SimpleGraph R).IsDigitalRing := Iff.rfl

private lemma boxProd_induce_adj_coe {G : SimpleGraph V} {s : Set V} {p q : s × s}
    (hpq : (G.induce s □ G.induce s).Adj p q) : (G □ G).Adj (p.1.1, p.2.1) (q.1.1, q.2.1) :=
  (boxProd_adj.mp hpq).elim (fun ⟨h1, h2⟩ ↦ boxProd_adj.mpr (Or.inl ⟨h1, congrArg Subtype.val h2⟩))
    fun ⟨h2, h1⟩ ↦ boxProd_adj.mpr (Or.inr ⟨h2, congrArg Subtype.val h1⟩)

/-- Every subring of a digital ring is a digital subring. -/
theorem IsDigitalRing.isDigitalSubring {G : SimpleGraph V} [Ring V] (hG : G.IsDigitalRing)
    (R : Subring V) : G.IsDigitalSubring R :=
  { continuous_add := fun _ _ hpq ↦
      (hG.continuous_add (boxProd_induce_adj_coe hpq)).imp Subtype.ext id
    continuous_neg := fun _ _ hxy ↦ (hG.continuous_neg hxy).imp Subtype.ext id
    continuous_mul := fun _ _ hpq ↦
      (hG.continuous_mul (boxProd_induce_adj_coe hpq)).imp Subtype.ext id }

/-- A subring `R : Subring V` is a **connected digital subring** of `(V, G)` if it is a digital
subring whose induced subgraph is digitally connected. -/
def IsConnectedDigitalSubring (G : SimpleGraph V) [Ring V] (R : Subring V) : Prop :=
  G.IsDigitalSubring R ∧ (G.induce (R : Set V)).IsDigitalConnected

/-- Definitional unfolding of `SimpleGraph.IsConnectedDigitalSubring`. -/
lemma isConnectedDigitalSubring_def (G : SimpleGraph V) [Ring V] (R : Subring V) :
    G.IsConnectedDigitalSubring R =
      (G.IsDigitalSubring R ∧ (G.induce (R : Set V)).IsDigitalConnected) := rfl

/-- Logical characterization of `SimpleGraph.IsConnectedDigitalSubring`. -/
lemma isConnectedDigitalSubring_iff {G : SimpleGraph V} [Ring V] {R : Subring V} :
    G.IsConnectedDigitalSubring R ↔
      G.IsDigitalSubring R ∧ (G.induce (R : Set V)).IsDigitalConnected := Iff.rfl

/-- Connectedness of a digital subring is equivalent to `SimpleGraph.Connected` on `R`. -/
lemma isConnectedDigitalSubring_iff_connected {G : SimpleGraph V} [Ring V] {R : Subring V} :
    G.IsConnectedDigitalSubring R ↔ G.IsDigitalSubring R ∧ (G.induce (R : Set V)).Connected := by
  rw [isConnectedDigitalSubring_iff, isDigitalConnected_iff_preconnected]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

/-- A subfield `K : Subfield V` is a **digital subfield** of `(V, G)` if `G.induce (K : Set V)`
satisfies `IsDigitalField`. -/
def IsDigitalSubfield (G : SimpleGraph V) [Field V] (K : Subfield V) : Prop :=
  (G.induce (K : Set V) : SimpleGraph K).IsDigitalField

/-- Definitional unfolding of `SimpleGraph.IsDigitalSubfield`. -/
lemma isDigitalSubfield_def (G : SimpleGraph V) [Field V] (K : Subfield V) :
    G.IsDigitalSubfield K = (G.induce (K : Set V) : SimpleGraph K).IsDigitalField := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalSubfield`. -/
lemma isDigitalSubfield_iff {G : SimpleGraph V} [Field V] {K : Subfield V} :
    G.IsDigitalSubfield K ↔ (G.induce (K : Set V) : SimpleGraph K).IsDigitalField := Iff.rfl

/-- Every subfield of a digital field is a digital subfield. -/
theorem IsDigitalField.isDigitalSubfield {G : SimpleGraph V} [Field V] (hG : G.IsDigitalField)
    (K : Subfield V) : G.IsDigitalSubfield K :=
  { toIsDigitalRing := hG.toIsDigitalRing.isDigitalSubring K.toSubring
    continuous_inv_ne_zero := fun x y hxy ↦ by
      have hx0 : (x.1 : V) ≠ 0 := fun hx ↦ x.2 (Subtype.ext hx)
      have hy0 : (y.1 : V) ≠ 0 := fun hy ↦ y.2 (Subtype.ext hy)
      have hxy' : (G.induce {z : V | z ≠ 0}).Adj ⟨x.1, hx0⟩ ⟨y.1, hy0⟩ := hxy
      rcases hG.continuous_inv_ne_zero hxy' with heq | hinv
      · left
        exact Subtype.ext (Subtype.ext (congrArg (fun z : {z : V | z ≠ 0} ↦ z.1) heq))
      · exact Or.inr hinv }

/-- A subfield `K : Subfield V` is a **connected digital subfield** of `(V, G)` if it is a digital
subfield whose induced subgraph is digitally connected. -/
def IsConnectedDigitalSubfield (G : SimpleGraph V) [Field V] (K : Subfield V) : Prop :=
  G.IsDigitalSubfield K ∧ (G.induce (K : Set V)).IsDigitalConnected

/-- Definitional unfolding of `SimpleGraph.IsConnectedDigitalSubfield`. -/
lemma isConnectedDigitalSubfield_def (G : SimpleGraph V) [Field V] (K : Subfield V) :
    G.IsConnectedDigitalSubfield K =
      (G.IsDigitalSubfield K ∧ (G.induce (K : Set V)).IsDigitalConnected) := rfl

/-- Logical characterization of `SimpleGraph.IsConnectedDigitalSubfield`. -/
lemma isConnectedDigitalSubfield_iff {G : SimpleGraph V} [Field V] {K : Subfield V} :
    G.IsConnectedDigitalSubfield K ↔
      G.IsDigitalSubfield K ∧ (G.induce (K : Set V)).IsDigitalConnected := Iff.rfl

/-- Connectedness of a digital subfield is equivalent to `SimpleGraph.Connected` on `K`. -/
lemma isConnectedDigitalSubfield_iff_connected {G : SimpleGraph V} [Field V] {K : Subfield V} :
    G.IsConnectedDigitalSubfield K ↔ G.IsDigitalSubfield K ∧ (G.induce (K : Set V)).Connected := by
  rw [isConnectedDigitalSubfield_iff, isDigitalConnected_iff_preconnected]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩

/-- A map `h : V → W` is a **digital additive group isomorphism** from `(V, G₁)` to `(W, G₂)` if
it is both a digital isomorphism `PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h` and an
additive homomorphism. -/
def IsDigitalAddGroupIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [AddGroup V] [AddGroup W]
    (h : V → W) : Prop :=
  PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧ ∀ x y : V, h (x + y) = h x + h y

/-- A map `h : V → W` is a **digital group isomorphism** from `(V, G₁)` to `(W, G₂)` if it is
both a digital isomorphism `PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h` and a
multiplicative homomorphism. -/
@[to_additive existing]
def IsDigitalGroupIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Group V] [Group W]
    (h : V → W) : Prop :=
  PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧ ∀ x y : V, h (x * y) = h x * h y

/-- Definitional unfolding of `SimpleGraph.IsDigitalGroupIso`. -/
@[to_additive /-- Definitional unfolding of `SimpleGraph.IsDigitalAddGroupIso`. -/]
lemma isDigitalGroupIso_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Group V] [Group W]
    (h : V → W) :
    G₁.IsDigitalGroupIso G₂ h =
      (PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧ ∀ x y : V, h (x * y) = h x * h y) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsDigitalGroupIso`. -/
@[to_additive /-- Logical characterization of `SimpleGraph.IsDigitalAddGroupIso`. -/]
lemma isDigitalGroupIso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Group V] [Group W]
    {h : V → W} :
    G₁.IsDigitalGroupIso G₂ h ↔
      PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧ ∀ x y : V, h (x * y) = h x * h y :=
  Iff.rfl

/-- Bundle a `SimpleGraph.IsDigitalGroupIso` as a multiplicative equivalence `V ≃* W`. -/
@[to_additive
/-- Bundle a `SimpleGraph.IsDigitalAddGroupIso` as an additive equivalence `V ≃+ W`. -/]
noncomputable def IsDigitalGroupIso.toMulEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Group V] [Group W] {h : V → W} (hh : G₁.IsDigitalGroupIso G₂ h) : V ≃* W where
  toEquiv := Equiv.ofBijective h hh.1.1
  map_mul' := hh.2

/-- Evaluating `hh.toMulEquiv` on `x` yields `h x`. -/
@[to_additive (attr := simp) /-- Evaluating `hh.toAddEquiv` on `x` yields `h x`. -/]
lemma IsDigitalGroupIso.coe_toMulEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Group V] [Group W] {h : V → W} (hh : G₁.IsDigitalGroupIso G₂ h) :
    ⇑hh.toMulEquiv = h := rfl

/-- The identity map is a digital group isomorphism. -/
@[to_additive /-- The identity map is a digital additive group isomorphism. -/]
lemma isDigitalGroupIso_id (G : SimpleGraph V) [Group V] : G.IsDigitalGroupIso G id :=
  ⟨PaperLib.SimpleGraph.Digital.isDigitalIso_id G, fun _ _ ↦ rfl⟩

/-- Symmetry of `SimpleGraph.IsDigitalGroupIso`. -/
@[to_additive /-- Symmetry of `SimpleGraph.IsDigitalAddGroupIso`. -/]
theorem IsDigitalGroupIso.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Group V] [Group W]
    {h : V → W} (hh : G₁.IsDigitalGroupIso G₂ h) :
    G₂.IsDigitalGroupIso G₁ hh.toMulEquiv.symm := by
  refine ⟨?_, hh.toMulEquiv.symm.map_mul⟩
  rw [PaperLib.SimpleGraph.Digital.isDigitalIso_iff_bijective_and_adj_iff]
  refine ⟨hh.toMulEquiv.symm.bijective, fun x y ↦ ?_⟩
  have he : ∀ z : W, h (hh.toMulEquiv.symm z) = z := fun z ↦ hh.toMulEquiv.apply_symm_apply z
  have h0 := hh.1.adj_iff (x := hh.toMulEquiv.symm x) (y := hh.toMulEquiv.symm y)
  simpa only [he] using h0.symm

/-- Composition of digital group isomorphisms is a digital group isomorphism. -/
@[to_additive /-- Composition of digital additive group isomorphisms. -/]
theorem IsDigitalGroupIso.comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    [Group V] [Group W] [Group U] {g : W → U} {f : V → W}
    (hg : G₂.IsDigitalGroupIso G₃ g) (hf : G₁.IsDigitalGroupIso G₂ f) :
    G₁.IsDigitalGroupIso G₃ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ by simp [hf.2, hg.2]⟩

private lemma digitalContinuous_binop_of_equiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {h : V → W} (hiso : PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h) (e : W ≃ V)
    (he : ∀ w, h (e w) = w) {op₁ : V → V → V} {op₂ : W → W → W}
    (hop : ∀ a b : V, h (op₁ a b) = op₂ (h a) (h b))
    (hcont : (G₁ □ G₁).DigitalContinuous G₁ (fun p : V × V ↦ op₁ p.1 p.2)) :
    (G₂ □ G₂).DigitalContinuous G₂ (fun p : W × W ↦ op₂ p.1 p.2) := by
  have hadj : ∀ x y : W, G₁.Adj (e x) (e y) ↔ G₂.Adj x y := fun x y ↦ by
    have h0 := hiso.adj_iff (x := e x) (y := e y)
    simpa only [he] using h0
  intro p q hpq
  have hpq1 : (G₁ □ G₁).Adj (e p.1, e p.2) (e q.1, e q.2) := by
    rcases boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact boxProd_adj.mpr (Or.inl ⟨(hadj _ _).mpr h1, congrArg e h2⟩)
    · exact boxProd_adj.mpr (Or.inr ⟨(hadj _ _).mpr h2, congrArg e h1⟩)
  rcases hcont hpq1 with heq | hadj1
  · left; simpa only [hop, he] using congrArg h heq
  · right; simpa only [hop, he] using hiso.adj_iff.mp hadj1

/-- Transfer of `SimpleGraph.IsDigitalGroup` along a digital group isomorphism. -/
@[to_additive /-- Transfer of `SimpleGraph.IsDigitalAddGroup` along a digital additive group
isomorphism. -/]
theorem IsDigitalGroupIso.isDigitalGroup {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Group V] [Group W] {h : V → W} (hh : G₁.IsDigitalGroupIso G₂ h)
    (hG₁ : G₁.IsDigitalGroup) : G₂.IsDigitalGroup := by
  let e : V ≃* W := hh.toMulEquiv
  have he : ∀ w : W, h (e.symm w) = w := fun w ↦ e.apply_symm_apply w
  refine ⟨digitalContinuous_binop_of_equiv hh.1 e.symm.toEquiv he hh.2 hG₁.continuous_mul,
    fun x y hxy ↦ ?_⟩
  have hxy1 : G₁.Adj (e.symm x) (e.symm y) := by
    have h0 := hh.1.adj_iff (x := e.symm x) (y := e.symm y)
    have he1 : h (e.symm x) = x := he x
    have he2 : h (e.symm y) = y := he y
    rw [he1, he2] at h0
    exact h0.mpr hxy
  rcases hG₁.continuous_inv hxy1 with heq | hadj1
  · left
    have hval := congrArg e heq
    change e (e.symm x)⁻¹ = e (e.symm y)⁻¹ at hval
    simpa only [map_inv, e.apply_symm_apply] using hval
  · right
    have h0 := hh.1.adj_iff.mp hadj1
    change G₂.Adj (e (e.symm x)⁻¹) (e (e.symm y)⁻¹) at h0
    simpa only [map_inv, e.apply_symm_apply] using h0

/-- Biconditional transfer of `SimpleGraph.IsDigitalGroup` along a digital group isomorphism. -/
@[to_additive /-- Biconditional transfer of `SimpleGraph.IsDigitalAddGroup` along a digital
additive group isomorphism. -/]
theorem isDigitalGroup_iff_of_isDigitalGroupIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Group V] [Group W] {h : V → W} (hh : G₁.IsDigitalGroupIso G₂ h) :
    G₁.IsDigitalGroup ↔ G₂.IsDigitalGroup :=
  ⟨hh.isDigitalGroup, hh.symm.isDigitalGroup⟩

/-- A map `h : V → W` is a **digital ring isomorphism** from `(V, G₁)` to `(W, G₂)` if it is a
digital isomorphism `PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h` preserving addition and
multiplication. -/
def IsDigitalRingIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Ring V] [Ring W]
    (h : V → W) : Prop :=
  PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧ (∀ x y : V, h (x + y) = h x + h y) ∧
    (∀ x y : V, h (x * y) = h x * h y)

/-- Definitional unfolding of `SimpleGraph.IsDigitalRingIso`. -/
lemma isDigitalRingIso_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Ring V] [Ring W]
    (h : V → W) :
    G₁.IsDigitalRingIso G₂ h =
      (PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧
        (∀ x y : V, h (x + y) = h x + h y) ∧ (∀ x y : V, h (x * y) = h x * h y)) := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalRingIso`. -/
lemma isDigitalRingIso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Ring V] [Ring W]
    {h : V → W} :
    G₁.IsDigitalRingIso G₂ h ↔
      PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧
        (∀ x y : V, h (x + y) = h x + h y) ∧ (∀ x y : V, h (x * y) = h x * h y) := Iff.rfl

/-- Bundle a `SimpleGraph.IsDigitalRingIso` as a ring equivalence `V ≃+* W`. -/
noncomputable def IsDigitalRingIso.toRingEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Ring V] [Ring W] {h : V → W} (hh : G₁.IsDigitalRingIso G₂ h) : V ≃+* W where
  toEquiv := Equiv.ofBijective h hh.1.1
  map_mul' := hh.2.2
  map_add' := hh.2.1

/-- Evaluating `hh.toRingEquiv` on `x` yields `h x`. -/
@[simp]
lemma IsDigitalRingIso.coe_toRingEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Ring V] [Ring W] {h : V → W} (hh : G₁.IsDigitalRingIso G₂ h) :
    ⇑hh.toRingEquiv = h := rfl

/-- Every digital ring isomorphism restricts to a digital additive group isomorphism. -/
lemma IsDigitalRingIso.toIsDigitalAddGroupIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Ring V] [Ring W] {h : V → W} (hh : G₁.IsDigitalRingIso G₂ h) :
    G₁.IsDigitalAddGroupIso G₂ h := ⟨hh.1, hh.2.1⟩

/-- The identity map is a digital ring isomorphism. -/
lemma isDigitalRingIso_id (G : SimpleGraph V) [Ring V] : G.IsDigitalRingIso G id :=
  ⟨PaperLib.SimpleGraph.Digital.isDigitalIso_id G, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `SimpleGraph.IsDigitalRingIso`. -/
theorem IsDigitalRingIso.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Ring V] [Ring W]
    {h : V → W} (hh : G₁.IsDigitalRingIso G₂ h) :
    G₂.IsDigitalRingIso G₁ hh.toRingEquiv.symm :=
  ⟨hh.toIsDigitalAddGroupIso.symm.1, hh.toRingEquiv.symm.map_add, hh.toRingEquiv.symm.map_mul⟩

/-- Composition of digital ring isomorphisms is a digital ring isomorphism. -/
theorem IsDigitalRingIso.comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    [Ring V] [Ring W] [Ring U] {g : W → U} {f : V → W}
    (hg : G₂.IsDigitalRingIso G₃ g) (hf : G₁.IsDigitalRingIso G₂ f) :
    G₁.IsDigitalRingIso G₃ (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x y ↦ by simp [hf.2.1, hg.2.1], fun x y ↦ by simp [hf.2.2, hg.2.2]⟩

/-- Transfer of `SimpleGraph.IsDigitalRing` along a digital ring isomorphism. -/
theorem IsDigitalRingIso.isDigitalRing {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Ring V] [Ring W] {h : V → W} (hh : G₁.IsDigitalRingIso G₂ h)
    (hG₁ : G₁.IsDigitalRing) : G₂.IsDigitalRing :=
  { toIsDigitalAddGroup := hh.toIsDigitalAddGroupIso.isDigitalAddGroup hG₁.toIsDigitalAddGroup
    continuous_mul := digitalContinuous_binop_of_equiv hh.1 hh.toRingEquiv.symm.toEquiv
      (fun w ↦ hh.toRingEquiv.apply_symm_apply w) hh.2.2 hG₁.continuous_mul }

/-- Biconditional transfer of `SimpleGraph.IsDigitalRing` along a digital ring isomorphism. -/
theorem isDigitalRing_iff_of_isDigitalRingIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Ring V] [Ring W] {h : V → W} (hh : G₁.IsDigitalRingIso G₂ h) :
    G₁.IsDigitalRing ↔ G₂.IsDigitalRing :=
  ⟨hh.isDigitalRing, hh.symm.isDigitalRing⟩

/-- A map `h : V → W` is a **digital field isomorphism** from `(V, G₁)` to `(W, G₂)` if it is a
digital isomorphism `PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h` preserving addition and
multiplication. -/
def IsDigitalFieldIso (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Field V] [Field W]
    (h : V → W) : Prop :=
  PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧ (∀ x y : V, h (x + y) = h x + h y) ∧
    (∀ x y : V, h (x * y) = h x * h y)

/-- Definitional unfolding of `SimpleGraph.IsDigitalFieldIso`. -/
lemma isDigitalFieldIso_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) [Field V] [Field W]
    (h : V → W) :
    G₁.IsDigitalFieldIso G₂ h =
      (PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧
        (∀ x y : V, h (x + y) = h x + h y) ∧ (∀ x y : V, h (x * y) = h x * h y)) := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalFieldIso`. -/
lemma isDigitalFieldIso_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Field V] [Field W]
    {h : V → W} :
    G₁.IsDigitalFieldIso G₂ h ↔
      PaperLib.SimpleGraph.Digital.IsDigitalIso G₁ G₂ h ∧
        (∀ x y : V, h (x + y) = h x + h y) ∧ (∀ x y : V, h (x * y) = h x * h y) := Iff.rfl

/-- Every digital field isomorphism is a digital ring isomorphism. -/
lemma IsDigitalFieldIso.toIsDigitalRingIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Field V] [Field W] {h : V → W} (hh : G₁.IsDigitalFieldIso G₂ h) :
    G₁.IsDigitalRingIso G₂ h := hh

/-- Bundle a `SimpleGraph.IsDigitalFieldIso` as a ring equivalence `V ≃+* W`. -/
noncomputable def IsDigitalFieldIso.toRingEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Field V] [Field W] {h : V → W} (hh : G₁.IsDigitalFieldIso G₂ h) : V ≃+* W :=
  hh.toIsDigitalRingIso.toRingEquiv

/-- Evaluating `hh.toRingEquiv` on `x` yields `h x`. -/
@[simp]
lemma IsDigitalFieldIso.coe_toRingEquiv {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Field V] [Field W] {h : V → W} (hh : G₁.IsDigitalFieldIso G₂ h) :
    ⇑hh.toRingEquiv = h := rfl

/-- Symmetry of `SimpleGraph.IsDigitalFieldIso`. -/
theorem IsDigitalFieldIso.symm {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [Field V] [Field W]
    {h : V → W} (hh : G₁.IsDigitalFieldIso G₂ h) :
    G₂.IsDigitalFieldIso G₁ hh.toRingEquiv.symm := hh.toIsDigitalRingIso.symm

/-- Composition of digital field isomorphisms is a digital field isomorphism. -/
theorem IsDigitalFieldIso.comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    [Field V] [Field W] [Field U] {g : W → U} {f : V → W}
    (hg : G₂.IsDigitalFieldIso G₃ g) (hf : G₁.IsDigitalFieldIso G₂ f) :
    G₁.IsDigitalFieldIso G₃ (g ∘ f) := hg.toIsDigitalRingIso.comp hf.toIsDigitalRingIso

/-- Transfer of `SimpleGraph.IsDigitalField` along a digital field isomorphism. -/
theorem IsDigitalFieldIso.isDigitalField {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Field V] [Field W] {h : V → W} (hh : G₁.IsDigitalFieldIso G₂ h)
    (hG₁ : G₁.IsDigitalField) : G₂.IsDigitalField := by
  let e : V ≃+* W := hh.toRingEquiv
  refine { toIsDigitalRing := hh.toIsDigitalRingIso.isDigitalRing hG₁.toIsDigitalRing
           continuous_inv_ne_zero := fun x y hxy ↦ ?_ }
  have hx0 : e.symm x.1 ≠ 0 := fun h0 ↦
    x.2 (by have h1 := congrArg e h0; rwa [map_zero, e.apply_symm_apply] at h1)
  have hy0 : e.symm y.1 ≠ 0 := fun h0 ↦
    y.2 (by have h1 := congrArg e h0; rwa [map_zero, e.apply_symm_apply] at h1)
  have hxy1 : (G₁.induce {z : V | z ≠ 0}).Adj ⟨e.symm x.1, hx0⟩ ⟨e.symm y.1, hy0⟩ := by
    have h0 := hh.1.adj_iff (x := e.symm x.1) (y := e.symm y.1)
    have hex : h (e.symm x.1) = x.1 := e.apply_symm_apply x.1
    have hey : h (e.symm y.1) = y.1 := e.apply_symm_apply y.1
    rw [hex, hey] at h0
    exact h0.mpr hxy
  rcases hG₁.continuous_inv_ne_zero hxy1 with heq | hadj1
  · left; apply Subtype.ext
    have hval := congrArg (fun z : {z : V | z ≠ 0} ↦ e z.1) heq
    change e (e.symm x.1)⁻¹ = e (e.symm y.1)⁻¹ at hval
    simpa only [map_inv₀, e.apply_symm_apply] using hval
  · right
    have h0 := hh.1.adj_iff.mp hadj1
    change G₂.Adj (e (e.symm x.1)⁻¹) (e (e.symm y.1)⁻¹) at h0
    rw [map_inv₀, map_inv₀, e.apply_symm_apply, e.apply_symm_apply] at h0
    exact h0

/-- Biconditional transfer of `SimpleGraph.IsDigitalField` along a digital field isomorphism. -/
theorem isDigitalField_iff_of_isDigitalFieldIso {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [Field V] [Field W] {h : V → W} (hh : G₁.IsDigitalFieldIso G₂ h) :
    G₁.IsDigitalField ↔ G₂.IsDigitalField :=
  ⟨hh.isDigitalField, hh.symm.isDigitalField⟩

end DigitalAlgebraClasses

/-! ### 4. Lattice and Cyclic Algebraic Examples -/

section GridAndCycleInstances

open Combinatorics.Grid

/-- Every `k(t, n)`-adjacency grid graph `digitalGridGraph n t` on `ℤ^n` is a digital additive
group. -/
theorem isDigitalAddGroup_digitalGridGraph (n t : ℕ) : (digitalGridGraph n t).IsDigitalAddGroup :=
  ⟨fun p q hpq ↦ by
    rcases boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · have hadj := (digitalGridTranslateIso t q.2).map_adj_iff.mpr h1
      change (digitalGridGraph n t).Adj (p.1 + q.2) (q.1 + q.2) at hadj
      change p.1 + p.2 = q.1 + q.2 ∨ (digitalGridGraph n t).Adj (p.1 + p.2) (q.1 + q.2)
      rw [h2]; exact Or.inr hadj
    · have hadj := (digitalGridTranslateIso t q.1).map_adj_iff.mpr h2
      change (digitalGridGraph n t).Adj (p.2 + q.1) (q.2 + q.1) at hadj
      rw [add_comm p.2 q.1, add_comm q.2 q.1] at hadj
      change p.1 + p.2 = q.1 + q.2 ∨ (digitalGridGraph n t).Adj (p.1 + p.2) (q.1 + q.2)
      rw [h1]; exact Or.inr hadj,
   fun _ _ hxy ↦ Or.inr ((digitalGridNegIso n t).map_adj_iff.mpr hxy)⟩

/-- The `k(1, n)`-adjacency lattice graph `digitalGridGraph n 1` on `ℤ^n` is a digital additive
group for every `n : ℕ`. -/
theorem isDigitalAddGroup_digitalGridGraph_one (n : ℕ) :
    (digitalGridGraph n 1).IsDigitalAddGroup :=
  isDigitalAddGroup_digitalGridGraph n 1

/-- The `k(1, n)`-adjacency lattice graph `digitalGridGraph n 1` is a pseudo-digital ring for
every `n : ℕ`. -/
theorem isPseudoDigitalRing_digitalGridGraph_one (n : ℕ) :
    (digitalGridGraph n 1).IsPseudoDigitalRing :=
  { toIsDigitalAddGroup := isDigitalAddGroup_digitalGridGraph_one n }

/-- For every `n ≥ 1`, `digitalGridGraph n 1` on `ℤ^n` fails to be a digital ring: scaling the
adjacent pair `(2 e₀, 3 e₀)` by `2 e₀` separates `(4 e₀, 6 e₀)` to `ℓ∞`-distance `2`. -/
theorem not_isDigitalRing_digitalGridGraph_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ (digitalGridGraph n 1).IsDigitalRing := by
  intro hRing
  let i₀ : Fin n := ⟨0, hn⟩
  let x : Fin n → ℤ := intAxisPoint n i₀ 2
  let y : Fin n → ℤ := intAxisPoint n i₀ 3
  have hxy : (digitalGridGraph n 1).Adj x y := by
    rw [digitalGridGraph_adj_iff_coords]
    refine ⟨fun heq ↦ by simpa [x, y] using congrFun heq i₀, ?_, fun i ↦ ?_⟩
    · have hsub : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ⊆ {i₀} := fun i hi ↦ by
        rw [Finset.mem_filter] at hi; rw [Finset.mem_singleton]
        by_contra hne; exact hi.2 (by simp [x, y, hne])
      exact (Finset.card_le_card hsub).trans (by simp)
    · by_cases hi : i = i₀ <;> simp [x, y, hi]
  rcases hRing.continuous_mul (boxProd_adj_left.mpr hxy :
      (digitalGridGraph n 1 □ digitalGridGraph n 1).Adj (x, x) (y, x)) with heq | hadj
  · have h0 := congrFun heq i₀; simp [x, y, Pi.mul_apply] at h0
  · rw [digitalGridGraph_adj_iff_coords] at hadj
    rcases hadj.2.2 i₀ with heq | habs <;> simp [x, y, Pi.mul_apply] at *

/-- Canonical identification `ZMod l ≃ Fin l` for `l ≠ 0`, reducing to `Equiv.refl (Fin (m + 1))`
on `l = m + 1`. -/
def zmodFinEquiv : ∀ (l : ℕ) [NeZero l], ZMod l ≃ Fin l
  | 0, h => (h.ne _ rfl).elim
  | _ + 1, _ => Equiv.refl _

/-- On successor moduli `m + 1`, `SimpleGraph.zmodFinEquiv (m + 1)` is `Equiv.refl`. -/
@[simp]
lemma zmodFinEquiv_succ (m : ℕ) : zmodFinEquiv (m + 1) = Equiv.refl (Fin (m + 1)) := rfl

/-- Inverse of `SimpleGraph.zmodFinEquiv (m + 1)` is `Equiv.refl`. -/
lemma zmodFinEquiv_symm_succ (m : ℕ) :
    (zmodFinEquiv (m + 1)).symm = Equiv.refl (Fin (m + 1)) := rfl

/-- `SimpleGraph.zmodFinEquiv l` preserves the canonical representative `val`. -/
@[simp, grind =]
lemma val_zmodFinEquiv {l : ℕ} [NeZero l] (x : ZMod l) : (zmodFinEquiv l x).val = x.val := by
  cases l with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl

/-- The cycle graph on `ZMod l`: equal to `cycleGraph (m + 1)` on `ZMod (m + 1) = Fin (m + 1)`,
and `intLineGraph` on `ZMod 0 = ℤ`. -/
def cycleGraphZMod : (l : ℕ) → SimpleGraph (ZMod l)
  | 0 => intLineGraph
  | m + 1 => cycleGraph (m + 1)

/-- On `m + 1`, `SimpleGraph.cycleGraphZMod (m + 1)` is definitionally `cycleGraph (m + 1)`. -/
@[simp]
lemma cycleGraphZMod_succ (m : ℕ) : cycleGraphZMod (m + 1) = cycleGraph (m + 1) := rfl

/-- Graph isomorphism identifying `cycleGraphZMod l` with `cycleGraph l` for `l ≠ 0`. -/
def cycleGraphZModIso (l : ℕ) [NeZero l] : cycleGraphZMod l ≃g cycleGraph l where
  toEquiv := zmodFinEquiv l
  map_rel_iff' := by
    cases l with
    | zero => exact absurd (rfl : (0 : ℕ) = 0) (NeZero.ne 0)
    | succ m => exact fun {_ _} ↦ Iff.rfl

private lemma cycleGraphZMod_adj_iff {l : ℕ} (hl : 2 ≤ l) (x y : ZMod l) :
    (cycleGraphZMod l).Adj x y ↔ x - y = 1 ∨ y - x = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  rfl

/-- For every `l ≥ 3`, `cycleGraphZMod l` makes `ZMod l` a digital additive group. -/
theorem isDigitalAddGroup_cycleGraphZMod {l : ℕ} (hl : 3 ≤ l) :
    (cycleGraphZMod l).IsDigitalAddGroup := by
  refine ⟨fun p q hpq ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [cycleGraphZMod_adj_iff (by omega)]
    rcases boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rw [cycleGraphZMod_adj_iff (by omega)] at h1
      right; dsimp only; rw [h2]; simpa [add_sub_add_right_eq_sub] using h1
    · rw [cycleGraphZMod_adj_iff (by omega)] at h2
      right; dsimp only; rw [h1]; simpa [add_sub_add_left_eq_sub] using h2
  · rw [cycleGraphZMod_adj_iff (by omega)] at hxy ⊢
    right
    rcases hxy with h | h
    · right; simpa [sub_eq_add_neg, add_comm] using h
    · left; simpa [sub_eq_add_neg, add_comm] using h

/-- For every `l ≥ 3`, `cycleGraphZMod l` is a pseudo-digital ring. -/
theorem isPseudoDigitalRing_cycleGraphZMod {l : ℕ} (hl : 3 ≤ l) :
    (cycleGraphZMod l).IsPseudoDigitalRing :=
  { toIsDigitalAddGroup := isDigitalAddGroup_cycleGraphZMod hl }

/-- For every `l ≥ 4`, `cycleGraphZMod l` is not a digital ring: multiplying the adjacent pair
`(0, 1)` by `2` separates `0` and `2` in `ZMod l`. -/
theorem not_isDigitalRing_cycleGraphZMod {l : ℕ} (hl : 4 ≤ l) :
    ¬ (cycleGraphZMod l).IsDigitalRing := by
  intro hRing
  have hadj01 : (cycleGraphZMod l).Adj 0 1 :=
    (cycleGraphZMod_adj_iff (by omega) 0 1).mpr (Or.inr (sub_zero _))
  have hpq : (cycleGraphZMod l □ cycleGraphZMod l).Adj (0, (2 : ZMod l)) (1, 2) :=
    boxProd_adj_left.mpr hadj01
  rcases hRing.continuous_mul hpq with heq | hadj02
  · dsimp only at heq; rw [zero_mul, one_mul] at heq
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using heq.symm)
    have hle := Nat.le_of_dvd (by decide) hd
    omega
  · dsimp only at hadj02
    rw [zero_mul, one_mul, cycleGraphZMod_adj_iff (by omega), zero_sub, sub_zero] at hadj02
    rcases hadj02 with h | h
    · have h3 : ((3 : ℕ) : ZMod l) = 0 := by
        have h' : (3 : ZMod l) = 0 := by linear_combination -h
        simpa using h'
      have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 l).mp h3)
      omega
    · have h1 : ((1 : ℕ) : ZMod l) = 0 := by
        have h' : (1 : ZMod l) = 0 := by linear_combination h
        simpa using h'
      have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 1 l).mp h1)
      omega

/-- For every prime `l ≥ 5`, `cycleGraphZMod l` is not a digital field. -/
theorem not_isDigitalField_cycleGraphZMod {l : ℕ} [Fact l.Prime] (hl : 5 ≤ l) :
    ¬ (cycleGraphZMod l).IsDigitalField :=
  fun hField ↦ not_isDigitalRing_cycleGraphZMod (by omega) hField.toIsDigitalRing

/-- Sharpness witness: for every prime `l ≥ 5`, even inversion on `(ZMod l) \ {0}` fails
digital continuity on `cycleGraphZMod l` (tested on the adjacent pair `(1, 2)`). -/
theorem not_continuous_inv_ne_zero_cycleGraphZMod {l : ℕ} [Fact l.Prime] (hl : 5 ≤ l) :
    ¬ ((cycleGraphZMod l).induce {x : ZMod l | x ≠ 0}).DigitalContinuous
        ((cycleGraphZMod l).induce {x : ZMod l | x ≠ 0})
        (fun x ↦ ⟨x.1⁻¹, inv_ne_zero x.2⟩) := by
  intro hcont
  have h1ne : (1 : ZMod l) ≠ 0 := one_ne_zero
  have h2ne : (2 : ZMod l) ≠ 0 := fun h0 ↦ by
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h0))
    omega
  have hadj12 : ((cycleGraphZMod l).induce {x : ZMod l | x ≠ 0}).Adj ⟨1, h1ne⟩ ⟨2, h2ne⟩ :=
    (cycleGraphZMod_adj_iff (by omega) 1 2).mpr (Or.inr (by norm_num))
  rcases hcont hadj12 with heq | hadjinv
  · have hinv := congrArg (fun z : {x : ZMod l | x ≠ 0} ↦ z.1⁻¹) heq
    dsimp only at hinv; rw [inv_inv, inv_inv] at hinv
    exact h1ne (by linear_combination -hinv)
  · change (cycleGraphZMod l).Adj (1 : ZMod l)⁻¹ (2 : ZMod l)⁻¹ at hadjinv
    rw [inv_one, cycleGraphZMod_adj_iff (by omega)] at hadjinv
    rcases hadjinv with h | h
    · exact inv_ne_zero h2ne (by linear_combination -h)
    · have hinv2 : (2 : ZMod l)⁻¹ = 2 := by linear_combination h
      have h4 : (2 : ZMod l) * 2 = 1 :=
        calc (2 : ZMod l) * 2 = 2 * 2⁻¹ := by rw [hinv2]
          _ = 1 := mul_inv_cancel₀ h2ne
      have h3 : ((3 : ℕ) : ZMod l) = 0 := by
        have h3' : (3 : ZMod l) = 0 := by linear_combination h4
        simpa using h3'
      have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 l).mp h3)
      omega

/-- Sharpness witness: `cycleGraphZMod 2` (`≃ 𝔽₂`) is a digital field. -/
theorem isDigitalField_cycleGraphZMod_two : (cycleGraphZMod 2).IsDigitalField :=
  { continuous_add := fun p q _ ↦ by
      fin_cases p <;> fin_cases q <;>
        first
        | exact Or.inl rfl
        | exact Or.inr ((cycleGraphZMod_adj_iff (by decide) _ _).mpr (by decide))
    continuous_neg := fun x y _ ↦ by
      fin_cases x <;> fin_cases y <;>
        first
        | exact Or.inl rfl
        | exact Or.inr ((cycleGraphZMod_adj_iff (by decide) _ _).mpr (by decide))
    continuous_mul := fun p q _ ↦ by
      fin_cases p <;> fin_cases q <;>
        first
        | exact Or.inl rfl
        | exact Or.inr ((cycleGraphZMod_adj_iff (by decide) _ _).mpr (by decide))
    continuous_inv_ne_zero := fun x y _ ↦ by
      have hx : x.1 = 1 := by
        rcases x with ⟨x, hx0⟩; fin_cases x
        · exact False.elim (hx0 rfl)
        · rfl
      have hy : y.1 = 1 := by
        rcases y with ⟨y, hy0⟩; fin_cases y
        · exact False.elim (hy0 rfl)
        · rfl
      exact Or.inl (Subtype.ext (by simp [hx, hy])) }

/-- Sharpness witness: `cycleGraphZMod 3` (`≃ 𝔽₃`) is a digital field. -/
theorem isDigitalField_cycleGraphZMod_three : (cycleGraphZMod 3).IsDigitalField := by
  have htop : cycleGraphZMod 3 = (⊤ : SimpleGraph (ZMod 3)) := by
    rw [cycleGraphZMod_succ]; exact cycleGraph_three_eq_top
  exact
    { continuous_add := fun p q _ ↦ by
        by_cases h : p.1 + p.2 = q.1 + q.2
        · exact Or.inl h
        · exact Or.inr (by rw [htop]; exact h)
      continuous_neg := fun x y _ ↦ by
        by_cases h : -x = -y
        · exact Or.inl h
        · exact Or.inr (by rw [htop]; exact h)
      continuous_mul := fun p q _ ↦ by
        by_cases h : p.1 * p.2 = q.1 * q.2
        · exact Or.inl h
        · exact Or.inr (by rw [htop]; exact h)
      continuous_inv_ne_zero := fun x y _ ↦ by
        by_cases h : x.1⁻¹ = y.1⁻¹
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (by change (cycleGraphZMod 3).Adj _ _; rw [htop]; exact h) }

end GridAndCycleInstances

end SimpleGraph

namespace DigitalTopology

/-! ### 5. Binary Hypercube Digital Rings and the Field $\mathbb{F}_2$ -/

section BinaryCube

/-- The `n`-dimensional binary hypercube carrier `{0, 1}^n ⊆ ℤ^n`. -/
def binaryCubeCarrier (n : ℕ) : Set (Fin n → ℤ) :=
  {p | ∀ i : Fin n, p i = 0 ∨ p i = 1}

/-- Definitional unfolding of `DigitalTopology.binaryCubeCarrier`. -/
lemma binaryCubeCarrier_def (n : ℕ) :
    binaryCubeCarrier n = {p : Fin n → ℤ | ∀ i : Fin n, p i = 0 ∨ p i = 1} := rfl

/-- Membership characterization for `DigitalTopology.binaryCubeCarrier`. -/
@[simp, grind =]
lemma mem_binaryCubeCarrier_iff {n : ℕ} {p : Fin n → ℤ} :
    p ∈ binaryCubeCarrier n ↔ ∀ i : Fin n, p i = 0 ∨ p i = 1 := Iff.rfl

/-- Canonical bijection between `binaryCubeCarrier n` and `Fin n → ZMod 2`. -/
def binaryCubeEquivZMod (n : ℕ) : binaryCubeCarrier n ≃ (Fin n → ZMod 2) where
  toFun p i := (p.1 i : ZMod 2)
  invFun f := ⟨fun i ↦ ((f i).val : ℤ), fun i ↦ by dsimp only; have h := ZMod.val_lt (f i); omega⟩
  left_inv p := by
    apply Subtype.ext; ext i
    dsimp only
    rcases p.2 i with h | h
    · rw [h]; norm_num
    · rw [h, Int.cast_one]; decide
  right_inv f := by
    ext i; dsimp only; rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Forward coordinate evaluation of `DigitalTopology.binaryCubeEquivZMod`. -/
@[simp, grind =]
lemma binaryCubeEquivZMod_apply {n : ℕ} (p : binaryCubeCarrier n) (i : Fin n) :
    binaryCubeEquivZMod n p i = (p.1 i : ZMod 2) := rfl

/-- Inverse coordinate evaluation of `DigitalTopology.binaryCubeEquivZMod`. -/
@[simp, grind =]
lemma binaryCubeEquivZMod_symm_apply_coe {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    ((binaryCubeEquivZMod n).symm f).1 i = ((f i).val : ℤ) := rfl

/-- Commutative ring structure on `binaryCubeCarrier n` transported from `Fin n → ZMod 2`. -/
instance instCommRingBinaryCubeCarrier (n : ℕ) : CommRing (binaryCubeCarrier n) :=
  (binaryCubeEquivZMod n).commRing

/-- Ring equivalence identifying `binaryCubeCarrier n` with `Fin n → ZMod 2`. -/
def binaryCubeRingEquiv (n : ℕ) : binaryCubeCarrier n ≃+* (Fin n → ZMod 2) where
  toEquiv := binaryCubeEquivZMod n
  map_mul' x y := by simp [Equiv.mul_def]
  map_add' x y := by simp [Equiv.add_def]

/-- Coordinate evaluation of `DigitalTopology.binaryCubeRingEquiv`. -/
@[simp, grind =]
lemma binaryCubeRingEquiv_apply (n : ℕ) (p : binaryCubeCarrier n) (i : Fin n) :
    binaryCubeRingEquiv n p i = (p.1 i : ZMod 2) := rfl

private lemma binaryCubeCarrier_one_cases (a : binaryCubeCarrier 1) : a = 0 ∨ a = 1 := by
  rcases a.2 0 with h0 | h1
  · left
    have ha0 : binaryCubeRingEquiv 1 a = 0 := by
      ext i; rw [Fin.eq_zero i]; simp [binaryCubeRingEquiv, h0]
    exact (binaryCubeRingEquiv 1).injective (by rwa [map_zero])
  · right
    have ha1 : binaryCubeRingEquiv 1 a = 1 := by
      ext i; rw [Fin.eq_zero i]; simp [binaryCubeRingEquiv, h1]
    exact (binaryCubeRingEquiv 1).injective (by rwa [map_one])

/-- Field structure on `binaryCubeCarrier 1` (isomorphic to `ZMod 2`), sharing the underlying
`CommRing` instance `instCommRingBinaryCubeCarrier 1` without typeclass diamonds. -/
instance instFieldBinaryCubeCarrierOne : Field (binaryCubeCarrier 1) where
  toCommRing := instCommRingBinaryCubeCarrier 1
  inv := id
  div x y := x * y
  div_eq_mul_inv _ _ := rfl
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    have h0 := congrArg (fun x ↦ binaryCubeRingEquiv 1 x 0) h
    rw [map_zero, map_one] at h0
    exact zero_ne_one h0⟩
  mul_inv_cancel a ha := by
    rcases binaryCubeCarrier_one_cases a with rfl | rfl
    · exact False.elim (ha rfl)
    · simp
  inv_zero := rfl
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

private lemma toCommRing_instFieldBinaryCubeCarrierOne :
    instFieldBinaryCubeCarrierOne.toCommRing = instCommRingBinaryCubeCarrier 1 := rfl

private lemma binaryCube_adj_iff_ringEquiv {n : ℕ} {x y : binaryCubeCarrier n} :
    ((SimpleGraph.digitalGridGraph n 1).induce (binaryCubeCarrier n)).Adj x y ↔
      ∃ i₀ : Fin n, binaryCubeRingEquiv n x i₀ ≠ binaryCubeRingEquiv n y i₀ ∧
        ∀ j : Fin n, j ≠ i₀ → binaryCubeRingEquiv n x j = binaryCubeRingEquiv n y j := by
  change (SimpleGraph.digitalGridGraph n 1).Adj x.1 y.1 ↔ _
  rw [SimpleGraph.digitalGridGraph_one, SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
  have he : ∀ i : Fin n, binaryCubeRingEquiv n x i = binaryCubeRingEquiv n y i ↔ x.1 i = y.1 i :=
    fun i ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
      have hval := congrArg ZMod.val h
      simp only [binaryCubeRingEquiv_apply] at hval
      rcases x.2 i with hx | hx <;> rcases y.2 i with hy | hy
      · exact hx.trans hy.symm
      · rw [hx, hy] at hval
        exact False.elim ((by decide : (0 : ZMod 2).val ≠ (1 : ZMod 2).val) hval)
      · rw [hx, hy] at hval
        exact False.elim ((by decide : (1 : ZMod 2).val ≠ (0 : ZMod 2).val) hval)
      · exact hx.trans hy.symm
  refine ⟨?_, ?_⟩
  · rintro ⟨i₀, hrest, habs⟩
    refine ⟨i₀, fun h0 ↦ ?_, fun j hj ↦ (he j).mpr (hrest j hj)⟩
    rw [he i₀] at h0; simp [h0] at habs
  · rintro ⟨i₀, hne, hrest⟩
    refine ⟨i₀, fun j hj ↦ (he j).mp (hrest j hj), ?_⟩
    have hne' : x.1 i₀ ≠ y.1 i₀ := fun h0 ↦ hne ((he i₀).mpr h0)
    rcases x.2 i₀ with hx | hx <;> rcases y.2 i₀ with hy | hy <;>
      first | exact False.elim (hne' (hx.trans hy.symm)) | simp [hx, hy]

/-- For every `n : ℕ`, the induced `k(1, n)`-graph on `binaryCubeCarrier n` (the `n`-dimensional
hypercube `Q_n`) makes `binaryCubeCarrier n` a digital ring. -/
theorem isDigitalRing_induce_binaryCubeCarrier (n : ℕ) :
    ((SimpleGraph.digitalGridGraph n 1).induce (binaryCubeCarrier n) :
      SimpleGraph (binaryCubeCarrier n)).IsDigitalRing := by
  let G := (SimpleGraph.digitalGridGraph n 1).induce (binaryCubeCarrier n)
  let e := binaryCubeRingEquiv n
  have hadj_add : ∀ x y z : binaryCubeCarrier n, G.Adj x y → G.Adj (x + z) (y + z) := by
    intro x y z hxy
    obtain ⟨i₀, hne, hrest⟩ := binaryCube_adj_iff_ringEquiv.mp hxy
    refine binaryCube_adj_iff_ringEquiv.mpr ⟨i₀, ?_, fun j hj ↦ ?_⟩
    · simp only [map_add, Pi.add_apply]; exact fun h ↦ hne (add_right_cancel h)
    · simp only [map_add, Pi.add_apply, hrest j hj]
  have hcont_mul : ∀ x y z : binaryCubeCarrier n,
      G.Adj x y → x * z = y * z ∨ G.Adj (x * z) (y * z) := by
    intro x y z hxy
    obtain ⟨i₀, _, hrest⟩ := binaryCube_adj_iff_ringEquiv.mp hxy
    by_cases hmul : e (x * z) i₀ = e (y * z) i₀
    · left; apply e.injective; ext j
      by_cases hj : j = i₀
      · subst hj; exact hmul
      · simp only [e, map_mul, Pi.mul_apply, hrest j hj]
    · exact Or.inr (binaryCube_adj_iff_ringEquiv.mpr ⟨i₀, hmul, fun j hj ↦ by
        simp only [map_mul, Pi.mul_apply, hrest j hj]⟩)
  exact
    { continuous_add := fun p q hpq ↦ by
        rcases SimpleGraph.boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · change p.1 + p.2 = q.1 + q.2 ∨ G.Adj (p.1 + p.2) (q.1 + q.2)
          rw [h2]; exact Or.inr (hadj_add p.1 q.1 q.2 h1)
        · change p.1 + p.2 = q.1 + q.2 ∨ G.Adj (p.1 + p.2) (q.1 + q.2)
          rw [h1, add_comm q.1 p.2, add_comm q.1 q.2]; exact Or.inr (hadj_add p.2 q.2 q.1 h2)
      continuous_neg := fun x y hxy ↦ by
        obtain ⟨i₀, hne, hrest⟩ := binaryCube_adj_iff_ringEquiv.mp hxy
        refine Or.inr (binaryCube_adj_iff_ringEquiv.mpr ⟨i₀, ?_, fun j hj ↦ ?_⟩)
        · simp only [map_neg, Pi.neg_apply]; exact fun h ↦ hne (neg_inj.mp h)
        · simp only [map_neg, Pi.neg_apply, hrest j hj]
      continuous_mul := fun p q hpq ↦ by
        rcases SimpleGraph.boxProd_adj.mp hpq with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · change p.1 * p.2 = q.1 * q.2 ∨ G.Adj (p.1 * p.2) (q.1 * q.2)
          rw [h2]; exact hcont_mul p.1 q.1 q.2 h1
        · change p.1 * p.2 = q.1 * q.2 ∨ G.Adj (p.1 * p.2) (q.1 * q.2)
          rw [h1, mul_comm q.1 p.2, mul_comm q.1 q.2]; exact hcont_mul p.2 q.2 q.1 h2 }

/-- The `1`-dimensional binary hypercube `binaryCubeCarrier 1` (equipped with its induced
`k(1, 1)`-graph `K₂` and `Field` structure isomorphic to `𝔽₂`) is a digital field. -/
theorem isDigitalField_induce_binaryCubeCarrier_one :
    ((SimpleGraph.digitalGridGraph 1 1).induce (binaryCubeCarrier 1) :
      SimpleGraph (binaryCubeCarrier 1)).IsDigitalField :=
  { toIsDigitalRing := isDigitalRing_induce_binaryCubeCarrier 1
    continuous_inv_ne_zero := fun x y _ ↦ Or.inl (Subtype.ext (by
      have hx1 : x.1 = 1 := (binaryCubeCarrier_one_cases x.1).resolve_left x.2
      have hy1 : y.1 = 1 := (binaryCubeCarrier_one_cases y.1).resolve_left y.2
      change x.1⁻¹ = y.1⁻¹
      rw [hx1, hy1])) }

/-- Concrete digital image `(binaryCubeCarrier n, k(1, n))` for `1 ≤ n`. -/
def DigitalImage.binaryCube (n : ℕ) (hn : 1 ≤ n) : DigitalImage where
  dim := n
  dim_pos := hn
  adjParam := 1
  adjParam_pos := le_rfl
  adjParam_le := hn
  carrier := binaryCubeCarrier n

end BinaryCube

end DigitalTopology
