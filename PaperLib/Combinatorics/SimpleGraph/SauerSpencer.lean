module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Ring

/-!
# Sauer–Spencer Graph Packing Theorem

This module proves the Sauer–Spencer–Catlin edge-disjoint graph packing theorem for finite simple
graphs: if `G` and `H` are simple graphs on a finite vertex type `V` satisfying
`2 * G.maxDegree * H.maxDegree < Fintype.card V`, then there exists a bijection `φ : V ≃ V` such
that `G.map φ.toEmbedding` and `H` are edge-disjoint (`Disjoint (G.map φ.toEmbedding) H`).

## Main declarations

- `SimpleGraph.exists_disjoint_map_of_two_mul_maxDegree_lt`: Sauer–Spencer packing theorem on a
  common finite vertex type `V`.
- `SimpleGraph.exists_disjoint_iso_of_two_mul_maxDegree_lt`: packing stated via an isomorphic copy
  `G' ≤ Hᶜ` (`G ≃g G'`).
- `SimpleGraph.exists_edgeDisjoint_packing_of_two_mul_maxDegree_lt`: packing of two graphs on
  possibly distinct finite vertex types `V` and `W` of equal cardinality.
- `SimpleGraph.witness_disjoint_map_top_two_fin_five` and
  `SimpleGraph.not_exists_disjoint_map_path_three_top_three`: positive witness and sharpness
  boundary witness.
-/

public section

open Finset

namespace SimpleGraph

section SauerSpencer

/-- Characterization of adjacency in `G.map φ.toEmbedding` via `φ.symm`. -/
private lemma map_equiv_adj_iff {V : Type*} (G : SimpleGraph V) (φ : V ≃ V) (a b : V) :
    (G.map φ.toEmbedding).Adj a b ↔ G.Adj (φ.symm a) (φ.symm b) := by
  have h := (Iso.map φ G).map_rel_iff (a := φ.symm a) (b := φ.symm b)
  simpa [Iso.map_apply, Equiv.coe_toEmbedding, φ.apply_symm_apply] using h

/-- Number of overlapping edges between `G.map φ.toEmbedding` and `H` via `Set.ncard`. -/
private noncomputable def overlapCount {V : Type*} (G H : SimpleGraph V) (φ : V ≃ V) : ℕ :=
  ((G.map φ.toEmbedding ⊓ H).edgeSet).ncard

private lemma overlapCount_eq_zero_iff {V : Type*} [Finite V] (G H : SimpleGraph V) (φ : V ≃ V) :
    overlapCount G H φ = 0 ↔ Disjoint (G.map φ.toEmbedding) H := by
  rw [overlapCount, Set.ncard_eq_zero (Set.toFinite _), Set.ext_iff]
  simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.disjoint_left]
  constructor
  · intro h u v hG hH
    exact h s(u, v) ⟨hG, hH⟩
  · intro h e
    induction e using Sym2.inductionOn with
    | hf u v =>
      change ¬ ((G.map φ.toEmbedding).Adj u v ∧ H.Adj u v)
      rintro ⟨hG, hH⟩
      exact h u v hG hH

variable {V : Type*} [Fintype V]

/-- Two-hop neighborhood bound `#{w | ∃ z ∈ H.neighborFinset v, G.Adj (φ.symm w) (φ.symm z)} ≤
G.maxDegree * H.maxDegree`. -/
private lemma card_forbidden_left (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : V ≃ V) (v : V) :
    #(Finset.univ.filter fun w : V ↦
      ∃ z ∈ H.neighborFinset v, G.Adj (φ.symm w) (φ.symm z)) ≤
      G.maxDegree * H.maxDegree := by
  classical
  let S : Finset V :=
    (H.neighborFinset v).biUnion fun z ↦ (G.neighborFinset (φ.symm z)).map φ.toEmbedding
  have hsub : (Finset.univ.filter fun w : V ↦
      ∃ z ∈ H.neighborFinset v, G.Adj (φ.symm w) (φ.symm z)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨z, hz, hadj⟩
    refine Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_map.mpr ?_⟩
    exact ⟨φ.symm w, (G.mem_neighborFinset (φ.symm z) (φ.symm w)).mpr hadj.symm,
      φ.apply_symm_apply w⟩
  calc #(Finset.univ.filter fun w : V ↦
        ∃ z ∈ H.neighborFinset v, G.Adj (φ.symm w) (φ.symm z))
      ≤ #S := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ H.neighborFinset v, #((G.neighborFinset (φ.symm z)).map φ.toEmbedding) :=
        Finset.card_biUnion_le
    _ = ∑ z ∈ H.neighborFinset v, G.degree (φ.symm z) := by
        simp [card_neighborFinset_eq_degree]
    _ ≤ ∑ _z ∈ H.neighborFinset v, G.maxDegree :=
        Finset.sum_le_sum fun z _ ↦ G.degree_le_maxDegree (φ.symm z)
    _ = H.degree v * G.maxDegree := by
        simp [card_neighborFinset_eq_degree]
    _ ≤ H.maxDegree * G.maxDegree := Nat.mul_le_mul_right _ (H.degree_le_maxDegree v)
    _ = G.maxDegree * H.maxDegree := Nat.mul_comm _ _

/-- Symmetric two-hop neighborhood bound `#{w | ∃ z ∈ G.neighborFinset (φ.symm v),
H.Adj w (φ z)} ≤ G.maxDegree * H.maxDegree`. -/
private lemma card_forbidden_right (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : V ≃ V) (v : V) :
    #(Finset.univ.filter fun w : V ↦
      ∃ z ∈ G.neighborFinset (φ.symm v), H.Adj w (φ z)) ≤
      G.maxDegree * H.maxDegree := by
  classical
  let S : Finset V :=
    (G.neighborFinset (φ.symm v)).biUnion fun z ↦ H.neighborFinset (φ z)
  have hsub : (Finset.univ.filter fun w : V ↦
      ∃ z ∈ G.neighborFinset (φ.symm v), H.Adj w (φ z)) ⊆ S := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨z, hz, hadj⟩
    exact Finset.mem_biUnion.mpr ⟨z, hz, (H.mem_neighborFinset (φ z) w).mpr hadj.symm⟩
  calc #(Finset.univ.filter fun w : V ↦
        ∃ z ∈ G.neighborFinset (φ.symm v), H.Adj w (φ z))
      ≤ #S := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ G.neighborFinset (φ.symm v), #(H.neighborFinset (φ z)) :=
        Finset.card_biUnion_le
    _ = ∑ z ∈ G.neighborFinset (φ.symm v), H.degree (φ z) := by
        simp [card_neighborFinset_eq_degree]
    _ ≤ ∑ _z ∈ G.neighborFinset (φ.symm v), H.maxDegree :=
        Finset.sum_le_sum fun z _ ↦ H.degree_le_maxDegree (φ z)
    _ = G.degree (φ.symm v) * H.maxDegree := by
        simp [card_neighborFinset_eq_degree]
    _ ≤ G.maxDegree * H.maxDegree := Nat.mul_le_mul_right _ (G.degree_le_maxDegree (φ.symm v))

/-- Switching `v` and `w` strictly decreases `overlapCount` whenever `{u, v}` overlaps under `φ`
and `w` avoids both two-hop forbidden sets. -/
private lemma overlapCount_swap_lt (G H : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    {u v w : V} (φ φ' : V ≃ V) (hφ' : ∀ x : V, φ'.symm x = φ.symm (Equiv.swap v w x))
    (hHvu : H.Adj v u) (hGvu : G.Adj (φ.symm v) (φ.symm u))
    (hu_ne_w : u ≠ w)
    (hw1 : ¬ ∃ z ∈ H.neighborFinset v, G.Adj (φ.symm w) (φ.symm z))
    (hw2 : ¬ ∃ z ∈ G.neighborFinset (φ.symm v), H.Adj w (φ z)) :
    overlapCount G H φ' < overlapCount G H φ := by
  have hsub : (G.map φ'.toEmbedding ⊓ H).edgeSet ⊆ (G.map φ.toEmbedding ⊓ H).edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf a b =>
      change (G.map φ'.toEmbedding).Adj a b ∧ H.Adj a b at he
      change (G.map φ.toEmbedding).Adj a b ∧ H.Adj a b
      rcases he with ⟨hGab', hHab⟩
      rw [map_equiv_adj_iff, hφ', hφ'] at hGab'
      by_cases h_vw : (a = v ∧ b = w) ∨ (a = w ∧ b = v)
      · rcases h_vw with ⟨hav, hbw⟩ | ⟨haw, hbv⟩
        · rw [hav, hbw, Equiv.swap_apply_left, Equiv.swap_apply_right] at hGab'
          rw [hav, hbw] at hHab ⊢
          exact ⟨(map_equiv_adj_iff G φ v w).mpr hGab'.symm, hHab⟩
        · rw [haw, hbv, Equiv.swap_apply_right, Equiv.swap_apply_left] at hGab'
          rw [haw, hbv] at hHab ⊢
          exact ⟨(map_equiv_adj_iff G φ w v).mpr hGab'.symm, hHab⟩
      · have ha_ne_v : a ≠ v := by
          intro hav
          have hbw : b ≠ w := fun hbw ↦ h_vw (Or.inl ⟨hav, hbw⟩)
          have hbv : b ≠ v := by
            rw [hav] at hHab
            exact (H.ne_of_adj hHab).symm
          rw [hav, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbv hbw] at hGab'
          rw [hav] at hHab
          exact hw1 ⟨b, (H.mem_neighborFinset v b).mpr hHab, hGab'⟩
        have hb_ne_v : b ≠ v := by
          intro hbv
          have haw : a ≠ w := fun haw ↦ h_vw (Or.inr ⟨haw, hbv⟩)
          have hav : a ≠ v := by
            rw [hbv] at hHab
            exact H.ne_of_adj hHab
          rw [hbv, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hav haw] at hGab'
          rw [hbv] at hHab
          exact hw1 ⟨a, (H.mem_neighborFinset v a).mpr hHab.symm, hGab'.symm⟩
        have ha_ne_w : a ≠ w := by
          intro haw
          have hbw : b ≠ w := by
            rw [haw] at hHab
            exact (H.ne_of_adj hHab).symm
          rw [haw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb_ne_v hbw] at hGab'
          rw [haw] at hHab
          exact hw2 ⟨φ.symm b, (G.mem_neighborFinset (φ.symm v) (φ.symm b)).mpr hGab', by
            simpa [φ.apply_symm_apply] using hHab⟩
        have hb_ne_w : b ≠ w := by
          intro hbw
          have haw : a ≠ w := by
            rw [hbw] at hHab
            exact H.ne_of_adj hHab
          rw [hbw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha_ne_v haw] at hGab'
          rw [hbw] at hHab
          exact hw2 ⟨φ.symm a, (G.mem_neighborFinset (φ.symm v) (φ.symm a)).mpr hGab'.symm, by
            simpa [φ.apply_symm_apply] using hHab.symm⟩
        rw [Equiv.swap_apply_of_ne_of_ne ha_ne_v ha_ne_w,
          Equiv.swap_apply_of_ne_of_ne hb_ne_v hb_ne_w] at hGab'
        exact ⟨(map_equiv_adj_iff G φ a b).mpr hGab', hHab⟩
  refine Set.ncard_lt_ncard ⟨hsub, ?_⟩ (Set.toFinite _)
  intro hsup
  have hvu_mem : s(v, u) ∈ (G.map φ.toEmbedding ⊓ H).edgeSet :=
    ⟨(map_equiv_adj_iff G φ v u).mpr hGvu, hHvu⟩
  have hvu_mem' : (G.map φ'.toEmbedding).Adj v u ∧ H.Adj v u := hsup hvu_mem
  rcases hvu_mem' with ⟨hGvu', _⟩
  rw [map_equiv_adj_iff, hφ', hφ'] at hGvu'
  have hu_ne_v : u ≠ v := (H.ne_of_adj hHvu).symm
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hu_ne_v hu_ne_w] at hGvu'
  exact hw1 ⟨u, (H.mem_neighborFinset v u).mpr hHvu, hGvu'⟩

/-- **Sauer–Spencer–Catlin Graph Packing Theorem**: If `G` and `H` are simple graphs on a finite
vertex type `V` satisfying `2 * G.maxDegree * H.maxDegree < Fintype.card V`, then there exists a
bijection `φ : V ≃ V` such that `G.map φ.toEmbedding` and `H` are edge-disjoint. -/
theorem exists_disjoint_map_of_two_mul_maxDegree_lt (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : 2 * G.maxDegree * H.maxDegree < Fintype.card V) :
    ∃ φ : V ≃ V, Disjoint (G.map φ.toEmbedding) H := by
  classical
  have hne : (Finset.univ : Finset (Equiv.Perm V)).Nonempty :=
    ⟨Equiv.refl V, Finset.mem_univ _⟩
  obtain ⟨φ, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm V))
    (overlapCount G H) hne
  refine ⟨φ, (overlapCount_eq_zero_iff G H φ).mp ?_⟩
  by_cases hzero : overlapCount G H φ = 0
  · exact hzero
  · exfalso
    have hnonempty : ((G.map φ.toEmbedding ⊓ H).edgeSet).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero hzero)
    rcases hnonempty with ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf v u =>
      change (G.map φ.toEmbedding).Adj v u ∧ H.Adj v u at he
      rcases he with ⟨hGvu', hHvu⟩
      have hGvu : G.Adj (φ.symm v) (φ.symm u) := (map_equiv_adj_iff G φ v u).mp hGvu'
      let F₁ : Finset V := Finset.univ.filter fun w : V ↦
        ∃ z ∈ H.neighborFinset v, G.Adj (φ.symm w) (φ.symm z)
      let F₂ : Finset V := Finset.univ.filter fun w : V ↦
        ∃ z ∈ G.neighborFinset (φ.symm v), H.Adj w (φ z)
      have hv_inter : v ∈ F₁ ∩ F₂ := by
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, F₁, F₂]
        exact ⟨⟨u, (H.mem_neighborFinset v u).mpr hHvu, hGvu⟩,
          ⟨φ.symm u, (G.mem_neighborFinset (φ.symm v) (φ.symm u)).mpr hGvu, by
            rw [φ.apply_symm_apply]; exact hHvu⟩⟩
      have hcard_inter : 1 ≤ #(F₁ ∩ F₂) := Finset.card_pos.mpr ⟨v, hv_inter⟩
      have hunion_lt : #((F₁ ∪ F₂) ∪ {u}) < #(Finset.univ : Finset V) := by
        have h1 : #(F₁ ∪ F₂) + #(F₁ ∩ F₂) = #F₁ + #F₂ := Finset.card_union_add_card_inter F₁ F₂
        have h2 : #F₁ ≤ G.maxDegree * H.maxDegree := card_forbidden_left G H φ v
        have h3 : #F₂ ≤ G.maxDegree * H.maxDegree := card_forbidden_right G H φ v
        have h4 : #((F₁ ∪ F₂) ∪ {u}) ≤ #(F₁ ∪ F₂) + 1 := Finset.card_union_le _ _
        calc #((F₁ ∪ F₂) ∪ {u}) ≤ #(F₁ ∪ F₂) + 1 := h4
          _ ≤ #F₁ + #F₂ := by omega
          _ ≤ G.maxDegree * H.maxDegree + G.maxDegree * H.maxDegree := Nat.add_le_add h2 h3
          _ = 2 * G.maxDegree * H.maxDegree := by ring
          _ < Fintype.card V := hdeg
          _ = #(Finset.univ : Finset V) := (Finset.card_univ).symm
      obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, F₁, F₂] at hw_not
      have hlt := overlapCount_swap_lt G H φ (φ.trans (Equiv.swap v w)) (fun _ ↦ rfl)
        hHvu hGvu (Ne.symm hw_not.2) hw_not.1.1 hw_not.1.2
      exact Nat.not_lt_of_ge (hmin (φ.trans (Equiv.swap v w)) (Finset.mem_univ _)) hlt

/-- Corollary of the Sauer–Spencer theorem phrased in terms of a subgraph `G' ≤ Hᶜ` isomorphic
to `G`. -/
theorem exists_disjoint_iso_of_two_mul_maxDegree_lt (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeg : 2 * G.maxDegree * H.maxDegree < Fintype.card V) :
    ∃ G' : SimpleGraph V, Nonempty (G ≃g G') ∧ Disjoint G' H := by
  obtain ⟨φ, hdisj⟩ := exists_disjoint_map_of_two_mul_maxDegree_lt G H hdeg
  exact ⟨G.map φ.toEmbedding, ⟨Iso.map φ G⟩, hdisj⟩

/-- Two-type version of the Sauer–Spencer packing theorem: given graphs `G` on `V` and `H` on `W`
with `Fintype.card V = Fintype.card W` and `2 * G.maxDegree * H.maxDegree < Fintype.card W`, there
exists a bijection `ψ : V ≃ W` such that `G.map ψ.toEmbedding` and `H` are edge-disjoint. -/
theorem exists_edgeDisjoint_packing_of_two_mul_maxDegree_lt {W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hcard : Fintype.card V = Fintype.card W)
    (hdeg : 2 * G.maxDegree * H.maxDegree < Fintype.card W) :
    ∃ ψ : V ≃ W, Disjoint (G.map ψ.toEmbedding) H := by
  classical
  let e₀ : V ≃ W := Fintype.equivOfCardEq hcard
  let G₀ : SimpleGraph W := G.map e₀.toEmbedding
  have hmax : G₀.maxDegree = G.maxDegree := (Iso.map e₀ G).maxDegree_eq.symm
  have hdeg' : 2 * G₀.maxDegree * H.maxDegree < Fintype.card W := by rwa [hmax]
  obtain ⟨φ, hdisj⟩ := exists_disjoint_map_of_two_mul_maxDegree_lt G₀ H hdeg'
  refine ⟨e₀.trans φ, ?_⟩
  have hmap : G.map (e₀.trans φ).toEmbedding = G₀.map φ.toEmbedding := by
    ext x y
    have h1 := (Iso.map (e₀.trans φ) G).map_rel_iff (a := (e₀.trans φ).symm x)
      (b := (e₀.trans φ).symm y)
    have h2 := (Iso.map φ G₀).map_rel_iff (a := φ.symm x) (b := φ.symm y)
    have h3 := (Iso.map e₀ G).map_rel_iff (a := e₀.symm (φ.symm x)) (b := e₀.symm (φ.symm y))
    simp only [Iso.map_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply, G₀] at h1 h2 h3
    exact h1.trans (h3.symm.trans h2.symm)
  rwa [hmap]

/-- Positive witness for the Sauer–Spencer theorem on `Fin 5`: two copies of `K₂` on `Fin 5`
have `2 * 1 * 1 = 2 < 5` and pack edge-disjointly. -/
theorem witness_disjoint_map_top_two_fin_five :
    let G : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet {s((0 : Fin 5), 1)}
    ∃ φ : Fin 5 ≃ Fin 5, Disjoint (G.map φ.toEmbedding) G := by
  intro G
  let φ : Fin 5 ≃ Fin 5 := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  refine ⟨φ, ?_⟩
  rw [SimpleGraph.disjoint_left]
  intro u v huv hGuv
  rw [map_equiv_adj_iff] at huv
  simp only [G, fromEdgeSet_adj, Set.mem_singleton_iff, ne_eq, Sym2.eq_iff] at huv hGuv
  fin_cases u <;> fin_cases v <;> revert huv hGuv <;> decide

/-- Sharpness witness for the Sauer–Spencer theorem on `Fin 3`: the 2-edge path `P₃` and
the complete graph `K₃ = ⊤` on `Fin 3` (`2 * 2 * 2 = 8 ≮ 3`) cannot pack edge-disjointly. -/
theorem not_exists_disjoint_map_path_three_top_three :
    let P : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}
    ¬ ∃ φ : Fin 3 ≃ Fin 3, Disjoint (P.map φ.toEmbedding) (⊤ : SimpleGraph (Fin 3)) := by
  intro P ⟨φ, hdisj⟩
  rw [SimpleGraph.disjoint_left] at hdisj
  have hP01 : P.Adj 0 1 := by simp [P, fromEdgeSet_adj]
  have hmap : (P.map φ.toEmbedding).Adj (φ 0) (φ 1) := by
    rw [map_equiv_adj_iff]
    simpa [φ.symm_apply_apply] using hP01
  have htop : (⊤ : SimpleGraph (Fin 3)).Adj (φ 0) (φ 1) := by
    rw [top_adj]
    exact φ.injective.ne (by decide)
  exact hdisj (φ 0) (φ 1) hmap htop

end SauerSpencer

end SimpleGraph
