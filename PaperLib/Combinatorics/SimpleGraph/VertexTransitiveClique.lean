module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Fintype.Perm

/-!
# Clique-Coclique Bounds, Subconstituent Formulas, and Fiber Unions

Reusable graph theory for clique numbers (`SimpleGraph.cliqueNum`) and independence numbers
(`SimpleGraph.indepNum`) on vertex-transitive graphs, fiber decompositions, indexed disjoint
unions, and finite cycle graphs:

1. **Clique-coclique intersection and vertex-transitive product bound**:
   intersection of any clique and independent set has size at most `1`; in a finite
   vertex-transitive simple graph, `S.card * T.card ≤ Nat.card V`, yielding
   `G.cliqueNum * G.indepNum ≤ Nat.card V` and the self-complementary bound
   `G.cliqueNum ^ 2 ≤ Nat.card V`.
2. **First-subconstituent clique formula**:
   for every vertex `v` in a finite vertex-transitive graph `G`,
   `G.cliqueNum = 1 + (G.induce (G.neighborSet v)).cliqueNum`.
3. **Partition, fiber, and disjoint-union clique formulas**:
   two-part edgeless-cut maximum, fiberwise clique bounds, constant-fiber equality, and exact
   formulas for `SimpleGraph.disjointUnion`.
4. **Cycle graph clique numbers and concrete witnesses**:
   exact clique numbers `(cycleGraph n).cliqueNum` for `n = 0, 1, 2, 3` and `n ≥ 4`, together with
   non-degenerate equality and strict-inequality witnesses on `cycleGraph 4`, `cycleGraph 5`, and
   an indexed disjoint union of triangles.

## Main declarations

- `SimpleGraph.IsClique.subsingleton_inter_of_isIndepSet`,
  `SimpleGraph.IsClique.ncard_inter_le_one_of_isIndepSet`,
  `SimpleGraph.IsClique.card_inter_le_one_of_isIndepSet`
- `SimpleGraph.IsVertexTransitive.isClique_card_mul_isIndepSet_le`,
  `SimpleGraph.IsVertexTransitive.cliqueNum_mul_indepNum_le`,
  `SimpleGraph.cliqueNum_eq_indepNum_of_iso_compl`,
  `SimpleGraph.IsVertexTransitive.sq_cliqueNum_le_of_iso_compl`
- `SimpleGraph.one_add_cliqueNum_neighborSet_le`,
  `SimpleGraph.IsVertexTransitive.cliqueNum_neighborSet_eq`,
  `SimpleGraph.IsVertexTransitive.cliqueNum_eq_one_add_cliqueNum_neighborSet`
- `SimpleGraph.cliqueNum_induce_eq_max_of_no_edges`,
  `SimpleGraph.IsClique.image_subsingleton_of_no_edges`,
  `SimpleGraph.cliqueNum_le_of_fiber_le`, `SimpleGraph.cliqueNum_eq_of_fiber_le`,
  `SimpleGraph.cliqueNum_eq_of_fiber_constant`, `SimpleGraph.cliqueNum_disjointUnion`,
  `SimpleGraph.cliqueNum_disjointUnion_const`
- `SimpleGraph.cliqueNum_cycleGraph_zero`, `SimpleGraph.cliqueNum_cycleGraph_one`,
  `SimpleGraph.cliqueNum_cycleGraph_two`, `SimpleGraph.cliqueNum_cycleGraph_three`,
  `SimpleGraph.cliqueNum_cycleGraph_eq_two`
- `SimpleGraph.cliqueNum_mul_indepNum_cycleGraph_four`,
  `SimpleGraph.cliqueNum_mul_indepNum_cycleGraph_five`,
  `SimpleGraph.cycleGraph_five_iso_compl`,
  `SimpleGraph.cliqueNum_disjointUnion_cycleGraph_three_witness`
-/

public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Clique-Coclique Intersection and Vertex-Transitive Product Bound -/

section CliqueCoclique

variable {V : Type*}

/-- Every intersection of a clique and an independent set contains at most one vertex. -/
theorem IsClique.subsingleton_inter_of_isIndepSet {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsClique S) (hT : G.IsIndepSet T) : (S ∩ T).Subsingleton :=
  fun _ hx _ hy ↦ by_contra fun hxy ↦ hT hx.2 hy.2 hxy (hS hx.1 hy.1 hxy)

/-- The intersection of a clique and an independent set has `ncard` at most `1`. -/
theorem IsClique.ncard_inter_le_one_of_isIndepSet {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsClique S) (hT : G.IsIndepSet T) : (S ∩ T).ncard ≤ 1 :=
  let hsub := hS.subsingleton_inter_of_isIndepSet hT
  (Set.ncard_le_one_iff hsub.finite).mpr fun hx hy ↦ hsub hx hy

/-- For finite sets `S` and `T` forming a clique and an independent set respectively,
`(S ∩ T).card ≤ 1`. -/
theorem IsClique.card_inter_le_one_of_isIndepSet [DecidableEq V] {G : SimpleGraph V}
    {S T : Finset V} (hS : G.IsClique (S : Set V)) (hT : G.IsIndepSet (T : Set V)) :
    (S ∩ T).card ≤ 1 :=
  Finset.card_le_one.mpr fun _ hx _ hy ↦
    hS.subsingleton_inter_of_isIndepSet hT
      ⟨Finset.mem_coe.mpr (Finset.mem_inter.mp hx).1,
        Finset.mem_coe.mpr (Finset.mem_inter.mp hx).2⟩
      ⟨Finset.mem_coe.mpr (Finset.mem_inter.mp hy).1,
        Finset.mem_coe.mpr (Finset.mem_inter.mp hy).2⟩

/-- **Clique-coclique bound for cliques and independent sets**: in a finite vertex-transitive
simple graph `G`, every clique `S` and independent set `T` satisfy `S.card * T.card ≤ Nat.card V`.
-/
theorem IsVertexTransitive.isClique_card_mul_isIndepSet_le [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) {S T : Finset V}
    (hS : G.IsClique (S : Set V)) (hT : G.IsIndepSet (T : Set V)) :
    S.card * T.card ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  let AutG : Subgroup (Equiv.Perm V) :=
    { carrier := {σ : Equiv.Perm V | ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y}
      mul_mem' := fun {a b} ha hb x y ↦ (ha (b x) (b y)).trans (hb x y)
      one_mem' := fun _ _ ↦ Iff.rfl
      inv_mem' := fun {a} ha x y ↦ by simpa using (ha (a⁻¹ x) (a⁻¹ y)).symm }
  have : Fintype AutG := Fintype.ofFinite AutG
  have hfib_eq (s t v : V) :
      (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = t).card =
        (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = v).card := by
    obtain ⟨φ, hφ⟩ := hvt t v
    let τ : AutG := ⟨φ.toEquiv, fun _ _ ↦ φ.map_adj_iff⟩
    refine Finset.card_bij (fun σ _ ↦ τ * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      change (τ : Equiv.Perm V) ((σ : Equiv.Perm V) s) = v
      rw [hσ]
      exact hφ
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro σ' hσ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ'
      refine ⟨τ⁻¹ * σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left _ _⟩
      change (τ⁻¹ : Equiv.Perm V) ((σ' : Equiv.Perm V) s) = t
      rw [hσ']
      exact φ.symm_apply_eq.mpr hφ.symm
  have hcard_fib (s t : V) :
      Fintype.card V * (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = t).card =
        Fintype.card AutG := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : AutG ↦ (σ : Equiv.Perm V) s) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    calc Fintype.card V *
          (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = t).card
        = ∑ _v : V, (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = t).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ∑ v : V, (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = v).card :=
            Finset.sum_congr rfl fun v _ ↦ hfib_eq s t v
      _ = Fintype.card AutG := by
            rw [← hpart, Finset.card_univ]
  have hσ_le (σ : AutG) :
      (∑ s ∈ S, ∑ t ∈ T, if (σ : Equiv.Perm V) s = t then 1 else 0) ≤ 1 := by
    have hinner (s : V) :
        (∑ t ∈ T, if (σ : Equiv.Perm V) s = t then 1 else 0) =
          if (σ : Equiv.Perm V) s ∈ T then 1 else 0 := by
      rw [← Finset.card_filter]
      by_cases hs : (σ : Equiv.Perm V) s ∈ T
      · have hfilt : T.filter (fun t ↦ (σ : Equiv.Perm V) s = t) = {(σ : Equiv.Perm V) s} := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun ⟨_, ht⟩ ↦ ht.symm, fun ht ↦ ⟨ht ▸ hs, ht.symm⟩⟩
        rw [hfilt, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      · have hfilt : T.filter (fun t ↦ (σ : Equiv.Perm V) s = t) = ∅ := by
          ext t
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          rintro ht rfl
          exact hs ht
        rw [hfilt, Finset.card_empty, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    calc (∑ s ∈ S, ∑ t ∈ T, if (σ : Equiv.Perm V) s = t then 1 else 0)
        = ∑ s ∈ S, if (σ : Equiv.Perm V) s ∈ T then 1 else 0 :=
            Finset.sum_congr rfl fun s _ ↦ hinner s
      _ = (S.filter fun s ↦ (σ : Equiv.Perm V) s ∈ T).card := (Finset.card_filter _ S).symm
      _ ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
            simp only [Finset.mem_filter] at hx hy
            have hne : (σ : Equiv.Perm V) x ≠ (σ : Equiv.Perm V) y :=
              (σ : Equiv.Perm V).injective.ne hxy
            exact hT hx.2 hy.2 hne ((σ.2 x y).mpr (hS hx.1 hy.1 hxy))
  have hL :
      Fintype.card AutG * (S.card * T.card) =
        Fintype.card V * ∑ σ : AutG, ∑ s ∈ S, ∑ t ∈ T,
          (if (σ : Equiv.Perm V) s = t then 1 else 0) := by
    calc Fintype.card AutG * (S.card * T.card)
        = ∑ _s ∈ S, ∑ _t ∈ T, Fintype.card AutG := by
            rw [Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul,
              mul_comm (Fintype.card AutG), mul_assoc]
      _ = ∑ s ∈ S, ∑ t ∈ T, Fintype.card V *
            (Finset.univ.filter fun σ : AutG ↦ (σ : Equiv.Perm V) s = t).card :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ (hcard_fib s t).symm
      _ = ∑ s ∈ S, ∑ t ∈ T, Fintype.card V *
            ∑ σ : AutG, (if (σ : Equiv.Perm V) s = t then 1 else 0) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
              rw [Finset.card_filter]
      _ = Fintype.card V * ∑ s ∈ S, ∑ t ∈ T, ∑ σ : AutG,
            (if (σ : Equiv.Perm V) s = t then 1 else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
      _ = Fintype.card V * ∑ s ∈ S, ∑ σ : AutG, ∑ t ∈ T,
            (if (σ : Equiv.Perm V) s = t then 1 else 0) := by
            congr 1
            exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = Fintype.card V * ∑ σ : AutG, ∑ s ∈ S, ∑ t ∈ T,
            (if (σ : Equiv.Perm V) s = t then 1 else 0) := by
            congr 1
            exact Finset.sum_comm
  have hdouble :
      Fintype.card AutG * (S.card * T.card) ≤ Fintype.card AutG * Fintype.card V := by
    calc Fintype.card AutG * (S.card * T.card)
        = Fintype.card V * ∑ σ : AutG, ∑ s ∈ S, ∑ t ∈ T,
            (if (σ : Equiv.Perm V) s = t then 1 else 0) := hL
      _ ≤ Fintype.card V * ∑ _σ : AutG, 1 :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum fun σ _ ↦ hσ_le σ)
      _ = Fintype.card AutG * Fintype.card V := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, mul_comm]
  exact Nat.le_of_mul_le_mul_left hdouble Fintype.card_pos

/-- **Clique-coclique bound**: in every finite vertex-transitive simple graph `G`,
`G.cliqueNum * G.indepNum ≤ Nat.card V`. -/
theorem IsVertexTransitive.cliqueNum_mul_indepNum_le [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) : G.cliqueNum * G.indepNum ≤ Nat.card V := by
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  obtain ⟨T, hT⟩ := G.exists_isNIndepSet_indepNum
  rw [← hS.card_eq, ← hT.card_eq]
  exact hvt.isClique_card_mul_isIndepSet_le hS.isClique hT.isIndepSet

/-- Any self-complementary simple graph `G ≃g Gᶜ` satisfies `G.cliqueNum = G.indepNum`. -/
theorem cliqueNum_eq_indepNum_of_iso_compl {G : SimpleGraph V} (e : G ≃g Gᶜ) :
    G.cliqueNum = G.indepNum := by
  rw [← cliqueNum_compl]
  exact cliqueNum_eq_of_iso e

/-- In a finite vertex-transitive self-complementary simple graph `G`,
`G.cliqueNum ^ 2 ≤ Nat.card V`. -/
theorem IsVertexTransitive.sq_cliqueNum_le_of_iso_compl [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (e : G ≃g Gᶜ) : G.cliqueNum ^ 2 ≤ Nat.card V := by
  have h := hvt.cliqueNum_mul_indepNum_le
  rwa [← cliqueNum_eq_indepNum_of_iso_compl e, ← sq] at h

end CliqueCoclique

/-! ### 2. First-Subconstituent Clique Formula -/

section Subconstituent

variable {V : Type*}

/-- For every vertex `v` in a finite simple graph `G`,
`1 + (G.induce (G.neighborSet v)).cliqueNum ≤ G.cliqueNum`. -/
theorem one_add_cliqueNum_neighborSet_le [Finite V] (G : SimpleGraph V) (v : V) :
    1 + (G.induce (G.neighborSet v)).cliqueNum ≤ G.cliqueNum := by
  classical
  obtain ⟨S, hS⟩ := (G.induce (G.neighborSet v)).exists_isNClique_cliqueNum
  let T : Finset V := insert v (S.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_not : v ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro hv
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hv
    have hu_val : (u : V) = v := hu
    have hadj : G.Adj v (u : V) := (mem_neighborSet G v u.1).mp u.2
    rw [hu_val] at hadj
    exact G.loopless.irrefl v hadj
  have hS_clq : G.IsClique ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
    rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact induce_adj.mp (hS.isClique ha hb fun h ↦ hab (congrArg Subtype.val h))
  have hT_clq : G.IsClique (T : Set V) := by
    rw [Finset.coe_insert, isClique_insert]
    refine ⟨hS_clq, fun w hw _ ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_map] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact u.2
  have hcard : T.card = 1 + (G.induce (G.neighborSet v)).cliqueNum := by
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hS.card_eq, add_comm]
  exact hcard ▸ hT_clq.card_le_cliqueNum

/-- In a vertex-transitive simple graph, all first subconstituents `G.induce (G.neighborSet v)`
have the same clique number. -/
theorem IsVertexTransitive.cliqueNum_neighborSet_eq {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) :
    (G.induce (G.neighborSet u)).cliqueNum = (G.induce (G.neighborSet v)).cliqueNum := by
  obtain ⟨φ, rfl⟩ := hvt u v
  refine cliqueNum_eq_of_iso ?_
  exact
    { toFun := fun x ↦ ⟨φ x.1, (mem_neighborSet _ _ _).mpr
        (φ.map_adj_iff.mpr ((mem_neighborSet _ _ _).mp x.2))⟩
      invFun := fun y ↦ ⟨φ.symm y.1, (mem_neighborSet _ _ _).mpr
        (by simpa [φ.apply_symm_apply] using
          φ.symm.map_adj_iff.mpr ((mem_neighborSet _ _ _).mp y.2))⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      map_rel_iff' := fun {a b} ↦ φ.map_adj_iff }

/-- **First-subconstituent clique formula**: in a finite vertex-transitive simple graph `G`,
for every vertex `v : V`, `G.cliqueNum = 1 + (G.induce (G.neighborSet v)).cliqueNum`. -/
theorem IsVertexTransitive.cliqueNum_eq_one_add_cliqueNum_neighborSet [Finite V]
    {G : SimpleGraph V} (hvt : G.IsVertexTransitive) (v : V) :
    G.cliqueNum = 1 + (G.induce (G.neighborSet v)).cliqueNum := by
  classical
  refine le_antisymm ?_ (G.one_add_cliqueNum_neighborSet_le v)
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have : Nonempty V := ⟨v⟩
  have hpos : 0 < K.card := hK.card_eq.symm ▸ Nat.pos_of_ne_zero (G.cliqueNum_ne_zero_of_finite)
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  obtain ⟨φ, hφ⟩ := hvt u v
  let K' : Finset V := K.map φ.toEquiv.toEmbedding
  have hvK' : v ∈ K' := Finset.mem_map.mpr ⟨u, hu, hφ⟩
  let N : Finset (G.neighborSet v) := (K'.erase v).subtype (· ∈ G.neighborSet v)
  have hsub : ∀ w ∈ K'.erase v, w ∈ G.neighborSet v := by
    intro w hw
    obtain ⟨hwne, hwK'⟩ := Finset.mem_erase.mp hw
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hwK'
    have hzu : z ≠ u := fun h ↦ hwne (h ▸ hφ)
    have hadj : G.Adj u z := hK.isClique hu hz hzu.symm
    exact (mem_neighborSet _ _ _).mpr (hφ ▸ φ.map_adj_iff.mpr hadj)
  have hN_clq : (G.induce (G.neighborSet v)).IsClique (N : Set (G.neighborSet v)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_subtype, Finset.mem_erase] at ha hb
    obtain ⟨_, haK'⟩ := ha
    obtain ⟨_, hbK'⟩ := hb
    obtain ⟨x, hx, hxa⟩ := Finset.mem_map.mp haK'
    obtain ⟨y, hy, hyb⟩ := Finset.mem_map.mp hbK'
    have hxy : x ≠ y := fun h ↦ hab (Subtype.ext (hxa ▸ hyb ▸ congrArg φ h))
    exact induce_adj.mpr (hxa ▸ hyb ▸ φ.map_adj_iff.mpr (hK.isClique hx hy hxy))
  have hN_card : N.card = G.cliqueNum - 1 := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hsub, Finset.card_erase_of_mem hvK',
      Finset.card_map, hK.card_eq]
  have hle : G.cliqueNum - 1 ≤ (G.induce (G.neighborSet v)).cliqueNum :=
    hN_card ▸ hN_clq.card_le_cliqueNum
  omega

end Subconstituent

/-! ### 3. Partition, Fiber, and Disjoint-Union Clique Formulas -/

section PartitionAndDisjointUnion

variable {V ι : Type*}

/-- If `s ∪ t = Set.univ` and `G` has no edges between `s` and `t`, then
`G.cliqueNum = max (G.induce s).cliqueNum (G.induce t).cliqueNum`. -/
theorem cliqueNum_induce_eq_max_of_no_edges [Finite V] {G : SimpleGraph V} {s t : Set V}
    (hst : s ∪ t = Set.univ) (hno : ∀ x ∈ s, ∀ y ∈ t, ¬ G.Adj x y) :
    G.cliqueNum = max (G.induce s).cliqueNum (G.induce t).cliqueNum := by
  classical
  refine le_antisymm ?_ (max_le (G.cliqueNum_induce_le s) (G.cliqueNum_induce_le t))
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  have hsub : (K : Set V) ⊆ s ∨ (K : Set V) ⊆ t := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hns, hnt⟩
    rw [Set.not_subset] at hns hnt
    obtain ⟨y, hyK, hys⟩ := hns
    obtain ⟨x, hxK, hxt⟩ := hnt
    have hx_univ : x ∈ s ∪ t := hst ▸ Set.mem_univ x
    have hy_univ : y ∈ s ∪ t := hst ▸ Set.mem_univ y
    have hxs : x ∈ s := hx_univ.resolve_right hxt
    have hyt : y ∈ t := hy_univ.resolve_left hys
    have hxy : x ≠ y := fun h ↦ hxt (h ▸ hyt)
    exact hno x hxs y hyt (hK.isClique hxK hyK hxy)
  rcases hsub with hs | ht
  · have hKs : (G.induce s).IsClique ((K.subtype (· ∈ s) : Finset s) : Set s) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact induce_adj.mpr (hK.isClique ha hb fun h ↦ hab (Subtype.ext h))
    have hcard : (K.subtype (· ∈ s)).card = G.cliqueNum := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ hs hx), hK.card_eq]
    exact (hcard ▸ hKs.card_le_cliqueNum).trans (le_max_left _ _)
  · have hKt : (G.induce t).IsClique ((K.subtype (· ∈ t) : Finset t) : Set t) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact induce_adj.mpr (hK.isClique ha hb fun h ↦ hab (Subtype.ext h))
    have hcard : (K.subtype (· ∈ t)).card = G.cliqueNum := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx ↦ ht hx), hK.card_eq]
    exact (hcard ▸ hKt.card_le_cliqueNum).trans (le_max_right _ _)

/-- If `G` has no edges between distinct fibers of `f : V → ι`, then the image `f '' S` of any
clique `S` of `G` has at most one element. -/
theorem IsClique.image_subsingleton_of_no_edges {G : SimpleGraph V} {S : Set V}
    (hS : G.IsClique S) (f : V → ι) (hno : ∀ x y : V, f x ≠ f y → ¬ G.Adj x y) :
    (f '' S).Subsingleton := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  by_contra hne
  exact hno x y hne (hS hx hy fun h ↦ hne (congrArg f h))

/-- If `G` has no edges between distinct fibers of `f : V → ι` and every induced fiber subgraph
has clique number at most `k`, then `G.cliqueNum ≤ k`. -/
theorem cliqueNum_le_of_fiber_le [Finite V] {G : SimpleGraph V} (f : V → ι)
    (hno : ∀ x y : V, f x ≠ f y → ¬ G.Adj x y) {k : ℕ}
    (hk : ∀ i : ι, (G.induce {v : V | f v = i}).cliqueNum ≤ k) :
    G.cliqueNum ≤ k := by
  classical
  obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
  rcases K.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · rw [← hK.card_eq, Finset.card_empty]
    exact Nat.zero_le k
  · have himg := hK.isClique.image_subsingleton_of_no_edges f hno
    let i : ι := f v₀
    have hsub : ∀ v ∈ K, v ∈ {w : V | f w = i} := fun v hv ↦
      himg ⟨v, hv, rfl⟩ ⟨v₀, hv₀, rfl⟩
    let K' : Finset {w : V | f w = i} := K.subtype (· ∈ {w : V | f w = i})
    have hK'_clq : (G.induce {w : V | f w = i}).IsClique (K' : Set {w : V | f w = i}) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_subtype] at ha hb
      exact induce_adj.mpr (hK.isClique ha hb fun h ↦ hab (Subtype.ext h))
    have hcard : K'.card = G.cliqueNum := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem hsub, hK.card_eq]
    exact (hcard ▸ hK'_clq.card_le_cliqueNum).trans (hk i)

/-- If `G` has no edges between distinct fibers of `f : V → ι`, every fiber has clique number at
most `k`, and at least one fiber has clique number at least `k`, then `G.cliqueNum = k`. -/
theorem cliqueNum_eq_of_fiber_le [Finite V] {G : SimpleGraph V} (f : V → ι)
    (hno : ∀ x y : V, f x ≠ f y → ¬ G.Adj x y) {k : ℕ}
    (hle : ∀ i : ι, (G.induce {v : V | f v = i}).cliqueNum ≤ k)
    (hex : ∃ i : ι, k ≤ (G.induce {v : V | f v = i}).cliqueNum) :
    G.cliqueNum = k := by
  refine le_antisymm (cliqueNum_le_of_fiber_le f hno hle) ?_
  obtain ⟨i, hi⟩ := hex
  exact hi.trans (G.cliqueNum_induce_le {v : V | f v = i})

/-- If `ι` is nonempty, `G` has no edges between distinct fibers of `f : V → ι`, and every fiber
has clique number `k`, then `G.cliqueNum = k`. -/
theorem cliqueNum_eq_of_fiber_constant [Finite V] [Nonempty ι] {G : SimpleGraph V} (f : V → ι)
    (hno : ∀ x y : V, f x ≠ f y → ¬ G.Adj x y) {k : ℕ}
    (hk : ∀ i : ι, (G.induce {v : V | f v = i}).cliqueNum = k) :
    G.cliqueNum = k :=
  cliqueNum_eq_of_fiber_le f hno (fun i ↦ (hk i).le)
    ⟨Classical.arbitrary ι, (hk (Classical.arbitrary ι)).ge⟩

private def disjointUnionFiberIso {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) (i : ι) :
    G i ≃g (disjointUnion G).induce {x : Σ j, W j | x.1 = i} where
  toFun w := ⟨⟨i, w⟩, rfl⟩
  invFun x := x.2 ▸ x.1.2
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨⟨j, u⟩, h⟩
    cases h
    rfl
  map_rel_iff' := by
    intro a b
    exact (disjointUnion_adj_mk_mk G i a b)

/-- The clique number of a finite indexed disjoint union equals the supremum of the component
clique numbers. -/
theorem cliqueNum_disjointUnion {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ i, Finite (W i)]
    (G : ∀ i, SimpleGraph (W i)) :
    (disjointUnion G).cliqueNum = Finset.univ.sup (fun i : ι ↦ (G i).cliqueNum) := by
  refine le_antisymm ?_ ?_
  · refine cliqueNum_le_of_fiber_le Sigma.fst (fun _ _ h ↦ not_disjointUnion_adj_of_ne G h)
      fun i ↦ ?_
    rw [← cliqueNum_eq_of_iso (disjointUnionFiberIso G i)]
    exact Finset.le_sup (f := fun j : ι ↦ (G j).cliqueNum) (Finset.mem_univ i)
  · refine Finset.sup_le fun i _ ↦ ?_
    rw [cliqueNum_eq_of_iso (disjointUnionFiberIso G i)]
    exact (disjointUnion G).cliqueNum_induce_le _

/-- The clique number of a nonempty finite indexed disjoint union of copies of `H` equals
`H.cliqueNum`. -/
theorem cliqueNum_disjointUnion_const {ι : Type*} [Finite ι] [Nonempty ι] {W : Type*}
    [Finite W] (H : SimpleGraph W) :
    (disjointUnion (fun _ : ι ↦ H)).cliqueNum = H.cliqueNum := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [cliqueNum_disjointUnion, Finset.sup_const Finset.univ_nonempty]

end PartitionAndDisjointUnion

/-! ### 4. Cycle Graph Clique Numbers -/

section CycleGraph

/-- The `0`-vertex cycle graph has clique number `0`. -/
theorem cliqueNum_cycleGraph_zero : (cycleGraph 0).cliqueNum = 0 :=
  cliqueNum_of_isEmpty _

/-- The `1`-vertex cycle graph has clique number `1`. -/
theorem cliqueNum_cycleGraph_one : (cycleGraph 1).cliqueNum = 1 := by
  rw [cycleGraph_one_eq_top, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The `2`-vertex cycle graph has clique number `2`. -/
theorem cliqueNum_cycleGraph_two : (cycleGraph 2).cliqueNum = 2 := by
  rw [cycleGraph_two_eq_top, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The `3`-vertex cycle graph (a triangle) has clique number `3`. -/
theorem cliqueNum_cycleGraph_three : (cycleGraph 3).cliqueNum = 3 := by
  rw [cycleGraph_three_eq_top, cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma fin_one_ne_zero {k : ℕ} : (1 : Fin (k + 4)) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_one' (k + 4), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_three_ones_ne_zero {k : ℕ} :
    (1 : Fin (k + 4)) + (1 + 1) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (1 : Fin (k + 4)).val = 1 := by
    rw [Fin.val_one' (k + 4), Nat.mod_eq_of_lt (by omega)]
  have h11 : ((1 : Fin (k + 4)) + 1).val = 2 := by
    rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h1, h11, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma cycleGraph_triangle_contra {k : ℕ} {a b c : Fin (k + 4)}
    (hbc : b ≠ c)
    (hab_adj : (cycleGraph (k + 4)).Adj a b)
    (hac_adj : (cycleGraph (k + 4)).Adj a c)
    (hbc_adj : (cycleGraph (k + 4)).Adj b c) : False := by
  have hstep {x y : Fin (k + 4)} (h : (cycleGraph (k + 4)).Adj x y) :
      y = x + 1 ∨ y = x - 1 := by
    rcases cycleGraph_adj.mp h with h1 | h1
    · right; rw [← h1, sub_sub_cancel]
    · left; rw [← h1, add_sub_cancel]
  have hdiff (x : Fin (k + 4)) : (x + 1) - (x - 1) = (1 : Fin (k + 4)) + 1 := by
    calc (x + 1) - (x - 1) = (x + 1) + 1 - x := sub_sub_eq_add_sub _ _ _
      _ = (x + (1 + 1)) - x := by rw [add_assoc]
      _ = (1 + 1) + x - x := by rw [add_comm x (1 + 1)]
      _ = 1 + 1 := add_sub_cancel_right _ _
  have hcontra (x : Fin (k + 4)) (hadj : (cycleGraph (k + 4)).Adj (x + 1) (x - 1)) : False := by
    rcases cycleGraph_adj.mp hadj with h1 | h1
    · rw [hdiff x] at h1
      exact fin_one_ne_zero (add_left_cancel (h1.trans (add_zero _).symm))
    · have hneg : -((1 : Fin (k + 4)) + 1) = 1 := by
        calc -((1 : Fin (k + 4)) + 1) = -((x + 1) - (x - 1)) := by rw [hdiff x]
          _ = (x - 1) - (x + 1) := neg_sub _ _
          _ = 1 := h1
      have h0 : (1 : Fin (k + 4)) + (1 + 1) = 0 := by
        calc (1 : Fin (k + 4)) + (1 + 1) = -((1 : Fin (k + 4)) + 1) + (1 + 1) := by rw [hneg]
          _ = 0 := neg_add_cancel _
      exact fin_three_ones_ne_zero h0
  rcases hstep hab_adj with rfl | rfl <;> rcases hstep hac_adj with rfl | rfl
  · exact hbc rfl
  · exact hcontra a hbc_adj
  · exact hcontra a hbc_adj.symm
  · exact hbc rfl

/-- For every `n ≥ 4`, the cycle graph `cycleGraph n` has clique number `2`. -/
theorem cliqueNum_cycleGraph_eq_two {n : ℕ} (hn : 4 ≤ n) : (cycleGraph n).cliqueNum = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (cycleGraph (k + 4)).exists_isNClique_cliqueNum
    rw [← hS.card_eq]
    by_contra! hlt
    obtain ⟨T, hTS, hcard⟩ := Finset.exists_subset_card_eq hlt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    exact cycleGraph_triangle_contra hbc
      (hS.isClique (hTS (by simp)) (hTS (by simp)) hab)
      (hS.isClique (hTS (by simp)) (hTS (by simp)) hac)
      (hS.isClique (hTS (by simp)) (hTS (by simp)) hbc)
  · have hadj : (cycleGraph (k + 4)).Adj 0 1 := cycleGraph_adj.mpr (Or.inr (by simp))
    let S : Finset (Fin (k + 4)) := {0, 1}
    have hS : (cycleGraph (k + 4)).IsClique (S : Set (Fin (k + 4))) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
    simpa [S, Finset.card_pair fin_one_ne_zero.symm] using hS.card_le_cliqueNum

end CycleGraph

/-! ### 5. Non-Degenerate Witnesses -/

section Witnesses

private lemma cycleGraph_five_isVertexTransitive : (cycleGraph 5).IsVertexTransitive := by
  rw [cycleGraph_eq_circulantGraph 4]
  exact circulantGraph_isVertexTransitive {1}

/-- Equality witness in the clique-coclique bound: `cycleGraph 4` is vertex-transitive with
`cliqueNum = 2`, `indepNum = 2`, and `cliqueNum * indepNum = 4 = Nat.card (Fin 4)`. -/
theorem cliqueNum_mul_indepNum_cycleGraph_four :
    (cycleGraph 4).IsVertexTransitive ∧ (cycleGraph 4).cliqueNum = 2 ∧
      (cycleGraph 4).indepNum = 2 ∧
      (cycleGraph 4).cliqueNum * (cycleGraph 4).indepNum = Nat.card (Fin 4) := by
  have hvt : (cycleGraph 4).IsVertexTransitive := cycleGraph_four_isVertexTransitive
  have hclq : (cycleGraph 4).cliqueNum = 2 := cliqueNum_cycleGraph_eq_two (by decide)
  have hind_ge : 2 ≤ (cycleGraph 4).indepNum := by
    have hI : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      intro x hx y hy hne hadj
      fin_cases x <;> fin_cases y <;> simp at hx hy <;>
        first | exact absurd rfl hne | exact absurd hadj (by decide)
    exact (by decide : ({0, 2} : Finset (Fin 4)).card = 2) ▸ hI.card_le_indepNum
  have hle := hvt.cliqueNum_mul_indepNum_le
  rw [hclq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hind : (cycleGraph 4).indepNum = 2 := by omega
  refine ⟨hvt, hclq, hind, ?_⟩
  rw [hclq, hind, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Strict-inequality and first-subconstituent witness: `cycleGraph 5` is vertex-transitive with
`cliqueNum = 2`, `indepNum = 2`, `cliqueNum * indepNum < Nat.card (Fin 5)`, and
`cliqueNum = 1 + ((cycleGraph 5).induce ((cycleGraph 5).neighborSet 0)).cliqueNum`. -/
theorem cliqueNum_mul_indepNum_cycleGraph_five :
    (cycleGraph 5).IsVertexTransitive ∧ (cycleGraph 5).cliqueNum = 2 ∧
      (cycleGraph 5).indepNum = 2 ∧
      (cycleGraph 5).cliqueNum * (cycleGraph 5).indepNum < Nat.card (Fin 5) ∧
      (cycleGraph 5).cliqueNum =
        1 + ((cycleGraph 5).induce ((cycleGraph 5).neighborSet 0)).cliqueNum := by
  have hvt : (cycleGraph 5).IsVertexTransitive := cycleGraph_five_isVertexTransitive
  have hclq : (cycleGraph 5).cliqueNum = 2 := cliqueNum_cycleGraph_eq_two (by decide)
  have hind_ge : 2 ≤ (cycleGraph 5).indepNum := by
    have hI : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      intro x hx y hy hne hadj
      fin_cases x <;> fin_cases y <;> simp at hx hy <;>
        first | exact absurd rfl hne | exact absurd hadj (by decide)
    exact (by decide : ({0, 2} : Finset (Fin 5)).card = 2) ▸ hI.card_le_indepNum
  have hle := hvt.cliqueNum_mul_indepNum_le
  rw [hclq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hind : (cycleGraph 5).indepNum = 2 := by omega
  refine ⟨hvt, hclq, hind, ?_, hvt.cliqueNum_eq_one_add_cliqueNum_neighborSet 0⟩
  rw [hclq, hind, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Self-complementarity witness for `cycleGraph 5`: multiplication by `2` modulo `5` is a graph
isomorphism `cycleGraph 5 ≃g (cycleGraph 5)ᶜ`, witnessing non-vacuity of the vertex-transitive
self-complementary bound (`2 ^ 2 ≤ 5`). -/
theorem cycleGraph_five_iso_compl : Nonempty (cycleGraph 5 ≃g (cycleGraph 5)ᶜ) := by
  refine ⟨⟨⟨fun x ↦ 2 * x, fun y ↦ 3 * y, ?_, ?_⟩, ?_⟩⟩
  · intro x; fin_cases x <;> rfl
  · intro y; fin_cases y <;> rfl
  · intro a b
    fin_cases a <;> fin_cases b <;> decide

/-- Disjoint-union clique witness: three disjoint triangles have clique number `3`. -/
theorem cliqueNum_disjointUnion_cycleGraph_three_witness :
    (disjointUnion (fun _ : Fin 3 ↦ cycleGraph 3)).cliqueNum = 3 := by
  rw [cliqueNum_disjointUnion_const, cliqueNum_cycleGraph_three]

end Witnesses

end SimpleGraph
