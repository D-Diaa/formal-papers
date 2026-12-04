/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.TreeCover.Defs

/-!
# Gupta's 8-Stretch Steiner Point Removal Theorem

This module proves Gupta's $8$-stretch Steiner point removal theorem for finite nonnegative
edge-weighted trees, derives Steiner-to-Steiner-free transfer corollaries for $(\alpha, k)$-tree
covers and Ramsey $(\alpha, k)$-tree covers, and establishes the three-leaf unit star $K_{1,3}$
lower bound showing that no universal stretch factor strictly below $2$ is possible, under
standard Lean axioms.

## Main results

- `PaperLib.SimpleGraph.WeightedTree.exists_steinerPointRemoval_le_eight`: every finite weighted
  tree `T` on `V` and injective terminal map `ι : X → V` (`X` nonempty) admit a weighted tree
  `T'` on `X` satisfying `T.dist (ι x) (ι y) ≤ T'.dist x y ≤ 8 * T.dist (ι x) (ι y)` for all
  `x, y : X`.
- `PaperLib.SimpleGraph.WeightedTree.exists_steiner_star_no_stretch_lt_two`,
  `PaperLib.SimpleGraph.WeightedTree.not_forall_lt_two_steiner_star`: sharpness lower bound on the
  four-vertex unit star `K_{1,3}`, ruling out universal stretch `< 2`.
- `PaperLib.Metric.exists_isTreeCover_of_steiner`,
  `PaperLib.Metric.exists_isRamseyTreeCover_of_steiner`: transfer of Steiner tree covers and
  Steiner Ramsey tree covers to Steiner-free covers on `X` with factor `8 * α`.

## References

- A. Gupta, *Steiner points in tree metrics don't (really) help*, SODA 2001, 220–227.
- Y. Bartal, *On approximating arbitrary metrices by tree metrics*, STOC 1998.
  DOI: `10.1145/276698.276725`.
- M. Mendel and A. Naor, *Ramsey partitions and proximity data structures*, J. Eur. Math. Soc.
  9 (2007), 253–275. DOI: `10.4171/jems/79`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1993. DOI: `10.1007/978-3-642-78240-4`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

namespace WeightedTree

section SubtreeAndConvexity

variable {V : Type*}

private def subtreeSet (T : WeightedTree V) (r₀ u : V) : Set V :=
  {v : V | u ∈ (T.path r₀ v).support}

private lemma self_mem_subtreeSet (T : WeightedTree V) (r₀ u : V) :
    u ∈ subtreeSet T r₀ u :=
  (T.path r₀ u).end_mem_support

private lemma mem_subtreeSet_trans {T : WeightedTree V} {r₀ u v w : V}
    (huv : v ∈ subtreeSet T r₀ u) (hvw : w ∈ subtreeSet T r₀ v) :
    w ∈ subtreeSet T r₀ u := by
  change u ∈ (T.path r₀ w).support
  rw [← T.path_append_of_mem_support hvw, Walk.mem_support_append_iff]
  exact Or.inl huv

private lemma mem_subtreeSet_of_mem_path_from_ancestor {T : WeightedTree V} {r₀ u v x : V}
    (hv : v ∈ subtreeSet T r₀ u) (hx : x ∈ (T.path u v).support) :
    x ∈ subtreeSet T r₀ u := by
  classical
  let p₁ : T.tree.Walk r₀ x := (T.path r₀ u).append ((T.path u v).takeUntil x hx)
  let p₂ : T.tree.Walk x v := (T.path u v).dropUntil x hx
  have heq : p₁.append p₂ = T.path r₀ v := by
    dsimp only [p₁, p₂]
    rw [← Walk.append_assoc, Walk.take_spec, T.path_append_of_mem_support hv]
  have hp₁ : p₁.IsPath :=
    Walk.IsPath.of_append_left (q := p₂) (by rw [heq]; exact T.isPath_path r₀ v)
  have hpath : p₁ = T.path r₀ x := T.eq_path_of_isPath hp₁
  change u ∈ (T.path r₀ x).support
  rw [← hpath, Walk.mem_support_append_iff]
  exact Or.inl (T.path r₀ u).end_mem_support

private lemma subtreeSet_convex (T : WeightedTree V) (r₀ u : V) :
    ∀ ⦃a b : V⦄, a ∈ subtreeSet T r₀ u → b ∈ subtreeSet T r₀ u →
      ∀ x ∈ (T.path a b).support, x ∈ subtreeSet T r₀ u := by
  classical
  intro a b ha hb x hx
  let w : T.tree.Walk a b := (T.path a u).append (T.path u b)
  have hbyp : w.bypass = T.path a b := T.eq_path_of_isPath w.bypass_isPath
  have hx' : x ∈ w.support := w.support_bypass_subset_support (hbyp ▸ hx)
  rw [Walk.mem_support_append_iff] at hx'
  rcases hx' with hxa | hxb
  · rw [← T.path_reverse u a, Walk.support_reverse, List.mem_reverse] at hxa
    exact mem_subtreeSet_of_mem_path_from_ancestor ha hxa
  · exact mem_subtreeSet_of_mem_path_from_ancestor hb hxb

private def liftInduceWalk {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b),
      (∀ x ∈ p.support, x ∈ S) →
      ∀ (ha : a ∈ S) (hb : b ∈ S), (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => Walk.nil
  | _, _, .cons (v := c) hadj q, hsupp, ha, hb =>
    have hc : c ∈ S := hsupp c (by simp)
    Walk.cons (show (G.induce S).Adj ⟨_, ha⟩ ⟨c, hc⟩ from hadj)
      (liftInduceWalk q (fun x hx ↦ hsupp x (by simp [hx])) hc hb)

private lemma liftInduceWalk_weight (T : WeightedTree V) {S : Set V} :
    ∀ {a b : V} (p : T.tree.Walk a b) (hsupp : ∀ x ∈ p.support, x ∈ S)
      (ha : a ∈ S) (hb : b ∈ S),
      (liftInduceWalk p hsupp ha hb).weight (fun x y : S ↦ T.weight x.1 y.1) =
        p.weight T.weight
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, hsupp, ha, hb => by
    rw [liftInduceWalk, Walk.weight_cons, Walk.weight_cons,
      liftInduceWalk_weight T q (fun x hx ↦ hsupp x (by simp [hx])) _ hb]

private lemma map_liftInduceWalk {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hsupp : ∀ x ∈ p.support, x ∈ S)
      (ha : a ∈ S) (hb : b ∈ S),
      (liftInduceWalk p hsupp ha hb).map (Embedding.induce (G := G) S).toHom = p
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ q, hsupp, ha, hb => by
    rw [liftInduceWalk, Walk.map_cons,
      map_liftInduceWalk q (fun x hx ↦ hsupp x (by simp [hx])) _ hb]
    rfl

private noncomputable def induceConvex (T : WeightedTree V) (S : Set V) (hSne : S.Nonempty)
    (hSconv : ∀ ⦃a b : V⦄, a ∈ S → b ∈ S → ∀ x ∈ (T.path a b).support, x ∈ S) :
    WeightedTree S where
  tree := T.tree.induce S
  weight x y := T.weight x.1 y.1
  isTree := by
    refine ⟨{ nonempty := hSne.to_subtype, preconnected := fun a b ↦ ?_ },
      T.isTree.isAcyclic.induce S⟩
    exact ⟨liftInduceWalk (T.path a.1 b.1) (hSconv a.2 b.2) a.2 b.2⟩
  weight_nonneg _ _ h := T.weight_nonneg h
  weight_symm x y := T.weight_symm x.1 y.1

private lemma induceConvex_dist (T : WeightedTree V) (S : Set V) (hSne : S.Nonempty)
    (hSconv : ∀ ⦃a b : V⦄, a ∈ S → b ∈ S → ∀ x ∈ (T.path a b).support, x ∈ S) (a b : S) :
    (induceConvex T S hSne hSconv).dist a b = T.dist a.1 b.1 := by
  let q := liftInduceWalk (T.path a.1 b.1) (hSconv a.2 b.2) a.2 b.2
  have hmap : q.map (Embedding.induce (G := T.tree) S).toHom = T.path a.1 b.1 :=
    map_liftInduceWalk (T.path a.1 b.1) (hSconv a.2 b.2) a.2 b.2
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hnd : (q.support.map Subtype.val).Nodup := by
      have hsupp : q.support.map Subtype.val = (T.path a.1 b.1).support := by
        simpa using (Walk.support_map (Embedding.induce (G := T.tree) S).toHom q).symm.trans
          (congrArg Walk.support hmap)
      rw [hsupp]
      exact (T.isPath_path a.1 b.1).support_nodup
    exact List.Nodup.of_map Subtype.val hnd
  have hq_eq : q = (induceConvex T S hSne hSconv).path a b :=
    (induceConvex T S hSne hSconv).eq_path_of_isPath hq_path
  rw [(induceConvex T S hSne hSconv).dist_eq_path_weight a b, T.dist_eq_path_weight a.1 b.1,
    ← hq_eq]
  exact liftInduceWalk_weight T (T.path a.1 b.1) (hSconv a.2 b.2) a.2 b.2

end SubtreeAndConvexity

section RootRegionDecomposition

variable {V : Type*} [Fintype V]

private noncomputable def delta (T : WeightedTree V) (K : Set V) (r₀ u : V) : ℝ := by
  classical
  exact if h : (K ∩ subtreeSet T r₀ u).Nonempty then
    (Finset.univ.filter fun x : V ↦ x ∈ K ∩ subtreeSet T r₀ u).inf'
      (by obtain ⟨x, hx⟩ := h; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)
      (fun x ↦ T.dist u x)
  else 0

private lemma exists_min_dist_of_nonempty (T : WeightedTree V) (K : Set V) (r₀ u : V)
    (h : (K ∩ subtreeSet T r₀ u).Nonempty) :
    ∃ r ∈ K ∩ subtreeSet T r₀ u,
      T.dist u r = delta T K r₀ u ∧
      ∀ x ∈ K ∩ subtreeSet T r₀ u, delta T K r₀ u ≤ T.dist u x := by
  classical
  let S : Finset V := Finset.univ.filter fun x : V ↦ x ∈ K ∩ subtreeSet T r₀ u
  have hS : S.Nonempty := by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hdelta : delta T K r₀ u = S.inf' hS (fun x ↦ T.dist u x) := by
    simp [delta, h, S]
  obtain ⟨r, hrS, hr_eq⟩ := Finset.exists_mem_eq_inf' hS (fun x ↦ T.dist u x)
  refine ⟨r, (Finset.mem_filter.mp hrS).2, ?_, fun x hx ↦ ?_⟩
  · rw [hdelta, hr_eq]
  · rw [hdelta]
    exact Finset.inf'_le (fun x ↦ T.dist u x) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

private lemma delta_eq_zero_of_mem (T : WeightedTree V) (K : Set V) (r₀ u : V) (hu : u ∈ K) :
    delta T K r₀ u = 0 := by
  have hne : (K ∩ subtreeSet T r₀ u).Nonempty := ⟨u, hu, self_mem_subtreeSet T r₀ u⟩
  obtain ⟨r, _, hreq, hmin⟩ := exists_min_dist_of_nonempty T K r₀ u hne
  have hle : delta T K r₀ u ≤ 0 := by
    simpa [T.dist_self] using hmin u ⟨hu, self_mem_subtreeSet T r₀ u⟩
  have hge : 0 ≤ delta T K r₀ u := hreq ▸ T.dist_nonneg u r
  exact le_antisymm hle hge

private def rootRegion (T : WeightedTree V) (K : Set V) (r₀ : V) : Set V :=
  {v : V | ∀ u ∈ (T.path r₀ v).support, u ≠ r₀ →
    u ∉ K ∧ ((K ∩ subtreeSet T r₀ u).Nonempty → T.dist r₀ u < 3 * delta T K r₀ u)}

private def frontier (T : WeightedTree V) (K : Set V) (r₀ : V) : Set V :=
  {u : V | u ∉ rootRegion T K r₀ ∧
    ∀ w ∈ (T.path r₀ u).support, w ≠ u → w ∈ rootRegion T K r₀}

private lemma root_mem_rootRegion (T : WeightedTree V) (K : Set V) (r₀ : V) :
    r₀ ∈ rootRegion T K r₀ := by
  intro u hu hne
  rw [T.path_self, Walk.support_nil, List.mem_singleton] at hu
  exact absurd hu hne

private lemma inter_rootRegion_eq_singleton (T : WeightedTree V) (K : Set V) {r₀ : V}
    (hr₀ : r₀ ∈ K) :
    K ∩ rootRegion T K r₀ = {r₀} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxK, hxB⟩
    by_contra hne
    exact (hxB x (T.path r₀ x).end_mem_support hne).1 hxK
  · rintro rfl
    exact ⟨hr₀, root_mem_rootRegion T K x⟩

private lemma rootRegion_ancestor_closed {T : WeightedTree V} {K : Set V} {r₀ v w : V}
    (hv : v ∈ rootRegion T K r₀) (hw : w ∈ (T.path r₀ v).support) :
    w ∈ rootRegion T K r₀ := by
  intro u hu hne
  have hu' : u ∈ (T.path r₀ v).support := by
    rw [← T.path_append_of_mem_support hw, Walk.mem_support_append_iff]
    exact Or.inl hu
  exact hv u hu' hne

private lemma exists_frontier_of_notMem_rootRegion (T : WeightedTree V) (K : Set V) (r₀ : V) :
    ∀ n : ℕ, ∀ v : V, (T.path r₀ v).length ≤ n → v ∉ rootRegion T K r₀ →
      ∃ u ∈ frontier T K r₀, v ∈ subtreeSet T r₀ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hlen hv
    by_cases hanc : ∀ w ∈ (T.path r₀ v).support, w ≠ v → w ∈ rootRegion T K r₀
    · exact ⟨v, ⟨hv, hanc⟩, self_mem_subtreeSet T r₀ v⟩
    · push Not at hanc
      obtain ⟨w, hw_supp, hw_ne, hw_notB⟩ := hanc
      have hsplit := congrArg Walk.length (T.path_append_of_mem_support hw_supp)
      rw [Walk.length_append] at hsplit
      have hpos : 0 < (T.path w v).length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hw_ne)
      have hlt : (T.path r₀ w).length < n := by omega
      obtain ⟨u, huU, hwu⟩ := ih (T.path r₀ w).length hlt w le_rfl hw_notB
      exact ⟨u, huU, mem_subtreeSet_trans hwu hw_supp⟩

private lemma disjoint_subtreeSet_of_frontier_ne {T : WeightedTree V} {K : Set V} {r₀ u₁ u₂ : V}
    (hu₁ : u₁ ∈ frontier T K r₀) (hu₂ : u₂ ∈ frontier T K r₀) (hne : u₁ ≠ u₂) :
    Disjoint (subtreeSet T r₀ u₁) (subtreeSet T r₀ u₂) := by
  rw [Set.disjoint_left]
  intro v hv₁ hv₂
  have hmem : u₂ ∈ ((T.path r₀ u₁).append (T.path u₁ v)).support := by
    rw [T.path_append_of_mem_support hv₁]
    exact hv₂
  rw [Walk.mem_support_append_iff] at hmem
  rcases hmem with hu₂₁ | hu₂₁
  · exact hu₂.1 (hu₁.2 u₂ hu₂₁ hne.symm)
  · have hu₁₂ : u₁ ∈ (T.path r₀ u₂).support :=
      mem_subtreeSet_of_mem_path_from_ancestor hv₁ hu₂₁
    exact hu₁.1 (hu₂.2 u₁ hu₁₂ hne)

private lemma subtreeSet_frontier_disjoint_rootRegion {T : WeightedTree V} {K : Set V}
    {r₀ u : V} (hu : u ∈ frontier T K r₀) :
    Disjoint (subtreeSet T r₀ u) (rootRegion T K r₀) := by
  rw [Set.disjoint_left]
  intro v hv hvB
  exact hu.1 (rootRegion_ancestor_closed hvB hv)

private lemma card_subtreeSet_frontier_lt {T : WeightedTree V} {K : Set V} {r₀ u : V}
    (hu : u ∈ frontier T K r₀) :
    Nat.card (subtreeSet T r₀ u) < Fintype.card V := by
  classical
  let _ : Fintype (subtreeSet T r₀ u) := Fintype.ofFinite _
  have hnot : r₀ ∉ subtreeSet T r₀ u := fun h ↦
    Set.disjoint_left.mp (subtreeSet_frontier_disjoint_rootRegion hu) h
      (root_mem_rootRegion T K r₀)
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : subtreeSet T r₀ u → V)
    Subtype.coe_injective (by simpa using hnot)

private lemma frontier_spec {T : WeightedTree V} {K : Set V} {r₀ u : V}
    (hu : u ∈ frontier T K r₀) :
    ∃ r_u ∈ K ∩ subtreeSet T r₀ u,
      T.dist u r_u = delta T K r₀ u ∧
      (∀ x ∈ K ∩ subtreeSet T r₀ u, T.dist u r_u ≤ T.dist u x) ∧
      3 * T.dist u r_u ≤ T.dist r₀ u := by
  have hu_ne : u ≠ r₀ := fun h ↦ hu.1 (h ▸ root_mem_rootRegion T K r₀)
  have hfail : ¬(u ∉ K ∧ ((K ∩ subtreeSet T r₀ u).Nonempty →
      T.dist r₀ u < 3 * delta T K r₀ u)) := by
    intro hgood
    apply hu.1
    intro w hw hne
    by_cases hwu : w = u
    · subst hwu; exact hgood
    · exact (hu.2 w hw hwu) w (T.path r₀ w).end_mem_support hne
  by_cases huK : u ∈ K
  · have hne : (K ∩ subtreeSet T r₀ u).Nonempty := ⟨u, huK, self_mem_subtreeSet T r₀ u⟩
    obtain ⟨r_u, hr_u, hr_eq, hr_min⟩ := exists_min_dist_of_nonempty T K r₀ u hne
    have hdelta0 : delta T K r₀ u = 0 := delta_eq_zero_of_mem T K r₀ u huK
    refine ⟨r_u, hr_u, hr_eq, fun x hx ↦ hr_eq ▸ hr_min x hx, ?_⟩
    rw [hr_eq, hdelta0]
    linarith [T.dist_nonneg r₀ u]
  · have hbad : ¬((K ∩ subtreeSet T r₀ u).Nonempty → T.dist r₀ u < 3 * delta T K r₀ u) := by
      tauto
    push Not at hbad
    obtain ⟨hne, hle⟩ := hbad
    obtain ⟨r_u, hr_u, hr_eq, hr_min⟩ := exists_min_dist_of_nonempty T K r₀ u hne
    exact ⟨r_u, hr_u, hr_eq, fun x hx ↦ hr_eq ▸ hr_min x hx, hr_eq ▸ hle⟩

private lemma lca_frontier_bound {T : WeightedTree V} {K : Set V} {r₀ u₁ u₂ x y : V}
    (hu₁ : u₁ ∈ frontier T K r₀) (hu₂ : u₂ ∈ frontier T K r₀) (hne : u₁ ≠ u₂)
    (hx : x ∈ K ∩ subtreeSet T r₀ u₁) (hy : y ∈ K ∩ subtreeSet T r₀ u₂) :
    T.dist r₀ x + T.dist r₀ y ≤ 4 * T.dist x y := by
  classical
  let S : Finset V :=
    Finset.univ.filter fun w : V ↦ w ∈ (T.path r₀ u₁).support ∧ w ∈ (T.path r₀ u₂).support
  have hS_ne : S.Nonempty := ⟨r₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (T.path r₀ u₁).start_mem_support, (T.path r₀ u₂).start_mem_support⟩⟩
  obtain ⟨z, hzS, hz_max⟩ := Finset.exists_max_image S (fun w ↦ (T.path r₀ w).length) hS_ne
  obtain ⟨hz₁, hz₂⟩ := (Finset.mem_filter.mp hzS).2
  have hzu₁ : z ≠ u₁ := fun h ↦ by
    subst h
    exact Set.disjoint_left.mp (disjoint_subtreeSet_of_frontier_ne hu₁ hu₂ hne)
      hz₂ (self_mem_subtreeSet T r₀ u₂)
  have hzB : z ∈ rootRegion T K r₀ := hu₁.2 z hz₁ hzu₁
  have hxz : x ∈ subtreeSet T r₀ z := mem_subtreeSet_trans hz₁ hx.2
  have hyz : y ∈ subtreeSet T r₀ z := mem_subtreeSet_trans hz₂ hy.2
  have hzx_eq : (T.path z u₁).append (T.path u₁ x) = T.path z x := by
    have hsplit : (T.path r₀ z).append ((T.path z u₁).append (T.path u₁ x)) = T.path r₀ x := by
      rw [Walk.append_assoc, T.path_append_of_mem_support hz₁,
        T.path_append_of_mem_support hx.2]
    exact T.eq_path_of_isPath (Walk.IsPath.of_append_right (p := T.path r₀ z)
      (by rw [hsplit]; exact T.isPath_path r₀ x))
  have hzy_eq : (T.path z u₂).append (T.path u₂ y) = T.path z y := by
    have hsplit : (T.path r₀ z).append ((T.path z u₂).append (T.path u₂ y)) = T.path r₀ y := by
      rw [Walk.append_assoc, T.path_append_of_mem_support hz₂,
        T.path_append_of_mem_support hy.2]
    exact T.eq_path_of_isPath (Walk.IsPath.of_append_right (p := T.path r₀ z)
      (by rw [hsplit]; exact T.isPath_path r₀ y))
  have hinter : ∀ w ∈ (T.path z x).support, w ∈ (T.path z y).support → w = z := by
    intro w hwx hwy
    rw [← hzx_eq, Walk.mem_support_append_iff] at hwx
    rw [← hzy_eq, Walk.mem_support_append_iff] at hwy
    rcases hwx with hwzu₁ | hwu₁x <;> rcases hwy with hwzu₂ | hwu₂y
    · have hw₁ : w ∈ (T.path r₀ u₁).support := by
        rw [← T.path_append_of_mem_support hz₁, Walk.mem_support_append_iff]
        exact Or.inr hwzu₁
      have hw₂ : w ∈ (T.path r₀ u₂).support := by
        rw [← T.path_append_of_mem_support hz₂, Walk.mem_support_append_iff]
        exact Or.inr hwzu₂
      have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₁, hw₂⟩
      have hzw : z ∈ (T.path r₀ w).support :=
        mem_subtreeSet_of_mem_path_from_ancestor hz₁ hwzu₁
      have hlen_le := hz_max w hwS
      have hlen_eq := congrArg Walk.length (T.path_append_of_mem_support hzw)
      rw [Walk.length_append] at hlen_eq
      by_contra hwne
      have hpos : 0 < (T.path z w).length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm hwne))
      omega
    · exfalso
      have hw₁ : w ∈ (T.path r₀ u₁).support := by
        rw [← T.path_append_of_mem_support hz₁, Walk.mem_support_append_iff]
        exact Or.inr hwzu₁
      have hw₂ : u₂ ∈ (T.path r₀ w).support :=
        mem_subtreeSet_of_mem_path_from_ancestor hy.2 hwu₂y
      exact Set.disjoint_left.mp (disjoint_subtreeSet_of_frontier_ne hu₁ hu₂ hne)
        (self_mem_subtreeSet T r₀ u₁) (mem_subtreeSet_trans hw₂ hw₁)
    · exfalso
      have hw₂ : w ∈ (T.path r₀ u₂).support := by
        rw [← T.path_append_of_mem_support hz₂, Walk.mem_support_append_iff]
        exact Or.inr hwzu₂
      have hw₁ : u₁ ∈ (T.path r₀ w).support :=
        mem_subtreeSet_of_mem_path_from_ancestor hx.2 hwu₁x
      exact Set.disjoint_left.mp (disjoint_subtreeSet_of_frontier_ne hu₁ hu₂ hne)
        (mem_subtreeSet_trans hw₁ hw₂) (self_mem_subtreeSet T r₀ u₂)
    · exfalso
      exact Set.disjoint_left.mp (disjoint_subtreeSet_of_frontier_ne hu₁ hu₂ hne)
        (mem_subtreeSet_of_mem_path_from_ancestor hx.2 hwu₁x)
        (mem_subtreeSet_of_mem_path_from_ancestor hy.2 hwu₂y)
  have hxy_path : ((T.path x z).append (T.path z y)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨T.isPath_path x z, (T.isPath_path z y).tail, ?_⟩
    rw [List.disjoint_left]
    intro w hwx hwy
    have hwx' : w ∈ (T.path z x).support := by
      rw [← T.path_reverse z x, Walk.support_reverse, List.mem_reverse] at hwx
      exact hwx
    have hwy' : w ∈ (T.path z y).support := List.mem_of_mem_tail hwy
    have hwz : w = z := hinter w hwx' hwy'
    rw [hwz] at hwy
    have hnd := (T.isPath_path z y).support_nodup
    rw [← Walk.cons_tail_support (T.path z y), List.nodup_cons] at hnd
    exact hnd.1 hwy
  have hxy_eq : (T.path x z).append (T.path z y) = T.path x y := T.eq_path_of_isPath hxy_path
  have hz_xy : z ∈ (T.path x y).support := by
    rw [← hxy_eq, Walk.mem_support_append_iff]
    exact Or.inl (T.path x z).end_mem_support
  have hdx : T.dist r₀ x = T.dist r₀ z + T.dist z x := T.dist_eq_add_of_mem_path hxz
  have hdy : T.dist r₀ y = T.dist r₀ z + T.dist z y := T.dist_eq_add_of_mem_path hyz
  have hdxy : T.dist x y = T.dist x z + T.dist z y := T.dist_eq_add_of_mem_path hz_xy
  rw [T.dist_symm x z] at hdxy
  by_cases hz₀ : z = r₀
  · subst hz₀
    rw [T.dist_self] at hdx hdy
    linarith [T.dist_nonneg z x, T.dist_nonneg z y]
  · have hlt : T.dist r₀ z < 3 * delta T K r₀ z :=
      (hzB z (T.path r₀ z).end_mem_support hz₀).2 ⟨x, hx.1, hxz⟩
    obtain ⟨_, _, _, hr_min⟩ :=
      exists_min_dist_of_nonempty T K r₀ z ⟨x, hx.1, hxz⟩
    have hzx_min : delta T K r₀ z ≤ T.dist z x := hr_min x ⟨hx.1, hxz⟩
    have hzy_min : delta T K r₀ z ≤ T.dist z y := hr_min y ⟨hy.1, hyz⟩
    linarith

end RootRegionDecomposition

section Gluing

variable {V : Type*}

private def gluedAdj (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K) (a b : K) : Prop :=
  (∃ (u : U) (ha : a.1 ∈ Ku u) (hb : b.1 ∈ Ku u),
    (Hu u).tree.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
  (a = ⟨r₀, hr₀⟩ ∧ ∃ u : U, b = ru u) ∨
  (b = ⟨r₀, hr₀⟩ ∧ ∃ u : U, a = ru u)

private def gluedTree (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀) : SimpleGraph K where
  Adj := gluedAdj K r₀ hr₀ U Ku Hu ru
  symm := ⟨by
    rintro a b (⟨u, ha, hb, hadj⟩ | ⟨ha, u, hb⟩ | ⟨hb, u, ha⟩)
    · exact Or.inl ⟨u, hb, ha, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨ha, u, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, u, ha⟩)⟩
  loopless := ⟨by
    rintro a (⟨u, ha, _, hadj⟩ | ⟨ha, u, ha'⟩ | ⟨ha, u, ha'⟩)
    · exact hadj.ne rfl
    · exact hKu_ne u (ha' ▸ hru_mem u) (congrArg Subtype.val ha)
    · exact hKu_ne u (ha' ▸ hru_mem u) (congrArg Subtype.val ha)⟩

private noncomputable def gluedWeight (T : WeightedTree V) (K : Set V) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (a b : K) : ℝ := by
  classical
  exact if h : ∃ u : U, a.1 ∈ Ku u ∧ b.1 ∈ Ku u then
    (Hu h.choose).weight ⟨a.1, h.choose_spec.1⟩ ⟨b.1, h.choose_spec.2⟩
  else
    T.dist a.1 b.1

private lemma gluedWeight_eq_of_mem (T : WeightedTree V) (K : Set V) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u))
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    {u : U} {a b : K} (ha : a.1 ∈ Ku u) (hb : b.1 ∈ Ku u) :
    gluedWeight T K U Ku Hu a b = (Hu u).weight ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  classical
  have hex : ∃ v : U, a.1 ∈ Ku v ∧ b.1 ∈ Ku v := ⟨u, ha, hb⟩
  simp only [gluedWeight, hex, ↓reduceDIte]
  have heq : hex.choose = u := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec.1 ha
  subst heq
  rfl

private lemma gluedWeight_eq_dist_of_root_left (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u))
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀) (b : K) :
    gluedWeight T K U Ku Hu ⟨r₀, hr₀⟩ b = T.dist r₀ b.1 := by
  classical
  have hnot : ¬∃ u : U, (⟨r₀, hr₀⟩ : K).1 ∈ Ku u ∧ b.1 ∈ Ku u := by
    rintro ⟨u, ha, _⟩
    exact hKu_ne u ha rfl
  simp [gluedWeight, hnot]

private lemma gluedWeight_symm (T : WeightedTree V) (K : Set V) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u))
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂)) (a b : K) :
    gluedWeight T K U Ku Hu a b = gluedWeight T K U Ku Hu b a := by
  by_cases hex : ∃ u : U, a.1 ∈ Ku u ∧ b.1 ∈ Ku u
  · obtain ⟨u, ha, hb⟩ := hex
    rw [gluedWeight_eq_of_mem T K U Ku Hu hdisj ha hb,
      gluedWeight_eq_of_mem T K U Ku Hu hdisj hb ha, (Hu u).weight_symm]
  · have hex' : ¬∃ u : U, b.1 ∈ Ku u ∧ a.1 ∈ Ku u := fun ⟨u, hb, ha⟩ ↦ hex ⟨u, ha, hb⟩
    simp [gluedWeight, hex, hex', T.dist_symm]

private lemma gluedWeight_nonneg (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u))
    (ru : U → K) (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    {a b : K} (h : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Adj a b) :
    0 ≤ gluedWeight T K U Ku Hu a b := by
  rcases h with ⟨u, ha, hb, hadj⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · rw [gluedWeight_eq_of_mem T K U Ku Hu hdisj ha hb]
    exact (Hu u).weight_nonneg hadj
  · rw [gluedWeight_eq_dist_of_root_left T K r₀ hr₀ U Ku Hu hKu_ne]
    exact T.dist_nonneg r₀ _
  · rw [gluedWeight_symm T K U Ku Hu hdisj,
      gluedWeight_eq_dist_of_root_left T K r₀ hr₀ U Ku Hu hKu_ne]
    exact T.dist_nonneg r₀ _

private def gluedSubtreeHom (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K) (Hu : ∀ u : U, WeightedTree (Ku u))
    (ru : U → K) (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀) (u : U) :
    (Hu u).tree →g gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne where
  toFun x := ⟨x.1, hKu_sub u x.2⟩
  map_rel' {x y} h := Or.inl ⟨u, x.2, y.2, h⟩

private lemma gluedSubtreeHom_injective (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K) (Hu : ∀ u : U, WeightedTree (Ku u))
    (ru : U → K) (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀) (u : U) :
    Function.Injective (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : K ↦ z.1) h)

private lemma gluedTree_connected (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K) (Hu : ∀ u : U, WeightedTree (Ku u))
    (ru : U → K) (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u) :
    (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Connected := by
  have hreach : ∀ x : K, (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Reachable
      ⟨r₀, hr₀⟩ x := by
    intro x
    by_cases hxr : x = ⟨r₀, hr₀⟩
    · subst hxr; exact Reachable.refl _
    · have hne : x.1 ≠ r₀ := fun h ↦ hxr (Subtype.ext h)
      obtain ⟨u, hx⟩ := hcover x hne
      let q := ((Hu u).path ⟨(ru u).1, hru_mem u⟩ ⟨x.1, hx⟩).map
        (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u)
      have hadj : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Adj ⟨r₀, hr₀⟩ (ru u) :=
        Or.inr (Or.inl ⟨rfl, u, rfl⟩)
      exact ⟨Walk.cons hadj q⟩
  exact { nonempty := ⟨⟨r₀, hr₀⟩⟩, preconnected := fun a b ↦ (hreach a).symm.trans (hreach b) }

private lemma walk_from_root_first_edge (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    {u : U} {y : K} (hy : y.1 ∈ Ku u)
    {p : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Walk ⟨r₀, hr₀⟩ y}
    (hp : p.IsPath) :
    p.getVert 1 = ru u := by
  classical
  have hex : ∃ k : ℕ, k ≤ p.length ∧ (p.getVert k).1 ∈ Ku u :=
    ⟨p.length, le_rfl, by simpa using hy⟩
  let j : ℕ := Nat.find hex
  have hj : j ≤ p.length ∧ (p.getVert j).1 ∈ Ku u := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    have hr0 : (p.getVert 0).1 ∈ Ku u := h0 ▸ hj.2
    rw [p.getVert_zero] at hr0
    exact hKu_ne u hr0 rfl
  have hj_prev : (p.getVert (j - 1)).1 ∉ Ku u := by
    intro hmem
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hj0) zero_lt_one)
      ⟨Nat.le_trans (Nat.sub_le j 1) hj.1, hmem⟩
  have hadj : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Adj
      (p.getVert (j - 1)) (p.getVert j) := by
    have hlt : j - 1 < p.length := by omega
    have hsuc := p.adj_getVert_succ hlt
    rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hsuc
  have hstep : p.getVert (j - 1) = ⟨r₀, hr₀⟩ ∧ p.getVert j = ru u := by
    rcases hadj with ⟨v, ha, hb, _⟩ | ⟨h1, v, h2⟩ | ⟨h1, _, _⟩
    · have hvu : v = u := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hb hj.2
      exact absurd (hvu ▸ ha) hj_prev
    · have hvu : v = u := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (h2 ▸ hru_mem v) hj.2
      exact ⟨h1, hvu ▸ h2⟩
    · exact absurd (congrArg Subtype.val h1) (hKu_ne u hj.2)
  have hinj : j - 1 = 0 :=
    hp.getVert_injOn (by simp only [Set.mem_ofPred_eq]; omega) (by simp)
      (hstep.1.trans (p.getVert_zero).symm)
  have hj1 : j = 1 := by omega
  exact hj1 ▸ hstep.2

private lemma walk_from_root_decompose (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    {u : U} :
    ∀ {a y : K} (p : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Walk a y),
      a = ⟨r₀, hr₀⟩ → y.1 ∈ Ku u → p.IsPath →
      ∃ (z : K) (hadj : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Adj a z)
        (q : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Walk z y),
        p = Walk.cons hadj q ∧ z = ru u := by
  intro a y p ha hy hp
  cases p with
  | nil =>
    subst ha
    exact absurd rfl (hKu_ne u hy)
  | @cons _ z _ hadj q =>
    subst ha
    have hgv := walk_from_root_first_edge K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj hy hp
    exact ⟨z, hadj, q, rfl, by simpa using hgv⟩

private lemma mem_Ku_of_walk_notMem_root (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂)) (u : U) :
    ∀ {a b : K} (p : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Walk a b),
      a.1 ∈ Ku u → ⟨r₀, hr₀⟩ ∉ p.support → b.1 ∈ Ku u
  | _, _, .nil, ha, _ => ha
  | _, _, .cons (v := z) hadj q, ha, hroot => by
    have hroot_mem : ∀ x, x ∈ q.support → x ∈ (Walk.cons hadj q).support := fun x hx ↦ by
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr hx
    have hz_ne : z ≠ ⟨r₀, hr₀⟩ := fun h ↦ hroot (hroot_mem _ (h ▸ q.start_mem_support))
    have hz_mem : z.1 ∈ Ku u := by
      rcases hadj with ⟨v, ha', hz', _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · have hvu : v = u := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) ha' ha
        exact hvu ▸ hz'
      · exact absurd (congrArg Subtype.val h1) (hKu_ne u ha)
      · exact absurd h1 hz_ne
    exact mem_Ku_of_walk_notMem_root K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj u q hz_mem
      (fun h ↦ hroot (hroot_mem _ h))

private lemma step_lowerGluedWalk (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂)) (u : U)
    {a z : K} (hadj : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Adj a z)
    (ha : a.1 ∈ Ku u) (hz_ne : z ≠ ⟨r₀, hr₀⟩) :
    ∃ hz : z.1 ∈ Ku u, (Hu u).tree.Adj ⟨a.1, ha⟩ ⟨z.1, hz⟩ := by
  rcases hadj with ⟨v, ha', hz', hsub⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
  · have hvu : v = u := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) ha' ha
    subst hvu
    exact ⟨hz', hsub⟩
  · exact absurd (congrArg Subtype.val h1) (hKu_ne u ha)
  · exact absurd h1 hz_ne

private def lowerGluedWalk (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂)) (u : U) :
    ∀ {a b : K} (p : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Walk a b)
      (ha : a.1 ∈ Ku u) (hroot : ⟨r₀, hr₀⟩ ∉ p.support),
      (Hu u).tree.Walk ⟨a.1, ha⟩
        ⟨b.1, mem_Ku_of_walk_notMem_root K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj u p ha hroot⟩
  | _, _, .nil, _, _ => Walk.nil
  | _, _, .cons (v := z) hadj q, ha, hroot =>
    have hroot_mem : ∀ x, x ∈ q.support → x ∈ (Walk.cons hadj q).support := fun x hx ↦ by
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr hx
    have hz_ne : z ≠ ⟨r₀, hr₀⟩ := fun h ↦ hroot (hroot_mem _ (h ▸ q.start_mem_support))
    have hstep := step_lowerGluedWalk K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj u hadj ha hz_ne
    Walk.cons hstep.choose_spec
      (lowerGluedWalk K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj u q hstep.choose
        (fun h ↦ hroot (hroot_mem _ h)))

private lemma map_lowerGluedWalk (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K) (Hu : ∀ u : U, WeightedTree (Ku u))
    (ru : U → K) (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂)) (u : U) :
    ∀ {a b : K} (p : (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Walk a b)
      (ha : a.1 ∈ Ku u) (hroot : ⟨r₀, hr₀⟩ ∉ p.support),
      (lowerGluedWalk K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj u p ha hroot).map
        (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u) = p
  | _, _, .nil, _, _ => rfl
  | _, _, .cons _ q, ha, hroot => by
    rw [lowerGluedWalk, Walk.map_cons,
      map_lowerGluedWalk K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj u q _ _]
    rfl

private lemma gluedTree_isAcyclic (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K) (U : Set V)
    (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K) (Hu : ∀ u : U, WeightedTree (Ku u))
    (ru : U → K) (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    (hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u) :
    (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).IsAcyclic := by
  classical
  intro v c hc
  by_cases hroot : ⟨r₀, hr₀⟩ ∈ c.support
  · let c' := c.rotate ⟨r₀, hr₀⟩ hroot
    have hc' : c'.IsCycle := hc.rotate hroot
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    cases hceq : c' with
    | nil =>
      rw [hceq, Walk.length_nil] at hlen3
      omega
    | @cons _ z _ hadj q =>
      have hu_ex : ∃ u : U, z = ru u := by
        rcases hadj with ⟨u, h0, _, _⟩ | ⟨_, u, hz⟩ | ⟨_, u, h0⟩
        · exact absurd h0 (fun h ↦ hKu_ne u h rfl)
        · exact ⟨u, hz⟩
        · exact absurd (congrArg Subtype.val h0).symm (hKu_ne u (hru_mem u))
      obtain ⟨u, rfl⟩ := hu_ex
      have hq_path : q.IsPath := ((Walk.cons_isCycle_iff q hadj).mp (hceq ▸ hc')).1
      have hq_rev : q.reverse.IsPath := hq_path.reverse
      obtain ⟨w, _, q', hqeq, rfl⟩ := walk_from_root_decompose K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne
        hdisj q.reverse rfl (hru_mem u) hq_rev
      have hq'_path : q'.IsPath := Walk.IsPath.of_cons (hqeq ▸ hq_rev)
      have hq'_nil : q'.Nil := Walk.isPath_iff_nil.mp hq'_path
      have hq1 : q.length = 1 := by
        have hlen_rev : q.reverse.length = 1 := by
          cases hq'_nil
          rw [hqeq, Walk.length_cons, Walk.length_nil]
        simpa using hlen_rev
      have hlen_c : c'.length = 2 := by
        rw [hceq, Walk.length_cons, hq1]
      omega
  · have hne : v.1 ≠ r₀ := fun h ↦ hroot ((Subtype.ext h : v = ⟨r₀, hr₀⟩) ▸ c.start_mem_support)
    obtain ⟨u, hv⟩ := hcover v hne
    let q := lowerGluedWalk K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj u c hv hroot
    have hmap : q.map (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u) = c :=
      map_lowerGluedWalk K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj u c hv hroot
    have hq_len : 3 ≤ q.length := by
      let f := gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u
      have hlen_eq : q.length = c.length :=
        (Walk.length_map f q).symm.trans (congrArg Walk.length hmap)
      exact hlen_eq ▸ hc.three_le_length
    have hq_not_nil : ¬q.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    have hq_tail : q.tail.IsPath := by
      rw [Walk.isPath_def, Walk.support_tail_of_not_nil q hq_not_nil]
      have hmap_supp :
          q.support.tail.map
              (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u) =
            c.support.tail := by
        rw [List.map_tail, ← Walk.support_map, hmap]
        rfl
      have hnd : (q.support.tail.map
          (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u)).Nodup := by
        rw [hmap_supp]
        exact hc.support_nodup
      exact List.Nodup.of_map _ hnd
    have hq_cyc : q.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hq_tail, hq_len⟩
    exact (Hu u).isTree.isAcyclic q hq_cyc

private noncomputable def gluedWeightedTree (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K)
    (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    (hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u) : WeightedTree K where
  tree := gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne
  weight := gluedWeight T K U Ku Hu
  isTree := ⟨gluedTree_connected K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hcover,
    gluedTree_isAcyclic K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover⟩
  weight_nonneg _ _ h := gluedWeight_nonneg T K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne hdisj h
  weight_symm := gluedWeight_symm T K U Ku Hu hdisj

private lemma gluedSubtreeHom_weight (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K)
    (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂)) (u : U) :
    ∀ {a b : Ku u} (p : (Hu u).tree.Walk a b),
      (p.map (gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u)).weight
          (gluedWeight T K U Ku Hu) = p.weight (Hu u).weight
  | _, _, .nil => rfl
  | a, _, .cons (v := z) _ q => by
    rw [Walk.map_cons, Walk.weight_cons, Walk.weight_cons,
      gluedSubtreeHom_weight T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj u q,
      gluedWeight_eq_of_mem T K U Ku Hu hdisj a.2 z.2]
    rfl

private lemma gluedWeightedTree_dom (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K)
    (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    (hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u)
    (hHu_dom : ∀ u : U, ∀ x y : Ku u, T.dist x.1 y.1 ≤ (Hu u).dist x y)
    (x y : K) :
    T.dist x.1 y.1 ≤
      (gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover).dist x y := by
  let H := gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover
  have hwalk : ∀ {a b : K} (p : H.tree.Walk a b), T.dist a.1 b.1 ≤ p.weight H.weight := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a z b hadj q ih =>
      rw [Walk.weight_cons]
      have hedge : T.dist a.1 z.1 ≤ H.weight a z := by
        change (gluedTree K r₀ hr₀ U Ku Hu ru hru_mem hKu_ne).Adj a z at hadj
        change T.dist a.1 z.1 ≤ gluedWeight T K U Ku Hu a z
        rcases hadj with ⟨u, ha, hz, hsub⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
        · rw [gluedWeight_eq_of_mem T K U Ku Hu hdisj ha hz, ← (Hu u).dist_adj_eq hsub]
          exact hHu_dom u ⟨a.1, ha⟩ ⟨z.1, hz⟩
        · rw [gluedWeight_eq_dist_of_root_left T K r₀ hr₀ U Ku Hu hKu_ne]
        · rw [gluedWeight_symm T K U Ku Hu hdisj,
            gluedWeight_eq_dist_of_root_left T K r₀ hr₀ U Ku Hu hKu_ne, T.dist_symm]
      exact (T.dist_triangle a.1 z.1 b.1).trans (add_le_add hedge ih)
  rw [H.dist_eq_path_weight x y]
  exact hwalk (H.path x y)

private lemma gluedWeightedTree_dist_subtree (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K)
    (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    (hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u)
    {u : U} {x y : K} (hx : x.1 ∈ Ku u) (hy : y.1 ∈ Ku u) :
    (gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover).dist x y =
      (Hu u).dist ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
  let H := gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover
  let f := gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u
  let q := ((Hu u).path ⟨x.1, hx⟩ ⟨y.1, hy⟩).map f
  have hq_path : q.IsPath :=
    ((Hu u).isPath_path ⟨x.1, hx⟩ ⟨y.1, hy⟩).map
      (gluedSubtreeHom_injective K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u)
  have hq_eq : q = H.path x y := H.eq_path_of_isPath hq_path
  rw [H.dist_eq_path_weight x y, (Hu u).dist_eq_path_weight ⟨x.1, hx⟩ ⟨y.1, hy⟩, ← hq_eq]
  exact gluedSubtreeHom_weight T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj u
    ((Hu u).path ⟨x.1, hx⟩ ⟨y.1, hy⟩)

private lemma gluedWeightedTree_dist_root (T : WeightedTree V) (K : Set V) (r₀ : V)
    (hr₀ : r₀ ∈ K) (U : Set V) (Ku : U → Set V) (hKu_sub : ∀ u : U, Ku u ⊆ K)
    (Hu : ∀ u : U, WeightedTree (Ku u)) (ru : U → K)
    (hru_mem : ∀ u : U, (ru u).1 ∈ Ku u)
    (hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀)
    (hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂))
    (hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u)
    {u : U} {y : K} (hy : y.1 ∈ Ku u) :
    (gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover).dist
        ⟨r₀, hr₀⟩ y =
      T.dist r₀ (ru u).1 + (Hu u).dist ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩ := by
  let H := gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover
  let f := gluedSubtreeHom K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u
  let q : H.tree.Walk (ru u) y := ((Hu u).path ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩).map f
  have hq_path : q.IsPath :=
    ((Hu u).isPath_path ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩).map
      (gluedSubtreeHom_injective K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne u)
  have hroot_notMem : ⟨r₀, hr₀⟩ ∉ q.support := by
    intro hmem
    change ⟨r₀, hr₀⟩ ∈ (Walk.map f ((Hu u).path ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩)).support at hmem
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, _, hz⟩ := hmem
    exact hKu_ne u z.2 (congrArg Subtype.val hz)
  have hadj : H.tree.Adj ⟨r₀, hr₀⟩ (ru u) := Or.inr (Or.inl ⟨rfl, u, rfl⟩)
  let p : H.tree.Walk ⟨r₀, hr₀⟩ y := Walk.cons hadj q
  have hp_path : p.IsPath := (Walk.cons_isPath_iff hadj q).mpr ⟨hq_path, hroot_notMem⟩
  have hp_eq : p = H.path ⟨r₀, hr₀⟩ y := H.eq_path_of_isPath hp_path
  rw [H.dist_eq_path_weight ⟨r₀, hr₀⟩ y, ← hp_eq]
  change (Walk.cons hadj q).weight H.weight = _
  rw [Walk.weight_cons, (Hu u).dist_eq_path_weight ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩]
  have hw1 : H.weight ⟨r₀, hr₀⟩ (ru u) = T.dist r₀ (ru u).1 :=
    gluedWeight_eq_dist_of_root_left T K r₀ hr₀ U Ku Hu hKu_ne (ru u)
  have hw2 :
      q.weight H.weight = ((Hu u).path ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩).weight (Hu u).weight :=
    gluedSubtreeHom_weight T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj u
      ((Hu u).path ⟨(ru u).1, hru_mem u⟩ ⟨y.1, hy⟩)
  rw [hw1, hw2]

end Gluing

section SteinerRemovalTheorem

private theorem exists_subset_steinerRemoval_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V], Fintype.card V ≤ n →
      ∀ (T : WeightedTree V) (K : Set V) (r₀ : V) (hr₀ : r₀ ∈ K),
      ∃ H : WeightedTree K,
        (∀ x y : K, T.dist x.1 y.1 ≤ H.dist x y) ∧
        (∀ y : K, H.dist ⟨r₀, hr₀⟩ y ≤ 2 * T.dist r₀ y.1) ∧
        (∀ x y : K, H.dist x y ≤ 8 * T.dist x.1 y.1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard T K r₀ hr₀
    classical
    by_cases htriv : ∀ x ∈ K, x = r₀
    · have hsub : Subsingleton K :=
        ⟨fun a b ↦ Subtype.ext ((htriv a.1 a.2).trans (htriv b.1 b.2).symm)⟩
      have hne : Nonempty K := ⟨⟨r₀, hr₀⟩⟩
      let H : WeightedTree K := {
        tree := ⊥
        weight := fun _ _ ↦ 0
        isTree := IsTree.of_subsingleton
        weight_nonneg := fun _ _ _ ↦ le_rfl
        weight_symm := fun _ _ ↦ rfl }
      refine ⟨H, ?_, ?_, ?_⟩
      · intro x y
        have hxy : x = y := Subsingleton.elim x y
        subst hxy; simp
      · intro y
        have hy : y = ⟨r₀, hr₀⟩ := Subsingleton.elim y ⟨r₀, hr₀⟩
        subst hy; simp
      · intro x y
        have hxy : x = y := Subsingleton.elim x y
        subst hxy; simp
    · let U : Set V := frontier T K r₀
      let Ku : U → Set V := fun u ↦ K ∩ subtreeSet T r₀ u.1
      have hKu_sub : ∀ u : U, Ku u ⊆ K := fun _ _ h ↦ h.1
      have hKu_ne : ∀ (u : U) {x : K}, x.1 ∈ Ku u → x.1 ≠ r₀ := by
        intro u x hx hxr
        exact Set.disjoint_left.mp (subtreeSet_frontier_disjoint_rootRegion u.2) hx.2
          (hxr ▸ root_mem_rootRegion T K r₀)
      have hdisj : ∀ {u₁ u₂ : U}, u₁ ≠ u₂ → Disjoint (Ku u₁) (Ku u₂) := by
        intro u₁ u₂ hne
        exact (disjoint_subtreeSet_of_frontier_ne u₁.2 u₂.2
          (fun h ↦ hne (Subtype.ext h))).mono Set.inter_subset_right Set.inter_subset_right
      have hcover : ∀ x : K, x.1 ≠ r₀ → ∃ u : U, x.1 ∈ Ku u := by
        intro x hx_ne
        have hx_notB : x.1 ∉ rootRegion T K r₀ := by
          intro hxB
          have hmem : x.1 ∈ K ∩ rootRegion T K r₀ := ⟨x.2, hxB⟩
          rw [inter_rootRegion_eq_singleton T K hr₀, Set.mem_singleton_iff] at hmem
          exact hx_ne hmem
        obtain ⟨u, huU, hxu⟩ :=
          exists_frontier_of_notMem_rootRegion T K r₀ (T.path r₀ x.1).length x.1 le_rfl hx_notB
        exact ⟨⟨u, huU⟩, x.2, hxu⟩
      have hex_u : ∀ u : U, ∃ (Hu : WeightedTree (Ku u)) (ru : Ku u),
          (∀ x y : Ku u, T.dist x.1 y.1 ≤ Hu.dist x y) ∧
          (∀ y : Ku u, Hu.dist ru y ≤ 2 * T.dist ru.1 y.1) ∧
          (∀ x y : Ku u, Hu.dist x y ≤ 8 * T.dist x.1 y.1) ∧
          3 * T.dist u.1 ru.1 ≤ T.dist r₀ u.1 := by
        intro u
        obtain ⟨r_u_val, hr_u_mem, _, _, hr_u_3⟩ := frontier_spec u.2
        let S := subtreeSet T r₀ u.1
        have hSne : S.Nonempty := ⟨u.1, self_mem_subtreeSet T r₀ u.1⟩
        let Tu := induceConvex T S hSne (subtreeSet_convex T r₀ u.1)
        let K_sub : Set S := {x : S | x.1 ∈ K}
        let r_u_sub : S := ⟨r_u_val, hr_u_mem.2⟩
        have hr_u_sub : r_u_sub ∈ K_sub := hr_u_mem.1
        let _ : Fintype S := Fintype.ofFinite S
        have hm_lt : Fintype.card S < n := by
          have hnat := card_subtreeSet_frontier_lt u.2
          rw [Nat.card_eq_fintype_card] at hnat
          exact lt_of_lt_of_le hnat hcard
        obtain ⟨Hu_sub, hdom_sub, hroot_sub, hall_sub⟩ :=
          ih (Fintype.card S) hm_lt le_rfl Tu K_sub r_u_sub hr_u_sub
        let e : Ku u ≃ K_sub := {
          toFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2.1⟩
          invFun := fun y ↦ ⟨y.1.1, y.2, y.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
        let Hu : WeightedTree (Ku u) := Hu_sub.comapEquiv e
        let ru : Ku u := ⟨r_u_val, hr_u_mem⟩
        refine ⟨Hu, ru, ?_, ?_, ?_, hr_u_3⟩
        · intro x y
          rw [Hu_sub.comapEquiv_dist e x y]
          have h1 := hdom_sub (e x) (e y)
          rwa [induceConvex_dist] at h1
        · intro y
          rw [Hu_sub.comapEquiv_dist e ru y]
          have h1 := hroot_sub (e y)
          rwa [induceConvex_dist] at h1
        · intro x y
          rw [Hu_sub.comapEquiv_dist e x y]
          have h1 := hall_sub (e x) (e y)
          rwa [induceConvex_dist] at h1
      let Hu : ∀ u : U, WeightedTree (Ku u) := fun u ↦ (hex_u u).choose
      let ru_sub : ∀ u : U, Ku u := fun u ↦ (hex_u u).choose_spec.choose
      let ru : U → K := fun u ↦ ⟨(ru_sub u).1, (ru_sub u).2.1⟩
      have hru_mem : ∀ u : U, (ru u).1 ∈ Ku u := fun u ↦ (ru_sub u).2
      have hHu_dom : ∀ u : U, ∀ x y : Ku u, T.dist x.1 y.1 ≤ (Hu u).dist x y :=
        fun u ↦ (hex_u u).choose_spec.choose_spec.1
      have hHu_root : ∀ u : U, ∀ y : Ku u, (Hu u).dist (ru_sub u) y ≤ 2 * T.dist (ru u).1 y.1 :=
        fun u ↦ (hex_u u).choose_spec.choose_spec.2.1
      have hHu_all : ∀ u : U, ∀ x y : Ku u, (Hu u).dist x y ≤ 8 * T.dist x.1 y.1 :=
        fun u ↦ (hex_u u).choose_spec.choose_spec.2.2.1
      have hru_3 : ∀ u : U, 3 * T.dist u.1 (ru u).1 ≤ T.dist r₀ u.1 :=
        fun u ↦ (hex_u u).choose_spec.choose_spec.2.2.2
      let H := gluedWeightedTree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj hcover
      have hroot_bound : ∀ y : K, H.dist ⟨r₀, hr₀⟩ y ≤ 2 * T.dist r₀ y.1 := by
        intro y
        by_cases hyr : y = ⟨r₀, hr₀⟩
        · subst hyr; simp
        · obtain ⟨u, hyu⟩ := hcover y (fun h ↦ hyr (Subtype.ext h))
          have hdist := gluedWeightedTree_dist_root T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne
            hdisj hcover hyu
          have htri1 : T.dist r₀ (ru u).1 ≤ T.dist r₀ u.1 + T.dist u.1 (ru u).1 :=
            T.dist_triangle r₀ u.1 (ru u).1
          have htri2 : T.dist (ru u).1 y.1 ≤ T.dist (ru u).1 u.1 + T.dist u.1 y.1 :=
            T.dist_triangle (ru u).1 u.1 y.1
          have hsymm : T.dist (ru u).1 u.1 = T.dist u.1 (ru u).1 := T.dist_symm _ _
          have hadd : T.dist r₀ y.1 = T.dist r₀ u.1 + T.dist u.1 y.1 :=
            T.dist_eq_add_of_mem_path hyu.2
          have hsub := hHu_root u ⟨y.1, hyu⟩
          have h3 := hru_3 u
          change H.dist ⟨r₀, hr₀⟩ y =
            T.dist r₀ (ru u).1 + (Hu u).dist (ru_sub u) ⟨y.1, hyu⟩ at hdist
          linarith
      refine ⟨H, gluedWeightedTree_dom T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne hdisj
        hcover hHu_dom, hroot_bound, ?_⟩
      intro x y
      by_cases hxr : x = ⟨r₀, hr₀⟩
      · subst hxr
        exact (hroot_bound y).trans (by linarith [T.dist_nonneg r₀ y.1])
      · by_cases hyr : y = ⟨r₀, hr₀⟩
        · subst hyr
          rw [H.dist_symm, T.dist_symm x.1 r₀]
          exact (hroot_bound x).trans (by linarith [T.dist_nonneg r₀ x.1])
        · obtain ⟨u₁, hxu₁⟩ := hcover x (fun h ↦ hxr (Subtype.ext h))
          obtain ⟨u₂, hyu₂⟩ := hcover y (fun h ↦ hyr (Subtype.ext h))
          by_cases hu : u₁ = u₂
          · subst hu
            rw [gluedWeightedTree_dist_subtree T K r₀ hr₀ U Ku hKu_sub Hu ru hru_mem hKu_ne
              hdisj hcover hxu₁ hyu₂]
            exact hHu_all u₁ ⟨x.1, hxu₁⟩ ⟨y.1, hyu₂⟩
          · have hune : u₁.1 ≠ u₂.1 := fun h ↦ hu (Subtype.ext h)
            have hlca := lca_frontier_bound u₁.2 u₂.2 hune hxu₁ hyu₂
            have htri : H.dist x y ≤ H.dist x ⟨r₀, hr₀⟩ + H.dist ⟨r₀, hr₀⟩ y :=
              H.dist_triangle x ⟨r₀, hr₀⟩ y
            rw [H.dist_symm x ⟨r₀, hr₀⟩] at htri
            linarith [hroot_bound x, hroot_bound y]

/-- **Gupta's 8-stretch Steiner point removal theorem**: given any finite weighted tree `T` on
`V`, a nonempty type `X`, and an injective map `ι : X → V`, there exists a weighted tree `T'` on
`X` dominating `(ι ·)` with multiplicative stretch at most `8`. -/
theorem exists_steinerPointRemoval_le_eight {V X : Type*} [Finite V] [Nonempty X]
    (T : WeightedTree V) {ι : X → V} (hι : Function.Injective ι) :
    ∃ T' : WeightedTree X,
      ∀ x y : X, T.dist (ι x) (ι y) ≤ T'.dist x y ∧ T'.dist x y ≤ 8 * T.dist (ι x) (ι y) := by
  classical
  have := Fintype.ofFinite V
  let K : Set V := Set.range ι
  let x₀ : X := Classical.arbitrary X
  have hr₀ : ι x₀ ∈ K := ⟨x₀, rfl⟩
  obtain ⟨H, hdom, _, hall⟩ :=
    exists_subset_steinerRemoval_aux (Fintype.card V) le_rfl T K (ι x₀) hr₀
  let e : X ≃ K := Equiv.ofInjective ι hι
  refine ⟨H.comapEquiv e, fun x y ↦ ?_⟩
  rw [H.comapEquiv_dist e x y]
  exact ⟨hdom (e x) (e y), hall (e x) (e y)⟩

end SteinerRemovalTheorem

section StarLowerBound

/-- **Three-leaf unit star lower bound**: on the four-vertex unit star `K_{1,3}` centered at `0`
with leaves `1, 2, 3`, every dominating weighted tree `T'` on `Fin 3` stretches at least one pair
of distinct leaves by a factor of at least `2`. -/
theorem exists_steiner_star_no_stretch_lt_two :
    ∀ T' : WeightedTree (Fin 3),
      (∀ i j : Fin 3,
        (unitStarWeightedTree (0 : Fin 4)).dist i.succ j.succ ≤ T'.dist i j) →
      ∃ i j : Fin 3, i ≠ j ∧
        2 * (unitStarWeightedTree (0 : Fin 4)).dist i.succ j.succ ≤ T'.dist i j := by
  intro T' hdom
  have hdist_two : ∀ i j : Fin 3, i ≠ j →
      (unitStarWeightedTree (0 : Fin 4)).dist i.succ j.succ = 2 := fun i j hij ↦
    unitStarWeightedTree_dist_of_ne_center 0
      ((Fin.succ_injective 3).ne hij) (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
  have hge2 : ∀ i j : Fin 3, i ≠ j → 2 ≤ T'.dist i j := fun i j hij ↦
    (hdist_two i j hij) ▸ hdom i j
  let p := T'.path 0 1
  by_cases h2p : (2 : Fin 3) ∈ p.support
  · refine ⟨0, 1, by decide, ?_⟩
    rw [hdist_two 0 1 (by decide), T'.dist_eq_add_of_mem_path h2p]
    linarith [hge2 0 2 (by decide), hge2 2 1 (by decide)]
  · have hp_path : p.IsPath := T'.isPath_path 0 1
    have hp_not_nil : ¬p.Nil := Walk.not_nil_of_ne (by decide)
    have hlen_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp hp_not_nil
    have hsub : p.support.toFinset ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro v hv
      rw [List.mem_toFinset] at hv
      fin_cases v
      · simp
      · simp
      · exact absurd hv h2p
    have hcard_le : p.support.length ≤ 2 := by
      rw [← List.toFinset_card_of_nodup hp_path.support_nodup]
      exact (Finset.card_le_card hsub).trans (by decide)
    have hlen_eq : p.length = 1 := by
      have hsupp_len : p.support.length = p.length + 1 := Walk.length_support p
      omega
    have hadj01 : T'.tree.Adj 0 1 := by
      have hadj := p.adj_getVert_succ (by omega : 0 < p.length)
      simpa [p.getVert_zero, ← hlen_eq, p.getVert_length] using hadj
    let q := T'.path 0 2
    by_cases h1q : (1 : Fin 3) ∈ q.support
    · refine ⟨0, 2, by decide, ?_⟩
      rw [hdist_two 0 2 (by decide), T'.dist_eq_add_of_mem_path h1q]
      linarith [hge2 0 1 (by decide), hge2 1 2 (by decide)]
    · let r : T'.tree.Walk 1 2 := Walk.cons hadj01.symm q
      have hr_path : r.IsPath := (Walk.cons_isPath_iff hadj01.symm q).mpr ⟨T'.isPath_path 0 2, h1q⟩
      have hr_eq : r = T'.path 1 2 := T'.eq_path_of_isPath hr_path
      have h0r : (0 : Fin 3) ∈ (T'.path 1 2).support := by
        rw [← hr_eq, Walk.support_cons, List.mem_cons]
        exact Or.inr q.start_mem_support
      refine ⟨1, 2, by decide, ?_⟩
      rw [hdist_two 1 2 (by decide), T'.dist_eq_add_of_mem_path h0r]
      linarith [hge2 1 0 (by decide), hge2 0 2 (by decide)]

/-- Corollary of `exists_steiner_star_no_stretch_lt_two`: no stretch `< 2` holds universally on
the four-vertex unit star `K_{1,3}`. -/
theorem not_forall_lt_two_steiner_star {α : ℝ} (hα : α < 2) :
    ¬∃ T' : WeightedTree (Fin 3), ∀ i j : Fin 3,
      (unitStarWeightedTree (0 : Fin 4)).dist i.succ j.succ ≤ T'.dist i j ∧
        T'.dist i j ≤ α * (unitStarWeightedTree (0 : Fin 4)).dist i.succ j.succ := by
  rintro ⟨T', hT'⟩
  obtain ⟨i, j, hij, hge⟩ := exists_steiner_star_no_stretch_lt_two T' fun i j ↦ (hT' i j).1
  have hpos : 0 < (unitStarWeightedTree (0 : Fin 4)).dist i.succ j.succ := by
    rw [unitStarWeightedTree_dist_of_ne_center 0
      ((Fin.succ_injective 3).ne hij) (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)]
    norm_num
  have hle := (hT' i j).2
  nlinarith

end StarLowerBound

end WeightedTree

end PaperLib.SimpleGraph

namespace PaperLib.Metric

open _root_.Metric

section SteinerCoverTransfer

/-- **Steiner-to-Steiner-free tree cover transfer**: any family of `k` Steiner weighted trees on a
finite type `V` covering `(X, ι)` with stretch `α` (`ι : X → V` injective, `X` nonempty) yields a
Steiner-free `(8 * α, k)`-tree cover of `X`. -/
theorem exists_isTreeCover_of_steiner {X V : Type*} [PseudoMetricSpace X]
    [Nonempty X] [Finite V]
    {α : ℝ} {k : ℕ} {T : Fin k → SimpleGraph.WeightedTree V}
    {ι : X → V} (hι : Function.Injective ι)
    (hdom : ∀ (i : Fin k) (x y : X), dist x y ≤ (T i).dist (ι x) (ι y))
    (hcov : ∀ x y : X, ∃ i : Fin k, (T i).dist (ι x) (ι y) ≤ α * dist x y) :
    ∃ T' : Fin k → SimpleGraph.WeightedTree X, IsTreeCover (8 * α) k T' := by
  classical
  have hstep : ∀ i : Fin k, ∃ Ti' : SimpleGraph.WeightedTree X,
      ∀ x y : X, (T i).dist (ι x) (ι y) ≤ Ti'.dist x y ∧
        Ti'.dist x y ≤ 8 * (T i).dist (ι x) (ι y) := fun i ↦
    SimpleGraph.WeightedTree.exists_steinerPointRemoval_le_eight (T i) hι
  let T' : Fin k → SimpleGraph.WeightedTree X := fun i ↦ (hstep i).choose
  refine ⟨T', (isTreeCover_iff).mpr
    ⟨fun i ↦ SimpleGraph.WeightedTree.dominates_iff.mpr fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · exact (hdom i x y).trans ((hstep i).choose_spec x y).1
  · obtain ⟨i, hi⟩ := hcov x y
    refine ⟨i, (((hstep i).choose_spec x y).2).trans ?_⟩
    linarith

/-- **Steiner-to-Steiner-free Ramsey tree cover transfer**: any family of `k` Steiner weighted
trees on a finite type `V` giving a Ramsey stretch-`α` cover of `(X, ι)` (`ι : X → V` injective,
`X` nonempty) yields a Steiner-free Ramsey `(8 * α, k)`-tree cover of `X`. -/
theorem exists_isRamseyTreeCover_of_steiner {X V : Type*} [PseudoMetricSpace X]
    [Nonempty X] [Finite V]
    {α : ℝ} {k : ℕ} {T : Fin k → SimpleGraph.WeightedTree V}
    {ι : X → V} (hι : Function.Injective ι)
    (hdom : ∀ (i : Fin k) (x y : X), dist x y ≤ (T i).dist (ι x) (ι y))
    (hcov : ∀ x : X, ∃ i : Fin k, ∀ y : X, (T i).dist (ι x) (ι y) ≤ α * dist x y) :
    ∃ T' : Fin k → SimpleGraph.WeightedTree X, IsRamseyTreeCover (8 * α) k T' := by
  classical
  have hstep : ∀ i : Fin k, ∃ Ti' : SimpleGraph.WeightedTree X,
      ∀ x y : X, (T i).dist (ι x) (ι y) ≤ Ti'.dist x y ∧
        Ti'.dist x y ≤ 8 * (T i).dist (ι x) (ι y) := fun i ↦
    SimpleGraph.WeightedTree.exists_steinerPointRemoval_le_eight (T i) hι
  let T' : Fin k → SimpleGraph.WeightedTree X := fun i ↦ (hstep i).choose
  refine ⟨T', (isRamseyTreeCover_iff).mpr
    ⟨fun i ↦ SimpleGraph.WeightedTree.dominates_iff.mpr fun x y ↦ ?_, fun x ↦ ?_⟩⟩
  · exact (hdom i x y).trans ((hstep i).choose_spec x y).1
  · obtain ⟨i, hi⟩ := hcov x
    refine ⟨i, fun y ↦ (((hstep i).choose_spec x y).2).trans ?_⟩
    linarith [hi y]

end SteinerCoverTransfer

end PaperLib.Metric
