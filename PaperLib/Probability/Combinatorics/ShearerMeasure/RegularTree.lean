module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Combinatorics.ShearerMeasure.Basic
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Shearer's Critical Threshold on Regular Trees and Acyclic Graphs

This module proves **Shearer's Theorem (1985)** determining the exact critical Shearer threshold
of every $d$-regular tree ($d \ge 2$), $p_{\mathrm{Sh}}(T_d) = 1 - (d - 1)^{d - 1} / d^d$,
together with the sharp acyclic bounded-degree upper bound, finite subtree approximation below
$p_{\mathrm{Sh}}(T_d)$, and exact evaluations on `SimpleGraph.regularTreeGraph` ($d = 0, 1, 2, 3$)
and `SimpleGraph.intLineGraph`.

## Main declarations

- `ProbabilityTheory.shearerFunction_disjoint_union`,
  `shearerFunction_biUnion_of_pairwise_no_adj`.
- `ProbabilityTheory.pShearerRegularTree`, `pShearerRegularTree_def`, `pShearerRegularTree_two`,
  `pShearerRegularTree_three`, `pShearerRegularTree_pos`, `pShearerRegularTree_lt_one`,
  `pShearerRegularTree_mem_Ico`, `tendsto_pShearerRegularTree_one`.
- `ProbabilityTheory.shearerFunction_pos_of_isAcyclic`,
  `shearerThreshold_le_pShearerRegularTree_of_isAcyclic`,
  `shearerFinThreshold_lt_pShearerRegularTree_of_isAcyclic`.
- `ProbabilityTheory.pShearerRegularTree_le_shearerThreshold_of_isTree_isRegularOfDegree`,
  `shearerThreshold_of_isTree_isRegularOfDegree`, `shearerThreshold_regularTreeGraph`,
  `exists_finite_tree_shearerFinThreshold_between`.
- `ProbabilityTheory.shearerThreshold_regularTreeGraph_zero`,
  `shearerThreshold_regularTreeGraph_one`, `shearerThreshold_regularTreeGraph_two`,
  `shearerThreshold_regularTreeGraph_three`, `shearerThreshold_intLineGraph`.
-/

@[expose] public section

namespace ProbabilityTheory

open SimpleGraph

/-! ### Factorization of `shearerFunction` across disconnected subsets -/

section DisjointUnion

variable {V : Type*}

/-- Factorization of `shearerFunction` across two disjoint finite vertex sets with no edges
between them. -/
theorem shearerFunction_disjoint_union [DecidableEq V] (G : SimpleGraph V) {A B : Finset V}
    (hdisj : Disjoint A B) (hadj : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (p : ℝ) :
    shearerFunction G (A ∪ B) p = shearerFunction G A p * shearerFunction G B p := by
  classical
  rw [shearerFunction_def, shearerFunction_def, shearerFunction_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun x : Finset V × Finset V ↦ x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    rcases Finset.mem_filter.mp h1 with ⟨h1s, h1i⟩; rcases Finset.mem_filter.mp h2 with ⟨h2s, h2i⟩
    rw [Finset.mem_powerset] at h1s h2s
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset_union h1s h2s), fun u hu v hv huv ↦ ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hu) with hu | hu <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hv | hv
    · exact h1i (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
    · exact hadj u (h1s hu) v (h2s hv)
    · exact fun h ↦ hadj v (h1s hv) u (h2s hu) h.symm
    · exact h2i (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv
  · intro x hx y hy hxy; dsimp only at hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    have hsp : ∀ {X Y : Finset V}, X ⊆ A → Y ⊆ B → (X ∪ Y) ∩ A = X ∧ (X ∪ Y) ∩ B = Y :=
      fun hX hY ↦
        ⟨by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hX,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_right hY).symm, Finset.union_empty],
         by rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hY,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hX), Finset.empty_union]⟩
    have hx' := hsp (Finset.mem_powerset.mp (Finset.mem_filter.mp hx1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hx2).1)
    have hy' := hsp (Finset.mem_powerset.mp (Finset.mem_filter.mp hy1).1)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hy2).1)
    exact Prod.ext (by rw [← hx'.1, ← hy'.1, hxy]) (by rw [← hx'.2, ← hy'.2, hxy])
  · intro T hT
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hT) with ⟨hTs, hTi⟩
    rw [Finset.mem_powerset] at hTs
    refine ⟨(T ∩ A, T ∩ B), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hTi.mono (Finset.coe_subset.mpr Finset.inter_subset_left)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          hTi.mono (Finset.coe_subset.mpr Finset.inter_subset_left)⟩⟩), by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
        (Finset.mem_union.mp (hTs hv)).elim (fun h ↦ Or.inl ⟨hv, h⟩) (fun h ↦ Or.inr ⟨hv, h⟩)⟩⟩
  · intro x hx; rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
    have h1s := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
    have h2s := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
    rw [Finset.card_union_of_disjoint (hdisj.mono h1s h2s), pow_add]

/-- Factorization of `shearerFunction` across a finite family of pairwise disjoint finite vertex
sets with no edges between distinct sets. -/
theorem shearerFunction_biUnion_of_pairwise_no_adj {ι : Type*} [DecidableEq V] (G : SimpleGraph V)
    (I : Finset ι) (f : ι → Finset V) (hdisj : (I : Set ι).PairwiseDisjoint f)
    (hadj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ a ∈ f i, ∀ b ∈ f j, ¬ G.Adj a b) (p : ℝ) :
    shearerFunction G (I.biUnion f) p = ∏ i ∈ I, shearerFunction G (f i) p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hi, shearerFunction_disjoint_union G
      (Finset.disjoint_left.mpr fun a ha hb ↦ by
        rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
        exact Finset.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self i I))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) (fun h ↦ hi (h ▸ hj))) ha hbj)
      (fun a ha b hb ↦ by
        rcases Finset.mem_biUnion.mp hb with ⟨j, hj, hbj⟩
        exact hadj i (Finset.mem_insert_self i I) j (Finset.mem_insert_of_mem hj)
          (fun h ↦ hi (h ▸ hj)) a ha b hbj) p,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i I)))
        (fun j₁ hj₁ j₂ hj₂ hne ↦
          hadj j₁ (Finset.mem_insert_of_mem hj₁) j₂ (Finset.mem_insert_of_mem hj₂) hne)]

end DisjointUnion

/-! ### Explicit regular-tree Shearer threshold formula -/

section ExplicitThreshold

/-- Shearer's explicit critical threshold for the $d$-regular tree ($d \ge 2$):
$p_{\mathrm{Sh}}(\mathbb{T}^d) = 1 - (d - 1)^{d - 1} / d^d$. -/
noncomputable def pShearerRegularTree (d : ℕ) : ℝ :=
  1 - ((d - 1 : ℝ) ^ (d - 1)) / ((d : ℝ) ^ d)

/-- Definitional unfolding of `ProbabilityTheory.pShearerRegularTree`. -/
theorem pShearerRegularTree_def (d : ℕ) :
    pShearerRegularTree d = 1 - ((d - 1 : ℝ) ^ (d - 1)) / ((d : ℝ) ^ d) := rfl

@[simp] theorem pShearerRegularTree_two : pShearerRegularTree 2 = 3 / 4 := by
  norm_num [pShearerRegularTree_def]

@[simp] theorem pShearerRegularTree_three : pShearerRegularTree 3 = 23 / 27 := by
  norm_num [pShearerRegularTree_def]

theorem one_sub_pShearerRegularTree (d : ℕ) :
    1 - pShearerRegularTree d = ((d - 1 : ℝ) ^ (d - 1)) / ((d : ℝ) ^ d) := by
  rw [pShearerRegularTree_def]; ring

/-- For every $d \ge 2$, `pShearerRegularTree d` is strictly positive. -/
theorem pShearerRegularTree_pos {d : ℕ} (hd : 2 ≤ d) : 0 < pShearerRegularTree d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [pShearerRegularTree_def, sub_pos, div_lt_one (pow_pos hd_pos d)]
  calc ((d : ℝ) - 1) ^ (d - 1) ≤ (d : ℝ) ^ (d - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = (d : ℝ) ^ (d - 1) * 1 := (mul_one _).symm
    _ < (d : ℝ) ^ (d - 1) * (d : ℝ) := mul_lt_mul_of_pos_left (by linarith) (pow_pos hd_pos _)
    _ = (d : ℝ) ^ d := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

/-- For every $d \ge 2$, `pShearerRegularTree d` is strictly less than $1$. -/
theorem pShearerRegularTree_lt_one {d : ℕ} (hd : 2 ≤ d) : pShearerRegularTree d < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [pShearerRegularTree_def, sub_lt_self_iff]
  exact div_pos (pow_pos (by linarith) (d - 1)) (pow_pos hd_pos d)

/-- For every $d \ge 2$, `pShearerRegularTree d ∈ [0, 1)`. -/
theorem pShearerRegularTree_mem_Ico {d : ℕ} (hd : 2 ≤ d) :
    pShearerRegularTree d ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨(pShearerRegularTree_pos hd).le, pShearerRegularTree_lt_one hd⟩

/-- As $d \to \infty$, `pShearerRegularTree d` converges to $1$. -/
theorem tendsto_pShearerRegularTree_one :
    Filter.Tendsto pShearerRegularTree Filter.atTop (nhds 1) := by
  have hzero : Filter.Tendsto (fun d : ℕ ↦ ((d - 1 : ℝ) ^ (d - 1)) / ((d : ℝ) ^ d))
      Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        exact div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (Nat.cast_nonneg d) _)⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun d hd ↦ by
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        calc ((d : ℝ) - 1) ^ (d - 1) / (d : ℝ) ^ d
            ≤ (d : ℝ) ^ (d - 1) / (d : ℝ) ^ d :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) _)
                (pow_nonneg hd_pos.le d)
          _ = 1 / (d : ℝ) := by
              rw [show (d : ℝ) ^ d = (d : ℝ) ^ (d - 1) * (d : ℝ) by
                rw [← pow_succ, Nat.sub_add_cancel hd]]; field_simp [hd_pos.ne']⟩)
      tendsto_one_div_atTop_nhds_zero_nat
  change Filter.Tendsto (fun d : ℕ ↦ 1 - ((d - 1 : ℝ) ^ (d - 1)) / ((d : ℝ) ^ d))
    Filter.atTop (nhds 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero

end ExplicitThreshold

/-! ### Acyclic upper bound and strict finite positivity -/

section AcyclicUpperBound

private lemma shearerFunction_child_biUnion {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (o u : V) (F : V → Finset V)
    (hsub : ∀ c ∈ hG.childrenFinset o u, (F c : Set V) ⊆ hG.sector o c) (p : ℝ) :
    shearerFunction G ((hG.childrenFinset o u).biUnion F) p =
      ∏ c ∈ hG.childrenFinset o u, shearerFunction G (F c) p := by
  refine shearerFunction_biUnion_of_pairwise_no_adj G (hG.childrenFinset o u) F
    (fun c₁ hc₁ c₂ hc₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ Set.disjoint_left.mp
      (hG.disjoint_sector_of_isChild_ne (hG.mem_childrenFinset_iff.mp hc₁)
        (hG.mem_childrenFinset_iff.mp hc₂) hne) (hsub c₁ hc₁ hw₁) (hsub c₂ hc₂ hw₂))
    (fun c₁ hc₁ c₂ hc₂ hne x hx y hy hadj ↦ ?_) p
  have h1 := hG.mem_childrenFinset_iff.mp hc₁; have h2 := hG.mem_childrenFinset_iff.mp hc₂
  rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hxy | hyx
  · exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne h1 h2 hne)
      (hG.isAncestor_trans (hsub c₁ hc₁ hx) hxy.isAncestor) (hsub c₂ hc₂ hy)
  · exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne h1 h2 hne)
      (hsub c₁ hc₁ hx) (hG.isAncestor_trans (hsub c₂ hc₂ hy) hyx.isAncestor)

private lemma mem_sector_of_child_sector {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {o u c w : V} (huc : hG.IsChild o u c) (hwc : w ∈ hG.sector o c) :
    (w ∈ hG.sector o u ∧ w ≠ u) ∧ (G.Adj u w → w = c) := by
  have hwu : w ∈ hG.sector o u ∧ w ≠ u :=
    hG.mem_sector_ne_iff_existsUnique_child.mpr ⟨c, ⟨huc, hwc⟩, fun c' ⟨huc', hwc'⟩ ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne huc' huc hne) hwc' hwc⟩
  refine ⟨hwu, fun hadj ↦ ?_⟩
  have hchild_w : hG.IsChild o u w := by
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with h | h
    · exact h
    · exact absurd (hG.isAncestor_antisymm hwu.1 h.isAncestor).symm hwu.2
  have hdc := (hG.isChild_iff_adj_and_dist_eq.mp huc).2
  have hdw := (hG.isChild_iff_adj_and_dist_eq.mp hchild_w).2
  have hcw := hG.isAncestor_iff_dist_add_dist_eq.mp hwc
  exact (hG.connected.dist_eq_zero_iff.mp (by omega : G.dist c w = 0)).symm

private lemma shearerFunction_sector_recurrence {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) (o u : V) (A : Finset V) (B : V → Finset V) (huA : u ∈ A)
    (hsub : ∀ c ∈ hG.childrenFinset o u, (B c : Set V) ⊆ hG.sector o c)
    (hmem : ∀ v, v ∈ A.erase u ↔ ∃ c ∈ hG.childrenFinset o u, v ∈ B c)
    [DecidablePred fun w : V ↦ ¬ G.Adj u w] (p : ℝ) :
    shearerFunction G (A.erase u) p =
        ∏ c ∈ hG.childrenFinset o u, shearerFunction G (B c) p ∧
      shearerFunction G ((A.erase u).filter (fun w ↦ ¬ G.Adj u w)) p =
        ∏ c ∈ hG.childrenFinset o u, shearerFunction G ((B c).erase c) p ∧
      shearerFunction G A p = shearerFunction G (A.erase u) p -
        (1 - p) * shearerFunction G ((A.erase u).filter (fun w ↦ ¬ G.Adj u w)) p := by
  have hE_eq : A.erase u = (hG.childrenFinset o u).biUnion B := by
    ext v; rw [hmem v, Finset.mem_biUnion]
  have hF_eq : (A.erase u).filter (fun w ↦ ¬ G.Adj u w) =
      (hG.childrenFinset o u).biUnion (fun c ↦ (B c).erase c) := by
    ext w
    simp only [Finset.mem_filter, hmem w, Finset.mem_biUnion, Finset.mem_erase]
    refine ⟨fun ⟨⟨c, hc, hw⟩, hna⟩ ↦
        ⟨c, hc, fun h ↦ hna (h ▸ (hG.mem_childrenFinset_iff.mp hc).adj), hw⟩,
      fun ⟨c, hc, hne, hw⟩ ↦ ⟨⟨c, hc, hw⟩, fun hadj ↦ hne
        ((mem_sector_of_child_sector hG (hG.mem_childrenFinset_iff.mp hc)
          (hsub c hc hw)).2 hadj)⟩⟩
  refine ⟨hE_eq ▸ shearerFunction_child_biUnion hG o u B hsub p,
    hF_eq ▸ shearerFunction_child_biUnion hG o u (fun c ↦ (B c).erase c)
      (fun c hc w hw ↦ hsub c hc (Finset.erase_subset _ _ hw)) p, ?_⟩
  have hins := shearerFunction_insert_of_notMem G (Finset.notMem_erase u A) p
  rwa [Finset.insert_erase huA] at hins

private lemma card_childrenFinset_root {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (o : V) : (hG.childrenFinset o o).card = G.degree o := by
  rw [← G.card_neighborFinset_eq_degree]; congr 1; ext w
  simp only [IsTree.mem_childrenFinset_iff, mem_neighborFinset, IsTree.isChild_def]
  exact ⟨And.left, fun hadj ↦ ⟨hadj, hG.isAncestor_root o w⟩⟩

private lemma card_childrenFinset_of_ne_root {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {o u : V} (hu : u ≠ o) : (hG.childrenFinset o u).card + 1 = G.degree u := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  have hnotmem : hG.treeParent o u ∉ hG.childrenFinset o u := fun hmem ↦ by
    have hpar := hG.isChild_treeParent hu
    exact hpar.ne (hG.isAncestor_antisymm hpar.isAncestor
      (hG.mem_childrenFinset_iff.mp hmem).isAncestor)
  rw [show G.neighborFinset u = insert (hG.treeParent o u) (hG.childrenFinset o u) by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, IsTree.mem_childrenFinset_iff]
      rw [hG.adj_iff_isChild_or_isChild (o := o)]
      exact ⟨fun h ↦ h.elim Or.inr fun hp ↦ Or.inl ((hG.treeParent_eq_iff hu).mpr hp).symm,
        fun h ↦ h.elim (fun heq ↦ Or.inr (heq ▸ hG.isChild_treeParent hu)) Or.inl⟩,
    Finset.card_insert_of_notMem hnotmem]

private lemma isAcyclic_induce {V : Type*} {G : SimpleGraph V} (hacyc : G.IsAcyclic)
    (S : Set V) : (G.induce S).IsAcyclic := fun _ c hc ↦
  hacyc (c.map (⟨Subtype.val, fun h ↦ h⟩ : G.induce S →g G)) (hc.map Subtype.val_injective)

private lemma degree_induce_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (S : Set V)
    [(G.induce S).LocallyFinite] (u : S) : (G.induce S).degree u ≤ G.degree u.1 := by
  classical
  rw [← (G.induce S).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  exact Finset.card_le_card fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    exact (G.mem_neighborFinset u.1 v.1).mpr (((G.induce S).mem_neighborFinset u v).mp hv)

private lemma reachable_induce_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V}
    {a b : V} (w : G.Walk a b) (hw : ∀ y ∈ w.support, y ∈ S) :
    (G.induce S).Reachable ⟨a, hw a w.start_mem_support⟩ ⟨b, hw b w.end_mem_support⟩ := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a₁ a₂ b hadj w ih =>
    exact (Adj.reachable (show (G.induce S).Adj ⟨a₁, hw a₁ (by simp)⟩ ⟨a₂, hw a₂ (by simp)⟩
      from hadj)).trans (ih fun y hy ↦ hw y (by simp [hy]))

private lemma tree_ratio_step {ι : Type*} (s : Finset ι) {f g : ι → ℝ} {α q : ℝ} {k : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hq : 0 < q) (hs : s.Nonempty) (hk : s.card ≤ k)
    (hfg : ∀ c ∈ s, 0 < g c ∧ α * g c < f c) :
    0 < ∏ c ∈ s, f c ∧ q * (∏ c ∈ s, g c) < (q * α⁻¹ ^ k) * (∏ c ∈ s, f c) := by
  have hf_pos : ∀ c ∈ s, 0 < f c := fun c hc ↦ (mul_pos hα0 (hfg c hc).1).trans (hfg c hc).2
  have hE_pos : 0 < ∏ c ∈ s, f c := Finset.prod_pos hf_pos
  refine ⟨hE_pos, ?_⟩
  have hprod_lt : (∏ c ∈ s, g c / f c) < ∏ _c ∈ s, α⁻¹ :=
    Finset.prod_lt_prod_of_nonempty₀ (fun c hc ↦ div_pos (hfg c hc).1 (hf_pos c hc))
      (fun c hc ↦ by
        rw [div_lt_iff₀ (hf_pos c hc), inv_mul_eq_div, lt_div_iff₀' hα0]; exact (hfg c hc).2) hs
  rw [Finset.prod_const, Finset.prod_div_distrib] at hprod_lt
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (hprod_lt.trans_le (pow_le_pow_right₀ ((one_le_inv₀ hα0).mpr hα1.le) hk)) hq) hE_pos
  rwa [mul_assoc, div_mul_cancel₀ _ hE_pos.ne'] at hlt

private lemma shearerFunction_pos_of_isTree_finite {U : Type*} [Fintype U] {H : SimpleGraph U}
    [H.LocallyFinite] (hH : H.IsTree) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ u, H.degree u ≤ d)
    {p : ℝ} (hp : pShearerRegularTree d ≤ p) (hp1 : p ≤ 1) :
    0 < shearerFunction H Finset.univ p := by
  rcases eq_or_lt_of_le hp1 with rfl | hplt1
  · simp
  classical
  let q : ℝ := 1 - p; let b : ℕ := d - 1; let α : ℝ := (b : ℝ) / (d : ℝ)
  have hq_pos : 0 < q := sub_pos.mpr hplt1
  have hd_eq : b + 1 = d := Nat.sub_add_cancel (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb_cast : (b : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr (by omega)) hd_pos
  have hα_lt1 : α < 1 := by rw [div_lt_one hd_pos, hb_cast]; linarith
  have h1_sub_α : 1 - α = 1 / (d : ℝ) := by
    dsimp only [α]; rw [hb_cast]; field_simp [hd_pos.ne']; ring
  have hq_le : q ≤ α ^ b * (1 - α) := by
    have hEq : α ^ b * (1 - α) = 1 - pShearerRegularTree d := by
      rw [one_sub_pShearerRegularTree, h1_sub_α]
      dsimp only [α]; rw [div_pow, hb_cast, mul_one_div, div_div, ← pow_succ, hd_eq]
    rw [hEq]; dsimp only [q]; linarith
  have hα_lt_p : α < p := by
    have hq_lt : q < 1 - α := hq_le.trans_lt (by
      simpa using mul_lt_mul_of_pos_right (pow_lt_one₀ hα_pos.le hα_lt1 (by omega))
        (sub_pos.mpr hα_lt1))
    dsimp only [q] at hq_lt; linarith
  have hq_div_b : q * α⁻¹ ^ b ≤ 1 - α := by
    rw [inv_pow, mul_inv_le_iff₀ (pow_pos hα_pos b)]; simpa [mul_comm] using hq_le
  have hq_div_d : q * α⁻¹ ^ d ≤ 1 := by
    rw [← hd_eq, pow_succ, ← mul_assoc]
    have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
    calc q * α⁻¹ ^ b * α⁻¹ ≤ (1 - α) * α⁻¹ :=
          mul_le_mul_of_nonneg_right hq_div_b (inv_nonneg.mpr hα_pos.le)
      _ = 1 / (b : ℝ) := by rw [h1_sub_α]; dsimp only [α]; field_simp [hd_pos.ne', hb_posR.ne']
      _ ≤ 1 := (div_le_one hb_posR).mpr (by exact_mod_cast (by omega : 1 ≤ b))
  let r : U := hH.connected.nonempty.some
  let S : U → Finset U := fun u ↦ Finset.univ.filter (fun v ↦ v ∈ hH.sector r u)
  have hmem_S : ∀ u v, v ∈ S u ↔ v ∈ hH.sector r u := fun u v ↦ by simp [S]
  have hrec := fun u ↦ shearerFunction_sector_recurrence hH r u (S u) S
    ((hmem_S u u).mpr (hH.isAncestor_refl r u)) (fun c _ w hw ↦ (hmem_S c w).mp hw) (fun v ↦ by
      simp only [Finset.mem_erase, hmem_S, IsTree.mem_childrenFinset_iff]
      exact ⟨fun ⟨hne, hv⟩ ↦ by
          obtain ⟨c, hc, _⟩ := hH.mem_sector_ne_iff_existsUnique_child.mp ⟨hv, hne⟩; exact ⟨c, hc⟩,
        fun ⟨c, huc, hvc⟩ ↦ let h := (mem_sector_of_child_sector hH huc hvc).1; ⟨h.2, h.1⟩⟩) p
  have hind : ∀ n : ℕ, ∀ u : U, u ≠ r → (S u).card ≤ n →
      0 < shearerFunction H ((S u).erase u) p ∧
        α * shearerFunction H ((S u).erase u) p < shearerFunction H (S u) p := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hur hcard; obtain ⟨hE, hF, hI⟩ := hrec u
      by_cases hch : (hH.childrenFinset r u).Nonempty
      · have hdeg_u : (hH.childrenFinset r u).card ≤ b := by
          have := card_childrenFinset_of_ne_root hH hur; have := hdeg u; omega
        obtain ⟨hE_pos, hstep⟩ := tree_ratio_step (hH.childrenFinset r u)
          (f := fun c ↦ shearerFunction H (S c) p)
          (g := fun c ↦ shearerFunction H ((S c).erase c) p) hα_pos hα_lt1 hq_pos hch hdeg_u
          (fun c hc ↦ by
            have huc := hH.mem_childrenFinset_iff.mp hc
            have hsub : S c ⊂ S u := Finset.ssubset_iff_subset_ne.mpr
              ⟨fun w hw ↦ (hmem_S u w).mpr (hH.isAncestor_trans huc.isAncestor
                ((hmem_S c w).mp hw)), fun heq ↦ hH.notMem_sector_of_isChild huc
                ((hmem_S c u).mp (heq ▸ (hmem_S u u).mpr (hH.isAncestor_refl r u)))⟩
            exact ih (S c).card (lt_of_lt_of_le (Finset.card_lt_card hsub) hcard) c huc.ne_root
              le_rfl)
        rw [← hE] at hE_pos hstep; rw [← hF] at hstep
        have hle := mul_le_mul_of_nonneg_right hq_div_b hE_pos.le
        exact ⟨hE_pos, by dsimp only [q] at hstep; linarith⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hch
        rw [hch, Finset.prod_empty] at hE hF; rw [hE, hF] at hI
        exact ⟨hE ▸ zero_lt_one, by rw [hE, hI]; linarith⟩
  obtain ⟨hEr, hFr, hIr⟩ := hrec r
  rw [show (Finset.univ : Finset U) = S r by ext v; simp [S]]
  by_cases hch : (hH.childrenFinset r r).Nonempty
  · have hdeg_r : (hH.childrenFinset r r).card ≤ d := card_childrenFinset_root hH r ▸ hdeg r
    obtain ⟨hEr_pos, hstep⟩ := tree_ratio_step (hH.childrenFinset r r) (k := d)
      (f := fun c ↦ shearerFunction H (S c) p) (g := fun c ↦ shearerFunction H ((S c).erase c) p)
      hα_pos hα_lt1 hq_pos hch hdeg_r
      (fun c hc ↦ hind (S c).card c (hH.mem_childrenFinset_iff.mp hc).ne_root le_rfl)
    rw [← hEr] at hEr_pos hstep; rw [← hFr] at hstep
    have hle := mul_le_mul_of_nonneg_right hq_div_d hEr_pos.le
    dsimp only [q] at hstep; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hch
    rw [hch, Finset.prod_empty] at hEr hFr; rw [hEr, hFr] at hIr; linarith

/-- Strict positivity of `shearerFunction` on every finite vertex subset of an acyclic locally
finite graph of maximum degree at most $d \ge 2$ for every $p \in [p_{\mathrm{Sh}}(\mathbb{T}^d),
1]$. -/
theorem shearerFunction_pos_of_isAcyclic {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hacyc : G.IsAcyclic) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) {p : ℝ}
    (hp : pShearerRegularTree d ≤ p) (hp1 : p ≤ 1) (W : Finset V) :
    0 < shearerFunction G W p := by
  classical
  have hmain : ∀ n : ℕ, ∀ W : Finset V, W.card ≤ n → 0 < shearerFunction G W p := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W hWcard
      by_cases hne : W.Nonempty
      · obtain ⟨o, ho⟩ := hne
        let C : Finset V :=
          W.filter (fun v ↦ ∃ hv : v ∈ W, (G.induce (W : Set V)).Reachable ⟨o, ho⟩ ⟨v, hv⟩)
        have hC_iff : ∀ v, v ∈ C ↔
            ∃ hv : v ∈ W, (G.induce (W : Set V)).Reachable ⟨o, ho⟩ ⟨v, hv⟩ := fun v ↦ by
          simp only [C, Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩
        have hoC : o ∈ C := (hC_iff o).mpr ⟨ho, Reachable.refl _⟩
        have hCD_noadj : ∀ a ∈ C, ∀ b ∈ W \ C, ¬ G.Adj a b := fun a ha b hb hadj ↦ by
          obtain ⟨haW, ha_reach⟩ := (hC_iff a).mp ha
          exact (Finset.mem_sdiff.mp hb).2 ((hC_iff b).mpr ⟨(Finset.mem_sdiff.mp hb).1,
            ha_reach.trans (Adj.reachable (show (G.induce (W : Set V)).Adj ⟨a, haW⟩
              ⟨b, (Finset.mem_sdiff.mp hb).1⟩ from hadj))⟩)
        rw [← Finset.union_sdiff_of_subset (Finset.filter_subset _ _ : C ⊆ W),
          shearerFunction_disjoint_union G Finset.disjoint_sdiff hCD_noadj p]
        refine mul_pos ?_ (ih (W \ C).card (lt_of_lt_of_le (Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,
            fun hEq ↦ (Finset.mem_sdiff.mp (hEq ▸ ho)).2 hoC⟩)) hWcard) (W \ C) le_rfl)
        have : Nonempty (C : Set V) := ⟨⟨o, hoC⟩⟩
        have hreach_o : ∀ x : (C : Set V), (G.induce (C : Set V)).Reachable ⟨o, hoC⟩ x := fun x ↦ by
          obtain ⟨_, ⟨w⟩⟩ := (hC_iff x.1).mp x.2
          exact reachable_induce_of_walk
            (w.map (⟨Subtype.val, fun h ↦ h⟩ : G.induce (W : Set V) →g G)) fun y hy ↦ by
              rw [Walk.support_map, List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
              exact (hC_iff z.1).mpr ⟨z.2, ⟨w.takeUntil z hz⟩⟩
        rw [show shearerFunction G C p = shearerFunction (G.induce (C : Set V)) Finset.univ p by
          rw [shearerFunction_induce]; congr 1; ext v; simp]
        exact shearerFunction_pos_of_isTree_finite
          ⟨⟨fun u v ↦ (hreach_o u).symm.trans (hreach_o v)⟩, isAcyclic_induce hacyc (C : Set V)⟩
          hd (fun u ↦ (degree_induce_le (C : Set V) u).trans (hdeg u.1)) hp hp1
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, shearerFunction_empty]; exact zero_lt_one
  exact hmain W.card W le_rfl

/-- **Shearer upper bound for acyclic graphs**: any acyclic locally finite graph of maximum degree
at most $d \ge 2$ satisfies $p_{\mathrm{Sh}}(G) \le 1 - (d - 1)^{d - 1} / d^d$. -/
theorem shearerThreshold_le_pShearerRegularTree_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hacyc : G.IsAcyclic) {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d) :
    shearerThreshold G ≤ pShearerRegularTree d := by
  rw [shearerThreshold_eq_shearerFinThreshold, shearerFinThreshold_def]
  refine Real.sSup_le (fun p ⟨hpIcc, W, hWle⟩ ↦ ?_) (pShearerRegularTree_pos hd).le
  by_contra hgt; push Not at hgt
  linarith [shearerFunction_pos_of_isAcyclic hacyc hd hdeg hgt.le hpIcc.2 W]

/-- Strict finite Shearer upper bound: every finite acyclic graph of maximum degree at most
$d \ge 2$ has `shearerFinThreshold G < pShearerRegularTree d`. -/
theorem shearerFinThreshold_lt_pShearerRegularTree_of_isAcyclic {V : Type*} [Finite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hacyc : G.IsAcyclic) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v, G.degree v ≤ d) : shearerFinThreshold G < pShearerRegularTree d := by
  have : Fintype V := Fintype.ofFinite V
  have hle : shearerFinThreshold G ≤ pShearerRegularTree d :=
    shearerThreshold_eq_shearerFinThreshold G ▸
      shearerThreshold_le_pShearerRegularTree_of_isAcyclic hacyc hd hdeg
  by_cases hne : Nonempty V
  · refine lt_of_le_of_ne hle fun heq ↦ by
      have hzero := heq ▸ shearerFunction_univ_shearerFinThreshold_eq_zero G
      linarith [shearerFunction_pos_of_isAcyclic hacyc hd hdeg le_rfl
        (pShearerRegularTree_lt_one hd).le Finset.univ]
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    rw [shearerFinThreshold_eq_sSup_univ,
      show {p ∈ Set.Icc (0 : ℝ) 1 | shearerFunction G Finset.univ p ≤ 0} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hW⟩ ↦ by
          rw [Finset.eq_empty_of_isEmpty Finset.univ, shearerFunction_empty] at hW; linarith,
      Real.sSup_empty]
    exact pShearerRegularTree_pos hd

end AcyclicUpperBound

/-! ### Lower bound on $d$-regular trees -/

section RegularTreeLowerBound

private noncomputable def truncSector {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (o u : V) (n : ℕ) : Finset V := by
  classical exact (hG.ballFinset o (G.dist o u + n)).filter (fun v ↦ v ∈ hG.sector o u)

private lemma mem_truncSector_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) {o u v : V} {n : ℕ} :
    v ∈ truncSector hG o u n ↔ G.dist o v ≤ G.dist o u + n ∧ v ∈ hG.sector o u := by
  classical simp [truncSector, IsTree.mem_ballFinset_iff, vertexLength_def]

private def treePair (b : ℕ) (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (p, 1)
  | n + 1 => let prev := treePair b p n; (prev.1 ^ b - (1 - p) * prev.2 ^ b, prev.1 ^ b)

private lemma shearerFunction_truncSector_eq_treePair {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (o : V) (p : ℝ) :
    ∀ n : ℕ, ∀ u : V, u ≠ o →
      shearerFunction G (truncSector hG o u n) p = (treePair (d - 1) p n).1 ∧
        shearerFunction G ((truncSector hG o u n).erase u) p = (treePair (d - 1) p n).2 := by
  classical
  intro n; induction n with
  | zero =>
    intro u _
    have h0 : truncSector hG o u 0 = {u} := by
      ext v; simp only [mem_truncSector_iff, add_zero, Finset.mem_singleton]
      exact ⟨fun ⟨hle, hanc⟩ ↦ by
          have hadd := hG.isAncestor_iff_dist_add_dist_eq.mp hanc
          exact (hG.connected.dist_eq_zero_iff.mp (by omega : G.dist u v = 0)).symm,
        by rintro rfl; exact ⟨le_rfl, hG.isAncestor_refl o v⟩⟩
    rw [h0, Finset.erase_singleton]; simp [treePair]
  | succ n ih =>
    intro u huo
    have hcard_ch : (hG.childrenFinset o u).card = d - 1 := by
      have h1 := card_childrenFinset_of_ne_root hG huo; have h2 := hreg u; omega
    obtain ⟨hE, hF, hI⟩ := shearerFunction_sector_recurrence hG o u (truncSector hG o u (n + 1))
      (fun c ↦ truncSector hG o c n)
      ((mem_truncSector_iff hG).mpr ⟨Nat.le_add_right _ _, hG.isAncestor_refl o u⟩)
      (fun c _ w hw ↦ ((mem_truncSector_iff hG).mp hw).2) (fun v ↦ by
        simp only [Finset.mem_erase, mem_truncSector_iff, IsTree.mem_childrenFinset_iff]
        refine ⟨fun ⟨hne, hle, hv⟩ ↦ ?_, fun ⟨c, huc, hle, hvc⟩ ↦ ?_⟩
        · obtain ⟨c, ⟨huc, hvc⟩, _⟩ := hG.mem_sector_ne_iff_existsUnique_child.mp ⟨hv, hne⟩
          have hdc := (hG.isChild_iff_adj_and_dist_eq.mp huc).2; exact ⟨c, huc, by omega, hvc⟩
        · have hdc := (hG.isChild_iff_adj_and_dist_eq.mp huc).2
          have hvu := (mem_sector_of_child_sector hG huc hvc).1; exact ⟨hvu.2, by omega, hvu.1⟩) p
    rw [Finset.prod_congr rfl fun c hc ↦ (ih c (hG.mem_childrenFinset_iff.mp hc).ne_root).1,
      Finset.prod_const, hcard_ch] at hE
    rw [Finset.prod_congr rfl fun c hc ↦ (ih c (hG.mem_childrenFinset_iff.mp hc).ne_root).2,
      Finset.prod_const, hcard_ch] at hF
    rw [hE, hF] at hI; exact ⟨hI, hE⟩

private lemma pow_mul_one_sub_le {b : ℕ} (hb : 1 ≤ b) {L : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) :
    L ^ b * (1 - L) ≤ (b : ℝ) ^ b / ((b : ℝ) + 1) ^ (b + 1) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  let u : ℝ := ((b : ℝ) + 1) * L / (b : ℝ) - 1
  have hu1 : 1 + u = ((b : ℝ) + 1) * L / (b : ℝ) := by dsimp only [u]; ring
  have hu2 : 1 - (b : ℝ) * u = ((b : ℝ) + 1) * (1 - L) := by
    dsimp only [u]; field_simp [hb_pos.ne']; ring
  have hprod : (1 + u) ^ b * (1 - (b : ℝ) * u) ≤ 1 := by
    have hexp1 : (1 + u) ^ b ≤ Real.exp ((b : ℝ) * u) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by rw [hu1]; positivity) (by linarith [Real.add_one_le_exp u]) b
    calc (1 + u) ^ b * (1 - (b : ℝ) * u)
        ≤ Real.exp ((b : ℝ) * u) * Real.exp (-((b : ℝ) * u)) :=
          mul_le_mul hexp1 (by linarith [Real.add_one_le_exp (-((b : ℝ) * u))])
            (by rw [hu2]; exact mul_nonneg hb1_pos.le (sub_nonneg.mpr hL1)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hu1, hu2] at hprod
  rw [show L ^ b * (1 - L) = ((((b : ℝ) + 1) * L / (b : ℝ)) ^ b * (((b : ℝ) + 1) * (1 - L))) *
      ((b : ℝ) ^ b / ((b : ℝ) + 1) ^ (b + 1)) by
    rw [div_pow, mul_pow, pow_succ]; field_simp [hb_pos.ne', hb1_pos.ne']]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod
    (by positivity : 0 ≤ (b : ℝ) ^ b / ((b : ℝ) + 1) ^ (b + 1))

private lemma one_sub_pow_div_le_of_treePair_pos {b : ℕ} (hb : 1 ≤ b) {p : ℝ} (hp1 : p < 1)
    (hpos : ∀ n : ℕ, 0 < (treePair b p n).1 ∧ 0 < (treePair b p n).2) :
    1 - (b : ℝ) ^ b / ((b : ℝ) + 1) ^ (b + 1) ≤ p := by
  let r : ℕ → ℝ := fun n ↦ (treePair b p n).1 / (treePair b p n).2
  have hr_pos : ∀ n, 0 < r n := fun n ↦ div_pos (hpos n).1 (hpos n).2
  have hr_zero : r 0 = p := by simp [r, treePair]
  have hr_succ : ∀ n, r (n + 1) = 1 - (1 - p) / (r n) ^ b := fun n ↦ by
    dsimp only [r, treePair]; rw [div_pow]; field_simp [(hpos n).1.ne', (hpos n).2.ne']
  have hr_step : ∀ n, r (n + 1) ≤ r n := fun n ↦ by
    induction n with
    | zero =>
      rw [hr_succ 0, hr_zero]
      have hp_pos : 0 < p := hr_zero ▸ hr_pos 0
      have hdiv : 1 - p ≤ (1 - p) / p ^ b := (le_div_iff₀ (pow_pos hp_pos b)).mpr
        (mul_le_of_le_one_right (sub_nonneg.mpr hp1.le) (pow_le_one₀ hp_pos.le hp1.le))
      linarith
    | succ n ih =>
      have h1 := hr_succ (n + 1); have h2 := hr_succ n
      have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr hp1.le) (pow_pos (hr_pos _) b)
        (pow_le_pow_left₀ (hr_pos _).le ih b)
      linarith
  have hr_bdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hr_pos n).le⟩
  let L : ℝ := ⨅ n, r n
  have hlim : Filter.Tendsto r Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le hr_step) hr_bdd
  have hL0 : 0 ≤ L := le_ciInf fun n ↦ (hr_pos n).le
  have hL1 : L ≤ 1 := (ciInf_le hr_bdd 0).trans (hr_zero.le.trans hp1.le)
  have hq_le_Lb : 1 - p ≤ L ^ b := ge_of_tendsto (hlim.pow b)
    (Filter.Eventually.of_forall fun n ↦ by
      have hpos1 := hr_pos (n + 1)
      rw [hr_succ n, sub_pos, div_lt_one (pow_pos (hr_pos n) b)] at hpos1; exact hpos1.le)
  have hL_pos : 0 < L := by
    by_contra hle; rw [le_antisymm (not_lt.mp hle) hL0, zero_pow (by omega)] at hq_le_Lb; linarith
  have hrhs : Filter.Tendsto (fun n ↦ 1 - (1 - p) / (r n) ^ b) Filter.atTop
      (nhds (1 - (1 - p) / L ^ b)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div (hlim.pow b) (pow_pos hL_pos b).ne')
  have hfix : L = 1 - (1 - p) / L ^ b :=
    tendsto_nhds_unique (hlim.comp (Filter.tendsto_add_atTop_nat 1))
      (by simpa only [Function.comp_def, ← hr_succ] using hrhs)
  have hq_eq : 1 - p = L ^ b * (1 - L) :=
    ((div_eq_iff (pow_pos hL_pos b).ne').mp (by linarith)).trans (mul_comm _ _)
  linarith [pow_mul_one_sub_le hb hL0 hL1]

/-- **Shearer lower bound for $d$-regular trees**: every $d$-regular tree ($d \ge 2$) satisfies
$1 - (d - 1)^{d - 1} / d^d \le p_{\mathrm{Sh}}(G)$. -/
theorem pShearerRegularTree_le_shearerThreshold_of_isTree_isRegularOfDegree {V : Type*}
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hreg : G.IsRegularOfDegree d) : pShearerRegularTree d ≤ shearerThreshold G := by
  classical
  by_contra hlt; push Not at hlt
  let p : ℝ := (shearerThreshold G + pShearerRegularTree d) / 2
  have hsh_lt : shearerThreshold G < p := by dsimp only [p]; linarith
  have hp_lt_d : p < pShearerRegularTree d := by dsimp only [p]; linarith
  have hp_lt_one : p < 1 := hp_lt_d.trans (pShearerRegularTree_lt_one hd)
  let o : V := hG.connected.nonempty.some
  obtain ⟨u₀, hu₀⟩ : (G.neighborFinset o).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hreg o]; omega
  have hbound := one_sub_pow_div_le_of_treePair_pos (b := d - 1) (by omega) hp_lt_one fun n ↦ by
    obtain ⟨h1, h2⟩ := shearerFunction_truncSector_eq_treePair hG hreg o p n u₀
      ((mem_neighborFinset ..).mp hu₀).ne.symm
    rw [← h1, ← h2]
    exact ⟨shearerFunction_pos_of_shearerThreshold_lt G hsh_lt hp_lt_one.le _,
      shearerFunction_pos_of_shearerThreshold_lt G hsh_lt hp_lt_one.le _⟩
  rw [show 1 - ((d - 1 : ℕ) : ℝ) ^ (d - 1) / (((d - 1 : ℕ) : ℝ) + 1) ^ ((d - 1) + 1) =
      pShearerRegularTree d by rw [pShearerRegularTree_def, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one, sub_add_cancel, Nat.sub_add_cancel (by omega : 1 ≤ d)]] at hbound
  linarith

end RegularTreeLowerBound

/-! ### Shearer's Theorem on regular trees, finite-tree approximation, and witnesses -/

section RegularTreeTheorem

/-- **Shearer's Theorem (1985)** for arbitrary $d$-regular trees ($d \ge 2$):
$p_{\mathrm{Sh}}(G) = 1 - (d - 1)^{d - 1} / d^d$. -/
theorem shearerThreshold_of_isTree_isRegularOfDegree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsTree) {d : ℕ} (hd : 2 ≤ d) (hreg : G.IsRegularOfDegree d) :
    shearerThreshold G = pShearerRegularTree d :=
  le_antisymm
    (shearerThreshold_le_pShearerRegularTree_of_isAcyclic hG.isAcyclic hd fun v ↦ (hreg v).le)
    (pShearerRegularTree_le_shearerThreshold_of_isTree_isRegularOfDegree hG hd hreg)

/-- **Shearer's Theorem (1985)** on `SimpleGraph.regularTreeGraph d` for every $d \ge 2$. -/
theorem shearerThreshold_regularTreeGraph {d : ℕ} (hd : 2 ≤ d) :
    shearerThreshold (SimpleGraph.regularTreeGraph d) = pShearerRegularTree d :=
  shearerThreshold_of_isTree_isRegularOfDegree (isTree_regularTreeGraph d) hd
    (isRegularOfDegree_regularTreeGraph d)

private lemma isTree_induce_ballFinset {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (N : ℕ) : (G.induce (hG.ballFinset o N : Set V)).IsTree := by
  have ho : o ∈ hG.ballFinset o N := by simp [IsTree.mem_ballFinset_iff]
  have : Nonempty (hG.ballFinset o N : Set V) := ⟨⟨o, ho⟩⟩
  have hreach_o : ∀ x : (hG.ballFinset o N : Set V),
      (G.induce (hG.ballFinset o N : Set V)).Reachable ⟨o, ho⟩ x := fun x ↦ by
    have hxN : G.dist o x.1 ≤ N := by simpa [IsTree.mem_ballFinset_iff, vertexLength_def] using x.2
    exact reachable_induce_of_walk (hG.uniquePath o x.1) fun y hy ↦ by
      have hdist := hG.isAncestor_iff_dist_add_dist_eq.mp hy
      rw [Finset.mem_coe, IsTree.mem_ballFinset_iff, vertexLength_def]; omega
  exact ⟨⟨fun u v ↦ (hreach_o u).symm.trans (hreach_o v)⟩, isAcyclic_induce hG.isAcyclic _⟩

/-- For every $p < 1$, there exist $d \ge 2$ and a finite nonempty vertex set $W$ in
`SimpleGraph.regularTreeGraph d` inducing a finite tree whose critical Shearer threshold lies
strictly between $p$ and $p_{\mathrm{Sh}}(\mathbb{T}^d) < 1$. -/
theorem exists_finite_tree_shearerFinThreshold_between {p : ℝ} (hp : p < 1) :
    ∃ (d : ℕ) (_ : 2 ≤ d) (W : Finset (SimpleGraph.RegularTreeVertex d)),
      W.Nonempty ∧
      ((SimpleGraph.regularTreeGraph d).induce (W : Set _)).IsTree ∧
      p < shearerFinThreshold ((SimpleGraph.regularTreeGraph d).induce (W : Set _)) ∧
      shearerFinThreshold ((SimpleGraph.regularTreeGraph d).induce (W : Set _)) <
        pShearerRegularTree d := by
  classical
  obtain ⟨d, hpd, hd⟩ := ((tendsto_pShearerRegularTree_one.eventually (Ioi_mem_nhds hp)).and
    (Filter.eventually_ge_atTop 2)).exists
  rw [← shearerThreshold_regularTreeGraph hd] at hpd
  obtain ⟨W₀, hW₀⟩ := exists_finset_shearerThreshold_lt hpd
  let G := SimpleGraph.regularTreeGraph d; let hG := isTree_regularTreeGraph d
  let o := SimpleGraph.regularTreeRoot d
  let W : Finset (SimpleGraph.RegularTreeVertex d) :=
    hG.ballFinset o (W₀.sup (fun v ↦ G.vertexLength o v))
  have hoW : o ∈ W := by simp [W, IsTree.mem_ballFinset_iff]
  have hW₀W : W₀ ⊆ W := fun v hv ↦ by
    rw [IsTree.mem_ballFinset_iff]; exact Finset.le_sup (f := fun v ↦ G.vertexLength o v) hv
  let emb : G.induce (W₀ : Set _) ↪g G.induce (W : Set _) :=
    ⟨⟨fun x ↦ ⟨x.1, hW₀W x.2⟩, fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
  have hW_tree : (G.induce (W : Set _)).IsTree := isTree_induce_ballFinset hG o _
  exact ⟨d, hd, W, ⟨o, hoW⟩, hW_tree, hW₀.trans_le (shearerFinThreshold_mono_embedding emb),
    shearerFinThreshold_lt_pShearerRegularTree_of_isAcyclic hW_tree.isAcyclic hd fun u ↦
      (degree_induce_le (G := SimpleGraph.regularTreeGraph d) (W : Set _) u).trans
        (degree_regularTreeGraph d u.1).le⟩

/-! ### Concrete exact threshold witnesses -/

/-- The critical Shearer threshold of `SimpleGraph.regularTreeGraph 0` (isolated vertex) is $0$. -/
theorem shearerThreshold_regularTreeGraph_zero :
    shearerThreshold (SimpleGraph.regularTreeGraph 0) = 0 := shearerThreshold_bot

/-- The critical Shearer threshold of `SimpleGraph.regularTreeGraph 1` (single edge $K_2$) is
$1 / 2$. -/
theorem shearerThreshold_regularTreeGraph_one :
    shearerThreshold (SimpleGraph.regularTreeGraph 1) = 1 / 2 := by
  have hnil : ∀ l : List (Fin 0), l = [] := fun l ↦ by
    cases l with | nil => rfl | cons c _ => exact Fin.elim0 c
  let e : SimpleGraph.regularTreeGraph 1 ≃g SimpleGraph.pathGraph 2 :=
    { toFun := fun v ↦ match v with | .base => (0 : Fin 2) | .branch _ _ => (1 : Fin 2)
      invFun := fun i ↦ if i.val = 0 then .base else .branch ⟨0, by omega⟩ []
      left_inv := fun v ↦ by cases v with
        | base => rfl
        | branch j l => rw [Fin.ext (Nat.lt_one_iff.mp j.isLt) (b := ⟨0, by omega⟩), hnil l]; rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl
      map_rel_iff' := fun {u v} ↦ by cases u with
        | base => cases v with
          | base => simp
          | branch _ l => rw [hnil l]; simp [regularTreeBranchGraph_adj, pathGraph_adj]
        | branch _ l₁ => rw [hnil l₁]; cases v with
          | base => simp [regularTreeBranchGraph_adj, pathGraph_adj]
          | branch _ l₂ => rw [hnil l₂]; simp [regularTreeBranchGraph_adj] }
  rw [le_antisymm (shearerThreshold_mono_embedding e.toEmbedding)
      (shearerThreshold_mono_embedding e.symm.toEmbedding),
    shearerThreshold_eq_shearerFinThreshold, shearerFinThreshold_pathGraph_two]

/-- The critical Shearer threshold of `SimpleGraph.regularTreeGraph 2` equals $3 / 4$. -/
theorem shearerThreshold_regularTreeGraph_two :
    shearerThreshold (SimpleGraph.regularTreeGraph 2) = 3 / 4 :=
  (shearerThreshold_regularTreeGraph (by norm_num)).trans pShearerRegularTree_two

/-- The critical Shearer threshold of `SimpleGraph.regularTreeGraph 3` equals $23 / 27$. -/
theorem shearerThreshold_regularTreeGraph_three :
    shearerThreshold (SimpleGraph.regularTreeGraph 3) = 23 / 27 :=
  (shearerThreshold_regularTreeGraph (by norm_num)).trans pShearerRegularTree_three

/-- The critical Shearer threshold of `SimpleGraph.intLineGraph` equals $3 / 4$. -/
theorem shearerThreshold_intLineGraph :
    shearerThreshold SimpleGraph.intLineGraph = 3 / 4 :=
  (le_antisymm (shearerThreshold_mono_embedding regularTreeTwoIsoIntLine.symm.toEmbedding)
      (shearerThreshold_mono_embedding regularTreeTwoIsoIntLine.toEmbedding)).trans
    shearerThreshold_regularTreeGraph_two

end RegularTreeTheorem

end ProbabilityTheory
