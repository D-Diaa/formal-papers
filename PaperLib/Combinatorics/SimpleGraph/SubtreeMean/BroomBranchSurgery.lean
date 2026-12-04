module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.BroomPerturbation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Broom Branch Attachment and Leaf-Detachment Surgery

This module evaluates the exact rooted subtree counts, total orders, and structural properties
resulting from attaching one broom sub-branch at the star center of another or detaching a
terminal leaf from a broom sub-branch at a branching vertex.

## Main declarations

- `SimpleGraph.IsTree.reattach_branch_attach_broom`
- `SimpleGraph.IsTree.broomBranch_detach_to_branch`
- `SimpleGraph.IsTree.broomBranch_detach_to_root`
- `SimpleGraph.IsTree.broomBranch_detach_singleton_to_branch`
-/

@[expose] public section

namespace SimpleGraph

section BroomBranchSurgery

private noncomputable def branchContrib {W : Type*} (G : SimpleGraph W) (r : W) : ℝ :=
  (G.rootedSubtreeTotalOrder r : ℝ) / (1 + (G.rootedSubtreeCount r : ℝ))

private theorem singleton_branch_values {W : Type*} [Finite W] {G : SimpleGraph W}
    (hG : G.IsTree) {r₀ v₀ : W} (hsec : hG.sector r₀ v₀ = {v₀}) :
    (hG.branchGraph r₀ v₀).rootedSubtreeCount ⟨v₀, hG.self_mem_sector r₀ v₀⟩ = 1 ∧
    (hG.branchGraph r₀ v₀).rootedSubtreeTotalOrder ⟨v₀, hG.self_mem_sector r₀ v₀⟩ = 1 := by
  let B := hG.branchGraph r₀ v₀; let hB := hG.isTree_branchGraph r₀ v₀
  let rv : hG.sector r₀ v₀ := ⟨v₀, hG.self_mem_sector r₀ v₀⟩
  have hsub : Subsingleton (hG.sector r₀ v₀) := by rw [hsec]; infer_instance
  have hC0 : (Set.toFinite (hB.children rv rv)).toFinset = ∅ := by
    ext b; simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset]
    exact fun hb ↦ hb.ne_root (Subsingleton.elim b _)
  have hcnt : B.rootedSubtreeCount rv = 1 := by
    rw [hB.rootedSubtreeCount_eq_prod_children rv, hC0, Finset.prod_empty]
  refine ⟨hcnt, ?_⟩
  have hE := hB.localMeanSubtreeExcess_eq_sum_children rv
  rw [hC0, Finset.sum_empty, localMeanSubtreeExcess_def, localMeanSubtreeOrder_def, hcnt] at hE
  have htotR : (B.rootedSubtreeTotalOrder rv : ℝ) = 1 := by norm_num at hE; linarith
  exact_mod_cast htotR

private theorem sector_singleton_of_no_child {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    {r₀ v₀ : W} (hv₀ : v₀ ≠ r₀) (hno : ∀ z : W, z ≠ r₀ → hG.treeParent r₀ z ≠ v₀) :
    hG.sector r₀ v₀ = {v₀} := by
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hG.self_mem_sector r₀ v₀⟩
  revert hz; induction hn : G.dist r₀ z generalizing z with
  | zero =>
    intro hz; have hzr : z = r₀ := (hG.connected.dist_eq_zero_iff.mp hn).symm
    exact (hv₀ (hG.isAncestor_root_iff.mp (hzr ▸ hz))).elim
  | succ d ih =>
    intro hz; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hz with rfl | hp
    · rfl
    · have hp_eq := ih (hG.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
      exact (hno z hzr hp_eq).elim

private theorem iso_branchGraph_treeParent_val {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    {r₀ c : W} {a b : ℕ} (e : broomGraph a b ≃g hG.branchGraph r₀ c)
    (he0 : e ⟨0, by omega⟩ = ⟨c, hG.self_mem_sector r₀ c⟩)
    (i : Fin (a + 1 + b)) (hi0 : i.1 ≠ 0) :
    hG.treeParent r₀ (e i).1 = (e ⟨min (i.1 - 1) a, by omega⟩).1 := by
  let hBc := hG.isTree_branchGraph r₀ c
  have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi0 (congrArg Fin.val h)
  have hch_B : (isTree_broomGraph a b).IsChild ⟨0, by omega⟩ ⟨min (i.1 - 1) a, by omega⟩ i := by
    have h := (isTree_broomGraph a b).isChild_treeParent hi_ne
    have hp : (isTree_broomGraph a b).treeParent ⟨0, by omega⟩ i = ⟨min (i.1 - 1) a, by omega⟩ :=
      Fin.ext (broomGraph_treeParent_val a b i hi0)
    rwa [hp] at h
  have hch_G : hG.IsChild r₀ (e ⟨min (i.1 - 1) a, by omega⟩).1 (e i).1 := by
    rw [← IsTree.branchGraph_isChild_iff hG r₀ c]
    have hmap : hBc.IsChild (e ⟨0, by omega⟩) (e ⟨min (i.1 - 1) a, by omega⟩) (e i) := by
      refine ⟨e.map_rel_iff.mpr hch_B.adj, ?_⟩
      have hpath : ((isTree_broomGraph a b).uniquePath ⟨0, by omega⟩ i).map e.toHom =
          hBc.uniquePath (e ⟨0, by omega⟩) (e i) :=
        hBc.uniquePath_eq_of_isPath
          (Walk.IsPath.map (fun _ _ h ↦ e.injective h)
            ((isTree_broomGraph a b).uniquePath_isPath ⟨0, by omega⟩ i))
      rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map]
      exact ⟨_, hch_B.2, rfl⟩
    rwa [he0] at hmap
  exact hG.isAncestor_treeParent_of_isChild hch_G

private theorem broom_leaf_sector_singleton {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    {r₀ c : W} (hc : hG.IsChild r₀ r₀ c) (a b : ℕ)
    (f : broomGraph a b ≃g hG.branchGraph r₀ c)
    (hf0 : f ⟨0, by omega⟩ = ⟨c, hG.self_mem_sector r₀ c⟩) :
    hG.sector r₀ (f ⟨a + b, by omega⟩).1 = {(f ⟨a + b, by omega⟩).1} := by
  let v := (f ⟨a + b, by omega⟩).1
  rcases Nat.eq_zero_or_pos (a + b) with hab0 | hab1
  · have hv_eq : v = c := by
      have h0 : f ⟨a + b, by omega⟩ = f ⟨0, by omega⟩ := congrArg f (Fin.ext hab0)
      rw [hf0] at h0; exact Subtype.mk.inj h0
    dsimp [v] at hv_eq ⊢; rw [hv_eq]
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hG.self_mem_sector r₀ c⟩
    let j := f.symm ⟨z, hz⟩
    have h0 : f j = f ⟨0, by omega⟩ := congrArg f (Fin.ext (by omega))
    rw [f.apply_symm_apply, hf0] at h0; exact Subtype.mk.inj h0
  · have hv_ne : v ≠ r₀ := fun h ↦ by
      have hf := (f ⟨a + b, by omega⟩).2
      change hG.IsAncestor r₀ c v at hf
      rw [h] at hf
      exact hc.ne_root ((hG.isAncestor_root_iff (o := r₀)).mp hf)
    exact sector_singleton_of_no_child hG hv_ne fun z hzr hp ↦ by
      have hz_sec : z ∈ hG.sector r₀ c := by
        have hf := (f ⟨a + b, by omega⟩).2
        rw [← hp] at hf
        exact hG.isAncestor_trans hf (hG.treeParent_isAncestor hzr)
      let j := f.symm ⟨z, hz_sec⟩
      have hj_eq : (f j).1 = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hz_sec⟩)
      have hj0 : j.1 ≠ 0 := fun h0 ↦ by
        have hzc : z = c := hj_eq.symm.trans
          (congrArg Subtype.val ((congrArg f (Fin.ext h0)).trans hf0))
        rw [hzc, hG.isAncestor_treeParent_of_isChild hc] at hp; exact hv_ne hp.symm
      have hpj := iso_branchGraph_treeParent_val hG f hf0 j hj0
      rw [hj_eq, hp] at hpj
      have hmin := congrArg Fin.val
        (f.injective (Subtype.ext (show (f ⟨a + b, by omega⟩).1 = _ from hpj)))
      dsimp at hmin; omega

/-- Attaching a second broom branch `(a₂, b₂)` at the star center of a sibling broom branch
`(a₁, b₁)` produces rooted subtree count `broomAugCountVal` and total order `broomAugTotVal`. -/
theorem IsTree.reattach_branch_attach_broom {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ c₁ c₂ : W}
    (hc₁ : hG.IsChild r₀ r₀ c₁) (hc₂ : hG.IsChild r₀ r₀ c₂) (hc_ne : c₁ ≠ c₂)
    {a₁ b₁ a₂ b₂ : ℕ}
    (e₁ : broomGraph a₁ b₁ ≃g hG.branchGraph r₀ c₁)
    (he₁0 : e₁ ⟨0, by omega⟩ = ⟨c₁, hG.self_mem_sector r₀ c₁⟩)
    (e₂ : broomGraph a₂ b₂ ≃g hG.branchGraph r₀ c₂)
    (he₂0 : e₂ ⟨0, by omega⟩ = ⟨c₂, hG.self_mem_sector r₀ c₂⟩) :
    have hp₀ : ¬ hG.IsAncestor r₀ c₂ (e₁ ⟨a₁, by omega⟩).1 := fun ha ↦
      Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₂ hc₁ hc_ne.symm) ha
        (e₁ ⟨a₁, by omega⟩).2
    let hH := IsTree.isTree_reattachGraph hG hc₂.ne_root hp₀
    ((hH.branchGraph r₀ c₁).rootedSubtreeCount ⟨c₁, hH.self_mem_sector r₀ c₁⟩ : ℝ) =
      broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂) ∧
    ((hH.branchGraph r₀ c₁).rootedSubtreeTotalOrder ⟨c₁, hH.self_mem_sector r₀ c₁⟩ : ℝ) =
      broomAugTotVal a₁ b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) := by
  intro hp₀ hH
  let p₀ := (e₁ ⟨a₁, by omega⟩).1
  let H := IsTree.reattachGraph hG hc₂.ne_root hp₀
  have hp₀_sec : p₀ ∈ hG.sector r₀ c₁ := (e₁ ⟨a₁, by omega⟩).2
  have hdisj12 : Disjoint (hG.sector r₀ c₁) (hG.sector r₀ c₂) :=
    hG.disjoint_sector_of_isChild_ne hc₁ hc₂ hc_ne
  have hsub1 : ∀ y ∈ hG.sector r₀ c₁, y ∈ hH.sector r₀ c₁ := by
    intro y hy; revert hy; induction hn : G.dist r₀ y generalizing y with
    | zero =>
      intro h; have hyr : y = r₀ := (hG.connected.dist_eq_zero_iff.mp hn).symm
      exact (hc₁.ne_root (hG.isAncestor_root_iff.mp (hyr ▸ h))).elim
    | succ d ih =>
      intro h; have hyr : y ≠ r₀ := by rintro rfl; simp at hn
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp h with rfl | hp
      · exact hH.self_mem_sector r₀ c₁
      · have hp_H := ih (hG.treeParent r₀ y) (IsTree.dist_treeParent_eq hn hyr) hp
        have hyc₂ : y ≠ c₂ := fun h' ↦ Set.disjoint_left.mp hdisj12 (h' ▸ h)
          (hG.self_mem_sector r₀ c₂)
        have hp_eq : hH.treeParent r₀ y = hG.treeParent r₀ y := by
          rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ y hyr,
            IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hyc₂]
        exact hH.isAncestor_trans hp_H (hp_eq ▸ hH.treeParent_isAncestor hyr)
  have hc₂_H : c₂ ∈ hH.sector r₀ c₁ := by
    have hp_eq : hH.treeParent r₀ c₂ = p₀ := by
      rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ c₂ hc₂.ne_root,
        IsTree.reattachParent_self]
    exact hH.isAncestor_trans (hsub1 p₀ hp₀_sec) (hp_eq ▸ hH.treeParent_isAncestor hc₂.ne_root)
  have hsub2 : ∀ y ∈ hG.sector r₀ c₂, y ∈ hH.sector r₀ c₁ := fun y hy ↦ by
    have hy' : y ∈ hH.sector r₀ c₂ := by rw [IsTree.reattach_sector_v₀]; exact hy
    exact hH.isAncestor_trans hc₂_H hy'
  let B₁' := hH.branchGraph r₀ c₁; let hB₁' := hH.isTree_branchGraph r₀ c₁
  let rc₁ : hH.sector r₀ c₁ := ⟨c₁, hH.self_mem_sector r₀ c₁⟩
  let u : ∀ m : ℕ, m ≤ a₁ → hH.sector r₀ c₁ := fun m hm ↦
    ⟨(e₁ ⟨m, by omega⟩).1, hsub1 _ (e₁ ⟨m, by omega⟩).2⟩
  have hu_par : ∀ (m : ℕ) (hm : m ≤ a₁) (hm0 : m ≠ 0),
      hB₁'.treeParent rc₁ (u m hm) = u (m - 1) (by omega) := by
    intro m hm hm0
    have hne_c₁ : u m hm ≠ rc₁ := fun h ↦ by
      have h0 := congrArg Fin.val (e₁.injective (Subtype.ext
        ((Subtype.mk.inj h).trans (congrArg Subtype.val he₁0).symm)))
      dsimp at h0; omega
    apply Subtype.ext
    rw [branchGraph_treeParent_val hH r₀ c₁ (u m hm) (fun h ↦ hne_c₁ (Subtype.ext h))]
    have hur : (u m hm).1 ≠ r₀ := fun h ↦ hc₁.ne_root
      ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using (u m hm).2))
    have huc₂ : (u m hm).1 ≠ c₂ := fun h ↦
      Set.disjoint_left.mp hdisj12 (h ▸ (e₁ ⟨m, by omega⟩).2) (hG.self_mem_sector r₀ c₂)
    rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ (u m hm).1 hur,
      IsTree.reattachParent_of_ne hG r₀ c₂ p₀ huc₂,
      iso_branchGraph_treeParent_val hG e₁ he₁0 ⟨m, by omega⟩ hm0]
    exact congrArg Subtype.val (congrArg e₁ (Fin.ext (by dsimp; omega)))
  have hval : ∀ (k : ℕ) (hk : k ≤ a₁),
      ((hB₁'.branchGraph rc₁ (u (a₁ - k) (by omega))).rootedSubtreeCount
        ⟨u (a₁ - k) (by omega), hB₁'.self_mem_sector rc₁ _⟩ : ℝ) =
        broomAugCountVal k b₁ (broomCountVal a₂ b₂) ∧
      ((hB₁'.branchGraph rc₁ (u (a₁ - k) (by omega))).rootedSubtreeTotalOrder
        ⟨u (a₁ - k) (by omega), hB₁'.self_mem_sector rc₁ _⟩ : ℝ) =
        broomAugTotVal k b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) := by
    intro k; induction k with
    | zero =>
      intro _
      let p' : hH.sector r₀ c₁ := u (a₁ - 0) (by omega)
      have hp'_val : p'.1 = p₀ := congrArg Subtype.val (congrArg e₁ (Fin.ext (by simp)))
      let c₂' : hH.sector r₀ c₁ := ⟨c₂, hc₂_H⟩
      let lf : Fin b₁ → hH.sector r₀ c₁ := fun j ↦
        ⟨(e₁ ⟨a₁ + 1 + j.1, by omega⟩).1, hsub1 _ (e₁ ⟨a₁ + 1 + j.1, by omega⟩).2⟩
      have hch_p' : (Set.toFinite (hB₁'.children rc₁ p')).toFinset =
          insert c₂' (Finset.univ.image lf) := by
        ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, IsTree.mem_children_iff, IsTree.isChild_def,
          IsTree.branchGraph_adj, hp'_val]
        refine ⟨fun ⟨hadj, _⟩ ↦ ?_, ?_⟩
        · by_cases hxc₂ : x.1 = c₂
          · exact Or.inl (Subtype.ext hxc₂)
          · right
            have hx_r : x.1 ≠ r₀ := fun h ↦ hc₁.ne_root
              ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using x.2))
            have hxp : hH.treeParent r₀ x.1 = p₀ := by
              rcases (hH.adj_iff_isChild_or_isChild (o := r₀)).mp hadj with hpx | hxp
              · exact hH.isAncestor_treeParent_of_isChild hpx
              · have hp_par : hH.treeParent r₀ p₀ = x.1 :=
                  hH.isAncestor_treeParent_of_isChild hxp
                have hp_r : p₀ ≠ r₀ := fun h ↦ hc₁.ne_root
                  ((hG.isAncestor_root_iff (o := r₀)).mp (h ▸ hp₀_sec))
                have hpc₂ : p₀ ≠ c₂ := fun h ↦ Set.disjoint_left.mp hdisj12 (h ▸ hp₀_sec)
                  (hG.self_mem_sector r₀ c₂)
                rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ p₀ hp_r,
                  IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hpc₂] at hp_par
                have hxp_H : hH.IsAncestor r₀ p₀ x.1 := by
                  have hpath : ((hB₁'.uniquePath rc₁ x).map ⟨Subtype.val, fun h ↦ h⟩) =
                      hH.uniquePath c₁ x.1 :=
                    hH.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
                      (hB₁'.uniquePath_isPath rc₁ x))
                  rw [IsTree.isAncestor_def, ← hH.uniquePath_append_of_mem_support x.2,
                    Walk.mem_support_append_iff, ← hpath, Walk.support_map, List.mem_map]
                  exact Or.inr ⟨p', ‹hB₁'.IsAncestor rc₁ p' x›, hp'_val⟩
                exact absurd (hH.isAncestor_antisymm (o := r₀) hxp_H hxp.2)
                  (fun h ↦ H.loopless.irrefl p₀ (h ▸ hadj))
            rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ x.1 hx_r,
              IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hxc₂] at hxp
            have hx1 : x.1 ∈ hG.sector r₀ c₁ :=
              hG.isAncestor_trans hp₀_sec (hxp ▸ hG.treeParent_isAncestor hx_r)
            let j := e₁.symm ⟨x.1, hx1⟩
            have hj_eq : (e₁ j).1 = x.1 := congrArg Subtype.val (e₁.apply_symm_apply ⟨x.1, hx1⟩)
            have hj0 : j.1 ≠ 0 := fun h0 ↦ by
              have hxc1 : x.1 = c₁ := hj_eq.symm.trans
                (congrArg Subtype.val ((congrArg e₁ (Fin.ext h0)).trans he₁0))
              rw [hxc1, hG.isAncestor_treeParent_of_isChild hc₁] at hxp
              exact hc₁.ne_root ((hG.isAncestor_root_iff (o := r₀)).mp (hxp ▸ hp₀_sec))
            have hpj := iso_branchGraph_treeParent_val hG e₁ he₁0 j hj0
            rw [hj_eq, hxp, show p₀ = (e₁ ⟨a₁, by omega⟩).1 from rfl] at hpj
            have hmin := congrArg Fin.val (e₁.injective (Subtype.ext hpj))
            dsimp at hmin
            have hj_ge : a₁ + 1 ≤ j.1 := by omega
            refine ⟨⟨j.1 - (a₁ + 1), by omega⟩, Subtype.ext ?_⟩
            dsimp [lf]; rw [← hj_eq]
            exact congrArg Subtype.val (congrArg e₁ (Fin.ext (by dsimp; omega)))
        · rintro (rfl | ⟨j, rfl⟩)
          · have hadj : H.Adj c₂ p₀ := by
              rw [IsTree.reattach_adj_iff]; exact Or.inl ⟨hc₂.ne_root, by simp [p₀]⟩
            have hc₂_ne : c₂' ≠ rc₁ := fun h ↦ hc_ne (Subtype.mk.inj h).symm
            have hp_eq : hB₁'.treeParent rc₁ c₂' = p' := by
              apply Subtype.ext; change (hB₁'.treeParent rc₁ c₂').1 = p₀
              rw [branchGraph_treeParent_val hH r₀ c₁ c₂' (fun h ↦ hc₂_ne (Subtype.ext h)),
                IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ c₂ hc₂.ne_root,
                IsTree.reattachParent_self]
            exact ⟨hadj.symm, hp_eq ▸ hB₁'.treeParent_isAncestor hc₂_ne⟩
          · have hlj_ne : lf j ≠ rc₁ := fun h ↦ by
              have h0 := congrArg Fin.val (e₁.injective (Subtype.ext
                ((Subtype.mk.inj h).trans (congrArg Subtype.val he₁0).symm)))
              dsimp at h0; omega
            have hp_eq : hB₁'.treeParent rc₁ (lf j) = p' := by
              apply Subtype.ext; change (hB₁'.treeParent rc₁ (lf j)).1 = p₀
              rw [branchGraph_treeParent_val hH r₀ c₁ (lf j) (fun h ↦ hlj_ne (Subtype.ext h))]
              have hlr : (lf j).1 ≠ r₀ := fun h ↦ hc₁.ne_root
                ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using (lf j).2))
              have hlc₂ : (lf j).1 ≠ c₂ := fun h ↦ Set.disjoint_left.mp hdisj12
                (h ▸ (e₁ ⟨a₁ + 1 + j.1, by omega⟩).2) (hG.self_mem_sector r₀ c₂)
              rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ (lf j).1 hlr,
                IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hlc₂,
                iso_branchGraph_treeParent_val hG e₁ he₁0
                  ⟨a₁ + 1 + j.1, by omega⟩ (by dsimp; omega)]
              exact congrArg Subtype.val (congrArg e₁ (Fin.ext (by dsimp; omega)))
            have hadj_lf : H.Adj p₀ (lf j).1 := by
              have hadj' : B₁'.Adj (hB₁'.treeParent rc₁ (lf j)) (lf j) :=
                hB₁'.adj_treeParent hlj_ne
              rw [hp_eq] at hadj'
              change H.Adj p'.1 (lf j).1 at hadj'
              rwa [hp'_val] at hadj'
            exact ⟨hadj_lf, hp_eq ▸ hB₁'.treeParent_isAncestor hlj_ne⟩
      have hlf_inj : Function.Injective lf := fun j₁ j₂ h ↦ by
        have := congrArg Fin.val (e₁.injective (Subtype.ext (Subtype.mk.inj h)))
        dsimp at this; exact Fin.ext (by omega)
      have hc₂_not_lf : c₂' ∉ Finset.univ.image lf := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun j h ↦ Set.disjoint_left.mp hdisj12
          ((Subtype.mk.inj h) ▸ (e₁ ⟨a₁ + 1 + j.1, by omega⟩).2) (hG.self_mem_sector r₀ c₂)
      have hlf_vals : ∀ j : Fin b₁,
          (hB₁'.branchGraph rc₁ (lf j)).rootedSubtreeCount
            ⟨lf j, hB₁'.self_mem_sector rc₁ (lf j)⟩ = 1 ∧
          (hB₁'.branchGraph rc₁ (lf j)).rootedSubtreeTotalOrder
            ⟨lf j, hB₁'.self_mem_sector rc₁ (lf j)⟩ = 1 := by
        intro j
        have hlj_ne : lf j ≠ rc₁ := fun h ↦ by
          have h0 := congrArg Fin.val (e₁.injective (Subtype.ext
            ((Subtype.mk.inj h).trans (congrArg Subtype.val he₁0).symm)))
          dsimp at h0; omega
        refine singleton_branch_values hB₁' (sector_singleton_of_no_child hB₁' hlj_ne
          fun z hzr hp ↦ ?_)
        rw [Subtype.ext_iff, branchGraph_treeParent_val hH r₀ c₁ z (fun h ↦ hzr (Subtype.ext h))]
          at hp
        have hzr_G : z.1 ≠ r₀ := fun h ↦ hc₁.ne_root
          ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using z.2))
        have hzc₂ : z.1 ≠ c₂ := fun h ↦ by
          rw [h, IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ c₂ hc₂.ne_root,
            IsTree.reattachParent_self] at hp
          have hidx := congrArg Fin.val (e₁.injective (Subtype.ext
            (show (e₁ ⟨a₁, by omega⟩).1 = (lf j).1 from hp)))
          dsimp [lf] at hidx; omega
        rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ z.1 hzr_G,
          IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hzc₂] at hp
        have hz1 : z.1 ∈ hG.sector r₀ c₁ := by
          have h1 : hG.IsAncestor r₀ c₁ (lf j).1 := (e₁ ⟨a₁ + 1 + j.1, by omega⟩).2
          rw [← hp] at h1
          exact hG.isAncestor_trans h1 (hG.treeParent_isAncestor hzr_G)
        let i := e₁.symm ⟨z.1, hz1⟩
        have hi_eq : (e₁ i).1 = z.1 := congrArg Subtype.val (e₁.apply_symm_apply ⟨z.1, hz1⟩)
        have hi0 : i.1 ≠ 0 := fun h0 ↦ by
          have hzc1 : z.1 = c₁ := hi_eq.symm.trans
            (congrArg Subtype.val ((congrArg e₁ (Fin.ext h0)).trans he₁0))
          rw [hzc1, hG.isAncestor_treeParent_of_isChild hc₁] at hp
          have h1 := (e₁ ⟨a₁ + 1 + j.1, by omega⟩).2
          change hG.IsAncestor r₀ c₁ (lf j).1 at h1
          rw [← hp] at h1
          exact hc₁.ne_root ((hG.isAncestor_root_iff (o := r₀)).mp h1)
        have hpi := iso_branchGraph_treeParent_val hG e₁ he₁0 i hi0
        rw [hi_eq, hp] at hpi
        have hmin := congrArg Fin.val (e₁.injective (Subtype.ext
          (show (e₁ ⟨a₁ + 1 + j.1, by omega⟩).1 = (e₁ ⟨min (i.1 - 1) a₁, by omega⟩).1 from hpi)))
        dsimp at hmin; omega
      have hsec2_iff : ∀ x : hH.sector r₀ c₁, x ∈ hB₁'.sector rc₁ c₂' ↔ x.1 ∈ hG.sector r₀ c₂ := by
        intro x
        have hpath : ((hB₁'.uniquePath rc₁ x).map ⟨Subtype.val, fun h ↦ h⟩) =
            hH.uniquePath c₁ x.1 :=
          hH.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
            (hB₁'.uniquePath_isPath rc₁ x))
        rw [IsTree.mem_sector_iff, ← IsTree.reattach_sector_v₀ hG hc₂.ne_root hp₀]
        have hmem_map : c₂' ∈ (hB₁'.uniquePath rc₁ x).support ↔
            c₂ ∈ (hH.uniquePath c₁ x.1).support := by
          rw [← hpath, Walk.support_map, List.mem_map]
          exact ⟨fun h ↦ ⟨c₂', h, rfl⟩,
            fun ⟨z, hz, hzc⟩ ↦ by change z.1 = c₂'.1 at hzc; exact (Subtype.ext hzc) ▸ hz⟩
        rw [IsTree.isAncestor_def, hmem_map, IsTree.mem_sector_iff, IsTree.isAncestor_def,
          ← hH.uniquePath_append_of_mem_support x.2, Walk.mem_support_append_iff]
        refine ⟨fun h ↦ Or.inr h, fun h ↦ h.elim (fun h1 ↦ absurd (hH.isAncestor_antisymm
          (o := r₀) h1 hc₂_H) (fun heq ↦ hc_ne heq.symm)) id⟩
      let ec₂ : broomGraph a₂ b₂ ≃g hB₁'.branchGraph rc₁ c₂' :=
        broomGraphIsoOfTreeParent (hB₁'.isTree_branchGraph rc₁ c₂')
          ⟨c₂', hB₁'.self_mem_sector rc₁ c₂'⟩ a₂ b₂
          { toFun := fun i ↦ ⟨⟨(e₂ i).1, hsub2 _ (e₂ i).2⟩, (hsec2_iff _).mpr (e₂ i).2⟩
            invFun := fun x ↦ e₂.symm ⟨x.1.1, (hsec2_iff x.1).mp x.2⟩
            left_inv := fun i ↦ by simp
            right_inv := fun x ↦ Subtype.ext (Subtype.ext (by
              dsimp
              exact congrArg Subtype.val
                (e₂.apply_symm_apply ⟨x.1.1, (hsec2_iff x.1).mp x.2⟩))) }
          (Subtype.ext (Subtype.ext (by dsimp; exact congrArg Subtype.val he₂0)))
          fun i hi0 ↦ by
            have hi_ne : (⟨⟨(e₂ i).1, hsub2 _ (e₂ i).2⟩, (hsec2_iff _).mpr (e₂ i).2⟩ :
                hB₁'.sector rc₁ c₂') ≠ ⟨c₂', hB₁'.self_mem_sector rc₁ c₂'⟩ := fun h ↦ by
              have h0 := e₂.injective (Subtype.ext ((Subtype.mk.inj (Subtype.mk.inj h)).trans
                (congrArg Subtype.val he₂0).symm))
              exact hi0 (congrArg Fin.val h0)
            have hi_rc₁ : (⟨(e₂ i).1, hsub2 _ (e₂ i).2⟩ : hH.sector r₀ c₁) ≠ rc₁ := fun h ↦
              Set.disjoint_left.mp hdisj12 ((Subtype.mk.inj h).symm ▸ hG.self_mem_sector r₀ c₁)
                (e₂ i).2
            have hir : (e₂ i).1 ≠ r₀ := fun h ↦ hc₂.ne_root
              ((hG.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using (e₂ i).2))
            have hic₂ : (e₂ i).1 ≠ c₂ := fun h ↦ hi_ne (Subtype.ext (Subtype.ext h))
            apply Subtype.ext; apply Subtype.ext
            change ((hB₁'.isTree_branchGraph rc₁ c₂').treeParent
              ⟨c₂', hB₁'.self_mem_sector rc₁ c₂'⟩
              ⟨⟨(e₂ i).1, hsub2 _ (e₂ i).2⟩, (hsec2_iff _).mpr (e₂ i).2⟩).1.1 = _
            rw [branchGraph_treeParent_val hB₁' rc₁ c₂' _ (fun h ↦ hi_ne (Subtype.ext h)),
              branchGraph_treeParent_val hH r₀ c₁ _ (fun h ↦ hi_rc₁ (Subtype.ext h)),
              IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ (e₂ i).1 hir,
              IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hic₂,
              iso_branchGraph_treeParent_val hG e₂ he₂0 i hi0]
            rfl
      let Bp' := hB₁'.branchGraph rc₁ p'; let hBp' := hB₁'.isTree_branchGraph rc₁ p'
      let rp' : hB₁'.sector rc₁ p' := ⟨p', hB₁'.self_mem_sector rc₁ p'⟩
      have hc₂'_ch : hB₁'.IsChild rc₁ p' c₂' := (Set.Finite.mem_toFinset _).mp <| by
        rw [hch_p']; exact Finset.mem_insert_self _ _
      have hlf_ch : ∀ j : Fin b₁, hB₁'.IsChild rc₁ p' (lf j) := fun j ↦
        (Set.Finite.mem_toFinset _).mp <| by
          rw [hch_p']
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      let c₂'' : hB₁'.sector rc₁ p' :=
        ⟨c₂', hB₁'.isAncestor_trans (hB₁'.self_mem_sector rc₁ p') hc₂'_ch.2⟩
      let lf' : Fin b₁ → hB₁'.sector rc₁ p' := fun j ↦
        ⟨lf j, hB₁'.isAncestor_trans (hB₁'.self_mem_sector rc₁ p') (hlf_ch j).2⟩
      have hch_rp' : (Set.toFinite (hBp'.children rp' rp')).toFinset =
          insert c₂'' (Finset.univ.image lf') := by
        ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_image,
          Finset.mem_univ, true_and, IsTree.mem_children_iff]
        rw [branchGraph_isChild_iff hB₁' rc₁ p', ← IsTree.mem_children_iff]
        have hx_iff : x.1 ∈ (Set.toFinite (hB₁'.children rc₁ p')).toFinset ↔
            x = c₂'' ∨ ∃ j : Fin b₁, lf' j = x := by
          rw [hch_p', Finset.mem_insert, Finset.mem_image]
          simp only [Finset.mem_univ, true_and, Subtype.ext_iff]
          exact ⟨fun h ↦ h.imp id (fun ⟨j, hj⟩ ↦ ⟨j, hj⟩), fun h ↦ h.imp id (fun ⟨j, hj⟩ ↦ ⟨j, hj⟩)⟩
        simpa using hx_iff
      have hlf'_inj : Function.Injective lf' := fun j₁ j₂ h ↦
        hlf_inj (congrArg Subtype.val h)
      have hc₂''_not_lf' : c₂'' ∉ Finset.univ.image lf' := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, Subtype.ext_iff]
        exact fun j h ↦ hc₂_not_lf (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Subtype.ext h⟩)
      have hec₂0 : ec₂ ⟨0, by omega⟩ = ⟨c₂', hB₁'.self_mem_sector rc₁ c₂'⟩ :=
        Subtype.ext (Subtype.ext (congrArg (fun z : hG.sector r₀ c₂ ↦ z.1) he₂0))
      let ec₂_sub : hBp'.branchGraph rp' c₂'' ≃g broomGraph a₂ b₂ :=
        (hB₁'.branchGraphIso c₂''.2).trans ec₂.symm
      have hec₂_sub0 : ec₂_sub ⟨c₂'', hBp'.self_mem_sector rp' c₂''⟩ = ⟨0, by omega⟩ := by
        dsimp [ec₂_sub]
        rw [hB₁'.branchGraphIso_root c₂''.2, ← hec₂0, ec₂.symm_apply_apply]
        exact Fin.ext rfl
      have hc₂'_cnt : ((hBp'.branchGraph rp' c₂'').rootedSubtreeCount
          ⟨c₂'', hBp'.self_mem_sector rp' c₂''⟩ : ℝ) = broomCountVal a₂ b₂ := by
        rw [ec₂_sub.rootedSubtreeCount_eq, hec₂_sub0]
        exact broomGraph_rootedSubtreeCount a₂ b₂
      have hc₂'_tot : ((hBp'.branchGraph rp' c₂'').rootedSubtreeTotalOrder
          ⟨c₂'', hBp'.self_mem_sector rp' c₂''⟩ : ℝ) = broomTotVal a₂ b₂ := by
        rw [ec₂_sub.rootedSubtreeTotalOrder_eq, hec₂_sub0]
        exact broomGraph_rootedSubtreeTotalOrder a₂ b₂
      have hlf'_vals : ∀ j : Fin b₁,
          ((hBp'.branchGraph rp' (lf' j)).rootedSubtreeCount
            ⟨lf' j, hBp'.self_mem_sector rp' (lf' j)⟩ : ℝ) = 1 ∧
          ((hBp'.branchGraph rp' (lf' j)).rootedSubtreeTotalOrder
            ⟨lf' j, hBp'.self_mem_sector rp' (lf' j)⟩ : ℝ) = 1 := by
        intro j
        let el := hB₁'.branchGraphIso (lf' j).2
        have hel0 := hB₁'.branchGraphIso_root (lf' j).2
        refine ⟨?_, ?_⟩
        · rw [el.rootedSubtreeCount_eq, hel0]; exact Nat.cast_eq_one.mpr (hlf_vals j).1
        · rw [el.rootedSubtreeTotalOrder_eq, hel0]; exact Nat.cast_eq_one.mpr (hlf_vals j).2
      have hcnt_p' : (Bp'.rootedSubtreeCount rp' : ℝ) =
          broomAugCountVal 0 b₁ (broomCountVal a₂ b₂) := by
        have hprod := hBp'.rootedSubtreeCount_eq_prod_children rp'
        rw [hch_rp', Finset.prod_insert hc₂''_not_lf',
          Finset.prod_image (fun x _ y _ h ↦ hlf'_inj h)] at hprod
        have hcast : (Bp'.rootedSubtreeCount rp' : ℝ) =
            (1 + ((hBp'.branchGraph rp' c₂'').rootedSubtreeCount
              ⟨c₂'', hBp'.self_mem_sector rp' c₂''⟩ : ℝ)) *
            ∏ j : Fin b₁, (1 + ((hBp'.branchGraph rp' (lf' j)).rootedSubtreeCount
              ⟨lf' j, hBp'.self_mem_sector rp' (lf' j)⟩ : ℝ)) := by exact_mod_cast hprod
        rw [hcast, hc₂'_cnt]
        simp_rw [fun j ↦ (hlf'_vals j).1]
        rw [broomAugCountVal_def]; simp; ring
      refine ⟨hcnt_p', ?_⟩
      have htot_p' := hBp'.rootedSubtreeTotalOrder_eq_mul_children rp'
      change _ = (Bp'.rootedSubtreeCount rp' : ℝ) * (1 + ∑ c ∈ _,
        branchContrib (hBp'.branchGraph rp' c) ⟨c, hBp'.self_mem_sector rp' c⟩) at htot_p'
      rw [hch_rp', Finset.sum_insert hc₂''_not_lf',
        Finset.sum_image (fun x _ y _ h ↦ hlf'_inj h), hcnt_p'] at htot_p'
      have hbr_c₂ :
          branchContrib (hBp'.branchGraph rp' c₂'') ⟨c₂'', hBp'.self_mem_sector rp' c₂''⟩ =
          broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂) := by
        rw [branchContrib, hc₂'_tot, hc₂'_cnt]
      have hbr_lf : ∀ j : Fin b₁,
          branchContrib (hBp'.branchGraph rp' (lf' j))
            ⟨lf' j, hBp'.self_mem_sector rp' (lf' j)⟩ = 1 / 2 := by
        intro j; rw [branchContrib, (hlf'_vals j).1, (hlf'_vals j).2]; norm_num
      simp_rw [hbr_c₂, hbr_lf, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at htot_p'
      rw [htot_p', broomAugTotVal_def, broomAugCountVal_def]
      have hne : 1 + broomCountVal a₂ b₂ ≠ 0 := by rw [broomCountVal_def]; positivity
      field_simp [hne]; ring
    | succ k ih =>
      intro hk
      let m := a₁ - (k + 1)
      let um : hH.sector r₀ c₁ := u m (Nat.sub_le a₁ (k + 1))
      let um1 : hH.sector r₀ c₁ := u (a₁ - k) (Nat.sub_le a₁ k)
      have hum1_eq : um1 = u (m + 1) (by dsimp [m]; omega) := by
        apply Subtype.ext; dsimp [um1, u, m]
        exact congrArg Subtype.val (congrArg e₁ (Fin.ext (by dsimp; omega)))
      have hch_um : (Set.toFinite (hB₁'.children rc₁ um)).toFinset = {um1} := by
        ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, IsTree.mem_children_iff,
          IsTree.isChild_def]
        refine ⟨fun ⟨hadj, _⟩ ↦ ?_, fun hx ↦ ?_⟩
        · have hx_ne : x ≠ rc₁ := fun h ↦ by
            have hx_anc : hB₁'.IsAncestor rc₁ um rc₁ := h ▸ ‹hB₁'.IsAncestor rc₁ um x›
            have heq := hB₁'.isAncestor_antisymm (o := rc₁) (hB₁'.isAncestor_root rc₁ um) hx_anc
            change B₁'.Adj um x at hadj
            rw [← heq, h] at hadj
            exact B₁'.loopless.irrefl rc₁ hadj
          have hxp : hB₁'.treeParent rc₁ x = um := by
            rcases (hB₁'.adj_iff_isChild_or_isChild (o := rc₁)).mp hadj with hux | hxu
            · exact hB₁'.isAncestor_treeParent_of_isChild hux
            · have heq := hB₁'.isAncestor_antisymm (o := rc₁) ‹hB₁'.IsAncestor rc₁ um x› hxu.2
              exact absurd (heq ▸ hadj) (B₁'.loopless.irrefl um)
          rw [Subtype.ext_iff, branchGraph_treeParent_val hH r₀ c₁ x
            (fun h ↦ hx_ne (Subtype.ext h))] at hxp
          have hxr : x.1 ≠ r₀ := fun h ↦ hc₁.ne_root
            ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using x.2))
          have hxc₂ : x.1 ≠ c₂ := fun h ↦ by
            rw [h, IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ c₂ hc₂.ne_root,
              IsTree.reattachParent_self] at hxp
            rw [show um.1 = (e₁ ⟨m, by omega⟩).1 from rfl] at hxp
            have hidx := congrArg Fin.val (e₁.injective (Subtype.ext hxp))
            dsimp [m] at hidx; omega
          rw [IsTree.treeParent_reattachGraph hG hc₂.ne_root hp₀ x.1 hxr,
            IsTree.reattachParent_of_ne hG r₀ c₂ p₀ hxc₂] at hxp
          have hx1 : x.1 ∈ hG.sector r₀ c₁ := by
            have h1 : hG.IsAncestor r₀ c₁ (hG.treeParent r₀ x.1) :=
              hxp ▸ (e₁ ⟨m, by omega⟩).2
            exact hG.isAncestor_trans h1 (hG.treeParent_isAncestor hxr)
          let j := e₁.symm ⟨x.1, hx1⟩
          have hj_eq : (e₁ j).1 = x.1 := congrArg Subtype.val (e₁.apply_symm_apply ⟨x.1, hx1⟩)
          have hj0 : j.1 ≠ 0 := fun h0 ↦ by
            have hxc1 : x.1 = c₁ := hj_eq.symm.trans
              (congrArg Subtype.val ((congrArg e₁ (Fin.ext h0)).trans he₁0))
            rw [hxc1, hG.isAncestor_treeParent_of_isChild hc₁] at hxp
            have h1 := um.2
            rw [← hxp] at h1
            exact hc₁.ne_root ((hH.isAncestor_root_iff (o := r₀)).mp h1)
          have hpj := iso_branchGraph_treeParent_val hG e₁ he₁0 j hj0
          rw [hj_eq, hxp, show um.1 = (e₁ ⟨m, by omega⟩).1 from rfl] at hpj
          have hmin := congrArg Fin.val (e₁.injective (Subtype.ext hpj))
          dsimp at hmin
          apply Subtype.ext; dsimp [um1, u]; rw [← hj_eq]
          exact congrArg Subtype.val (congrArg e₁ (Fin.ext (by dsimp; omega)))
        · rw [hx, hum1_eq]
          have hum1_ne : u (m + 1) (by dsimp [m]; omega) ≠ rc₁ := fun h ↦ by
            have h0 := congrArg Fin.val (e₁.injective (Subtype.ext
              ((Subtype.mk.inj h).trans (congrArg Subtype.val he₁0).symm)))
            dsimp at h0; omega
          have hp_eq : hB₁'.treeParent rc₁ (u (m + 1) (by dsimp [m]; omega)) = um := by
            rw [hu_par (m + 1) (by dsimp [m]; omega) (by omega)]; rfl
          exact ⟨hp_eq ▸ hB₁'.adj_treeParent hum1_ne,
            hp_eq ▸ hB₁'.treeParent_isAncestor hum1_ne⟩
      have hum1_ne : um1 ≠ rc₁ := fun h ↦ by
        rw [hum1_eq] at h
        have h0 := congrArg Fin.val (e₁.injective (Subtype.ext
          ((Subtype.mk.inj h).trans (congrArg Subtype.val he₁0).symm)))
        dsimp at h0; omega
      have hanc_um : hB₁'.IsAncestor rc₁ um um1 := by
        have hp_eq : hB₁'.treeParent rc₁ um1 = um := by
          rw [hum1_eq, hu_par (m + 1) (by dsimp [m]; omega) (by omega)]; rfl
        exact hp_eq ▸ hB₁'.treeParent_isAncestor hum1_ne
      let Bp := hB₁'.branchGraph rc₁ um; let hBp := hB₁'.isTree_branchGraph rc₁ um
      let rp : hB₁'.sector rc₁ um := ⟨um, hB₁'.self_mem_sector rc₁ um⟩
      let um1' : hB₁'.sector rc₁ um := ⟨um1, hanc_um⟩
      have hch_rp : (Set.toFinite (hBp.children rp rp)).toFinset = {um1'} := by
        ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, IsTree.mem_children_iff]
        rw [branchGraph_isChild_iff hB₁' rc₁ um, ← IsTree.mem_children_iff]
        have hx_iff : x.1 ∈ (Set.toFinite (hB₁'.children rc₁ um)).toFinset ↔ x = um1' := by
          rw [hch_um, Finset.mem_singleton]
          exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        simpa using hx_iff
      let eb := hB₁'.branchGraphIso hanc_um
      have heb0 := hB₁'.branchGraphIso_root hanc_um
      have hbr_um1_cnt : ((hBp.branchGraph rp um1').rootedSubtreeCount
          ⟨um1', hBp.self_mem_sector rp um1'⟩ : ℝ) =
          broomAugCountVal k b₁ (broomCountVal a₂ b₂) := by
        rw [eb.rootedSubtreeCount_eq, heb0]; exact (ih (by omega)).1
      have hbr_um1_tot : ((hBp.branchGraph rp um1').rootedSubtreeTotalOrder
          ⟨um1', hBp.self_mem_sector rp um1'⟩ : ℝ) =
          broomAugTotVal k b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) := by
        rw [eb.rootedSubtreeTotalOrder_eq, heb0]; exact (ih (by omega)).2
      have hcnt_um : (Bp.rootedSubtreeCount rp : ℝ) =
          broomAugCountVal (k + 1) b₁ (broomCountVal a₂ b₂) := by
        have hprod := hBp.rootedSubtreeCount_eq_prod_children rp
        rw [hch_rp, Finset.prod_singleton] at hprod
        have hcast : (Bp.rootedSubtreeCount rp : ℝ) =
            1 + ((hBp.branchGraph rp um1').rootedSubtreeCount
              ⟨um1', hBp.self_mem_sector rp um1'⟩ : ℝ) := by exact_mod_cast hprod
        rw [hcast, hbr_um1_cnt, broomAugCountVal_def, broomAugCountVal_def]; push_cast; ring
      refine ⟨hcnt_um, ?_⟩
      have htot_um := hBp.rootedSubtreeTotalOrder_eq_mul_children rp
      change _ = ((hB₁'.branchGraph rc₁ um).rootedSubtreeCount rp : ℝ) * (1 + ∑ c ∈ _,
        branchContrib (hBp.branchGraph rp c) ⟨c, hBp.self_mem_sector rp c⟩) at htot_um
      rw [hch_rp, Finset.sum_singleton, hcnt_um, branchContrib, hbr_um1_tot,
        hbr_um1_cnt] at htot_um
      rw [htot_um, broomAugTotVal_def, broomAugCountVal_def, broomAugTotVal_def,
        broomAugCountVal_def]
      have hne : 1 + ((k : ℝ) + (2 : ℝ) ^ b₁ * (1 + broomCountVal a₂ b₂)) ≠ 0 := by
        rw [broomCountVal_def]; positivity
      push_cast; field_simp [hne]; ring
  have hu0 : u (a₁ - a₁) (Nat.sub_le a₁ a₁) = rc₁ := by
    apply Subtype.ext; dsimp [u, rc₁]
    have : (⟨a₁ - a₁, by omega⟩ : Fin (a₁ + 1 + b₁)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this]; exact congrArg Subtype.val he₁0
  have hsub_u : ∀ z : hH.sector r₀ c₁, u (a₁ - a₁) (Nat.sub_le a₁ a₁) = z →
      ((hB₁'.branchGraph rc₁ z).rootedSubtreeCount ⟨z, hB₁'.self_mem_sector rc₁ z⟩ : ℝ) =
        broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂) ∧
      ((hB₁'.branchGraph rc₁ z).rootedSubtreeTotalOrder ⟨z, hB₁'.self_mem_sector rc₁ z⟩ : ℝ) =
        broomAugTotVal a₁ b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) := by
    rintro z rfl; exact hval a₁ le_rfl
  have h0 := hsub_u rc₁ hu0
  let er : hB₁'.branchGraph rc₁ rc₁ ≃g B₁' :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hB₁'.isAncestor_root rc₁ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have her0 : er ⟨rc₁, hB₁'.self_mem_sector rc₁ rc₁⟩ = rc₁ := Subtype.ext rfl
  change (B₁'.rootedSubtreeCount rc₁ : ℝ) = broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂) ∧
    (B₁'.rootedSubtreeTotalOrder rc₁ : ℝ) =
      broomAugTotVal a₁ b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂)
  rw [← her0, ← er.rootedSubtreeCount_eq, ← er.rootedSubtreeTotalOrder_eq]
  exact h0

private theorem not_mem_other_sector_of_pair {W : Type*} [Finite W] [DecidableEq W]
    {B : SimpleGraph W} (hB : B.IsTree)
    {r₀ : W} {Cw Cw_rest : Finset W}
    (hCw : Cw = (Set.toFinite (hB.children r₀ r₀)).toFinset)
    {c₁ c₂ : W} (hpair : (Cw.erase c₁).erase c₂ = Cw_rest)
    {x : W} (hx : hB.IsChild r₀ r₀ x) (hx_pair : x = c₁ ∨ x = c₂)
    {v : W} (hv : v ∈ hB.sector r₀ x) {c : W} (hc : c ∈ Cw_rest) :
    v ∉ hB.sector r₀ c := by
  intro hvc
  have hc_Cw : c ∈ Cw := by
    rw [← hpair] at hc
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hc' : hB.IsChild r₀ r₀ c := (Set.Finite.mem_toFinset _).mp (hCw ▸ hc_Cw)
  have hcx : c ≠ x := by
    rw [← hpair] at hc
    rcases Finset.mem_erase.mp hc with ⟨hc2, hc1⟩
    rcases hx_pair with hx1 | hx2
    · rw [hx1]; exact Finset.ne_of_mem_erase hc1
    · rw [hx2]; exact hc2
  exact Set.disjoint_left.mp (hB.disjoint_sector_of_isChild_ne hx hc' hcx.symm) hv hvc

private lemma other_branches_iso {W : Type*} [Finite W] [DecidableEq W]
    {B : SimpleGraph W} (hB : B.IsTree) {r₀ : W} {Cw Cw_rest : Finset W}
    (hCw : Cw = (Set.toFinite (hB.children r₀ r₀)).toFinset)
    {c₁ c₂ : W} (hpair : (Cw.erase c₁).erase c₂ = Cw_rest)
    {v₀ p₀ : W} (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hB.IsAncestor r₀ v₀ p₀)
    (hv_not : ∀ c ∈ Cw_rest, v₀ ∉ hB.sector r₀ c)
    (hpar_not : ∀ c ∈ Cw_rest, hB.treeParent r₀ v₀ ∉ hB.sector r₀ c)
    (hp_not : ∀ c ∈ Cw_rest, p₀ ∉ hB.sector r₀ c) :
    ∀ c ∈ Cw_rest,
      ∃ e : (IsTree.isTree_reattachGraph hB hv₀ hp₀).branchGraph r₀ c ≃g hB.branchGraph r₀ c,
        e ⟨c, (IsTree.isTree_reattachGraph hB hv₀ hp₀).self_mem_sector r₀ c⟩ =
          ⟨c, hB.self_mem_sector r₀ c⟩ := by
  intro c hc
  have hc_Cw : c ∈ Cw := by
    rw [← hpair] at hc; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  have hc' : hB.IsChild r₀ r₀ c := (Set.Finite.mem_toFinset _).mp (hCw ▸ hc_Cw)
  exact ⟨IsTree.reattachBranchGraphIso hB hv₀ hp₀ hc'.ne_root (hv_not c hc)
    ⟨fun h ↦ (hpar_not c hc h).elim, fun h ↦ (hp_not c hc h).elim⟩, Subtype.ext rfl⟩

/-- Detach the terminal leaf from broom child branch `x₂` (`1 ≤ a₂ + b₂`) and attach it at the
star center of sibling broom child branch `x₁` inside `hG.branchGraph r w`. -/
theorem IsTree.broomBranch_detach_to_branch {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r w : V)
    {Cw_rest : Finset (hG.sector r w)} {P₃ S₃ : ℝ}
    (hP₃ : P₃ = ∏ c ∈ Cw_rest,
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (hS₃ : S₃ = ∑ c ∈ Cw_rest,
      (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeTotalOrder
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ) /
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (x₁ x₂ : (hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)
    (hx_ne : x₁ ≠ x₂)
    (hpair : (((Set.toFinite ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)).toFinset).erase x₁.1).erase x₂.1 = Cw_rest)
    (a₁ b₁ a₂ b₂ : ℕ) (hab₂ : 1 ≤ a₂ + b₂)
    (f₁ : broomGraph a₁ b₁ ≃g (hG.isTree_branchGraph r w).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ x₁.1)
    (hf₁0 : f₁ ⟨0, by omega⟩ =
      ⟨x₁.1, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ x₁.1⟩)
    (f₂ : broomGraph a₂ b₂ ≃g (hG.isTree_branchGraph r w).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ x₂.1)
    (hf₂0 : f₂ ⟨0, by omega⟩ =
      ⟨x₂.1, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩) :
    let a₂' := if b₂ = 0 then a₂ - 1 else a₂
    let b₂' := if b₂ = 0 then 0 else b₂ - 1
    ∃ H : SimpleGraph V, ∃ hH : H.IsTree,
      (∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
        ∃ e : hH.branchGraph r u ≃g hG.branchGraph r u,
          e ⟨u, hH.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) ∧
      (∀ u : V, u ≠ r → u ∉ hG.sector r w → hH.children r u = hG.children r u) ∧
      (w ≠ r → hH.children r r = hG.children r r) ∧
      ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        P₃ * (1 + broomCountVal a₁ (b₁ + 1)) * (1 + broomCountVal a₂' b₂') ∧
      ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1)) +
            broomTotVal a₂' b₂' / (1 + broomCountVal a₂' b₂')) ∧
      ¬ H.IsBroomTree r := by
  intro a₂' b₂'
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  let Cw := (Set.toFinite (hBw.children rw₀ rw₀)).toFinset
  let v : hG.sector r w := (f₂ ⟨a₂ + b₂, by omega⟩).1
  let p₁ : hG.sector r w := (f₁ ⟨a₁, by omega⟩).1
  have hv_ne : v ≠ rw₀ := fun h ↦ by
    have hf := (f₂ ⟨a₂ + b₂, by omega⟩).2
    change hBw.IsAncestor rw₀ x₂.1 v at hf
    rw [h] at hf
    exact x₂.2.ne_root (hBw.isAncestor_root_iff.mp hf)
  have hsec_v : hBw.sector rw₀ v = {v} :=
    broom_leaf_sector_singleton hBw x₂.2 a₂ b₂ f₂ hf₂0
  have hv_not_x₁ : v ∉ hBw.sector rw₀ x₁.1 := fun hv ↦
    Set.disjoint_left.mp
      (hBw.disjoint_sector_of_isChild_ne x₂.2 x₁.2 (Subtype.coe_ne_coe.mpr hx_ne.symm))
      (f₂ ⟨a₂ + b₂, by omega⟩).2 hv
  have hp₁_not_x₂ : p₁ ∉ hBw.sector rw₀ x₂.1 := fun hp ↦
    Set.disjoint_left.mp
      (hBw.disjoint_sector_of_isChild_ne x₁.2 x₂.2 (Subtype.coe_ne_coe.mpr hx_ne))
      (f₁ ⟨a₁, by omega⟩).2 hp
  have hp₁_not : ¬ hBw.IsAncestor rw₀ v p₁ := by
    change p₁ ∉ hBw.sector rw₀ v; rw [hsec_v, Set.mem_singleton_iff]
    exact fun h ↦ hv_not_x₁ (h ▸ (f₁ ⟨a₁, by omega⟩).2)
  let hHB := IsTree.isTree_reattachGraph hBw hv_ne hp₁_not
  obtain ⟨eb₁, heb₁0⟩ := IsTree.reattach_leaf_attach_broom hBw x₁.2 hv_ne hsec_v hv_not_x₁ f₁ hf₁0
  obtain ⟨eb₂, heb₂0⟩ := IsTree.reattach_leaf_detach_broom hBw x₂.2 hab₂ f₂ hf₂0 hp₁_not_x₂
  have hbr₁ : ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
        ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = broomCountVal a₁ (b₁ + 1) ∧
      ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeTotalOrder
        ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = broomTotVal a₁ (b₁ + 1) := by
    rw [← heb₁0, ← eb₁.rootedSubtreeCount_eq, ← eb₁.rootedSubtreeTotalOrder_eq]
    exact ⟨broomGraph_rootedSubtreeCount a₁ (b₁ + 1),
      broomGraph_rootedSubtreeTotalOrder a₁ (b₁ + 1)⟩
  have hbr₂ : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
        ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = broomCountVal a₂' b₂' ∧
      ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeTotalOrder
        ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = broomTotVal a₂' b₂' := by
    rw [← heb₂0, ← eb₂.rootedSubtreeCount_eq, ← eb₂.rootedSubtreeTotalOrder_eq]
    exact ⟨broomGraph_rootedSubtreeCount a₂' b₂', broomGraph_rootedSubtreeTotalOrder a₂' b₂'⟩
  have hch_rw₀ : hHB.children rw₀ rw₀ = hBw.children rw₀ rw₀ := by
    have hp₁_ne : p₁ ≠ rw₀ := fun h ↦ by
      have hf := (f₁ ⟨a₁, by omega⟩).2
      change hBw.IsAncestor rw₀ x₁.1 p₁ at hf
      rw [h] at hf
      exact x₁.2.ne_root (hBw.isAncestor_root_iff.mp hf)
    have hv_not_ch : v ∉ hBw.children rw₀ rw₀ := fun hv_ch ↦ by
      have hvx₂ : v = x₂.1 := by
        have hp1 := hBw.isAncestor_treeParent_of_isChild hv_ch
        have hanc_x₂v : hBw.IsAncestor rw₀ x₂.1 v := (f₂ ⟨a₂ + b₂, by omega⟩).2
        rcases (hBw.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp hanc_x₂v with h | hp
        · exact h.symm
        · rw [hp1] at hp; exact (x₂.2.ne_root (hBw.isAncestor_root_iff.mp hp)).elim
      have h0 := congrArg Fin.val
        (f₂.injective (Subtype.ext (hvx₂.trans (congrArg Subtype.val hf₂0).symm)))
      dsimp [v] at h0; omega
    rw [IsTree.reattach_children_root_eq hBw hv_ne hp₁_not,
      ite_eq_right_iff.mpr (fun h ↦ (hp₁_ne h).elim), Set.sdiff_singleton_eq_self hv_not_ch]
  have hother : ∀ c ∈ Cw_rest,
      ∃ e : hHB.branchGraph rw₀ c ≃g hBw.branchGraph rw₀ c,
        e ⟨c, hHB.self_mem_sector rw₀ c⟩ = ⟨c, hBw.self_mem_sector rw₀ c⟩ := by
    intro c hc
    have hc_Cw : c ∈ Cw := by
      rw [← hpair] at hc; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hc' : hBw.IsChild rw₀ rw₀ c := (Set.Finite.mem_toFinset _).mp hc_Cw
    have hv_not_c : v ∉ hBw.sector rw₀ c :=
      not_mem_other_sector_of_pair hBw rfl hpair x₂.2 (Or.inr rfl) (f₂ ⟨a₂ + b₂, by omega⟩).2 hc
    have hp_not_c : p₁ ∉ hBw.sector rw₀ c :=
      not_mem_other_sector_of_pair hBw rfl hpair x₁.2 (Or.inl rfl) (f₁ ⟨a₁, by omega⟩).2 hc
    have hpar_not_c : hBw.treeParent rw₀ v ∉ hBw.sector rw₀ c := by
      have hvx₂ : v ≠ x₂.1 := fun h ↦ by
        have h0 := congrArg Fin.val
          (f₂.injective (Subtype.ext (h.trans (congrArg Subtype.val hf₂0).symm)))
        dsimp [v] at h0; omega
      have hpar_in : hBw.treeParent rw₀ v ∈ hBw.sector rw₀ x₂.1 := by
        rcases (hBw.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp
            (f₂ ⟨a₂ + b₂, by omega⟩).2 with h | hp
        · exact (hvx₂ h.symm).elim
        · exact hp
      exact not_mem_other_sector_of_pair hBw rfl hpair x₂.2 (Or.inr rfl) hpar_in hc
    exact ⟨IsTree.reattachBranchGraphIso hBw hv_ne hp₁_not hc'.ne_root hv_not_c
      ⟨fun h ↦ (hpar_not_c h).elim, fun h ↦ (hp_not_c h).elim⟩, Subtype.ext rfl⟩
  obtain ⟨H, hH, hiso_u, hch_u, hchr, hNw, ⟨hTotw, ⟨e_lift, he0⟩⟩⟩ :=
    hG.lift_and_eval_broom_reattach r w hP₃ hS₃ x₁ x₂ hx_ne hpair hv_ne hp₁_not
      hbr₁.1 hbr₁.2 hother 1 (Or.inr (Or.inl ⟨rfl, hch_rw₀, hbr₂.1, hbr₂.2⟩))
  simp only [one_ne_zero, ↓reduceIte] at hNw hTotw
  refine ⟨H, hH, hiso_u, hch_u, hchr, hNw, hTotw, ?_⟩
  have hch_lift : ∀ y : hG.sector r w, hHB.IsChild rw₀ rw₀ y →
      hH.IsChild r w (e_lift.symm y).1 := by
    intro y hy
    let yh := e_lift.symm y
    rw [← branchGraph_isChild_iff hH r w ⟨w, hH.self_mem_sector r w⟩ yh]
    have hmap : hHB.IsChild (e_lift ⟨w, hH.self_mem_sector r w⟩)
        (e_lift ⟨w, hH.self_mem_sector r w⟩) (e_lift yh) := by
      rw [he0, e_lift.apply_symm_apply]; exact hy
    refine ⟨e_lift.map_rel_iff.mp hmap.adj, ?_⟩
    have hpath : ((hH.isTree_branchGraph r w).uniquePath ⟨w, hH.self_mem_sector r w⟩ yh).map
        e_lift.toHom = hHB.uniquePath (e_lift ⟨w, hH.self_mem_sector r w⟩) (e_lift yh) :=
      hHB.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ e_lift.injective h)
        ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
    have hmem := hmap.2
    rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨z, hz, hze⟩
    exact (e_lift.injective hze) ▸ hz
  have hH_wx₁ : hH.IsChild r w (e_lift.symm x₁.1).1 := by
    let y₁ : hG.sector r w := x₁.1
    have hx : y₁ ∈ hBw.children rw₀ rw₀ := x₁.2
    rw [← hch_rw₀] at hx
    exact hch_lift y₁ hx
  have hH_wx₂ : hH.IsChild r w (e_lift.symm x₂.1).1 := by
    let y₂ : hG.sector r w := x₂.1
    have hx : y₂ ∈ hBw.children rw₀ rw₀ := x₂.2
    rw [← hch_rw₀] at hx
    exact hch_lift y₂ hx
  have hH_x₁z : ∃ z : V, hH.IsChild r (e_lift.symm x₁.1).1 z := by
    let zB : hHB.sector rw₀ x₁.1 := eb₁ ⟨1, by omega⟩
    have hz_ch : hHB.IsChild rw₀ x₁.1 zB.1 := by
      rw [← branchGraph_isChild_iff hHB rw₀ x₁.1 ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ zB]
      have h1 : (isTree_broomGraph a₁ (b₁ + 1)).IsChild ⟨0, by omega⟩ ⟨0, by omega⟩
          ⟨1, by omega⟩ := by
        refine ⟨?_, (isTree_broomGraph a₁ (b₁ + 1)).isAncestor_root _ _⟩
        rw [broomGraph_adj]; by_cases ha0 : a₁ = 0
        · exact Or.inr (Or.inr (Or.inl ⟨ha0.symm, by dsimp; omega⟩))
        · exact Or.inl ⟨rfl, by dsimp; omega⟩
      have hmap : (hHB.isTree_branchGraph rw₀ x₁.1).IsChild
          (eb₁ ⟨0, by omega⟩) (eb₁ ⟨0, by omega⟩) (eb₁ ⟨1, by omega⟩) := by
        refine ⟨eb₁.map_rel_iff.mpr h1.adj, ?_⟩
        have hpath : ((isTree_broomGraph a₁ (b₁ + 1)).uniquePath ⟨0, by omega⟩ ⟨1, by omega⟩).map
            eb₁.toHom = (hHB.isTree_branchGraph rw₀ x₁.1).uniquePath
              (eb₁ ⟨0, by omega⟩) (eb₁ ⟨1, by omega⟩) :=
          (hHB.isTree_branchGraph rw₀ x₁.1).uniquePath_eq_of_isPath
            (Walk.IsPath.map (fun _ _ h ↦ eb₁.injective h)
              ((isTree_broomGraph a₁ (b₁ + 1)).uniquePath_isPath _ _))
        rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map]
        exact ⟨⟨0, by omega⟩, h1.2, rfl⟩
      rwa [heb₁0] at hmap
    let x₁h := e_lift.symm x₁.1
    let zBh := e_lift.symm zB.1
    refine ⟨zBh.1, ?_⟩
    rw [← branchGraph_isChild_iff hH r w x₁h zBh]
    have hmap : hHB.IsChild (e_lift ⟨w, hH.self_mem_sector r w⟩)
        (e_lift x₁h) (e_lift zBh) := by
      rw [he0, e_lift.apply_symm_apply, e_lift.apply_symm_apply]; exact hz_ch
    refine ⟨e_lift.map_rel_iff.mp hmap.adj, ?_⟩
    have hpath : ((hH.isTree_branchGraph r w).uniquePath ⟨w, hH.self_mem_sector r w⟩ zBh).map
        e_lift.toHom = hHB.uniquePath (e_lift ⟨w, hH.self_mem_sector r w⟩) (e_lift zBh) :=
      hHB.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ e_lift.injective h)
        ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
    have hmem := hmap.2
    rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨u, hu, hue⟩
    exact (e_lift.injective hue) ▸ hu
  obtain ⟨z, hz⟩ := hH_x₁z
  exact hH.not_isBroomTree_of_branch r w (e_lift.symm x₁.1).1 (e_lift.symm x₂.1).1 z
    hH_wx₁ hH_wx₂
    (fun h ↦ hx_ne (Subtype.ext (e_lift.symm.injective (Subtype.ext h))))
    hz

/-- Detach the terminal leaf from broom child branch `x₂` (`1 ≤ a₂ + b₂`) and attach it directly
to `w` as a new singleton leaf child inside `hG.branchGraph r w`. -/
theorem IsTree.broomBranch_detach_to_root {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r w : V)
    {Cw_rest : Finset (hG.sector r w)} {P₃ S₃ : ℝ}
    (hP₃ : P₃ = ∏ c ∈ Cw_rest,
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (hS₃ : S₃ = ∑ c ∈ Cw_rest,
      (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeTotalOrder
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ) /
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (x₁ x₂ : (hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)
    (hx_ne : x₁ ≠ x₂)
    (hpair : (((Set.toFinite ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)).toFinset).erase x₁.1).erase x₂.1 = Cw_rest)
    (a₁ b₁ a₂ b₂ : ℕ) (hab₂ : 1 ≤ a₂ + b₂)
    (f₁ : broomGraph a₁ b₁ ≃g (hG.isTree_branchGraph r w).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ x₁.1)
    (hf₁0 : f₁ ⟨0, by omega⟩ =
      ⟨x₁.1, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ x₁.1⟩)
    (f₂ : broomGraph a₂ b₂ ≃g (hG.isTree_branchGraph r w).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ x₂.1)
    (hf₂0 : f₂ ⟨0, by omega⟩ =
      ⟨x₂.1, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩) :
    let a₂' := if b₂ = 0 then a₂ - 1 else a₂
    let b₂' := if b₂ = 0 then 0 else b₂ - 1
    ∃ H : SimpleGraph V, ∃ hH : H.IsTree,
      (∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
        ∃ e : hH.branchGraph r u ≃g hG.branchGraph r u,
          e ⟨u, hH.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) ∧
      (∀ u : V, u ≠ r → u ∉ hG.sector r w → hH.children r u = hG.children r u) ∧
      (w ≠ r → hH.children r r = hG.children r r) ∧
      ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        P₃ * 2 * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal a₂' b₂') ∧
      ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + 1 / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
            broomTotVal a₂' b₂' / (1 + broomCountVal a₂' b₂')) := by
  intro a₂' b₂'
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  let Cw := (Set.toFinite (hBw.children rw₀ rw₀)).toFinset
  let v : hG.sector r w := (f₂ ⟨a₂ + b₂, by omega⟩).1
  have hv_ne : v ≠ rw₀ := fun h ↦ by
    have hf := (f₂ ⟨a₂ + b₂, by omega⟩).2
    change hBw.IsAncestor rw₀ x₂.1 v at hf
    rw [h] at hf
    exact x₂.2.ne_root (hBw.isAncestor_root_iff.mp hf)
  have hsec_v : hBw.sector rw₀ v = {v} :=
    broom_leaf_sector_singleton hBw x₂.2 a₂ b₂ f₂ hf₂0
  have hp_not : ¬ hBw.IsAncestor rw₀ v rw₀ := fun ha ↦
    hv_ne (hBw.isAncestor_antisymm (o := rw₀) ha (hBw.isAncestor_root rw₀ v))
  have hrw₀_not_x₂ : rw₀ ∉ hBw.sector rw₀ x₂.1 := fun hr ↦
    x₂.2.ne_root (hBw.isAncestor_root_iff.mp hr)
  let hHB := IsTree.isTree_reattachGraph hBw hv_ne hp_not
  obtain ⟨eb₂, heb₂0⟩ := IsTree.reattach_leaf_detach_broom hBw x₂.2 hab₂ f₂ hf₂0 hrw₀_not_x₂
  have hbr₂ : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
        ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = broomCountVal a₂' b₂' ∧
      ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeTotalOrder
        ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = broomTotVal a₂' b₂' := by
    rw [← heb₂0, ← eb₂.rootedSubtreeCount_eq, ← eb₂.rootedSubtreeTotalOrder_eq]
    exact ⟨broomGraph_rootedSubtreeCount a₂' b₂', broomGraph_rootedSubtreeTotalOrder a₂' b₂'⟩
  have hv_not_x₂ : v ≠ x₂.1 := fun h ↦ by
    have h0 := congrArg Fin.val
      (f₂.injective (Subtype.ext (h.trans (congrArg Subtype.val hf₂0).symm)))
    dsimp [v] at h0; omega
  have hpar_v_in : hBw.treeParent rw₀ v ∈ hBw.sector rw₀ x₂.1 := by
    rcases (hBw.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp
        (f₂ ⟨a₂ + b₂, by omega⟩).2 with h | hp
    · exact (hv_not_x₂ h.symm).elim
    · exact hp
  have hv_not_x₁ : v ∉ hBw.sector rw₀ x₁.1 := fun hv ↦
    Set.disjoint_left.mp
      (hBw.disjoint_sector_of_isChild_ne x₂.2 x₁.2 (Subtype.coe_ne_coe.mpr hx_ne.symm))
      (f₂ ⟨a₂ + b₂, by omega⟩).2 hv
  have hpar_not_x₁ : hBw.treeParent rw₀ v ∉ hBw.sector rw₀ x₁.1 := fun hp ↦
    Set.disjoint_left.mp
      (hBw.disjoint_sector_of_isChild_ne x₂.2 x₁.2 (Subtype.coe_ne_coe.mpr hx_ne.symm))
      hpar_v_in hp
  let hbr₁_iso : hHB.branchGraph rw₀ x₁.1 ≃g hBw.branchGraph rw₀ x₁.1 :=
    IsTree.reattachBranchGraphIso hBw hv_ne hp_not x₁.2.ne_root hv_not_x₁
      ⟨fun h ↦ (hpar_not_x₁ h).elim, fun h ↦ (x₁.2.ne_root (hBw.isAncestor_root_iff.mp h)).elim⟩
  have hbr₁ : ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
        ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = broomCountVal a₁ b₁ ∧
      ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeTotalOrder
        ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = broomTotVal a₁ b₁ := by
    have he0 : hbr₁_iso ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ =
        ⟨x₁.1, hBw.self_mem_sector rw₀ x₁.1⟩ := Subtype.ext rfl
    rw [hbr₁_iso.rootedSubtreeCount_eq _, hbr₁_iso.rootedSubtreeTotalOrder_eq _, he0,
      ← hf₁0, ← f₁.rootedSubtreeCount_eq, ← f₁.rootedSubtreeTotalOrder_eq]
    exact ⟨broomGraph_rootedSubtreeCount a₁ b₁, broomGraph_rootedSubtreeTotalOrder a₁ b₁⟩
  have hv_not_Cw : v ∉ Cw := fun hv_Cw ↦ by
    have hv_ch : hBw.IsChild rw₀ rw₀ v := (Set.Finite.mem_toFinset _).mp hv_Cw
    have hp1 := hBw.isAncestor_treeParent_of_isChild hv_ch
    rcases (hBw.isAncestor_iff_eq_or_isAncestor_treeParent hv_ne).mp
        (f₂ ⟨a₂ + b₂, by omega⟩).2 with h | hp
    · exact hv_not_x₂ h.symm
    · rw [hp1] at hp; exact x₂.2.ne_root (hBw.isAncestor_root_iff.mp hp)
  have hch_rw₀ : hHB.children rw₀ rw₀ = insert v (hBw.children rw₀ rw₀) := by
    have hv_not_ch : v ∉ hBw.children rw₀ rw₀ := fun h ↦
      hv_not_Cw ((Set.Finite.mem_toFinset _).mpr h)
    rw [IsTree.reattach_children_root_eq hBw hv_ne hp_not]
    simp only [↓reduceIte, Set.sdiff_singleton_eq_self hv_not_ch]
  have hsec_v_HB : hHB.sector rw₀ v = {v} :=
    (IsTree.reattach_sector_v₀ hBw hv_ne hp_not).trans hsec_v
  have hother : ∀ c ∈ Cw_rest,
      ∃ e : hHB.branchGraph rw₀ c ≃g hBw.branchGraph rw₀ c,
        e ⟨c, hHB.self_mem_sector rw₀ c⟩ = ⟨c, hBw.self_mem_sector rw₀ c⟩ := by
    intro c hc
    have hc_Cw : c ∈ Cw := by
      rw [← hpair] at hc; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    have hc' : hBw.IsChild rw₀ rw₀ c := (Set.Finite.mem_toFinset _).mp hc_Cw
    have hv_not_c : v ∉ hBw.sector rw₀ c :=
      not_mem_other_sector_of_pair hBw rfl hpair x₂.2 (Or.inr rfl) (f₂ ⟨a₂ + b₂, by omega⟩).2 hc
    have hpar_not_c : hBw.treeParent rw₀ v ∉ hBw.sector rw₀ c :=
      not_mem_other_sector_of_pair hBw rfl hpair x₂.2 (Or.inr rfl) hpar_v_in hc
    exact ⟨IsTree.reattachBranchGraphIso hBw hv_ne hp_not hc'.ne_root hv_not_c
      ⟨fun h ↦ (hpar_not_c h).elim, fun h ↦ (hc'.ne_root (hBw.isAncestor_root_iff.mp h)).elim⟩,
      Subtype.ext rfl⟩
  obtain ⟨H, hH, hiso_u, hch_u, hchr, hNw, ⟨hTotw, _⟩⟩ :=
    hG.lift_and_eval_broom_reattach r w hP₃ hS₃ x₁ x₂ hx_ne hpair hv_ne hp_not
      hbr₁.1 hbr₁.2 hother 2
      (Or.inr (Or.inr ⟨rfl, hv_not_Cw, hch_rw₀, hsec_v_HB, hbr₂.1, hbr₂.2⟩))
  simp only [Fin.reduceEq, ↓reduceIte] at hNw hTotw
  refine ⟨H, hH, hiso_u, hch_u, hchr, hNw, ?_⟩
  rw [hTotw, hNw]; ring

/-- Detach a singleton leaf child `x₂` (`a₂ = 0, b₂ = 0`) and attach it at the star center of
sibling broom child branch `x₁` inside `hG.branchGraph r w`. -/
theorem IsTree.broomBranch_detach_singleton_to_branch {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r w : V)
    {Cw_rest : Finset (hG.sector r w)} {P₃ S₃ : ℝ}
    (hP₃ : P₃ = ∏ c ∈ Cw_rest,
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (hS₃ : S₃ = ∑ c ∈ Cw_rest,
      (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeTotalOrder
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ) /
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (x₁ x₂ : (hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)
    (hx_ne : x₁ ≠ x₂)
    (hpair : (((Set.toFinite ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)).toFinset).erase x₁.1).erase x₂.1 = Cw_rest)
    (a₁ b₁ : ℕ)
    (f₁ : broomGraph a₁ b₁ ≃g (hG.isTree_branchGraph r w).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ x₁.1)
    (hf₁0 : f₁ ⟨0, by omega⟩ =
      ⟨x₁.1, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ x₁.1⟩)
    (f₂ : broomGraph 0 0 ≃g (hG.isTree_branchGraph r w).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ x₂.1)
    (hf₂0 : f₂ ⟨0, by omega⟩ =
      ⟨x₂.1, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩) :
    ∃ H : SimpleGraph V, ∃ hH : H.IsTree,
      (∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
        ∃ e : hH.branchGraph r u ≃g hG.branchGraph r u,
          e ⟨u, hH.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) ∧
      (∀ u : V, u ≠ r → u ∉ hG.sector r w → hH.children r u = hG.children r u) ∧
      (w ≠ r → hH.children r r = hG.children r r) ∧
      ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        P₃ * (1 + broomCountVal a₁ (b₁ + 1)) ∧
      ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1))) ∧
      (b₁ = 0 → ∀ k s : ℕ, k + 1 + s = Nat.card V → ∀ e : broomGraph k s ≃g H,
        e ⟨0, by omega⟩ = r → s ≤ 2) := by
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  let Cw := (Set.toFinite (hBw.children rw₀ rw₀)).toFinset
  let p₁ : hG.sector r w := (f₁ ⟨a₁, by omega⟩).1
  have hsec_x₂ : hBw.sector rw₀ x₂.1 = {x₂.1} := by
    have h0 := broom_leaf_sector_singleton hBw x₂.2 0 0 f₂ hf₂0
    have hv_eq : (f₂ ⟨0 + 0, by omega⟩).1 = x₂.1 := congrArg Subtype.val hf₂0
    rwa [hv_eq] at h0
  have hx₂_not_x₁ : x₂.1 ∉ hBw.sector rw₀ x₁.1 := fun hv ↦
    Set.disjoint_left.mp
      (hBw.disjoint_sector_of_isChild_ne x₂.2 x₁.2 (Subtype.coe_ne_coe.mpr hx_ne.symm))
      (hBw.self_mem_sector rw₀ x₂.1) hv
  have hp₁_not : ¬ hBw.IsAncestor rw₀ x₂.1 p₁ := by
    change p₁ ∉ hBw.sector rw₀ x₂.1; rw [hsec_x₂, Set.mem_singleton_iff]
    exact fun h ↦ hx₂_not_x₁ (h ▸ (f₁ ⟨a₁, by omega⟩).2)
  let hHB := IsTree.isTree_reattachGraph hBw x₂.2.ne_root hp₁_not
  obtain ⟨eb₁, heb₁0⟩ := IsTree.reattach_leaf_attach_broom hBw x₁.2 x₂.2.ne_root hsec_x₂
    hx₂_not_x₁ f₁ hf₁0
  have hbr₁ : ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
        ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = broomCountVal a₁ (b₁ + 1) ∧
      ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeTotalOrder
        ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = broomTotVal a₁ (b₁ + 1) := by
    rw [← heb₁0, ← eb₁.rootedSubtreeCount_eq, ← eb₁.rootedSubtreeTotalOrder_eq]
    exact ⟨broomGraph_rootedSubtreeCount a₁ (b₁ + 1),
      broomGraph_rootedSubtreeTotalOrder a₁ (b₁ + 1)⟩
  have hch_rw₀ : hHB.children rw₀ rw₀ = (hBw.children rw₀ rw₀) \ {x₂.1} := by
    have hp₁_ne : p₁ ≠ rw₀ := fun h ↦ by
      have hf := (f₁ ⟨a₁, by omega⟩).2
      change hBw.IsAncestor rw₀ x₁.1 p₁ at hf
      rw [h] at hf
      exact x₁.2.ne_root (hBw.isAncestor_root_iff.mp hf)
    rw [IsTree.reattach_children_root_eq hBw x₂.2.ne_root hp₁_not,
      ite_eq_right_iff.mpr (fun h ↦ (hp₁_ne h).elim)]
  have hother := other_branches_iso hBw rfl hpair x₂.2.ne_root hp₁_not
    (fun c hc ↦ not_mem_other_sector_of_pair hBw rfl hpair x₂.2 (Or.inr rfl)
      (hBw.self_mem_sector rw₀ x₂.1) hc)
    (fun c hc h ↦ by
      rw [hBw.isAncestor_treeParent_of_isChild x₂.2] at h
      have hc_Cw : c ∈ Cw := by
        rw [← hpair] at hc; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      exact ((Set.Finite.mem_toFinset _).mp hc_Cw).ne_root (hBw.isAncestor_root_iff.mp h))
    (fun c hc ↦ not_mem_other_sector_of_pair hBw rfl hpair x₁.2 (Or.inl rfl)
      (f₁ ⟨a₁, by omega⟩).2 hc)
  have hv₀_G : x₂.1.1 ≠ r := fun h ↦ by
    have hw_eq : w = r := (hG.isAncestor_root_iff (o := r)).mp
      (by simpa [h] using (x₂.1.2 : hG.IsAncestor r w x₂.1.1))
    exact x₂.2.ne_root (Subtype.ext (h.trans hw_eq.symm))
  have hp₁_G : ¬ hG.IsAncestor r x₂.1.1 p₁.1 := fun ha ↦ hp₁_not (by
    have hpath : ((hBw.uniquePath rw₀ p₁).map ⟨Subtype.val, fun h ↦ h⟩) =
        hG.uniquePath w p₁.1 :=
      hG.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
        (hBw.uniquePath_isPath _ _))
    have hmem : x₂.1.1 ∈ ((hG.uniquePath r w).append (hG.uniquePath w p₁.1)).support := by
      rw [hG.uniquePath_append_of_mem_support p₁.2]; exact ha
    rw [Walk.mem_support_append_iff, ← hpath, Walk.support_map, List.mem_map] at hmem
    rcases hmem with h1 | ⟨z, hz, hzv⟩
    · have hv_anc_w : hG.IsAncestor r x₂.1.1 w := h1
      have hw_anc_v : hG.IsAncestor r w x₂.1.1 := x₂.1.2
      exact absurd (Subtype.ext (hG.isAncestor_antisymm hv_anc_w hw_anc_v)) x₂.2.ne_root
    · cases Subtype.ext hzv; exact hz)
  obtain ⟨⟨e_lift, he_lift0⟩, hiso_u, hch_u, hchr⟩ :=
    hG.reattach_lift_branchGraph r w x₂.2.ne_root hp₁_not
  let H := IsTree.reattachGraph hG hv₀_G hp₁_G
  let hH := IsTree.isTree_reattachGraph hG hv₀_G hp₁_G
  let HB := IsTree.reattachGraph hBw x₂.2.ne_root hp₁_not
  let er_HB : (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w)
      x₂.2.ne_root hp₁_not).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩ ≃g HB :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hHB.isAncestor_root rw₀ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e_tot : hH.branchGraph r w ≃g HB := e_lift.trans er_HB
  have he_tot0 : e_tot ⟨w, hH.self_mem_sector r w⟩ = rw₀ := by
    dsimp [e_tot]; rw [he_lift0]; exact Subtype.ext rfl
  have hx₁_mem : x₁.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr x₁.2
  have hx₂_mem : x₂.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr x₂.2
  have hx₁_in : x₁.1 ∈ Cw.erase x₂.1 :=
    Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne, hx₁_mem⟩
  have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = Cw.erase x₂.1 := by
    ext z; simp [Cw, hch_rw₀]; tauto
  have hother_val : ∀ c ∈ Cw_rest,
      ((hHB.branchGraph rw₀ c).rootedSubtreeCount ⟨c, hHB.self_mem_sector rw₀ c⟩ : ℝ) =
        ((hBw.branchGraph rw₀ c).rootedSubtreeCount ⟨c, hBw.self_mem_sector rw₀ c⟩ : ℝ) ∧
      branchContrib (hHB.branchGraph rw₀ c) ⟨c, hHB.self_mem_sector rw₀ c⟩ =
        branchContrib (hBw.branchGraph rw₀ c) ⟨c, hBw.self_mem_sector rw₀ c⟩ := by
    intro c hc; obtain ⟨ec, hec0⟩ := hother c hc
    refine ⟨Nat.cast_inj.mpr (by rw [← hec0, ← ec.rootedSubtreeCount_eq]), ?_⟩
    simp only [branchContrib]
    rw [← hec0, ← ec.rootedSubtreeTotalOrder_eq, ← ec.rootedSubtreeCount_eq]
  have hNw : ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
      P₃ * (1 + broomCountVal a₁ (b₁ + 1)) := by
    have hNw_eq : ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        (HB.rootedSubtreeCount rw₀ : ℝ) :=
      Nat.cast_inj.mpr (by rw [← he_tot0, ← e_tot.rootedSubtreeCount_eq])
    have hprod := hHB.rootedSubtreeCount_eq_prod_children rw₀
    rw [hCw', ← Finset.mul_prod_erase (Cw.erase x₂.1) _ hx₁_in,
      Finset.erase_right_comm, hpair] at hprod
    have hcast : (HB.rootedSubtreeCount rw₀ : ℝ) =
        (1 + ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
          ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ)) *
        ∏ c ∈ Cw_rest,
          (1 + ((hHB.branchGraph rw₀ c).rootedSubtreeCount
            ⟨c, hHB.self_mem_sector rw₀ c⟩ : ℝ)) := by
      exact_mod_cast hprod
    rw [hNw_eq, hcast, hP₃, hbr₁.1,
      Finset.prod_congr rfl fun c hc ↦ by rw [(hother_val c hc).1]]
    ring
  have hTotw : ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
      ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) *
        (1 + S₃ + broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1))) := by
    have hNw_eq : ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        (HB.rootedSubtreeCount rw₀ : ℝ) :=
      Nat.cast_inj.mpr (by rw [← he_tot0, ← e_tot.rootedSubtreeCount_eq])
    have hTotw_eq : ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        (HB.rootedSubtreeTotalOrder rw₀ : ℝ) :=
      Nat.cast_inj.mpr (by rw [← he_tot0, ← e_tot.rootedSubtreeTotalOrder_eq])
    rw [hTotw_eq, hNw_eq, hS₃, hHB.rootedSubtreeTotalOrder_eq_mul_children rw₀]
    change (HB.rootedSubtreeCount rw₀ : ℝ) * (1 + ∑ c ∈ _,
      branchContrib (hHB.branchGraph rw₀ c) ⟨c, hHB.self_mem_sector rw₀ c⟩) = _
    congr 1
    rw [hCw', ← Finset.add_sum_erase (Cw.erase x₂.1) _ hx₁_in, Finset.erase_right_comm, hpair,
      Finset.sum_congr rfl fun c hc ↦ (hother_val c hc).2]
    simp only [branchContrib]
    rw [hbr₁.1, hbr₁.2]
    ring
  refine ⟨H, hH, hiso_u, hch_u, hchr, hNw, hTotw, ?_⟩
  · intro hb₁0 k s hk e he0
    by_contra hs3; push Not at hs3
    let u : V := e ⟨k, by omega⟩
    have hu_ch : ∀ j : Fin s, hH.IsChild r u (e ⟨k + 1 + j.1, by omega⟩) := by
      intro j
      have hbr : (isTree_broomGraph k s).IsChild ⟨0, by omega⟩ ⟨k, by omega⟩
          ⟨k + 1 + j.1, by omega⟩ := by
        refine ⟨?_, ?_⟩
        · rw [broomGraph_adj]
          exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))
        · have hp : (isTree_broomGraph k s).treeParent ⟨0, by omega⟩
              ⟨k + 1 + j.1, by omega⟩ = ⟨k, by omega⟩ := Fin.ext (by
                rw [broomGraph_treeParent_val k s ⟨k + 1 + j.1, by omega⟩ (by dsimp; omega)]
                exact Nat.min_eq_right (by dsimp; omega))
          exact hp ▸ (isTree_broomGraph k s).treeParent_isAncestor
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      have hmap : hH.IsChild (e ⟨0, by omega⟩) (e ⟨k, by omega⟩)
          (e ⟨k + 1 + j.1, by omega⟩) := by
        refine ⟨e.map_rel_iff.mpr hbr.adj, ?_⟩
        have hpath : ((isTree_broomGraph k s).uniquePath ⟨0, by omega⟩
            ⟨k + 1 + j.1, by omega⟩).map e.toHom =
            hH.uniquePath (e ⟨0, by omega⟩) (e ⟨k + 1 + j.1, by omega⟩) :=
          hH.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ e.injective h)
            ((isTree_broomGraph k s).uniquePath_isPath _ _))
        rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map]
        exact ⟨⟨k, by omega⟩, hbr.2, rfl⟩
      rwa [he0] at hmap
    have hu_no_grandchild : ∀ d z : V, hH.IsChild r u d → ¬ hH.IsChild r d z := by
      intro d z hud hdz
      have hpar_idx : ∀ a b : V, hH.IsChild r a b →
          (e.symm b).1 ≠ 0 ∧ min ((e.symm b).1 - 1) k = (e.symm a).1 := by
        intro a b hab
        have hbr : (isTree_broomGraph k s).IsChild ⟨0, by omega⟩ (e.symm a) (e.symm b) := by
          have h1 : hH.IsChild (e ⟨0, by omega⟩) (e (e.symm a)) (e (e.symm b)) := by
            rw [he0, e.apply_symm_apply, e.apply_symm_apply]; exact hab
          refine ⟨e.map_rel_iff.mp h1.adj, ?_⟩
          have hpath : ((isTree_broomGraph k s).uniquePath ⟨0, by omega⟩ (e.symm b)).map
              e.toHom = hH.uniquePath (e ⟨0, by omega⟩) (e (e.symm b)) :=
            hH.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ e.injective h)
              ((isTree_broomGraph k s).uniquePath_isPath _ _))
          have hmem := h1.2
          rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
          rcases hmem with ⟨x, hx, hxe⟩
          exact (e.injective hxe) ▸ hx
        have hb0 : (e.symm b).1 ≠ 0 := fun h0 ↦ hbr.ne_root (Fin.ext h0)
        have hp := congrArg Fin.val
          ((isTree_broomGraph k s).isAncestor_treeParent_of_isChild hbr)
        rw [broomGraph_treeParent_val k s (e.symm b) hb0] at hp
        exact ⟨hb0, hp⟩
      obtain ⟨hd0, hpd⟩ := hpar_idx u d hud
      obtain ⟨hz0, hpz⟩ := hpar_idx d z hdz
      have hu_eq : (e.symm u).1 = k := by dsimp [u]; simp
      omega
    have hand_anc : ∀ a b c : V, hH.IsChild r a b → hH.IsChild r b c → hH.IsAncestor r a u := by
      intro a b c hab hbc
      have hpar_idx : ∀ p q : V, hH.IsChild r p q →
          (e.symm q).1 ≠ 0 ∧ min ((e.symm q).1 - 1) k = (e.symm p).1 := by
        intro p q hpq
        have hbr : (isTree_broomGraph k s).IsChild ⟨0, by omega⟩ (e.symm p) (e.symm q) := by
          have h1 : hH.IsChild (e ⟨0, by omega⟩) (e (e.symm p)) (e (e.symm q)) := by
            rw [he0, e.apply_symm_apply, e.apply_symm_apply]; exact hpq
          refine ⟨e.map_rel_iff.mp h1.adj, ?_⟩
          have hpath : ((isTree_broomGraph k s).uniquePath ⟨0, by omega⟩ (e.symm q)).map
              e.toHom = hH.uniquePath (e ⟨0, by omega⟩) (e (e.symm q)) :=
            hH.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ e.injective h)
              ((isTree_broomGraph k s).uniquePath_isPath _ _))
          have hmem := h1.2
          rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
          rcases hmem with ⟨x, hx, hxe⟩
          exact (e.injective hxe) ▸ hx
        have hq0 : (e.symm q).1 ≠ 0 := fun h0 ↦ hbr.ne_root (Fin.ext h0)
        have hp := congrArg Fin.val
          ((isTree_broomGraph k s).isAncestor_treeParent_of_isChild hbr)
        rw [broomGraph_treeParent_val k s (e.symm q) hq0] at hp
        exact ⟨hq0, hp⟩
      obtain ⟨hb0, hpab⟩ := hpar_idx a b hab
      obtain ⟨hc0, hpbc⟩ := hpar_idx b c hbc
      have ha_lt : (e.symm a).1 < k := by omega
      have hbr_anc_idx : ∀ (d : ℕ) (idx : Fin (k + 1 + s)),
          idx.1 ≤ k → k - idx.1 = d →
          (isTree_broomGraph k s).IsAncestor ⟨0, by omega⟩ idx ⟨k, by omega⟩ := by
        intro d; induction d with
        | zero =>
          intro idx hik hd
          have hidx_eq : idx = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx_eq]; exact (isTree_broomGraph k s).self_mem_sector _ _
        | succ m ihm =>
          intro idx hik hd
          let nxt : Fin (k + 1 + s) := ⟨idx.1 + 1, by have := idx.2; omega⟩
          have hch_nxt : (isTree_broomGraph k s).IsChild ⟨0, by omega⟩ idx nxt := by
            have hp : (isTree_broomGraph k s).treeParent ⟨0, by omega⟩ nxt = idx :=
              Fin.ext (by
                rw [broomGraph_treeParent_val k s nxt (by dsimp [nxt]; omega)]
                dsimp [nxt]; exact Nat.min_eq_left (by omega))
            exact hp ▸ (isTree_broomGraph k s).isChild_treeParent
              (by intro h; have := congrArg Fin.val h; dsimp [nxt] at this; omega)
          exact (isTree_broomGraph k s).isAncestor_trans hch_nxt.2
            (ihm nxt (by simp [nxt]; omega) (by simp [nxt]; omega))
      have hbr_anc :
          (isTree_broomGraph k s).IsAncestor ⟨0, by omega⟩ (e.symm a) ⟨k, by omega⟩ :=
        hbr_anc_idx (k - (e.symm a).1) (e.symm a) (by omega) rfl
      have hu : u = e ⟨k, by omega⟩ := rfl
      suffices h : hH.IsAncestor (e ⟨0, by omega⟩) a (e ⟨k, by omega⟩) by rwa [he0, ← hu] at h
      have hpath : ((isTree_broomGraph k s).uniquePath ⟨0, by omega⟩ ⟨k, by omega⟩).map
          e.toHom = hH.uniquePath (e ⟨0, by omega⟩) (e ⟨k, by omega⟩) :=
        hH.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ e.injective h)
          ((isTree_broomGraph k s).uniquePath_isPath _ _))
      rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map]
      exact ⟨e.symm a, hbr_anc, e.apply_symm_apply a⟩
    let yx₁ : hH.sector r w := e_tot.symm x₁.1
    let v₁ : V := yx₁.1
    have hyx₁_eq : e_tot ⟨v₁, yx₁.2⟩ = x₁.1 := e_tot.apply_symm_apply x₁.1
    have hH_wv₁ : hH.IsChild r w v₁ := by
      have hch_x₁ : hHB.IsChild rw₀ rw₀ x₁.1 := by
        rw [← IsTree.mem_children_iff, hch_rw₀]
        exact ⟨x₁.2, fun h ↦ hx_ne (Subtype.ext h)⟩
      rw [← branchGraph_isChild_iff hH r w ⟨w, hH.self_mem_sector r w⟩ ⟨v₁, yx₁.2⟩]
      have hmap : hHB.IsChild (e_tot ⟨w, hH.self_mem_sector r w⟩)
          (e_tot ⟨w, hH.self_mem_sector r w⟩) (e_tot ⟨v₁, yx₁.2⟩) := by
        rw [he_tot0, hyx₁_eq]; exact hch_x₁
      refine ⟨e_tot.map_rel_iff.mp hmap.adj, ?_⟩
      have hpath : ((hH.isTree_branchGraph r w).uniquePath
          ⟨w, hH.self_mem_sector r w⟩ ⟨v₁, yx₁.2⟩).map e_tot.toHom =
          hHB.uniquePath (e_tot ⟨w, hH.self_mem_sector r w⟩) (e_tot ⟨v₁, yx₁.2⟩) :=
        hHB.uniquePath_eq_of_isPath
          (Walk.IsPath.map (fun _ _ h ↦ e_tot.injective h)
            ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
      have hmem := hmap.2
      rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨z, hz, hze⟩
      exact (e_tot.injective hze) ▸ hz
    have hH_v₁z : ∃ z : V, hH.IsChild r v₁ z := by
      let zB : hHB.sector rw₀ x₁.1 := eb₁ ⟨1, by omega⟩
      have hz_ch : hHB.IsChild rw₀ x₁.1 zB.1 := by
        rw [← branchGraph_isChild_iff hHB rw₀ x₁.1
          ⟨x₁.1, by exact hHB.self_mem_sector rw₀ x₁.1⟩ zB]
        have h1 : (isTree_broomGraph a₁ (b₁ + 1)).IsChild ⟨0, by omega⟩ ⟨0, by omega⟩
            ⟨1, by omega⟩ := by
          refine ⟨?_, (isTree_broomGraph a₁ (b₁ + 1)).isAncestor_root _ _⟩
          rw [broomGraph_adj]; by_cases ha0 : a₁ = 0
          · exact Or.inr (Or.inr (Or.inl ⟨ha0.symm, by dsimp; omega⟩))
          · exact Or.inl ⟨rfl, by dsimp; omega⟩
        have hmap : (hHB.isTree_branchGraph rw₀ x₁.1).IsChild
            (eb₁ ⟨0, by omega⟩) (eb₁ ⟨0, by omega⟩) (eb₁ ⟨1, by omega⟩) := by
          refine ⟨eb₁.map_rel_iff.mpr h1.adj, ?_⟩
          have hpath : ((isTree_broomGraph a₁ (b₁ + 1)).uniquePath ⟨0, by omega⟩ ⟨1, by omega⟩).map
              eb₁.toHom = (hHB.isTree_branchGraph rw₀ x₁.1).uniquePath
                (eb₁ ⟨0, by omega⟩) (eb₁ ⟨1, by omega⟩) :=
            (hHB.isTree_branchGraph rw₀ x₁.1).uniquePath_eq_of_isPath
              (Walk.IsPath.map (fun _ _ h ↦ eb₁.injective h)
                ((isTree_broomGraph a₁ (b₁ + 1)).uniquePath_isPath _ _))
          rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map]
          exact ⟨⟨0, by omega⟩, h1.2, rfl⟩
        rwa [heb₁0] at hmap
      let yzB : hH.sector r w := e_tot.symm zB.1
      have hyzB_eq : e_tot ⟨yzB.1, yzB.2⟩ = zB.1 := e_tot.apply_symm_apply zB.1
      refine ⟨yzB.1, ?_⟩
      rw [← branchGraph_isChild_iff hH r w ⟨v₁, yx₁.2⟩ ⟨yzB.1, yzB.2⟩]
      have hmap : hHB.IsChild (e_tot ⟨w, hH.self_mem_sector r w⟩)
          (e_tot ⟨v₁, yx₁.2⟩) (e_tot ⟨yzB.1, yzB.2⟩) := by
        rw [he_tot0, hyx₁_eq, hyzB_eq]; exact hz_ch
      refine ⟨e_tot.map_rel_iff.mp hmap.adj, ?_⟩
      have hpath : ((hH.isTree_branchGraph r w).uniquePath
          ⟨w, hH.self_mem_sector r w⟩ ⟨yzB.1, yzB.2⟩).map e_tot.toHom =
          hHB.uniquePath (e_tot ⟨w, hH.self_mem_sector r w⟩) (e_tot ⟨yzB.1, yzB.2⟩) :=
        hHB.uniquePath_eq_of_isPath
          (Walk.IsPath.map (fun _ _ h ↦ e_tot.injective h)
            ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
      have hmem := hmap.2
      rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
      rcases hmem with ⟨z, hz, hze⟩
      exact (e_tot.injective hze) ▸ hz
    obtain ⟨z₁, hz₁⟩ := hH_v₁z
    have hwu : hH.IsAncestor r w u := hand_anc w v₁ z₁ hH_wv₁ hz₁
    have huw : u ≠ w := fun h ↦
      hu_no_grandchild v₁ z₁ (Eq.subst (motive := fun x ↦ hH.IsChild r x v₁) h.symm hH_wv₁) hz₁
    have hH_broom : H.IsBroomTree r :=
      he0 ▸ (e.isBroomTree_iff ⟨0, by omega⟩).mp (isBroomTree_broomGraph k s)
    have hch_w_H : hH.children r w = {v₁} := by
      ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · by_contra hyx
        exact hH.not_isBroomTree_of_branch r w v₁ y z₁ hH_wv₁ hy (Ne.symm hyx) hz₁ hH_broom
      · rw [Set.mem_singleton_iff] at hy; exact hy ▸ hH_wv₁
    have huc₁ : hH.IsAncestor r v₁ u := by
      obtain ⟨c, hwc, hcu⟩ := (hH.mem_sector_ne_iff_existsUnique_child.mp ⟨hwu, huw⟩).exists
      rw [← IsTree.mem_children_iff, hch_w_H, Set.mem_singleton_iff] at hwc
      exact hwc ▸ hcu
    subst hb₁0
    let ep : broomGraph (a₁ + 1) 0 ≃g hH.branchGraph r v₁ :=
      (broomGraphOneIsoZero a₁).symm.trans (eb₁.trans
        { toFun := fun z ↦ ⟨(e_tot.symm z.1).1, by
            let yz : hH.sector r w := e_tot.symm z.1
            have hyz_eq : e_tot ⟨yz.1, yz.2⟩ = z.1 := e_tot.apply_symm_apply z.1
            have hpath : ((hH.isTree_branchGraph r w).uniquePath
                ⟨w, hH.self_mem_sector r w⟩ ⟨yz.1, yz.2⟩).map e_tot.toHom =
                hHB.uniquePath (e_tot ⟨w, hH.self_mem_sector r w⟩)
                  (e_tot ⟨yz.1, yz.2⟩) :=
              hHB.uniquePath_eq_of_isPath
                (Walk.IsPath.map (fun _ _ h ↦ e_tot.injective h)
                  ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
            have hmem : e_tot ⟨v₁, yx₁.2⟩ ∈
                (hHB.uniquePath (e_tot ⟨w, hH.self_mem_sector r w⟩)
                  (e_tot ⟨yz.1, yz.2⟩)).support := by
              rw [he_tot0, hyx₁_eq, hyz_eq]; exact z.2
            rw [← hpath, Walk.support_map, List.mem_map] at hmem
            rcases hmem with ⟨q, hq, hqe⟩
            have hq' : ⟨v₁, yx₁.2⟩ ∈ ((hH.isTree_branchGraph r w).uniquePath
                ⟨w, hH.self_mem_sector r w⟩ ⟨yz.1, yz.2⟩).support :=
              (e_tot.injective hqe) ▸ hq
            let emb : hH.branchGraph r w →g H := ⟨Subtype.val, fun h ↦ h⟩
            have hpath_w : ((hH.isTree_branchGraph r w).uniquePath
                ⟨w, hH.self_mem_sector r w⟩ ⟨yz.1, yz.2⟩).map emb =
                hH.uniquePath w yz.1 :=
              hH.uniquePath_eq_of_isPath
                (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
                  ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
            rw [IsTree.mem_sector_iff, IsTree.isAncestor_def,
              ← hH.uniquePath_append_of_mem_support yz.2, Walk.mem_support_append_iff,
              ← hpath_w, Walk.support_map, List.mem_map]
            exact Or.inr ⟨⟨v₁, yx₁.2⟩, hq', rfl⟩⟩
          invFun := fun y ↦
            let hy_H_sec : y.1 ∈ hH.sector r w := hH.isAncestor_trans hH_wv₁.2 y.2
            ⟨e_tot ⟨y.1, hy_H_sec⟩, by
              let emb : hH.branchGraph r w →g H := ⟨Subtype.val, fun h ↦ h⟩
              have hpath_w : ((hH.isTree_branchGraph r w).uniquePath
                  ⟨w, hH.self_mem_sector r w⟩ ⟨y.1, hy_H_sec⟩).map emb =
                  hH.uniquePath w y.1 :=
                hH.uniquePath_eq_of_isPath
                  (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
                    ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
              have hmem_r : v₁ ∈ (hH.uniquePath r y.1).support := y.2
              rw [← hH.uniquePath_append_of_mem_support hy_H_sec, Walk.mem_support_append_iff,
                ← hpath_w, Walk.support_map, List.mem_map] at hmem_r
              have hq' : ⟨v₁, yx₁.2⟩ ∈ ((hH.isTree_branchGraph r w).uniquePath
                  ⟨w, hH.self_mem_sector r w⟩ ⟨y.1, hy_H_sec⟩).support := by
                rcases hmem_r with h1 | ⟨q, hq, hqv⟩
                · have hvw : v₁ = w := hH.isAncestor_antisymm h1 hH_wv₁.2
                  have hadj_ww : H.Adj w w := (congrArg (H.Adj w) hvw).mp hH_wv₁.adj
                  exact absurd hadj_ww (H.loopless.irrefl w)
                · have hq_eq : q = ⟨v₁, yx₁.2⟩ := Subtype.ext hqv
                  exact hq_eq ▸ hq
              have hpath : ((hH.isTree_branchGraph r w).uniquePath
                  ⟨w, hH.self_mem_sector r w⟩ ⟨y.1, hy_H_sec⟩).map e_tot.toHom =
                  hHB.uniquePath (e_tot ⟨w, hH.self_mem_sector r w⟩)
                    (e_tot ⟨y.1, hy_H_sec⟩) :=
                hHB.uniquePath_eq_of_isPath
                  (Walk.IsPath.map (fun _ _ h ↦ e_tot.injective h)
                    ((hH.isTree_branchGraph r w).uniquePath_isPath _ _))
              have hmem : e_tot ⟨v₁, yx₁.2⟩ ∈
                  (hHB.uniquePath (e_tot ⟨w, hH.self_mem_sector r w⟩)
                    (e_tot ⟨y.1, hy_H_sec⟩)).support := by
                rw [← hpath, Walk.support_map, List.mem_map]; exact ⟨⟨v₁, yx₁.2⟩, hq', rfl⟩
              rw [he_tot0, hyx₁_eq] at hmem; exact hmem⟩
          left_inv := fun z ↦
            Subtype.ext (Subtype.ext (congrArg Subtype.val (e_tot.apply_symm_apply z.1)))
          right_inv := fun y ↦ Subtype.ext (congrArg (fun q : hH.sector r w ↦ q.1)
            (e_tot.symm_apply_apply ⟨y.1, hH.isAncestor_trans hH_wv₁.2 y.2⟩))
          map_rel_iff' := fun {_ _} ↦ e_tot.symm.map_rel_iff })
    have hep0 : ep ⟨0, by omega⟩ = ⟨v₁, hH.self_mem_sector r v₁⟩ := by
      apply Subtype.ext
      have h0 : (broomGraphOneIsoZero a₁).symm 0 = ⟨0, by omega⟩ := rfl
      dsimp [ep]; rw [h0, heb₁0]; rfl
    have hch_ep : ∀ j : Fin 3,
        let dj := e ⟨k + 1 + j.1, by omega⟩
        have hdj_sec : dj ∈ hH.sector r v₁ :=
          hH.isAncestor_trans huc₁ (hu_ch ⟨j.1, by omega⟩).2
        (ep.symm ⟨dj, hdj_sec⟩).1 ≠ 0 ∧
        min ((ep.symm ⟨dj, hdj_sec⟩).1 - 1) (a₁ + 1) = (ep.symm ⟨u, huc₁⟩).1 := by
      intro j dj hdj_sec
      have hch_sub : (hH.isTree_branchGraph r v₁).IsChild
          ⟨v₁, hH.self_mem_sector r v₁⟩ ⟨u, huc₁⟩ ⟨dj, hdj_sec⟩ :=
        (branchGraph_isChild_iff hH r v₁ _ _).mpr (hu_ch ⟨j.1, by omega⟩)
      have hbr : (isTree_broomGraph (a₁ + 1) 0).IsChild ⟨0, by omega⟩
          (ep.symm ⟨u, huc₁⟩) (ep.symm ⟨dj, hdj_sec⟩) := by
        have h1 : (hH.isTree_branchGraph r v₁).IsChild (ep ⟨0, by omega⟩)
            (ep (ep.symm ⟨u, huc₁⟩)) (ep (ep.symm ⟨dj, hdj_sec⟩)) := by
          rw [hep0, ep.apply_symm_apply, ep.apply_symm_apply]; exact hch_sub
        refine ⟨ep.map_rel_iff.mp h1.adj, ?_⟩
        have hpath : ((isTree_broomGraph (a₁ + 1) 0).uniquePath ⟨0, by omega⟩
            (ep.symm ⟨dj, hdj_sec⟩)).map ep.toHom =
            (hH.isTree_branchGraph r v₁).uniquePath (ep ⟨0, by omega⟩)
              (ep (ep.symm ⟨dj, hdj_sec⟩)) :=
          (hH.isTree_branchGraph r v₁).uniquePath_eq_of_isPath
            (Walk.IsPath.map (fun _ _ h ↦ ep.injective h)
              ((isTree_broomGraph (a₁ + 1) 0).uniquePath_isPath _ _))
        have hmem := h1.2
        rw [IsTree.isAncestor_def, ← hpath, Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨x, hx, hxe⟩; exact (ep.injective hxe) ▸ hx
      have h0 : (ep.symm ⟨dj, hdj_sec⟩).1 ≠ 0 := fun h ↦ hbr.ne_root (Fin.ext h)
      have hp := congrArg Fin.val
        ((isTree_broomGraph (a₁ + 1) 0).isAncestor_treeParent_of_isChild hbr)
      rw [broomGraph_treeParent_val (a₁ + 1) 0 _ h0] at hp; exact ⟨h0, hp⟩
    have hne : ∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ →
        (ep.symm ⟨e ⟨k + 1 + m₁.1, by omega⟩,
          hH.isAncestor_trans huc₁ (hu_ch ⟨m₁.1, by omega⟩).2⟩).1 ≠
        (ep.symm ⟨e ⟨k + 1 + m₂.1, by omega⟩,
          hH.isAncestor_trans huc₁ (hu_ch ⟨m₂.1, by omega⟩).2⟩).1 := fun m₁ m₂ hm h ↦
      hm (Fin.ext (by
        have := congrArg Fin.val (e.injective (Subtype.mk.inj (ep.symm.injective (Fin.ext h))))
        dsimp at this; omega))
    obtain ⟨h0_0, hp_0⟩ := hch_ep ⟨0, by omega⟩
    obtain ⟨h0_1, hp_1⟩ := hch_ep ⟨1, by omega⟩
    obtain ⟨h0_2, hp_2⟩ := hch_ep ⟨2, by omega⟩
    have hne01 := hne ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
    have hne02 := hne ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
    have hne12 := hne ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
    omega
end BroomBranchSurgery
end SimpleGraph
