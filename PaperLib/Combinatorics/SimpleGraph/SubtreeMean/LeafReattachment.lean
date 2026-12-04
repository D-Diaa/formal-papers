module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.BroomTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leaf-Reattachment Surgery and Branch Transformations

This module develops subtree-reattachment operations `SimpleGraph.IsTree.reattachGraph` on finite
rooted trees and analyzes how sectors, child branches, rooted subtree counts, and rooted total
subtree orders transform when detaching or reattaching leaves and sub-branches.

## Main declarations

- `SimpleGraph.IsTree.reattachParent`, `SimpleGraph.IsTree.reattachDepth`,
  `SimpleGraph.IsTree.reattach_depth_lt`, `SimpleGraph.IsTree.reattachGraph`,
  `SimpleGraph.IsTree.isTree_reattachGraph`, `SimpleGraph.IsTree.treeParent_reattachGraph`,
  `SimpleGraph.IsTree.reattach_adj_iff`
- `SimpleGraph.IsTree.reattach_sector_eq_of_not_mem`,
  `SimpleGraph.IsTree.reattachBranchGraphIso`,
  `SimpleGraph.IsTree.reattach_children_root_eq`, `SimpleGraph.IsTree.reattach_sector_v₀`,
  `SimpleGraph.IsTree.reattach_lift_branchGraph`
- `SimpleGraph.IsTree.reattach_leaf_attach_broom`,
  `SimpleGraph.IsTree.reattach_leaf_detach_broom`,
  `SimpleGraph.broomAugCountVal`, `SimpleGraph.broomAugTotVal`
-/

@[expose] public section

namespace SimpleGraph

section LeafReattachment

universe u
variable {V : Type u}

/-- Augmented rooted subtree count formula when attaching a branch of count `Nx` at the star
center of a broom branch `(a, b)`. -/
noncomputable def broomAugCountVal (a b : ℕ) (Nx : ℝ) : ℝ :=
  (a : ℝ) + (2 : ℝ) ^ b * (1 + Nx)

/-- Definitional expansion of `SimpleGraph.broomAugCountVal`. -/
theorem broomAugCountVal_def (a b : ℕ) (Nx : ℝ) :
    broomAugCountVal a b Nx = (a : ℝ) + (2 : ℝ) ^ b * (1 + Nx) := rfl

@[simp]
theorem broomAugCountVal_zero_left (b : ℕ) (Nx : ℝ) :
    broomAugCountVal 0 b Nx = (2 : ℝ) ^ b * (1 + Nx) := by
  rw [broomAugCountVal_def]; simp

/-- Augmented rooted subtree total-order formula when attaching a branch of count `Nx` and total
order `Totx` at the star center of a broom branch `(a, b)`. -/
noncomputable def broomAugTotVal (a b : ℕ) (Nx Totx : ℝ) : ℝ :=
  (a : ℝ) * ((a : ℝ) + 1) / 2 + (a : ℝ) * (2 : ℝ) ^ b * (1 + Nx) +
    ((b : ℝ) + 2) * (2 : ℝ) ^ b / 2 * (1 + Nx) + (2 : ℝ) ^ b * Totx

/-- Definitional expansion of `SimpleGraph.broomAugTotVal`. -/
theorem broomAugTotVal_def (a b : ℕ) (Nx Totx : ℝ) :
    broomAugTotVal a b Nx Totx =
      (a : ℝ) * ((a : ℝ) + 1) / 2 + (a : ℝ) * (2 : ℝ) ^ b * (1 + Nx) +
        ((b : ℝ) + 2) * (2 : ℝ) ^ b / 2 * (1 + Nx) + (2 : ℝ) ^ b * Totx := rfl

private def treeOfParent {W : Type*} (r₀ : W) (par : W → W)
    (hloopless : ∀ x : W, x ≠ r₀ → par x ≠ x) : SimpleGraph W where
  Adj x y := (x ≠ r₀ ∧ par x = y) ∨ (y ≠ r₀ ∧ par y = x)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨hxr, hp⟩ | ⟨hxr, hp⟩ <;> exact hloopless x hxr hp⟩

private theorem isTree_treeOfParent {W : Type*} [Finite W] (r₀ : W) (par : W → W)
    (depth : W → ℕ) (hpar : ∀ x : W, x ≠ r₀ → depth (par x) < depth x) :
    (treeOfParent r₀ par (fun x hxr hp ↦ by have := hpar x hxr; rw [hp] at this; omega)).IsTree :=
  isTree_of_parent _ r₀ depth par hpar (fun _ _ ↦ Iff.rfl)

private theorem treeParent_treeOfParent {W : Type*} (r₀ : W) (par : W → W)
    (depth : W → ℕ) (hpar : ∀ x : W, x ≠ r₀ → depth (par x) < depth x) :
    let F := treeOfParent r₀ par (fun x hxr hp ↦ by have := hpar x hxr; rw [hp] at this; omega)
    ∀ (hF : F.IsTree) (x : W), x ≠ r₀ → hF.treeParent r₀ x = par x := by
  intro F hF
  suffices h : ∀ (d : ℕ) (x : W), depth x = d → x ≠ r₀ → hF.treeParent r₀ x = par x from
    fun x hxr ↦ h (depth x) x rfl hxr
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx hxr
    have hadj : F.Adj x (par x) := Or.inl ⟨hxr, rfl⟩
    rcases (hF.adj_iff_isChild_or_isChild (o := r₀)).mp hadj with hc | hc
    · have hpx_eq : hF.treeParent r₀ (par x) = x := hF.isAncestor_treeParent_of_isChild hc
      have hpr : par x ≠ r₀ := by
        intro hpr0; rw [hpr0] at hpx_eq
        exact hxr (hpx_eq.symm.trans (hF.treeParent_root r₀))
      have hlt : depth (par x) < d := hx ▸ hpar x hxr
      have hip := ih (depth (par x)) hlt (par x) rfl hpr
      have hlt2 := hpar (par x) hpr
      rw [← hip, hpx_eq] at hlt2
      omega
    · exact hF.isAncestor_treeParent_of_isChild hc

/-- Parent function obtained by detaching `v₀` (and its subtree) and reattaching `v₀` as a
child of `p₀`. -/
noncomputable def IsTree.reattachParent {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    (hG : G.IsTree) (r₀ v₀ p₀ : W) : W → W :=
  Function.update (hG.treeParent r₀) v₀ p₀

/-- Definitional expansion of `IsTree.reattachParent`. -/
theorem IsTree.reattachParent_def {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    (hG : G.IsTree) (r₀ v₀ p₀ : W) :
    IsTree.reattachParent hG r₀ v₀ p₀ = Function.update (hG.treeParent r₀) v₀ p₀ := rfl

@[simp]
theorem IsTree.reattachParent_self {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    (hG : G.IsTree) (r₀ v₀ p₀ : W) :
    IsTree.reattachParent hG r₀ v₀ p₀ v₀ = p₀ := by
  rw [IsTree.reattachParent_def, Function.update_self]

@[simp]
theorem IsTree.reattachParent_of_ne {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    (hG : G.IsTree) (r₀ v₀ p₀ : W) {x : W} (hx : x ≠ v₀) :
    IsTree.reattachParent hG r₀ v₀ p₀ x = hG.treeParent r₀ x := by
  rw [IsTree.reattachParent_def, Function.update_of_ne hx]

/-- Modified depth function used to verify acyclicity of `reattachGraph`. -/
noncomputable def IsTree.reattachDepth {W : Type*} {G : SimpleGraph W}
    (hG : G.IsTree) (r₀ v₀ p₀ : W) (z : W) : ℕ := by
  classical
  exact if z ∈ hG.sector r₀ v₀ then G.dist r₀ p₀ + 1 + G.dist v₀ z else G.dist r₀ z

/-- Every non-root vertex strictly decreases in `reattachDepth` under `reattachParent`. -/
theorem IsTree.reattach_depth_lt {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    (hG : G.IsTree) {r₀ v₀ p₀ : W}
    (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) :
    ∀ x : W, x ≠ r₀ → IsTree.reattachDepth hG r₀ v₀ p₀ (IsTree.reattachParent hG r₀ v₀ p₀ x) <
      IsTree.reattachDepth hG r₀ v₀ p₀ x := by
  classical
  intro x hxr
  dsimp [reattachDepth, IsTree.reattachParent]
  by_cases hxv : x = v₀
  · subst hxv
    have hp_not : p₀ ∉ hG.sector r₀ x := hp₀
    have hx_mem : x ∈ hG.sector r₀ x := hG.self_mem_sector r₀ x
    rw [Function.update_self, ite_eq_right_iff.mpr (fun h ↦ (hp_not h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hx_mem).elim)]
    omega
  · rw [Function.update_of_ne hxv]
    have hsec_iff : hG.treeParent r₀ x ∈ hG.sector r₀ v₀ ↔ x ∈ hG.sector r₀ v₀ := by
      refine ⟨fun hp ↦ hG.isAncestor_trans hp (hG.treeParent_isAncestor hxr), fun hx ↦ ?_⟩
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hxr).mp hx with rfl | hp
      · exact (hxv rfl).elim
      · exact hp
    by_cases hx_sec : x ∈ hG.sector r₀ v₀
    · have hp_anc : hG.IsAncestor r₀ v₀ (hG.treeParent r₀ x) := hsec_iff.mpr hx_sec
      have hp_mem : hG.treeParent r₀ x ∈ hG.sector r₀ v₀ := hp_anc
      have hdist_eq : G.dist v₀ x = G.dist v₀ (hG.treeParent r₀ x) + 1 := by
        have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hx_sec
        have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hp_anc
        have hlen := hG.vertexLength_treeParent_add_one hxr
        rw [vertexLength_def, vertexLength_def] at hlen; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hp_mem).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hx_sec).elim)]
      omega
    · have hp_not : hG.treeParent r₀ x ∉ hG.sector r₀ v₀ := mt hsec_iff.mp hx_sec
      have hlen := hG.vertexLength_treeParent_add_one hxr
      rw [vertexLength_def, vertexLength_def] at hlen
      rw [ite_eq_right_iff.mpr (fun h ↦ (hp_not h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hx_sec h).elim)]
      omega

/-- The graph obtained from a rooted tree `(G, r₀)` by detaching `v₀` and reattaching it as a
child of `p₀`. -/
noncomputable def IsTree.reattachGraph {W : Type*} {G : SimpleGraph W} [DecidableEq W]
    (hG : G.IsTree) {r₀ v₀ p₀ : W}
    (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) : SimpleGraph W where
  Adj x y :=
    (x ≠ r₀ ∧ IsTree.reattachParent hG r₀ v₀ p₀ x = y) ∨
    (y ≠ r₀ ∧ IsTree.reattachParent hG r₀ v₀ p₀ y = x)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hxr, hp⟩ | ⟨hxr, hp⟩ <;>
      exact absurd (hp ▸ IsTree.reattach_depth_lt hG hv₀ hp₀ x hxr) (Nat.lt_irrefl _)⟩

/-- Subtree reattachment preserves the tree property. -/
theorem IsTree.isTree_reattachGraph {W : Type*} [Finite W] [DecidableEq W] {G : SimpleGraph W}
    (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) :
    (IsTree.reattachGraph hG hv₀ hp₀).IsTree :=
  isTree_treeOfParent r₀ _ (IsTree.reattachDepth hG r₀ v₀ p₀) (IsTree.reattach_depth_lt hG hv₀
      hp₀)

/-- The parent function of `reattachGraph` agrees with `reattachParent`. -/
theorem IsTree.treeParent_reattachGraph {W : Type*} [Finite W] [DecidableEq W] {G : SimpleGraph W}
    (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀)
    (x : W) (hxr : x ≠ r₀) :
    (IsTree.isTree_reattachGraph hG hv₀ hp₀).treeParent r₀ x = IsTree.reattachParent hG r₀ v₀ p₀
        x :=
  treeParent_treeOfParent r₀ _ (IsTree.reattachDepth hG r₀ v₀ p₀) (IsTree.reattach_depth_lt hG
      hv₀ hp₀) _ x hxr


/-- Explicit adjacency characterization of `reattachGraph`. -/
theorem IsTree.reattach_adj_iff {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) (x y : W) :
    (IsTree.reattachGraph hG hv₀ hp₀).Adj x y ↔
      (x ≠ r₀ ∧ (if x = v₀ then p₀ else hG.treeParent r₀ x) = y) ∨
      (y ≠ r₀ ∧ (if y = v₀ then p₀ else hG.treeParent r₀ y) = x) := by
  simp [IsTree.reattachGraph, IsTree.reattachParent, Function.update_apply]

/-- A sector not containing `v₀` is invariant under reattaching `v₀` when its entry status
is unchanged. -/
theorem IsTree.reattach_sector_eq_of_not_mem {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀)
    (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) {u : W} (hur : u ≠ r₀) (hvu : v₀ ∉ hG.sector r₀ u)
    (hiff : hG.treeParent r₀ v₀ ∈ hG.sector r₀ u ↔ p₀ ∈ hG.sector r₀ u) :
    (IsTree.isTree_reattachGraph hG hv₀ hp₀).sector r₀ u = hG.sector r₀ u := by
  let H := IsTree.reattachGraph hG hv₀ hp₀; let hH := IsTree.isTree_reattachGraph hG hv₀ hp₀
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · revert hz; induction hn : H.dist r₀ z generalizing z with
    | zero =>
      intro hz; have hzr : z = r₀ := (hH.connected.dist_eq_zero_iff.mp hn).symm
      exact (hur (hH.isAncestor_root_iff.mp (hzr ▸ hz))).elim
    | succ d ih =>
      intro hz; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
      rcases (hH.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hz with rfl | hp
      · exact hG.self_mem_sector r₀ u
      · have hp_G := ih (hH.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
        rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent] at hp_G
        by_cases hzv : z = v₀
        · subst hzv; rw [Function.update_self] at hp_G
          exact (hvu (hG.isAncestor_trans (hiff.mpr hp_G) (hG.treeParent_isAncestor hv₀))).elim
        · rw [Function.update_of_ne hzv] at hp_G
          exact hG.isAncestor_trans hp_G (hG.treeParent_isAncestor hzr)
  · revert hz; induction hn : G.dist r₀ z generalizing z with
    | zero =>
      intro hz; have hzr : z = r₀ := (hG.connected.dist_eq_zero_iff.mp hn).symm
      exact (hur (hG.isAncestor_root_iff.mp (hzr ▸ hz))).elim
    | succ d ih =>
      intro hz; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hz with rfl | hp
      · exact hH.self_mem_sector r₀ u
      · have hp_H := ih (hG.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
        have hzv : z ≠ v₀ := fun h ↦ hvu (h ▸ hz)
        have hp_eq : hH.treeParent r₀ z = hG.treeParent r₀ z := by
          rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent,
              Function.update_of_ne hzv]
        exact hH.isAncestor_trans hp_H (hp_eq ▸ hH.treeParent_isAncestor hzr)

/-- Isomorphism of child branch graphs unaffected by reattaching `v₀`. -/
def IsTree.reattachBranchGraphIso {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀)
    (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) {u : W} (hur : u ≠ r₀) (hvu : v₀ ∉ hG.sector r₀ u)
    (hiff : hG.treeParent r₀ v₀ ∈ hG.sector r₀ u ↔ p₀ ∈ hG.sector r₀ u) :
    (IsTree.isTree_reattachGraph hG hv₀ hp₀).branchGraph r₀ u ≃g hG.branchGraph r₀ u where
  toFun x := ⟨x.1, (IsTree.reattach_sector_eq_of_not_mem hG hv₀ hp₀ hur hvu hiff).subset x.2⟩
  invFun x := ⟨x.1, (IsTree.reattach_sector_eq_of_not_mem hG hv₀ hp₀ hur hvu hiff).symm.subset
      x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro a b
    have ha : a.1 ∈ hG.sector r₀ u :=
      (IsTree.reattach_sector_eq_of_not_mem hG hv₀ hp₀ hur hvu hiff).subset a.2
    have hb : b.1 ∈ hG.sector r₀ u :=
      (IsTree.reattach_sector_eq_of_not_mem hG hv₀ hp₀ hur hvu hiff).subset b.2
    have hav : a.1 ≠ v₀ := fun h ↦ hvu (h ▸ ha)
    have hbv : b.1 ≠ v₀ := fun h ↦ hvu (h ▸ hb)
    change G.Adj a.1 b.1 ↔ (IsTree.reattachGraph hG hv₀ hp₀).Adj a.1 b.1
    rw [reattach_adj_iff, hG.adj_iff_isChild_or_isChild (o := r₀)]
    simp only [hav, hbv, ↓reduceIte]
    have hch : ∀ x y : W, (x ≠ r₀ ∧ hG.treeParent r₀ x = y) ↔ hG.IsChild r₀ y x := fun x y ↦
      ⟨fun ⟨hxr, hp⟩ ↦ hp ▸ hG.isChild_treeParent hxr,
       fun hc ↦ ⟨hc.ne_root, hG.isAncestor_treeParent_of_isChild hc⟩⟩
    rw [hch a.1 b.1, hch b.1 a.1]; tauto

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

/-- The sector rooted at `v₀` is preserved under reattaching `v₀` to `p₀`. -/
theorem IsTree.reattach_sector_v₀ {W : Type*} [Finite W] [DecidableEq W] {G : SimpleGraph W}
    (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀) (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) :
    (IsTree.isTree_reattachGraph hG hv₀ hp₀).sector r₀ v₀ = hG.sector r₀ v₀ := by
  let H := IsTree.reattachGraph hG hv₀ hp₀; let hH := IsTree.isTree_reattachGraph hG hv₀ hp₀
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · revert hz; induction hn : H.dist r₀ z generalizing z with
    | zero =>
      intro hz; have hzr : z = r₀ := (hH.connected.dist_eq_zero_iff.mp hn).symm
      exact (hv₀ (hH.isAncestor_root_iff.mp (hzr ▸ hz))).elim
    | succ d ih =>
      intro hz; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
      rcases (hH.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hz with rfl | hp
      · exact hG.self_mem_sector r₀ v₀
      · have hp_G := ih (hH.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
        have hzv : z ≠ v₀ := fun h ↦ by
          rw [h, IsTree.treeParent_reattachGraph hG hv₀ hp₀ v₀ hv₀, IsTree.reattachParent,
            Function.update_self] at hp_G
          exact hp₀ hp_G
        rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent,
          Function.update_of_ne hzv] at hp_G
        exact hG.isAncestor_trans hp_G (hG.treeParent_isAncestor hzr)
  · revert hz; induction hn : G.dist r₀ z generalizing z with
    | zero =>
      intro hz; have hzr : z = r₀ := (hG.connected.dist_eq_zero_iff.mp hn).symm
      exact (hv₀ (hG.isAncestor_root_iff.mp (hzr ▸ hz))).elim
    | succ d ih =>
      intro hz; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hz with rfl | hp
      · exact hH.self_mem_sector r₀ v₀
      · have hp_H := ih (hG.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
        have hzv : z ≠ v₀ := fun h ↦ by
          rw [h] at hp
          have h1 := hG.isAncestor_antisymm (o := r₀) hp (hG.treeParent_isAncestor hv₀)
          have hadj := hG.adj_treeParent hv₀; rw [← h1] at hadj; exact G.loopless.irrefl v₀ hadj
        have hp_eq : hH.treeParent r₀ z = hG.treeParent r₀ z := by
          rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent,
              Function.update_of_ne hzv]
        exact hH.isAncestor_trans hp_H (hp_eq ▸ hH.treeParent_isAncestor hzr)

private theorem reattach_sector_insert_leaf {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ c₁ v₀ p₀ : W}
    (hc₁ : hG.IsChild r₀ r₀ c₁) (hv₀ : v₀ ≠ r₀) (hsec_v₀ : hG.sector r₀ v₀ = {v₀})
    (hv₀_not : v₀ ∉ hG.sector r₀ c₁) (hp₀_sec : p₀ ∈ hG.sector r₀ c₁) :
    have hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀ := by
      change p₀ ∉ hG.sector r₀ v₀; rw [hsec_v₀, Set.mem_singleton_iff]
      exact fun h ↦ hv₀_not (h ▸ hp₀_sec)
    (IsTree.isTree_reattachGraph hG hv₀ hp₀).sector r₀ c₁ = insert v₀ (hG.sector r₀ c₁) := by
  intro hp₀
  let H := IsTree.reattachGraph hG hv₀ hp₀; let hH := IsTree.isTree_reattachGraph hG hv₀ hp₀
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · revert hz; induction hn : H.dist r₀ z generalizing z with
    | zero =>
      intro hz; have hzr : z = r₀ := (hH.connected.dist_eq_zero_iff.mp hn).symm
      exact (hc₁.ne_root (hH.isAncestor_root_iff.mp (hzr ▸ hz))).elim
    | succ d ih =>
      intro hz; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
      rcases (hH.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp hz with rfl | hp
      · exact Or.inr (hG.self_mem_sector r₀ c₁)
      · have hp_mem := ih (hH.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
        rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent] at hp_mem
        by_cases hzv : z = v₀
        · exact Or.inl hzv
        · rw [Function.update_of_ne hzv] at hp_mem
          rcases hp_mem with hpv | hpc
          · have hanc_v : z ∈ hG.sector r₀ v₀ := hpv ▸ hG.treeParent_isAncestor hzr
            rw [hsec_v₀, Set.mem_singleton_iff] at hanc_v
            exact (hzv hanc_v).elim
          · exact Or.inr (hG.isAncestor_trans hpc (hG.treeParent_isAncestor hzr))
  · have hsub : ∀ y ∈ hG.sector r₀ c₁, y ∈ hH.sector r₀ c₁ := by
      intro y hy; revert hy; induction hn : G.dist r₀ y generalizing y with
      | zero =>
        intro h; have hyr : y = r₀ := (hG.connected.dist_eq_zero_iff.mp hn).symm
        exact (hc₁.ne_root (hG.isAncestor_root_iff.mp (hyr ▸ h))).elim
      | succ d ih =>
        intro h; have hyr : y ≠ r₀ := by rintro rfl; simp at hn
        rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp h with rfl | hp
        · exact hH.self_mem_sector r₀ c₁
        · have hp_H := ih (hG.treeParent r₀ y) (IsTree.dist_treeParent_eq hn hyr) hp
          have hyv : y ≠ v₀ := fun h' ↦ hv₀_not (h' ▸ h)
          have hp_eq : hH.treeParent r₀ y = hG.treeParent r₀ y := by
            rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ y hyr, IsTree.reattachParent,
                Function.update_of_ne hyv]
          exact hH.isAncestor_trans hp_H (hp_eq ▸ hH.treeParent_isAncestor hyr)
    rcases Set.mem_insert_iff.mp hz with hzv | hzG
    · rw [hzv]
      have hp_eq : hH.treeParent r₀ v₀ = p₀ := by
        rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ v₀ hv₀, IsTree.reattachParent,
            Function.update_self]
      have hz_anc : hH.IsAncestor r₀ p₀ v₀ := by
        have hpar := hH.treeParent_isAncestor hv₀; rwa [hp_eq] at hpar
      exact hH.isAncestor_trans (hsub p₀ hp₀_sec) hz_anc
    · exact hsub z hzG

/-- Attaching a singleton leaf `v₀` to the star center of a broom branch `(a₁, b₁)` produces a
broom branch `(a₁, b₁ + 1)`. -/
theorem IsTree.reattach_leaf_attach_broom {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ c₁ v₀ : W}
    (hc₁ : hG.IsChild r₀ r₀ c₁) (hv₀ : v₀ ≠ r₀) (hsec_v₀ : hG.sector r₀ v₀ = {v₀})
    (hv₀_not : v₀ ∉ hG.sector r₀ c₁)
    {a₁ b₁ : ℕ} (e₁ : broomGraph a₁ b₁ ≃g hG.branchGraph r₀ c₁)
    (he₁0 : e₁ ⟨0, by omega⟩ = ⟨c₁, hG.self_mem_sector r₀ c₁⟩) :
    let p₀ := (e₁ ⟨a₁, by omega⟩).1
    have hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀ := by
      change p₀ ∉ hG.sector r₀ v₀; rw [hsec_v₀, Set.mem_singleton_iff]
      exact fun h ↦ hv₀_not (h ▸ (e₁ ⟨a₁, by omega⟩).2)
    ∃ e : broomGraph a₁ (b₁ + 1) ≃g (IsTree.isTree_reattachGraph hG hv₀ hp₀).branchGraph r₀ c₁,
      e ⟨0, by omega⟩ = ⟨c₁, (IsTree.isTree_reattachGraph hG hv₀ hp₀).self_mem_sector r₀ c₁⟩ := by
  intro p₀ hp₀
  let hH := IsTree.isTree_reattachGraph hG hv₀ hp₀
  have hsec_eq : hH.sector r₀ c₁ = insert v₀ (hG.sector r₀ c₁) :=
    reattach_sector_insert_leaf hG hc₁ hv₀ hsec_v₀ hv₀_not (e₁ ⟨a₁, by omega⟩).2
  let f : Fin (a₁ + 1 + (b₁ + 1)) → hH.sector r₀ c₁ := fun i ↦
    if hi : i.1 < a₁ + 1 + b₁ then
      ⟨(e₁ ⟨i.1, hi⟩).1, hsec_eq ▸ Set.mem_insert_of_mem v₀ (e₁ ⟨i.1, hi⟩).2⟩
    else ⟨v₀, hsec_eq ▸ Set.mem_insert v₀ _⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩
    · dsimp [f] at hij; split_ifs at hij with hi hj hj
      · exact Fin.ext (Fin.mk.inj (e₁.injective (Subtype.ext (Subtype.mk.inj hij))))
      · exact absurd ((Subtype.mk.inj hij) ▸ (e₁ ⟨i.1, hi⟩).2) hv₀_not
      · exact absurd ((Subtype.mk.inj hij).symm ▸ (e₁ ⟨j.1, hj⟩).2) hv₀_not
      · exact Fin.ext (by omega)
    · have hx_in : x.1 ∈ insert v₀ (hG.sector r₀ c₁) := hsec_eq ▸ x.2
      rcases Set.mem_insert_iff.mp hx_in with hxv | hxG
      · refine ⟨⟨a₁ + 1 + b₁, by omega⟩, Subtype.ext ?_⟩
        dsimp [f]; split_ifs with h
        · omega
        · exact hxv.symm
      · let j := e₁.symm ⟨x.1, hxG⟩
        refine ⟨⟨j.1, by omega⟩, ?_⟩
        dsimp [f]; split_ifs with h
        · apply Subtype.ext; dsimp only
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨x.1, hxG⟩)
        · exact absurd j.2 h
  have hf0 : f ⟨0, by omega⟩ = ⟨c₁, hH.self_mem_sector r₀ c₁⟩ := by
    dsimp only [f]; split_ifs with h
    · rw [Subtype.mk.injEq]; exact congrArg Subtype.val he₁0
    · omega
  refine ⟨broomGraphIsoOfTreeParent (hH.isTree_branchGraph r₀ c₁)
    ⟨c₁, hH.self_mem_sector r₀ c₁⟩ a₁ (b₁ + 1) (Equiv.ofBijective f hf_bij) hf0
    fun i hi0 ↦ ?_, hf0⟩
  have hfc_ne : (f i).1 ≠ c₁ := fun h ↦
    (fun h0 : i = ⟨0, by omega⟩ ↦ hi0 (congrArg Fin.val h0))
      (hf_bij.1 ((Subtype.ext h).trans hf0.symm))
  apply Subtype.ext
  change ((hH.isTree_branchGraph r₀ c₁).treeParent ⟨c₁, hH.self_mem_sector r₀ c₁⟩ (f i)).1 = _
  rw [branchGraph_treeParent_val hH r₀ c₁ (f i) hfc_ne]
  have hfi_r : (f i).1 ≠ r₀ := fun h ↦ hc₁.ne_root
    ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using ((f i).2 : hH.IsAncestor r₀ c₁ (f
        i).1)))
  rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ (f i).1 hfi_r, IsTree.reattachParent]
  dsimp [f]; split_ifs with hi hmin
  · have hne_v : (e₁ ⟨i.1, hi⟩).1 ≠ v₀ := fun h ↦ hv₀_not (h ▸ (e₁ ⟨i.1, hi⟩).2)
    rw [Function.update_of_ne hne_v, iso_branchGraph_treeParent_val hG e₁ he₁0 ⟨i.1, hi⟩ hi0]
  · omega
  · rw [Function.update_self]; dsimp [p₀]; congr 2; ext; dsimp; omega
  · omega

/-- Detaching the last vertex from a nontrivial broom branch `(a₁, b₁)` leaves a broom
branch `(a₁', b₁')`. -/
theorem IsTree.reattach_leaf_detach_broom {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ c₁ p₀ : W}
    (hc₁ : hG.IsChild r₀ r₀ c₁) {a₁ b₁ : ℕ} (hab : 1 ≤ a₁ + b₁)
    (e₁ : broomGraph a₁ b₁ ≃g hG.branchGraph r₀ c₁)
    (he₁0 : e₁ ⟨0, by omega⟩ = ⟨c₁, hG.self_mem_sector r₀ c₁⟩)
    (hp₀_not : p₀ ∉ hG.sector r₀ c₁) :
    have hv₀ : (e₁ ⟨a₁ + b₁, by omega⟩).1 ≠ r₀ := fun h ↦ hc₁.ne_root
      ((hG.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using (e₁ ⟨a₁ + b₁, by omega⟩).2))
    have hp₀ : ¬ hG.IsAncestor r₀ (e₁ ⟨a₁ + b₁, by omega⟩).1 p₀ := by
      intro ha
      have hsec_v₀ : hG.sector r₀ (e₁ ⟨a₁ + b₁, by omega⟩).1 = {(e₁ ⟨a₁ + b₁, by omega⟩).1} := by
        refine sector_singleton_of_no_child hG hv₀ fun z hzr hp ↦ ?_
        have hz_sec : z ∈ hG.sector r₀ c₁ :=
          hG.isAncestor_trans (hp ▸ (e₁ ⟨a₁ + b₁, by omega⟩).2) (hG.treeParent_isAncestor hzr)
        let j := e₁.symm ⟨z, hz_sec⟩
        have hj_eq : (e₁ j).1 = z := congrArg Subtype.val (e₁.apply_symm_apply ⟨z, hz_sec⟩)
        have hj0 : j.1 ≠ 0 := fun h0 ↦ by
          have hzc : z = c₁ := hj_eq.symm.trans
            (congrArg Subtype.val ((congrArg e₁ (Fin.ext h0)).trans he₁0))
          have hpc := hG.isAncestor_treeParent_of_isChild hc₁
          rw [hzc] at hp; rw [hp] at hpc; exact hv₀ hpc
        have hpj := iso_branchGraph_treeParent_val hG e₁ he₁0 j hj0
        rw [hj_eq, hp] at hpj
        have hidx := congrArg Fin.val (e₁.injective (Subtype.ext hpj))
        dsimp at hidx; omega
      change p₀ ∈ hG.sector r₀ (e₁ ⟨a₁ + b₁, by omega⟩).1 at ha
      rw [hsec_v₀, Set.mem_singleton_iff] at ha
      exact hp₀_not (ha ▸ (e₁ ⟨a₁ + b₁, by omega⟩).2)
    let a₁' := if b₁ = 0 then a₁ - 1 else a₁
    let b₁' := if b₁ = 0 then 0 else b₁ - 1
    ∃ e : broomGraph a₁' b₁' ≃g (IsTree.isTree_reattachGraph hG hv₀ hp₀).branchGraph r₀ c₁,
      e ⟨0, by omega⟩ = ⟨c₁, (IsTree.isTree_reattachGraph hG hv₀ hp₀).self_mem_sector r₀ c₁⟩ := by
  intro hv₀ hp₀ a₁' b₁'
  let v₀ := (e₁ ⟨a₁ + b₁, by omega⟩).1
  have hsec_v₀ : hG.sector r₀ v₀ = {v₀} := by
    refine sector_singleton_of_no_child hG hv₀ fun z hzr hp ↦ ?_
    have hz_sec : z ∈ hG.sector r₀ c₁ :=
      hG.isAncestor_trans (hp ▸ (e₁ ⟨a₁ + b₁, by omega⟩).2) (hG.treeParent_isAncestor hzr)
    let j := e₁.symm ⟨z, hz_sec⟩
    have hj_eq : (e₁ j).1 = z := congrArg Subtype.val (e₁.apply_symm_apply ⟨z, hz_sec⟩)
    have hj0 : j.1 ≠ 0 := fun h0 ↦ by
      have hzc : z = c₁ := hj_eq.symm.trans
        (congrArg Subtype.val ((congrArg e₁ (Fin.ext h0)).trans he₁0))
      have hpc := hG.isAncestor_treeParent_of_isChild hc₁
      rw [hzc] at hp; rw [hp] at hpc; exact hv₀ hpc
    have hpj := iso_branchGraph_treeParent_val hG e₁ he₁0 j hj0
    rw [hj_eq, hp] at hpj
    have hidx := congrArg Fin.val (e₁.injective (Subtype.ext hpj))
    dsimp at hidx; omega
  let H := IsTree.reattachGraph hG hv₀ hp₀; let hH := IsTree.isTree_reattachGraph hG hv₀ hp₀
  have hv₀_c₁ : v₀ ≠ c₁ := fun h ↦ by
    have h0 := congrArg Fin.val (e₁.injective (Subtype.ext (h.trans (congrArg Subtype.val
        he₁0).symm)))
    dsimp at h0; omega
  have hsec_eq : hH.sector r₀ c₁ = (hG.sector r₀ c₁) \ {v₀} := by
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · revert hz; induction hn : H.dist r₀ z generalizing z with
      | zero =>
        intro h; have hzr : z = r₀ := (hH.connected.dist_eq_zero_iff.mp hn).symm
        exact (hc₁.ne_root (hH.isAncestor_root_iff.mp (hzr ▸ h))).elim
      | succ d ih =>
        intro h; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
        rcases (hH.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp h with rfl | hp
        · exact ⟨hG.self_mem_sector r₀ c₁, hv₀_c₁.symm⟩
        · obtain ⟨hp_sec, _⟩ := ih (hH.treeParent r₀ z) (IsTree.dist_treeParent_eq hn hzr) hp
          rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent] at hp_sec
          by_cases hzv : z = v₀
          · subst hzv; rw [Function.update_self] at hp_sec; exact (hp₀_not hp_sec).elim
          · rw [Function.update_of_ne hzv] at hp_sec
            exact ⟨hG.isAncestor_trans hp_sec (hG.treeParent_isAncestor hzr), hzv⟩
    · obtain ⟨hzG, hzv⟩ := hz
      revert hzG; induction hn : G.dist r₀ z generalizing z with
      | zero =>
        intro h; have hzr : z = r₀ := (hG.connected.dist_eq_zero_iff.mp hn).symm
        exact (hc₁.ne_root (hG.isAncestor_root_iff.mp (hzr ▸ h))).elim
      | succ d ih =>
        intro h; have hzr : z ≠ r₀ := by rintro rfl; simp at hn
        rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp h with rfl | hp
        · exact hH.self_mem_sector r₀ c₁
        · have hp_ne_v : hG.treeParent r₀ z ≠ v₀ := fun h' ↦ by
            have hz_in : z ∈ hG.sector r₀ v₀ := h' ▸ hG.treeParent_isAncestor hzr
            rw [hsec_v₀, Set.mem_singleton_iff] at hz_in; exact hzv hz_in
          have hp_H := ih (hG.treeParent r₀ z) (Set.notMem_singleton_iff.mpr hp_ne_v)
            (hG.dist_treeParent_eq hn hzr) hp
          have hp_eq : hH.treeParent r₀ z = hG.treeParent r₀ z := by
            rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ z hzr, IsTree.reattachParent,
                Function.update_of_ne hzv]
          exact hH.isAncestor_trans hp_H (hp_eq ▸ hH.treeParent_isAncestor hzr)
  have hlen_eq : a₁' + 1 + b₁' = a₁ + b₁ := by dsimp [a₁', b₁']; split_ifs <;> omega
  let f : Fin (a₁' + 1 + b₁') → hH.sector r₀ c₁ := fun i ↦
    ⟨(e₁ ⟨i.1, by omega⟩).1, hsec_eq ▸ Set.mem_sdiff_singleton.mpr ⟨(e₁ ⟨i.1, by omega⟩).2, fun h
        ↦ by
      have hidx := congrArg Fin.val (e₁.injective (Subtype.ext h)); dsimp at hidx; omega⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ Fin.ext (Fin.mk.inj (e₁.injective (Subtype.ext (Subtype.mk.inj hij)))),
      fun x ↦ ?_⟩
    have hx_diff : x.1 ∈ (hG.sector r₀ c₁) \ {v₀} := hsec_eq ▸ x.2
    obtain ⟨hxG, hxv⟩ := hx_diff
    let j := e₁.symm ⟨x.1, hxG⟩
    have hj_eq : (e₁ j).1 = x.1 := congrArg Subtype.val (e₁.apply_symm_apply ⟨x.1, hxG⟩)
    have hj_lt : j.1 < a₁ + b₁ := by
      have hj_ne : j.1 ≠ a₁ + b₁ := fun h ↦ hxv (hj_eq.symm.trans
        (congrArg Subtype.val (congrArg e₁ (Fin.ext h))))
      omega
    refine ⟨⟨j.1, by omega⟩, Subtype.ext hj_eq⟩
  have hf0 : f ⟨0, by omega⟩ = ⟨c₁, hH.self_mem_sector r₀ c₁⟩ := by
    have h0 : (e₁ 0).1 = c₁ := congrArg Subtype.val he₁0
    dsimp [f]; exact Subtype.ext h0
  refine ⟨broomGraphIsoOfTreeParent (hH.isTree_branchGraph r₀ c₁)
    ⟨c₁, hH.self_mem_sector r₀ c₁⟩ a₁' b₁' (Equiv.ofBijective f hf_bij) hf0
    fun i hi0 ↦ ?_, hf0⟩
  have hfc_ne : (f i).1 ≠ c₁ := fun h ↦
    (fun h0 : i = ⟨0, by omega⟩ ↦ hi0 (congrArg Fin.val h0))
      (hf_bij.1 ((Subtype.ext h).trans hf0.symm))
  apply Subtype.ext
  change ((hH.isTree_branchGraph r₀ c₁).treeParent ⟨c₁, hH.self_mem_sector r₀ c₁⟩ (f i)).1 = _
  rw [branchGraph_treeParent_val hH r₀ c₁ (f i) hfc_ne]
  have hfi_r : (f i).1 ≠ r₀ := fun h ↦ hc₁.ne_root
    ((hH.isAncestor_root_iff (o := r₀)).mp (by simpa [h] using ((f i).2 : hH.IsAncestor r₀ c₁ (f
        i).1)))
  have hfi_v : (f i).1 ≠ v₀ := (Set.mem_sdiff_singleton.mp (by rw [← hsec_eq]; exact (f i).2)).2
  rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ (f i).1 hfi_r, IsTree.reattachParent,
    Function.update_of_ne hfi_v, iso_branchGraph_treeParent_val hG e₁ he₁0 ⟨i.1, by omega⟩ hi0]
  congr 2; ext; dsimp [a₁', b₁']; split_ifs <;> omega

/-- Effect of reattaching `v₀` on the root children set when `p₀ ≠ r₀`. -/
theorem IsTree.reattach_children_root_eq {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) {r₀ v₀ p₀ : W} (hv₀ : v₀ ≠ r₀)
    (hp₀ : ¬ hG.IsAncestor r₀ v₀ p₀) :
    (IsTree.isTree_reattachGraph hG hv₀ hp₀).children r₀ r₀ =
      if p₀ = r₀ then insert v₀ ((hG.children r₀ r₀) \ {v₀})
      else (hG.children r₀ r₀) \ {v₀} := by
  let H := IsTree.reattachGraph hG hv₀ hp₀; let hH := IsTree.isTree_reattachGraph hG hv₀ hp₀
  ext x
  have hiff_H : x ∈ hH.children r₀ r₀ ↔ x ≠ r₀ ∧ hH.treeParent r₀ x = r₀ := by
    rw [IsTree.mem_children_iff, IsTree.isChild_def]
    exact ⟨fun ⟨hadj, _⟩ ↦ ⟨fun h ↦ H.loopless.irrefl r₀ (by rwa [h] at hadj),
        hH.isAncestor_treeParent_of_isChild ⟨hadj, hH.isAncestor_root r₀ x⟩⟩,
      fun ⟨hxr, hp⟩ ↦ ⟨by have hadj := hH.adj_treeParent hxr; rwa [hp] at hadj,
        hH.isAncestor_root r₀ x⟩⟩
  have hiff_G : x ∈ hG.children r₀ r₀ ↔ x ≠ r₀ ∧ hG.treeParent r₀ x = r₀ := by
    rw [IsTree.mem_children_iff, IsTree.isChild_def]
    exact ⟨fun ⟨hadj, _⟩ ↦ ⟨fun h ↦ G.loopless.irrefl r₀ (by rwa [h] at hadj),
        hG.isAncestor_treeParent_of_isChild ⟨hadj, hG.isAncestor_root r₀ x⟩⟩,
      fun ⟨hxr, hp⟩ ↦ ⟨by have hadj := hG.adj_treeParent hxr; rwa [hp] at hadj,
        hG.isAncestor_root r₀ x⟩⟩
  rw [hiff_H]; split_ifs with hpr
  · simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, hiff_G]
    by_cases hxr : x = r₀
    · simp [hxr, hv₀.symm]
    · rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ x hxr, IsTree.reattachParent]
      by_cases hxv : x = v₀
      · simp [hxv, hv₀, hpr]
      · simp [hxv, hxr]
  · simp only [Set.mem_sdiff, Set.mem_singleton_iff, hiff_G]
    by_cases hxr : x = r₀
    · simp [hxr]
    · rw [IsTree.treeParent_reattachGraph hG hv₀ hp₀ x hxr, IsTree.reattachParent]
      by_cases hxv : x = v₀
      · simp [hxv, hpr]
      · simp [hxv, hxr]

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


/-- Lifting a subtree reattachment inside a branch `G.branchGraph r w` to the ambient tree
`G`. -/
theorem IsTree.reattach_lift_branchGraph {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) (r w : W)
    {v₀ p₀ : hG.sector r w} (hv₀ : v₀ ≠ ⟨w, hG.self_mem_sector r w⟩)
    (hp₀ : ¬ (hG.isTree_branchGraph r w).IsAncestor ⟨w, hG.self_mem_sector r w⟩ v₀ p₀) :
    have hv₀_G : v₀.1 ≠ r := fun h ↦ by
      have hw_eq : w = r := (hG.isAncestor_root_iff (o := r)).mp (by simpa [h] using (v₀.2 :
          hG.IsAncestor r w v₀.1))
      exact hv₀ (Subtype.ext (h.trans hw_eq.symm))
    have hp₀_G : ¬ hG.IsAncestor r v₀.1 p₀.1 := fun ha ↦ hp₀ (by
      have hpath : (((hG.isTree_branchGraph r w).uniquePath ⟨w, hG.self_mem_sector r w⟩ p₀).map
          ⟨Subtype.val, fun h ↦ h⟩) = hG.uniquePath w p₀.1 :=
        hG.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
          ((hG.isTree_branchGraph r w).uniquePath_isPath _ _))
      have hmem : v₀.1 ∈ ((hG.uniquePath r w).append (hG.uniquePath w p₀.1)).support := by
        rw [hG.uniquePath_append_of_mem_support p₀.2]; exact ha
      rw [Walk.mem_support_append_iff, ← hpath, Walk.support_map, List.mem_map] at hmem
      rcases hmem with h1 | ⟨z, hz, hzv⟩
      · have h1' : hG.IsAncestor r v₀.1 w := h1
        exact absurd (Subtype.ext (hG.isAncestor_antisymm (o := r) h1' (hG.mem_sector_iff.mp v₀.2)))
          hv₀
      · cases Subtype.ext hzv; exact hz)
    let hH := IsTree.isTree_reattachGraph hG hv₀_G hp₀_G
    (∃ e : hH.branchGraph r w ≃g
      (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩,
      e ⟨w, hH.self_mem_sector r w⟩ =
        ⟨⟨w, hG.self_mem_sector r w⟩,
          (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
            ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩⟩) ∧
    (∀ u : W, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
      ∃ e : hH.branchGraph r u ≃g hG.branchGraph r u,
        e ⟨u, hH.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) ∧
    (∀ u : W, u ≠ r → u ∉ hG.sector r w → hH.children r u = hG.children r u) ∧
    (w ≠ r → hH.children r r = hG.children r r) := by
  intro hv₀_G hp₀_G hH
  let H := IsTree.reattachGraph hG hv₀_G hp₀_G
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  let HB := IsTree.reattachGraph hBw hv₀ hp₀; let hHB := IsTree.isTree_reattachGraph hBw hv₀ hp₀
  have hpar_val : ∀ z : hG.sector r w, z ≠ rw₀ →
      (hHB.treeParent rw₀ z).1 = hH.treeParent r z.1 := by
    intro z hzr
    have hzr_G : z.1 ≠ r := fun h ↦ by
      have hw_eq : w = r := (hG.isAncestor_root_iff (o := r)).mp (by simpa [h] using (z.2 :
          hG.IsAncestor r w z.1))
      exact hzr (Subtype.ext (h.trans hw_eq.symm))
    rw [IsTree.treeParent_reattachGraph hBw hv₀ hp₀ z hzr, IsTree.reattachParent,
      IsTree.treeParent_reattachGraph hG hv₀_G hp₀_G z.1 hzr_G, IsTree.reattachParent]
    by_cases hzv : z = v₀
    · subst hzv; simp
    · have hzv_G : z.1 ≠ v₀.1 := fun h ↦ hzv (Subtype.ext h)
      rw [Function.update_of_ne hzv, Function.update_of_ne hzv_G,
        branchGraph_treeParent_val hG r w z (fun h ↦ hzr (Subtype.ext h))]
  have hsec_w : hH.sector r w = hG.sector r w := by
    by_cases hwr : w = r
    · subst hwr; ext z; simp
    · ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · revert hz; induction hn : H.dist r z generalizing z with
        | zero =>
          intro h; have hzr : z = r := (hH.connected.dist_eq_zero_iff.mp hn).symm
          exact (hwr (hH.isAncestor_root_iff.mp (hzr ▸ h))).elim
        | succ d ih =>
          intro h; have hzr : z ≠ r := by rintro rfl; simp at hn
          rcases (hH.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp h with rfl | hp
          · exact hG.self_mem_sector r w
          · have hp_G := ih (hH.treeParent r z) (IsTree.dist_treeParent_eq hn hzr) hp
            rw [IsTree.treeParent_reattachGraph hG hv₀_G hp₀_G z hzr, IsTree.reattachParent]
              at hp_G
            by_cases hzv : z = v₀.1
            · exact hzv ▸ v₀.2
            · rw [Function.update_of_ne hzv] at hp_G
              exact hG.isAncestor_trans hp_G (hG.treeParent_isAncestor hzr)
      · suffices hsub : ∀ y : hG.sector r w, y.1 ∈ hH.sector r w from hsub ⟨z, hz⟩
        intro y; induction hn : HB.dist rw₀ y generalizing y with
        | zero =>
          have hyw : y = rw₀ := (hHB.connected.dist_eq_zero_iff.mp hn).symm
          rw [hyw]; exact hH.self_mem_sector r w
        | succ d ih =>
          have hyw : y ≠ rw₀ := by rintro rfl; simp at hn
          have hyr : y.1 ≠ r := fun h ↦ by
            have hw_eq : w = r := (hG.isAncestor_root_iff (o := r)).mp (by simpa [h] using (y.2 :
                hG.IsAncestor r w y.1))
            exact hyw (Subtype.ext (h.trans hw_eq.symm))
          have hp_H := ih (hHB.treeParent rw₀ y) (IsTree.dist_treeParent_eq hn hyw)
          rw [hpar_val y hyw] at hp_H
          exact hH.isAncestor_trans hp_H (hH.treeParent_isAncestor hyr)
  have hnot_anc_mem : ∀ {u y : W}, u ≠ r → y ∈ hG.sector r u → ¬ hG.IsAncestor r v₀.1 y →
      y ∈ hH.sector r u := by
    intro u y hur hy hny; revert hy hny
    induction hn : G.dist r y generalizing y with
    | zero =>
      intro h _; have hyr : y = r := (hG.connected.dist_eq_zero_iff.mp hn).symm
      exact (hur (hG.isAncestor_root_iff.mp (hyr ▸ h))).elim
    | succ d ih =>
      intro h hny; have hyr : y ≠ r := by rintro rfl; simp at hn
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp h with rfl | hp
      · exact hH.self_mem_sector r u
      · have hyv : y ≠ v₀.1 := fun heq ↦ hny (heq ▸ hG.self_mem_sector r v₀.1)
        have hnp : ¬ hG.IsAncestor r v₀.1 (hG.treeParent r y) := fun ha ↦
          hny (hG.isAncestor_trans ha (hG.treeParent_isAncestor hyr))
        have hp_H := ih (IsTree.dist_treeParent_eq hn hyr) hp hnp
        have hp_eq : hH.treeParent r y = hG.treeParent r y := by
          rw [IsTree.treeParent_reattachGraph hG hv₀_G hp₀_G y hyr, IsTree.reattachParent,
              Function.update_of_ne hyv]
        exact hH.isAncestor_trans hp_H (hp_eq ▸ hH.treeParent_isAncestor hyr)
  have hsec_u : ∀ u : W, u ≠ r → u ∉ hG.sector r w → hH.sector r u = hG.sector r u := by
    intro u hur huw
    have hpar_v : hG.treeParent r v₀.1 ∈ hG.sector r w := by
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hv₀_G).mp v₀.2 with hvw | hp
      · exact (hv₀ (Subtype.ext hvw.symm)).elim
      · exact hp
    have hiff : hG.treeParent r v₀.1 ∈ hG.sector r u ↔ p₀.1 ∈ hG.sector r u := by
      by_cases hwu : w ∈ hG.sector r u
      · exact ⟨fun _ ↦ hG.isAncestor_trans hwu p₀.2, fun _ ↦ hG.isAncestor_trans hwu hpar_v⟩
      · have hdisj : Disjoint (hG.sector r w) (hG.sector r u) := by
          rw [Set.disjoint_left]; intro z hzw hzu
          have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hzw
          have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hzu
          have hpath : (hG.uniquePath r z) = (hG.uniquePath r w).append (hG.uniquePath w z) :=
            (hG.uniquePath_append_of_mem_support hzw).symm
          have hu_supp : u ∈ (hG.uniquePath r z).support := hzu
          rw [hpath, Walk.mem_support_append_iff] at hu_supp
          rcases hu_supp with hu1 | hu2
          · exact hwu hu1
          · have h3 := hG.isAncestor_iff_dist_add_dist_eq.mp hu2
            exact huw (hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega))
        exact ⟨fun h1 ↦ (Set.disjoint_left.mp hdisj hpar_v h1).elim,
          fun h2 ↦ (Set.disjoint_left.mp hdisj p₀.2 h2).elim⟩
    ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · revert hz; induction hn : H.dist r z generalizing z with
      | zero =>
        intro h; have hzr : z = r := (hH.connected.dist_eq_zero_iff.mp hn).symm
        exact (hur (hH.isAncestor_root_iff.mp (hzr ▸ h))).elim
      | succ d ih =>
        intro h; have hzr : z ≠ r := by rintro rfl; simp at hn
        rcases (hH.isAncestor_iff_eq_or_isAncestor_treeParent hzr).mp h with rfl | hp
        · exact hG.self_mem_sector r u
        · have hp_G := ih (hH.treeParent r z) (IsTree.dist_treeParent_eq hn hzr) hp
          rw [IsTree.treeParent_reattachGraph hG hv₀_G hp₀_G z hzr, IsTree.reattachParent] at hp_G
          by_cases hzv : z = v₀.1
          · subst hzv; rw [Function.update_self] at hp_G
            exact hG.isAncestor_trans (hiff.mpr hp_G) (hG.treeParent_isAncestor hv₀_G)
          · rw [Function.update_of_ne hzv] at hp_G
            exact hG.isAncestor_trans hp_G (hG.treeParent_isAncestor hzr)
    · by_cases hzw : z ∈ hG.sector r w
      · have hwu : w ∈ hG.sector r u := by
          have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hzw
          have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hz
          have hpath : (hG.uniquePath r z) = (hG.uniquePath r w).append (hG.uniquePath w z) :=
            (hG.uniquePath_append_of_mem_support hzw).symm
          have hu_supp : u ∈ (hG.uniquePath r z).support := hz
          rw [hpath, Walk.mem_support_append_iff] at hu_supp
          rcases hu_supp with hu1 | hu2
          · exact hu1
          · have h3 := hG.isAncestor_iff_dist_add_dist_eq.mp hu2
            exact (huw (hG.isAncestor_iff_dist_add_dist_eq.mpr (by omega))).elim
        have hnw : ¬ hG.IsAncestor r v₀.1 w := fun ha ↦
          hv₀ (Subtype.ext (hG.isAncestor_antisymm (o := r) v₀.2 ha).symm)
        have hw_H : w ∈ hH.sector r u := hnot_anc_mem hur hwu hnw
        have hz_H : z ∈ hH.sector r w := by rw [hsec_w]; exact hzw
        exact hH.isAncestor_trans hw_H hz_H
      · have hnz : ¬ hG.IsAncestor r v₀.1 z := fun ha ↦ hzw (hG.isAncestor_trans v₀.2 ha)
        exact hnot_anc_mem hur hz hnz
  have hdisj_u : ∀ u : W, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
      v₀.1 ∉ hG.sector r u ∧
      (hG.treeParent r v₀.1 ∈ hG.sector r u ↔ p₀.1 ∈ hG.sector r u) := by
    intro u _ hdisj
    have hpar_v : hG.treeParent r v₀.1 ∈ hG.sector r w := by
      rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hv₀_G).mp v₀.2 with hvw | hp
      · exact (hv₀ (Subtype.ext hvw.symm)).elim
      · exact hp
    exact ⟨fun hv ↦ Set.disjoint_left.mp hdisj v₀.2 hv,
      ⟨fun h1 ↦ (Set.disjoint_left.mp hdisj hpar_v h1).elim,
       fun h2 ↦ (Set.disjoint_left.mp hdisj p₀.2 h2).elim⟩⟩
  let e_lift : hH.branchGraph r w ≃g hHB.branchGraph rw₀ rw₀ :=
    { toFun := fun x ↦ ⟨⟨x.1, hsec_w.subset x.2⟩, hHB.isAncestor_root rw₀ _⟩
      invFun := fun y ↦ ⟨y.1.1, hsec_w.symm.subset y.1.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := by
        intro a b
        have ha : a.1 ∈ hG.sector r w := hsec_w.subset a.2
        have hb : b.1 ∈ hG.sector r w := hsec_w.subset b.2
        change HB.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ ↔ H.Adj a.1 b.1
        simp only [HB, H, IsTree.reattachGraph, IsTree.reattachParent, Function.update_apply,
          ne_eq, Subtype.ext_iff, apply_ite Subtype.val]
        have hbr : ∀ (x : hG.sector r w) (y : W), y ∈ hG.sector r w →
            ((x.1 ≠ w ∧ (if x.1 = v₀.1 then p₀.1 else (hBw.treeParent rw₀ x).1) = y) ↔
              (x.1 ≠ r ∧ (if x.1 = v₀.1 then p₀.1 else hG.treeParent r x.1) = y)) := by
          intro x y hy
          by_cases hxw : x = rw₀
          · subst hxw
            have hnv : rw₀.1 ≠ v₀.1 := fun h ↦ hv₀ (Subtype.ext h.symm)
            have hpar_r : ∀ (hwr : w ≠ r), hG.treeParent r w ∉ hG.sector r w := fun hwr hp ↦ by
              have heq := hG.isAncestor_antisymm (o := r) hp (hG.treeParent_isAncestor hwr)
              have hadj := hG.adj_treeParent hwr; rw [← heq] at hadj
              exact G.loopless.irrefl w hadj
            simp only [rw₀, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
            intro hwr
            rw [ite_eq_right_iff.mpr (fun h ↦ (hnv h).elim)]
            exact fun h ↦ hpar_r hwr (h ▸ hy)
          · have hxr : x.1 ≠ r := fun h ↦ by
              have hw_eq : w = r := (hG.isAncestor_root_iff (o := r)).mp
                (by simpa [h] using (x.2 : hG.IsAncestor r w x.1))
              exact hxw (Subtype.ext (h.trans hw_eq.symm))
            have hxw_val : x.1 ≠ w := fun h ↦ hxw (Subtype.ext h)
            simp only [hxw_val, hxr, ne_eq, not_false_eq_true, true_and]
            by_cases hxv : x.1 = v₀.1
            · simp [hxv]
            · simp only [hxv, ↓reduceIte]
              rw [branchGraph_treeParent_val hG r w x (fun h ↦ hxw (Subtype.ext h))]
        rw [hbr ⟨a.1, ha⟩ b.1 hb, hbr ⟨b.1, hb⟩ a.1 ha] }
  refine ⟨⟨e_lift, Subtype.ext (Subtype.ext rfl)⟩, ?_, ?_, ?_⟩
  · intro u hur hdisj
    obtain ⟨hv_not, hiff⟩ := hdisj_u u hur hdisj
    exact ⟨IsTree.reattachBranchGraphIso hG hv₀_G hp₀_G hur hv_not hiff,
      Subtype.ext rfl⟩
  · intro u hur huw
    ext z; simp only [IsTree.mem_children_iff, IsTree.isChild_def]
    have hanc_iff : ∀ y : W,
        (y ≠ r ∧ hH.treeParent r y = u) ↔ (y ≠ r ∧ hG.treeParent r y = u) := by
      intro y; refine and_congr_right fun hyr ↦ ?_
      rw [IsTree.treeParent_reattachGraph hG hv₀_G hp₀_G y hyr, IsTree.reattachParent]
      by_cases hyv : y = v₀.1
      · subst hyv; rw [Function.update_self]
        have h1 : p₀.1 ≠ u := fun h ↦ huw (h ▸ p₀.2)
        have h2 : hG.treeParent r v₀.1 ≠ u := fun h ↦ huw (h ▸ (by
          rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hv₀_G).mp v₀.2 with hvw | hp
          · exact (hv₀ (Subtype.ext hvw.symm)).elim
          · exact hp))
        simp [h1, h2]
      · rw [Function.update_of_ne hyv]
    have hch_iff : ∀ (F : SimpleGraph W) (hF : F.IsTree) (y : W),
        (F.Adj u y ∧ hF.IsAncestor r u y) ↔ (y ≠ r ∧ hF.treeParent r y = u) := fun F hF y ↦
      ⟨fun hc ↦ ⟨fun h ↦ by
          have hur' : u = r := (hF.isAncestor_root_iff (o := r)).mp
            (by simpa [h] using (hc.2 : hF.IsAncestor r u y))
          have hadj := hc.1; rw [hur', h] at hadj
          exact F.loopless.irrefl r hadj,
          hF.isAncestor_treeParent_of_isChild hc⟩,
       fun ⟨hyr, hp⟩ ↦ ⟨by have hadj := hF.adj_treeParent hyr; rwa [hp] at hadj,
          by rw [← hp]; exact hF.treeParent_isAncestor hyr⟩⟩
    rw [hch_iff H hH z, hch_iff G hG z, hanc_iff z]
  · intro hwr
    have hpr : p₀.1 ≠ r := fun h ↦ by
      have hp_anc : hG.IsAncestor r w p₀.1 := p₀.2
      rw [h] at hp_anc
      exact hwr ((hG.isAncestor_root_iff (o := r)).mp hp_anc)
    rw [IsTree.reattach_children_root_eq hG hv₀_G hp₀_G, ite_eq_right_iff.mpr (fun h ↦ (hpr
        h).elim)]
    ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro hz rfl
    rcases (hG.isAncestor_iff_eq_or_isAncestor_treeParent hv₀_G).mp v₀.2 with hvw | hp
    · exact hv₀ (Subtype.ext hvw.symm)
    · have hpar_r : hG.treeParent r v₀.1 = r := hG.isAncestor_treeParent_of_isChild hz
      rw [hpar_r] at hp
      exact hwr ((hG.isAncestor_root_iff (o := r)).mp hp)

end LeafReattachment

end SimpleGraph
