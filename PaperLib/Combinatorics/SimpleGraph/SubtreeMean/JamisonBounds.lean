module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.ChildDecomposition
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jamison's Lower Bound and Edge/Leaf Monotonicity

This module proves Jamison's 1983 lower bound
`((Nat.card V : ℝ) + 1) / 2 ≤ T.localMeanSubtreeOrder r`
for finite trees (with equality on star graphs) and Jamison's 1984 edge and leaf monotonicity
theorems `T.localMeanSubtreeOrder r ≤ T.edgeLocalMeanSubtreeOrder r u` and
`T.localMeanSubtreeOrder u ≤ T.localMeanSubtreeOrder r` when `r` is a leaf adjacent to `u`.

## Main declarations

- `SimpleGraph.IsTree.card_eq_one_add_sum_children`, `SimpleGraph.IsTree.card_sector_lt`,
  `SimpleGraph.IsTree.neighborSet_ncard_root`, `SimpleGraph.IsTree.finset_sum_children_eq`
- `SimpleGraph.IsTree.card_le_rootedSubtreeCount`, `SimpleGraph.IsTree.jamison_average_1983`,
  `SimpleGraph.localMeanSubtreeOrder_starGraph`,
  `SimpleGraph.IsTree.two_mul_localMeanSubtreeExcess_add_one_le_count`
- `SimpleGraph.IsTree.localMeanSubtreeOrder_lt_edgeLocalMeanSubtreeOrder`,
  `SimpleGraph.IsTree.jamison_monotonicity_1984`,
  `SimpleGraph.IsTree.localMeanSubtreeOrder_le_edgeLocalMeanSubtreeOrder`,
  `SimpleGraph.IsTree.localMeanSubtreeOrder_le_of_isLeaf`
-/

@[expose] public section

namespace SimpleGraph

section JamisonBounds

universe u
variable {V : Type u} {T : SimpleGraph V}

/-- Partition of vertex cardinality of a finite tree `T` at root `r` into `1` plus the sum of
child sector cardinalities. -/
theorem IsTree.card_eq_one_add_sum_children [Finite V] (hT : T.IsTree) (r : V) :
    Nat.card V =
      1 + ∑ c ∈ (Set.toFinite (hT.children r r)).toFinset, Nat.card (hT.sector r c) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype (hT.children r r) := Fintype.ofFinite _
  let _ : Fintype (Σ c : hT.children r r, hT.sector r c.1) := Fintype.ofFinite _
  let _ : Fintype {v : V // v ≠ r} := Fintype.ofFinite _
  have e_sig : (Σ c : hT.children r r, hT.sector r c.1) ≃ {v : V // v ≠ r} :=
    (hT.sigmaChildrenSectorEquiv r r).trans
      { toFun := fun v ↦ ⟨v.1, v.2.2⟩, invFun := fun v ↦ ⟨v.1, by simp, v.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [show Nat.card V = Nat.card (Option {v : V // v ≠ r}) from
      (Nat.card_congr (Equiv.optionSubtypeNe r)).symm,
    Nat.card_eq_fintype_card, Fintype.card_option, add_comm 1,
    ← Nat.card_eq_fintype_card, ← Nat.card_congr e_sig, Nat.card_sigma]
  congr 1
  exact (Finset.sum_subtype (Set.toFinite (hT.children r r)).toFinset
    (fun c ↦ Set.Finite.mem_toFinset _) (fun c ↦ Nat.card (hT.sector r c))).symm

/-- Every child sector `hT.sector r c` has strictly fewer vertices than `V`. -/
theorem IsTree.card_sector_lt [Finite V] (hT : T.IsTree) {r c : V} (hc : hT.IsChild r r c) :
    Nat.card (hT.sector r c) < Nat.card V := by
  have hnot_r : r ∉ hT.sector r c := fun hr ↦ hc.ne_root ((hT.isAncestor_root_iff (o := r)).mp hr)
  rw [Nat.card_coe_set_eq, show Nat.card V = (Set.univ : Set V).ncard by simp]
  exact Set.ncard_lt_ncard ⟨Set.subset_univ _, fun h ↦ hnot_r (h (Set.mem_univ r))⟩ (Set.toFinite _)

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hprod_ge : 1 ≤ ∏ i ∈ s, (1 + a i) := Finset.one_le_prod fun i _ ↦ Nat.le_add_right 1 _
    calc 1 + (a x + ∑ i ∈ s, a i) = (1 + ∑ i ∈ s, a i) + a x := by ring
      _ ≤ (∏ i ∈ s, (1 + a i)) + a x * (∏ i ∈ s, (1 + a i)) :=
          Nat.add_le_add ih (Nat.le_mul_of_pos_right _ (by omega))
      _ = (1 + a x) * ∏ i ∈ s, (1 + a i) := by ring

/-- For any finite tree `T` and root `r`, the number of subtrees containing `r` is at least
`Nat.card V`. -/
theorem IsTree.card_le_rootedSubtreeCount [Finite V] (hT : T.IsTree) (r : V) :
    Nat.card V ≤ T.rootedSubtreeCount r := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W) (hG : G.IsTree) (o : W),
      Nat.card W = n → Nat.card W ≤ G.rootedSubtreeCount o from h (Nat.card V) T hT r rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hG o hn
    rw [hG.card_eq_one_add_sum_children o, hG.rootedSubtreeCount_eq_prod_children o]
    let C := (Set.toFinite (hG.children o o)).toFinset
    calc 1 + ∑ c ∈ C, Nat.card (hG.sector o c)
        ≤ 1 + ∑ c ∈ C, (hG.branchGraph o c).rootedSubtreeCount ⟨c, hG.self_mem_sector o c⟩ :=
          Nat.add_le_add_left (Finset.sum_le_sum fun c hc ↦
            ih _ (hn ▸ hG.card_sector_lt ((Set.Finite.mem_toFinset _).mp hc))
              (hG.branchGraph o c) (hG.isTree_branchGraph o c) ⟨c, hG.self_mem_sector o c⟩ rfl) 1
      _ ≤ ∏ c ∈ C, (1 + (hG.branchGraph o c).rootedSubtreeCount ⟨c, hG.self_mem_sector o c⟩) :=
          one_add_sum_le_prod_one_add C _

/-- Jamison's 1983 lower bound on the local mean subtree order of any finite tree `T` at `r`:
`((Nat.card V : ℝ) + 1) / 2 ≤ T.localMeanSubtreeOrder r`. -/
theorem IsTree.jamison_average_1983 [Finite V] (hT : T.IsTree) (r : V) :
    ((Nat.card V : ℝ) + 1) / 2 ≤ T.localMeanSubtreeOrder r := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W) (hG : G.IsTree) (o : W),
      Nat.card W = n → ((Nat.card W : ℝ) - 1) / 2 ≤ G.localMeanSubtreeExcess o by
    have hE := h (Nat.card V) T hT r rfl; rw [localMeanSubtreeExcess_def] at hE; linarith
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hG o hn
    have hcard_eq : (Nat.card W : ℝ) - 1 =
        ∑ c ∈ (Set.toFinite (hG.children o o)).toFinset, (Nat.card (hG.sector o c) : ℝ) := by
      have hcast : (Nat.card W : ℝ) =
          1 + ∑ c ∈ (Set.toFinite (hG.children o o)).toFinset, (Nat.card (hG.sector o c) : ℝ) := by
        exact_mod_cast hG.card_eq_one_add_sum_children o
      linarith
    rw [hcard_eq, div_eq_mul_inv, Finset.sum_mul, hG.localMeanSubtreeExcess_eq_sum_children o]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    have hc' : hG.IsChild o o c := (Set.Finite.mem_toFinset _).mp hc
    let Tc := hG.branchGraph o c; let hTc := hG.isTree_branchGraph o c
    let rc : hG.sector o c := ⟨c, hG.self_mem_sector o c⟩
    have hE_ih := ih (Nat.card (hG.sector o c)) (hn ▸ hG.card_sector_lt hc') Tc hTc rc rfl
    have hN_ge : (Nat.card (hG.sector o c) : ℝ) ≤ Tc.rootedSubtreeCount rc := by
      exact_mod_cast hTc.card_le_rootedSubtreeCount rc
    have hm_pos : (0 : ℝ) < Nat.card (hG.sector o c) :=
      Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨rc⟩, inferInstance⟩)
    have hN_pos : (0 : ℝ) < Tc.rootedSubtreeCount rc :=
      Nat.cast_pos.mpr (hTc.one_le_rootedSubtreeCount rc)
    have hfrac_le : (Nat.card (hG.sector o c) : ℝ) / ((Nat.card (hG.sector o c) : ℝ) + 1) ≤
        (Tc.rootedSubtreeCount rc : ℝ) / (1 + (Tc.rootedSubtreeCount rc : ℝ)) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith [mul_nonneg hm_pos.le (sub_nonneg.mpr hN_ge)]
    rw [← div_eq_mul_inv]
    calc (Nat.card (hG.sector o c) : ℝ) / 2
        = ((Nat.card (hG.sector o c) : ℝ) / ((Nat.card (hG.sector o c) : ℝ) + 1)) *
            (((Nat.card (hG.sector o c) : ℝ) + 1) / 2) := by
          field_simp [show (Nat.card (hG.sector o c) : ℝ) + 1 ≠ 0 by linarith]
      _ ≤ ((Tc.rootedSubtreeCount rc : ℝ) / (1 + (Tc.rootedSubtreeCount rc : ℝ))) *
            (1 + Tc.localMeanSubtreeExcess rc) :=
          mul_le_mul hfrac_le (by linarith) (by linarith) (div_nonneg hN_pos.le (by linarith))

/-- On a star graph centered at `r`, Jamison's lower bound holds with equality. -/
theorem localMeanSubtreeOrder_starGraph [Finite V] (r : V) :
    (starGraph r).localMeanSubtreeOrder r = ((Nat.card V : ℝ) + 1) / 2 := by
  let hS := isTree_starGraph r
  have hchildren : ∀ c ∈ (Set.toFinite (hS.children r r)).toFinset,
      Nat.card (hS.sector r c) = 1 ∧
      (hS.branchGraph r c).rootedSubtreeCount ⟨c, hS.self_mem_sector r c⟩ = 1 ∧
      (hS.branchGraph r c).localMeanSubtreeExcess ⟨c, hS.self_mem_sector r c⟩ = 0 := by
    intro c hc
    have hc' : hS.IsChild r r c := (Set.Finite.mem_toFinset _).mp hc
    have hsec_eq : hS.sector r c = {c} := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hS.self_mem_sector r c⟩
      by_contra hxc
      have hxr : x ≠ r := fun h ↦ hc'.ne_root
        ((hS.isAncestor_root_iff (o := r)).mp (by simpa [h] using (hx : hS.IsAncestor r c x)))
      have hmem : c ∈ (hS.uniquePath r x).support := hx
      rw [← hS.uniquePath_eq_of_isPath (Walk.IsPath.of_adj (starGraph_center_adj hxr.symm))] at hmem
      simp [hc'.ne_root] at hmem; exact hxc (Set.mem_singleton_iff.mpr hmem.symm)
    have hsub1 : Subsingleton (hS.sector r c) := by rw [hsec_eq]; infer_instance
    have hC0 : (Set.toFinite ((hS.isTree_branchGraph r c).children
        ⟨c, hS.self_mem_sector r c⟩ ⟨c, hS.self_mem_sector r c⟩)).toFinset = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset]
      exact fun hb ↦ hb.ne_root (Subsingleton.elim b _)
    exact ⟨by simp [hsec_eq],
      by rw [(hS.isTree_branchGraph r c).rootedSubtreeCount_eq_prod_children _, hC0,
        Finset.prod_empty],
      by rw [(hS.isTree_branchGraph r c).localMeanSubtreeExcess_eq_sum_children _, hC0,
        Finset.sum_empty]⟩
  have hcardV : (Nat.card V : ℝ) =
      1 + ((Set.toFinite (hS.children r r)).toFinset.card : ℝ) := by
    have hnat := hS.card_eq_one_add_sum_children r
    rw [Finset.sum_congr rfl fun c hc ↦ (hchildren c hc).1, Finset.sum_const, smul_eq_mul,
      mul_one] at hnat
    exact_mod_cast hnat
  have hsumE : (starGraph r).localMeanSubtreeExcess r =
      ((Set.toFinite (hS.children r r)).toFinset.card : ℝ) / 2 := by
    rw [hS.localMeanSubtreeExcess_eq_sum_children r, Finset.sum_congr rfl fun c hc ↦ by
      rcases hchildren c hc with ⟨_, hN, hE⟩; rw [hN, hE]]
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
  have hE := localMeanSubtreeExcess_def (starGraph r) r; linarith

/-- For any finite tree `T` and root `r`,
`2 * T.localMeanSubtreeExcess r + 1 ≤ T.rootedSubtreeCount r`. -/
theorem IsTree.two_mul_localMeanSubtreeExcess_add_one_le_count [Finite V] (hT : T.IsTree) (r : V) :
    2 * T.localMeanSubtreeExcess r + 1 ≤ (T.rootedSubtreeCount r : ℝ) := by
  suffices h : ∀ (n : ℕ) {W : Type u} [Finite W] (G : SimpleGraph W) (hG : G.IsTree) (o : W),
      Nat.card W = n → 2 * G.localMeanSubtreeExcess o + 1 ≤ (G.rootedSubtreeCount o : ℝ) from
    h (Nat.card V) T hT r rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hG o hn
    let C := (Set.toFinite (hG.children o o)).toFinset
    have hsum_le : 2 * G.localMeanSubtreeExcess o ≤
        ∑ c ∈ C, ((hG.branchGraph o c).rootedSubtreeCount ⟨c, hG.self_mem_sector o c⟩ : ℝ) := by
      rw [hG.localMeanSubtreeExcess_eq_sum_children o, Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc ↦ ?_
      have hc' : hG.IsChild o o c := (Set.Finite.mem_toFinset _).mp hc
      let Tc := hG.branchGraph o c; let hTc := hG.isTree_branchGraph o c
      let rc : hG.sector o c := ⟨c, hG.self_mem_sector o c⟩
      have hih := ih (Nat.card (hG.sector o c)) (hn ▸ hG.card_sector_lt hc') Tc hTc rc rfl
      have hN_pos : (0 : ℝ) < Tc.rootedSubtreeCount rc :=
        Nat.cast_pos.mpr (hTc.one_le_rootedSubtreeCount rc)
      rw [← mul_assoc, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (1 + Tc.localMeanSubtreeExcess rc) ≤
        1 + (Tc.rootedSubtreeCount rc : ℝ) by linarith) hN_pos.le
      linarith
    have hprod_ge : 1 + ∑ c ∈ C,
        ((hG.branchGraph o c).rootedSubtreeCount ⟨c, hG.self_mem_sector o c⟩ : ℝ) ≤
        (G.rootedSubtreeCount o : ℝ) := by
      rw [hG.rootedSubtreeCount_eq_prod_children o]
      exact_mod_cast one_add_sum_le_prod_one_add C
        (fun c ↦ (hG.branchGraph o c).rootedSubtreeCount ⟨c, hG.self_mem_sector o c⟩)
    linarith

private theorem edge_subtree_counts [Finite V] (hT : T.IsTree) {r u : V} (hadj : T.Adj r u)
    [Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts}] :
    1 ≤ Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} ∧
    T.rootedSubtreeCount r =
      (1 + (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩) *
        Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} ∧
    T.rootedSubtreeTotalOrder r =
      (hT.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hT.self_mem_sector r u⟩ *
        Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} +
      (1 + (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩) *
        ∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts}, Nat.card H.1.verts ∧
    T.edgeRootedSubtreeCount r u =
      (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩ *
        Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} ∧
    T.edgeRootedSubtreeTotalOrder r u =
      (hT.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hT.self_mem_sector r u⟩ *
        Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} +
      (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩ *
        ∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts}, Nat.card H.1.verts := by
  classical
  let _ : Fintype (hT.children r r) := Fintype.ofFinite _
  let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} := Fintype.ofFinite _
  let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} := Fintype.ofFinite _
  let _ : Fintype (hT.BranchRootedSubtree r u) := Fintype.ofFinite _
  let c₀ : hT.children r r := ⟨u, (hT.isChild_def r r u).mpr ⟨hadj, by simp⟩⟩
  let Rest := ∀ c : {c : hT.children r r // c ≠ c₀}, Option (hT.BranchRootedSubtree r c.1.1)
  let _ : Fintype Rest := Fintype.ofFinite _
  let e' : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} ≃
      Option (hT.BranchRootedSubtree r u) × Rest :=
    (hT.rootedSubtreeEquivBranchChoice r).trans
      (Equiv.piSplitAt c₀ (fun c : hT.children r r ↦ Option (hT.BranchRootedSubtree r c.1)))
  have hu_mem : ∀ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts},
      u ∈ H.1.verts ↔ (e' H).1.isSome := fun H ↦
    (hT.rootedSubtreeEquivBranchChoice_apply_isSome r H c₀).symm
  let wRest : Rest → ℕ :=
    fun f' ↦ 1 + ∑ c : {c : hT.children r r // c ≠ c₀}, IsTree.optBranchVerts (f' c)
  have hcard_e' : ∀ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts},
      Nat.card H.1.verts = IsTree.optBranchVerts (e' H).1 + wRest (e' H).2 := fun H ↦ by
    rw [hT.rootedSubtreeEquivBranchChoice_card_verts r H, Fintype.sum_eq_add_sum_compl c₀]
    have hsum : (∑ c ∈ ({c₀} : Finset (hT.children r r))ᶜ,
        IsTree.optBranchVerts (hT.rootedSubtreeEquivBranchChoice r H c)) =
        ∑ c : {c : hT.children r r // c ≠ c₀}, IsTree.optBranchVerts ((e' H).2 c) :=
      (Finset.sum_bij (fun c _ ↦ c.1)
        (fun c _ ↦ Finset.mem_compl.mpr (Finset.notMem_singleton.mpr c.2))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, Finset.notMem_singleton.mp (Finset.mem_compl.mp hb)⟩,
          Finset.mem_univ _, rfl⟩)
        (fun c _ ↦ by dsimp [e', Equiv.piSplitAt])).symm
    dsimp [wRest]; rw [hsum]; dsimp [e', Equiv.piSplitAt]; rw [add_left_comm]
  let e_not : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} ≃ Rest :=
    { toFun := fun H ↦ (e' ⟨H.1, H.2.1, H.2.2.1⟩).2
      invFun := fun f' ↦
        let H₀ := e'.symm (none, f')
        have hn : (e' H₀).1 = none := by dsimp [H₀]; rw [e'.apply_symm_apply]
        ⟨H₀.1, H₀.2.1, H₀.2.2, fun hu ↦ by have h := (hu_mem H₀).mp hu; simp [hn] at h⟩
      left_inv := fun H ↦ by
        apply Subtype.ext; dsimp only
        let H₀ : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} := ⟨H.1, H.2.1, H.2.2.1⟩
        have hn : (e' H₀).1 = none := by
          cases h : (e' H₀).1 with
          | none => rfl | some K => exact (H.2.2.2 ((hu_mem H₀).mpr (by simp [h]))).elim
        have hp_eq : (none, (e' H₀).2) = e' H₀ := Prod.ext_iff.mpr ⟨hn.symm, rfl⟩
        exact congrArg Subtype.val (by rw [hp_eq, e'.symm_apply_apply] : e'.symm _ = H₀)
      right_inv := fun f' ↦ by dsimp only; rw [e'.apply_symm_apply] }
  let e_in : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} ≃
      hT.BranchRootedSubtree r u × Rest :=
    { toFun := fun H ↦
        ⟨Option.get (e' ⟨H.1, H.2.1, H.2.2.1⟩).1 ((hu_mem ⟨H.1, H.2.1, H.2.2.1⟩).mp H.2.2.2),
          (e' ⟨H.1, H.2.1, H.2.2.1⟩).2⟩
      invFun := fun p ↦
        let H₀ := e'.symm (some p.1, p.2)
        have hs : (e' H₀).1 = some p.1 := by dsimp [H₀]; rw [e'.apply_symm_apply]
        ⟨H₀.1, H₀.2.1, H₀.2.2, (hu_mem H₀).mpr (by simp [hs])⟩
      left_inv := fun H ↦ by
        apply Subtype.ext; dsimp only
        let H₀ : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} := ⟨H.1, H.2.1, H.2.2.1⟩
        have hp : (some (Option.get (e' H₀).1 ((hu_mem H₀).mp H.2.2.2)), (e' H₀).2) = e' H₀ :=
          Prod.ext (Option.some_get _) rfl
        exact congrArg Subtype.val (by rw [hp, e'.symm_apply_apply] : e'.symm _ = H₀)
      right_inv := fun p ↦ Prod.ext
        (by dsimp only; simp [e'.apply_symm_apply])
        (by dsimp only; rw [show (e' (e'.symm (some p.1, p.2))).2 = p.2 by
          rw [e'.apply_symm_apply]]) }
  have hsum_not : (∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts},
      Nat.card H.1.verts) = ∑ f' : Rest, wRest f' :=
    Fintype.sum_equiv e_not _ wRest fun H ↦ by
      have h := hcard_e' ⟨H.1, H.2.1, H.2.2.1⟩
      have hn : (e' ⟨H.1, H.2.1, H.2.2.1⟩).1 = none := by
        cases h1 : (e' ⟨H.1, H.2.1, H.2.2.1⟩).1 with
        | none => rfl | some K => exact (H.2.2.2 ((hu_mem _).mpr (by rw [h1]; rfl))).elim
      rw [hn] at h; simpa [IsTree.optBranchVerts_none, e_not] using h
  have hsum_in :
      (∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts}, Nat.card H.1.verts) =
      (hT.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hT.self_mem_sector r u⟩ *
        Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} +
      (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩ *
        ∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts}, Nat.card H.1.verts := by
    rw [Fintype.sum_equiv e_in _ (fun p ↦ Nat.card p.1.1.verts + wRest p.2) fun H ↦ by
          have h := hcard_e' ⟨H.1, H.2.1, H.2.2.1⟩
          have hs : (e' ⟨H.1, H.2.1, H.2.2.1⟩).1 = some (e_in H).1 := (Option.some_get _).symm
          rw [hs] at h; exact h,
        Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rw [← Finset.mul_sum, mul_comm (Nat.card Rest), ← rootedSubtreeTotalOrder_eq_sum,
      rootedSubtreeCount_def, Nat.card_eq_fintype_card, Nat.card_congr e_not, hsum_not,
      Nat.card_eq_fintype_card (α := Rest)]
  let e_all : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} ≃
      {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} ⊕
        {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} :=
    (Equiv.sumCompl (fun H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts} ↦
      u ∈ H.1.verts)).symm.trans (Equiv.sumCongr
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun H : T.Subgraph ↦ H.IsSubtree ∧ r ∈ H.verts)
          (fun H ↦ u ∈ H.verts)).trans (Equiv.subtypeEquivRight fun _ ↦ and_assoc))
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun H : T.Subgraph ↦ H.IsSubtree ∧ r ∈ H.verts)
          (fun H ↦ u ∉ H.verts)).trans (Equiv.subtypeEquivRight fun _ ↦ and_assoc)))
  refine ⟨Nat.succ_le_of_lt (Nat.card_pos_iff.mpr ⟨⟨⟨T.singletonSubgraph r,
      Subgraph.isSubtree_singletonSubgraph T r, by simp, by simp [hadj.ne.symm]⟩⟩, inferInstance⟩),
    ?_, ?_, ?_, ?_⟩
  · rw [rootedSubtreeCount_def, Nat.card_congr e_all, Nat.card_sum, Nat.card_congr e_in,
      Nat.card_prod, Nat.card_congr e_not, add_comm, one_add_mul]; rfl
  · rw [rootedSubtreeTotalOrder_eq_sum, Fintype.sum_equiv e_all _
      (fun s ↦ match s with | Sum.inl H => Nat.card H.1.verts | Sum.inr H => Nat.card H.1.verts)
      (fun H ↦ by dsimp [e_all, Equiv.sumCompl]; split_ifs <;> rfl),
      Fintype.sum_sum_type, hsum_in]; ring
  · rw [edgeRootedSubtreeCount_def, Nat.card_congr e_in, Nat.card_prod, Nat.card_congr e_not]; rfl
  · rw [edgeRootedSubtreeTotalOrder_eq_sum, hsum_in]

/-- Jamison's 1984 edge monotonicity: for any edge `r ~ u` in a finite tree `T`, the local mean
subtree order at `r` is strictly less than the mean order of subtrees containing both `r` and `u`.
-/
theorem IsTree.localMeanSubtreeOrder_lt_edgeLocalMeanSubtreeOrder [Finite V] (hT : T.IsTree)
    {r u : V} (hadj : T.Adj r u) :
    T.localMeanSubtreeOrder r < T.edgeLocalMeanSubtreeOrder r u := by
  classical
  let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} := Fintype.ofFinite _
  obtain ⟨hR1, hc_all, ht_all, hc_edge, ht_edge⟩ := edge_subtree_counts hT hadj
  let Nu : ℝ := (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩
  let Totu : ℝ := (hT.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hT.self_mem_sector r u⟩
  let R : ℝ := Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts}
  let S : ℝ := ∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts},
    (Nat.card H.1.verts : ℝ)
  have hNu_pos : 0 < Nu :=
    Nat.cast_pos.mpr ((hT.isTree_branchGraph r u).one_le_rootedSubtreeCount _)
  have hTotu_pos : 0 < Totu := by
    have hge := (hT.branchGraph r u).one_le_localMeanSubtreeOrder ⟨u, hT.self_mem_sector r u⟩
    rw [localMeanSubtreeOrder_def, one_le_div hNu_pos] at hge; exact lt_of_lt_of_le hNu_pos hge
  have hR_pos : 0 < R := Nat.cast_pos.mpr hR1
  rw [localMeanSubtreeOrder_def, edgeLocalMeanSubtreeOrder_def, ht_all, hc_all, ht_edge, hc_edge]
  push_cast
  change (Totu * R + (1 + Nu) * S) / ((1 + Nu) * R) < (Totu * R + Nu * S) / (Nu * R)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 < Totu * R * R := by positivity
  linarith [show (Totu * R + Nu * S) * ((1 + Nu) * R) -
    (Totu * R + (1 + Nu) * S) * (Nu * R) = Totu * R * R by ring]

/-- Jamison's 1984 edge monotonicity: for any edge `r ~ u` in a finite tree `T`,
`T.localMeanSubtreeOrder r ≤ T.edgeLocalMeanSubtreeOrder r u`. -/
theorem IsTree.jamison_monotonicity_1984 [Finite V] (hT : T.IsTree) {r u : V} (hadj : T.Adj r u) :
    T.localMeanSubtreeOrder r ≤ T.edgeLocalMeanSubtreeOrder r u :=
  (hT.localMeanSubtreeOrder_lt_edgeLocalMeanSubtreeOrder hadj).le

/-- Weak form of Jamison's 1984 edge monotonicity. -/
theorem IsTree.localMeanSubtreeOrder_le_edgeLocalMeanSubtreeOrder [Finite V] (hT : T.IsTree)
    {r u : V} (hadj : T.Adj r u) :
    T.localMeanSubtreeOrder r ≤ T.edgeLocalMeanSubtreeOrder r u :=
  hT.jamison_monotonicity_1984 hadj

/-- Jamison's 1984 leaf monotonicity: if `r` is a leaf adjacent to `u` in a finite tree `T`,
then `T.localMeanSubtreeOrder u ≤ T.localMeanSubtreeOrder r`. -/
theorem IsTree.localMeanSubtreeOrder_le_of_isLeaf [Finite V] (hT : T.IsTree) {r u : V}
    (hadj : T.Adj r u) (hleaf : ∀ w : V, T.Adj r w → w = u) :
    T.localMeanSubtreeOrder u ≤ T.localMeanSubtreeOrder r := by
  classical
  let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} := Fintype.ofFinite _
  let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ u ∈ H.verts ∧ r ∉ H.verts} := Fintype.ofFinite _
  have huniq_r : ∀ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts},
      H = ⟨T.singletonSubgraph r, Subgraph.isSubtree_singletonSubgraph T r, by simp,
        by simp [hadj.ne.symm]⟩ := fun H ↦ by
    apply Subtype.ext; ext x y
    · change x ∈ H.1.verts ↔ x = r
      refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ H.2.2.1⟩
      by_contra hxr
      obtain ⟨p⟩ := H.2.1.1.preconnected ⟨r, H.2.2.1⟩ ⟨x, hx⟩
      cases p with
      | nil => exact hxr rfl
      | @cons _ z _ hadj_rz _ =>
        have hz_mem : z.1 ∈ H.1.verts := z.2
        rw [hleaf z (H.1.adj_sub hadj_rz)] at hz_mem; exact H.2.2.2 hz_mem
    · change H.1.Adj x y ↔ False
      refine ⟨fun hadj_xy ↦ ?_, False.elim⟩
      have hxr : x = r := by
        have := H.1.edge_vert hadj_xy
        by_contra hxr
        obtain ⟨p⟩ := H.2.1.1.preconnected ⟨r, H.2.2.1⟩ ⟨x, this⟩
        cases p with
        | nil => exact hxr rfl
        | @cons _ z _ hadj_rz _ =>
          have hz_mem : z.1 ∈ H.1.verts := z.2
          rw [hleaf z (H.1.adj_sub hadj_rz)] at hz_mem; exact H.2.2.2 hz_mem
      subst hxr
      have hy_mem : y ∈ H.1.verts := H.1.edge_vert hadj_xy.symm
      rw [hleaf y (H.1.adj_sub hadj_xy)] at hy_mem; exact H.2.2.2 hy_mem
  have hcard_not_u : Nat.card {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    exact ⟨⟨T.singletonSubgraph r, Subgraph.isSubtree_singletonSubgraph T r, by simp,
      by simp [hadj.ne.symm]⟩, huniq_r⟩
  have hsum_not_u : (∑ H : {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∉ H.verts},
      Nat.card H.1.verts) = 1 := by
    rw [Finset.sum_eq_single ⟨T.singletonSubgraph r, Subgraph.isSubtree_singletonSubgraph T r,
        by simp, by simp [hadj.ne.symm]⟩ (fun H _ hne ↦ (hne (huniq_r H)).elim)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  have hsec_ur : hT.sector u r = {r} := by
    ext w; refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hT.self_mem_sector u r⟩
    by_contra hwr; have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hw
    have h2 : T.dist r w = 1 + T.dist u w := by
      cases hp : hT.uniquePath r w with
      | nil => exact (hwr rfl).elim
      | @cons _ z _ hadj_rz p' =>
        cases hleaf z hadj_rz
        have hp' : p'.IsPath :=
          ((Walk.cons_isPath_iff hadj_rz p').mp (hp ▸ hT.uniquePath_isPath r w)).1
        rw [← hT.uniquePath_length_eq_dist, hp, Walk.length_cons,
          hT.uniquePath_eq_of_isPath hp', hT.uniquePath_length_eq_dist]; omega
    have hpos : 0 < T.dist u r := Nat.pos_of_ne_zero fun h ↦ hadj.ne.symm
      ((T.dist_eq_zero_iff_eq_or_not_reachable.mp h).resolve_right
        (not_not_intro (hT.connected u r)))
    have hc1 : T.dist u r = T.dist r u := T.dist_comm
    have hc2 : T.dist r w = T.dist w r := T.dist_comm; omega
  have hsub_ur : Subsingleton (hT.sector u r) := by rw [hsec_ur]; infer_instance
  have hBr_cnt : (hT.branchGraph u r).rootedSubtreeCount ⟨r, hT.self_mem_sector u r⟩ = 1 := by
    have hC0 : (Set.toFinite ((hT.isTree_branchGraph u r).children
        ⟨r, hT.self_mem_sector u r⟩ ⟨r, hT.self_mem_sector u r⟩)).toFinset = ∅ := by
      ext b; simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset]
      exact fun hb ↦ hb.ne_root (Subsingleton.elim b _)
    rw [(hT.isTree_branchGraph u r).rootedSubtreeCount_eq_prod_children _, hC0, Finset.prod_empty]
  have hBr_tot : (hT.branchGraph u r).rootedSubtreeTotalOrder ⟨r, hT.self_mem_sector u r⟩ = 1 := by
    let _ : Fintype {K : (hT.branchGraph u r).Subgraph //
      K.IsSubtree ∧ ⟨r, hT.self_mem_sector u r⟩ ∈ K.verts} := Fintype.ofFinite _
    rw [rootedSubtreeTotalOrder_eq_sum]
    have hle : ∑ K : {K : (hT.branchGraph u r).Subgraph //
        K.IsSubtree ∧ ⟨r, hT.self_mem_sector u r⟩ ∈ K.verts}, Nat.card K.1.verts ≤ 1 := by
      have h1 := (hT.branchGraph u r).localMeanSubtreeOrder_le_card ⟨r, hT.self_mem_sector u r⟩
      rw [localMeanSubtreeOrder_def, rootedSubtreeTotalOrder_eq_sum, hBr_cnt] at h1
      have hcard_ur : Nat.card (hT.sector u r) = 1 := by simp [hsec_ur]
      rw [hcard_ur] at h1; norm_num at h1; exact_mod_cast h1
    have hge : 1 ≤ ∑ K : {K : (hT.branchGraph u r).Subgraph //
        K.IsSubtree ∧ ⟨r, hT.self_mem_sector u r⟩ ∈ K.verts}, Nat.card K.1.verts := by
      have h1 := (hT.branchGraph u r).one_le_localMeanSubtreeOrder ⟨r, hT.self_mem_sector u r⟩
      rw [localMeanSubtreeOrder_def, rootedSubtreeTotalOrder_eq_sum, hBr_cnt] at h1
      norm_num at h1; exact_mod_cast h1
    omega
  obtain ⟨_, hc_r, ht_r, hc_ru, ht_ru⟩ := edge_subtree_counts hT hadj
  obtain ⟨_, hc_u, ht_u, hc_ur, ht_ur⟩ := edge_subtree_counts hT hadj.symm
  have hcnt_eq : Nat.card {H : T.Subgraph // H.IsSubtree ∧ u ∈ H.verts ∧ r ∉ H.verts} =
      (hT.branchGraph r u).rootedSubtreeCount ⟨u, hT.self_mem_sector r u⟩ := by
    have hswap : T.edgeRootedSubtreeCount u r = T.edgeRootedSubtreeCount r u := by
      rw [edgeRootedSubtreeCount_def, edgeRootedSubtreeCount_def]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun H ↦
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩)
    rw [hswap, hc_ru, hcard_not_u, mul_one, hBr_cnt, one_mul] at hc_ur; exact hc_ur.symm
  have htot_eq : (∑ H : {H : T.Subgraph // H.IsSubtree ∧ u ∈ H.verts ∧ r ∉ H.verts},
      Nat.card H.1.verts) =
      (hT.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hT.self_mem_sector r u⟩ := by
    have hswap : T.edgeRootedSubtreeTotalOrder u r = T.edgeRootedSubtreeTotalOrder r u := by
      let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} :=
        Fintype.ofFinite _
      let _ : Fintype {H : T.Subgraph // H.IsSubtree ∧ u ∈ H.verts ∧ r ∈ H.verts} :=
        Fintype.ofFinite _
      rw [edgeRootedSubtreeTotalOrder_eq_sum, edgeRootedSubtreeTotalOrder_eq_sum]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun H ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩) _ _ fun _ ↦ rfl
    rw [hswap, ht_ru, hcard_not_u, hsum_not_u, mul_one, mul_one, hBr_tot, hBr_cnt, one_mul,
      one_mul, hcnt_eq] at ht_ur
    linarith
  let Bu := hT.branchGraph r u; let hBu := hT.isTree_branchGraph r u
  let ru : hT.sector r u := ⟨u, hT.self_mem_sector r u⟩
  let Nu : ℝ := Bu.rootedSubtreeCount ru
  have hNu_pos : 0 < Nu := Nat.cast_pos.mpr (hBu.one_le_rootedSubtreeCount ru)
  have hTotu : (Bu.rootedSubtreeTotalOrder ru : ℝ) = Nu * (1 + Bu.localMeanSubtreeExcess ru) := by
    have h := localMeanSubtreeExcess_def Bu ru; rw [localMeanSubtreeOrder_def] at h
    have h1 : (Bu.rootedSubtreeTotalOrder ru : ℝ) / Nu = 1 + Bu.localMeanSubtreeExcess ru := by
      linarith
    have h2 := (div_eq_iff hNu_pos.ne').mp h1
    linarith [mul_comm (1 + Bu.localMeanSubtreeExcess ru) Nu]
  have hBu_ineq := hBu.two_mul_localMeanSubtreeExcess_add_one_le_count ru
  rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def, ht_r, hc_r, ht_u, hc_u, hcard_not_u,
    hsum_not_u, hBr_cnt, hBr_tot, hcnt_eq, htot_eq]
  push_cast; rw [hTotu]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The degree of the root `r` in a finite tree `G` equals the number of its children. -/
theorem IsTree.neighborSet_ncard_root {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    (G.neighborSet r).ncard = Nat.card (hG.children r r) := by
  have hset : G.neighborSet r = hG.children r r := by
    ext y; simp only [mem_neighborSet]
    exact ⟨fun hy ↦ (hG.isChild_def r r y).mpr ⟨hy, hG.isAncestor_root r y⟩, fun hy ↦ hy.adj⟩
  rw [hset, Nat.card_coe_set_eq]

/-- Rewriting a Finset sum over the finite set of children of `r` as a subtype sum. -/
theorem IsTree.finset_sum_children_eq [Finite V] {G : SimpleGraph V} (hG : G.IsTree) (r : V)
    [Fintype (hG.children r r)] (f : V → ℝ) :
    (∑ c ∈ (Set.toFinite (hG.children r r)).toFinset, f c) = ∑ c : hG.children r r, f c.1 :=
  Finset.sum_subtype (Set.toFinite (hG.children r r)).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _) f

end JamisonBounds

end SimpleGraph
