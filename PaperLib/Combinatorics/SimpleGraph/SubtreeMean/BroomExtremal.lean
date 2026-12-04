module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.BroomBranchSurgery

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rooted Broom Extremal Bound for Mean Subtree Order

This module proves the Cambie–Wagner–Wang upper bound and extremal characterization showing that
among all finite trees on $n$ vertices with a fixed root $r$, the local mean order of subtrees
containing $r$ is maximized solely by rooted broom trees `(broomGraph k s, 0)` with $k + 1 + s = n$.

## Main declarations

- `SimpleGraph.exists_broomGraph_iso_tree`
- `SimpleGraph.IsTree.exists_better_tree_of_not_isBroomTree`
- `SimpleGraph.IsTree.localMeanSubtreeOrder_le_broom`
-/

public section

namespace SimpleGraph

section BroomExtremal

private noncomputable def branchContrib {W : Type*} (G : SimpleGraph W) (r : W) : ℝ :=
  (G.rootedSubtreeTotalOrder r : ℝ) / (1 + (G.rootedSubtreeCount r : ℝ))

private theorem isChild_of_iso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {r₁ : W₁} {r₂ : W₂}
    (e : G₁ ≃g G₂) (her : e r₁ = r₂) {a b : W₁} (hab : hG₁.IsChild r₁ a b) :
    hG₂.IsChild r₂ (e a) (e b) := by
  refine ⟨e.map_rel_iff.mpr hab.adj, ?_⟩
  have hpath : ((hG₁.uniquePath r₁ b).map e.toHom).copy her rfl = hG₂.uniquePath r₂ (e b) :=
    hG₂.uniquePath_eq_of_isPath ((Walk.isPath_copy _ her rfl).mpr
      (Walk.IsPath.map (f := e.toHom) (fun _ _ h ↦ e.injective h) (hG₁.uniquePath_isPath r₁ b)))
  rw [IsTree.isAncestor_def, ← hpath, Walk.support_copy, Walk.support_map, List.mem_map]
  exact ⟨a, hab.2, rfl⟩

private noncomputable def branchGraphIsoOfIso {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree) {r₁ : W₁} {r₂ : W₂}
    (e : G₁ ≃g G₂) (her : e r₁ = r₂) (u : W₁) :
    hG₁.branchGraph r₁ u ≃g hG₂.branchGraph r₂ (e u) where
  toFun z := ⟨e z.1, by
    have hpath : ((hG₁.uniquePath r₁ z.1).map e.toHom).copy her rfl =
        hG₂.uniquePath r₂ (e z.1) :=
      hG₂.uniquePath_eq_of_isPath ((Walk.isPath_copy _ her rfl).mpr
        (Walk.IsPath.map (f := e.toHom) (fun _ _ h ↦ e.injective h)
          (hG₁.uniquePath_isPath r₁ z.1)))
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← hpath,
      Walk.support_copy, Walk.support_map, List.mem_map]
    exact ⟨u, z.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    have he_symm : e.symm.toHom r₂ = r₁ := e.injective (by simp [her])
    have hpath : ((hG₂.uniquePath r₂ y.1).map e.symm.toHom).copy he_symm rfl =
        hG₁.uniquePath r₁ (e.symm y.1) :=
      hG₁.uniquePath_eq_of_isPath ((Walk.isPath_copy _ he_symm rfl).mpr
        (Walk.IsPath.map (f := e.symm.toHom) (fun _ _ h ↦ e.symm.injective h)
          (hG₂.uniquePath_isPath r₂ y.1)))
    rw [IsTree.mem_sector_iff, IsTree.isAncestor_def, ← hpath,
      Walk.support_copy, Walk.support_map, List.mem_map]
    exact ⟨e u, y.2, e.symm_apply_apply u⟩⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff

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
    exact isChild_of_iso (isTree_broomGraph a b) hBc e he0 hch_B
  exact hG.isAncestor_treeParent_of_isChild hch_G

private theorem broomGraph_rootedSubtree_values (k s : ℕ) :
    ((broomGraph k s).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) = broomCountVal k s ∧
    ((broomGraph k s).rootedSubtreeTotalOrder ⟨0, by omega⟩ : ℝ) = broomTotVal k s :=
  ⟨broomGraph_rootedSubtreeCount k s, broomGraph_rootedSubtreeTotalOrder k s⟩

private theorem leaf_sec_singleton {W : Type*} {B : SimpleGraph W} (hB : B.IsTree)
    {r₀ c : W} (_hc : hB.IsChild r₀ r₀ c) (f : broomGraph 0 0 ≃g hB.branchGraph r₀ c)
    (hf0 : f ⟨0, by omega⟩ = ⟨c, hB.self_mem_sector r₀ c⟩) :
    hB.sector r₀ c = {c} := by
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hB.self_mem_sector r₀ c⟩
  let j := f.symm ⟨z, hz⟩
  have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  have h1 := congrArg f hj0
  rw [f.apply_symm_apply, hf0] at h1
  exact Subtype.mk.inj h1

private theorem broomGraph_isChild_star (k s : ℕ) (j : Fin s) :
    (isTree_broomGraph k s).IsChild ⟨0, by omega⟩ ⟨k, by omega⟩ ⟨k + 1 + j.1, by omega⟩ := by
  have hp : (isTree_broomGraph k s).treeParent ⟨0, by omega⟩ ⟨k + 1 + j.1, by omega⟩ =
      ⟨k, by omega⟩ := Fin.ext (by
    rw [broomGraph_treeParent_val k s _ (by dsimp; omega)]
    exact Nat.min_eq_right (by dsimp; omega))
  exact hp ▸ (isTree_broomGraph k s).isChild_treeParent
    (by intro h; have := congrArg Fin.val h; dsimp at this; omega)

private theorem broomGraph_isChild_one (a b : ℕ) (h : 1 ≤ a + b) :
    (isTree_broomGraph a b).IsChild ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  refine ⟨?_, (isTree_broomGraph a b).isAncestor_root _ _⟩
  rw [broomGraph_adj]; by_cases ha0 : a = 0
  · exact Or.inr (Or.inr (Or.inl ⟨ha0.symm, by dsimp; omega⟩))
  · exact Or.inl ⟨rfl, by dsimp; omega⟩

private theorem broom_params_of_iso {W : Type*} {G : SimpleGraph W} {r₀ : W}
    {a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ = 0 ∨ 2 ≤ b₁) (hb₂ : b₂ = 0 ∨ 2 ≤ b₂)
    (e₁ : broomGraph a₁ b₁ ≃g G) (he₁0 : e₁ ⟨0, by omega⟩ = r₀)
    (e₂ : broomGraph a₂ b₂ ≃g G) (he₂0 : e₂ ⟨0, by omega⟩ = r₀) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  classical
  have hcard : a₁ + 1 + b₁ = a₂ + 1 + b₂ := by
    have := Nat.card_congr (e₁.trans e₂.symm).toEquiv; simpa using this
  have hcnt : (a₁ : ℝ) + (2 : ℝ) ^ b₁ = (a₂ : ℝ) + (2 : ℝ) ^ b₂ := by
    have h1 : ((broomGraph a₁ b₁).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) =
        (G.rootedSubtreeCount r₀ : ℝ) := by rw [← he₁0, ← e₁.rootedSubtreeCount_eq]
    have h2 : ((broomGraph a₂ b₂).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) =
        (G.rootedSubtreeCount r₀ : ℝ) := by rw [← he₂0, ← e₂.rootedSubtreeCount_eq]
    rw [broomGraph_rootedSubtreeCount] at h1 h2
    exact h1.trans h2.symm
  have hcnt_nat : a₁ + 2 ^ b₁ = a₂ + 2 ^ b₂ := by exact_mod_cast hcnt
  have hpow_ge : ∀ b : ℕ, b = 0 ∨ 2 ≤ b → b + 1 ≤ 2 ^ b := by
    rintro b (rfl | hb)
    · norm_num
    · induction b with | zero => omega | succ n ih =>
        rcases Nat.lt_or_ge n 2 with hn | hn
        · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num
        · rw [Nat.pow_succ]; have := ih hn; omega
  have hsub : 2 ^ b₁ - b₁ = 2 ^ b₂ - b₂ := by
    have := hpow_ge b₁ hb₁; have := hpow_ge b₂ hb₂; omega
  have hstrict : ∀ u v : ℕ, (u = 0 ∨ 2 ≤ u) → (v = 0 ∨ 2 ≤ v) → u < v →
      2 ^ u - u < 2 ^ v - v := by
    intro u v hu hv huv
    rcases hu with rfl | hu2
    · rcases hv with rfl | hv2
      · omega
      · have hle : 2 ^ 2 - 2 ≤ 2 ^ v - v := by
          clear huv
          induction v with | zero => omega | succ n ih =>
            rcases Nat.eq_or_lt_of_le hv2 with h | h
            · cases h; norm_num
            · have := ih (by omega); have := hpow_ge n (Or.inr (by omega))
              rw [Nat.pow_succ]; omega
        norm_num at hle ⊢; omega
    · induction v with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp huv) with rfl | hun
        · have := hpow_ge u (Or.inr hu2); rw [Nat.pow_succ]; omega
        · have := ih (Or.inr (by omega)) hun; have := hpow_ge n (Or.inr (by omega))
          rw [Nat.pow_succ]; omega
  have hb_eq : b₁ = b₂ := by
    rcases lt_trichotomy b₁ b₂ with h | h | h
    · exact absurd hsub (ne_of_lt (hstrict b₁ b₂ hb₁ hb₂ h))
    · exact h
    · exact absurd hsub.symm (ne_of_lt (hstrict b₂ b₁ hb₂ hb₁ h))
  exact ⟨by omega, hb_eq⟩

private theorem broomVal_one_zero (a : ℕ) :
    broomCountVal a 1 = broomCountVal (a + 1) 0 ∧
    broomTotVal a 1 = broomTotVal (a + 1) 0 := by
  have he : (broomGraphOneIsoZero a) ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
  have hc : ((broomGraph a 1).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) =
      ((broomGraph (a + 1) 0).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) := by
    rw [(broomGraphOneIsoZero a).rootedSubtreeCount_eq, he]
  have ht : ((broomGraph a 1).rootedSubtreeTotalOrder ⟨0, by omega⟩ : ℝ) =
      ((broomGraph (a + 1) 0).rootedSubtreeTotalOrder ⟨0, by omega⟩ : ℝ) := by
    rw [(broomGraphOneIsoZero a).rootedSubtreeTotalOrder_eq, he]
  rw [broomGraph_rootedSubtreeCount, broomGraph_rootedSubtreeCount] at hc
  rw [broomGraph_rootedSubtreeTotalOrder, broomGraph_rootedSubtreeTotalOrder] at ht
  exact ⟨hc, ht⟩

/-- On any finite vertex type of cardinality `k + 1 + s`, there is a tree `F` on `V` whose
`localMeanSubtreeOrder` at `r` equals that of `(broomGraph k s, 0)` (realized via a rooted graph
isomorphism from `broomGraph k s`). -/
theorem exists_broomGraph_iso_tree {V : Type*} [Finite V] (r : V) {k s : ℕ}
    (hk : k + 1 + s = Nat.card V) :
    ∃ F : SimpleGraph V, F.IsTree ∧
      F.localMeanSubtreeOrder r = (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let e₀ : Fin (k + 1 + s) ≃ V :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hk])).symm
  let e : Fin (k + 1 + s) ≃ V := e₀.trans (Equiv.swap (e₀ ⟨0, by omega⟩) r)
  have he0 : e ⟨0, by omega⟩ = r := by simp [e]
  let F : SimpleGraph V :=
    { Adj := fun x y ↦ (broomGraph k s).Adj (e.symm x) (e.symm y)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun x h ↦ (broomGraph k s).loopless.irrefl _ h⟩ }
  let iso : broomGraph k s ≃g F :=
    { toEquiv := e
      map_rel_iff' := fun {i j} ↦ by
        change (broomGraph k s).Adj (e.symm (e i)) (e.symm (e j)) ↔ _
        simp }
  exact ⟨F, iso.isTree_iff.mp (isTree_broomGraph k s),
    by rw [← he0, iso.localMeanSubtreeOrder_eq]; rfl⟩

/-- If `(G, r)` maximizes `localMeanSubtreeOrder r` among all trees on `V` and is not a rooted
broom, then there exists a tree `H` on `V` with the same local mean subtree order at `r` such that
either `H.localMeanSubtreeOrder r` is strictly less than that of some rooted broom
`(broomGraph (k - 1) (s + 1), 0)` of the same cardinality (with `1 ≤ k`), or `H` is a non-broom
tree with strictly fewer rooted subtrees containing `r`. -/
theorem IsTree.exists_better_tree_of_not_isBroomTree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsTree) (r : V) (hnot : ¬ G.IsBroomTree r)
    (hG_max : ∀ F : SimpleGraph V, F.IsTree →
      F.localMeanSubtreeOrder r ≤ G.localMeanSubtreeOrder r) :
    ∃ H : SimpleGraph V, H.IsTree ∧ H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
      ((∃ k s : ℕ, ∃ _hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
          H.localMeanSubtreeOrder r <
            (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
        (H.rootedSubtreeCount r < G.rootedSubtreeCount r ∧ ¬ H.IsBroomTree r)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset V := Finset.univ.filter fun u : V ↦
    ∃ c₁ c₂ : V, hG.IsChild r u c₁ ∧ hG.IsChild r u c₂ ∧ c₁ ≠ c₂ ∧ (hG.children r c₁).Nonempty
  obtain ⟨w₀, d₁₀, d₂₀, hd₁₀, hd₂₀, hd_ne₀, hne₀⟩ := hG.not_isBroomTree_exists_branch r hnot
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image S (fun u ↦ G.dist r u)
    ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, d₁₀, d₂₀, hd₁₀, hd₂₀, hd_ne₀, hne₀⟩⟩
  obtain ⟨c₁w, c₂w, hc₁w, hc₂w, hcw_ne, hcw_ch⟩ := (Finset.mem_filter.mp hw_mem).2
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  have hchild_broom : ∀ c : hBw.children rw₀ rw₀,
      ∃ (a b : ℕ), (b = 0 ∨ 2 ≤ b) ∧
        ∃ e : broomGraph a b ≃g hBw.branchGraph rw₀ c.1,
          e ⟨0, by omega⟩ = ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ := by
    intro c
    have hc_not :
        ¬ ¬ (hBw.branchGraph rw₀ c.1).IsBroomTree ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ := by
      intro hnot_c
      obtain ⟨u', d₁', d₂', hd₁', hd₂', hd_ne', hne'⟩ :=
        (hBw.isTree_branchGraph rw₀ c.1).not_isBroomTree_exists_branch
          ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ hnot_c
      have hu'_ch : ∀ x y : hBw.sector rw₀ c.1,
          ((hBw.isTree_branchGraph rw₀ c.1).IsChild ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ x y) →
          hG.IsChild r x.1.1 y.1.1 := by
        intro x y hxy
        rw [hBw.branchGraph_isChild_iff rw₀ c.1] at hxy
        exact (hG.branchGraph_isChild_iff r w x.1 y.1).mp hxy
      obtain ⟨z', hz'⟩ := hne'
      have hz'_ch : hG.IsChild r d₁'.1.1 z'.1.1 := hu'_ch d₁' z' hz'
      have hu'_in_S : u'.1.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, d₁'.1.1, d₂'.1.1,
        hu'_ch u' d₁' hd₁', hu'_ch u' d₂' hd₂', fun h ↦ hd_ne' (Subtype.ext (Subtype.ext h)),
        ⟨z'.1.1, hz'_ch⟩⟩
      have hu'_ne_w : u'.1.1 ≠ w := fun h ↦ by
        have hc_ne : c.1 ≠ rw₀ := c.2.ne_root
        have hanc1 : hBw.IsAncestor rw₀ c.1 u'.1 := u'.2
        have hu_eq : u'.1 = rw₀ := Subtype.ext h
        have hanc2 : hBw.IsAncestor rw₀ u'.1 c.1 := by
          rw [hu_eq]; exact hBw.isAncestor_root rw₀ c.1
        exact hc_ne ((hBw.isAncestor_antisymm (o := rw₀) hanc1 hanc2).trans hu_eq)
      have hdist_gt : G.dist r w < G.dist r u'.1.1 := by
        have hanc_wu : hG.IsAncestor r w u'.1.1 := u'.1.2
        have heq := hG.isAncestor_iff_dist_add_dist_eq.mp hanc_wu
        have hpos : 0 < G.dist w u'.1.1 := Nat.pos_of_ne_zero fun h0 ↦ hu'_ne_w
          ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
            (not_not_intro (hG.connected w u'.1.1))).symm
        omega
      have hle := hw_max u'.1.1 hu'_in_S
      omega
    obtain ⟨a, b, _, e, he0⟩ := (not_not.mp hc_not).iso_broomGraph
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · exact ⟨a, 0, Or.inl rfl, e, he0⟩
    · rcases Nat.eq_or_lt_of_le hb1 with rfl | hb2
      · refine ⟨a + 1, 0, Or.inl rfl, (broomGraphOneIsoZero a).symm.trans e, ?_⟩
        change e ((broomGraphOneIsoZero a).symm ⟨0, by omega⟩) =
          ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩
        have h0 : (broomGraphOneIsoZero a).symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
        rw [h0, he0]
      · exact ⟨a, b, Or.inr (by omega), e, he0⟩
  choose ac bc hbc_cases ec hec0 using hchild_broom
  let c₁' : hBw.children rw₀ rw₀ := ⟨⟨c₁w, hG.isAncestor_trans (hG.self_mem_sector r w) hc₁w.2⟩,
    (hG.branchGraph_isChild_iff r w rw₀ _).mpr hc₁w⟩
  let c₂' : hBw.children rw₀ rw₀ := ⟨⟨c₂w, hG.isAncestor_trans (hG.self_mem_sector r w) hc₂w.2⟩,
    (hG.branchGraph_isChild_iff r w rw₀ _).mpr hc₂w⟩
  have hc'_ne : c₁' ≠ c₂' := fun h ↦ hcw_ne (Subtype.mk.inj (Subtype.mk.inj h))
  let Cw := (Set.toFinite (hBw.children rw₀ rw₀)).toFinset
  have hc₁_mem : c₁'.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr c₁'.2
  have hc₂_mem : c₂'.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr c₂'.2
  let Cw_rest := (Cw.erase c₁'.1).erase c₂'.1
  have hbr_val : ∀ c : hBw.children rw₀ rw₀,
      ((hBw.branchGraph rw₀ c.1).rootedSubtreeCount ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ : ℝ) =
        broomCountVal (ac c) (bc c) ∧
      ((hBw.branchGraph rw₀ c.1).rootedSubtreeTotalOrder
          ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ : ℝ) =
        broomTotVal (ac c) (bc c) := fun c ↦ by
    rw [← hec0 c, ← (ec c).rootedSubtreeCount_eq, ← (ec c).rootedSubtreeTotalOrder_eq]
    exact broomGraph_rootedSubtree_values (ac c) (bc c)
  let P₃ : ℝ := ∏ c ∈ Cw_rest,
    (1 + ((hBw.branchGraph rw₀ c).rootedSubtreeCount ⟨c, hBw.self_mem_sector rw₀ c⟩ : ℝ))
  let S₃ : ℝ := ∑ c ∈ Cw_rest,
    branchContrib (hBw.branchGraph rw₀ c) ⟨c, hBw.self_mem_sector rw₀ c⟩
  have hP₃_eq : P₃ = ∏ c ∈ Cw_rest,
      (1 + (((hG.isTree_branchGraph r w).branchGraph rw₀ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector rw₀ c⟩ : ℝ)) := rfl
  have hS₃_eq : S₃ = ∑ c ∈ Cw_rest,
      (((hG.isTree_branchGraph r w).branchGraph rw₀ c).rootedSubtreeTotalOrder
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector rw₀ c⟩ : ℝ) /
      (1 + (((hG.isTree_branchGraph r w).branchGraph rw₀ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector rw₀ c⟩ : ℝ)) := rfl
  have hP₃_pos : 0 < P₃ := Finset.prod_pos fun c _ ↦ by
    have := (hBw.isTree_branchGraph rw₀ c).one_le_rootedSubtreeCount
      ⟨c, hBw.self_mem_sector rw₀ c⟩
    positivity
  obtain ⟨a₀, a₁, b₀, b₁, b₂, ha₀, ha₁, hb₂, haff⟩ := hG.affine_branch_to_root r w
  have hG_w_pair : ∀ (x₁ x₂ : hBw.children rw₀ rw₀) (hx_ne : x₁ ≠ x₂),
      (Cw.erase x₁.1).erase x₂.1 = Cw_rest →
      (Bw.rootedSubtreeCount rw₀ : ℝ) =
        P₃ * (1 + broomCountVal (ac x₁) (bc x₁)) * (1 + broomCountVal (ac x₂) (bc x₂)) ∧
      (Bw.rootedSubtreeTotalOrder rw₀ : ℝ) =
        (Bw.rootedSubtreeCount rw₀ : ℝ) *
          (1 + S₃ + broomTotVal (ac x₁) (bc x₁) / (1 + broomCountVal (ac x₁) (bc x₁)) +
            broomTotVal (ac x₂) (bc x₂) / (1 + broomCountVal (ac x₂) (bc x₂))) := by
    intro x₁ x₂ hx_ne hpair
    have hx₁_mem : x₁.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr x₁.2
    have hx₂_in : x₂.1 ∈ Cw.erase x₁.1 :=
      Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne.symm, (Set.Finite.mem_toFinset _).mpr x₂.2⟩
    have hprod := hBw.rootedSubtreeCount_eq_prod_children rw₀
    rw [← Finset.mul_prod_erase Cw _ hx₁_mem, ← Finset.mul_prod_erase (Cw.erase x₁.1) _ hx₂_in,
      hpair] at hprod
    have hcast : (Bw.rootedSubtreeCount rw₀ : ℝ) =
        (1 + ((hBw.branchGraph rw₀ x₁.1).rootedSubtreeCount
          ⟨x₁.1, hBw.self_mem_sector rw₀ x₁.1⟩ : ℝ)) *
        ((1 + ((hBw.branchGraph rw₀ x₂.1).rootedSubtreeCount
          ⟨x₂.1, hBw.self_mem_sector rw₀ x₂.1⟩ : ℝ)) * P₃) := by
      dsimp only [P₃]; exact_mod_cast hprod
    refine ⟨by rw [hcast, (hbr_val x₁).1, (hbr_val x₂).1]; ring, ?_⟩
    have htot := hBw.rootedSubtreeTotalOrder_eq_mul_children rw₀
    change (Bw.rootedSubtreeTotalOrder rw₀ : ℝ) = (Bw.rootedSubtreeCount rw₀ : ℝ) *
      (1 + ∑ c ∈ Cw, branchContrib (hBw.branchGraph rw₀ c) ⟨c, hBw.self_mem_sector rw₀ c⟩)
      at htot
    rw [← Finset.add_sum_erase Cw _ hx₁_mem, ← Finset.add_sum_erase (Cw.erase x₁.1) _ hx₂_in,
      hpair] at htot
    rw [htot]
    dsimp only [S₃]
    simp only [branchContrib, (hbr_val x₁).1, (hbr_val x₁).2, (hbr_val x₂).1, (hbr_val x₂).2]
    ring
  have hG_r := haff G hG (fun _ _ _ ↦ ⟨SimpleGraph.Iso.refl, rfl⟩) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
  have broom_suboptimal_of_eq_mean :
      ∀ (H : SimpleGraph V) (hH : H.IsTree),
        H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r →
        H.rootedSubtreeCount r < G.rootedSubtreeCount r →
        (∀ k s : ℕ, k + 1 + s = Nat.card V → ∀ e : broomGraph k s ≃g H,
          e ⟨0, by omega⟩ = r → s ≤ 2) →
        (∃ k s : ℕ, ∃ hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
          H.localMeanSubtreeOrder r <
            (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
        ¬ H.IsBroomTree r := by
    intro H _hH heq_m _hcnt_lt hs_le2
    by_cases hHB : H.IsBroomTree r
    · left
      obtain ⟨k, s, hk, e, he0⟩ := hHB.iso_broomGraph
      have hHm : H.localMeanSubtreeOrder r =
          (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ := by
        rw [← he0, e.localMeanSubtreeOrder_eq]
      have hn4 : 4 ≤ Nat.card V := by
        obtain ⟨z₁, hz₁⟩ := hcw_ch
        have hc2z : c₂w ≠ z₁ := fun h ↦ Set.disjoint_left.mp
          (hG.disjoint_sector_of_isChild_ne hc₁w hc₂w hcw_ne) hz₁.2 (h ▸ hG.self_mem_sector r c₂w)
        have hwz : w ≠ z₁ := fun h ↦ hG.notMem_sector_of_isChild hc₁w (h ▸ hz₁.2)
        have hm1 : c₂w ∉ ({z₁} : Finset V) := by simp [hc2z]
        have hm2 : c₁w ∉ ({c₂w, z₁} : Finset V) := by simp [hcw_ne, hz₁.ne]
        have hm3 : w ∉ ({c₁w, c₂w, z₁} : Finset V) := by simp [hc₁w.ne, hc₂w.ne, hwz]
        have h4w : ({w, c₁w, c₂w, z₁} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm2,
            Finset.card_insert_of_notMem hm1, Finset.card_singleton]
        rw [Nat.card_eq_fintype_card, ← h4w]; exact Finset.card_le_univ _
      have star_lt_broom1 : H.localMeanSubtreeOrder r = ((Nat.card V : ℝ) + 1) / 2 → False := by
        intro hH_eq
        obtain ⟨F, hF, hFm⟩ := exists_broomGraph_iso_tree r
          (show 1 + 1 + (Nat.card V - 2) = Nat.card V by omega)
        have hle := hG_max F hF
        obtain ⟨hN1, hT1⟩ := broomGraph_rootedSubtree_values 1 (Nat.card V - 2)
        have hlt_pow_nat : Nat.card V - 1 < 2 ^ (Nat.card V - 2) := by
          suffices h : ∀ m : ℕ, m + 3 < 2 ^ (m + 2) by
            have := h (Nat.card V - 4)
            rwa [show Nat.card V - 4 + 3 = Nat.card V - 1 by omega,
              show Nat.card V - 4 + 2 = Nat.card V - 2 by omega] at this
          intro m; induction m with
          | zero => norm_num
          | succ m ihm => rw [Nat.add_right_comm, Nat.pow_succ]; omega
        have hlt_pow : (Nat.card V : ℝ) - 1 < (2 : ℝ) ^ (Nat.card V - 2) := by
          have : ((Nat.card V - 1 : ℕ) : ℝ) < ((2 ^ (Nat.card V - 2) : ℕ) : ℝ) :=
            Nat.cast_lt.mpr hlt_pow_nat
          rw [Nat.cast_sub (by omega), Nat.cast_one] at this; exact_mod_cast this
        have hlt_1 : ((Nat.card V : ℝ) + 1) / 2 < F.localMeanSubtreeOrder r := by
          rw [hFm, localMeanSubtreeOrder_def, hN1, hT1, broomCountVal_def, broomTotVal_def]
          have hs_eq : ((Nat.card V - 2 : ℕ) : ℝ) = (Nat.card V : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hs_eq, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        linarith
      have hk1 : 1 ≤ k := by
        by_contra hk0; push Not at hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        apply star_lt_broom1; rw [hHm]
        obtain ⟨hN0, hT0⟩ := broomGraph_rootedSubtree_values 0 s
        rw [localMeanSubtreeOrder_def, hN0, hT0, ← hk, broomCountVal_def, broomTotVal_def]
        push_cast; field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]; ring
      rcases Nat.lt_or_ge s 3 with hs_lt3 | hs_ge3
      · rcases Nat.lt_or_ge s 2 with hs_lt2 | hs_ge2
        · exfalso; apply star_lt_broom1; rw [hHm]
          rcases Nat.eq_zero_or_pos s with rfl | hs1
          · obtain ⟨hN0, hT0⟩ := broomGraph_rootedSubtree_values k 0
            rw [localMeanSubtreeOrder_def, hN0, hT0, ← hk, broomCountVal_def, broomTotVal_def]
            push_cast; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
          · have hs_eq : s = 1 := by omega
            subst hs_eq
            have he0_1 : (broomGraphOneIsoZero k) ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
            rw [(broomGraphOneIsoZero k).localMeanSubtreeOrder_eq ⟨0, by omega⟩, he0_1]
            obtain ⟨hN0, hT0⟩ := broomGraph_rootedSubtree_values (k + 1) 0
            rw [localMeanSubtreeOrder_def, hN0, hT0, ← hk, broomCountVal_def, broomTotVal_def]
            push_cast; field_simp [show (k : ℝ) + 1 + 1 ≠ 0 by positivity]; ring
        · have hs_eq : s = 2 := by omega
          subst hs_eq
          by_cases hk2 : 2 ≤ k
          · exact ⟨k, 2, hk, hk1, by rw [hHm]; exact broomGraph_s2_lt_s3 k hk2⟩
          · exfalso
            have hk_eq : k = 1 := by omega
            subst hk_eq
            obtain ⟨z₁, hz₁⟩ := hcw_ch
            have hc2_z : c₂w ≠ z₁ := fun h ↦ Set.disjoint_left.mp
              (hG.disjoint_sector_of_isChild_ne hc₁w hc₂w hcw_ne)
              hz₁.2 (h ▸ hG.self_mem_sector r c₂w)
            have hm1 : c₂w ∉ ({z₁} : Finset V) := by simp [hc2_z]
            have hm2 : c₁w ∉ ({c₂w, z₁} : Finset V) := by simp [hcw_ne, hz₁.ne]
            have hm3 : r ∉ ({c₁w, c₂w, z₁} : Finset V) := by
              simp [hc₁w.ne_root.symm, hc₂w.ne_root.symm, hz₁.ne_root.symm]
            have h4 : ({r, c₁w, c₂w, z₁} : Finset V).card = 4 := by
              rw [Finset.card_insert_of_notMem hm3, Finset.card_insert_of_notMem hm2,
                Finset.card_insert_of_notMem hm1, Finset.card_singleton]
            have huniv : Finset.univ = ({r, c₁w, c₂w, z₁} : Finset V) :=
              (Finset.eq_univ_of_card ({r, c₁w, c₂w, z₁} : Finset V)
                (by rw [h4, Fintype.card_eq_nat_card]; omega)).symm
            have hwr : w = r := by
              by_contra hwr
              have hw_mem_u : w ∈ ({r, c₁w, c₂w, z₁} : Finset V) := huniv ▸ Finset.mem_univ w
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem_u
              rcases hw_mem_u with h | h | h | h
              · exact hwr h
              · exact G.loopless.irrefl w (h ▸ hc₁w.adj)
              · exact G.loopless.irrefl w (h ▸ hc₂w.adj)
              · rw [← h] at hz₁
                exact hG.notMem_sector_of_isChild hc₁w hz₁.2
            have hch_r : (Set.toFinite (hG.children r r)).toFinset = {c₁w, c₂w} := by
              ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
              refine ⟨fun hx ↦ ?_, ?_⟩
              · have hx_u : x ∈ ({r, c₁w, c₂w, z₁} : Finset V) := huniv ▸ Finset.mem_univ x
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
                rcases hx_u with rfl | rfl | rfl | rfl
                · exact (hx.ne_root rfl).elim
                · exact Or.inl rfl
                · exact Or.inr rfl
                · have hp1 := hG.isAncestor_treeParent_of_isChild hx
                  have hp2 := hG.isAncestor_treeParent_of_isChild hz₁
                  rw [hp1] at hp2; exact (hc₁w.ne_root hp2.symm).elim
              · rintro (rfl | rfl)
                · exact hwr ▸ hc₁w
                · exact hwr ▸ hc₂w
            have hch_c₁ : (Set.toFinite ((hG.isTree_branchGraph r c₁w).children
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ ⟨c₁w, hG.self_mem_sector r c₁w⟩)).toFinset =
                {⟨z₁, hz₁.2⟩} := by
              ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton,
                IsTree.mem_children_iff, hG.branchGraph_isChild_iff r c₁w, Subtype.ext_iff]
              refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hz₁⟩
              have hx_u : x.1 ∈ ({r, c₁w, c₂w, z₁} : Finset V) := huniv ▸ Finset.mem_univ x.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
              rcases hx_u with hxr | hxc₁ | hxc₂ | hxz₁
              · exact (hx.ne_root hxr).elim
              · exact (G.loopless.irrefl c₁w (by simpa [hxc₁] using hx.adj)).elim
              · exact (Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₁w hc₂w hcw_ne)
                  hx.2 (by rw [hxc₂]; exact hG.self_mem_sector r c₂w)).elim
              · exact hxz₁
            have hch_c₂ : (Set.toFinite ((hG.isTree_branchGraph r c₂w).children
                ⟨c₂w, hG.self_mem_sector r c₂w⟩ ⟨c₂w, hG.self_mem_sector r c₂w⟩)).toFinset = ∅ := by
              ext x; simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset,
                IsTree.mem_children_iff, hG.branchGraph_isChild_iff r c₂w]
              intro hx
              have hx_u : x.1 ∈ ({r, c₁w, c₂w, z₁} : Finset V) := huniv ▸ Finset.mem_univ x.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
              rcases hx_u with hxr | hxc₁ | hxc₂ | hxz₁
              · exact hx.ne_root hxr
              · exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₂w hc₁w hcw_ne.symm)
                  hx.2 (by rw [hxc₁]; exact hG.self_mem_sector r c₁w)
              · exact G.loopless.irrefl c₂w (by simpa [hxc₂] using hx.adj)
              · exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₂w hc₁w hcw_ne.symm)
                  hx.2 (by rw [hxz₁]; exact hz₁.2)
            have hch_z₁ : (Set.toFinite (((hG.isTree_branchGraph r c₁w).isTree_branchGraph
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ ⟨z₁, hz₁.2⟩).children
                ⟨⟨z₁, hz₁.2⟩, (hG.isTree_branchGraph r c₁w).self_mem_sector _ _⟩
                ⟨⟨z₁, hz₁.2⟩, (hG.isTree_branchGraph r c₁w).self_mem_sector _ _⟩)).toFinset =
                ∅ := by
              ext x; simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset,
                IsTree.mem_children_iff,
                (hG.isTree_branchGraph r c₁w).branchGraph_isChild_iff _ _,
                hG.branchGraph_isChild_iff r c₁w]
              intro hx
              have hx_u : x.1.1 ∈ ({r, c₁w, c₂w, z₁} : Finset V) := huniv ▸ Finset.mem_univ _
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx_u
              rcases hx_u with hxr | hxc₁ | hxc₂ | hxz₁
              · exact hx.ne_root hxr
              · exact hG.notMem_sector_of_isChild hz₁ (by rw [← hxc₁]; exact hx.2)
              · exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hc₁w hc₂w hcw_ne)
                  (hG.isAncestor_trans hz₁.2 hx.2) (by rw [hxc₂]; exact hG.self_mem_sector r c₂w)
              · exact G.loopless.irrefl z₁ (by simpa [hxz₁] using hx.adj)
            have hc₂_cnt : ((hG.branchGraph r c₂w).rootedSubtreeCount
                ⟨c₂w, hG.self_mem_sector r c₂w⟩ : ℝ) = 1 := by
              have h := (hG.isTree_branchGraph r c₂w).rootedSubtreeCount_eq_prod_children
                ⟨c₂w, hG.self_mem_sector r c₂w⟩
              rw [hch_c₂, Finset.prod_empty] at h; exact_mod_cast h
            have hc₂_tot : ((hG.branchGraph r c₂w).rootedSubtreeTotalOrder
                ⟨c₂w, hG.self_mem_sector r c₂w⟩ : ℝ) = 1 := by
              have h := (hG.isTree_branchGraph r c₂w).rootedSubtreeTotalOrder_eq_mul_children
                ⟨c₂w, hG.self_mem_sector r c₂w⟩
              change _ = _ * (1 + ∑ c ∈ _, branchContrib
                ((hG.isTree_branchGraph r c₂w).branchGraph ⟨c₂w, hG.self_mem_sector r c₂w⟩ c)
                ⟨c, (hG.isTree_branchGraph r c₂w).self_mem_sector _ c⟩) at h
              rw [hch_c₂, Finset.sum_empty, hc₂_cnt] at h; linarith
            have hz₁_cnt : (((hG.isTree_branchGraph r c₁w).branchGraph
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ ⟨z₁, hz₁.2⟩).rootedSubtreeCount
                ⟨⟨z₁, hz₁.2⟩, (hG.isTree_branchGraph r c₁w).self_mem_sector _ _⟩ : ℝ) = 1 := by
              have h := ((hG.isTree_branchGraph r c₁w).isTree_branchGraph
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ ⟨z₁, hz₁.2⟩).rootedSubtreeCount_eq_prod_children
                ⟨⟨z₁, hz₁.2⟩, (hG.isTree_branchGraph r c₁w).self_mem_sector _ _⟩
              rw [hch_z₁, Finset.prod_empty] at h; exact_mod_cast h
            have hz₁_tot : (((hG.isTree_branchGraph r c₁w).branchGraph
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ ⟨z₁, hz₁.2⟩).rootedSubtreeTotalOrder
                ⟨⟨z₁, hz₁.2⟩, (hG.isTree_branchGraph r c₁w).self_mem_sector _ _⟩ : ℝ) = 1 := by
              have h := ((hG.isTree_branchGraph r c₁w).isTree_branchGraph ⟨c₁w,
                hG.self_mem_sector r c₁w⟩ ⟨z₁, hz₁.2⟩).rootedSubtreeTotalOrder_eq_mul_children
                ⟨⟨z₁, hz₁.2⟩, (hG.isTree_branchGraph r c₁w).self_mem_sector _ _⟩
              change _ = _ * (1 + ∑ c ∈ _, branchContrib _ _) at h
              rw [hch_z₁, Finset.sum_empty, hz₁_cnt] at h; linarith
            have hc₁_cnt : ((hG.branchGraph r c₁w).rootedSubtreeCount
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ : ℝ) = 2 := by
              have h := (hG.isTree_branchGraph r c₁w).rootedSubtreeCount_eq_prod_children
                ⟨c₁w, hG.self_mem_sector r c₁w⟩
              rw [hch_c₁, Finset.prod_singleton] at h
              have h1 := congrArg (Nat.cast (R := ℝ)) h
              push_cast at h1; linarith [hz₁_cnt]
            have hc₁_tot : ((hG.branchGraph r c₁w).rootedSubtreeTotalOrder
                ⟨c₁w, hG.self_mem_sector r c₁w⟩ : ℝ) = 3 := by
              have h := (hG.isTree_branchGraph r c₁w).rootedSubtreeTotalOrder_eq_mul_children
                ⟨c₁w, hG.self_mem_sector r c₁w⟩
              change _ = _ * (1 + ∑ c ∈ _, branchContrib
                ((hG.isTree_branchGraph r c₁w).branchGraph ⟨c₁w, hG.self_mem_sector r c₁w⟩ c)
                ⟨c, (hG.isTree_branchGraph r c₁w).self_mem_sector _ c⟩) at h
              rw [hch_c₁, Finset.sum_singleton, hc₁_cnt, branchContrib, hz₁_cnt, hz₁_tot] at h
              linarith
            have hG_cnt : (G.rootedSubtreeCount r : ℝ) = 6 := by
              have h := hG.rootedSubtreeCount_eq_prod_children r
              rw [hch_r, Finset.prod_pair hcw_ne] at h
              have h1 := congrArg (Nat.cast (R := ℝ)) h
              push_cast at h1; rw [h1, hc₁_cnt, hc₂_cnt]; norm_num
            have hG_tot : (G.rootedSubtreeTotalOrder r : ℝ) = 15 := by
              have h := hG.rootedSubtreeTotalOrder_eq_mul_children r
              change _ = _ * (1 + ∑ c ∈ _, branchContrib
                (hG.branchGraph r c) ⟨c, hG.self_mem_sector r c⟩) at h
              rw [hch_r, Finset.sum_pair hcw_ne, hG_cnt, branchContrib, branchContrib,
                hc₁_cnt, hc₁_tot, hc₂_cnt, hc₂_tot] at h; linarith
            obtain ⟨hN12, hT12⟩ := broomGraph_rootedSubtree_values 1 2
            have heq_mean : (broomGraph 1 2).localMeanSubtreeOrder ⟨0, by omega⟩ =
                G.localMeanSubtreeOrder r := hHm.symm.trans heq_m
            rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def, hN12, hT12, hG_cnt, hG_tot,
              broomCountVal_def, broomTotVal_def] at heq_mean; norm_num at heq_mean
      · exact absurd (Nat.lt_of_lt_of_le (by omega : 2 < 3) hs_ge3)
          (Nat.not_lt_of_ge (hs_le2 k s hk e he0))
    · exact Or.inr hHB
  -- Case 1: two paths (`bc c₁' = 0 ∧ bc c₂' = 0`).
  have two_paths_case :
      ∀ (x₁ x₂ : hBw.children rw₀ rw₀) (hx_ne : x₁ ≠ x₂)
        (hx₁_Cw : x₁.1 = c₁'.1 ∨ x₁.1 = c₂'.1) (hx₂_Cw : x₂.1 = c₁'.1 ∨ x₂.1 = c₂'.1)
        (hpair : (Cw.erase x₁.1).erase x₂.1 = Cw_rest)
        (a₁ a₂ : ℕ), 1 ≤ a₁ → a₂ ≤ a₁ →
        ∀ (f₁ : broomGraph a₁ 0 ≃g hBw.branchGraph rw₀ x₁.1)
          (hf₁0 : f₁ ⟨0, by omega⟩ = ⟨x₁.1, hBw.self_mem_sector rw₀ x₁.1⟩)
          (f₂ : broomGraph a₂ 0 ≃g hBw.branchGraph rw₀ x₂.1)
          (hf₂0 : f₂ ⟨0, by omega⟩ = ⟨x₂.1, hBw.self_mem_sector rw₀ x₂.1⟩),
        ∃ H : SimpleGraph V, H.IsTree ∧ H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
          ((∃ k s : ℕ, ∃ hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
              H.localMeanSubtreeOrder r <
                (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
            (H.rootedSubtreeCount r < G.rootedSubtreeCount r ∧ ¬ H.IsBroomTree r)) := by
    intro x₁ x₂ hx_ne _hx₁_Cw _hx₂_Cw hpair a₁ a₂ ha₁ ha₂ f₁ hf₁0 f₂ hf₂0
    have hpair_symm : (Cw.erase x₂.1).erase x₁.1 = Cw_rest := by
      rw [Finset.erase_right_comm]; exact hpair
    obtain ⟨H₂, hH₂, hiso₂, hch₂, hchr₂, hNw₂, hTotw₂⟩ :=
      hG.broomBranch_detach_to_root r w hP₃_eq hS₃_eq x₂ x₁ hx_ne.symm
        hpair_symm a₂ 0 a₁ 0 (by omega) f₂ hf₂0 f₁ hf₁0
    have hNw₂' : ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
        P₃ * 2 * (1 + broomCountVal (a₁ - 1) 0) * (1 + broomCountVal a₂ 0) := by
      rw [hNw₂]; simp only [↓reduceIte]; ring
    have hTotw₂' : ((hH₂.branchGraph r w).rootedSubtreeTotalOrder
          ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
        ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + 1 / 2 + broomTotVal (a₁ - 1) 0 / (1 + broomCountVal (a₁ - 1) 0) +
            broomTotVal a₂ 0 / (1 + broomCountVal a₂ 0)) := by
      rw [hTotw₂]; simp only [↓reduceIte]; congr 1; ring
    obtain ⟨hN₁_pos, hN₁_lt, hN₂_gt, hslope⟩ := alg_two_paths a₁ a₂ ha₁ ha₂ hP₃_pos (S₃ := S₃)
    obtain ⟨hac_x₁, hbc_x₁⟩ := broom_params_of_iso (hbc_cases x₁) (Or.inl rfl)
      (ec x₁) (hec0 x₁) f₁ hf₁0
    obtain ⟨hac_x₂, hbc_x₂⟩ := broom_params_of_iso (hbc_cases x₂) (Or.inl rfl)
      (ec x₂) (hec0 x₂) f₂ hf₂0
    obtain ⟨hGw_cnt, hGw_tot⟩ := hG_w_pair x₁ x₂ hx_ne hpair
    rw [hac_x₁, hbc_x₁, hac_x₂, hbc_x₂] at hGw_cnt hGw_tot
    obtain ⟨hbr_c, hbr_t⟩ := broomVal_one_zero a₁
    rcases Nat.eq_zero_or_pos a₂ with rfl | ha₂_pos
    · obtain ⟨H₁, hH₁, hiso₁, hch₁, hchr₁, hNw₁, hTotw₁, hs_le2⟩ :=
        hG.broomBranch_detach_singleton_to_branch r w hP₃_eq hS₃_eq x₁ x₂ hx_ne hpair
          a₁ 0 f₁ hf₁0 f₂ hf₂0
      rw [Nat.zero_add, hbr_c] at hNw₁
      rw [Nat.zero_add, hbr_c, hbr_t] at hTotw₁
      simp only [↓reduceIte, mul_one, add_zero] at hN₁_pos hN₁_lt hslope
      rw [← hGw_cnt] at hN₁_lt hN₂_gt hslope
      rw [← hGw_tot] at hslope
      have hTotw₁'' := hTotw₁; rw [hNw₁] at hTotw₁''
      have hTotw₂'' := hTotw₂'; rw [hNw₂'] at hTotw₂''
      dsimp only [Bw, rw₀] at hN₁_lt hN₂_gt hslope
      obtain ⟨heq_m, hcnt_lt⟩ := hG.finish_two_candidates r w hG_max H₁ H₂ hH₁ hH₂
        hiso₁ hch₁ hchr₁ hiso₂ hch₂ hchr₂ hNw₁ hTotw₁'' hNw₂' hTotw₂''
        hN₁_pos hN₁_lt hN₂_gt hslope
      rcases broom_suboptimal_of_eq_mean H₁ hH₁ heq_m hcnt_lt (hs_le2 rfl) with h1 | h2
      · exact ⟨H₁, hH₁, heq_m, Or.inl h1⟩
      · exact ⟨H₁, hH₁, heq_m, Or.inr ⟨hcnt_lt, h2⟩⟩
    · obtain ⟨H₁, hH₁, hiso₁, hch₁, hchr₁, hNw₁, hTotw₁, hnot₁⟩ :=
        hG.broomBranch_detach_to_branch r w hP₃_eq hS₃_eq x₁ x₂ hx_ne hpair
          a₁ 0 a₂ 0 (by omega) f₁ hf₁0 f₂ hf₂0
      have hNw₁' : ((hH₁.branchGraph r w).rootedSubtreeCount
            ⟨w, hH₁.self_mem_sector r w⟩ : ℝ) =
          P₃ * (1 + broomCountVal (a₁ + 1) 0) * (1 + broomCountVal (a₂ - 1) 0) := by
        rw [hNw₁]; simp only [↓reduceIte, hbr_c]
      have hTotw₁' : ((hH₁.branchGraph r w).rootedSubtreeTotalOrder
            ⟨w, hH₁.self_mem_sector r w⟩ : ℝ) =
          ((hH₁.branchGraph r w).rootedSubtreeCount ⟨w, hH₁.self_mem_sector r w⟩ : ℝ) *
            (1 + S₃ + broomTotVal (a₁ + 1) 0 / (1 + broomCountVal (a₁ + 1) 0) +
              broomTotVal (a₂ - 1) 0 / (1 + broomCountVal (a₂ - 1) 0)) := by
        rw [hTotw₁]; simp only [↓reduceIte, hbr_c, hbr_t]
      have ha₂_ne : a₂ ≠ 0 := by omega
      simp only [ha₂_ne, ↓reduceIte] at hN₁_pos hN₁_lt hslope
      rw [← hGw_cnt] at hN₁_lt hN₂_gt hslope
      rw [← hGw_tot] at hslope
      have hTotw₁'' := hTotw₁'; rw [hNw₁'] at hTotw₁''
      have hTotw₂'' := hTotw₂'; rw [hNw₂'] at hTotw₂''
      dsimp only [Bw, rw₀] at hN₁_lt hN₂_gt hslope
      obtain ⟨heq_m, hcnt_lt⟩ := hG.finish_two_candidates r w hG_max H₁ H₂ hH₁ hH₂
        hiso₁ hch₁ hchr₁ hiso₂ hch₂ hchr₂ hNw₁' hTotw₁'' hNw₂' hTotw₂''
        hN₁_pos hN₁_lt hN₂_gt hslope
      exact ⟨H₁, hH₁, heq_m, Or.inr ⟨hcnt_lt, hnot₁⟩⟩
  -- Shared helper: attach sibling branch `x₂` to the star center of `x₁` (`2 ≤ b₁`, `1 ≤ a₂ + b₂`).
  have attach_to_star_cand :
      ∀ (x₁ x₂ : hBw.children rw₀ rw₀) (hx_ne : x₁ ≠ x₂)
        (hpair : (Cw.erase x₁.1).erase x₂.1 = Cw_rest)
        (a₁ b₁ a₂ b₂ : ℕ), 2 ≤ b₁ → 1 ≤ a₂ + b₂ →
        ∀ (f₁ : broomGraph a₁ b₁ ≃g hBw.branchGraph rw₀ x₁.1)
          (hf₁0 : f₁ ⟨0, by omega⟩ = ⟨x₁.1, hBw.self_mem_sector rw₀ x₁.1⟩)
          (f₂ : broomGraph a₂ b₂ ≃g hBw.branchGraph rw₀ x₂.1)
          (hf₂0 : f₂ ⟨0, by omega⟩ = ⟨x₂.1, hBw.self_mem_sector rw₀ x₂.1⟩),
        ∃ H : SimpleGraph V, ∃ hH : H.IsTree,
          (∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
            ∃ e : hH.branchGraph r u ≃g hG.branchGraph r u,
              e ⟨u, hH.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) ∧
          (∀ u : V, u ≠ r → u ∉ hG.sector r w → hH.children r u = hG.children r u) ∧
          (w ≠ r → hH.children r r = hG.children r r) ∧
          ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
            P₃ * (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂)) ∧
          ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
            ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) *
              (1 + S₃ + broomAugTotVal a₁ b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) /
                (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂))) ∧
          ¬ H.IsBroomTree r := by
    intro x₁ x₂ hx_ne hpair a₁ b₁ a₂ b₂ hb₁ hab₂ f₁ hf₁0 f₂ hf₂0
    let p₁ : hG.sector r w := (f₁ ⟨a₁, by omega⟩).1
    have hp₁_not : ¬ hBw.IsAncestor rw₀ x₂.1 p₁ := fun ha ↦
      Set.disjoint_left.mp
        (hBw.disjoint_sector_of_isChild_ne x₂.2 x₁.2 (Subtype.coe_ne_coe.mpr hx_ne.symm))
        ha (f₁ ⟨a₁, by omega⟩).2
    let hHB := IsTree.isTree_reattachGraph hBw x₂.2.ne_root hp₁_not
    obtain ⟨hN₁', hT₁'⟩ := hBw.reattach_branch_attach_broom x₁.2 x₂.2
      (Subtype.coe_ne_coe.mpr hx_ne) f₁ hf₁0 f₂ hf₂0
    have hp₁_ne : p₁ ≠ rw₀ := fun h ↦ by
      have hp₁_anc : hBw.IsAncestor rw₀ x₁.1 p₁ := (f₁ ⟨a₁, by omega⟩).2
      rw [h] at hp₁_anc
      exact x₁.2.ne_root (hBw.isAncestor_root_iff.mp hp₁_anc)
    have hch_rw₀ : hHB.children rw₀ rw₀ = hBw.children rw₀ rw₀ \ {x₂.1} := by
      rw [IsTree.reattach_children_root_eq hBw x₂.2.ne_root hp₁_not,
        ite_eq_right_iff.mpr (fun h ↦ (hp₁_ne h).elim)]
    have hother : ∀ c ∈ Cw_rest,
        ∃ e : hHB.branchGraph rw₀ c ≃g hBw.branchGraph rw₀ c,
          e ⟨c, hHB.self_mem_sector rw₀ c⟩ = ⟨c, hBw.self_mem_sector rw₀ c⟩ := by
      intro c hc
      have hc_Cw : c ∈ Cw := by
        rw [← hpair] at hc; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hc' : hBw.IsChild rw₀ rw₀ c := (Set.Finite.mem_toFinset _).mp hc_Cw
      have hcx₁ : c ≠ x₁.1 := by
        rw [← hpair] at hc; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hcx₂ : c ≠ x₂.1 := by rw [← hpair] at hc; exact Finset.ne_of_mem_erase hc
      have hx₂_not : x₂.1 ∉ hBw.sector rw₀ c := fun hv ↦
        Set.disjoint_left.mp (hBw.disjoint_sector_of_isChild_ne x₂.2 hc' hcx₂.symm)
          (hBw.self_mem_sector rw₀ x₂.1) hv
      have hpar_not : hBw.treeParent rw₀ x₂.1 ∉ hBw.sector rw₀ c := fun hp ↦ by
        rw [hBw.isAncestor_treeParent_of_isChild x₂.2] at hp
        exact hc'.ne_root (hBw.isAncestor_root_iff.mp hp)
      have hp₁_not_c : p₁ ∉ hBw.sector rw₀ c := fun hp ↦
        Set.disjoint_left.mp (hBw.disjoint_sector_of_isChild_ne x₁.2 hc' hcx₁.symm)
          (f₁ ⟨a₁, by omega⟩).2 hp
      exact ⟨IsTree.reattachBranchGraphIso hBw x₂.2.ne_root hp₁_not hc'.ne_root
        hx₂_not ⟨fun h ↦ (hpar_not h).elim, fun h ↦ (hp₁_not_c h).elim⟩, Subtype.ext rfl⟩
    obtain ⟨H, hH, hiso_u, hch_u, hchr, hNw, hTotw, e_tot, he_tot0⟩ :=
      hG.lift_and_eval_broom_reattach r w hP₃_eq hS₃_eq x₁ x₂ hx_ne hpair x₂.2.ne_root hp₁_not
        hN₁' hT₁' hother 0 (Or.inl ⟨rfl, hch_rw₀, rfl, rfl⟩)
    simp only [↓reduceIte, add_zero] at hNw hTotw
    refine ⟨H, hH, hiso_u, hch_u, hchr, hNw, hTotw, ?_⟩
    let lf : hG.sector r w := (f₁ ⟨a₁ + 1, by omega⟩).1
    let z₂ : hG.sector r w := (f₂ ⟨1, by omega⟩).1
    have hlf_ne : lf ≠ rw₀ := fun h ↦ by
      have hanc : hBw.IsAncestor rw₀ x₁.1 lf := (f₁ ⟨a₁ + 1, by omega⟩).2
      rw [h] at hanc
      exact x₁.2.ne_root (hBw.isAncestor_root_iff.mp hanc)
    have hlf_nx : lf ≠ x₂.1 := fun h ↦ by
      have hanc : lf ∈ hBw.sector rw₀ x₁.1 := (f₁ ⟨a₁ + 1, by omega⟩).2
      rw [h] at hanc
      exact Set.disjoint_left.mp
        (hBw.disjoint_sector_of_isChild_ne x₁.2 x₂.2 (Subtype.coe_ne_coe.mpr hx_ne))
        hanc (hBw.self_mem_sector rw₀ x₂.1)
    have hz₂_ne : z₂ ≠ rw₀ := fun h ↦ by
      have hanc : hBw.IsAncestor rw₀ x₂.1 z₂ := (f₂ ⟨1, by omega⟩).2
      rw [h] at hanc
      exact x₂.2.ne_root (hBw.isAncestor_root_iff.mp hanc)
    have hz₂_nx : z₂ ≠ x₂.1 := fun h ↦ by
      have h0 := congrArg Fin.val
        (f₂.injective (Subtype.ext (h.trans (congrArg Subtype.val hf₂0).symm)))
      dsimp [z₂] at h0; omega
    have hHB_px : hHB.IsChild rw₀ p₁ x₂.1 := by
      have hp : hHB.treeParent rw₀ x₂.1 = p₁ := by
        rw [IsTree.treeParent_reattachGraph hBw x₂.2.ne_root hp₁_not x₂.1 x₂.2.ne_root,
          IsTree.reattachParent_self]
      have hch := hHB.isChild_treeParent x₂.2.ne_root
      rwa [hp] at hch
    have hHB_pl : hHB.IsChild rw₀ p₁ lf := by
      have hp : hHB.treeParent rw₀ lf = p₁ := by
        rw [IsTree.treeParent_reattachGraph hBw x₂.2.ne_root hp₁_not lf hlf_ne,
          IsTree.reattachParent_of_ne hBw rw₀ x₂.1 p₁ hlf_nx,
          iso_branchGraph_treeParent_val hBw f₁ hf₁0 ⟨a₁ + 1, by omega⟩ (by dsimp; omega)]
        exact congrArg Subtype.val (congrArg f₁ (Fin.ext (by dsimp; omega)))
      have hch := hHB.isChild_treeParent hlf_ne
      rwa [hp] at hch
    have hHB_xz : hHB.IsChild rw₀ x₂.1 z₂ := by
      have hp : hHB.treeParent rw₀ z₂ = x₂.1 := by
        rw [IsTree.treeParent_reattachGraph hBw x₂.2.ne_root hp₁_not z₂ hz₂_ne,
          IsTree.reattachParent_of_ne hBw rw₀ x₂.1 p₁ hz₂_nx,
          iso_branchGraph_treeParent_val hBw f₂ hf₂0 ⟨1, by omega⟩ (by dsimp; omega)]
        exact congrArg Subtype.val ((congrArg f₂ (Fin.ext (by dsimp; omega))).trans hf₂0)
      have hch := hHB.isChild_treeParent hz₂_ne
      rwa [hp] at hch
    have he_symm0 : e_tot.symm rw₀ = ⟨w, hH.self_mem_sector r w⟩ := by
      apply e_tot.injective; rw [e_tot.apply_symm_apply, he_tot0]
    have hH_px : hH.IsChild r (e_tot.symm p₁).1 (e_tot.symm x₂.1).1 :=
      (hH.branchGraph_isChild_iff r w _ _).mp
        (isChild_of_iso hHB (hH.isTree_branchGraph r w) e_tot.symm he_symm0 hHB_px)
    have hH_pl : hH.IsChild r (e_tot.symm p₁).1 (e_tot.symm lf).1 :=
      (hH.branchGraph_isChild_iff r w _ _).mp
        (isChild_of_iso hHB (hH.isTree_branchGraph r w) e_tot.symm he_symm0 hHB_pl)
    have hH_xz : hH.IsChild r (e_tot.symm x₂.1).1 (e_tot.symm z₂).1 :=
      (hH.branchGraph_isChild_iff r w _ _).mp
        (isChild_of_iso hHB (hH.isTree_branchGraph r w) e_tot.symm he_symm0 hHB_xz)
    exact hH.not_isBroomTree_of_branch r (e_tot.symm p₁).1 (e_tot.symm x₂.1).1 (e_tot.symm lf).1
      (e_tot.symm z₂).1 hH_px hH_pl (fun h ↦ hlf_nx (e_tot.symm.injective (Subtype.ext h)).symm)
      hH_xz
  -- Case 2: two brooms (`2 ≤ bc c₁' ∧ 2 ≤ bc c₂'`).
  have two_brooms_case :
      2 ≤ bc c₁' → 2 ≤ bc c₂' →
      ∃ H : SimpleGraph V, H.IsTree ∧ H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
        ((∃ k s : ℕ, ∃ hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
            H.localMeanSubtreeOrder r <
              (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
          (H.rootedSubtreeCount r < G.rootedSubtreeCount r ∧ ¬ H.IsBroomTree r)) := by
    intro hb₁ hb₂
    have dir :
        ∀ (x₁ x₂ : hBw.children rw₀ rw₀), x₁ ≠ x₂ →
          (Cw.erase x₁.1).erase x₂.1 = Cw_rest → 2 ≤ bc x₁ → 2 ≤ bc x₂ →
          (let N := P₃ * (1 + broomCountVal (ac x₁) (bc x₁)) * (1 + broomCountVal (ac x₂) (bc x₂))
           let Tot := N * (1 + S₃ +
             broomTotVal (ac x₁) (bc x₁) / (1 + broomCountVal (ac x₁) (bc x₁)) +
             broomTotVal (ac x₂) (bc x₂) / (1 + broomCountVal (ac x₂) (bc x₂)))
           let N_A := P₃ * (1 + broomAugCountVal (ac x₁) (bc x₁) (broomCountVal (ac x₂) (bc x₂)))
           let Tot_A := N_A * (1 + S₃ +
             broomAugTotVal (ac x₁) (bc x₁) (broomCountVal (ac x₂) (bc x₂))
               (broomTotVal (ac x₂) (bc x₂)) /
             (1 + broomAugCountVal (ac x₁) (bc x₁) (broomCountVal (ac x₂) (bc x₂))))
           let N_F := P₃ * 2 * (1 + broomCountVal (ac x₁) (bc x₁)) *
             (1 + broomCountVal (ac x₂) (bc x₂ - 1))
           let Tot_F := N_F * (1 + S₃ + 1 / 2 +
             broomTotVal (ac x₁) (bc x₁) / (1 + broomCountVal (ac x₁) (bc x₁)) +
             broomTotVal (ac x₂) (bc x₂ - 1) / (1 + broomCountVal (ac x₂) (bc x₂ - 1)))
           0 < N_A ∧ N_A < N ∧ N < N_F ∧ (Tot - Tot_A) / (N - N_A) ≤ (Tot_F - Tot) / (N_F - N)) →
          ∃ H : SimpleGraph V, H.IsTree ∧ H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
            ((∃ k s : ℕ, ∃ hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
                H.localMeanSubtreeOrder r <
                  (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
              (H.rootedSubtreeCount r < G.rootedSubtreeCount r ∧ ¬ H.IsBroomTree r)) := by
      intro x₁ x₂ hx_ne hpair hx₁_b hx₂_b ⟨hNA_pos, hNA_lt, hNF_gt, hslope⟩
      obtain ⟨H₁, hH₁, hiso₁, hch₁, hchr₁, hNw₁, hTotw₁, hnot₁⟩ :=
        attach_to_star_cand x₁ x₂ hx_ne hpair (ac x₁) (bc x₁) (ac x₂) (bc x₂)
          hx₁_b (by omega) (ec x₁) (hec0 x₁) (ec x₂) (hec0 x₂)
      obtain ⟨H₂, hH₂, hiso₂, hch₂, hchr₂, hNw₂, hTotw₂⟩ :=
        hG.broomBranch_detach_to_root r w hP₃_eq hS₃_eq x₁ x₂ hx_ne hpair
          (ac x₁) (bc x₁) (ac x₂) (bc x₂) (by omega) (ec x₁) (hec0 x₁) (ec x₂) (hec0 x₂)
      have hx₂_ne0 : bc x₂ ≠ 0 := by omega
      have hNw₂' : ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
          P₃ * 2 * (1 + broomCountVal (ac x₁) (bc x₁)) *
            (1 + broomCountVal (ac x₂) (bc x₂ - 1)) := by
        rw [hNw₂]; simp only [hx₂_ne0, ↓reduceIte]
      have hTotw₂' : ((hH₂.branchGraph r w).rootedSubtreeTotalOrder
            ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
          ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) *
            (1 + S₃ + 1 / 2 + broomTotVal (ac x₁) (bc x₁) / (1 + broomCountVal (ac x₁) (bc x₁)) +
              broomTotVal (ac x₂) (bc x₂ - 1) / (1 + broomCountVal (ac x₂) (bc x₂ - 1))) := by
        rw [hTotw₂]; simp only [hx₂_ne0, ↓reduceIte]
      obtain ⟨hGw_cnt, hGw_tot⟩ := hG_w_pair x₁ x₂ hx_ne hpair
      rw [← hGw_cnt] at hNA_lt hNF_gt hslope
      rw [← hGw_tot] at hslope
      have hTotw₁' := hTotw₁; rw [hNw₁] at hTotw₁'
      have hTotw₂'' := hTotw₂'; rw [hNw₂'] at hTotw₂''
      dsimp only [Bw, rw₀] at hNA_lt hNF_gt hslope
      obtain ⟨heq_m, hcnt_lt⟩ := hG.finish_two_candidates r w hG_max H₁ H₂ hH₁ hH₂
        hiso₁ hch₁ hchr₁ hiso₂ hch₂ hchr₂ hNw₁ hTotw₁' hNw₂' hTotw₂''
        hNA_pos hNA_lt hNF_gt hslope
      exact ⟨H₁, hH₁, heq_m, Or.inr ⟨hcnt_lt, hnot₁⟩⟩
    rcases alg_two_brooms (ac c₁') (bc c₁') (ac c₂') (bc c₂') hb₁ hb₂ hP₃_pos (S₃ := S₃)
        with h1 | h2
    · exact dir c₁' c₂' hc'_ne rfl hb₁ hb₂ h1
    · rw [mul_right_comm P₃ (1 + broomCountVal (ac c₁') (bc c₁')) _,
        add_right_comm (1 + S₃)
          (broomTotVal (ac c₁') (bc c₁') / (1 + broomCountVal (ac c₁') (bc c₁'))) _] at h2
      exact dir c₂' c₁' hc'_ne.symm Finset.erase_right_comm hb₂ hb₁ h2
  -- Case 3: broom + nontrivial path (`2 ≤ bc x₁ ∧ 1 ≤ ac x₂ ∧ bc x₂ = 0`).
  have broom_path_case :
      ∀ (x₁ x₂ : hBw.children rw₀ rw₀) (hx_ne : x₁ ≠ x₂)
        (hx₁_Cw : x₁.1 = c₁'.1 ∨ x₁.1 = c₂'.1) (hx₂_Cw : x₂.1 = c₁'.1 ∨ x₂.1 = c₂'.1)
        (hpair : (Cw.erase x₁.1).erase x₂.1 = Cw_rest)
        (a₁ b₁ a₂ : ℕ), 2 ≤ b₁ → 1 ≤ a₂ →
        ∀ (f₁ : broomGraph a₁ b₁ ≃g hBw.branchGraph rw₀ x₁.1)
          (hf₁0 : f₁ ⟨0, by omega⟩ = ⟨x₁.1, hBw.self_mem_sector rw₀ x₁.1⟩)
          (f₂ : broomGraph a₂ 0 ≃g hBw.branchGraph rw₀ x₂.1)
          (hf₂0 : f₂ ⟨0, by omega⟩ = ⟨x₂.1, hBw.self_mem_sector rw₀ x₂.1⟩),
        ∃ H : SimpleGraph V, H.IsTree ∧ H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
          ((∃ k s : ℕ, ∃ hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
              H.localMeanSubtreeOrder r <
                (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
            (H.rootedSubtreeCount r < G.rootedSubtreeCount r ∧ ¬ H.IsBroomTree r)) := by
    intro x₁ x₂ hx_ne _hx₁_Cw _hx₂_Cw hpair a₁ b₁ a₂ hb₁ ha₂ f₁ hf₁0 f₂ hf₂0
    obtain ⟨H₁, hH₁, hiso₁, hch₁, hchr₁, hNw₁, hTotw₁, hnot₁⟩ :=
      attach_to_star_cand x₁ x₂ hx_ne hpair a₁ b₁ a₂ 0 hb₁ (by omega) f₁ hf₁0 f₂ hf₂0
    obtain ⟨H₂, hH₂, hiso₂, hch₂, hchr₂, hNw₂, hTotw₂⟩ :=
      hG.broomBranch_detach_to_root r w hP₃_eq hS₃_eq x₁ x₂ hx_ne hpair
        a₁ b₁ a₂ 0 (by omega) f₁ hf₁0 f₂ hf₂0
    have hNw₂' : ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
        P₃ * 2 * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal (a₂ - 1) 0) := by
      rw [hNw₂]; simp only [↓reduceIte]
    have hTotw₂' : ((hH₂.branchGraph r w).rootedSubtreeTotalOrder
          ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
        ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + 1 / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
            broomTotVal (a₂ - 1) 0 / (1 + broomCountVal (a₂ - 1) 0)) := by
      rw [hTotw₂]; simp only [↓reduceIte]
    obtain ⟨hN₁_pos, hN₁_lt, hN₂_gt, hslope⟩ := alg_broom_path a₁ b₁ a₂ hb₁ ha₂ hP₃_pos (S₃ := S₃)
    obtain ⟨hac₁, hbc₁⟩ := broom_params_of_iso (hbc_cases x₁) (Or.inr hb₁)
      (ec x₁) (hec0 x₁) f₁ hf₁0
    obtain ⟨hac₂, hbc₂⟩ := broom_params_of_iso (hbc_cases x₂) (Or.inl rfl)
      (ec x₂) (hec0 x₂) f₂ hf₂0
    obtain ⟨hGw_cnt, hGw_tot⟩ := hG_w_pair x₁ x₂ hx_ne hpair
    rw [hac₁, hbc₁, hac₂, hbc₂] at hGw_cnt hGw_tot
    rw [← hGw_cnt] at hN₁_lt hN₂_gt hslope
    rw [← hGw_tot] at hslope
    have hTotw₁' := hTotw₁; rw [hNw₁] at hTotw₁'
    have hTotw₂'' := hTotw₂'; rw [hNw₂'] at hTotw₂''
    dsimp only [Bw, rw₀] at hN₁_lt hN₂_gt hslope
    obtain ⟨heq_m, hcnt_lt⟩ := hG.finish_two_candidates r w hG_max H₁ H₂ hH₁ hH₂
      hiso₁ hch₁ hchr₁ hiso₂ hch₂ hchr₂ hNw₁ hTotw₁' hNw₂' hTotw₂''
      hN₁_pos hN₁_lt hN₂_gt hslope
    exact ⟨H₁, hH₁, heq_m, Or.inr ⟨hcnt_lt, hnot₁⟩⟩
  have cast_broom : ∀ {c : hBw.children rw₀ rw₀} {a' b' : ℕ},
      ac c = a' → bc c = b' →
      ∃ f : broomGraph a' b' ≃g hBw.branchGraph rw₀ c.1,
        f ⟨0, by omega⟩ = ⟨c.1, hBw.self_mem_sector rw₀ c.1⟩ := by
    rintro c a' b' rfl rfl; exact ⟨ec c, hec0 c⟩
  -- Case 4: broom + leaf (`2 ≤ bc c₁' ∧ ac c₂' = 0 ∧ bc c₂' = 0`).
  have broom_leaf_case :
      2 ≤ bc c₁' → ac c₂' = 0 → bc c₂' = 0 →
      ∃ H : SimpleGraph V, H.IsTree ∧ H.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
        ((∃ k s : ℕ, ∃ hk : k + 1 + s = Nat.card V, 1 ≤ k ∧
            H.localMeanSubtreeOrder r <
              (broomGraph (k - 1) (s + 1)).localMeanSubtreeOrder ⟨0, by omega⟩) ∨
          (H.rootedSubtreeCount r < G.rootedSubtreeCount r ∧ ¬ H.IsBroomTree r)) := by
    intro hb₁ ha₂ hb₂
    obtain ⟨hec₂', hec₂'0⟩ := cast_broom ha₂ hb₂
    let p₁ : hG.sector r w := (ec c₁' ⟨ac c₁', by omega⟩).1
    have hsec_c₂ : hBw.sector rw₀ c₂'.1 = {c₂'.1} :=
      leaf_sec_singleton hBw c₂'.2 hec₂' hec₂'0
    have hc₂_not_c₁ : c₂'.1 ∉ hBw.sector rw₀ c₁'.1 := fun hv ↦
      Set.disjoint_left.mp
        (hBw.disjoint_sector_of_isChild_ne c₂'.2 c₁'.2 (Subtype.coe_ne_coe.mpr hc'_ne.symm))
        (hBw.self_mem_sector rw₀ c₂'.1) hv
    have hp₁_not : ¬ hBw.IsAncestor rw₀ c₂'.1 p₁ := by
      change p₁ ∉ hBw.sector rw₀ c₂'.1; rw [hsec_c₂, Set.mem_singleton_iff]
      exact fun h ↦ hc₂_not_c₁ (h ▸ (ec c₁' ⟨ac c₁', by omega⟩).2)
    let hHB₁ := IsTree.isTree_reattachGraph hBw c₂'.2.ne_root hp₁_not
    obtain ⟨eb₁, heb₁0⟩ := IsTree.reattach_leaf_attach_broom hBw c₁'.2 c₂'.2.ne_root
      hsec_c₂ hc₂_not_c₁ (ec c₁') (hec0 c₁')
    have hbr₁ : ((hHB₁.branchGraph rw₀ c₁'.1).rootedSubtreeCount
          ⟨c₁'.1, hHB₁.self_mem_sector rw₀ c₁'.1⟩ : ℝ) =
          broomCountVal (ac c₁') (bc c₁' + 1) ∧
        ((hHB₁.branchGraph rw₀ c₁'.1).rootedSubtreeTotalOrder
          ⟨c₁'.1, hHB₁.self_mem_sector rw₀ c₁'.1⟩ : ℝ) =
          broomTotVal (ac c₁') (bc c₁' + 1) := by
      rw [← heb₁0, ← eb₁.rootedSubtreeCount_eq, ← eb₁.rootedSubtreeTotalOrder_eq]
      exact broomGraph_rootedSubtree_values (ac c₁') (bc c₁' + 1)
    have hp₁_ne : p₁ ≠ rw₀ := fun h ↦ by
      have hf := (ec c₁' ⟨ac c₁', by omega⟩).2
      change hBw.IsAncestor rw₀ c₁'.1 p₁ at hf
      rw [h] at hf
      exact c₁'.2.ne_root (hBw.isAncestor_root_iff.mp hf)
    have hch_rw₀ : hHB₁.children rw₀ rw₀ = hBw.children rw₀ rw₀ \ {c₂'.1} := by
      rw [IsTree.reattach_children_root_eq hBw c₂'.2.ne_root hp₁_not,
        ite_eq_right_iff.mpr (fun h ↦ (hp₁_ne h).elim)]
    have hother : ∀ c ∈ Cw_rest,
        ∃ e : hHB₁.branchGraph rw₀ c ≃g hBw.branchGraph rw₀ c,
          e ⟨c, hHB₁.self_mem_sector rw₀ c⟩ = ⟨c, hBw.self_mem_sector rw₀ c⟩ := by
      intro c hc
      have hc_Cw : c ∈ Cw := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hc' : hBw.IsChild rw₀ rw₀ c := (Set.Finite.mem_toFinset _).mp hc_Cw
      have hcx₁ : c ≠ c₁'.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
      have hcx₂ : c ≠ c₂'.1 := Finset.ne_of_mem_erase hc
      have hc₂_not : c₂'.1 ∉ hBw.sector rw₀ c := fun hv ↦
        Set.disjoint_left.mp (hBw.disjoint_sector_of_isChild_ne c₂'.2 hc' hcx₂.symm)
          (hBw.self_mem_sector rw₀ c₂'.1) hv
      have hpar_not : hBw.treeParent rw₀ c₂'.1 ∉ hBw.sector rw₀ c := fun hp ↦ by
        rw [hBw.isAncestor_treeParent_of_isChild c₂'.2] at hp
        exact hc'.ne_root (hBw.isAncestor_root_iff.mp hp)
      have hp₁_not_c : p₁ ∉ hBw.sector rw₀ c := fun hp ↦
        Set.disjoint_left.mp (hBw.disjoint_sector_of_isChild_ne c₁'.2 hc' hcx₁.symm)
          (ec c₁' ⟨ac c₁', by omega⟩).2 hp
      exact ⟨IsTree.reattachBranchGraphIso hBw c₂'.2.ne_root hp₁_not hc'.ne_root
        hc₂_not ⟨fun h ↦ (hpar_not h).elim, fun h ↦ (hp₁_not_c h).elim⟩, Subtype.ext rfl⟩
    obtain ⟨H₁, hH₁, hiso₁, hch₁, hchr₁, hNw₁, hTotw₁, e_tot, he_tot0⟩ :=
      hG.lift_and_eval_broom_reattach r w hP₃_eq hS₃_eq c₁' c₂' hc'_ne rfl
        c₂'.2.ne_root hp₁_not hbr₁.1 hbr₁.2 hother 0 (Or.inl ⟨rfl, hch_rw₀, rfl, rfl⟩)
    simp only [↓reduceIte, add_zero] at hNw₁ hTotw₁
    obtain ⟨H₂, hH₂, hiso₂, hch₂, hchr₂, hNw₂, hTotw₂⟩ :=
      hG.broomBranch_detach_to_root r w hP₃_eq hS₃_eq c₂' c₁' hc'_ne.symm
        Finset.erase_right_comm 0 0 (ac c₁') (bc c₁') (by omega)
        hec₂' hec₂'0 (ec c₁') (hec0 c₁')
    have hb₁_ne : bc c₁' ≠ 0 := by omega
    have hcnt0 : broomCountVal 0 0 = 1 := by simp [broomCountVal_def]
    have htot0 : broomTotVal 0 0 = 1 := by simp [broomTotVal_def]
    have hNw₂' : ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
        P₃ * 2 * 2 * (1 + broomCountVal (ac c₁') (bc c₁' - 1)) := by
      rw [hNw₂]; simp only [hb₁_ne, ↓reduceIte, hcnt0]; ring
    have hTotw₂' : ((hH₂.branchGraph r w).rootedSubtreeTotalOrder
          ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) =
        ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + 1 / 2 + 1 / 2 +
            broomTotVal (ac c₁') (bc c₁' - 1) / (1 + broomCountVal (ac c₁') (bc c₁' - 1))) := by
      rw [hTotw₂]; simp only [hb₁_ne, ↓reduceIte, hcnt0, htot0]; congr 1; norm_num
    have hGw_leaf :
        (Bw.rootedSubtreeCount rw₀ : ℝ) = P₃ * 2 * (1 + broomCountVal (ac c₁') (bc c₁')) ∧
        (Bw.rootedSubtreeTotalOrder rw₀ : ℝ) =
          (Bw.rootedSubtreeCount rw₀ : ℝ) *
            (1 + S₃ + 1 / 2 + broomTotVal (ac c₁') (bc c₁') /
              (1 + broomCountVal (ac c₁') (bc c₁'))) := by
      obtain ⟨h1, h2⟩ := hG_w_pair c₁' c₂' hc'_ne rfl
      rw [ha₂, hb₂] at h1 h2
      rw [hcnt0] at h1 h2; rw [htot0] at h2
      refine ⟨by linarith, by rw [h2]; ring⟩
    obtain ⟨hN₁_pos, hN₁_lt, hN₂_gt, hslope⟩ :=
      alg_broom_leaf (ac c₁') (bc c₁') hb₁ hP₃_pos (S₃ := S₃)
    rw [← hGw_leaf.1] at hN₁_lt hN₂_gt hslope
    rw [← hGw_leaf.2] at hslope
    dsimp only [Bw, rw₀] at hN₁_lt hN₂_gt hslope
    have hTotw₁' := hTotw₁; rw [hNw₁] at hTotw₁'
    have hTotw₂'' := hTotw₂'; rw [hNw₂'] at hTotw₂''
    obtain ⟨heq_m, hcnt_lt⟩ := hG.finish_two_candidates r w hG_max H₁ H₂ hH₁ hH₂
      hiso₁ hch₁ hchr₁ hiso₂ hch₂ hchr₂ hNw₁ hTotw₁' hNw₂' hTotw₂''
      hN₁_pos hN₁_lt hN₂_gt hslope
    by_cases hH₁_broom : H₁.IsBroomTree r
    · refine ⟨H₁, hH₁, heq_m, Or.inl ?_⟩
      obtain ⟨k, s, hk, e₁, he₁0⟩ := hH₁_broom.iso_broomGraph
      have he_symm0 : e_tot.symm rw₀ = ⟨w, hH₁.self_mem_sector r w⟩ := by
        apply e_tot.injective; rw [e_tot.apply_symm_apply, he_tot0]
      let c₁_H : V := (e_tot.symm c₁'.1).1
      have hH₁_wc₁ : hH₁.IsChild r w c₁_H := by
        have hch_x₁ : hHB₁.IsChild rw₀ rw₀ c₁'.1 := by
          rw [← IsTree.mem_children_iff, hch_rw₀]
          exact ⟨c₁'.2, fun h ↦ hc'_ne (Subtype.ext h)⟩
        rw [← hH₁.branchGraph_isChild_iff r w ⟨w, hH₁.self_mem_sector r w⟩
          ⟨c₁_H, (e_tot.symm c₁'.1).2⟩]
        have h1 := isChild_of_iso hHB₁ (hH₁.isTree_branchGraph r w) e_tot.symm he_symm0 hch_x₁
        rwa [he_symm0] at h1
      let ep₁ : broomGraph (ac c₁') (bc c₁' + 1) ≃g hH₁.branchGraph r c₁_H :=
        eb₁.trans
          ((branchGraphIsoOfIso hHB₁ (hH₁.isTree_branchGraph r w)
              e_tot.symm he_symm0 c₁'.1).trans
            (hH₁.branchGraphIso hH₁_wc₁.2))
      let p₁_H : V := (ep₁ ⟨ac c₁', by omega⟩).1
      have hep₁0 : ep₁ ⟨0, by omega⟩ = ⟨c₁_H, hH₁.self_mem_sector r c₁_H⟩ := by
        have hstep : (branchGraphIsoOfIso hHB₁ (hH₁.isTree_branchGraph r w)
            e_tot.symm he_symm0 c₁'.1) (eb₁ ⟨0, by omega⟩) =
            ⟨e_tot.symm c₁'.1,
              (hH₁.isTree_branchGraph r w).self_mem_sector ⟨w, hH₁.self_mem_sector r w⟩
                (e_tot.symm c₁'.1)⟩ :=
          Subtype.ext (congrArg e_tot.symm (congrArg Subtype.val heb₁0))
        change (hH₁.branchGraphIso hH₁_wc₁.2)
          ((branchGraphIsoOfIso hHB₁ (hH₁.isTree_branchGraph r w)
            e_tot.symm he_symm0 c₁'.1) (eb₁ ⟨0, by omega⟩)) = _
        rw [hstep]
        exact hH₁.branchGraphIso_root hH₁_wc₁.2
      have hp₁_eq : (ep₁ ⟨ac c₁', by omega⟩).1 = p₁_H := rfl
      let z_ch : Fin (bc c₁' + 1) → V := fun j ↦ (ep₁ ⟨ac c₁' + 1 + j.1, by omega⟩).1
      have hz_ch_isChild : ∀ j : Fin (bc c₁' + 1), hH₁.IsChild r p₁_H (z_ch j) := fun j ↦ by
        rw [← hp₁_eq, ← hH₁.branchGraph_isChild_iff r c₁_H]
        exact isChild_of_iso (isTree_broomGraph (ac c₁') (bc c₁' + 1))
          (hH₁.isTree_branchGraph r c₁_H) ep₁ hep₁0
          (broomGraph_isChild_star (ac c₁') (bc c₁' + 1) j)
      have hz_ch_inj : Function.Injective z_ch := fun j₁ j₂ h ↦ by
        have := congrArg Fin.val (ep₁.injective (Subtype.ext h))
        dsimp at this; exact Fin.ext (by omega)
      have hpar_e₁ : ∀ a b : V, hH₁.IsChild r a b →
          (e₁.symm b).1 ≠ 0 ∧ min ((e₁.symm b).1 - 1) k = (e₁.symm a).1 := by
        intro a b hab
        have he_symm0_e₁ : e₁.symm r = ⟨0, by omega⟩ :=
          e₁.injective (by rw [e₁.apply_symm_apply, he₁0])
        have hbr : (isTree_broomGraph k s).IsChild ⟨0, by omega⟩ (e₁.symm a) (e₁.symm b) :=
          isChild_of_iso hH₁ (isTree_broomGraph k s) e₁.symm he_symm0_e₁ hab
        have hb0 : (e₁.symm b).1 ≠ 0 := fun h0 ↦ hbr.ne_root (Fin.ext h0)
        have hp := congrArg Fin.val ((isTree_broomGraph k s).isAncestor_treeParent_of_isChild hbr)
        rw [broomGraph_treeParent_val k s (e₁.symm b) hb0] at hp
        exact ⟨hb0, hp⟩
      obtain ⟨h0_0, hp_0⟩ := hpar_e₁ p₁_H (z_ch ⟨0, by omega⟩) (hz_ch_isChild ⟨0, by omega⟩)
      obtain ⟨h0_1, hp_1⟩ := hpar_e₁ p₁_H (z_ch ⟨1, by omega⟩) (hz_ch_isChild ⟨1, by omega⟩)
      obtain ⟨h0_2, hp_2⟩ := hpar_e₁ p₁_H (z_ch ⟨2, by omega⟩) (hz_ch_isChild ⟨2, by omega⟩)
      have hne01 : (e₁.symm (z_ch ⟨0, by omega⟩)).1 ≠ (e₁.symm (z_ch ⟨1, by omega⟩)).1 :=
        fun h ↦ absurd (e₁.symm.injective (Fin.ext h)) (fun h' ↦ by
          have := hz_ch_inj h'; injection this; omega)
      have hne02 : (e₁.symm (z_ch ⟨0, by omega⟩)).1 ≠ (e₁.symm (z_ch ⟨2, by omega⟩)).1 :=
        fun h ↦ by have := hz_ch_inj (e₁.symm.injective (Fin.ext h)); injection this; omega
      have hne12 : (e₁.symm (z_ch ⟨1, by omega⟩)).1 ≠ (e₁.symm (z_ch ⟨2, by omega⟩)).1 :=
        fun h ↦ by have := hz_ch_inj (e₁.symm.injective (Fin.ext h)); injection this; omega
      have hp₁_idx : (e₁.symm p₁_H).1 = k := by omega
      have hs_ge : bc c₁' + 1 ≤ s := by
        let f_inj : Fin (bc c₁' + 1) → Fin s := fun j ↦
          ⟨(e₁.symm (z_ch j)).1 - (k + 1), by
            obtain ⟨_, hpj⟩ := hpar_e₁ p₁_H (z_ch j) (hz_ch_isChild j)
            omega⟩
        have hinj : Function.Injective f_inj := fun j₁ j₂ h ↦ by
          obtain ⟨_, hp1⟩ := hpar_e₁ p₁_H (z_ch j₁) (hz_ch_isChild j₁)
          obtain ⟨_, hp2⟩ := hpar_e₁ p₁_H (z_ch j₂) (hz_ch_isChild j₂)
          have hval := congrArg Fin.val h
          dsimp [f_inj] at hval
          exact hz_ch_inj (e₁.symm.injective (Fin.ext (by omega)))
        simpa using Fintype.card_le_of_injective f_inj hinj
      have hs_le : s ≤ bc c₁' + 1 := by
        have hp₁_e₁ : e₁ ⟨k, by omega⟩ = p₁_H := by
          have : ⟨k, by omega⟩ = e₁.symm p₁_H := Fin.ext hp₁_idx.symm
          rw [this, e₁.apply_symm_apply]
        have he₁_ch : ∀ i : Fin s, hH₁.IsChild r p₁_H (e₁ ⟨k + 1 + i.1, by omega⟩) := fun i ↦ by
          rw [← hp₁_e₁]
          exact isChild_of_iso (isTree_broomGraph k s) hH₁ e₁ he₁0 (broomGraph_isChild_star k s i)
        have hep_symm0 : ep₁.symm ⟨c₁_H, hH₁.self_mem_sector r c₁_H⟩ = ⟨0, by omega⟩ :=
          ep₁.injective (by rw [ep₁.apply_symm_apply, hep₁0])
        have hpar_ep₁ : ∀ (i : Fin s) (hi_sec : e₁ ⟨k + 1 + i.1, by omega⟩ ∈ hH₁.sector r c₁_H),
            ac c₁' + 1 ≤ (ep₁.symm ⟨e₁ ⟨k + 1 + i.1, by omega⟩, hi_sec⟩).1 := by
          intro i hi_sec
          have hsub : (hH₁.isTree_branchGraph r c₁_H).IsChild ⟨c₁_H, hH₁.self_mem_sector r c₁_H⟩
              (ep₁ ⟨ac c₁', by omega⟩) ⟨e₁ ⟨k + 1 + i.1, by omega⟩, hi_sec⟩ := by
            rw [hH₁.branchGraph_isChild_iff r c₁_H]
            exact he₁_ch i
          have hbr := isChild_of_iso (hH₁.isTree_branchGraph r c₁_H)
            (isTree_broomGraph (ac c₁') (bc c₁' + 1)) ep₁.symm hep_symm0 hsub
          rw [ep₁.symm_apply_apply] at hbr
          have h0 : (ep₁.symm ⟨e₁ ⟨k + 1 + i.1, by omega⟩, hi_sec⟩).1 ≠ 0 :=
            fun h ↦ hbr.ne_root (Fin.ext h)
          have hp := congrArg Fin.val
            ((isTree_broomGraph (ac c₁') (bc c₁' + 1)).isAncestor_treeParent_of_isChild hbr)
          rw [broomGraph_treeParent_val (ac c₁') (bc c₁' + 1) _ h0] at hp
          dsimp at hp; omega
        let g_inj : Fin s → Fin (bc c₁' + 1) := fun i ↦
          let yi := e₁ ⟨k + 1 + i.1, by omega⟩
          have hyi_sec : yi ∈ hH₁.sector r c₁_H :=
            hH₁.isAncestor_trans (ep₁ ⟨ac c₁', by omega⟩).2 (he₁_ch i).2
          have hlo := hpar_ep₁ i hyi_sec
          have hhi := (ep₁.symm ⟨yi, hyi_sec⟩).isLt
          ⟨(ep₁.symm ⟨yi, hyi_sec⟩).1 - (ac c₁' + 1), by omega⟩
        have hinj : Function.Injective g_inj := fun i₁ i₂ h ↦ by
          have hval := congrArg Fin.val h
          dsimp [g_inj] at hval
          have hyi₁_sec : e₁ ⟨k + 1 + i₁.1, by omega⟩ ∈ hH₁.sector r c₁_H :=
            hH₁.isAncestor_trans (ep₁ ⟨ac c₁', by omega⟩).2 (he₁_ch i₁).2
          have hyi₂_sec : e₁ ⟨k + 1 + i₂.1, by omega⟩ ∈ hH₁.sector r c₁_H :=
            hH₁.isAncestor_trans (ep₁ ⟨ac c₁', by omega⟩).2 (he₁_ch i₂).2
          have h1 := hpar_ep₁ i₁ hyi₁_sec
          have h2 := hpar_ep₁ i₂ hyi₂_sec
          have heq_ep : ep₁.symm ⟨e₁ ⟨k + 1 + i₁.1, by omega⟩, hyi₁_sec⟩ =
              ep₁.symm ⟨e₁ ⟨k + 1 + i₂.1, by omega⟩, hyi₂_sec⟩ :=
            Fin.ext (by omega)
          have heq_v := congrArg Fin.val
            (e₁.injective (Subtype.mk.inj (ep₁.symm.injective heq_ep)))
          dsimp at heq_v; exact Fin.ext (by omega)
        simpa using Fintype.card_le_of_injective g_inj hinj
      have hs_eq : s = bc c₁' + 1 := Nat.le_antisymm hs_le hs_ge
      have hH₁_c₁z : ∃ z : V, hH₁.IsChild r c₁_H z := by
        refine ⟨(ep₁ ⟨1, by omega⟩).1, ?_⟩
        rw [← hH₁.branchGraph_isChild_iff r c₁_H ⟨c₁_H, hH₁.self_mem_sector r c₁_H⟩
          (ep₁ ⟨1, by omega⟩)]
        have h1 := isChild_of_iso (isTree_broomGraph (ac c₁') (bc c₁' + 1))
          (hH₁.isTree_branchGraph r c₁_H) ep₁ hep₁0
          (broomGraph_isChild_one (ac c₁') (bc c₁' + 1) (by omega))
        rwa [hep₁0] at h1
      obtain ⟨z₁, hz₁⟩ := hH₁_c₁z
      have hCw_empty : Cw_rest = ∅ := by
        ext c; simp only [Finset.notMem_empty, iff_false]
        intro hc
        have hc_Cw : c ∈ Cw := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
        have hc' : hBw.IsChild rw₀ rw₀ c := (Set.Finite.mem_toFinset _).mp hc_Cw
        have hcx₁ : c ≠ c₁'.1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
        have hcx₂ : c ≠ c₂'.1 := Finset.ne_of_mem_erase hc
        have hH₁_wc : hH₁.IsChild r w (e_tot.symm c).1 := by
          have hch_c : hHB₁.IsChild rw₀ rw₀ c := by
            rw [← IsTree.mem_children_iff, hch_rw₀]
            exact ⟨hc', hcx₂⟩
          rw [← hH₁.branchGraph_isChild_iff r w ⟨w, hH₁.self_mem_sector r w⟩ (e_tot.symm c)]
          have h1 := isChild_of_iso hHB₁ (hH₁.isTree_branchGraph r w) e_tot.symm he_symm0 hch_c
          rwa [he_symm0] at h1
        exact hH₁.not_isBroomTree_of_branch r w c₁_H (e_tot.symm c).1 z₁ hH₁_wc₁ hH₁_wc
          (fun h ↦ hcx₁ (e_tot.symm.injective (Subtype.ext h)).symm) hz₁ hH₁_broom
      have hP₃_one : P₃ = 1 := by dsimp [P₃]; rw [hCw_empty, Finset.prod_empty]
      have hS₃_zero : S₃ = 0 := by dsimp [S₃]; rw [hCw_empty, Finset.sum_empty]
      have hanc_G_to_H₁ : ∀ x : V, hG.IsAncestor r x w → x ≠ w →
          hH₁.IsAncestor r x w ∧ hH₁.children r x = hG.children r x := by
        intro x hxw hxw_ne
        have hx_not_w : x ∉ hG.sector r w := fun hx ↦
          hxw_ne (hG.isAncestor_antisymm hxw (hG.mem_sector_iff.mp hx))
        have hch_eq : hH₁.children r x = hG.children r x := by
          by_cases hxr : x = r
          · rw [hxr]; exact hchr₁ (fun hwr ↦ hxw_ne (hxr.trans hwr.symm))
          · exact hch₁ x hxr hx_not_w
        refine ⟨?_, hch_eq⟩
        induction hd : G.dist x w generalizing x with
        | zero => exact (hxw_ne (hG.connected.dist_eq_zero_iff.mp hd)).elim
        | succ m ihm =>
          obtain ⟨c, hxc, hcw⟩ :=
            (hG.mem_sector_ne_iff_existsUnique_child.mp ⟨hxw, hxw_ne.symm⟩).exists
          have hxc_H : hH₁.IsChild r x c :=
            hH₁.mem_children_iff.mp (hch_eq ▸ hG.mem_children_iff.mpr hxc)
          by_cases hcw_eq : c = w
          · exact hcw_eq ▸ hxc_H.2
          · have hdist_c : G.dist c w = m := by
              have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp hxc.2
              have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hcw
              have h3 := hG.isAncestor_iff_dist_add_dist_eq.mp hxw
              have hdist1 : G.dist x c = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hxc.adj
              omega
            have hcw_H := ihm c hcw hcw_eq
              (fun hc_in ↦ hcw_eq (hG.isAncestor_antisymm hcw (hG.mem_sector_iff.mp hc_in)))
              (by by_cases hcr : c = r
                  · rw [hcr]; exact hchr₁ (fun hwr ↦ hcw_eq (hcr.trans hwr.symm))
                  · exact hch₁ c hcr (fun hc_in ↦
                      hcw_eq (hG.isAncestor_antisymm hcw (hG.mem_sector_iff.mp hc_in))))
              hdist_c
            exact hH₁.isAncestor_trans hxc_H.2 hcw_H
      have hG_path : ∀ x : V, hG.IsAncestor r x w → x ≠ w →
          ∃ c : V, hG.children r x = {c} ∧ hG.IsAncestor r c w := by
        intro x hxw hxw_ne
        obtain ⟨hxw_H, hch_eq⟩ := hanc_G_to_H₁ x hxw hxw_ne
        obtain ⟨c, hxc, hcw⟩ :=
          (hG.mem_sector_ne_iff_existsUnique_child.mp ⟨hxw, hxw_ne.symm⟩).exists
        refine ⟨c, ?_, hcw⟩
        ext y; refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hxc⟩
        by_contra hyc
        have hxc_H : hH₁.IsChild r x c :=
          hH₁.mem_children_iff.mp (hch_eq ▸ hG.mem_children_iff.mpr hxc)
        have hy_H : hH₁.IsChild r x y :=
          hH₁.mem_children_iff.mp (hch_eq ▸ hG.mem_children_iff.mpr hy)
        have hcw_H : hH₁.IsAncestor r c w := by
          by_cases hcw_eq : c = w
          · exact hcw_eq ▸ hH₁.self_mem_sector r w
          · exact (hanc_G_to_H₁ c hcw hcw_eq).1
        obtain ⟨d', hcd', _⟩ := (hH₁.mem_sector_ne_iff_existsUnique_child.mp
          ⟨hH₁.isAncestor_trans hcw_H hH₁_wc₁.2, fun h ↦ by
            rw [← h] at hcw_H
            exact hH₁_wc₁.ne (hH₁.isAncestor_antisymm hH₁_wc₁.2 hcw_H)⟩).exists
        exact hH₁.not_isBroomTree_of_branch r x c y d' hxc_H hy_H (Ne.symm hyc) hcd' hH₁_broom
      obtain ⟨hG_cnt_path, hG_tot_path⟩ := hG.path_to_branch_values r w hG_path
      let d := G.dist r w
      have hGw_cnt : (Bw.rootedSubtreeCount rw₀ : ℝ) =
          2 * (1 + broomCountVal (ac c₁') (bc c₁')) := by
        rw [hGw_leaf.1, hP₃_one]; ring
      have hGw_tot : (Bw.rootedSubtreeTotalOrder rw₀ : ℝ) =
          3 * (1 + broomCountVal (ac c₁') (bc c₁')) + 2 * broomTotVal (ac c₁') (bc c₁') := by
        have hne : 1 + broomCountVal (ac c₁') (bc c₁') ≠ 0 := by rw [broomCountVal_def]; positivity
        rw [hGw_leaf.2, hGw_cnt, hS₃_zero]; field_simp [hne]; ring
      have hk_eq_d : k = d + 1 + ac c₁' := by
        have hbr_dist : ∀ (a b m : ℕ) (hm : m ≤ a),
            (broomGraph a b).dist ⟨0, by omega⟩ ⟨m, by omega⟩ = m := by
          intro a b m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hanc : (isTree_broomGraph a b).IsAncestor ⟨0, by omega⟩
                ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
              have hp : (isTree_broomGraph a b).treeParent ⟨0, by omega⟩ ⟨m + 1, by omega⟩ =
                  ⟨m, by omega⟩ := Fin.ext (by
                rw [broomGraph_treeParent_val a b _ (by dsimp; omega)]
                dsimp; exact Nat.min_eq_left (by omega))
              exact hp ▸ (isTree_broomGraph a b).treeParent_isAncestor
                (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
            have heq := (isTree_broomGraph a b).isAncestor_iff_dist_add_dist_eq.mp hanc
            have hadj : (broomGraph a b).Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
              rw [broomGraph_adj]; exact Or.inl ⟨rfl, by dsimp; omega⟩
            have hd1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
            have hm' := ihm (by omega); omega
        have hdist_rp : H₁.dist r p₁_H = k := by
          have h1 : (broomGraph k s).dist ⟨0, by omega⟩ ⟨k, by omega⟩ =
              H₁.dist (e₁ ⟨0, by omega⟩) (e₁ ⟨k, by omega⟩) :=
            (e₁.dist_eq ⟨0, by omega⟩ ⟨k, by omega⟩).symm
          have hp₁_e₁ : e₁ ⟨k, by omega⟩ = p₁_H := by
            have : ⟨k, by omega⟩ = e₁.symm p₁_H := Fin.ext hp₁_idx.symm
            rw [this, e₁.apply_symm_apply]
          rw [he₁0, hp₁_e₁, hbr_dist k s k le_rfl] at h1; exact h1.symm
        have hdist_c₁p : H₁.dist c₁_H p₁_H = ac c₁' := by
          have hstep : ∀ (m : ℕ) (hm : m ≤ ac c₁'),
              H₁.dist c₁_H (ep₁ ⟨m, by omega⟩).1 = m := by
            intro m; induction m with
            | zero =>
              intro _; have h0 : (ep₁ ⟨0, by omega⟩).1 = c₁_H := congrArg Subtype.val hep₁0
              rw [h0]; exact SimpleGraph.dist_self
            | succ m ihm =>
              intro hm
              have hbr : (isTree_broomGraph (ac c₁') (bc c₁' + 1)).IsChild ⟨0, by omega⟩
                  ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
                have hp : (isTree_broomGraph (ac c₁') (bc c₁' + 1)).treeParent ⟨0, by omega⟩
                    ⟨m + 1, by omega⟩ = ⟨m, by omega⟩ := Fin.ext (by
                  rw [broomGraph_treeParent_val (ac c₁') (bc c₁' + 1) _ (by dsimp; omega)]
                  dsimp; exact Nat.min_eq_left (by omega))
                exact hp ▸ (isTree_broomGraph (ac c₁') (bc c₁' + 1)).isChild_treeParent
                  (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
              have hmap := isChild_of_iso (isTree_broomGraph (ac c₁') (bc c₁' + 1))
                (hH₁.isTree_branchGraph r c₁_H) ep₁ hep₁0 hbr
              rw [hH₁.branchGraph_isChild_iff r c₁_H] at hmap
              have hanc1 : hH₁.IsAncestor r c₁_H (ep₁ ⟨m, by omega⟩).1 := (ep₁ ⟨m, by omega⟩).2
              have heq1 := hH₁.isAncestor_iff_dist_add_dist_eq.mp hanc1
              have heq2 := hH₁.isAncestor_iff_dist_add_dist_eq.mp
                (hH₁.isAncestor_trans hanc1 hmap.2)
              have heq3 := hH₁.isAncestor_iff_dist_add_dist_eq.mp hmap.2
              have hadj := SimpleGraph.dist_eq_one_iff_adj.mpr hmap.adj
              have hm' := ihm (by omega); omega
          rw [← hp₁_eq]; exact hstep (ac c₁') le_rfl
        have hdist_rw : H₁.dist r w = d := by
          have hstep : ∀ (m : ℕ) (x : V), hG.IsAncestor r x w → G.dist r x = m →
              H₁.dist r x = m := by
            intro m; induction m with
            | zero =>
              intro x _ h0
              have hxr : x = r := ((G.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
                (not_not_intro (hG.connected r x))).symm
              rw [hxr]; exact SimpleGraph.dist_self
            | succ m ihm =>
              intro x hxw hm
              have hxr : x ≠ r := fun h ↦ by rw [h, SimpleGraph.dist_self] at hm; omega
              let p := hG.treeParent r x
              have hpx : hG.IsChild r p x := hG.isChild_treeParent hxr
              have hpw : hG.IsAncestor r p w := hG.isAncestor_trans hpx.2 hxw
              have hpw_ne : p ≠ w := fun h ↦ by
                have heq := hG.isAncestor_antisymm (o := r) (h ▸ hxw) hpx.2
                exact G.loopless.irrefl p (heq ▸ hpx.adj)
              obtain ⟨hpw_H, hch_p⟩ := hanc_G_to_H₁ p hpw hpw_ne
              have hpx_H : hH₁.IsChild r p x :=
                hH₁.mem_children_iff.mp (hch_p ▸ hG.mem_children_iff.mpr hpx)
              have hdist_p : G.dist r p = m := by
                have heq := hG.isAncestor_iff_dist_add_dist_eq.mp hpx.2
                have hadj := SimpleGraph.dist_eq_one_iff_adj.mpr hpx.adj; omega
              have hIH := ihm p hpw hdist_p
              have heq_H := hH₁.isAncestor_iff_dist_add_dist_eq.mp hpx_H.2
              have hadj_H := SimpleGraph.dist_eq_one_iff_adj.mpr hpx_H.adj; omega
          exact hstep d w (hG.self_mem_sector r w) rfl
        have hanc_wc₁ : hH₁.IsAncestor r w c₁_H := hH₁_wc₁.2
        have hanc_c₁p : hH₁.IsAncestor r c₁_H p₁_H := hp₁_eq ▸ (ep₁ ⟨ac c₁', by omega⟩).2
        have heq1 := hH₁.isAncestor_iff_dist_add_dist_eq.mp hanc_wc₁
        have heq2 := hH₁.isAncestor_iff_dist_add_dist_eq.mp
          (hH₁.isAncestor_trans hanc_wc₁ hanc_c₁p)
        have heq3 := hH₁.isAncestor_iff_dist_add_dist_eq.mp hanc_c₁p
        have hdist_wc₁ : H₁.dist w c₁_H = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hH₁_wc₁.adj
        omega
      have hH₁_mean : H₁.localMeanSubtreeOrder r =
          (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ := by
        have h1 := e₁.localMeanSubtreeOrder_eq ⟨0, by omega⟩; rw [he₁0] at h1; exact h1.symm
      have htie : s * 2 ^ s ≤ k * (k + 1) := by
        have heq_br : (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ =
            G.localMeanSubtreeOrder r := hH₁_mean.symm.trans heq_m
        rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def] at heq_br
        have hN_br_pos : (0 : ℝ) < ((broomGraph k s).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) :=
          Nat.cast_pos.mpr ((isTree_broomGraph k s).one_le_rootedSubtreeCount _)
        have hN_G_pos : (0 : ℝ) < (G.rootedSubtreeCount r : ℝ) :=
          Nat.cast_pos.mpr (hG.one_le_rootedSubtreeCount r)
        have hcross : ((broomGraph k s).rootedSubtreeTotalOrder ⟨0, by omega⟩ : ℝ) *
            (G.rootedSubtreeCount r : ℝ) =
            (G.rootedSubtreeTotalOrder r : ℝ) *
              ((broomGraph k s).rootedSubtreeCount ⟨0, by omega⟩ : ℝ) := by
          rw [div_eq_div_iff (ne_of_gt hN_br_pos) (ne_of_gt hN_G_pos)] at heq_br
          exact heq_br
        obtain ⟨hN_br, hT_br⟩ := broomGraph_rootedSubtree_values k s
        dsimp only [Bw, rw₀] at hGw_cnt hGw_tot
        rw [hN_br, hT_br, hG_cnt_path, hG_tot_path, hGw_cnt, hGw_tot] at hcross
        simp only [broomCountVal_def, broomTotVal_def] at hcross
        have hd_eq : (G.dist r w : ℝ) = (d : ℝ) := rfl
        rw [hd_eq] at hcross
        have hpow_s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (bc c₁') := by
          rw [hs_eq, pow_succ]; ring
        have hk_real : (k : ℝ) = (d : ℝ) + 1 + (ac c₁' : ℝ) := by exact_mod_cast hk_eq_d
        have hs_real : (s : ℝ) = (bc c₁' : ℝ) + 1 := by exact_mod_cast hs_eq
        rw [hk_real, hs_real, hpow_s] at hcross
        have hdiff : ((ac c₁' : ℝ) + 1) *
            (((ac c₁' : ℝ) + ((bc c₁' : ℝ) + 1)) * (2 * (2 : ℝ) ^ bc c₁') -
              ((d : ℝ) + 1 + (ac c₁' : ℝ)) * ((d : ℝ) + 2)) = 0 := by
          have hring : ((ac c₁' : ℝ) + 1) *
              (((ac c₁' : ℝ) + ((bc c₁' : ℝ) + 1)) * (2 * (2 : ℝ) ^ bc c₁') -
                ((d : ℝ) + 1 + (ac c₁' : ℝ)) * ((d : ℝ) + 2)) =
              2 * ((((d : ℝ) + 1 + (ac c₁' : ℝ)) * (2 * (2 : ℝ) ^ bc c₁') +
                ((d : ℝ) + 1 + (ac c₁' : ℝ)) * (((d : ℝ) + 1 + (ac c₁' : ℝ)) + 1) / 2 +
                (((bc c₁' : ℝ) + 1) + 2) * (2 * (2 : ℝ) ^ bc c₁') / 2) *
                ((d : ℝ) + 2 * (1 + ((ac c₁' : ℝ) + (2 : ℝ) ^ bc c₁'))) -
              ((d : ℝ) * ((d : ℝ) + 1) / 2 +
                (d : ℝ) * (2 * (1 + ((ac c₁' : ℝ) + (2 : ℝ) ^ bc c₁'))) +
                (3 * (1 + ((ac c₁' : ℝ) + (2 : ℝ) ^ bc c₁')) +
                  2 * ((ac c₁' : ℝ) * (2 : ℝ) ^ bc c₁' +
                    (ac c₁' : ℝ) * ((ac c₁' : ℝ) + 1) / 2 +
                    ((bc c₁' : ℝ) + 2) * (2 : ℝ) ^ bc c₁' / 2))) *
                (((d : ℝ) + 1 + (ac c₁' : ℝ)) + 2 * (2 : ℝ) ^ bc c₁')) := by ring
          rw [hring, sub_eq_zero.mpr hcross, mul_zero]
        have hac_pos : (0 : ℝ) < (ac c₁' : ℝ) + 1 := by positivity
        have hzero : ((ac c₁' : ℝ) + ((bc c₁' : ℝ) + 1)) * (2 * (2 : ℝ) ^ bc c₁') =
            ((d : ℝ) + 1 + (ac c₁' : ℝ)) * ((d : ℝ) + 2) :=
          sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (ne_of_gt hac_pos))
        rw [← hk_real, ← hs_real, ← hpow_s] at hzero
        have hnat : (ac c₁' + s) * 2 ^ s = k * (d + 2) := by exact_mod_cast hzero
        calc
          s * 2 ^ s ≤ (ac c₁' + s) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          _ = k * (d + 2) := hnat
          _ ≤ k * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      exact ⟨k, s, hk, by omega, by
        rw [hH₁_mean]
        exact broomGraph_step_star_of_tie_ineq k s (by omega) (by omega) htie⟩
    · exact ⟨H₁, hH₁, heq_m, Or.inr ⟨hcnt_lt, hH₁_broom⟩⟩
  have ha₁1_of_zero : ∀ {a : ℕ} (f : broomGraph a 0 ≃g hBw.branchGraph rw₀ c₁'.1),
      f ⟨0, by omega⟩ = ⟨c₁'.1, hBw.self_mem_sector rw₀ c₁'.1⟩ → 1 ≤ a := by
    intro a f hf0
    by_contra ha0; push Not at ha0
    have ha0' : a = 0 := by omega
    subst ha0'
    obtain ⟨z₁, hz₁⟩ := hcw_ch
    have hz₁_sec : z₁ ∈ hG.sector r w := hG.isAncestor_trans hc₁w.2 hz₁.2
    have hz₁_ch : hBw.IsChild rw₀ c₁'.1 ⟨z₁, hz₁_sec⟩ :=
      (hG.branchGraph_isChild_iff r w _ _).mpr hz₁
    have hsub : Subsingleton (Fin (0 + 1 + 0)) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    have heq := congrArg f (Subsingleton.elim (f.symm ⟨⟨z₁, hz₁_sec⟩, hz₁_ch.2⟩) ⟨0, by omega⟩)
    rw [f.apply_symm_apply, hf0] at heq
    have hval : z₁ = c₁w := congrArg (fun p : hBw.sector rw₀ c₁'.1 ↦ p.1.1) heq
    exact G.loopless.irrefl c₁w (hval ▸ hz₁.adj)
  rcases hbc_cases c₁' with hb₁0 | hb₁2 <;> rcases hbc_cases c₂' with hb₂0 | hb₂2
  · obtain ⟨f₁, hf₁0⟩ := cast_broom rfl hb₁0
    obtain ⟨f₂, hf₂0⟩ := cast_broom rfl hb₂0
    have ha₁1 := ha₁1_of_zero f₁ hf₁0
    rcases le_or_gt (ac c₂') (ac c₁') with hle | hlt
    · exact two_paths_case c₁' c₂' hc'_ne (Or.inl rfl) (Or.inr rfl) rfl
        (ac c₁') (ac c₂') ha₁1 hle f₁ hf₁0 f₂ hf₂0
    · exact two_paths_case c₂' c₁' hc'_ne.symm (Or.inr rfl) (Or.inl rfl)
        Finset.erase_right_comm (ac c₂') (ac c₁') (by omega) (by omega) f₂ hf₂0 f₁ hf₁0
  · obtain ⟨f₁, hf₁0⟩ := cast_broom rfl hb₁0
    have ha₁1 := ha₁1_of_zero f₁ hf₁0
    exact broom_path_case c₂' c₁' hc'_ne.symm (Or.inr rfl) (Or.inl rfl)
      Finset.erase_right_comm (ac c₂') (bc c₂') (ac c₁') hb₂2 ha₁1
      (ec c₂') (hec0 c₂') f₁ hf₁0
  · rcases Nat.eq_zero_or_pos (ac c₂') with ha₂0 | ha₂1
    · exact broom_leaf_case hb₁2 ha₂0 hb₂0
    · obtain ⟨f₂, hf₂0⟩ := cast_broom rfl hb₂0
      exact broom_path_case c₁' c₂' hc'_ne (Or.inl rfl) (Or.inr rfl) rfl
        (ac c₁') (bc c₁') (ac c₂') hb₁2 ha₂1 (ec c₁') (hec0 c₁') f₂ hf₂0
  · exact two_brooms_case hb₁2 hb₂2

/-- **Cambie–Wagner–Wang broom upper bound**: among all trees on $n$ vertices with a fixed root,
the local mean order of subtrees containing the root is maximized only by rooted broom graphs
`(broomGraph k s, 0)` with $k + 1 + s = n$. -/
theorem IsTree.localMeanSubtreeOrder_le_broom {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    (∃ (k s : ℕ) (hk : k + 1 + s = Nat.card V),
      T.localMeanSubtreeOrder r ≤
        (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩) ∧
    ((∀ (k s : ℕ) (hk : k + 1 + s = Nat.card V),
        (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ ≤ T.localMeanSubtreeOrder r) →
      T.IsBroomTree r) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hex_max : ∀ (N : ℕ) (G₀ : SimpleGraph V) (hG₀ : G₀.IsTree),
      G₀.rootedSubtreeCount r = N →
      (∀ F : SimpleGraph V, F.IsTree → F.localMeanSubtreeOrder r ≤ G₀.localMeanSubtreeOrder r) →
      G₀.IsBroomTree r := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro G₀ hG₀ hN hG₀_max
      by_contra hnot
      obtain ⟨H, hH, heq_m, hcase⟩ := hG₀.exists_better_tree_of_not_isBroomTree r hnot hG₀_max
      rcases hcase with ⟨k, s, hk, hk1, hlt⟩ | ⟨hcnt_lt, hnot_H⟩
      · obtain ⟨F, hF, hFm⟩ := exists_broomGraph_iso_tree r
          (show (k - 1) + 1 + (s + 1) = Nat.card V by omega)
        have hle := hG₀_max F hF
        linarith
      · have hH_max : ∀ F : SimpleGraph V, F.IsTree →
            F.localMeanSubtreeOrder r ≤ H.localMeanSubtreeOrder r := fun F hF ↦
          heq_m ▸ hG₀_max F hF
        exact hnot_H (ih (H.rootedSubtreeCount r) (hN ▸ hcnt_lt) H hH rfl hH_max)
  let treesFinset : Finset (SimpleGraph V) := (Set.toFinite {F : SimpleGraph V | F.IsTree}).toFinset
  have hT_mem : T ∈ treesFinset := (Set.Finite.mem_toFinset _).mpr hT
  obtain ⟨G₀, hG₀_mem, hG₀_max'⟩ := Finset.exists_max_image treesFinset
    (fun F ↦ F.localMeanSubtreeOrder r) ⟨T, hT_mem⟩
  have hG₀ : G₀.IsTree := (Set.Finite.mem_toFinset _).mp hG₀_mem
  have hG₀_max : ∀ F : SimpleGraph V, F.IsTree →
      F.localMeanSubtreeOrder r ≤ G₀.localMeanSubtreeOrder r := fun F hF ↦
    hG₀_max' F ((Set.Finite.mem_toFinset _).mpr hF)
  have hG₀_broom : G₀.IsBroomTree r := hex_max (G₀.rootedSubtreeCount r) G₀ hG₀ rfl hG₀_max
  refine ⟨?_, ?_⟩
  · obtain ⟨k, s, hk, e, he0⟩ := hG₀_broom.iso_broomGraph
    refine ⟨k, s, hk, ?_⟩
    have hG₀_m : G₀.localMeanSubtreeOrder r =
        (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ := by
      rw [← he0, e.localMeanSubtreeOrder_eq]
    rw [← hG₀_m]
    exact hG₀_max T hT
  · intro hall
    have hT_max : ∀ F : SimpleGraph V, F.IsTree →
        F.localMeanSubtreeOrder r ≤ T.localMeanSubtreeOrder r := by
      intro F hF
      obtain ⟨k, s, hk, e, he0⟩ := hG₀_broom.iso_broomGraph
      have hG₀_m : G₀.localMeanSubtreeOrder r =
          (broomGraph k s).localMeanSubtreeOrder ⟨0, by omega⟩ := by
        rw [← he0, e.localMeanSubtreeOrder_eq]
      exact le_trans (hG₀_max F hF) (hG₀_m ▸ hall k s hk)
    exact hex_max (T.rootedSubtreeCount r) T hT rfl hT_max

end BroomExtremal

end SimpleGraph
