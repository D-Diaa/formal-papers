module

public import PaperLib.Combinatorics.WienerIndex.BranchSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wiener-Index Difference Formulas for Off-Path Branch Swapping and Transfer

Building on `PaperLib.Combinatorics.WienerIndex.BranchSwap`, we prove the exact closed-form
Wiener-index difference identity for `SimpleGraph.branchSwapGraph` along any indexed tree path
`p : Fin (L + 1) → V` (`1 ≤ L`), together with its two primary specializations:
1. **Full off-path component swap** (`SimpleGraph.IsTree.wienerIndex_fullBranchSwap_sub`), and
2. **Degree-equalizing branch transfer** (`SimpleGraph.IsTree.exists_branchTransfer_of_degree_lt`).

## Main declarations

* `SimpleGraph.IsTree.wienerIndex_branchSwapGraph_sub`: master Wiener-index difference formula.
* `SimpleGraph.IsTree.wienerIndex_fullBranchSwap_sub`: full off-path component swap identity.
* `SimpleGraph.IsTree.exists_branchTransfer_of_degree_lt`: degree-swapping branch transfer when
  `T.degree (p (Fin.last L)) < T.degree (p 0)`.
* `SimpleGraph.branchSwapGraph_star_fin4_witness`: concrete `[Nontrivial]` non-vacuity witness.
-/

@[expose] public section

namespace SimpleGraph

section BranchTransferWiener

private lemma sum_branch_weights_fin (L : ℕ) (m : Fin (L + 1) → ℤ) :
    (∑ i : Fin L,
      ((∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r), m r) -
        ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc), m r)) =
      ∑ r : Fin (L + 1), (2 * (r.val : ℤ) - L) * m r := by
  have hterm : ∀ i : Fin L,
      (∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r), m r) -
        (∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc), m r) =
      ∑ r : Fin (L + 1), if i.val < r.val then m r else -m r := by
    intro i
    have huniv : (Finset.univ : Finset (Fin (L + 1))) =
        Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r) ∪
          Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Fin.le_def,
        Fin.val_succ, Fin.val_castSucc, true_and, true_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r))
        (Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc)) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have v1 : i.val + 1 ≤ r.val := (Finset.mem_filter.mp h1).2
        have v2 : r.val ≤ i.val := (Finset.mem_filter.mp h2).2
        omega
    conv_rhs => rw [huniv, Finset.sum_union hdisj]
    have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r),
        if i.val < r.val then m r else -m r) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r), m r :=
      Finset.sum_congr rfl fun r hr ↦ by
        have v1 : i.val + 1 ≤ r.val := (Finset.mem_filter.mp hr).2
        simp [show i.val < r.val by omega]
    have h2 : (∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc),
        if i.val < r.val then m r else -m r) =
        -(∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc), m r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r hr ↦ by
        have v2 : r.val ≤ i.val := (Finset.mem_filter.mp hr).2
        simp [not_lt.mpr v2]
    rw [h1, h2, sub_eq_add_neg]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsplit : (Finset.univ : Finset (Fin L)) =
      Finset.univ.filter (fun i : Fin L ↦ i.val < r.val) ∪
        Finset.univ.filter (fun i : Fin L ↦ r.val ≤ i.val) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin L ↦ i.val < r.val))
      (Finset.univ.filter (fun i : Fin L ↦ r.val ≤ i.val)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hcard_lt : (Finset.univ.filter (fun i : Fin L ↦ i.val < r.val)).card = r.val := by
    have hrL : r.val ≤ L := Nat.le_of_lt_succ r.isLt
    have hbij : Finset.univ.filter (fun i : Fin L ↦ i.val < r.val) =
        (Finset.range r.val).attach.map
          ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le (Finset.mem_range.mp k.2) hrL⟩,
            fun k1 k2 h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
      exact ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
        fun ⟨k, hk_eq⟩ ↦ hk_eq ▸ Finset.mem_range.mp k.2⟩
    rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_tot : (Finset.univ.filter (fun i : Fin L ↦ i.val < r.val)).card +
      (Finset.univ.filter (fun i : Fin L ↦ r.val ≤ i.val)).card = L := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_fin]
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  have hs1 : (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val < r.val),
      if i.val < r.val then m r else -m r) = (r.val : ℤ) * m r := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin L ↦ i.val < r.val),
        (if i.val < r.val then m r else -m r) = m r := fun i hi ↦ by
      simp [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard_lt]
  have hs2 : (∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ r.val ≤ i.val),
      if i.val < r.val then m r else -m r) = -(((L - r.val : ℕ) : ℤ) * m r) := by
    have hge : (Finset.univ.filter (fun i : Fin L ↦ r.val ≤ i.val)).card = L - r.val := by omega
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin L ↦ r.val ≤ i.val),
        (if i.val < r.val then m r else -m r) = -m r := fun i hi ↦ by
      simp [not_lt.mpr (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hge]
    ring
  rw [hs1, hs2, Int.ofNat_sub (Nat.le_of_lt_succ r.isLt)]
  ring

private lemma IsTree.branchSwap_edgeSide_moved {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) :
    (∀ w ∈ Ny,
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeSide w (p (Fin.last L)) =
        T.edgeSide w (p 0)) ∧
      (∀ w ∈ Nx,
        (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeSide w (p 0) =
          T.edgeSide w (p (Fin.last L))) := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hT' : T'.IsTree := hT.isTree_branchSwapGraph hL hp hNy hNx
  obtain ⟨hsub_y, hsub_x, hdisj_B, _, _, _, _, _, _, _, _⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  have hdisj_slices : Disjoint (T.pathSlice p 0) (T.pathSlice p (Fin.last L)) :=
    hT.disjoint_pathSlice hp
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega)
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hx_out : x ∉ T.edgeSide w y := fun hm ↦
      Finset.disjoint_left.mp hdisj_slices
        (Finset.mem_sdiff.mp (hsub_y w hw hm)).1 (self_mem_pathSlice T p (Fin.last L))
    have hy_out : y ∉ T.edgeSide w y :=
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hNy w hw).1.symm).notMem_edgeSide
    refine edgeSide_eq_of_forall_adj hT'.connected.preconnected (self_mem_edgeSide T w y) hx_out
      fun a b hab hne_ab ↦ ?_
    rcases (branchSwapGraph_adj T y x Ny Nx a b).mp hab with
      ⟨_, ⟨hadj, h1, h2, _, _⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
    · refine hadj.mem_edgeSide_iff (u := w) (v := y) fun hs ↦ ?_
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2 ⟨rfl, hw⟩
      · exact h1 ⟨rfl, hw⟩
    · have hbw : b ≠ w := fun hbw ↦ hne_ab (hbw ▸ Sym2.eq_swap)
      have hb_out : b ∉ T.edgeSide w y := fun hm ↦
        Finset.disjoint_left.mp (hT.disjoint_edgeSide_of_adj_ne (hNy w hw).1 (hNy b hb).1 hbw.symm)
          hm (self_mem_edgeSide T b y)
      exact ⟨fun h ↦ (hx_out h).elim, fun h ↦ (hb_out h).elim⟩
    · have haw : a ≠ w := fun haw ↦ hne_ab (haw ▸ rfl)
      have ha_out : a ∉ T.edgeSide w y := fun hm ↦
        Finset.disjoint_left.mp (hT.disjoint_edgeSide_of_adj_ne (hNy w hw).1 (hNy a ha).1 haw.symm)
          hm (self_mem_edgeSide T a y)
      exact ⟨fun h ↦ (ha_out h).elim, fun h ↦ (hx_out h).elim⟩
    · have hb_out : b ∉ T.edgeSide w y := fun hm ↦
        Finset.disjoint_left.mp hdisj_B (Finset.mem_biUnion.mpr ⟨w, hw, hm⟩)
          (Finset.mem_biUnion.mpr ⟨b, hb, self_mem_edgeSide T b x⟩)
      exact ⟨fun h ↦ (hy_out h).elim, fun h ↦ (hb_out h).elim⟩
    · have ha_out : a ∉ T.edgeSide w y := fun hm ↦
        Finset.disjoint_left.mp hdisj_B (Finset.mem_biUnion.mpr ⟨w, hw, hm⟩)
          (Finset.mem_biUnion.mpr ⟨a, ha, self_mem_edgeSide T a x⟩)
      exact ⟨fun h ↦ (ha_out h).elim, fun h ↦ (hy_out h).elim⟩
  · have hy_out : y ∉ T.edgeSide w x := fun hm ↦
      Finset.disjoint_left.mp hdisj_slices (self_mem_pathSlice T p 0)
        (Finset.mem_sdiff.mp (hsub_x w hw hm)).1
    have hx_out : x ∉ T.edgeSide w x :=
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hNx w hw).1.symm).notMem_edgeSide
    refine edgeSide_eq_of_forall_adj hT'.connected.preconnected (self_mem_edgeSide T w x) hy_out
      fun a b hab hne_ab ↦ ?_
    rcases (branchSwapGraph_adj T y x Ny Nx a b).mp hab with
      ⟨_, ⟨hadj, _, _, h3, h4⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
    · refine hadj.mem_edgeSide_iff (u := w) (v := x) fun hs ↦ ?_
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h4 ⟨rfl, hw⟩
      · exact h3 ⟨rfl, hw⟩
    · have hb_out : b ∉ T.edgeSide w x := fun hm ↦
        Finset.disjoint_left.mp hdisj_B
          (Finset.mem_biUnion.mpr ⟨b, hb, self_mem_edgeSide T b y⟩)
          (Finset.mem_biUnion.mpr ⟨w, hw, hm⟩)
      exact ⟨fun h ↦ (hx_out h).elim, fun h ↦ (hb_out h).elim⟩
    · have ha_out : a ∉ T.edgeSide w x := fun hm ↦
        Finset.disjoint_left.mp hdisj_B
          (Finset.mem_biUnion.mpr ⟨a, ha, self_mem_edgeSide T a y⟩)
          (Finset.mem_biUnion.mpr ⟨w, hw, hm⟩)
      exact ⟨fun h ↦ (ha_out h).elim, fun h ↦ (hx_out h).elim⟩
    · have hbw : b ≠ w := fun hbw ↦ hne_ab (hbw ▸ Sym2.eq_swap)
      have hb_out : b ∉ T.edgeSide w x := fun hm ↦
        Finset.disjoint_left.mp (hT.disjoint_edgeSide_of_adj_ne (hNx w hw).1 (hNx b hb).1 hbw.symm)
          hm (self_mem_edgeSide T b x)
      exact ⟨fun h ↦ (hy_out h).elim, fun h ↦ (hb_out h).elim⟩
    · have haw : a ≠ w := fun haw ↦ hne_ab (haw ▸ rfl)
      have ha_out : a ∉ T.edgeSide w x := fun hm ↦
        Finset.disjoint_left.mp (hT.disjoint_edgeSide_of_adj_ne (hNx w hw).1 (hNx a ha).1 haw.symm)
          hm (self_mem_edgeSide T a x)
      exact ⟨fun h ↦ (ha_out h).elim, fun h ↦ (hy_out h).elim⟩

private lemma IsTree.branchSwap_edgeCutProd_moved {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) :
    (∀ w ∈ Ny,
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeCutProd s(p (Fin.last L), w) =
        T.edgeCutProd s(p 0, w)) ∧
      (∀ w ∈ Nx,
        (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeCutProd s(p 0, w) =
          T.edgeCutProd s(p (Fin.last L), w)) := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hT' : T'.IsTree := hT.isTree_branchSwapGraph hL hp hNy hNx
  obtain ⟨_, _, _, _, _, _, hy_not_Nx, hx_not_Ny, _, _, _⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  obtain ⟨hmove_y, hmove_x⟩ := hT.branchSwap_edgeSide_moved hL hp hNy hNx
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hxw : T'.Adj x w := (branchSwapGraph_adj T y x Ny Nx x w).mpr
      ⟨fun h ↦ hx_not_Ny (by rw [← h] at hw; exact hw), Or.inr (Or.inl ⟨rfl, hw⟩)⟩
    have hs' := hT'.card_edgeSide_add_card_edgeSide hxw
    have hs := hT.card_edgeSide_add_card_edgeSide (hNy w hw).1
    have hwc : (T'.edgeSide w x).card = (T.edgeSide w y).card :=
      congrArg Finset.card (hmove_y w hw)
    change (T'.edgeSide x w).card * (T'.edgeSide w x).card = _
    rw [edgeCutProd_mk, hwc]
    have hxc : (T'.edgeSide x w).card = (T.edgeSide y w).card := by
      dsimp only [T', y, x] at hs hs' hwc ⊢; omega
    rw [hxc]
  · have hyw : T'.Adj y w := (branchSwapGraph_adj T y x Ny Nx y w).mpr
      ⟨fun h ↦ hy_not_Nx (by rw [← h] at hw; exact hw),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hw⟩)))⟩
    have hs' := hT'.card_edgeSide_add_card_edgeSide hyw
    have hs := hT.card_edgeSide_add_card_edgeSide (hNx w hw).1
    have hwc : (T'.edgeSide w y).card = (T.edgeSide w x).card :=
      congrArg Finset.card (hmove_x w hw)
    change (T'.edgeSide y w).card * (T'.edgeSide w y).card = _
    rw [edgeCutProd_mk, hwc]
    have hyc : (T'.edgeSide y w).card = (T.edgeSide x w).card := by
      dsimp only [T', y, x] at hs hs' hwc ⊢; omega
    rw [hyc]

private lemma IsTree.branchSwap_edgeCutProd_off {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩)
    {a b : V} (hab : T.Adj a b)
    (hnot_y : ¬(a = p 0 ∧ b ∈ Ny) ∧ ¬(b = p 0 ∧ a ∈ Ny))
    (hnot_x : ¬(a = p (Fin.last L) ∧ b ∈ Nx) ∧ ¬(b = p (Fin.last L) ∧ a ∈ Nx))
    (hnot_path : ∀ i : Fin L, s(a, b) ≠ s(p i.castSucc, p i.succ)) :
    (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeCutProd s(a, b) =
      T.edgeCutProd s(a, b) := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hT' : T'.IsTree := hT.isTree_branchSwapGraph hL hp hNy hNx
  have hab' : T'.Adj a b := (branchSwapGraph_adj T y x Ny Nx a b).mpr
    ⟨hab.ne, Or.inl ⟨hab, hnot_y.1, hnot_y.2, hnot_x.1, hnot_x.2⟩⟩
  have hside_same : ∀ {u₀ v₀ : V}, T.Adj u₀ v₀ →
      ¬(u₀ = y ∧ v₀ ∈ Ny) → ¬(v₀ = y ∧ u₀ ∈ Ny) →
      ¬(u₀ = x ∧ v₀ ∈ Nx) → ¬(v₀ = x ∧ u₀ ∈ Nx) →
      (∀ r, p r ∈ T.edgeSide u₀ v₀) →
      T'.edgeSide v₀ u₀ = T.edgeSide v₀ u₀ := by
    intro u₀ v₀ huv₀ hy1 hy2 hx1 hx2 hall
    have hout : ∀ r, p r ∉ T.edgeSide v₀ u₀ := fun r hm ↦
      Finset.disjoint_left.mp (hT.disjoint_edgeSide huv₀) (hall r) hm
    have hw_y_out : ∀ w ∈ Ny, w ∉ T.edgeSide v₀ u₀ := fun w hw hm ↦ by
      have hne_s : s(y, w) ≠ s(v₀, u₀) := fun hs ↦ by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy2 ⟨rfl, hw⟩
        · exact hy1 ⟨rfl, hw⟩
      exact hout 0 (((hNy w hw).1.mem_edgeSide_iff (u := v₀) (v := u₀) hne_s).mpr hm)
    have hw_x_out : ∀ w ∈ Nx, w ∉ T.edgeSide v₀ u₀ := fun w hw hm ↦ by
      have hne_s : s(x, w) ≠ s(v₀, u₀) := fun hs ↦ by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx2 ⟨rfl, hw⟩
        · exact hx1 ⟨rfl, hw⟩
      exact hout (Fin.last L) (((hNx w hw).1.mem_edgeSide_iff (u := v₀) (v := u₀) hne_s).mpr hm)
    refine edgeSide_eq_of_forall_adj hT'.connected.preconnected (self_mem_edgeSide T v₀ u₀)
      ((isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv₀.symm).notMem_edgeSide)
      fun c d hcd hne_cd ↦ ?_
    rcases (branchSwapGraph_adj T y x Ny Nx c d).mp hcd with
      ⟨_, ⟨hadj, _, _, _, _⟩ | ⟨rfl, hd⟩ | ⟨rfl, hc⟩ | ⟨rfl, hd⟩ | ⟨rfl, hc⟩⟩
    · exact hadj.mem_edgeSide_iff (u := v₀) (v := u₀) hne_cd
    · exact ⟨fun h ↦ (hout (Fin.last L) h).elim, fun h ↦ (hw_y_out d hd h).elim⟩
    · exact ⟨fun h ↦ (hw_y_out c hc h).elim, fun h ↦ (hout (Fin.last L) h).elim⟩
    · exact ⟨fun h ↦ (hout 0 h).elim, fun h ↦ (hw_x_out d hd h).elim⟩
    · exact ⟨fun h ↦ (hw_x_out c hc h).elim, fun h ↦ (hout 0 h).elim⟩
  have hsum := hT.card_edgeSide_add_card_edgeSide hab
  have hsum' := hT'.card_edgeSide_add_card_edgeSide hab'
  rcases hT.forall_mem_edgeSide_of_not_path_edge hp hnot_path with hall | hall
  · have hba_card : (T'.edgeSide b a).card = (T.edgeSide b a).card :=
      congrArg Finset.card (hside_same hab hnot_y.1 hnot_y.2 hnot_x.1 hnot_x.2 hall)
    change T'.edgeCutProd s(a, b) = T.edgeCutProd s(a, b)
    rw [edgeCutProd_mk, edgeCutProd_mk, hba_card]
    have hab_card : (T'.edgeSide a b).card = (T.edgeSide a b).card := by omega
    rw [hab_card]
  · have hab_card : (T'.edgeSide a b).card = (T.edgeSide a b).card :=
      congrArg Finset.card (hside_same hab.symm hnot_y.2 hnot_y.1 hnot_x.2 hnot_x.1 hall)
    change T'.edgeCutProd s(a, b) = T.edgeCutProd s(a, b)
    rw [edgeCutProd_mk, edgeCutProd_mk, hab_card]
    have hba_card : (T'.edgeSide b a).card = (T.edgeSide b a).card := by omega
    rw [hba_card]

private lemma IsTree.branchSwap_spine_side {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) (i : Fin L) :
    ((T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeSide (p i.castSucc) (p i.succ)).card =
      (T.edgeSide (p i.castSucc) (p i.succ)).card -
        (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card +
        (Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card := by
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hT' : T'.IsTree := hT.isTree_branchSwapGraph hL hp hNy hNx
  let By := Ny.biUnion fun w ↦ T.edgeSide w y
  let Bx := Nx.biUnion fun w ↦ T.edgeSide w x
  let Si := T.edgeSide (p i.castSucc) (p i.succ)
  obtain ⟨hsub_y, hsub_x, hdisj_B, _, _, _, _, _, _, _, _⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  have hS0_sub_Si : T.pathSlice p 0 ⊆ Si := by
    intro z hz
    change z ∈ T.edgeSide (p i.castSucc) (p i.succ)
    rw [hT.edgeSide_castSucc_eq_biUnion_pathSlice hp i]
    exact Finset.mem_biUnion.mpr ⟨0, by simp, hz⟩
  have hBy_sub_Si : By ⊆ Si := fun z hz ↦ by
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
    exact hS0_sub_Si (Finset.mem_sdiff.mp (hsub_y w hw hzw)).1
  have hSL_sub_compl : T.pathSlice p (Fin.last L) ⊆ T.edgeSide (p i.succ) (p i.castSucc) := by
    intro z hz
    rw [hT.edgeSide_succ_eq_biUnion_pathSlice hp i]
    exact Finset.mem_biUnion.mpr ⟨Fin.last L,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_last _⟩, hz⟩
  have hBx_disj_Si : Disjoint (Si \ By) Bx := by
    refine Finset.disjoint_left.mpr fun z hzSi hzBx ↦ ?_
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hzBx
    exact Finset.disjoint_left.mp (hT.disjoint_edgeSide (hp.2 i))
      (Finset.mem_sdiff.mp hzSi).1 (hSL_sub_compl (Finset.mem_sdiff.mp (hsub_x w hw hzw)).1)
  have hp_not_By : ∀ r : Fin (L + 1), p r ∉ By := fun r hm ↦ by
    obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hr0, hr_ne_p0⟩ := Finset.mem_sdiff.mp (hsub_y w hw hrw)
    by_cases hr_zero : r = 0
    · subst hr_zero; exact Finset.notMem_singleton.mp hr_ne_p0 rfl
    · exact Finset.disjoint_left.mp (hT.disjoint_pathSlice hp hr_zero)
        (self_mem_pathSlice T p r) hr0
  have hp_not_Bx : ∀ r : Fin (L + 1), p r ∉ Bx := fun r hm ↦ by
    obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hrL, hr_ne_pL⟩ := Finset.mem_sdiff.mp (hsub_x w hw hrw)
    by_cases hr_last : r = Fin.last L
    · subst hr_last; exact Finset.notMem_singleton.mp hr_ne_pL rfl
    · exact Finset.disjoint_left.mp (hT.disjoint_pathSlice hp hr_last)
        (self_mem_pathSlice T p r) hrL
  let U : Finset V := (Si \ By) ∪ Bx
  have hx_not_U : x ∉ U := by
    rw [Finset.mem_union, Finset.mem_sdiff, not_or]
    exact ⟨fun h ↦ Finset.disjoint_left.mp (hT.disjoint_edgeSide (hp.2 i)) h.1
      (hSL_sub_compl (self_mem_pathSlice T p (Fin.last L))), hp_not_Bx (Fin.last L)⟩
  have hy_in_U : y ∈ U := Finset.mem_union_left _
    (Finset.mem_sdiff.mpr ⟨hS0_sub_Si (self_mem_pathSlice T p 0), hp_not_By 0⟩)
  have hNy_not_U : ∀ w ∈ Ny, w ∉ U := fun w hw ↦ by
    have hwBy : w ∈ By := Finset.mem_biUnion.mpr ⟨w, hw, self_mem_edgeSide T w y⟩
    rw [Finset.mem_union, Finset.mem_sdiff, not_or]
    exact ⟨fun h ↦ h.2 hwBy, Finset.disjoint_left.mp hdisj_B hwBy⟩
  have hNx_in_U : ∀ w ∈ Nx, w ∈ U := fun w hw ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, self_mem_edgeSide T w x⟩)
  have hU_eq : T'.edgeSide (p i.castSucc) (p i.succ) = U := by
    have hu_in : p i.castSucc ∈ U := Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨self_mem_edgeSide T _ _, hp_not_By i.castSucc⟩)
    have hv_out : p i.succ ∉ U := by
      rw [Finset.mem_union, Finset.mem_sdiff, not_or]
      exact ⟨fun h ↦ (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hp.2 i)).notMem_edgeSide
        h.1, hp_not_Bx i.succ⟩
    refine edgeSide_eq_of_forall_adj hT'.connected.preconnected hu_in hv_out
      fun a b hab hne_ab ↦ ?_
    rcases (branchSwapGraph_adj T y x Ny Nx a b).mp hab with
      ⟨_, ⟨hadj, hy1, hy2, hx1, hx2⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩⟩
    · have hSi := hadj.mem_edgeSide_iff (u := p i.castSucc) (v := p i.succ) hne_ab
      have hBy : a ∈ By ↔ b ∈ By := by
        simp only [By, Finset.mem_biUnion]
        refine ⟨fun ⟨w, hw, haw⟩ ↦ ⟨w, hw, ?_⟩, fun ⟨w, hw, hbw⟩ ↦ ⟨w, hw, ?_⟩⟩
        · refine (hadj.mem_edgeSide_iff (u := w) (v := y) fun hs ↦ ?_).mp haw
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy2 ⟨rfl, hw⟩
          · exact hy1 ⟨rfl, hw⟩
        · refine (hadj.mem_edgeSide_iff (u := w) (v := y) fun hs ↦ ?_).mpr hbw
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy2 ⟨rfl, hw⟩
          · exact hy1 ⟨rfl, hw⟩
      have hBx : a ∈ Bx ↔ b ∈ Bx := by
        simp only [Bx, Finset.mem_biUnion]
        refine ⟨fun ⟨w, hw, haw⟩ ↦ ⟨w, hw, ?_⟩, fun ⟨w, hw, hbw⟩ ↦ ⟨w, hw, ?_⟩⟩
        · refine (hadj.mem_edgeSide_iff (u := w) (v := x) fun hs ↦ ?_).mp haw
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx2 ⟨rfl, hw⟩
          · exact hx1 ⟨rfl, hw⟩
        · refine (hadj.mem_edgeSide_iff (u := w) (v := x) fun hs ↦ ?_).mpr hbw
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hx2 ⟨rfl, hw⟩
          · exact hx1 ⟨rfl, hw⟩
      simp only [U, Finset.mem_union, Finset.mem_sdiff]
      exact or_congr (and_congr hSi hBy.not) hBx
    · exact ⟨fun h ↦ (hx_not_U h).elim, fun h ↦ (hNy_not_U b hb h).elim⟩
    · exact ⟨fun h ↦ (hNy_not_U a ha h).elim, fun h ↦ (hx_not_U h).elim⟩
    · exact ⟨fun _ ↦ hNx_in_U b hb, fun _ ↦ hy_in_U⟩
    · exact ⟨fun _ ↦ hy_in_U, fun _ ↦ hNx_in_U a ha⟩
  change (T'.edgeSide (p i.castSucc) (p i.succ)).card = _
  rw [hU_eq, Finset.card_union_of_disjoint hBx_disj_Si, Finset.card_sdiff,
    Finset.inter_eq_left.mpr hBy_sub_Si]

private lemma IsTree.branchSwap_spine_edgeCutProd_sub {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) (i : Fin L) :
    (((T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).edgeCutProd
        s(p i.castSucc, p i.succ) : ℤ) -
      T.edgeCutProd s(p i.castSucc, p i.succ)) =
      (((Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card : ℤ) -
          (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card) *
        (((∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r),
            ((T.pathSlice p r).card : ℤ)) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc),
            ((T.pathSlice p r).card : ℤ)) -
          (((Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card : ℤ) -
            (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card)) := by
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hT' : T'.IsTree := hT.isTree_branchSwapGraph hL hp hNy hNx
  let By := Ny.biUnion fun w ↦ T.edgeSide w y
  let Bx := Nx.biUnion fun w ↦ T.edgeSide w x
  obtain ⟨hsub_y, _, _, _, _, _, _, _, _, _, _⟩ := hT.offPath_mem_props hL hp hNy hNx
  have hBy_le_Si : By.card ≤ (T.edgeSide (p i.castSucc) (p i.succ)).card := by
    refine Finset.card_le_card fun z hz ↦ ?_
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
    rw [hT.edgeSide_castSucc_eq_biUnion_pathSlice hp i]
    exact Finset.mem_biUnion.mpr ⟨0, by simp, (Finset.mem_sdiff.mp (hsub_y w hw hzw)).1⟩
  have hadj_i' : T'.Adj (p i.castSucc) (p i.succ) := by
    have hadj_i := hp.2 i
    rw [branchSwapGraph_adj]
    refine ⟨hadj_i.ne, Or.inl ⟨hadj_i, ?_, ?_, ?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      have hi0 : i.val = 0 := congrArg Fin.val (hp.1 h1)
      have hsucc1 : i.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hi0])
      exact (hNy _ h2).2 (hsucc1 ▸ rfl)
    · rintro ⟨h1, _⟩
      have hv := congrArg Fin.val (hp.1 h1); simp at hv
    · rintro ⟨h1, _⟩
      have hv := congrArg Fin.val (hp.1 h1); have := i.isLt; dsimp [x, Fin.last] at hv; omega
    · rintro ⟨h1, h2⟩
      have hiL : i.val + 1 = L := congrArg Fin.val (hp.1 h1)
      have hcast : i.castSucc = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      exact (hNx _ h2).2 (hcast ▸ rfl)
  have hleft' := hT.branchSwap_spine_side hL hp hNy hNx i
  have hsum := hT.card_edgeSide_add_card_edgeSide (hp.2 i)
  have hsum' := hT'.card_edgeSide_add_card_edgeSide hadj_i'
  have hSl : ((T.edgeSide (p i.castSucc) (p i.succ)).card : ℤ) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc),
        ((T.pathSlice p r).card : ℤ) := by
    exact_mod_cast hT.card_edgeSide_castSucc_eq_sum_pathSlice hp i
  have hSr : ((T.edgeSide (p i.succ) (p i.castSucc)).card : ℤ) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r),
        ((T.pathSlice p r).card : ℤ) := by
    exact_mod_cast hT.card_edgeSide_succ_eq_sum_pathSlice hp i
  have hSl' : ((T'.edgeSide (p i.castSucc) (p i.succ)).card : ℤ) =
      (T.edgeSide (p i.castSucc) (p i.succ)).card - By.card + Bx.card := by
    change ((T'.edgeSide (p i.castSucc) (p i.succ)).card : ℤ) =
      (T.edgeSide (p i.castSucc) (p i.succ)).card -
        (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card +
        (Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card
    have hbg : By.card = (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card := rfl
    dsimp only [T', y, x] at hleft' ⊢
    omega
  have hsum_z : ((T.edgeSide (p i.castSucc) (p i.succ)).card : ℤ) +
      (T.edgeSide (p i.succ) (p i.castSucc)).card = Fintype.card V := by
    exact_mod_cast hsum
  have hsum'_z : ((T'.edgeSide (p i.castSucc) (p i.succ)).card : ℤ) +
      (T'.edgeSide (p i.succ) (p i.castSucc)).card = Fintype.card V := by
    exact_mod_cast hsum'
  have hSr' : ((T'.edgeSide (p i.succ) (p i.castSucc)).card : ℤ) =
      (T.edgeSide (p i.succ) (p i.castSucc)).card + By.card - Bx.card := by
    linarith
  change (T'.edgeCutProd s(p i.castSucc, p i.succ) : ℤ) -
    T.edgeCutProd s(p i.castSucc, p i.succ) = _
  rw [edgeCutProd_mk, edgeCutProd_mk]
  push_cast
  rw [hSl', hSr', hSl, hSr]
  dsimp only [By, Bx, y, x]
  ring

private def pathEdgeEmb {V : Type*} {L : ℕ} {p : Fin (L + 1) → V}
    (hp_inj : Function.Injective p) : Fin L ↪ Sym2 V :=
  ⟨fun i ↦ s(p i.castSucc, p i.succ), fun i₁ i₂ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_inj.mp (hp_inj h1)
    · have v1 := congrArg Fin.val (hp_inj h1)
      have v2 := congrArg Fin.val (hp_inj h2)
      simp only [Fin.val_castSucc, Fin.val_succ] at v1 v2
      omega⟩

private lemma IsTree.branchSwap_edgeFinset_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩)
    [DecidableRel T.Adj]
    [DecidableRel (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).Adj] :
    let y := p 0; let x := p (Fin.last L)
    let oldAtt := Ny.map (starEdgeEmb y) ∪ Nx.map (starEdgeEmb x)
    let newAtt := Ny.map (starEdgeEmb x) ∪ Nx.map (starEdgeEmb y)
    let spineEdges := Finset.univ.map (pathEdgeEmb hp.1)
    let offEdges := T.edgeFinset \ (oldAtt ∪ spineEdges)
    T.edgeFinset = oldAtt ∪ (spineEdges ∪ offEdges) ∧
      (T.branchSwapGraph y x Ny Nx).edgeFinset = newAtt ∪ (spineEdges ∪ offEdges) ∧
      Disjoint oldAtt (spineEdges ∪ offEdges) ∧
      Disjoint newAtt (spineEdges ∪ offEdges) ∧
      Disjoint spineEdges offEdges ∧
      (∑ e ∈ newAtt, (T.branchSwapGraph y x Ny Nx).edgeCutProd e =
        ∑ e ∈ oldAtt, T.edgeCutProd e) := by
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  let oldAtt := Ny.map (starEdgeEmb y) ∪ Nx.map (starEdgeEmb x)
  let newAtt := Ny.map (starEdgeEmb x) ∪ Nx.map (starEdgeEmb y)
  let spineEdges := Finset.univ.map (pathEdgeEmb hp.1)
  let offEdges := T.edgeFinset \ (oldAtt ∪ spineEdges)
  obtain ⟨_, _, _, _, hyx, hy_not_Ny, hy_not_Nx, hx_not_Ny, hx_not_Nx, hnot_Lw, hnot_0w⟩ :=
    hT.offPath_mem_props hL hp hNy hNx
  have hdisj_old_yx : Disjoint (Ny.map (starEdgeEmb y)) (Nx.map (starEdgeEmb x)) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_map.mp he1
    obtain ⟨wx, _, heq⟩ := Finset.mem_map.mp he2
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyx h1.symm
    · exact hx_not_Ny (by rw [← h1] at hwy; exact hwy)
  have hdisj_new_xy : Disjoint (Ny.map (starEdgeEmb x)) (Nx.map (starEdgeEmb y)) := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨wy, hwy, rfl⟩ := Finset.mem_map.mp he1
    obtain ⟨wx, _, heq⟩ := Finset.mem_map.mp he2
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hyx h1
    · exact hy_not_Ny (by rw [← h1] at hwy; exact hwy)
  have hdisj_old_spine : Disjoint oldAtt spineEdges := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he2
    rcases Finset.mem_union.mp he1 with hey | hex
    · obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hey
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have hi0 : i.val = 0 := congrArg Fin.val (hp.1 h1.symm)
        exact (hNy w hw).2 (h2.trans (congrArg p (Fin.ext (by simp [hi0]))))
      · have hv := congrArg Fin.val (hp.1 h1.symm); simp at hv
    · obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp hex
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv := congrArg Fin.val (hp.1 h1.symm)
        have := i.isLt; dsimp [x, Fin.last] at hv; omega
      · have hiL : i.val + 1 = L := by
          have hv := congrArg Fin.val (hp.1 h1.symm)
          dsimp [x, Fin.last] at hv; omega
        have hc : i.castSucc = ⟨L - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        exact (hNx w hw).2 (h2.trans (congrArg p hc))
  have hold_sub : oldAtt ∪ spineEdges ⊆ T.edgeFinset := by
    intro e he
    rcases Finset.mem_union.mp he with he_old | hs
    · rcases Finset.mem_union.mp he_old with hey | hex
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hey
        exact mem_edgeFinset.mpr (hNy w hw).1
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hex
        exact mem_edgeFinset.mpr (hNx w hw).1
    · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hs
      exact mem_edgeFinset.mpr (hp.2 i)
  have hT_edges : T.edgeFinset = oldAtt ∪ (spineEdges ∪ offEdges) := by
    rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hold_sub]
  have hdisj_new_T : Disjoint newAtt T.edgeFinset := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    rcases Finset.mem_union.mp he1 with hex | hey
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hex
      exact hnot_Lw w hw (mem_edgeFinset.mp he2)
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hey
      exact hnot_0w w hw (mem_edgeFinset.mp he2)
  have hT'_edges : T'.edgeFinset = newAtt ∪ (spineEdges ∪ offEdges) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, T'.mem_edgeSet, branchSwapGraph_adj]
      simp only [newAtt, offEdges, oldAtt, Finset.mem_union, Finset.mem_sdiff,
        mem_map_starEdgeEmb, not_or]
      constructor
      · rintro ⟨_, ⟨hadj, hy1, hy2, hx1, hx2⟩ | h1 | h2 | h3 | h4⟩
        · by_cases hs : s(u, v) ∈ spineEdges
          · exact Or.inr (Or.inl hs)
          · exact Or.inr (Or.inr ⟨mem_edgeFinset.mpr hadj,
              ⟨⟨hy1, hy2⟩, ⟨hx1, hx2⟩⟩, hs⟩)
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h2))
        · exact Or.inl (Or.inr (Or.inl h3))
        · exact Or.inl (Or.inr (Or.inr h4))
      · rintro (((⟨rfl, hv⟩ | ⟨rfl, hu⟩) | (⟨rfl, hv⟩ | ⟨rfl, hu⟩)) | hs |
          ⟨hT_mem, ⟨⟨hy1, hy2⟩, ⟨hx1, hx2⟩⟩, _⟩)
        · exact ⟨fun h ↦ hx_not_Ny (by rw [← h] at hv; exact hv), Or.inr (Or.inl ⟨rfl, hv⟩)⟩
        · exact ⟨fun h ↦ hx_not_Ny (by rw [h] at hu; exact hu), Or.inr (Or.inr (Or.inl ⟨rfl, hu⟩))⟩
        · exact ⟨fun h ↦ hy_not_Nx (by rw [← h] at hv; exact hv),
            Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hv⟩)))⟩
        · exact ⟨fun h ↦ hy_not_Nx (by rw [h] at hu; exact hu),
            Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hu⟩)))⟩
        · have hadj : T.Adj u v := mem_edgeFinset.mp (hold_sub (Finset.mem_union_right _ hs))
          have hno : s(u, v) ∉ oldAtt := Finset.disjoint_right.mp hdisj_old_spine hs
          simp only [oldAtt, Finset.mem_union, mem_map_starEdgeEmb, not_or] at hno
          exact ⟨hadj.ne, Or.inl ⟨hadj, hno.1.1, hno.1.2, hno.2.1, hno.2.2⟩⟩
        · have hadj : T.Adj u v := mem_edgeFinset.mp hT_mem
          exact ⟨hadj.ne, Or.inl ⟨hadj, hy1, hy2, hx1, hx2⟩⟩
  have hdisj_old_rest : Disjoint oldAtt (spineEdges ∪ offEdges) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_old_spine, Finset.disjoint_left.mpr fun e he1 he2 ↦
      (Finset.mem_sdiff.mp he2).2 (Finset.mem_union_left _ he1)⟩
  have hdisj_new_rest : Disjoint newAtt (spineEdges ∪ offEdges) :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦ Finset.disjoint_left.mp hdisj_new_T he1 <| by
      rcases Finset.mem_union.mp he2 with hs | ho
      · exact hold_sub (Finset.mem_union_right _ hs)
      · exact (Finset.mem_sdiff.mp ho).1
  have hdisj_spine_off : Disjoint spineEdges offEdges :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦
      (Finset.mem_sdiff.mp he2).2 (Finset.mem_union_right _ he1)
  obtain ⟨hmoved_y, hmoved_x⟩ := hT.branchSwap_edgeCutProd_moved hL hp hNy hNx
  have hatt_sum : ∑ e ∈ newAtt, T'.edgeCutProd e = ∑ e ∈ oldAtt, T.edgeCutProd e := by
    rw [Finset.sum_union hdisj_new_xy, Finset.sum_union hdisj_old_yx,
      Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl hmoved_y) (Finset.sum_congr rfl hmoved_x)
  exact ⟨hT_edges, hT'_edges, hdisj_old_rest, hdisj_new_rest, hdisj_spine_off, hatt_sum⟩

/-- **Master Wiener-index difference formula for `branchSwapGraph`**: along an indexed tree path
`p : Fin (L + 1) → V` (`1 ≤ L`), swapping off-path neighbor sets `Ny` at `p 0` and `Nx` at
`p (Fin.last L)` changes the Wiener index by
`(|Bx| - |By|) * ((∑ r : Fin (L + 1), (2 * r - L) * |pathSlice p r|) - L * (|Bx| - |By|))`. -/
theorem IsTree.wienerIndex_branchSwapGraph_sub {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V}
    (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p)
    {Ny Nx : Finset V}
    (hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩)
    (hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩) :
    (((T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx).wienerIndex : ℤ) - T.wienerIndex) =
      (((Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card : ℤ) -
          (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card) *
        ((∑ r : Fin (L + 1), (2 * (r.val : ℤ) - L) * (T.pathSlice p r).card) -
          (L : ℤ) * (((Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card : ℤ) -
            (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card)) := by
  classical
  let y := p 0; let x := p (Fin.last L)
  let T' := T.branchSwapGraph y x Ny Nx
  have hT' : T'.IsTree := hT.isTree_branchSwapGraph hL hp hNy hNx
  obtain ⟨hT_edges, hT'_edges, hdisj_old_rest, hdisj_new_rest, hdisj_spine_off, hatt_sum⟩ :=
    hT.branchSwap_edgeFinset_decomp hL hp hNy hNx
  let oldAtt := Ny.map (starEdgeEmb y) ∪ Nx.map (starEdgeEmb x)
  let newAtt := Ny.map (starEdgeEmb x) ∪ Nx.map (starEdgeEmb y)
  let spineEdges := Finset.univ.map (pathEdgeEmb hp.1)
  let offEdges := T.edgeFinset \ (oldAtt ∪ spineEdges)
  have hoff_eq : ∀ e ∈ offEdges, T'.edgeCutProd e = T.edgeCutProd e := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab_mem, hnot_old_spine⟩ := Finset.mem_sdiff.mp he
      rw [Finset.mem_union, not_or] at hnot_old_spine
      have hnot_old := hnot_old_spine.1
      rw [Finset.mem_union, mem_map_starEdgeEmb, mem_map_starEdgeEmb, not_or, not_or, not_or]
        at hnot_old
      refine hT.branchSwap_edgeCutProd_off hL hp hNy hNx (mem_edgeFinset.mp hab_mem)
        hnot_old.1 hnot_old.2 fun i hi ↦ hnot_old_spine.2 ?_
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi.symm⟩
  have hsum_T' : ∑ e ∈ T'.edgeFinset, T'.edgeCutProd e =
      (∑ e ∈ newAtt, T'.edgeCutProd e) +
        ((∑ e ∈ spineEdges, T'.edgeCutProd e) + ∑ e ∈ offEdges, T.edgeCutProd e) := by
    rw [hT'_edges, Finset.sum_union hdisj_new_rest, Finset.sum_union hdisj_spine_off,
      Finset.sum_congr rfl hoff_eq]
  have hsum_T : ∑ e ∈ T.edgeFinset, T.edgeCutProd e =
      (∑ e ∈ oldAtt, T.edgeCutProd e) +
        ((∑ e ∈ spineEdges, T.edgeCutProd e) + ∑ e ∈ offEdges, T.edgeCutProd e) := by
    rw [hT_edges, Finset.sum_union hdisj_old_rest, Finset.sum_union hdisj_spine_off]
  change (T'.wienerIndex : ℤ) - T.wienerIndex = _
  rw [hT'.wienerIndex_eq_sum_edgeFinset, hT.wienerIndex_eq_sum_edgeFinset,
    hsum_T', hsum_T, hatt_sum]
  push_cast
  have hdiff_cancel : ∀ (a b1 b2 c : ℤ), (a + (b1 + c)) - (a + (b2 + c)) = b1 - b2 := by
    intros; ring
  rw [hdiff_cancel, Finset.sum_map, Finset.sum_map, ← Finset.sum_sub_distrib]
  let δ : ℤ := ((Nx.biUnion fun w ↦ T.edgeSide w x).card : ℤ) -
    (Ny.biUnion fun w ↦ T.edgeSide w y).card
  have hspine_sub : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      ((T'.edgeCutProd (pathEdgeEmb hp.1 i) : ℤ) - T.edgeCutProd (pathEdgeEmb hp.1 i)) =
        δ * (((∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ i.succ ≤ r),
            ((T.pathSlice p r).card : ℤ)) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ r ≤ i.castSucc),
            ((T.pathSlice p r).card : ℤ)) - δ) := fun i _ ↦ by
    dsimp only [T', y, x, δ, pathEdgeEmb]
    exact hT.branchSwap_spine_edgeCutProd_sub hL hp hNy hNx i
  rw [Finset.sum_congr rfl hspine_sub, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_branch_weights_fin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Full off-path component swap** along `p : Fin (L + 1) → V` (`1 ≤ L`): swapping *all*
off-path neighbors of `p 0` and `p (Fin.last L)` preserves `IsTree`, `degreeMultiset`, and
`nonLeafDegreeSeq`, and changes the Wiener index by
`(|pathSlice p L| - |pathSlice p 0|) * ∑_{0 < r < L} (2 r - L) |pathSlice p r|`. -/
theorem IsTree.wienerIndex_fullBranchSwap_sub {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L)
    {p : Fin (L + 1) → V} (hp : T.IsIndexedTreePath p) :
    let Ny := (T.neighborFinset (p 0)).erase (p ⟨1, by omega⟩)
    let Nx := (T.neighborFinset (p (Fin.last L))).erase (p ⟨L - 1, by omega⟩)
    let T' := T.branchSwapGraph (p 0) (p (Fin.last L)) Ny Nx
    T'.IsTree ∧
      T'.degreeMultiset = T.degreeMultiset ∧
      T'.nonLeafDegreeSeq = T.nonLeafDegreeSeq ∧
      ((T'.wienerIndex : ℤ) - T.wienerIndex) =
        (((T.pathSlice p (Fin.last L)).card : ℤ) - (T.pathSlice p 0).card) *
          ∑ r ∈ Finset.univ.filter (fun r : Fin (L + 1) ↦ 0 < r.val ∧ r.val < L),
            (2 * (r.val : ℤ) - L) * (T.pathSlice p r).card := by
  let Ny := (T.neighborFinset (p 0)).erase (p ⟨1, by omega⟩)
  let Nx := (T.neighborFinset (p (Fin.last L))).erase (p ⟨L - 1, by omega⟩)
  have hadj0 : T.Adj (p 0) (p ⟨1, by omega⟩) := hp.2 ⟨0, hL⟩
  have hadjL : T.Adj (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
    have h := (hp.2 ⟨L - 1, by omega⟩).symm
    have h1 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rwa [h1] at h
  have hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩ := fun w hw ↦
    ⟨(T.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
  have hNx : ∀ w ∈ Nx, T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩ := fun w hw ↦
    ⟨(T.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
  have hNy_card : Ny.card + 1 = T.degree (p 0) :=
    Finset.card_erase_add_one ((T.mem_neighborFinset _ _).mpr hadj0)
  have hNx_card : Nx.card + 1 = T.degree (p (Fin.last L)) :=
    Finset.card_erase_add_one ((T.mem_neighborFinset _ _).mpr hadjL)
  have hbal : T.degree (p 0) - Ny.card = T.degree (p (Fin.last L)) - Nx.card := by omega
  obtain ⟨hdm, hnl⟩ := hT.degreeMultiset_branchSwapGraph_eq hL hp hNy hNx hbal
  refine ⟨hT.isTree_branchSwapGraph hL hp hNy hNx, hdm, hnl, ?_⟩
  have hBy_card : (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card + 1 = (T.pathSlice p 0).card := by
    rw [pathSlice_zero_eq_edgeSide hL, hT.edgeSide_eq_insert_biUnion_erase hadj0]
    have hv_not : p 0 ∉ Ny.biUnion (fun w ↦ T.edgeSide w (p 0)) := by
      simp only [Finset.mem_biUnion, not_exists, not_and]
      intro w hw hv_in
      exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hNy w hw).1.symm).notMem_edgeSide
        hv_in
    rw [Finset.card_insert_of_notMem hv_not]
  have hBx_card : (Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card + 1 =
      (T.pathSlice p (Fin.last L)).card := by
    rw [pathSlice_last_eq_edgeSide hL, hT.edgeSide_eq_insert_biUnion_erase hadjL]
    have hv_not : p (Fin.last L) ∉ Nx.biUnion (fun w ↦ T.edgeSide w (p (Fin.last L))) := by
      simp only [Finset.mem_biUnion, not_exists, not_and]
      intro w hw hv_in
      exact (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic (hNx w hw).1.symm).notMem_edgeSide
        hv_in
    rw [Finset.card_insert_of_notMem hv_not]
  rw [hT.wienerIndex_branchSwapGraph_sub hL hp hNy hNx]
  have hdelta : ((Nx.biUnion fun w ↦ T.edgeSide w (p (Fin.last L))).card : ℤ) -
      (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card =
      (T.pathSlice p (Fin.last L)).card - (T.pathSlice p 0).card := by omega
  rw [hdelta]
  congr 1
  let mid : Finset (Fin (L + 1)) :=
    Finset.univ.filter (fun r : Fin (L + 1) ↦ 0 < r.val ∧ r.val < L)
  have huniv : (Finset.univ : Finset (Fin (L + 1))) = insert 0 (insert (Fin.last L) mid) := by
    ext r
    simp only [mid, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hr0 : r.val = 0
    · exact Or.inl (Fin.ext hr0)
    · by_cases hrL : r.val = L
      · exact Or.inr (Or.inl (Fin.ext hrL))
      · have := r.isLt; exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have h0_not : (0 : Fin (L + 1)) ∉ insert (Fin.last L) mid := by
    simp only [mid, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega,
      fun h ↦ Nat.lt_irrefl 0 h.1⟩
  have hL_not : Fin.last L ∉ mid := by
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last]
    exact fun h ↦ Nat.lt_irrefl L h.2
  conv_lhs =>
    rw [huniv, Finset.sum_insert h0_not, Finset.sum_insert hL_not]
  simp only [Fin.val_zero, Fin.val_last]
  ring

open scoped Classical in
/-- **Degree-swapping branch transfer**: when `T.degree (p (Fin.last L)) < T.degree (p 0)` along an
indexed tree path `p : Fin (L + 1) → V` (`1 ≤ L`), there exists an off-path neighbor subset `Ny` of
`p 0` of size `T.degree (p 0) - T.degree (p (Fin.last L))` such that transferring `Ny` to
`p (Fin.last L)` (`Nx = ∅`) produces a tree `T'` swapping the degrees of `p 0` and `p (Fin.last L)`,
preserving all other degrees and `degreeMultiset`, with `1 ≤ B.card` and exact Wiener-index change
`-(B.card : ℤ) * ((∑ r, (2 * r - L) * |pathSlice p r|) + L * B.card)`. -/
theorem IsTree.exists_branchTransfer_of_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {L : ℕ} (hL : 1 ≤ L) {p : Fin (L + 1) → V}
    (hp : T.IsIndexedTreePath p) (hdeg : T.degree (p (Fin.last L)) < T.degree (p 0)) :
    ∃ Ny : Finset V,
      (∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩) ∧
      Ny.card = T.degree (p 0) - T.degree (p (Fin.last L)) ∧
      1 ≤ (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card ∧
      (Ny.biUnion fun w ↦ T.edgeSide w (p 0)) ⊆ T.pathSlice p 0 \ {p 0} ∧
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).IsTree ∧
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).degree (p 0) =
        T.degree (p (Fin.last L)) ∧
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).degree (p (Fin.last L)) =
        T.degree (p 0) ∧
      (∀ v : V, v ≠ p 0 → v ≠ p (Fin.last L) →
        (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).degree v = T.degree v) ∧
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).degreeMultiset = T.degreeMultiset ∧
      (T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).nonLeafDegreeSeq = T.nonLeafDegreeSeq ∧
      (((T.branchSwapGraph (p 0) (p (Fin.last L)) Ny ∅).wienerIndex : ℤ) - T.wienerIndex) =
        -((Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card : ℤ) *
          ((∑ r : Fin (L + 1), (2 * (r.val : ℤ) - L) * (T.pathSlice p r).card) +
            (L : ℤ) * (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card) := by
  classical
  have hadj0 : T.Adj (p 0) (p ⟨1, by omega⟩) := hp.2 ⟨0, hL⟩
  have hadjL : T.Adj (p (Fin.last L)) (p ⟨L - 1, by omega⟩) := by
    have h := (hp.2 ⟨L - 1, by omega⟩).symm
    have h1 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rwa [h1] at h
  have hdL_pos : 1 ≤ T.degree (p (Fin.last L)) :=
    Finset.card_pos.mpr ⟨p ⟨L - 1, by omega⟩, (T.mem_neighborFinset _ _).mpr hadjL⟩
  let cand := (T.neighborFinset (p 0)).erase (p ⟨1, by omega⟩)
  have hcand_card : cand.card + 1 = T.degree (p 0) :=
    Finset.card_erase_add_one ((T.mem_neighborFinset _ _).mpr hadj0)
  have hcand_le : T.degree (p 0) - T.degree (p (Fin.last L)) ≤ cand.card := by omega
  obtain ⟨Ny, hNy_sub, hNy_card⟩ := Finset.exists_subset_card_eq hcand_le
  have hNy : ∀ w ∈ Ny, T.Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩ := fun w hw ↦
    ⟨(T.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (hNy_sub hw)).2,
      (Finset.mem_erase.mp (hNy_sub hw)).1⟩
  have hNx : ∀ w ∈ (∅ : Finset V), T.Adj (p (Fin.last L)) w ∧ w ≠ p ⟨L - 1, by omega⟩ :=
    fun _ hw ↦ (Finset.notMem_empty _ hw).elim
  obtain ⟨hsub_y, _, _, _, _, _, _, _, _, _, _⟩ := hT.offPath_mem_props hL hp hNy hNx
  obtain ⟨w₀, hw₀⟩ : Ny.Nonempty := Finset.card_pos.mp (by omega)
  have hB_pos : 1 ≤ (Ny.biUnion fun w ↦ T.edgeSide w (p 0)).card :=
    Finset.card_pos.mpr ⟨w₀, Finset.mem_biUnion.mpr ⟨w₀, hw₀, self_mem_edgeSide T w₀ (p 0)⟩⟩
  have hB_sub : (Ny.biUnion fun w ↦ T.edgeSide w (p 0)) ⊆ T.pathSlice p 0 \ {p 0} :=
    fun z hz ↦ by
      obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
      exact hsub_y w hw hzw
  have hbal : T.degree (p 0) - Ny.card = T.degree (p (Fin.last L)) - (∅ : Finset V).card := by
    rw [Finset.card_empty]; omega
  obtain ⟨hdm, hnl⟩ := hT.degreeMultiset_branchSwapGraph_eq hL hp hNy hNx hbal
  have hd0 := hT.degree_branchSwapGraph_zero hL hp hNy hNx
  have hdL := hT.degree_branchSwapGraph_last hL hp hNy hNx
  rw [Finset.card_empty] at hd0 hdL
  refine ⟨Ny, hNy, hNy_card, hB_pos, hB_sub, hT.isTree_branchSwapGraph hL hp hNy hNx,
    by omega, by omega,
    fun v hv0 hvL ↦ hT.degree_branchSwapGraph_of_ne hL hp hNy hNx hv0 hvL, hdm, hnl, ?_⟩
  rw [hT.wienerIndex_branchSwapGraph_sub hL hp hNy hNx, Finset.biUnion_empty, Finset.card_empty]
  push_cast
  ring

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: transferring both off-path leaves
`{2, 3}` of `starGraph (0 : Fin 4)` to leaf `1` preserves `IsTree` and `degreeMultiset`, while
transferring `{2}` alone produces a tree with strictly larger Wiener index (`9 < 10`). -/
theorem branchSwapGraph_star_fin4_witness :
    ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2, 3} ∅).IsTree ∧
      ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2, 3} ∅).degreeMultiset =
        (starGraph (0 : Fin 4)).degreeMultiset ∧
      ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2} ∅).IsTree ∧
      (starGraph (0 : Fin 4)).wienerIndex <
        ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2} ∅).wienerIndex := by
  let p : Fin 2 → Fin 4 := ![0, 1]
  have hp : (starGraph (0 : Fin 4)).IsIndexedTreePath p := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · fin_cases i
      simp [p, starGraph]
  have hT : (starGraph (0 : Fin 4)).IsTree := isTree_starGraph 0
  have hNy23 : ∀ w ∈ ({2, 3} : Finset (Fin 4)),
      (starGraph (0 : Fin 4)).Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · simp [p, starGraph]
    · rw [Finset.mem_singleton.mp hw']
      simp [p, starGraph]
  have hNy2 : ∀ w ∈ ({2} : Finset (Fin 4)),
      (starGraph (0 : Fin 4)).Adj (p 0) w ∧ w ≠ p ⟨1, by omega⟩ := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    simp [p, starGraph]
  have hNx : ∀ w ∈ (∅ : Finset (Fin 4)),
      (starGraph (0 : Fin 4)).Adj (p (Fin.last 1)) w ∧ w ≠ p ⟨0, by omega⟩ :=
    fun _ hw ↦ (Finset.notMem_empty _ hw).elim
  have hdeg0 : (starGraph (0 : Fin 4)).degree 0 = 3 := by decide
  have hdeg1 : (starGraph (0 : Fin 4)).degree 1 = 1 := by decide
  have hbal : (starGraph (0 : Fin 4)).degree (p 0) - ({2, 3} : Finset (Fin 4)).card =
      (starGraph (0 : Fin 4)).degree (p (Fin.last 1)) - (∅ : Finset (Fin 4)).card := by
    change (starGraph (0 : Fin 4)).degree 0 - ({2, 3} : Finset (Fin 4)).card =
      (starGraph (0 : Fin 4)).degree 1 - 0
    have hc : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
    omega
  let _ : DecidableRel ((starGraph (0 : Fin 4)).Adj) := inferInstance
  obtain ⟨hdm, _⟩ := hT.degreeMultiset_branchSwapGraph_eq le_rfl hp hNy23 hNx hbal
  have htree23 : ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2, 3} ∅).IsTree :=
    hT.isTree_branchSwapGraph le_rfl hp hNy23 hNx
  have htree2 : ((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2} ∅).IsTree :=
    hT.isTree_branchSwapGraph le_rfl hp hNy2 hNx
  refine ⟨htree23, hdm, htree2, ?_⟩
  have hstar_w : (starGraph (0 : Fin 4)).wienerIndex = 9 := by
    rw [wienerIndex_starGraph]; decide
  have hdiff := hT.wienerIndex_branchSwapGraph_sub le_rfl hp hNy2 hNx
  have hB2 :
      (({2} : Finset (Fin 4)).biUnion fun w ↦ (starGraph (0 : Fin 4)).edgeSide w 0) = {2} := by
    rw [Finset.singleton_biUnion]
    exact edgeSide_eq_singleton fun z hz ↦ by
      fin_cases z <;> simp [starGraph] at hz ⊢
  have hS1 : (starGraph (0 : Fin 4)).pathSlice p (Fin.last 1) = {1} := by
    rw [pathSlice_last_eq_edgeSide le_rfl]
    exact edgeSide_eq_singleton fun z hz ↦ by
      fin_cases z <;> simp [p, starGraph] at hz ⊢
  have hS0_card : ((starGraph (0 : Fin 4)).pathSlice p 0).card = 3 := by
    have htot := hT.sum_card_pathSlice hp
    rw [Fin.sum_univ_two] at htot
    have hc1 : ((starGraph (0 : Fin 4)).pathSlice p 1).card = 1 := by
      change ((starGraph (0 : Fin 4)).pathSlice p (Fin.last 1)).card = 1
      rw [hS1]; rfl
    have hcard4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  dsimp only [p] at hdiff
  change (((starGraph (0 : Fin 4)).branchSwapGraph 0 1 {2} ∅).wienerIndex : ℤ) -
    (starGraph (0 : Fin 4)).wienerIndex = _ at hdiff
  have hp0 : (![0, 1] : Fin 2 → Fin 4) 0 = 0 := rfl
  rw [Finset.biUnion_empty, Finset.card_empty, hp0, hB2, Fin.sum_univ_two] at hdiff
  have hc2 : ({2} : Finset (Fin 4)).card = 1 := rfl
  have hcS1 : ((starGraph (0 : Fin 4)).pathSlice ![0, 1] 1).card = 1 := by
    change ((starGraph (0 : Fin 4)).pathSlice p (Fin.last 1)).card = 1
    rw [hS1]; rfl
  have hcS0 : ((starGraph (0 : Fin 4)).pathSlice ![0, 1] 0).card = 3 := hS0_card
  rw [hc2, hcS0, hcS1] at hdiff
  norm_num at hdiff
  omega

end BranchTransferWiener

end SimpleGraph
