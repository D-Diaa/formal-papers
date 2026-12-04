module

public import PaperLib.Combinatorics.WienerIndex.GreedyConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Characterization of Rooted Greedy Trees

This file develops the exact local/subtree structural characterization of rooted greedy trees
`(T, r)` together with the rooted subtree-size strict dominance inequality under `SubtreeBeats`.

## Main declarations

- `SimpleGraph.Connected.treeRootHeight_lt_card`: in a connected finite graph `G` on `V`, every
  vertex `v` satisfies `G.treeRootHeight r v < Fintype.card V`.
- `SimpleGraph.SubtreeBeats`: `T.SubtreeBeats r u₀ w₀` holds when `u₀` and `w₀` have descendants
  `u` and `w` at equal root height with `T.degree w < T.degree u`.
- `SimpleGraph.IsRepairedGreedyCharacterized`: exact 4-condition structural characterization of a
  rooted greedy tree `(T, r)`:
  `(i)` root degree maximality;
  `(ii)` leaf-height balance (`|h(u) - h(w)| ≤ 1` for leaves `u, w`);
  `(iii')` strict height degree-antitonicity (`h(w) < h(u) → d(u) ≤ d(w)`);
  `(iv')` uniform subtree dominance (`u₀ ≠ w₀`, `h(u₀) = h(w₀)`, `SubtreeBeats r u₀ w₀` implies
  `d(w') ≤ d(u')` for all equal-height descendants `u'` of `u₀` and `w'` of `w₀`).
- `SimpleGraph.IsTree.leaf_height_balance_of_root_max_of_height_antitone`: under conditions `(i)`
  and `(iii')` on any finite tree, every vertex `u` has height at most `treeRootHeight r w + 1` for
  every leaf `w` (`T.degree w = 1`), implying leaf-height balance `(ii)`.
- `SimpleGraph.IsTree.card_rootedSubtreeFinset_lt_of_subtreeBeats`: under
  `IsRepairedGreedyCharacterized`, `SubtreeBeats r u₀ w₀` forces
  `(hT.rootedSubtreeFinset r w₀).card < (hT.rootedSubtreeFinset r u₀).card`.
- `SimpleGraph.isGreedyTree_iff_isRepairedGreedyCharacterized`:
  `T.IsGreedyTree r ↔ T.IsTree ∧ T.IsRepairedGreedyCharacterized r`.
- `SimpleGraph.isRepairedGreedyCharacterized_starGraph_fin4`: concrete `[Nontrivial]` witness.
-/

@[expose] public section

namespace SimpleGraph

section StructuralHelpers

/-- Every vertex height in a finite connected graph is strictly less than `Fintype.card V`. -/
theorem Connected.treeRootHeight_lt_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (r v : V) : G.treeRootHeight r v < Fintype.card V := by
  classical
  rw [treeRootHeight_def]
  obtain ⟨q, hq_len⟩ := (hG r v).exists_walk_length_eq_dist
  have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
  have hcard : q.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support, hq_len] at hcard
  omega

open scoped Classical in
/-- In a rooted graph `(G, r)`, vertex `u₀` **subtree-beats** `w₀` if there exist descendants
`u` of `u₀` and `w` of `w₀` at equal root height with `G.degree w < G.degree u`. -/
def SubtreeBeats {V : Type*} [Fintype V] (G : SimpleGraph V) (r u₀ w₀ : V) : Prop :=
  ∃ u w : V, G.IsTreeAncestor r u₀ u ∧ G.IsTreeAncestor r w₀ w ∧
    G.treeRootHeight r u = G.treeRootHeight r w ∧ G.degree w < G.degree u

open scoped Classical in
/-- Repaired 4-condition local/subtree characterization of a rooted greedy tree `(T, r)`. -/
def IsRepairedGreedyCharacterized {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) : Prop :=
  (∀ u : V, T.degree u ≤ T.degree r) ∧
  (∀ u w : V, T.degree u = 1 → T.degree w = 1 →
    T.treeRootHeight r u ≤ T.treeRootHeight r w + 1) ∧
  (∀ u w : V, T.treeRootHeight r w < T.treeRootHeight r u → T.degree u ≤ T.degree w) ∧
  (∀ u₀ w₀ : V, u₀ ≠ w₀ → T.treeRootHeight r u₀ = T.treeRootHeight r w₀ →
    T.SubtreeBeats r u₀ w₀ →
    ∀ u' w' : V, T.IsTreeAncestor r u₀ u' → T.IsTreeAncestor r w₀ w' →
      T.treeRootHeight r u' = T.treeRootHeight r w' → T.degree w' ≤ T.degree u')

open scoped Classical in
/-- Unfolded characterization of `SimpleGraph.SubtreeBeats`. -/
theorem subtreeBeats_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (r u₀ w₀ : V) :
    G.SubtreeBeats r u₀ w₀ ↔
      ∃ u w : V, G.IsTreeAncestor r u₀ u ∧ G.IsTreeAncestor r w₀ w ∧
        G.treeRootHeight r u = G.treeRootHeight r w ∧ G.degree w < G.degree u := Iff.rfl

open scoped Classical in
/-- Unfolded characterization of `SimpleGraph.IsRepairedGreedyCharacterized`. -/
theorem isRepairedGreedyCharacterized_iff {V : Type*} [Fintype V] (T : SimpleGraph V) (r : V) :
    T.IsRepairedGreedyCharacterized r ↔
      (∀ u : V, T.degree u ≤ T.degree r) ∧
      (∀ u w : V, T.degree u = 1 → T.degree w = 1 →
        T.treeRootHeight r u ≤ T.treeRootHeight r w + 1) ∧
      (∀ u w : V, T.treeRootHeight r w < T.treeRootHeight r u → T.degree u ≤ T.degree w) ∧
      (∀ u₀ w₀ : V, u₀ ≠ w₀ → T.treeRootHeight r u₀ = T.treeRootHeight r w₀ →
        T.SubtreeBeats r u₀ w₀ →
        ∀ u' w' : V, T.IsTreeAncestor r u₀ u' → T.IsTreeAncestor r w₀ w' →
          T.treeRootHeight r u' = T.treeRootHeight r w' → T.degree w' ≤ T.degree u') := Iff.rfl

open scoped Classical in
/-- On any finite tree `T`, root degree maximality `(i)` and strict height degree-antitonicity
`(iii')` bound every vertex's height by `T.treeRootHeight r w + 1` for any leaf `w`
(`T.degree w = 1`), directly implying leaf-height balance `(ii)`. -/
theorem IsTree.leaf_height_balance_of_root_max_of_height_antitone {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (hroot : ∀ x : V, T.degree x ≤ T.degree r)
    (hanti : ∀ x y : V, T.treeRootHeight r y < T.treeRootHeight r x →
      T.degree x ≤ T.degree y)
    (u : V) {w : V} (hw : T.degree w = 1) :
    T.treeRootHeight r u ≤ T.treeRootHeight r w + 1 := by
  classical
  by_contra hlt
  have h2 : T.treeRootHeight r w + 2 ≤ T.treeRootHeight r u := by omega
  have hur : u ≠ r := fun heq ↦ by
    rw [heq, treeRootHeight_self] at h2; omega
  have hnt : Nontrivial V := ⟨⟨u, r, hur⟩⟩
  by_cases hwr : w = r
  · have hdr : T.degree r = 1 := hwr ▸ hw
    have hall1 : ∀ x : V, T.degree x = 1 := fun x ↦ by
      have hlo := hT.connected.one_le_degree_of_nontrivial x
      have hhi := hroot x
      omega
    have hsum1 : ∑ x : V, T.degree x = Fintype.card V := by
      rw [Finset.sum_congr rfl fun x _ ↦ hall1 x]
      simp
    have hsum2 : ∑ x : V, T.degree x = 2 * T.edgeFinset.card :=
      T.sum_degrees_eq_twice_card_edges
    have hc := hT.card_edgeFinset
    have hcard2 : Fintype.card V = 2 := by omega
    have hlt_card := hT.connected.treeRootHeight_lt_card r u
    omega
  · obtain ⟨a, ha_anc, ha_h⟩ := hT.exists_isTreeAncestor_of_le r u
      (k := T.treeRootHeight r w + 1) (by omega)
    obtain ⟨c, hc_anc, hc_h⟩ := hT.exists_isTreeAncestor_of_le r u
      (k := T.treeRootHeight r w + 2) h2
    have hac_anc : T.IsTreeAncestor r a c :=
      hT.isTreeAncestor_of_isTreeAncestor_of_height_le ha_anc hc_anc (by omega)
    have hadj_ac : T.Adj a c := by
      rw [isTreeAncestor_iff] at hac_anc
      rw [treeRootHeight_def] at ha_h hc_h
      exact T.dist_eq_one_iff_adj.mp (by omega)
    have har : a ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hpa : T.IsTreeParent r (hT.treeParent r a) a := hT.isTreeParent_treeParent har
    have hpc_ne : hT.treeParent r a ≠ c := fun heq ↦ by
      have hp_h : T.treeRootHeight r (hT.treeParent r a) + 1 = T.treeRootHeight r a := hpa.2
      rw [heq, hc_h, ha_h] at hp_h
      omega
    have hsub : ({hT.treeParent r a, c} : Finset V) ⊆ T.neighborFinset a := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [T.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hpa.1.symm
      · exact hadj_ac
    have hdeg_a : 2 ≤ T.degree a := by
      rw [← T.card_neighborFinset_eq_degree]
      have hc2 : ({hT.treeParent r a, c} : Finset V).card = 2 := Finset.card_pair hpc_ne
      exact hc2 ▸ Finset.card_le_card hsub
    have hle_a : T.degree a ≤ T.degree w := hanti a w (by omega)
    omega

end StructuralHelpers

section ForwardCharacterization

/-- Along a greedy BFS order `e`, relative order between equal-height vertices `u₀` and `w₀`
is preserved between all equal-height descendants `u` of `u₀` and `w` of `w₀`. -/
lemma IsGreedyBFSOrder.lt_of_isTreeAncestor_of_lt {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} {e : Fin (Fintype.card V) ≃ V}
    (he : T.IsGreedyBFSOrder r e) {u₀ w₀ : V}
    (hh₀ : T.treeRootHeight r u₀ = T.treeRootHeight r w₀)
    (hlt₀ : e.symm u₀ < e.symm w₀) :
    ∀ {u w : V}, T.IsTreeAncestor r u₀ u → T.IsTreeAncestor r w₀ w →
      T.treeRootHeight r u = T.treeRootHeight r w → e.symm u < e.symm w := by
  obtain ⟨hT, he0, _, he_mono, _⟩ := he
  suffices ∀ m : ℕ, ∀ {u w : V}, T.IsTreeAncestor r u₀ u → T.IsTreeAncestor r w₀ w →
      T.treeRootHeight r u = T.treeRootHeight r u₀ + m →
      T.treeRootHeight r w = T.treeRootHeight r u₀ + m → e.symm u < e.symm w by
    intro u w hu hw hhw
    have hle : T.treeRootHeight r u₀ ≤ T.treeRootHeight r u := by
      rw [treeRootHeight_def, treeRootHeight_def]; rw [isTreeAncestor_iff] at hu; omega
    exact this (T.treeRootHeight r u - T.treeRootHeight r u₀) hu hw (by omega) (by omega)
  intro m
  induction m with
  | zero =>
    intro u w hu hw hhu hhw
    have hu_eq : u = u₀ := (hT.eq_of_isTreeAncestor_of_height_eq hu
      (T.isTreeAncestor_refl r u) (by omega)).symm
    have hw_eq : w = w₀ := (hT.eq_of_isTreeAncestor_of_height_eq hw
      (T.isTreeAncestor_refl r w) (by omega)).symm
    rw [hu_eq, hw_eq]
    exact hlt₀
  | succ m ih =>
    intro u w hu hw hhu hhw
    have hur : u ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hwr : w ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hpu : T.IsTreeParent r (hT.treeParent r u) u := hT.isTreeParent_treeParent hur
    have hpw : T.IsTreeParent r (hT.treeParent r w) w := hT.isTreeParent_treeParent hwr
    have hpu_h : T.treeRootHeight r (hT.treeParent r u) = T.treeRootHeight r u₀ + m := by
      have := hpu.2; simp only [treeRootHeight_def] at hhu ⊢; omega
    have hpw_h : T.treeRootHeight r (hT.treeParent r w) = T.treeRootHeight r u₀ + m := by
      have := hpw.2; simp only [treeRootHeight_def] at hhw ⊢; omega
    have hu₀_pu : T.IsTreeAncestor r u₀ (hT.treeParent r u) :=
      hT.isTreeAncestor_of_isTreeAncestor_of_height_le hu
        (isTreeParent_imp_isTreeAncestor hpu) (by omega)
    have hw₀_pw : T.IsTreeAncestor r w₀ (hT.treeParent r w) :=
      hT.isTreeAncestor_of_isTreeAncestor_of_height_le hw
        (isTreeParent_imp_isTreeAncestor hpw) (by omega)
    have ih_lt : e.symm (hT.treeParent r u) < e.symm (hT.treeParent r w) :=
      ih hu₀_pu hw₀_pw hpu_h hpw_h
    by_contra hnot
    have hle : e.symm w ≤ e.symm u := le_of_not_gt hnot
    have hw_pos : 0 < (e.symm w).val := by
      by_contra h0
      have h0_eq : e.symm w = ⟨0, Nat.zero_lt_of_lt (e.symm w).isLt⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (not_lt.mp h0))
      have hwr_eq : w = r := by
        rw [← e.apply_symm_apply w, h0_eq, he0 (Nat.zero_lt_of_lt (e.symm w).isLt)]
      exact hwr hwr_eq
    have hpar_le := he_mono (e.symm w) (e.symm u) hw_pos hle
    rw [e.apply_symm_apply, e.apply_symm_apply] at hpar_le
    exact not_lt_of_ge hpar_le ih_lt

/-- Every rooted greedy tree satisfies the four local and subtree dominance conditions of
`IsRepairedGreedyCharacterized`. -/
theorem IsGreedyTree.isRepairedGreedyCharacterized {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} (h : T.IsGreedyTree r) :
    T.IsRepairedGreedyCharacterized r := by
  classical
  obtain ⟨e, he⟩ := h
  have hmono_h := he.monotone_treeRootHeight
  have ⟨hT, he0, _, _, he_anti⟩ := he
  have hi : ∀ u : V, T.degree u ≤ T.degree r := fun u ↦ by
    have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    have hr_eq : e ⟨0, h0⟩ = r := he0 h0
    have hle : (⟨0, h0⟩ : Fin (Fintype.card V)) ≤ e.symm u := Fin.le_def.mpr (Nat.zero_le _)
    have hdeg := he_anti hle
    dsimp only at hdeg
    rw [e.apply_symm_apply, hr_eq] at hdeg
    convert hdeg
  have hiii : ∀ u w : V, T.treeRootHeight r w < T.treeRootHeight r u →
      T.degree u ≤ T.degree w := fun u w hlt ↦ by
    have hidx : e.symm w < e.symm u := by
      by_contra hnot
      have hle := hmono_h (le_of_not_gt hnot)
      dsimp only at hle
      rw [e.apply_symm_apply, e.apply_symm_apply] at hle
      omega
    have hdeg := he_anti (le_of_lt hidx)
    dsimp only at hdeg
    rw [e.apply_symm_apply, e.apply_symm_apply] at hdeg
    convert hdeg
  have hii : ∀ u w : V, T.degree u = 1 → T.degree w = 1 →
      T.treeRootHeight r u ≤ T.treeRootHeight r w + 1 := fun u w _ hw ↦
    hT.leaf_height_balance_of_root_max_of_height_antitone hi hiii u hw
  refine ⟨hi, hii, hiii, fun u₀ w₀ hne hh₀ ⟨u, w, hu, hw, hhuw, hdeg_lt⟩ u' w' hu' hw' hhuw' ↦ ?_⟩
  have hu₀_lt_w₀ : e.symm u₀ < e.symm w₀ := by
    rcases lt_trichotomy (e.symm u₀) (e.symm w₀) with hlt | heq | hgt
    · exact hlt
    · exact (hne (e.symm.injective heq)).elim
    · exfalso
      have hw_lt_u := he.lt_of_isTreeAncestor_of_lt hh₀.symm hgt hw hu hhuw.symm
      have hdeg_le := he_anti (le_of_lt hw_lt_u)
      dsimp only at hdeg_le
      rw [e.apply_symm_apply, e.apply_symm_apply] at hdeg_le
      have hdeg_lt' : @SimpleGraph.degree _ T w _ < @SimpleGraph.degree _ T u _ := by
        convert hdeg_lt
      omega
  have hu'_lt_w' := he.lt_of_isTreeAncestor_of_lt hh₀ hu₀_lt_w₀ hu' hw' hhuw'
  have hdeg_le' := he_anti (le_of_lt hu'_lt_w')
  dsimp only at hdeg_le'
  rw [e.apply_symm_apply, e.apply_symm_apply] at hdeg_le'
  convert hdeg_le'

end ForwardCharacterization

section SubtreeDominance

private noncomputable def subtreeLevel {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) (k : ℕ) : Finset V :=
  (hT.rootedSubtreeFinset r v).filter (fun x ↦ T.treeRootHeight r x = k)

private lemma card_rootedSubtreeFinset_eq_sum_subtreeLevel {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r v : V) :
    (hT.rootedSubtreeFinset r v).card =
      ∑ k ∈ Finset.range (Fintype.card V), (subtreeLevel hT r v k).card := by
  have hunion : hT.rootedSubtreeFinset r v =
      (Finset.range (Fintype.card V)).biUnion (subtreeLevel hT r v) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, subtreeLevel, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨T.treeRootHeight r x, hT.connected.treeRootHeight_lt_card r x, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hdisj : (Finset.range (Fintype.card V) : Set ℕ).PairwiseDisjoint (subtreeLevel hT r v) :=
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  conv_lhs => rw [hunion]
  exact Finset.card_biUnion hdisj

private lemma card_subtreeLevel_succ {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {r v : V} (hvr : v ≠ r)
    {k : ℕ} (hk : T.treeRootHeight r v ≤ k) :
    (subtreeLevel hT r v (k + 1)).card =
      ∑ x ∈ subtreeLevel hT r v k, (T.degree x - 1) := by
  have hpos_v : 0 < T.treeRootHeight r v := hT.connected.treeRootHeight_pos_iff.mpr hvr
  let children : V → Finset V := fun x ↦ (T.neighborFinset x).erase (hT.treeParent r x)
  have hmem_child : ∀ {x : V}, x ≠ r → ∀ {y : V},
      y ∈ children x ↔ T.IsTreeParent r x y := by
    intro x hxr y
    simp only [children, Finset.mem_erase, T.mem_neighborFinset]
    constructor
    · rintro ⟨hne, hadj⟩
      rcases (hT.adj_iff_isTreeParent_or r x y).mp hadj with hp | hp
      · exact hp
      · exact (hne (hT.eq_treeParent_of_isTreeParent hp)).elim
    · intro hp
      refine ⟨fun heq ↦ ?_, hp.1⟩
      have h1 := (hT.isTreeParent_treeParent hxr).2
      have h2 := hp.2
      rw [← heq] at h1
      omega
  have hbi : subtreeLevel hT r v (k + 1) = (subtreeLevel hT r v k).biUnion children := by
    ext y
    simp only [Finset.mem_biUnion, subtreeLevel, Finset.mem_filter, hT.mem_rootedSubtreeFinset_iff]
    constructor
    · rintro ⟨hvy, hyk⟩
      have hyr : y ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      let p := hT.treeParent r y
      have hpy : T.IsTreeParent r p y := hT.isTreeParent_treeParent hyr
      have hpk : T.treeRootHeight r p = k := by
        have := hpy.2; rw [treeRootHeight_def] at hyk ⊢; omega
      have hvp : T.IsTreeAncestor r v p :=
        hT.isTreeAncestor_of_isTreeAncestor_of_height_le hvy
          (isTreeParent_imp_isTreeAncestor hpy) (by omega)
      have hpr : p ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      exact ⟨p, ⟨hvp, hpk⟩, (hmem_child hpr).mpr hpy⟩
    · rintro ⟨x, ⟨hvx, hxk⟩, hyc⟩
      have hxr : x ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
      have hxy : T.IsTreeParent r x y := (hmem_child hxr).mp hyc
      refine ⟨hT.isTreeAncestor_trans hvx (isTreeParent_imp_isTreeAncestor hxy), ?_⟩
      have := hxy.2; rw [treeRootHeight_def] at hxk ⊢; omega
  have hdisj : (subtreeLevel hT r v k : Set V).PairwiseDisjoint children :=
    fun x₁ hx₁ x₂ hx₂ hne ↦ Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      have hx₁r : x₁ ≠ r := hT.connected.treeRootHeight_pos_iff.mp
        (by have := (Finset.mem_filter.mp hx₁).2; omega)
      have hx₂r : x₂ ≠ r := hT.connected.treeRootHeight_pos_iff.mp
        (by have := (Finset.mem_filter.mp hx₂).2; omega)
      have hp₁ := (hmem_child hx₁r).mp hy₁
      have hp₂ := (hmem_child hx₂r).mp hy₂
      exact hne ((hT.eq_treeParent_of_isTreeParent hp₁).trans
        (hT.eq_treeParent_of_isTreeParent hp₂).symm)
  rw [hbi, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxr : x ≠ r := hT.connected.treeRootHeight_pos_iff.mp
    (by have := (Finset.mem_filter.mp hx).2; omega)
  have hmem_p : hT.treeParent r x ∈ T.neighborFinset x :=
    (T.mem_neighborFinset x (hT.treeParent r x)).mpr (hT.isTreeParent_treeParent hxr).1.symm
  rw [Finset.card_erase_of_mem hmem_p, T.card_neighborFinset_eq_degree]

/-- Under `IsRepairedGreedyCharacterized`, if `u₀ ≠ w₀` have equal root height and
`T.SubtreeBeats r u₀ w₀`, then the rooted subtree at `u₀` has strictly greater cardinality than
the rooted subtree at `w₀`. -/
theorem IsTree.card_rootedSubtreeFinset_lt_of_subtreeBeats {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (hchar : T.IsRepairedGreedyCharacterized r)
    {u₀ w₀ : V} (hne : u₀ ≠ w₀) (hh₀ : T.treeRootHeight r u₀ = T.treeRootHeight r w₀)
    (hbeats : T.SubtreeBeats r u₀ w₀) :
    (hT.rootedSubtreeFinset r w₀).card < (hT.rootedSubtreeFinset r u₀).card := by
  classical
  have hdom := hchar.2.2.2 u₀ w₀ hne hh₀ hbeats
  have hu₀r : u₀ ≠ r := fun heq ↦ hne <| by
    have hw0 : T.treeRootHeight r w₀ = 0 := by rw [← hh₀, heq, treeRootHeight_self]
    have hw_eq : w₀ = r := by
      by_contra hnr; have := hT.connected.treeRootHeight_pos_iff.mpr hnr; omega
    exact heq.trans hw_eq.symm
  have hw₀r : w₀ ≠ r := fun heq ↦ hne <| by
    have hu0 : T.treeRootHeight r u₀ = 0 := by rw [hh₀, heq, treeRootHeight_self]
    have hu_eq : u₀ = r := by
      by_contra hnr; have := hT.connected.treeRootHeight_pos_iff.mpr hnr; omega
    exact hu_eq.trans heq.symm
  have hnt : Nontrivial V := ⟨⟨u₀, w₀, hne⟩⟩
  have hlevel_le : ∀ k : ℕ, (subtreeLevel hT r w₀ k).card ≤ (subtreeLevel hT r u₀ k).card := by
    intro k
    induction k with
    | zero =>
      have hpos : 0 < T.treeRootHeight r w₀ := hT.connected.treeRootHeight_pos_iff.mpr hw₀r
      have hempty : subtreeLevel hT r w₀ 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun x hx ↦ by
          obtain ⟨hanc, h0⟩ := Finset.mem_filter.mp hx
          rw [hT.mem_rootedSubtreeFinset_iff, isTreeAncestor_iff] at hanc
          rw [treeRootHeight_def] at hpos h0
          omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    | succ k ih =>
      by_cases hlt_k : k + 1 < T.treeRootHeight r u₀
      · have hempty : subtreeLevel hT r w₀ (k + 1) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun x hx ↦ by
            obtain ⟨hanc, hk1⟩ := Finset.mem_filter.mp hx
            rw [hT.mem_rootedSubtreeFinset_iff, isTreeAncestor_iff] at hanc
            simp only [treeRootHeight_def] at hh₀ hlt_k hk1
            omega
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
      · by_cases heq_k : k + 1 = T.treeRootHeight r u₀
        · have hsing : ∀ (v : V), T.treeRootHeight r v = k + 1 →
              subtreeLevel hT r v (k + 1) = {v} := fun v hvk ↦ by
            ext x
            simp only [subtreeLevel, Finset.mem_filter, hT.mem_rootedSubtreeFinset_iff,
              Finset.mem_singleton]
            exact ⟨fun ⟨hvx, hxk⟩ ↦
              (hT.eq_of_isTreeAncestor_of_height_eq hvx (T.isTreeAncestor_refl r x)
                (hvk.trans hxk.symm)).symm,
              fun hx ↦ by rw [hx]; exact ⟨T.isTreeAncestor_refl r v, hvk⟩⟩
          rw [hsing w₀ (hh₀.symm.trans heq_k.symm), hsing u₀ heq_k.symm]
          simp
        · have hk_ge_u : T.treeRootHeight r u₀ ≤ k := by omega
          have hk_ge_w : T.treeRootHeight r w₀ ≤ k := by omega
          rw [card_subtreeLevel_succ hT hw₀r hk_ge_w, card_subtreeLevel_succ hT hu₀r hk_ge_u]
          by_cases hLw_empty : subtreeLevel hT r w₀ k = ∅
          · rw [hLw_empty, Finset.sum_empty]
            exact Nat.zero_le _
          · obtain ⟨w_max, hw_max_mem, hw_max_sup⟩ :=
              Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hLw_empty)
                (fun x ↦ T.degree x - 1)
            let D := T.degree w_max - 1
            have h1 : ∑ x ∈ subtreeLevel hT r w₀ k, (T.degree x - 1) ≤
                (subtreeLevel hT r w₀ k).card * D := by
              have := Finset.sum_le_card_nsmul (subtreeLevel hT r w₀ k) (fun x ↦ T.degree x - 1) D
                fun x hx ↦ (Finset.le_sup (f := fun z ↦ T.degree z - 1) hx).trans_eq hw_max_sup
              simpa using this
            have h2 : (subtreeLevel hT r w₀ k).card * D ≤
                (subtreeLevel hT r u₀ k).card * D := Nat.mul_le_mul_right D ih
            have h3 : (subtreeLevel hT r u₀ k).card * D ≤
                ∑ x ∈ subtreeLevel hT r u₀ k, (T.degree x - 1) := by
              have := Finset.card_nsmul_le_sum (subtreeLevel hT r u₀ k) (fun x ↦ T.degree x - 1) D
                fun u' hu' ↦ by
                  obtain ⟨hu'_anc, hu'_k⟩ := Finset.mem_filter.mp hu'
                  obtain ⟨hwm_anc, hwm_k⟩ := Finset.mem_filter.mp hw_max_mem
                  rw [hT.mem_rootedSubtreeFinset_iff] at hu'_anc hwm_anc
                  have hd_le := hdom u' w_max hu'_anc hwm_anc (hu'_k.trans hwm_k.symm)
                  have hd_le' : T.degree w_max ≤ T.degree u' := by convert hd_le
                  dsimp only [D]; omega
              simpa using this
            omega
  obtain ⟨u, w, hu_anc, hw_anc, hhuw, hdeg_lt⟩ := hbeats
  have hdeg_lt' : T.degree w < T.degree u := by convert hdeg_lt
  let k_star := T.treeRootHeight r u
  have hk_ge_u : T.treeRootHeight r u₀ ≤ k_star := by
    dsimp only [k_star]; simp only [treeRootHeight_def]; rw [isTreeAncestor_iff] at hu_anc; omega
  have hk_ge_w : T.treeRootHeight r w₀ ≤ k_star := by omega
  have hu_mem : u ∈ subtreeLevel hT r u₀ k_star :=
    Finset.mem_filter.mpr ⟨(hT.mem_rootedSubtreeFinset_iff r u₀ u).mpr hu_anc, rfl⟩
  have hw_mem : w ∈ subtreeLevel hT r w₀ k_star :=
    Finset.mem_filter.mpr ⟨(hT.mem_rootedSubtreeFinset_iff r w₀ w).mpr hw_anc, hhuw.symm⟩
  have hdw_pos : 1 ≤ T.degree w := hT.connected.one_le_degree_of_nontrivial w
  have hur : u ≠ r := hT.connected.treeRootHeight_pos_iff.mp
    (lt_of_lt_of_le (hT.connected.treeRootHeight_pos_iff.mpr hu₀r) hk_ge_u)
  have hu_has_child : ∃ c, c ∈ (T.neighborFinset u).erase (hT.treeParent r u) := by
    apply Finset.card_pos.mp
    have hp_mem : hT.treeParent r u ∈ T.neighborFinset u :=
      (T.mem_neighborFinset u (hT.treeParent r u)).mpr (hT.isTreeParent_treeParent hur).1.symm
    rw [Finset.card_erase_of_mem hp_mem, T.card_neighborFinset_eq_degree]
    omega
  obtain ⟨c_u, hc_u⟩ := hu_has_child
  have hc_u_par : T.IsTreeParent r u c_u := by
    obtain ⟨hne_p, hadj_uc⟩ := Finset.mem_erase.mp hc_u
    rw [T.mem_neighborFinset] at hadj_uc
    rcases (hT.adj_iff_isTreeParent_or r u c_u).mp hadj_uc with hp | hp
    · exact hp
    · exact (hne_p (hT.eq_treeParent_of_isTreeParent hp)).elim
  have hk1_lt_card : k_star + 1 < Fintype.card V := by
    have hch : T.treeRootHeight r c_u = k_star + 1 := by
      have := hc_u_par.2; dsimp only [k_star]; simp only [treeRootHeight_def]; omega
    rw [← hch]
    exact hT.connected.treeRootHeight_lt_card r c_u
  have hstrict : (subtreeLevel hT r w₀ (k_star + 1)).card <
      (subtreeLevel hT r u₀ (k_star + 1)).card := by
    rw [card_subtreeLevel_succ hT hw₀r hk_ge_w, card_subtreeLevel_succ hT hu₀r hk_ge_u]
    obtain ⟨w_max, hw_max_mem, hw_max_sup⟩ :=
      Finset.exists_mem_eq_sup _ ⟨w, hw_mem⟩ (fun x ↦ T.degree x - 1)
    let D := T.degree w_max - 1
    have hw_le_D : ∀ x ∈ subtreeLevel hT r w₀ k_star, T.degree x - 1 ≤ D :=
      fun x hx ↦ (Finset.le_sup (f := fun z ↦ T.degree z - 1) hx).trans_eq hw_max_sup
    have hu_ge_D : ∀ u' ∈ subtreeLevel hT r u₀ k_star, D ≤ T.degree u' - 1 := fun u' hu' ↦ by
      obtain ⟨hu'_anc, hu'_k⟩ := Finset.mem_filter.mp hu'
      obtain ⟨hwm_anc, hwm_k⟩ := Finset.mem_filter.mp hw_max_mem
      rw [hT.mem_rootedSubtreeFinset_iff] at hu'_anc hwm_anc
      have hd_le := hdom u' w_max hu'_anc hwm_anc (hu'_k.trans hwm_k.symm)
      have hd_le' : T.degree w_max ≤ T.degree u' := by convert hd_le
      dsimp only [D]; omega
    have hmul_le : (subtreeLevel hT r w₀ k_star).card * D ≤
        (subtreeLevel hT r u₀ k_star).card * D := Nat.mul_le_mul_right D (hlevel_le k_star)
    by_cases hlt_D : T.degree w - 1 < D
    · have hlt1 : ∑ x ∈ subtreeLevel hT r w₀ k_star, (T.degree x - 1) <
          ∑ _x ∈ subtreeLevel hT r w₀ k_star, D :=
        Finset.sum_lt_sum hw_le_D ⟨w, hw_mem, hlt_D⟩
      rw [Finset.sum_const, smul_eq_mul] at hlt1
      have hle3 : (subtreeLevel hT r u₀ k_star).card * D ≤
          ∑ x ∈ subtreeLevel hT r u₀ k_star, (T.degree x - 1) := by
        simpa using Finset.card_nsmul_le_sum _ _ D hu_ge_D
      omega
    · have heq_D : T.degree w - 1 = D := le_antisymm (hw_le_D w hw_mem) (not_lt.mp hlt_D)
      have hle1 : ∑ x ∈ subtreeLevel hT r w₀ k_star, (T.degree x - 1) ≤
          (subtreeLevel hT r w₀ k_star).card * D := by
        simpa using Finset.sum_le_card_nsmul _ _ D hw_le_D
      have hlt3 : ∑ _x ∈ subtreeLevel hT r u₀ k_star, D <
          ∑ x ∈ subtreeLevel hT r u₀ k_star, (T.degree x - 1) :=
        Finset.sum_lt_sum hu_ge_D ⟨u, hu_mem, by omega⟩
      rw [Finset.sum_const, smul_eq_mul] at hlt3
      omega
  rw [card_rootedSubtreeFinset_eq_sum_subtreeLevel, card_rootedSubtreeFinset_eq_sum_subtreeLevel]
  exact Finset.sum_lt_sum (fun k _ ↦ hlevel_le k)
    ⟨k_star + 1, Finset.mem_range.mpr hk1_lt_card, hstrict⟩

end SubtreeDominance

section ConverseCharacterization

private noncomputable def greedyStepKey {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (idx0 : V ≃ Fin (Fintype.card V)) (v : V) : ℕ :=
  (Fintype.card V - (hT.rootedSubtreeFinset r v).card) * (Fintype.card V + 1) + (idx0 v).val

private noncomputable def greedyDepthKey {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (idx0 : V ≃ Fin (Fintype.card V)) :
    ℕ → V → ℕ
  | 0, v => greedyStepKey hT r idx0 v
  | d + 1, v =>
      greedyDepthKey hT r idx0 d (hT.treeParent r v) *
        ((Fintype.card V + 1) * (Fintype.card V + 1)) + greedyStepKey hT r idx0 v

private lemma greedyDepthKey_props {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (idx0 : V ≃ Fin (Fintype.card V))
    (d : ℕ) (v : V) :
    let B := (Fintype.card V + 1) * (Fintype.card V + 1)
    greedyDepthKey hT r idx0 d v < B ^ (d + 1) ∧
      greedyDepthKey hT r idx0 d v % (Fintype.card V + 1) = (idx0 v).val := by
  let n := Fintype.card V
  let B := (n + 1) * (n + 1)
  have hstep_lt : ∀ x : V, greedyStepKey hT r idx0 x < B := fun x ↦ by
    unfold greedyStepKey
    have hsub : n - (hT.rootedSubtreeFinset r x).card ≤ n := Nat.sub_le _ _
    have hidx : (idx0 x).val < n := (idx0 x).isLt
    have hmul : (n - (hT.rootedSubtreeFinset r x).card) * (n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) hsub
    dsimp only [B, n] at hmul hidx ⊢
    nlinarith
  have hstep_mod : ∀ x : V, greedyStepKey hT r idx0 x % (n + 1) = (idx0 x).val := fun x ↦ by
    unfold greedyStepKey
    change ((n - (hT.rootedSubtreeFinset r x).card) * (n + 1) + (idx0 x).val) % (n + 1) =
      (idx0 x).val
    rw [Nat.add_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by have := (idx0 x).isLt; omega)]
  induction d generalizing v with
  | zero =>
    exact ⟨by simpa [greedyDepthKey, pow_one, B, n] using hstep_lt v, hstep_mod v⟩
  | succ d ih =>
    obtain ⟨ih_lt, _⟩ := ih (hT.treeParent r v)
    constructor
    · change greedyDepthKey hT r idx0 d (hT.treeParent r v) * B + greedyStepKey hT r idx0 v <
          B ^ (d + 1 + 1)
      have h1 : greedyDepthKey hT r idx0 d (hT.treeParent r v) + 1 ≤ B ^ (d + 1) := ih_lt
      have h2 := Nat.mul_le_mul_right B h1
      rw [add_mul, one_mul, ← pow_succ] at h2
      exact lt_of_lt_of_le (Nat.add_lt_add_left (hstep_lt v) _) h2
    · simp only [greedyDepthKey]
      have hdiv : greedyDepthKey hT r idx0 d (hT.treeParent r v) * B =
          (greedyDepthKey hT r idx0 d (hT.treeParent r v) * (n + 1)) * (n + 1) := by
        dsimp only [B, n]; ring
      change (greedyDepthKey hT r idx0 d (hT.treeParent r v) * B + greedyStepKey hT r idx0 v) %
          (n + 1) = (idx0 v).val
      rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right]
      exact hstep_mod v

private lemma exists_divergent_ancestors_of_depthKey_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) (idx0 : V ≃ Fin (Fintype.card V)) :
    ∀ (k : ℕ) {w u : V}, T.treeRootHeight r w = k → T.treeRootHeight r u = k →
      greedyDepthKey hT r idx0 k w < greedyDepthKey hT r idx0 k u →
      ∃ u₀ w₀ : V, u₀ ≠ w₀ ∧ T.treeRootHeight r u₀ = T.treeRootHeight r w₀ ∧
        T.IsTreeAncestor r u₀ u ∧ T.IsTreeAncestor r w₀ w ∧
        (hT.rootedSubtreeFinset r u₀).card ≤ (hT.rootedSubtreeFinset r w₀).card := by
  intro k
  induction k with
  | zero =>
    intro w u hw0 hu0 hlt
    have hw_r : w = r := by
      by_contra hnr; have := hT.connected.treeRootHeight_pos_iff.mpr hnr; omega
    have hu_r : u = r := by
      by_contra hnr; have := hT.connected.treeRootHeight_pos_iff.mpr hnr; omega
    rw [hw_r, hu_r] at hlt
    exact (lt_irrefl _ hlt).elim
  | succ d ih =>
    intro w u hwk huk hlt
    let n := Fintype.card V
    let B := (n + 1) * (n + 1)
    have hwr : w ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hur : u ≠ r := hT.connected.treeRootHeight_pos_iff.mp (by omega)
    have hpw : T.IsTreeParent r (hT.treeParent r w) w := hT.isTreeParent_treeParent hwr
    have hpu : T.IsTreeParent r (hT.treeParent r u) u := hT.isTreeParent_treeParent hur
    have hpw_h : T.treeRootHeight r (hT.treeParent r w) = d := by
      have := hpw.2; rw [treeRootHeight_def] at hwk ⊢; omega
    have hpu_h : T.treeRootHeight r (hT.treeParent r u) = d := by
      have := hpu.2; rw [treeRootHeight_def] at huk ⊢; omega
    simp only [greedyDepthKey] at hlt
    by_cases hpar_eq : hT.treeParent r w = hT.treeParent r u
    · rw [hpar_eq] at hlt
      have hstep_lt : greedyStepKey hT r idx0 w < greedyStepKey hT r idx0 u := by omega
      have hwu_ne : u ≠ w := fun heq ↦ lt_irrefl _ (heq ▸ hstep_lt)
      unfold greedyStepKey at hstep_lt
      have hidx_u : (idx0 u).val < n + 1 := by have := (idx0 u).isLt; dsimp only [n]; omega
      have hidx_w : (idx0 w).val < n + 1 := by have := (idx0 w).isLt; dsimp only [n]; omega
      have hsub_le : n - (hT.rootedSubtreeFinset r w).card ≤
          n - (hT.rootedSubtreeFinset r u).card := by
        by_contra hgt
        have h1 : Fintype.card V - (hT.rootedSubtreeFinset r u).card + 1 ≤
            Fintype.card V - (hT.rootedSubtreeFinset r w).card := by dsimp only [n] at *; omega
        have hmul := Nat.mul_le_mul_right (Fintype.card V + 1) h1
        rw [add_mul, one_mul] at hmul
        dsimp only [n] at hidx_u hidx_w
        omega
      have hc_u : (hT.rootedSubtreeFinset r u).card ≤ n := Finset.card_le_univ _
      have hc_w : (hT.rootedSubtreeFinset r w).card ≤ n := Finset.card_le_univ _
      refine ⟨u, w, hwu_ne, huk.trans hwk.symm, T.isTreeAncestor_refl r u,
        T.isTreeAncestor_refl r w, by omega⟩
    · have hkey_ne : greedyDepthKey hT r idx0 d (hT.treeParent r w) ≠
          greedyDepthKey hT r idx0 d (hT.treeParent r u) := fun heq ↦ hpar_eq <| by
        have hm1 := (greedyDepthKey_props hT r idx0 d (hT.treeParent r w)).2
        have hm2 := (greedyDepthKey_props hT r idx0 d (hT.treeParent r u)).2
        rw [heq] at hm1
        exact idx0.injective (Fin.ext (hm1.symm.trans hm2))
      have hstep_u : greedyStepKey hT r idx0 u < B := by
        unfold greedyStepKey
        have hsub : n - (hT.rootedSubtreeFinset r u).card ≤ n := Nat.sub_le _ _
        have hidx : (idx0 u).val < n := (idx0 u).isLt
        have hmul := Nat.mul_le_mul_right (n + 1) hsub
        dsimp only [B, n] at hmul hidx ⊢; nlinarith
      have hpar_key_lt : greedyDepthKey hT r idx0 d (hT.treeParent r w) <
          greedyDepthKey hT r idx0 d (hT.treeParent r u) := by
        by_contra hnot
        have hge : greedyDepthKey hT r idx0 d (hT.treeParent r u) + 1 ≤
            greedyDepthKey hT r idx0 d (hT.treeParent r w) := by omega
        have hmul := Nat.mul_le_mul_right B hge
        rw [add_mul, one_mul] at hmul
        dsimp only [B, n] at hmul hstep_u hlt
        omega
      obtain ⟨u₀, w₀, hne₀, hh₀, hu₀_pu, hw₀_pw, hcard_le⟩ :=
        ih hpw_h hpu_h hpar_key_lt
      exact ⟨u₀, w₀, hne₀, hh₀,
        hT.isTreeAncestor_trans hu₀_pu (isTreeParent_imp_isTreeAncestor hpu),
        hT.isTreeAncestor_trans hw₀_pw (isTreeParent_imp_isTreeAncestor hpw), hcard_le⟩

private lemma exists_equiv_strictMono_of_injective_nat {V : Type*} [Fintype V]
    {f : V → ℕ} (hf : Function.Injective f) :
    ∃ e : Fin (Fintype.card V) ≃ V, StrictMono (fun i : Fin (Fintype.card V) ↦ f (e i)) := by
  classical
  let S : Finset ℕ := Finset.univ.image f
  have hS_card : S.card = Fintype.card V := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  let oIso : Fin (Fintype.card V) ≃o S := S.orderIsoOfFin hS_card
  let injEqv : V ≃ Set.range f := Equiv.ofInjective f hf
  have hS_mem : ∀ k : ℕ, k ∈ S ↔ k ∈ Set.range f := fun k ↦ by simp [S]
  let rangeEqv : S ≃ V := (Equiv.subtypeEquivRight hS_mem).trans injEqv.symm
  let e : Fin (Fintype.card V) ≃ V := oIso.toEquiv.trans rangeEqv
  refine ⟨e, fun i j hij ↦ ?_⟩
  have hkey_e : ∀ m : Fin (Fintype.card V), f (e m) = (oIso m).1 := fun m ↦ by
    dsimp only [e, rangeEqv, Equiv.trans_apply]
    exact congrArg Subtype.val (injEqv.apply_symm_apply ((Equiv.subtypeEquivRight hS_mem) (oIso m)))
  dsimp only
  rw [hkey_e i, hkey_e j]
  exact oIso.strictMono hij

/-- Every finite tree satisfying `IsRepairedGreedyCharacterized` at root `r` is a rooted greedy
tree (`T.IsGreedyTree r`). -/
theorem IsTree.isGreedyTree_of_isRepairedGreedyCharacterized {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {r : V}
    (hchar : T.IsRepairedGreedyCharacterized r) :
    T.IsGreedyTree r := by
  classical
  let n := Fintype.card V
  let B := (n + 1) * (n + 1)
  have hB_pos : 1 ≤ B := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  let idx0 : V ≃ Fin n := Fintype.equivFin V
  let fullKey : V → ℕ := fun v ↦
    T.treeRootHeight r v * B ^ (n + 1) + greedyDepthKey hT r idx0 (T.treeRootHeight r v) v
  have hd_lt_Bn : ∀ v : V, greedyDepthKey hT r idx0 (T.treeRootHeight r v) v < B ^ (n + 1) :=
    fun v ↦ by
      have h1 := (greedyDepthKey_props hT r idx0 (T.treeRootHeight r v) v).1
      have hh_lt : T.treeRootHeight r v + 1 ≤ n + 1 := by
        have := hT.connected.treeRootHeight_lt_card r v; dsimp only [n]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right hB_pos hh_lt)
  have hfull_inj : Function.Injective fullKey := fun u w heq ↦ by
    have hdu := hd_lt_Bn u
    have hdw := hd_lt_Bn w
    have hhuw : T.treeRootHeight r u = T.treeRootHeight r w := by
      by_contra hne_h
      rcases lt_or_gt_of_ne hne_h with hlt | hgt
      · have hmul := Nat.mul_le_mul_right (B ^ (n + 1)) (Nat.succ_le_of_lt hlt)
        dsimp only [fullKey] at heq; nlinarith
      · have hmul := Nat.mul_le_mul_right (B ^ (n + 1)) (Nat.succ_le_of_lt hgt)
        dsimp only [fullKey] at heq; nlinarith
    have hd_eq : greedyDepthKey hT r idx0 (T.treeRootHeight r u) u =
        greedyDepthKey hT r idx0 (T.treeRootHeight r u) w := by
      have heq' : T.treeRootHeight r u * B ^ (n + 1) +
          greedyDepthKey hT r idx0 (T.treeRootHeight r u) u =
          T.treeRootHeight r w * B ^ (n + 1) +
          greedyDepthKey hT r idx0 (T.treeRootHeight r w) w := heq
      rw [← hhuw] at heq'
      omega
    have hm1 := (greedyDepthKey_props hT r idx0 (T.treeRootHeight r u) u).2
    have hm2 := (greedyDepthKey_props hT r idx0 (T.treeRootHeight r u) w).2
    rw [hd_eq] at hm1
    exact idx0.injective (Fin.ext (hm1.symm.trans hm2))
  have hlt_of_height_lt : ∀ {u w : V}, T.treeRootHeight r u < T.treeRootHeight r w →
      fullKey u < fullKey w := fun {u w} hlt ↦ by
    have hdu := hd_lt_Bn u
    have hmul := Nat.mul_le_mul_right (B ^ (n + 1)) (Nat.succ_le_of_lt hlt)
    dsimp only [fullKey]
    nlinarith
  obtain ⟨e, hkey_strict⟩ := exists_equiv_strictMono_of_injective_nat hfull_inj
  have hkey_iff_le : ∀ x y : V, e.symm x ≤ e.symm y ↔ fullKey x ≤ fullKey y := fun x y ↦ by
    have hx : fullKey (e (e.symm x)) = fullKey x := by rw [e.apply_symm_apply]
    have hy : fullKey (e (e.symm y)) = fullKey y := by rw [e.apply_symm_apply]
    rw [← hx, ← hy]
    exact ⟨fun h ↦ hkey_strict.monotone h, fun h ↦ hkey_strict.le_iff_le.mp h⟩
  have hkey_iff_lt : ∀ x y : V, e.symm x < e.symm y ↔ fullKey x < fullKey y := fun x y ↦ by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hkey_iff_le, hkey_iff_le]
  have he0_all : ∀ h0 : 0 < Fintype.card V, e ⟨0, h0⟩ = r := fun h0 ↦ by
    by_contra hne_r
    have hr_pos := hT.connected.treeRootHeight_pos_iff.mpr hne_r
    have hidx_lt : e.symm r < ⟨0, h0⟩ := by
      simpa using (hkey_iff_lt r (e ⟨0, h0⟩)).mpr
        (hlt_of_height_lt (u := r) (w := e ⟨0, h0⟩) (by rw [treeRootHeight_self]; exact hr_pos))
    exact Nat.not_lt_zero _ (Fin.lt_def.mp hidx_lt)
  refine ⟨e, hT, he0_all, fun i hi ↦ ?_, fun i j hi hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have her : e i ≠ r := fun heq ↦
      Nat.ne_of_gt hi (congrArg Fin.val
        (e.injective (heq.trans (he0_all (Nat.zero_lt_of_lt i.isLt)).symm)))
    have hp := hT.isTreeParent_treeParent her
    have hh_lt : T.treeRootHeight r (hT.treeParent r (e i)) < T.treeRootHeight r (e i) := by
      have := hp.2; rw [treeRootHeight_def, treeRootHeight_def]; omega
    have hlt_i := (hkey_iff_lt (hT.treeParent r (e i)) (e i)).mpr (hlt_of_height_lt hh_lt)
    rwa [e.symm_apply_apply] at hlt_i
  · have h0 : 0 < Fintype.card V := Nat.zero_lt_of_lt i.isLt
    have he0 : e ⟨0, h0⟩ = r := he0_all h0
    have her_i : e i ≠ r := fun heq ↦
      Nat.ne_of_gt hi (congrArg Fin.val (e.injective (heq.trans he0.symm)))
    have hj_pos : 0 < j.val := lt_of_lt_of_le hi (Fin.le_def.mp hij)
    have her_j : e j ≠ r := fun heq ↦
      Nat.ne_of_gt hj_pos (congrArg Fin.val (e.injective (heq.trans he0.symm)))
    have hpi := hT.isTreeParent_treeParent her_i
    have hpj := hT.isTreeParent_treeParent her_j
    have hkey_le : fullKey (e i) ≤ fullKey (e j) := hkey_strict.monotone hij
    have hhi_le_hj : T.treeRootHeight r (e i) ≤ T.treeRootHeight r (e j) := by
      by_contra hgt
      exact not_lt_of_ge hkey_le (hlt_of_height_lt (not_le.mp hgt))
    rw [hkey_iff_le]
    rcases lt_or_eq_of_le hhi_le_hj with hlt_h | heq_h
    · have hpar_h_lt : T.treeRootHeight r (hT.treeParent r (e i)) <
          T.treeRootHeight r (hT.treeParent r (e j)) := by
        have := hpi.2; have := hpj.2
        rw [treeRootHeight_def, treeRootHeight_def]
        rw [treeRootHeight_def, treeRootHeight_def] at hlt_h
        omega
      exact le_of_lt (hlt_of_height_lt hpar_h_lt)
    · let d := T.treeRootHeight r (hT.treeParent r (e i))
      have hhi_d : T.treeRootHeight r (e i) = d + 1 := by
        have := hpi.2; dsimp only [d]; rw [treeRootHeight_def, treeRootHeight_def]; omega
      have hhj_d : T.treeRootHeight r (e j) = d + 1 := heq_h.symm.trans hhi_d
      have hpj_d : T.treeRootHeight r (hT.treeParent r (e j)) = d := by
        have := hpj.2; rw [treeRootHeight_def] at hhj_d ⊢; omega
      have hdk_le : greedyDepthKey hT r idx0 (d + 1) (e i) ≤
          greedyDepthKey hT r idx0 (d + 1) (e j) := by
        have hkey_le' : T.treeRootHeight r (e i) * B ^ (n + 1) +
            greedyDepthKey hT r idx0 (T.treeRootHeight r (e i)) (e i) ≤
            T.treeRootHeight r (e j) * B ^ (n + 1) +
            greedyDepthKey hT r idx0 (T.treeRootHeight r (e j)) (e j) := hkey_le
        rw [hhi_d, hhj_d] at hkey_le'
        omega
      simp only [greedyDepthKey] at hdk_le
      have hstep_j : greedyStepKey hT r idx0 (e j) < B := by
        unfold greedyStepKey
        have hsub : n - (hT.rootedSubtreeFinset r (e j)).card ≤ n := Nat.sub_le _ _
        have hidx : (idx0 (e j)).val < n := (idx0 (e j)).isLt
        have hmul := Nat.mul_le_mul_right (n + 1) hsub
        dsimp only [B, n] at hmul hidx ⊢; nlinarith
      have hpar_dk_le : greedyDepthKey hT r idx0 d (hT.treeParent r (e i)) ≤
          greedyDepthKey hT r idx0 d (hT.treeParent r (e j)) := by
        by_contra hgt
        have h1 : greedyDepthKey hT r idx0 d (hT.treeParent r (e j)) + 1 ≤
            greedyDepthKey hT r idx0 d (hT.treeParent r (e i)) := by omega
        have hmul := Nat.mul_le_mul_right B h1
        rw [add_mul, one_mul] at hmul
        dsimp only [B, n] at hmul hstep_j hdk_le
        omega
      dsimp only [fullKey]
      have hpi_d : T.treeRootHeight r (hT.treeParent r (e i)) = d := rfl
      rw [hpi_d, hpj_d]
      omega
  · dsimp only
    rcases eq_or_lt_of_le hij with rfl | hlt_ij
    · exact le_rfl
    · by_cases hei_r : e i = r
      · rw [hei_r]
        exact hchar.1 (e j)
      · have hkey_lt : fullKey (e i) < fullKey (e j) := hkey_strict hlt_ij
        have hhi_le_hj : T.treeRootHeight r (e i) ≤ T.treeRootHeight r (e j) := by
          by_contra hgt
          exact not_lt_of_ge (le_of_lt hkey_lt) (hlt_of_height_lt (not_le.mp hgt))
        rcases lt_or_eq_of_le hhi_le_hj with hlt_h | heq_h
        · exact hchar.2.2.1 (e j) (e i) hlt_h
        · have hdk_lt : greedyDepthKey hT r idx0 (T.treeRootHeight r (e i)) (e i) <
              greedyDepthKey hT r idx0 (T.treeRootHeight r (e i)) (e j) := by
            dsimp only [fullKey] at hkey_lt
            rw [← heq_h] at hkey_lt
            omega
          obtain ⟨u₀, w₀, hne₀, hh₀, hu₀_ej, hw₀_ei, hcard_le⟩ :=
            exists_divergent_ancestors_of_depthKey_lt hT r idx0 _ rfl heq_h.symm hdk_lt
          by_contra hdeg_gt
          have hbeats : T.SubtreeBeats r u₀ w₀ :=
            ⟨e j, e i, hu₀_ej, hw₀_ei, heq_h.symm, not_le.mp hdeg_gt⟩
          have hcard_lt := hT.card_rootedSubtreeFinset_lt_of_subtreeBeats hchar hne₀ hh₀ hbeats
          omega

/-- **Exact Characterization of Rooted Greedy Trees**: `(T, r)` is a rooted greedy tree if and
only if `T` is a tree satisfying the four local and subtree dominance conditions of
`IsRepairedGreedyCharacterized`. -/
theorem isGreedyTree_iff_isRepairedGreedyCharacterized {V : Type*} [Fintype V]
    {T : SimpleGraph V} {r : V} :
    T.IsGreedyTree r ↔ T.IsTree ∧ T.IsRepairedGreedyCharacterized r :=
  ⟨fun h ↦ ⟨h.isTree, h.isRepairedGreedyCharacterized⟩,
   fun ⟨hT, hchar⟩ ↦ hT.isGreedyTree_of_isRepairedGreedyCharacterized hchar⟩

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: `starGraph (0 : Fin 4)` satisfies
`IsRepairedGreedyCharacterized 0`. -/
theorem isRepairedGreedyCharacterized_starGraph_fin4 :
    (starGraph (0 : Fin 4)).IsRepairedGreedyCharacterized 0 :=
  isGreedyTree_starGraph_fin4.isRepairedGreedyCharacterized

end ConverseCharacterization

end SimpleGraph
