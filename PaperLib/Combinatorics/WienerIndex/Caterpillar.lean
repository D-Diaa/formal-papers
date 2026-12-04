module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.Caterpillar.Parameterized
public import PaperLib.Combinatorics.WienerIndex.BranchSwap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Caterpillars Maximize the Wiener Index Among Trees with Fixed Degree Sequence

This file proves that every finite tree maximizing the Wiener index within its degree-sequence class
is a caterpillar (`SimpleGraph.IsCaterpillar`), derives the exact closed-form Wiener index of a
parameterized caterpillar `caterpillarGraph p`, establishes the global `pathGraph n` upper bound
`(Fintype.card V - 1)^2 ≤ W(T) ≤ W(P_n)` for all finite trees, and computes the minimal `10`-vertex
counterexample (`123 < 124`) showing that the greedy caterpillar need not maximize `wienerIndex`
when there are `4` or more internal vertices.

## Main declarations

- `SimpleGraph.IsTree.exists_degree_eq_wienerIndex_gt_of_not_isCaterpillar`: if a finite tree `T` is
  not a caterpillar (`¬ T.IsCaterpillar`), a single degree-preserving `tailSwapGraph` surgery at a
  branched claw strictly increases the Wiener index (`T.wienerIndex + 2 ≤ T'.wienerIndex`).
- `SimpleGraph.IsTree.isCaterpillar_of_wienerIndex_maximal`: every tree maximizing `wienerIndex`
  among trees on `V` with `T.degreeMultiset` satisfies `T.IsCaterpillar`.
- `SimpleGraph.caterpillarPrefixSize`, `SimpleGraph.caterpillarPrefixSize_def`,
  `SimpleGraph.card_edgeSide_caterpillarGraph_spine`: cumulative component size
  `∑_{i ≤ j} (p i + 1)` across the `j`-th spine bridge of `caterpillarGraph p`.
- `SimpleGraph.wienerIndex_caterpillarGraph`: exact closed-form Wiener index of
  `caterpillarGraph p` (`1 ≤ r`).
- `SimpleGraph.caterpillarGraphZeroIsoPathGraph`: isomorphism
  `caterpillarGraph (fun _ : Fin n ↦ 0) ≃g pathGraph n`.
- `SimpleGraph.six_mul_wienerIndex_pathGraph`:
  `6 * (pathGraph n).wienerIndex = n * (n - 1) * (n + 1)`.
- `SimpleGraph.Connected.two_mul_distSum_le`: in any connected graph `G` on `V`,
  `2 * G.distSum u ≤ Fintype.card V * (Fintype.card V - 1)`.
- `SimpleGraph.IsTree.wienerIndex_le_wienerIndex_pathGraph`: Entringer–Jackson–Snyder upper bound
  `T.wienerIndex ≤ (pathGraph (Fintype.card V)).wienerIndex` for every finite tree `T`.
- `SimpleGraph.wienerIndex_caterpillar_counterexample_fin10`: on `10` vertices with non-leaf degree
  sequence `[4, 3, 3, 2]`, `caterpillarGraph ![3, 1, 0, 2]` (the greedy caterpillar) has Wiener
  index `123`, whereas `caterpillarGraph ![2, 1, 0, 3]` has the same degree multiset and Wiener
  index `124`.
-/

@[expose] public section

namespace SimpleGraph

section ClawSplicing

open scoped Classical in
/-- **Claw-Splicing Strictly Increases the Wiener Index**: if a finite tree `T` is not a
caterpillar (`¬ T.IsCaterpillar`), there exists a tree `T'` on `V` obtained by a single
`tailSwapGraph` move with `∀ u, T'.degree u = T.degree u`
and `T.wienerIndex + 2 ≤ T'.wienerIndex`. -/
theorem IsTree.exists_degree_eq_wienerIndex_gt_of_not_isCaterpillar {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hnot : ¬ T.IsCaterpillar) :
    ∃ T' : SimpleGraph V, T'.IsTree ∧
      (∀ u : V, T'.degree u = T.degree u) ∧
      T'.degreeMultiset = T.degreeMultiset ∧
      T'.nonLeafDegreeSeq = T.nonLeafDegreeSeq ∧
      T.wienerIndex + 2 ≤ T'.wienerIndex := by
  classical
  have hnot_cf : ¬ T.IsCaterpillarForest := fun hcf ↦ hnot ((isCaterpillar_iff T).mpr ⟨hT, hcf⟩)
  rw [isCaterpillarForest_iff] at hnot_cf
  push Not at hnot_cf
  obtain ⟨v, u₁, u₂, u₃, hv1, hv2, hv3, hn1, hn2, hn3, h12, h13, h23⟩ := hnot_cf hT.isAcyclic
  -- Choose `(c, b, a)` as a permutation of `(u₁, u₂, u₃)` minimizing `(T.edgeSide c v).card`.
  have hperm : ∃ c b a : V, T.Adj v c ∧ T.Adj v b ∧ T.Adj v a ∧
      (T.neighborSet c).Nontrivial ∧ c ≠ b ∧ c ≠ a ∧ b ≠ a ∧
      (T.edgeSide c v).card ≤ (T.edgeSide b v).card ∧
      (T.edgeSide c v).card ≤ (T.edgeSide a v).card := by
    by_cases h1_le_2 : (T.edgeSide u₁ v).card ≤ (T.edgeSide u₂ v).card
    · by_cases h1_le_3 : (T.edgeSide u₁ v).card ≤ (T.edgeSide u₃ v).card
      · exact ⟨u₁, u₂, u₃, hv1, hv2, hv3, hn1, h12, h13, h23, h1_le_2, h1_le_3⟩
      · exact ⟨u₃, u₁, u₂, hv3, hv1, hv2, hn3, h13.symm, h23.symm, h12,
          le_of_lt (not_le.mp h1_le_3), (le_of_lt (not_le.mp h1_le_3)).trans h1_le_2⟩
    · by_cases h2_le_3 : (T.edgeSide u₂ v).card ≤ (T.edgeSide u₃ v).card
      · exact ⟨u₂, u₁, u₃, hv2, hv1, hv3, hn2, h12.symm, h23, h13,
          le_of_lt (not_le.mp h1_le_2), h2_le_3⟩
      · exact ⟨u₃, u₂, u₁, hv3, hv2, hv1, hn3, h23.symm, h13.symm, h12.symm,
          le_of_lt (not_le.mp h2_le_3), (le_of_lt (not_le.mp h2_le_3)).trans
            (le_of_lt (not_le.mp h1_le_2))⟩
  obtain ⟨c, b, a, hvc, hvb, hva, hnc, hcb, hca, hba, hcb_le, hca_le⟩ := hperm
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := hnc
  obtain ⟨z, hcz, hzv⟩ : ∃ z : V, T.Adj c z ∧ z ≠ v := by
    by_cases h1v : w₁ = v
    · exact ⟨w₂, hw₂, fun h2v ↦ hw12 (h1v.trans h2v.symm)⟩
    · exact ⟨w₁, hw₁, h1v⟩
  have hz_sub : T.edgeSide z c ⊆ T.edgeSide c v \ {c} :=
    hT.edgeSide_sub_subset_of_adj_ne hvc.symm hcz hzv
  have hz_in_cv : z ∈ T.edgeSide c v \ {c} := hz_sub (T.self_mem_edgeSide z c)
  have hzc_ne : z ≠ c := (Finset.mem_sdiff.mp hz_in_cv).2 ∘ Finset.mem_singleton.mpr
  have hv_not_cv : v ∉ T.edgeSide c v :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hvc.symm).notMem_edgeSide
  have hzb_disj : Disjoint (T.edgeSide c v) (T.edgeSide b v) :=
    hT.disjoint_edgeSide_of_adj_ne hvc hvb hcb
  have hzv_ne : z ≠ v := hzv
  have hzb_ne : z ≠ b := fun heq ↦
    Finset.disjoint_left.mp hzb_disj (Finset.mem_sdiff.mp hz_in_cv).1
      (heq ▸ T.self_mem_edgeSide b v)
  have hcv_ne : c ≠ v := T.ne_of_adj hvc.symm
  have hvb_ne : v ≠ b := T.ne_of_adj hvb
  let p : Fin 4 → V := ![z, c, v, b]
  have hp : T.IsIndexedTreePath (L := 3) p := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> tauto
    · fin_cases i
      · exact hcz.symm
      · exact hvc.symm
      · exact hvb
  let T' := T.tailSwapGraph (p 1) (p 0) (p ⟨1 + 1, by omega⟩) (p ⟨1 + 2, by omega⟩)
  have hT' : T'.IsTree := hT.isTree_tailSwapGraph (L := 1) le_rfl hp
  have hdeg' : ∀ u : V, T'.degree u = T.degree u := fun u ↦ by
    convert hT.degree_tailSwapGraph (L := 1) le_rfl hp u
  have hdm' : T'.degreeMultiset = T.degreeMultiset :=
    (degreeMultiset_eq_of_equiv_degree (Equiv.refl V) hdeg').symm
  have hnl' : T'.nonLeafDegreeSeq = T.nonLeafDegreeSeq :=
    (nonLeafDegreeSeq_eq_of_equiv_degree (Equiv.refl V) hdeg').symm
  have hdiff := hT.wienerIndex_tailSwapGraph_sub (L := 1) le_rfl hp
  rw [Fin.sum_univ_two] at hdiff
  simp only [Fin.val_zero, Fin.val_one] at hdiff
  have hs0 : T.pathSlice p 0 = T.edgeSide z c :=
    pathSlice_zero_eq_edgeSide (L := 3) (by decide)
  have hs3 : T.pathSlice p (Fin.last (1 + 2)) = T.edgeSide b v :=
    pathSlice_last_eq_edgeSide (L := 3) (by decide)
  have hz_lt_cv : (T.edgeSide z c).card + 1 ≤ (T.edgeSide c v).card := by
    have hcard_le := Finset.card_le_card hz_sub
    have hc_mem : c ∈ T.edgeSide c v := T.self_mem_edgeSide c v
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hc_mem),
      Finset.card_singleton] at hcard_le
    have hc_pos : 1 ≤ (T.edgeSide z c).card :=
      Finset.card_pos.mpr ⟨z, T.self_mem_edgeSide z c⟩
    omega
  have hs01 : T.edgeSide c v = T.pathSlice p 0 ∪ T.pathSlice p 1 := by
    have hbi := hT.edgeSide_castSucc_eq_biUnion_pathSlice hp (1 : Fin 3)
    have hset : Finset.univ.filter (fun r : Fin 4 ↦ r ≤ (1 : Fin 3).castSucc) = {0, 1} := by
      ext r; fin_cases r <;> decide
    change T.edgeSide (p (1 : Fin 3).castSucc) (p (1 : Fin 3).succ) = _ at hbi
    rw [hset, Finset.biUnion_insert, Finset.singleton_biUnion] at hbi
    exact hbi
  have hdisj01 : Disjoint (T.pathSlice p 0) (T.pathSlice p 1) :=
    hT.disjoint_pathSlice hp (by decide)
  have hc01 : (T.edgeSide c v).card = (T.pathSlice p 0).card + (T.pathSlice p 1).card := by
    rw [hs01, Finset.card_union_of_disjoint hdisj01]
  have hz_pos : 1 ≤ (T.edgeSide z c).card := Finset.card_pos.mpr ⟨z, T.self_mem_edgeSide z c⟩
  have hs2_sub : insert v (T.edgeSide a v) ⊆ T.pathSlice p 2 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hua
    · exact T.self_mem_pathSlice p 2
    · rw [T.mem_pathSlice_iff]
      refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · exact (Finset.mem_sdiff.mp (hT.edgeSide_sub_subset_of_adj_ne hvc hva hca.symm hua)).1
      · exact (Finset.mem_sdiff.mp (hT.edgeSide_sub_subset_of_adj_ne hvb hva hba.symm hua)).1
  have hv_not_av : v ∉ T.edgeSide a v :=
    (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hva.symm).notMem_edgeSide
  have hs2_ge : 1 + (T.edgeSide a v).card ≤ (T.pathSlice p 2).card := by
    have hle := Finset.card_le_card hs2_sub
    rw [Finset.card_insert_of_notMem hv_not_av, add_comm] at hle
    exact hle
  rw [hs0, hs3] at hdiff
  rw [hs0] at hc01
  have hf1 : 1 ≤ ((T.edgeSide b v).card : ℤ) - (T.edgeSide z c).card := by omega
  have hf2 : 2 ≤ (2 * (0 : ℤ) - 1) * (T.pathSlice p ⟨0 + 1, by omega⟩).card +
      (2 * (1 : ℤ) - 1) * (T.pathSlice p ⟨1 + 1, by omega⟩).card := by
    have h1_eq : (⟨0 + 1, by omega⟩ : Fin 4) = 1 := rfl
    have h2_eq : (⟨1 + 1, by omega⟩ : Fin 4) = 2 := rfl
    rw [h1_eq, h2_eq]
    omega
  have hprod : 2 ≤ (((T.edgeSide b v).card : ℤ) - (T.edgeSide z c).card) *
      ((2 * (0 : ℤ) - 1) * (T.pathSlice p ⟨0 + 1, by omega⟩).card +
        (2 * (1 : ℤ) - 1) * (T.pathSlice p ⟨1 + 1, by omega⟩).card) := by nlinarith
  have hge2 : 2 ≤ ((T'.wienerIndex : ℤ) - T.wienerIndex) := by
    change 2 ≤ (((T.tailSwapGraph (p 1) (p 0) (p ⟨1 + 1, by omega⟩)
      (p ⟨1 + 2, by omega⟩)).wienerIndex : ℤ) - T.wienerIndex)
    rw [hdiff]
    exact hprod
  refine ⟨T', hT', ?_, hdm', hnl', by omega⟩
  intro u
  convert hdeg' u

/-- **Wiener-Maximizing Trees Are Caterpillars**: every finite tree `T` that maximizes
`wienerIndex` among trees on `V` with `T.degreeMultiset` is a caterpillar (`T.IsCaterpillar`). -/
theorem IsTree.isCaterpillar_of_wienerIndex_maximal {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree)
    (hmax : ∀ T' : SimpleGraph V, T'.IsTree → T'.degreeMultiset = T.degreeMultiset →
      T'.wienerIndex ≤ T.wienerIndex) :
    T.IsCaterpillar := by
  classical
  by_contra hnot
  obtain ⟨T', hT', _, hdm', _, hgt⟩ :=
    hT.exists_degree_eq_wienerIndex_gt_of_not_isCaterpillar hnot
  have hle := hmax T' hT' hdm'
  omega

end ClawSplicing

section ParameterizedCaterpillarWiener

/-- Prefix component size `∑_{i ≤ j} (p i + 1)` across the `j`-th spine edge of
`caterpillarGraph p`. -/
def caterpillarPrefixSize {r : ℕ} (p : Fin r → ℕ) (j : Fin (r - 1)) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), (p i + 1)

/-- Definitional expansion of `caterpillarPrefixSize`. -/
theorem caterpillarPrefixSize_def {r : ℕ} (p : Fin r → ℕ) (j : Fin (r - 1)) :
    caterpillarPrefixSize p j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val), (p i + 1) := by rfl

/-- The `u`-side component of `caterpillarGraph p` across its `j`-th spine edge has cardinality
`caterpillarPrefixSize p j`. -/
theorem card_edgeSide_caterpillarGraph_spine {r : ℕ} (p : Fin r → ℕ) (j : Fin (r - 1)) :
    let u : Fin r ⊕ (Σ i : Fin r, Fin (p i)) := .inl ⟨j.val, by have := j.isLt; omega⟩
    let v : Fin r ⊕ (Σ i : Fin r, Fin (p i)) := .inl ⟨j.val + 1, by have := j.isLt; omega⟩
    ((caterpillarGraph p).edgeSide u v).card = caterpillarPrefixSize p j := by
  classical
  have hj_lt : j.val < r - 1 := j.isLt
  let G := caterpillarGraph p
  have hT : G.IsTree := isTree_caterpillarGraph p (by omega)
  let u : Fin r ⊕ (Σ i : Fin r, Fin (p i)) := .inl ⟨j.val, by omega⟩
  let v : Fin r ⊕ (Σ i : Fin r, Fin (p i)) := .inl ⟨j.val + 1, by omega⟩
  have hadj_uv : G.Adj u v := by
    simp [G, u, v, pathGraph_adj]
  let Lset : Finset (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    Finset.univ.filter (fun x ↦ match x with
      | .inl i => i.val ≤ j.val
      | .inr s => s.1.val ≤ j.val)
  let Rset : Finset (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    Finset.univ.filter (fun x ↦ match x with
      | .inl i => j.val < i.val
      | .inr s => j.val < s.1.val)
  -- Every vertex in `Lset` reaches `u` within `Lset` (hence without crossing `s(u, v)`),
  -- so `Lset = G.edgeSide u v`!
  have hL_sub : Lset ⊆ G.edgeSide u v := by
    have hspine_mem : ∀ (m : ℕ) (i : Fin r), i.val ≤ j.val → j.val - i.val ≤ m →
        (.inl i : Fin r ⊕ _) ∈ G.edgeSide u v := by
      intro m
      induction m with
      | zero =>
        intro i hi hm
        have heq : i = ⟨j.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact G.self_mem_edgeSide u v
      | succ m ih =>
        intro i hi hm
        by_cases heq : i.val = j.val
        · have hi_eq : i = ⟨j.val, by omega⟩ := Fin.ext heq
          rw [hi_eq]; exact G.self_mem_edgeSide u v
        · let i' : Fin r := ⟨i.val + 1, by omega⟩
          have hadj_ii' : G.Adj (.inl i') (.inl i) := by
            simp [G, i', pathGraph_adj]
          have hne_e : s((.inl i' : Fin r ⊕ _), (.inl i : Fin r ⊕ _)) ≠ s(u, v) := by
            intro hs
            rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hv := congrArg Fin.val (Sum.inl.inj h2); dsimp [v] at hv; omega
            · have hv := congrArg Fin.val (Sum.inl.inj h1); dsimp [i', v] at hv; omega
          have hi'_in := ih i' (by dsimp [i']; omega) (by dsimp [i']; omega)
          exact (hadj_ii'.mem_edgeSide_iff (u := u) (v := v) hne_e).mp hi'_in
    intro x hx
    simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases x with
    | inl i => exact hspine_mem (j.val - i.val) i hx le_rfl
    | inr s =>
      have hinl := hspine_mem (j.val - s.1.val) s.1 hx le_rfl
      have hadj_s : G.Adj (.inl s.1) (.inr s) := rfl
      have hne_s : s((.inl s.1 : Fin r ⊕ _), (.inr s : Fin r ⊕ _)) ≠ s(u, v) := by
        intro hs
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact nomatch h2
        · exact nomatch h2
      exact (hadj_s.mem_edgeSide_iff (u := u) (v := v) hne_s).mp hinl
  have hR_sub : Rset ⊆ G.edgeSide v u := by
    have hspine_mem : ∀ (m : ℕ) (i : Fin r), j.val < i.val → i.val - (j.val + 1) ≤ m →
        (.inl i : Fin r ⊕ _) ∈ G.edgeSide v u := by
      intro m
      induction m with
      | zero =>
        intro i hi hm
        have heq : i = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]; exact G.self_mem_edgeSide v u
      | succ m ih =>
        intro i hi hm
        by_cases heq : i.val = j.val + 1
        · have hi_eq : i = ⟨j.val + 1, by omega⟩ := Fin.ext heq
          rw [hi_eq]; exact G.self_mem_edgeSide v u
        · let i' : Fin r := ⟨i.val - 1, by omega⟩
          have hadj_ii' : G.Adj (.inl i') (.inl i) := by
            simp [G, i', pathGraph_adj]; omega
          have hne_e : s((.inl i' : Fin r ⊕ _), (.inl i : Fin r ⊕ _)) ≠ s(v, u) := by
            intro hs
            rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
            · have hv := congrArg Fin.val (Sum.inl.inj h2); dsimp [u] at hv; omega
            · have hv := congrArg Fin.val (Sum.inl.inj h1); dsimp [i', u] at hv; omega
          have hi'_in := ih i' (by dsimp [i']; omega) (by dsimp [i']; omega)
          exact (hadj_ii'.mem_edgeSide_iff (u := v) (v := u) hne_e).mp hi'_in
    intro x hx
    simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases x with
    | inl i => exact hspine_mem (i.val - (j.val + 1)) i hx le_rfl
    | inr s =>
      have hinl := hspine_mem (s.1.val - (j.val + 1)) s.1 hx le_rfl
      have hadj_s : G.Adj (.inl s.1) (.inr s) := rfl
      have hne_s : s((.inl s.1 : Fin r ⊕ _), (.inr s : Fin r ⊕ _)) ≠ s(v, u) := by
        intro hs
        rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, h2⟩
        · exact nomatch h2
        · exact nomatch h2
      exact (hadj_s.mem_edgeSide_iff (u := v) (v := u) hne_s).mp hinl
  have hL_eq : G.edgeSide u v = Lset := by
    refine Finset.Subset.antisymm (fun x hx ↦ ?_) hL_sub
    have hx_not_vu : x ∉ G.edgeSide v u :=
      Finset.disjoint_left.mp (hT.disjoint_edgeSide hadj_uv) hx
    have hx_not_R : x ∉ Rset := fun hxR ↦ hx_not_vu (hR_sub hxR)
    simp only [Lset, Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hx_not_R ⊢
    cases x <;> omega
  change (G.edgeSide u v).card = caterpillarPrefixSize p j
  rw [hL_eq]
  -- Count `Lset`: for each `i ≤ j`, `1` spine vertex + `p i` pendant vertices!
  let I := Finset.univ.filter (fun i : Fin r ↦ i.val ≤ j.val)
  let pendEmb : ∀ i : Fin r, Fin (p i) ↪ (Fin r ⊕ (Σ a : Fin r, Fin (p a))) := fun i ↦
    ⟨fun k ↦ .inr ⟨i, k⟩,
      fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (Sum.inr.inj h)).2⟩
  have hbij : Lset = I.biUnion (fun i ↦ insert (.inl i) (Finset.univ.map (pendEmb i))) := by
    ext x
    simp only [Lset, I, pendEmb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_map]
    cases x with
    | inl i =>
      constructor
      · intro hi; exact ⟨i, hi, Or.inl rfl⟩
      · rintro ⟨a, ha, hmem⟩
        rcases hmem with heq | ⟨k, heq⟩
        · exact Sum.inl.inj heq ▸ ha
        · exact nomatch heq
    | inr s =>
      rcases s with ⟨i, k⟩
      constructor
      · intro hi; exact ⟨i, hi, Or.inr ⟨k, rfl⟩⟩
      · rintro ⟨i', hi', hmem⟩
        rcases hmem with heq | ⟨k', heq⟩
        · exact nomatch heq
        · have his : i' = i := (Sigma.ext_iff.mp (Sum.inr.inj heq)).1
          dsimp
          rwa [← his]
  have hdisj_I : (I : Set (Fin r)).PairwiseDisjoint
      (fun i ↦ insert (.inl i) (Finset.univ.map (pendEmb i))) :=
    fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [pendEmb, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
      rcases hx₁ with rfl | ⟨k₁, rfl⟩ <;> rcases hx₂ with h2 | ⟨k₂, h2⟩
      · exact hne (Sum.inl.inj h2)
      · exact nomatch h2
      · exact nomatch h2
      · exact hne (Sigma.ext_iff.mp (Sum.inr.inj h2)).1.symm
  rw [hbij, Finset.card_biUnion hdisj_I, caterpillarPrefixSize]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnot_mem : (.inl i : Fin r ⊕ (Σ a : Fin r, Fin (p a))) ∉
      Finset.univ.map (pendEmb i) := by
    simp [pendEmb]
  rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_map, Finset.card_fin, add_comm]

/-- **Exact Closed-Form Wiener Index of a Parameterized Caterpillar** (`1 ≤ r`):
`W(caterpillarGraph p) = (∑ p_i)(n - 1) + ∑_{j < r - 1} S_j (n - S_j)`, where
`n = r + ∑ p_i` and `S_j = ∑_{i ≤ j} (p_i + 1)`. -/
theorem wienerIndex_caterpillarGraph {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ) :
    (caterpillarGraph p).wienerIndex =
      (∑ i : Fin r, p i) * (r + (∑ i : Fin r, p i) - 1) +
        ∑ j : Fin (r - 1),
          caterpillarPrefixSize p j * (r + (∑ i : Fin r, p i) - caterpillarPrefixSize p j) := by
  classical
  let G := caterpillarGraph p
  have hT : G.IsTree := isTree_caterpillarGraph p hr
  have hn_card : Fintype.card (Fin r ⊕ (Σ i : Fin r, Fin (p i))) = r + ∑ i : Fin r, p i :=
    card_caterpillarGraph_vertex p
  let leafEmb : (Σ i : Fin r, Fin (p i)) ↪ Sym2 (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    ⟨fun x ↦ s(.inl x.1, .inr x), fun x₁ x₂ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Sum.inr.inj h2
      · exact nomatch h1⟩
  let spineEmb : Fin (r - 1) ↪ Sym2 (Fin r ⊕ (Σ i : Fin r, Fin (p i))) :=
    ⟨fun j ↦ s(.inl ⟨j.val, by have := j.isLt; omega⟩,
        .inl ⟨j.val + 1, by have := j.isLt; omega⟩),
      fun j₁ j₂ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext (Fin.mk.inj_iff.mp (Sum.inl.inj h1))
        · have v1 := congrArg Fin.val (Sum.inl.inj h1)
          have v2 := congrArg Fin.val (Sum.inl.inj h2)
          dsimp at v1 v2; omega⟩
  let leafEdges := Finset.univ.map leafEmb
  let spineEdges := Finset.univ.map spineEmb
  have hleaf_sub : leafEdges ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he
    rw [mem_edgeFinset]; exact rfl
  have hspine_sub : spineEdges ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
    rw [mem_edgeFinset]
    change (pathGraph r).Adj ⟨j.val, _⟩ ⟨j.val + 1, _⟩
    simp [pathGraph_adj]
  have hdisj_ls : Disjoint leafEdges spineEdges :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp he1
      obtain ⟨j, _, heq⟩ := Finset.mem_map.mp he2
      rcases Sym2.eq_iff.mp heq.symm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact nomatch h2
  have hedges_eq : G.edgeFinset = leafEdges ∪ spineEdges := by
    refine (Finset.eq_of_subset_of_card_le (Finset.union_subset hleaf_sub hspine_sub) ?_).symm
    rw [Finset.card_union_of_disjoint hdisj_ls, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_sigma, Finset.card_fin]
    have hc_e : G.edgeFinset.card = (r - 1) + ∑ i : Fin r, p i :=
      card_edgeFinset_caterpillarGraph p hr
    simp only [Fintype.card_fin] at *
    omega
  rw [hT.wienerIndex_eq_sum_edgeFinset, hedges_eq, Finset.sum_union hdisj_ls,
    Finset.sum_map, Finset.sum_map]
  congr 1
  · have hleaf_val : ∀ x : Σ i : Fin r, Fin (p i),
        G.edgeCutProd (leafEmb x) = r + (∑ i : Fin r, p i) - 1 := fun x ↦ by
      change G.edgeCutProd s(.inl x.1, .inr x) = _
      rw [G.edgeCutProd_mk]
      have hadj : G.Adj (.inr x) (.inl x.1) := rfl
      have hdeg1 : G.degree (.inr x) = 1 := degree_caterpillarGraph_inr p x.1 x.2
      have hc1 : (G.edgeSide (.inr x) (.inl x.1)).card = 1 :=
        (hT.card_edgeSide_eq_one_iff_degree_eq_one hadj).mpr hdeg1
      have hsum := hT.card_edgeSide_add_card_edgeSide hadj
      rw [hn_card, hc1] at hsum
      have hc2 : (G.edgeSide (.inl x.1) (.inr x)).card = r + (∑ i : Fin r, p i) - 1 := by omega
      rw [hc2, hc1, mul_one]
    rw [Finset.sum_congr rfl fun x _ ↦ hleaf_val x, Finset.sum_const, Finset.card_univ,
      Fintype.card_sigma, smul_eq_mul]
    simp only [Fintype.card_fin]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    change G.edgeCutProd s(.inl ⟨j.val, _⟩, .inl ⟨j.val + 1, _⟩) = _
    rw [G.edgeCutProd_mk]
    have hadj : G.Adj (.inl ⟨j.val, by have := j.isLt; omega⟩)
        (.inl ⟨j.val + 1, by have := j.isLt; omega⟩) := by
      simp [G, pathGraph_adj]
    have hc1 := card_edgeSide_caterpillarGraph_spine p j
    have hsum := hT.card_edgeSide_add_card_edgeSide hadj
    rw [hn_card, hc1] at hsum
    have hc2 : (G.edgeSide (.inl ⟨j.val + 1, by have := j.isLt; omega⟩)
        (.inl ⟨j.val, by have := j.isLt; omega⟩)).card =
        r + (∑ i : Fin r, p i) - caterpillarPrefixSize p j := by omega
    rw [hc1, hc2]

end ParameterizedCaterpillarWiener

section PathUpperBoundAndCounterexample

/-- `caterpillarGraph (fun _ : Fin n ↦ 0)` is canonically isomorphic to `pathGraph n`. -/
def caterpillarGraphZeroIsoPathGraph (n : ℕ) :
    caterpillarGraph (fun _ : Fin n ↦ 0) ≃g pathGraph n where
  toFun
    | .inl i => i
    | .inr x => Fin.elim0 x.2
  invFun i := .inl i
  left_inv
    | .inl _ => rfl
    | .inr x => Fin.elim0 x.2
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    cases a with
    | inl _ =>
      cases b with
      | inl _ => rfl
      | inr x => exact Fin.elim0 x.2
    | inr x => exact Fin.elim0 x.2

/-- Closed-form polynomial identity `6 * W(pathGraph n) = n * (n - 1) * (n + 1)`. -/
theorem six_mul_wienerIndex_pathGraph (n : ℕ) :
    6 * (pathGraph n).wienerIndex = n * (n - 1) * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [wienerIndex_def, wienerDoubleSum_def]
    have h0 : (∑ v : Fin 0, (pathGraph 0).distSum v) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    rw [h0]
  · rw [← (caterpillarGraphZeroIsoPathGraph n).wienerIndex_eq, wienerIndex_caterpillarGraph hn]
    simp only [Finset.sum_const_zero, add_zero, zero_mul, zero_add]
    have hp_prefix : ∀ j : Fin (n - 1),
        caterpillarPrefixSize (fun _ : Fin n ↦ 0) j = j.val + 1 := fun j ↦ by
      unfold caterpillarPrefixSize
      simp only [zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      have hj_lt : j.val < n := by have := j.isLt; omega
      refine Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hj_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩,
          rfl⟩) |>.trans (Finset.card_range (j.val + 1))
    have hsum_eq : ∑ j : Fin (n - 1),
        caterpillarPrefixSize (fun _ : Fin n ↦ 0) j *
          (n - caterpillarPrefixSize (fun _ : Fin n ↦ 0) j) =
        ∑ k ∈ Finset.range (n - 1), (k + 1) * (n - (k + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (k + 1) * (n - (k + 1))) (n - 1)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hp_prefix j]
    rw [hsum_eq]
    -- Prove `6 * ∑ k ∈ range m, (k + 1) * (m + 1 - (k + 1)) = (m + 1) * m * (m + 2)`
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    have h_ident : ∀ M : ℕ,
        6 * ∑ k ∈ Finset.range M, (k + 1) * (M + 1 - (k + 1)) = (M + 1) * M * (M + 2) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hsplit : ∀ k ∈ Finset.range (M + 1),
            (k + 1) * (M + 2 - (k + 1)) = (k + 1) * (M + 1 - (k + 1)) + (k + 1) := by
          intro k hk
          have hk_lt := Finset.mem_range.mp hk
          zify [show k + 1 ≤ M + 2 by omega, show k + 1 ≤ M + 1 by omega]
          ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ,
          Nat.sub_self, mul_zero, add_zero, mul_add, ih]
        have hgauss : ∀ K : ℕ, 2 * ∑ k ∈ Finset.range K, (k + 1) = K * (K + 1) := by
          intro K; induction K with
          | zero => simp
          | succ K ihK => rw [Finset.sum_range_succ, mul_add, ihK]; ring
        have hg := hgauss (M + 1)
        have h6 : 6 * ∑ k ∈ Finset.range (M + 1), (k + 1) =
            3 * (2 * ∑ k ∈ Finset.range (M + 1), (k + 1)) := by ring
        rw [h6, hg]
        ring
    exact h_ident m

/-- In any connected finite graph `G` on `V`, `2 * G.distSum u ≤ |V| * (|V| - 1)`. -/
theorem Connected.two_mul_distSum_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) :
    2 * G.distSum u ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  let n := Fintype.card V
  let D := Finset.univ.sup (fun x : V ↦ G.dist u x)
  obtain ⟨w, _, hw_sup⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨u, Finset.mem_univ u⟩
    (fun x ↦ G.dist u x)
  have hw_D : G.dist u w = D := hw_sup.symm
  obtain ⟨q, hq_len⟩ := (hG u w).exists_walk_length_eq_dist
  have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
  have hD_lt : D < n := by
    have hc : q.support.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hq_path.support_nodup, Walk.length_support,
      hq_len, hw_D] at hc
    dsimp only [n]; omega
  have hshort_getVert : ∀ {a b : V} (p : G.Walk a b),
      p.length = G.dist a b → ∀ k ≤ p.length, G.dist a (p.getVert k) = k := by
    intro a b p
    induction p with
    | nil =>
      intro _ k hk
      rw [Nat.eq_zero_of_le_zero hk, Walk.getVert_zero, dist_self]
    | @cons x y z hxy p' ih =>
      intro hlen k hk
      cases k with
      | zero => rw [Walk.getVert_zero, dist_self]
      | succ k' =>
        rw [Walk.getVert_cons_succ]
        have hp'_len : p'.length = G.dist y z := by
          have h1 : G.dist y z ≤ p'.length := G.dist_le p'
          have h2 : G.dist x z ≤ G.dist x y + G.dist y z := hG.dist_triangle
          have hxy1 : G.dist x y = 1 := G.dist_eq_one_iff_adj.mpr hxy
          simp only [Walk.length_cons] at hlen
          omega
        have hk'_le : k' ≤ p'.length := by simp only [Walk.length_cons] at hk; omega
        have hyk := ih hp'_len k' hk'_le
        have hub : G.dist x (p'.getVert k') ≤ 1 + k' := by
          have htri : G.dist x (p'.getVert k') ≤ G.dist x y + G.dist y (p'.getVert k') :=
            hG.dist_triangle
          rw [G.dist_eq_one_iff_adj.mpr hxy, hyk] at htri
          exact htri
        have hrem : G.dist (p'.getVert k') z ≤ p'.length - k' := by
          have hmem : p'.getVert k' ∈ p'.support := Walk.getVert_mem_support p' k'
          have hsp := congrArg Walk.length (p'.take_spec hmem)
          rw [Walk.length_append] at hsp
          have ht_ge : G.dist y (p'.getVert k') ≤ (p'.takeUntil _ hmem).length :=
            G.dist_le (p'.takeUntil _ hmem)
          have hd_le : G.dist (p'.getVert k') z ≤ (p'.dropUntil _ hmem).length :=
            G.dist_le (p'.dropUntil _ hmem)
          omega
        have htri_tot : G.dist x z ≤ G.dist x (p'.getVert k') + G.dist (p'.getVert k') z :=
          hG.dist_triangle
        simp only [Walk.length_cons] at hlen
        omega
  have hdist_q : ∀ (k : ℕ), k ≤ D → G.dist u (q.getVert k) = k := fun k hk ↦
    hshort_getVert q hq_len k (by omega)
  have hinj_D : Set.InjOn (fun k : ℕ ↦ q.getVert k) (Finset.range D) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have d1 := hdist_q k₁ (le_of_lt (Finset.mem_range.mp hk₁))
    have d2 := hdist_q k₂ (le_of_lt (Finset.mem_range.mp hk₂))
    dsimp at heq
    rw [heq] at d1
    omega
  let S : Finset V := (Finset.range D).image (fun k ↦ q.getVert k)
  have hS_sum : ∑ x ∈ S, G.dist u x = ∑ k ∈ Finset.range D, k := by
    rw [Finset.sum_image hinj_D]
    exact Finset.sum_congr rfl fun k hk ↦ hdist_q k (le_of_lt (Finset.mem_range.mp hk))
  have hS_card : S.card = D := by
    rw [Finset.card_image_of_injOn hinj_D, Finset.card_range]
  have hcompl_le : ∑ x ∈ Finset.univ \ S, G.dist u x ≤ (n - D) * D := by
    have hle := Finset.sum_le_card_nsmul (Finset.univ \ S) (fun x ↦ G.dist u x) D
      fun x _ ↦ Finset.le_sup (f := fun z ↦ G.dist u z) (Finset.mem_univ x)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, hS_card, smul_eq_mul] at hle
    exact hle
  have htot : G.distSum u = (∑ x ∈ S, G.dist u x) + ∑ x ∈ Finset.univ \ S, G.dist u x := by
    rw [distSum_def, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hgauss : ∀ K : ℕ, 2 * ∑ k ∈ Finset.range K, k = K * (K - 1) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases K with
      | zero => simp
      | succ K' => simp only [Nat.add_sub_cancel]; ring
  have hgD := hgauss D
  have hquad : D * (D - 1) + 2 * ((n - D) * D) ≤ n * (n - 1) := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD_pos
    · rw [hD0]; simp
    · zify [show D ≤ n by omega, hD_pos, show 1 ≤ n by omega]
      have hrem : (0 : ℤ) ≤ ((n : ℤ) - D) * ((n : ℤ) - D - 1) := by
        have : (1 : ℤ) ≤ (n : ℤ) - D := by omega
        nlinarith
      nlinarith
  rw [htot, hS_sum]
  dsimp only [n] at hquad hcompl_le ⊢
  omega

/-- **Entringer–Jackson–Snyder Global Upper Bound**: every finite tree `T` on `V` has Wiener index
at most that of `pathGraph (Fintype.card V)`. -/
theorem IsTree.wienerIndex_le_wienerIndex_pathGraph.{u} {V : Type u} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.wienerIndex ≤ (pathGraph (Fintype.card V)).wienerIndex := by
  suffices ∀ (n : ℕ) (W : Type u) [Fintype W] (G : SimpleGraph W),
      G.IsTree → Fintype.card W = n → G.wienerIndex ≤ (pathGraph n).wienerIndex from
    this (Fintype.card V) V T hT rfl
  intro n
  induction n with
  | zero =>
    intro W _ G hG hn
    have : Nonempty W := hG.connected.nonempty
    exact absurd (Fintype.card_pos (α := W)) (by omega)
  | succ n ih =>
    intro W _ G hG hn
    classical
    by_cases hn0 : n = 0
    · subst hn0
      have hss : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have h0 : G.wienerIndex = 0 := by
        rw [wienerIndex_def, wienerDoubleSum_def]
        have hsum0 : ∑ v : W, G.distSum v = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [distSum_def]
            exact Finset.sum_eq_zero fun y _ ↦ by
              have hxy : x = y := Subsingleton.elim x y
              rw [hxy, dist_self]
        rw [hsum0]
      omega
    · have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, hu_deg⟩ := hG.exists_vert_degree_one_of_nontrivial
      obtain ⟨v, huv, hv_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hu_deg
      let G' := G.induce ({u}ᶜ : Set W)
      have hG'_conn : G'.Connected := hG.connected.induce_compl_singleton_of_degree_eq_one hu_deg
      have hG'_tree : G'.IsTree := ⟨hG'_conn, hG.isAcyclic.induce _⟩
      have hcard' : Fintype.card ({u}ᶜ : Set W) = n := by
        have hc := Fintype.card_compl_set ({u} : Set W)
        simpa [hn] using hc
      have hwalk_lift : ∀ {a b : W} (w : G.Walk a b) (ha : a ∈ ({u}ᶜ : Set W))
          (hb : b ∈ ({u}ᶜ : Set W)), (∀ z ∈ w.support, z ≠ u) →
          ∃ w' : G'.Walk ⟨a, ha⟩ ⟨b, hb⟩, w'.length = w.length := by
        intro a b w
        induction w with
        | nil =>
          intro _ _ _
          exact ⟨Walk.nil, rfl⟩
        | @cons a₁ b₁ c₁ hab₁ w_tl ih_w =>
          intro ha hc hno
          have hb₁ : b₁ ∈ ({u}ᶜ : Set W) := fun hbu ↦
            hno b₁ (by simp) (Set.mem_singleton_iff.mp hbu)
          obtain ⟨w'_tl, hlen_tl⟩ := ih_w hb₁ hc (fun z hz ↦ hno z (by simp [hz]))
          have hadj_ind : G'.Adj ⟨a₁, ha⟩ ⟨b₁, hb₁⟩ := hab₁
          exact ⟨Walk.cons hadj_ind w'_tl, by simp [hlen_tl]⟩
      have hex_prev : ∀ {a b : W} (w : G.Walk a b), a ≠ b → ∃ c ∈ w.support, G.Adj b c := by
        intro a b w
        induction w with
        | nil => intro hne; exact (hne rfl).elim
        | @cons a₁ b₁ c₁ hab₁ w_tl ih_w =>
          intro _
          by_cases hbc : b₁ = c₁
          · subst hbc; exact ⟨a₁, by simp, hab₁.symm⟩
          · obtain ⟨c, hc_in, hadj⟩ := ih_w hbc
            exact ⟨c, by simp [hc_in], hadj⟩
      -- No simple path between `x, y ≠ u` in `G` can visit leaf `u`, so `G'.dist = G.dist`.
      have hdist_eq : ∀ x y : ({u}ᶜ : Set W), G'.dist x y = G.dist x.1 y.1 := fun x y ↦ by
        obtain ⟨q', hq'_len⟩ := (hG'_conn x y).exists_walk_length_eq_dist
        have hle1 : G.dist x.1 y.1 ≤ G'.dist x y := by
          rw [← hq'_len]
          have hml : ∀ {a b} (w : G'.Walk a b),
              (w.map (Embedding.induce _).toHom).length = w.length :=
            fun w ↦ by induction w with | nil => rfl | cons _ _ ih => exact congrArg (· + 1) ih
          rw [← hml q']
          exact G.dist_le (q'.map (Embedding.induce _).toHom)
        obtain ⟨q, hq_len⟩ := (hG.connected x.1 y.1).exists_walk_length_eq_dist
        have hq_path : q.IsPath := Walk.isPath_of_length_eq_dist q hq_len
        have hu_not_q : ∀ z ∈ q.support, z ≠ u := by
          intro z hz hzu
          subst hzu
          have hux : x.1 ≠ z := fun h ↦ x.2 (Set.mem_singleton_iff.mpr h)
          have huy : z ≠ y.1 := fun h ↦ y.2 (Set.mem_singleton_iff.mpr h.symm)
          obtain ⟨w1, hw1_in, hzw1⟩ := hex_prev (q.takeUntil z hz) hux
          have hex_next : ∀ {a b : W} (w : G.Walk a b),
              a ≠ b → ∃ c ∈ w.support.tail, G.Adj a c := by
            intro a b w
            induction w with
            | nil => intro hne; exact (hne rfl).elim
            | @cons a₁ b₁ _ hab₁ _ _ => intro _; exact ⟨b₁, by simp, hab₁⟩
          obtain ⟨w2, hw2_tail, hzw2⟩ := hex_next (q.dropUntil z hz) huy
          have hspec := congrArg Walk.support (q.take_spec hz)
          rw [Walk.support_append] at hspec
          have hnodup := hq_path.support_nodup
          rw [← hspec] at hnodup
          have hw12_eq : w1 = w2 := (hv_uniq w1 hzw1).trans (hv_uniq w2 hzw2).symm
          exact (List.nodup_append.mp hnodup).2.2 w1 hw1_in w2 hw2_tail hw12_eq
        obtain ⟨q_ind, hq_ind_len⟩ := hwalk_lift q x.2 y.2 hu_not_q
        have hle2 : G'.dist x y ≤ G.dist x.1 y.1 := by
          rw [← hq_len, ← hq_ind_len]
          exact G'.dist_le q_ind
        omega
      -- Relate `2 * G.wienerIndex = 2 * G'.wienerIndex + 2 * G.distSum u`:
      have hdouble : G.wienerDoubleSum = G'.wienerDoubleSum + 2 * G.distSum u := by
        conv_lhs => rw [wienerDoubleSum_def]
        have hsplit_u : ∀ z : W, G.distSum z = G.dist z u + ∑ y ∈ Finset.univ.erase u, G.dist z y :=
          fun z ↦ by
            rw [distSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hrest : ∑ z ∈ Finset.univ.erase u, G.distSum z =
            (∑ z ∈ Finset.univ.erase u, G.dist u z) + G'.wienerDoubleSum := by
          rw [Finset.sum_congr rfl fun z _ ↦ hsplit_u z, Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun z _ ↦ G.dist_comm
          · rw [wienerDoubleSum_def]
            refine Finset.sum_bij (fun z hz ↦ (⟨z, Finset.ne_of_mem_erase hz⟩ : ({u}ᶜ : Set W)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
              (fun z _ ↦ ⟨z.1, Finset.mem_erase.mpr ⟨z.2, Finset.mem_univ _⟩, rfl⟩)
              fun z hz ↦ ?_
            rw [distSum_def]
            exact Finset.sum_bij (fun y hy ↦ (⟨y, Finset.ne_of_mem_erase hy⟩ : ({u}ᶜ : Set W)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
              (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
              fun y hy ↦ (hdist_eq ⟨z, Finset.ne_of_mem_erase hz⟩
                ⟨y, Finset.ne_of_mem_erase hy⟩).symm
        have hgu : G.distSum u = ∑ z ∈ Finset.univ.erase u, G.dist u z := by
          rw [hsplit_u u, dist_self, zero_add]
        rw [hrest, ← hgu]
        ring
      have h2G := G.two_mul_wienerIndex
      have h2G' := G'.two_mul_wienerIndex
      have hih := ih ({u}ᶜ : Set W) G' hG'_tree hcard'
      have hgu_le := hG.connected.two_mul_distSum_le u
      rw [hn] at hgu_le
      have hp1 := six_mul_wienerIndex_pathGraph n
      have hp2 := six_mul_wienerIndex_pathGraph (n + 1)
      have hp_diff : 6 * (pathGraph (n + 1)).wienerIndex =
          6 * (pathGraph n).wienerIndex + 3 * ((n + 1) * n) := by
        rw [hp1, hp2]
        cases n with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      simp only [Nat.add_sub_cancel] at hgu_le
      linarith

/-- **Minimal `10`-Vertex Counterexample to Greedy-Caterpillar Maximization**:
for non-leaf degree sequence `[4, 3, 3, 2]` on `10` vertices, the greedy caterpillar
`caterpillarGraph ![3, 1, 0, 2]` (spine degrees `(4, 3, 2, 3)`) has Wiener index `123`, whereas
`caterpillarGraph ![2, 1, 0, 3]` (spine degrees `(3, 3, 2, 4)`) has the exact same degree multiset
and strictly larger Wiener index `124`. -/
theorem wienerIndex_caterpillar_counterexample_fin10 :
    (caterpillarGraph (![3, 1, 0, 2] : Fin 4 → ℕ)).wienerIndex = 123 ∧
      (caterpillarGraph (![2, 1, 0, 3] : Fin 4 → ℕ)).wienerIndex = 124 ∧
      (caterpillarGraph (![3, 1, 0, 2] : Fin 4 → ℕ)).degreeMultiset =
        (caterpillarGraph (![2, 1, 0, 3] : Fin 4 → ℕ)).degreeMultiset := by
  have hw1 : (caterpillarGraph (![3, 1, 0, 2] : Fin 4 → ℕ)).wienerIndex = 123 := by
    rw [wienerIndex_caterpillarGraph (by decide)]
    decide
  have hw2 : (caterpillarGraph (![2, 1, 0, 3] : Fin 4 → ℕ)).wienerIndex = 124 := by
    rw [wienerIndex_caterpillarGraph (by decide)]
    decide
  refine ⟨hw1, hw2, ?_⟩
  let p₁ : Fin 4 → ℕ := ![3, 1, 0, 2]
  let p₂ : Fin 4 → ℕ := ![2, 1, 0, 3]
  have hleaf_card : Fintype.card (Σ i : Fin 4, Fin (p₁ i)) =
      Fintype.card (Σ i : Fin 4, Fin (p₂ i)) := by decide
  let leafEqv : (Σ i : Fin 4, Fin (p₁ i)) ≃ (Σ i : Fin 4, Fin (p₂ i)) :=
    (Fintype.equivFin _).trans ((finCongr hleaf_card).trans (Fintype.equivFin _).symm)
  let eqv := Equiv.sumCongr (Equiv.swap (0 : Fin 4) 3) leafEqv
  refine degreeMultiset_eq_of_equiv_degree eqv fun v ↦ ?_
  cases v with
  | inl i =>
    change (caterpillarGraph p₂).degree (.inl (Equiv.swap (0 : Fin 4) 3 i)) =
      (caterpillarGraph p₁).degree (.inl i)
    rw [degree_caterpillarGraph_inl, degree_caterpillarGraph_inl]
    fin_cases i <;> decide
  | inr x =>
    change (caterpillarGraph p₂).degree (.inr (leafEqv x)) =
      (caterpillarGraph p₁).degree (.inr x)
    rw [degree_caterpillarGraph_inr, degree_caterpillarGraph_inr]

end PathUpperBoundAndCounterexample

end SimpleGraph
