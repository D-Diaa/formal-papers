module

public import PaperLib.Combinatorics.WienerIndex.GreedyTree

/-!
# Explicit Realization of Greedy Trees from Graphical Tree Degree Sequences

Given any antitone graphical tree degree sequence `d : Fin n → ℕ` (`1 ≤ n`, `d i ≥ 1` for `n ≥ 2`,
and `∑ i, d i = 2 * (n - 1)`), we construct `SimpleGraph.greedyTreeOfDegSeq d` on `Fin n` by
attaching each vertex `i > 0` to the earliest index `k` whose cumulative child quota has not yet
been exhausted, and prove that it is a greedy tree with exact degree sequence `d`. Transporting
along `Fintype.equivFin` yields a greedy tree on any finite tree's vertex type `V` with identical
`degreeMultiset` and `nonLeafDegreeSeq`.

## Main declarations

* `SimpleGraph.greedyTreeOfDegSeq`: explicit greedy tree on `Fin n` for `d : Fin n → ℕ`.
* `SimpleGraph.isGreedyTree_greedyTreeOfDegSeq`: proof of `IsTree`, exact degrees `d`, and
  `IsGreedyTree` at root `⟨0, hn⟩`.
* `SimpleGraph.IsTree.exists_isGreedyTree_same_degreeMultiset`: every finite tree `T` on `V` admits
  a greedy tree `T_g` on `V` with `T_g.degreeMultiset = T.degreeMultiset` and
  `T_g.nonLeafDegreeSeq = T.nonLeafDegreeSeq`.
* `SimpleGraph.greedyTreeOfDegSeq_fin4_star_witness`: concrete `[Nontrivial]` non-vacuity witness.
-/

@[expose] public section

namespace SimpleGraph

section GreedyConstruction

/-- Cumulative available child slots up to index `k` in a sorted tree degree sequence. -/
def greedyCumChild {n : ℕ} (d : Fin n → ℕ) (k : Fin n) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ k),
    if j.val = 0 then d j else d j - 1

/-- When `d` is an antitone tree degree sequence (`∑ d = 2(n - 1)`), the cumulative child
capacity `greedyCumChild d ⟨i - 1, _⟩` is at least `i` for every `0 < i < n`. -/
lemma greedyCumChild_ge_self {n : ℕ} {d : Fin n → ℕ} (hd_anti : Antitone d)
    (hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i) (hsum : ∑ i : Fin n, d i = 2 * (n - 1))
    {i : Fin n} (hi : 0 < i.val) :
    i.val ≤ greedyCumChild d ⟨i.val - 1, by omega⟩ := by
  have hn2 : 2 ≤ n := by have := i.isLt; omega
  have htot : greedyCumChild d ⟨n - 1, by omega⟩ = n - 1 := by
    have hall : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨n - 1, by omega⟩) = Finset.univ := by
      ext j; simp [Fin.le_def]; omega
    have hsplit : Finset.univ = insert ⟨0, by omega⟩
        (Finset.univ.filter (fun j : Fin n ↦ 0 < j.val)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hj0 : j.val = 0
      · exact Or.inl (Fin.ext hj0)
      · exact Or.inr (Nat.pos_of_ne_zero hj0)
    have h0_not : (⟨0, by omega⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val) := by
      simp
    have hsum' : ∑ j : Fin n, d j = d ⟨0, by omega⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), d j := by
      conv_lhs => rw [hsplit, Finset.sum_insert h0_not]
    have hpos_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), (d j - 1 + 1) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), d j :=
      Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hd_pos hn2 j)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hpos_sum
    have hcard_pos : (Finset.univ.filter (fun j : Fin n ↦ 0 < j.val)).card = n - 1 := by
      have hc := congrArg Finset.card hsplit
      rw [Finset.card_fin, Finset.card_insert_of_notMem h0_not] at hc
      omega
    unfold greedyCumChild
    rw [hall]
    conv_lhs => rw [hsplit, Finset.sum_insert h0_not]
    have h1 : ∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
        (if x.val = 0 then d x else d x - 1) =
        ∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), (d x - 1) :=
      Finset.sum_congr rfl fun x hx ↦ by simp [Nat.ne_of_gt (Finset.mem_filter.mp hx).2]
    simp only [↓reduceIte, h1]
    omega
  by_cases hd_prev : 2 ≤ d ⟨i.val - 1, by omega⟩
  · have hge_each : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨i.val - 1, by omega⟩),
        1 ≤ (if j.val = 0 then d j else d j - 1) := fun j hj ↦ by
      have hj_le : j ≤ ⟨i.val - 1, by omega⟩ := (Finset.mem_filter.mp hj).2
      have hdj : 2 ≤ d j := hd_prev.trans (hd_anti hj_le)
      split_ifs <;> omega
    have hsum_ge : (Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨i.val - 1, by omega⟩)).card ≤
        greedyCumChild d ⟨i.val - 1, by omega⟩ := by
      unfold greedyCumChild
      have := Finset.card_nsmul_le_sum _ _ 1 hge_each
      simpa using this
    have hcard_eq : (Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨i.val - 1, by omega⟩)).card =
        i.val := by
      have hbij : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨i.val - 1, by omega⟩) =
          (Finset.range i.val).attach.map
            ⟨fun k ↦ ⟨k.1, lt_trans (Finset.mem_range.mp k.2) i.isLt⟩,
              fun k1 k2 h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Fin.le_def]
        exact ⟨fun hj ↦ ⟨⟨j.val, Finset.mem_range.mpr (by omega)⟩, rfl⟩,
          fun ⟨k, hk_eq⟩ ↦ by
            have := Finset.mem_range.mp k.2
            have hv := congrArg Fin.val hk_eq
            change k.1 = j.val at hv; omega⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    omega
  · have h_eq_tot : greedyCumChild d ⟨i.val - 1, by omega⟩ =
        greedyCumChild d ⟨n - 1, by omega⟩ := by
      unfold greedyCumChild
      have hsub : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨i.val - 1, by omega⟩) ⊆
          Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨n - 1, by omega⟩) := fun j _ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, by simp [Fin.le_def]; omega⟩
      refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
      have hj_gt : i.val - 1 < j.val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, not_le] at hj_not
        exact hj_not
      have hdj_le : d j ≤ 1 := by
        have := hd_anti (show (⟨i.val - 1, by omega⟩ : Fin n) ≤ j by simp [Fin.le_def]; omega)
        omega
      have hj0 : j.val ≠ 0 := by omega
      simp only [hj0, ↓reduceIte]
      omega
    have := i.isLt
    omega

open scoped Classical in
/-- Parent index assigned to positive vertex `i` in `greedyTreeOfDegSeq`. -/
noncomputable def greedyParentIdx {n : ℕ} (d : Fin n → ℕ)
    (hd_anti : Antitone d) (hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i)
    (hsum : ∑ i : Fin n, d i = 2 * (n - 1)) (i : {i : Fin n // 0 < i.val}) : Fin n :=
  Finset.min'
    (Finset.univ.filter (fun k : Fin n ↦ i.1.val ≤ greedyCumChild d k))
    ⟨⟨i.1.val - 1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, greedyCumChild_ge_self hd_anti hd_pos hsum i.2⟩⟩

open scoped Classical in
/-- Explicit **greedy tree** on `Fin n` associated to an antitone graphical tree degree sequence
`d : Fin n → ℕ`. -/
noncomputable def greedyTreeOfDegSeq {n : ℕ} (d : Fin n → ℕ)
    (hd_anti : Antitone d) (hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i)
    (hsum : ∑ i : Fin n, d i = 2 * (n - 1)) : SimpleGraph (Fin n) where
  Adj u v := (∃ hv : 0 < v.val, u = greedyParentIdx d hd_anti hd_pos hsum ⟨v, hv⟩) ∨
    (∃ hu : 0 < u.val, v = greedyParentIdx d hd_anti hd_pos hsum ⟨u, hu⟩)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    have hlt : ∀ (i : {i : Fin n // 0 < i.val}),
        (greedyParentIdx d hd_anti hd_pos hsum i).val < i.1.val := fun i ↦ by
      have hle : greedyParentIdx d hd_anti hd_pos hsum i ≤ ⟨i.1.val - 1, by omega⟩ :=
        Finset.min'_le _ (⟨i.1.val - 1, by omega⟩ : Fin n) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, greedyCumChild_ge_self hd_anti hd_pos hsum i.2⟩)
      have := Fin.le_def.mp hle; dsimp at this; omega
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;>
      exact Nat.ne_of_gt (hlt ⟨u, hu⟩) (congrArg Fin.val heq)⟩

private lemma greedyParentIdx_fiber_card {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd_anti : Antitone d) (hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i)
    (hsum : ∑ i : Fin n, d i = 2 * (n - 1)) (k : Fin n) :
    (Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦
      greedyParentIdx d hd_anti hd_pos hsum i = k)).card =
      if k.val = 0 then d k else d k - 1 := by
  let par := greedyParentIdx d hd_anti hd_pos hsum
  have hcum_mono : Monotone (greedyCumChild d) := fun a b hab ↦
    Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hab⟩
  have hpar_iff : ∀ (i : {i : Fin n // 0 < i.val}) (m : Fin n),
      par i ≤ m ↔ i.1.val ≤ greedyCumChild d m := fun i m ↦ by
    constructor
    · intro hle
      have hmem := Finset.min'_mem
        (Finset.univ.filter (fun r : Fin n ↦ i.1.val ≤ greedyCumChild d r))
        ⟨⟨i.1.val - 1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, greedyCumChild_ge_self hd_anti hd_pos hsum i.2⟩⟩
      exact (Finset.mem_filter.mp hmem).2.trans (hcum_mono hle)
    · intro hle
      exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hle⟩)
  by_cases hn1 : n = 1
  · subst hn1
    have hk0 : k = ⟨0, by omega⟩ := Subsingleton.elim _ _
    subst hk0
    simp only [↓reduceIte]
    have hd0 : d ⟨0, hn⟩ = 0 := by simpa using hsum
    rw [hd0]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun i _ ↦
      by have := i.1.isLt; have := i.2; omega)
  · have hn2 : 2 ≤ n := by omega
    have htot_n1 : greedyCumChild d ⟨n - 1, by omega⟩ = n - 1 := by
      -- Evaluate via greedyCumChild_ge_self at i = ⟨n - 1, _⟩ and upper bound
      have hge := greedyCumChild_ge_self hd_anti hd_pos hsum
        (i := ⟨n - 1, by omega⟩) (by dsimp; omega)
      have hall : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨n - 1, by omega⟩) = Finset.univ := by
        ext j; simp [Fin.le_def]; omega
      have hsplit : Finset.univ = insert ⟨0, hn⟩
          (Finset.univ.filter (fun j : Fin n ↦ 0 < j.val)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases hj0 : j.val = 0
        · exact Or.inl (Fin.ext hj0)
        · exact Or.inr (Nat.pos_of_ne_zero hj0)
      have h0_not : (⟨0, hn⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val) := by
        simp
      have hsum' : ∑ j : Fin n, d j = d ⟨0, hn⟩ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), d j := by
        conv_lhs => rw [hsplit, Finset.sum_insert h0_not]
      have hpos_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), (d j - 1 + 1) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), d j :=
        Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hd_pos hn2 j)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hpos_sum
      have hc := congrArg Finset.card hsplit
      rw [Finset.card_fin, Finset.card_insert_of_notMem h0_not] at hc
      unfold greedyCumChild
      rw [hall]
      conv_lhs => rw [hsplit, Finset.sum_insert h0_not]
      have h1 : ∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val),
          (if x.val = 0 then d x else d x - 1) =
          ∑ x ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), (d x - 1) :=
        Finset.sum_congr rfl fun x hx ↦ by simp [Nat.ne_of_gt (Finset.mem_filter.mp hx).2]
      simp only [↓reduceIte, h1]
      omega
    have hcard_le_any : ∀ m : Fin n, (Finset.univ.filter
        (fun i : {i : Fin n // 0 < i.val} ↦ par i ≤ m)).card = greedyCumChild d m := fun m ↦ by
      have hm_le : greedyCumChild d m ≤ n - 1 :=
        htot_n1 ▸ hcum_mono (show m ≤ ⟨n - 1, by omega⟩ by simp [Fin.le_def]; omega)
      have hset : Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i ≤ m) =
          Finset.univ.filter
            (fun i : {i : Fin n // 0 < i.val} ↦ i.1.val ≤ greedyCumChild d m) := by
        ext i; simp [hpar_iff]
      rw [hset]
      have hbij : (Finset.univ.filter
          (fun i : {i : Fin n // 0 < i.val} ↦ i.1.val ≤ greedyCumChild d m)).card =
          (Finset.Icc 1 (greedyCumChild d m)).card := by
        refine Finset.card_bij (fun i _ ↦ i.1.val)
          (fun i hi ↦ Finset.mem_Icc.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ heq ↦ Subtype.ext (Fin.ext heq)) fun t ht ↦ ?_
        obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht
        exact ⟨⟨⟨t, by omega⟩, ht1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    have hle_k_card := hcard_le_any k
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hkeq
      have hsame : Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i = ⟨0, hn⟩) =
          Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i ≤ ⟨0, hn⟩) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp h))⟩
      rw [hsame, hle_k_card]
      unfold greedyCumChild
      have hf0 : Finset.univ.filter (fun j : Fin n ↦ j ≤ ⟨0, hn⟩) = {⟨0, hn⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def]
        exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by rw [h]⟩
      rw [hf0, Finset.sum_singleton]
    · let prev : Fin n := ⟨k.val - 1, by omega⟩
      have hprev_card := hcard_le_any prev
      have hpart : Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i ≤ k) =
          Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i ≤ prev) ∪
            Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i = k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Fin.le_def, prev]
        constructor
        · intro hle
          by_cases heq : (par i).val = k.val
          · exact Or.inr (Fin.ext heq)
          · exact Or.inl (by omega)
        · rintro (h1 | rfl)
          · omega
          · exact le_rfl
      have hdisj : Disjoint
          (Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i ≤ prev))
          (Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i = k)) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦ by
          have v1 := (Finset.mem_filter.mp h1).2
          have v2 := (Finset.mem_filter.mp h2).2
          rw [v2] at v1; simp [Fin.le_def, prev] at v1; omega
      have hcard_u := congrArg Finset.card hpart
      rw [Finset.card_union_of_disjoint hdisj, hle_k_card, hprev_card] at hcard_u
      have hcum_step : greedyCumChild d k = greedyCumChild d prev +
          (if k.val = 0 then d k else d k - 1) := by
        unfold greedyCumChild
        have hf_step : Finset.univ.filter (fun j : Fin n ↦ j ≤ k) =
            insert k (Finset.univ.filter (fun j : Fin n ↦ j ≤ prev)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, prev]
          constructor
          · intro hle
            by_cases heq : j.val = k.val
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | h1)
            · exact le_rfl
            · omega
        have hnot_k : k ∉ Finset.univ.filter (fun j : Fin n ↦ j ≤ prev) := by
          simp [Fin.le_def, prev]; omega
        rw [hf_step, Finset.sum_insert hnot_k, add_comm]
      dsimp only [par] at hcard_u
      omega

private lemma isTree_greedyTreeOfDegSeq_aux {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd_anti : Antitone d) (hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i)
    (hsum : ∑ i : Fin n, d i = 2 * (n - 1)) :
    (greedyTreeOfDegSeq d hd_anti hd_pos hsum).IsTree ∧
      (∀ i : {i : Fin n // 0 < i.val},
        (greedyParentIdx d hd_anti hd_pos hsum i).val < i.1.val) ∧
      Monotone (greedyParentIdx d hd_anti hd_pos hsum) := by
  classical
  let G := greedyTreeOfDegSeq d hd_anti hd_pos hsum
  let par := greedyParentIdx d hd_anti hd_pos hsum
  have hpar_lt : ∀ i : {i : Fin n // 0 < i.val}, (par i).val < i.1.val := fun i ↦ by
    have hle : par i ≤ ⟨i.1.val - 1, by omega⟩ :=
      Finset.min'_le _ (⟨i.1.val - 1, by omega⟩ : Fin n) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, greedyCumChild_ge_self hd_anti hd_pos hsum i.2⟩)
    have := Fin.le_def.mp hle; dsimp at this; omega
  have hcum_mono : Monotone (greedyCumChild d) := fun a b hab ↦
    Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hab⟩
  have hpar_iff : ∀ (i : {i : Fin n // 0 < i.val}) (k : Fin n),
      par i ≤ k ↔ i.1.val ≤ greedyCumChild d k := fun i k ↦ by
    constructor
    · intro hle
      have hmem := Finset.min'_mem
        (Finset.univ.filter (fun m : Fin n ↦ i.1.val ≤ greedyCumChild d m))
        ⟨⟨i.1.val - 1, by omega⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, greedyCumChild_ge_self hd_anti hd_pos hsum i.2⟩⟩
      exact (Finset.mem_filter.mp hmem).2.trans (hcum_mono hle)
    · intro hle
      exact Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)
  have hpar_mono : Monotone par := fun a b hab ↦
    (hpar_iff a (par b)).mpr ((Fin.le_def.mp hab).trans ((hpar_iff b (par b)).mp le_rfl))
  have hreach0 : ∀ u : Fin n, G.Reachable ⟨0, hn⟩ u := fun u ↦ by
    suffices ∀ m : ℕ, ∀ v : Fin n, v.val ≤ m → G.Reachable ⟨0, hn⟩ v from this u.val u le_rfl
    intro m
    induction m with
    | zero =>
      intro v hv
      have : v = ⟨0, hn⟩ := Fin.ext (Nat.eq_zero_of_le_zero hv)
      rw [this]
    | succ m ih =>
      intro v hv
      by_cases hv0 : v.val = 0
      · have : v = ⟨0, hn⟩ := Fin.ext hv0; rw [this]
      · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
        have hadj : G.Adj (par ⟨v, hv_pos⟩) v := Or.inl ⟨hv_pos, rfl⟩
        have hlt : (par ⟨v, hv_pos⟩).val < v.val := hpar_lt ⟨v, hv_pos⟩
        exact (ih (par ⟨v, hv_pos⟩) (by omega)).trans hadj.reachable
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : G.Connected := ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩
  let edgeEmb : {i : Fin n // 0 < i.val} ↪ Sym2 (Fin n) :=
    ⟨fun i ↦ s(par i, i.1), fun i₁ i₂ heq ↦ by
      have h1 := hpar_lt i₁; have h2 := hpar_lt i₂
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h_a, h_b⟩
      · exact Subtype.ext h
      · have v1 := congrArg Fin.val h_a; have v2 := congrArg Fin.val h_b; omega⟩
  have hedges_eq : G.edgeFinset = Finset.univ.map edgeEmb := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, G.mem_edgeSet]
      simp only [Finset.mem_map, Finset.mem_univ, true_and, edgeEmb]
      constructor
      · rintro (⟨hv, rfl⟩ | ⟨hu, rfl⟩)
        · exact ⟨⟨v, hv⟩, rfl⟩
        · exact ⟨⟨u, hu⟩, Sym2.eq_swap⟩
      · rintro ⟨i, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨i.2, rfl⟩
        · exact Or.inr ⟨i.2, rfl⟩
  have hcard_pos_sub : Fintype.card {i : Fin n // 0 < i.val} = n - 1 := by
    rw [Fintype.card_subtype]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        insert ⟨0, hn⟩ (Finset.univ.filter (fun i : Fin n ↦ 0 < i.val)) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hi0 : i.val = 0
      · exact Or.inl (Fin.ext hi0)
      · exact Or.inr (Nat.pos_of_ne_zero hi0)
    have h0_not : (⟨0, hn⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ 0 < i.val) := by simp
    have hc := congrArg Finset.card hsplit
    rw [Finset.card_fin, Finset.card_insert_of_notMem h0_not] at hc
    omega
  have hG_tree : G.IsTree := isTree_of_connected_of_card_edgeFinset hconn <| by
    rw [hedges_eq, Finset.card_map, Finset.card_univ, hcard_pos_sub, Fintype.card_fin]
    omega
  exact ⟨hG_tree, hpar_lt, hpar_mono⟩

/-- `greedyTreeOfDegSeq d` is a greedy tree at root `⟨0, hn⟩` realizing the exact vertex degrees
`∀ k, degree k = d k`. -/
theorem isGreedyTree_greedyTreeOfDegSeq {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ)
    (hd_anti : Antitone d) (hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i)
    (hsum : ∑ i : Fin n, d i = 2 * (n - 1))
    [DecidableRel (greedyTreeOfDegSeq d hd_anti hd_pos hsum).Adj] :
    let G := greedyTreeOfDegSeq d hd_anti hd_pos hsum
    G.IsTree ∧ (∀ k : Fin n, G.degree k = d k) ∧
      G.IsGreedyTree ⟨0, hn⟩ := by
  classical
  let G := greedyTreeOfDegSeq d hd_anti hd_pos hsum
  let par := greedyParentIdx d hd_anti hd_pos hsum
  obtain ⟨hG_tree, hpar_lt, hpar_mono⟩ :=
    isTree_greedyTreeOfDegSeq_aux hn d hd_anti hd_pos hsum
  have hfib_card : ∀ k : Fin n,
      (Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i = k)).card =
        if k.val = 0 then d k else d k - 1 :=
    greedyParentIdx_fiber_card hn d hd_anti hd_pos hsum
  -- Now identify `hG_tree.treeParent ⟨0, hn⟩ i.1 = par i` by induction on `i.1.val`!
  have htree_par_eq : ∀ i : {i : Fin n // 0 < i.val},
      G.IsTreeParent ⟨0, hn⟩ (par i) i.1 := by
    intro ⟨v, hv_pos⟩
    suffices ∀ m : ℕ, ∀ (w : Fin n) (hw : 0 < w.val), w.val ≤ m →
        G.IsTreeParent ⟨0, hn⟩ (par ⟨w, hw⟩) w from this v.val v hv_pos le_rfl
    intro m
    induction m with
    | zero => intro w hw hle; omega
    | succ m ih =>
      intro w hw hle
      let pw := par ⟨w, hw⟩
      have hadj : G.Adj pw w := Or.inl ⟨hw, rfl⟩
      have hlt : pw.val < w.val := hpar_lt ⟨w, hw⟩
      rcases (hG_tree.adj_iff_isTreeParent_or ⟨0, hn⟩ pw w).mp hadj with hp1 | hp2
      · exact hp1
      · exfalso
        by_cases hpw0 : pw.val = 0
        · have hpw_eq : pw = ⟨0, hn⟩ := Fin.ext hpw0
          rw [hpw_eq, isTreeParent_iff, dist_self] at hp2
          omega
        · have hpw_pos : 0 < pw.val := Nat.pos_of_ne_zero hpw0
          have ih_pw : G.IsTreeParent ⟨0, hn⟩ (par ⟨pw, hpw_pos⟩) pw :=
            ih pw hpw_pos (by omega)
          have hw_eq : w = par ⟨pw, hpw_pos⟩ :=
            (hG_tree.eq_treeParent_of_isTreeParent hp2).trans
              (hG_tree.eq_treeParent_of_isTreeParent ih_pw).symm
          have hlt2 : (par ⟨pw, hpw_pos⟩).val < pw.val := hpar_lt ⟨pw, hpw_pos⟩
          have hv_eq : w.val = (par ⟨pw, hpw_pos⟩).val := congrArg Fin.val hw_eq
          dsimp only [pw] at hlt hlt2 hv_eq
          omega
  have hdeg_eq : ∀ k : Fin n, G.degree k = d k := fun k ↦ by
    by_cases hn1 : n = 1
    · subst hn1
      have hk0 : k = ⟨0, by omega⟩ := Subsingleton.elim _ _
      subst hk0
      have hd0 : d ⟨0, hn⟩ = 0 := by simpa using hsum
      have hempty : G.neighborFinset ⟨0, hn⟩ = ∅ := by
        ext w; fin_cases w; simp
      rw [← G.card_neighborFinset_eq_degree, hempty, Finset.card_empty, hd0]
    · have hn2 : 2 ≤ n := by omega
      let childSet : Finset (Fin n) :=
        (Finset.univ.filter (fun i : {i : Fin n // 0 < i.val} ↦ par i = k)).map
          ⟨Subtype.val, Subtype.val_injective⟩
      have hc_card : childSet.card = if k.val = 0 then d k else d k - 1 := by
        rw [Finset.card_map, hfib_card k]
      by_cases hk0 : k.val = 0
      · have hset : G.neighborFinset k = childSet := by
          ext w
          simp only [G.mem_neighborFinset, childSet, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨hw, hpar_eq⟩ | ⟨hk_pos, _⟩)
            · exact ⟨⟨w, hw⟩, hpar_eq.symm, rfl⟩
            · omega
          · rintro ⟨i, hi_eq, rfl⟩
            exact Or.inl ⟨i.2, hi_eq.symm⟩
        rw [← G.card_neighborFinset_eq_degree, hset, hc_card]; simp [hk0]
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
        have hset : G.neighborFinset k = insert (par ⟨k, hk_pos⟩) childSet := by
          ext w
          simp only [G.mem_neighborFinset, Finset.mem_insert, childSet, Finset.mem_map,
            Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨hw, hpar_eq⟩ | ⟨_, rfl⟩)
            · exact Or.inr ⟨⟨w, hw⟩, hpar_eq.symm, rfl⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨i, hi_eq, rfl⟩)
            · exact Or.inr ⟨hk_pos, rfl⟩
            · exact Or.inl ⟨i.2, hi_eq.symm⟩
        have hnot_in : par ⟨k, hk_pos⟩ ∉ childSet := by
          simp only [childSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, not_exists, not_and]
          intro i hi_eq hval_eq
          have h1 : (par ⟨k, hk_pos⟩).val < k.val := hpar_lt ⟨k, hk_pos⟩
          have h2 : (par i).val < i.1.val := hpar_lt i
          have hv1 : i.1.val = (par ⟨k, hk_pos⟩).val := congrArg Fin.val hval_eq
          have hv2 : (par i).val = k.val := congrArg Fin.val hi_eq
          omega
        have hdk_pos : 1 ≤ d k := hd_pos hn2 k
        rw [← G.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot_in,
          hc_card]
        simp only [hk0, ↓reduceIte]
        omega
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hbfs : G.IsGreedyBFSOrder ⟨0, hn⟩ e := by
    refine ⟨hG_tree, fun _ ↦ rfl, fun i hi ↦ ?_, fun i j hi hij ↦ ?_, fun i j hij ↦ ?_⟩
    · have hei_pos : 0 < (e i).val := hi
      have hp := htree_par_eq ⟨e i, hei_pos⟩
      have heq_p : hG_tree.treeParent ⟨0, hn⟩ (e i) = par ⟨e i, hei_pos⟩ :=
        (hG_tree.eq_treeParent_of_isTreeParent hp).symm
      rw [heq_p]
      exact Fin.lt_def.mpr (hpar_lt ⟨e i, hei_pos⟩)
    · have hei_pos : 0 < (e i).val := hi
      have hj_pos : 0 < (e j).val := lt_of_lt_of_le hi (Fin.le_def.mp hij)
      have hpi := htree_par_eq ⟨e i, hei_pos⟩
      have hpj := htree_par_eq ⟨e j, hj_pos⟩
      rw [(hG_tree.eq_treeParent_of_isTreeParent hpi).symm,
        (hG_tree.eq_treeParent_of_isTreeParent hpj).symm]
      exact Fin.le_def.mpr (Fin.le_def.mp
        (hpar_mono (show (⟨e i, hei_pos⟩ : {x : Fin n // 0 < x.val}) ≤ ⟨e j, hj_pos⟩
          from Fin.le_def.mp hij)))
    · dsimp only
      convert (hd_anti (Fin.le_def.mp hij) : d (e j) ≤ d (e i)) using 1
      · convert hdeg_eq (e j)
      · convert hdeg_eq (e i)
  exact ⟨hG_tree, hdeg_eq, e, hbfs⟩

/-- Rooted graph isomorphisms preserve `IsGreedyTree`. -/
theorem Iso.isGreedyTree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) {r : V₁}
    (h : G₁.IsGreedyTree r) : G₂.IsGreedyTree (φ r) := by
  classical
  obtain ⟨e₁, hT₁, he₁_0, he₁_lt, he₁_mono, he₁_anti⟩ := h
  have hT₂ : G₂.IsTree := φ.isTree_iff.mp hT₁
  have hcard : Fintype.card V₂ = Fintype.card V₁ := Fintype.card_congr φ.toEquiv.symm
  let fc : Fin (Fintype.card V₂) ≃ Fin (Fintype.card V₁) := finCongr hcard
  let e₂ : Fin (Fintype.card V₂) ≃ V₂ := fc.trans (e₁.trans φ.toEquiv)
  have hpar_map : ∀ v : V₁, v ≠ r →
      hT₂.treeParent (φ r) (φ v) = φ (hT₁.treeParent r v) := fun v hv ↦ by
    have hp := hT₁.isTreeParent_treeParent hv
    have hp' : G₂.IsTreeParent (φ r) (φ (hT₁.treeParent r v)) (φ v) := by
      refine ⟨φ.map_adj_iff.mpr hp.1, ?_⟩
      rw [φ.dist_eq, φ.dist_eq]
      exact hp.2
    exact (hT₂.eq_treeParent_of_isTreeParent hp').symm
  refine ⟨e₂, hT₂, fun h0 ↦ ?_, fun i hi ↦ ?_, fun i j hi hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h0' : 0 < Fintype.card V₁ := hcard ▸ h0
    have hfc0 : fc ⟨0, h0⟩ = ⟨0, h0'⟩ := rfl
    change φ (e₁ (fc ⟨0, h0⟩)) = φ r
    rw [hfc0, he₁_0 h0']
  · have h0' : 0 < Fintype.card V₁ := hcard ▸ (Nat.zero_lt_of_lt i.isLt)
    have hne : e₁ (fc i) ≠ r := fun h ↦ by
      have heq : fc i = ⟨0, h0'⟩ := e₁.injective (h.trans (he₁_0 h0').symm)
      exact Nat.ne_of_gt hi (congrArg Fin.val heq)
    change fc.symm (e₁.symm (φ.symm (hT₂.treeParent (φ r) (φ (e₁ (fc i)))))) < i
    rw [hpar_map (e₁ (fc i)) hne, φ.symm_apply_apply]
    exact Fin.lt_def.mpr (Fin.lt_def.mp (he₁_lt (fc i) hi))
  · have h0' : 0 < Fintype.card V₁ := hcard ▸ (Nat.zero_lt_of_lt i.isLt)
    have hj_pos : 0 < j.val := lt_of_lt_of_le hi (Fin.le_def.mp hij)
    have hnei : e₁ (fc i) ≠ r := fun h ↦ by
      have heq : fc i = ⟨0, h0'⟩ := e₁.injective (h.trans (he₁_0 h0').symm)
      exact Nat.ne_of_gt hi (congrArg Fin.val heq)
    have hnej : e₁ (fc j) ≠ r := fun h ↦ by
      have heq : fc j = ⟨0, h0'⟩ := e₁.injective (h.trans (he₁_0 h0').symm)
      exact Nat.ne_of_gt hj_pos (congrArg Fin.val heq)
    change fc.symm (e₁.symm (φ.symm (hT₂.treeParent (φ r) (φ (e₁ (fc i)))))) ≤
      fc.symm (e₁.symm (φ.symm (hT₂.treeParent (φ r) (φ (e₁ (fc j))))))
    rw [hpar_map (e₁ (fc i)) hnei, hpar_map (e₁ (fc j)) hnej,
      φ.symm_apply_apply, φ.symm_apply_apply]
    exact Fin.le_def.mpr (Fin.le_def.mp (he₁_mono (fc i) (fc j) hi (Fin.le_def.mp hij)))
  · dsimp only
    have hfc_le : fc i ≤ fc j := Fin.le_def.mp hij
    convert (he₁_anti hfc_le : _ ≤ _) using 1
    · convert φ.degree_eq (e₁ (fc j)) using 2; rfl
    · convert φ.degree_eq (e₁ (fc i)) using 2; rfl

/-- **Existence of a Greedy Tree on Any Finite Tree's Vertex Type**: every finite tree `T` on `V`
admits a greedy tree `T_g` on `V` (rooted at some `r : V`) with identical `degreeMultiset` and
`nonLeafDegreeSeq`. -/
theorem IsTree.exists_isGreedyTree_same_degreeMultiset {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ (T_g : SimpleGraph V) (r : V),
      T_g.IsGreedyTree r ∧ T_g.degreeMultiset = T.degreeMultiset ∧
        T_g.nonLeafDegreeSeq = T.nonLeafDegreeSeq := by
  classical
  let _ : Nonempty V := hT.connected.nonempty
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  let L : List ℕ := T.degreeMultiset.sort (· ≥ ·)
  have hL_len : L.length = n := by
    rw [Multiset.length_sort, T.card_degreeMultiset]
  let d : Fin n → ℕ := fun i ↦ L.get (i.cast hL_len.symm)
  have hd_anti : Antitone d := fun i j hij ↦ by
    have hp := T.degreeMultiset.pairwise_sort (· ≥ ·)
    exact List.Pairwise.rel_get_of_le hp (by simpa using hij)
  have hd_multiset : Finset.univ.val.map d = T.degreeMultiset := by
    have hmap_get : (List.finRange L.length).map L.get = L := List.map_get_finRange L
    have hm1 : Finset.univ.val.map d = Multiset.ofList L := by
      have huniv_fin : (Finset.univ : Finset (Fin n)).val.map (Fin.cast hL_len.symm) =
          Multiset.ofList (List.finRange L.length) := by
        have h1 : (Finset.univ : Finset (Fin L.length)).val =
            Multiset.ofList (List.finRange L.length) := by
          ext x
          simp
        rw [← h1]
        exact congrArg Finset.val (Finset.map_univ_equiv (finCongr hL_len.symm))
      calc
        Finset.univ.val.map d =
            ((Finset.univ : Finset (Fin n)).val.map (Fin.cast hL_len.symm)).map L.get :=
          (Multiset.map_map L.get _ _).symm
        _ = (Multiset.ofList (List.finRange L.length)).map L.get := by rw [huniv_fin]
        _ = Multiset.ofList L := by rw [Multiset.map_coe, hmap_get]
    rw [hm1, Multiset.sort_eq]
  have hd_pos : 2 ≤ n → ∀ i, 1 ≤ d i := fun hn2 i ↦ by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hmem : d i ∈ T.degreeMultiset := by
      rw [← hd_multiset]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val i, rfl⟩
    rw [T.degreeMultiset_eq_map] at hmem
    obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hmem
    rw [← hv]
    exact hT.connected.one_le_degree_of_nontrivial v
  have hsum : ∑ i : Fin n, d i = 2 * (n - 1) := by
    change (Finset.univ.val.map d).sum = 2 * (n - 1)
    rw [hd_multiset, T.degreeMultiset_eq_map]
    change (∑ v : V, T.degree v) = 2 * (n - 1)
    rw [T.sum_degrees_eq_twice_card_edges]
    have hc := hT.card_edgeFinset
    omega
  let G := greedyTreeOfDegSeq d hd_anti hd_pos hsum
  obtain ⟨hG_tree, hG_deg, hG_greedy⟩ :=
    isGreedyTree_greedyTreeOfDegSeq hn d hd_anti hd_pos hsum
  let eqv : Fin n ≃ V := (Fintype.equivFin V).symm
  let T_g : SimpleGraph V := G.map eqv.toEmbedding
  let h_iso : G ≃g T_g := Iso.map eqv G
  have hTg_greedy : T_g.IsGreedyTree (h_iso ⟨0, hn⟩) := h_iso.isGreedyTree hG_greedy
  have hTg_dm : T_g.degreeMultiset = T.degreeMultiset := by
    rw [← h_iso.degreeMultiset_eq, G.degreeMultiset_eq_map]
    have hmap_d : Finset.univ.val.map (fun v ↦ G.degree v) = Finset.univ.val.map d :=
      Multiset.map_congr rfl fun k _ ↦ by convert hG_deg k
    rw [hmap_d, hd_multiset]
  exact ⟨T_g, h_iso ⟨0, hn⟩, hTg_greedy, hTg_dm,
    (hTg_greedy.isTree.degreeMultiset_eq_iff_nonLeafDegreeSeq_eq hT rfl).mp hTg_dm⟩

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 4`: `greedyTreeOfDegSeq ![3, 1, 1, 1]` is a
greedy tree with root `0` of degree `3`. -/
theorem greedyTreeOfDegSeq_fin4_star_witness :
    ∃ (hd_anti : Antitone (![3, 1, 1, 1] : Fin 4 → ℕ))
      (hd_pos : 2 ≤ 4 → ∀ i : Fin 4, 1 ≤ (![3, 1, 1, 1] : Fin 4 → ℕ) i)
      (hsum : ∑ i : Fin 4, (![3, 1, 1, 1] : Fin 4 → ℕ) i = 2 * (4 - 1)),
      (greedyTreeOfDegSeq (![3, 1, 1, 1] : Fin 4 → ℕ) hd_anti hd_pos hsum).IsGreedyTree 0 := by
  classical
  have hd_anti : Antitone (![3, 1, 1, 1] : Fin 4 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hd_pos : 2 ≤ 4 → ∀ i : Fin 4, 1 ≤ (![3, 1, 1, 1] : Fin 4 → ℕ) i := fun _ i ↦ by
    fin_cases i <;> decide
  have hsum : ∑ i : Fin 4, (![3, 1, 1, 1] : Fin 4 → ℕ) i = 2 * (4 - 1) := by decide
  exact ⟨hd_anti, hd_pos, hsum,
    (isGreedyTree_greedyTreeOfDegSeq (by decide) _ hd_anti hd_pos hsum).2.2⟩

end GreedyConstruction

end SimpleGraph
