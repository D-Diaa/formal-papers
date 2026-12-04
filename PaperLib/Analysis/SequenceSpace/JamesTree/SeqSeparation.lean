module

public import PaperLib.Analysis.SequenceSpace.JamesTree.SeqPartition

/-!
# Separated Elements and $\ell^2$-Norm Collapse in `SegmentJamesSpace`

This module defines the interval hull `SegmentJamesSpace.range` and separation predicate
`SegmentJamesSpace.IsSeparated` on `SegmentJamesSpace`, and proves that every separated element
`x : SegmentJamesSpace` has $\ell^2$ norm equal to its James norm (`x.l2Norm = ‖x‖`):

1. **Range and separation (`SegmentJamesSpace.range`, `SegmentJamesSpace.IsSeparated`)**: the
   order-convex hull of the support of `x : SegmentJamesSpace` and separation of distinct range
   elements by norm-attaining partitions.
2. **Singleton isolation and $\ell^2$-norm equality
   (`SegmentJamesSpace.l2Norm_eq_norm_of_isSeparated`)**: inductive isolation of initial prefixes
   `{0}, {1}, ..., {N}` into norm-attaining partitions using partition surgery, yielding
   `x.l2Norm = ‖x‖`.

## Main declarations

* `SegmentJamesSpace.range`, `SegmentJamesSpace.mem_range_iff`.
* `SegmentJamesSpace.IsSeparated`, `SegmentJamesSpace.isSeparated_def`.
* `SegmentJamesSpace.l2Norm_eq_norm_of_isSeparated`.

## Source correspondence

* Self-contained proof that separation on `SegmentJamesSpace` forces `‖x‖₂ = ‖x‖`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib

namespace SegmentJamesSpace

/-- The interval hull of the support of `x : SegmentJamesSpace`:
`{k : ℕ | ∃ a b : ℕ, x a ≠ 0 ∧ x b ≠ 0 ∧ a ≤ k ∧ k ≤ b}`. -/
@[expose] def range (x : SegmentJamesSpace) : Set ℕ :=
  {k : ℕ | ∃ a b : ℕ, x a ≠ 0 ∧ x b ≠ 0 ∧ a ≤ k ∧ k ≤ b}

theorem mem_range_iff {x : SegmentJamesSpace} {k : ℕ} :
    k ∈ x.range ↔ ∃ a b : ℕ, x a ≠ 0 ∧ x b ≠ 0 ∧ a ≤ k ∧ k ≤ b := by
  exact Iff.rfl

/-- An element `x : SegmentJamesSpace` is separated if every pair of distinct indices in
`x.range` is separated by at least one norming partition of `x`. -/
@[expose] def IsSeparated (x : SegmentJamesSpace) : Prop :=
  ∀ m ∈ x.range, ∀ n ∈ x.range, m ≠ n →
    ∃ P : SeqPartition, P.partitionNorm x = ‖x‖ ∧ P.Separates m n

theorem isSeparated_def (x : SegmentJamesSpace) :
    x.IsSeparated ↔ ∀ m ∈ x.range, ∀ n ∈ x.range, m ≠ n →
      ∃ P : SeqPartition, P.partitionNorm x = ‖x‖ ∧ P.Separates m n := by
  exact Iff.rfl

private lemma partitionNorm_restrict_Ici {x : SegmentJamesSpace} {P : SeqPartition} {k : ℕ}
    (hL : ∀ j < k, x j = 0) :
    (P.restrict (Set.Ici k) (isInterval_Ici k)).partitionNorm x = P.partitionNorm x := by
  refine partitionNorm_restrict_eq P (Set.Ici k) (isInterval_Ici k) x fun I hI ↦ ?_
  have hI1 : IsInterval (I ∩ Set.Ici k) :=
    isInterval_inter (P.isInterval_mem I hI) (isInterval_Ici k)
  have hI2 : IsInterval (I ∩ Set.Iio k) :=
    isInterval_inter (P.isInterval_mem I hI) (isInterval_Iio k)
  have hdisj : Disjoint (I ∩ Set.Ici k) (I ∩ Set.Iio k) := by
    rw [Set.disjoint_left]
    intro m hm1 hm2
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio] at hm1 hm2
    omega
  have hunion : (I ∩ Set.Ici k) ∪ (I ∩ Set.Iio k) = I := by
    ext m
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      rcases lt_or_ge m k with hlt | hge
      · exact Or.inr ⟨hm, hlt⟩
      · exact Or.inl ⟨hm, hge⟩
  have hzero : x.segmentSum (I ∩ Set.Iio k) = 0 :=
    segmentSum_eq_zero_of_disjoint_support x fun m hm ↦ hL m hm.2
  have hI' : IsInterval ((I ∩ Set.Ici k) ∪ (I ∩ Set.Iio k)) := by
    rw [hunion]
    exact P.isInterval_mem I hI
  have hsum := segmentSum_union_disjoint x hI1 hI2 hI' hdisj
  linarith [congrArg x.segmentSum hunion]

private lemma partitionNorm_restrict_Iic {x : SegmentJamesSpace} {P : SeqPartition} {k : ℕ}
    (hR : ∀ j > k, x j = 0) :
    (P.restrict (Set.Iic k) (isInterval_Iic k)).partitionNorm x = P.partitionNorm x := by
  refine partitionNorm_restrict_eq P (Set.Iic k) (isInterval_Iic k) x fun I hI ↦ ?_
  have hI1 : IsInterval (I ∩ Set.Iic k) :=
    isInterval_inter (P.isInterval_mem I hI) (isInterval_Iic k)
  have hI2 : IsInterval (I ∩ Set.Ioi k) :=
    isInterval_inter (P.isInterval_mem I hI) (isInterval_Ioi k)
  have hdisj : Disjoint (I ∩ Set.Iic k) (I ∩ Set.Ioi k) := by
    rw [Set.disjoint_left]
    intro m hm1 hm2
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi] at hm1 hm2
    omega
  have hunion : (I ∩ Set.Iic k) ∪ (I ∩ Set.Ioi k) = I := by
    ext m
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      rcases le_or_gt m k with hle | hgt
      · exact Or.inl ⟨hm, hle⟩
      · exact Or.inr ⟨hm, hgt⟩
  have hzero : x.segmentSum (I ∩ Set.Ioi k) = 0 :=
    segmentSum_eq_zero_of_disjoint_support x fun m hm ↦ hR m hm.2
  have hI' : IsInterval ((I ∩ Set.Iic k) ∪ (I ∩ Set.Ioi k)) := by
    rw [hunion]
    exact P.isInterval_mem I hI
  have hsum := segmentSum_union_disjoint x hI1 hI2 hI' hdisj
  linarith [congrArg x.segmentSum hunion]

private lemma singleton_mem_of_right_sub {x : SegmentJamesSpace} {P : SeqPartition} {k : ℕ}
    (hnorm : P.partitionNorm x = ‖x‖) (hsub : ∀ I ∈ P.segments, k ∈ I → I ⊆ Set.Ici k)
    (hprod : ∀ I ∈ P.segments, k ∈ I → I ≠ {k} →
      x k * x.segmentSum (I ∩ Set.Ioi k) ≤ 0) :
    ∃ Q : SeqPartition, Q.partitionNorm x = ‖x‖ ∧ {k} ∈ Q.segments := by
  by_cases hk : ∀ I ∈ P.segments, k ∉ I
  · exact ⟨P.insertSingleton k hk, partitionNorm_insertSingleton_eq hk hnorm, Set.mem_insert _ _⟩
  · push Not at hk
    rcases hk with ⟨I₀, hI₀, hkI₀⟩
    by_cases hI₀eq : I₀ = {k}
    · exact ⟨P, hnorm, hI₀eq ▸ hI₀⟩
    · have hI₀sub : I₀ ⊆ Set.Ici k := hsub I₀ hI₀ hkI₀
      have hne_diff : (I₀ \ {k}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hI₀eq (Subset.antisymm hemp (Set.singleton_subset_iff.mpr hkI₀))
      rcases hne_diff with ⟨u, huI₀, huk⟩
      have hu_ge : k ≤ u := hI₀sub huI₀
      have huk_gt : k < u := lt_of_le_of_ne hu_ge (Ne.symm huk)
      let I₂ : Set ℕ := I₀ ∩ Set.Ioi k
      have hI₂ : IsInterval I₂ := isInterval_inter (P.isInterval_mem I₀ hI₀) (isInterval_Ioi k)
      have hne₂ : I₂.Nonempty := ⟨u, huI₀, huk_gt⟩
      have hdisj : Disjoint {k} I₂ := Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl k h.2
      have hunion : {k} ∪ I₂ = I₀ := by
        ext m
        simp only [Set.mem_union, Set.mem_singleton_iff, I₂, Set.mem_inter_iff, Set.mem_Ioi]
        constructor
        · rintro (rfl | ⟨hm, _⟩)
          · exact hkI₀
          · exact hm
        · intro hm
          have hm_ge : k ≤ m := hI₀sub hm
          rcases eq_or_lt_of_le hm_ge with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hm, hlt⟩
      have hprod' : x.segmentSum {k} * x.segmentSum I₂ ≤ 0 := by
        rw [segmentSum_singleton]
        exact hprod I₀ hI₀ hkI₀ hI₀eq
      exact ⟨P.replaceOneByTwo I₀ {k} I₂ hI₀ (isInterval_singleton k) hI₂ ⟨k, rfl⟩ hne₂ hdisj
          hunion,
        partitionNorm_replaceOneByTwo_eq hI₀ (isInterval_singleton k) hI₂ ⟨k, rfl⟩ hne₂ hdisj
          hunion hprod' hnorm,
        Set.mem_insert _ _⟩

private lemma singleton_mem_of_left_sub {x : SegmentJamesSpace} {P : SeqPartition} {k : ℕ}
    (hnorm : P.partitionNorm x = ‖x‖) (hsub : ∀ J ∈ P.segments, k ∈ J → J ⊆ Set.Iic k)
    (hprod : ∀ J ∈ P.segments, k ∈ J → J ≠ {k} →
      x.segmentSum (J ∩ Set.Iio k) * x k ≤ 0) :
    ∃ Q : SeqPartition, Q.partitionNorm x = ‖x‖ ∧ {k} ∈ Q.segments := by
  by_cases hk : ∀ J ∈ P.segments, k ∉ J
  · exact ⟨P.insertSingleton k hk, partitionNorm_insertSingleton_eq hk hnorm, Set.mem_insert _ _⟩
  · push Not at hk
    rcases hk with ⟨J₀, hJ₀, hkJ₀⟩
    by_cases hJ₀eq : J₀ = {k}
    · exact ⟨P, hnorm, hJ₀eq ▸ hJ₀⟩
    · have hJ₀sub : J₀ ⊆ Set.Iic k := hsub J₀ hJ₀ hkJ₀
      have hne_diff : (J₀ \ {k}).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact hJ₀eq (Subset.antisymm hemp (Set.singleton_subset_iff.mpr hkJ₀))
      rcases hne_diff with ⟨u, huJ₀, huk⟩
      have hu_le : u ≤ k := hJ₀sub huJ₀
      have huk_lt : u < k := lt_of_le_of_ne hu_le huk
      let J₁ : Set ℕ := J₀ ∩ Set.Iio k
      have hJ₁ : IsInterval J₁ := isInterval_inter (P.isInterval_mem J₀ hJ₀) (isInterval_Iio k)
      have hne₁ : J₁.Nonempty := ⟨u, huJ₀, huk_lt⟩
      have hdisj : Disjoint J₁ {k} := Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl k h.2
      have hunion : J₁ ∪ {k} = J₀ := by
        ext m
        simp only [Set.mem_union, J₁, Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff]
        constructor
        · rintro (⟨hm, _⟩ | rfl)
          · exact hm
          · exact hkJ₀
        · intro hm
          have hm_le : m ≤ k := hJ₀sub hm
          rcases lt_or_eq_of_le hm_le with hlt | rfl
          · exact Or.inl ⟨hm, hlt⟩
          · exact Or.inr rfl
      have hprod' : x.segmentSum J₁ * x.segmentSum {k} ≤ 0 := by
        rw [segmentSum_singleton]
        exact hprod J₀ hJ₀ hkJ₀ hJ₀eq
      exact ⟨P.replaceOneByTwo J₀ J₁ {k} hJ₀ hJ₁ (isInterval_singleton k) hne₁ ⟨k, rfl⟩ hdisj
          hunion,
        partitionNorm_replaceOneByTwo_eq hJ₀ hJ₁ (isInterval_singleton k) hne₁ ⟨k, rfl⟩ hdisj
          hunion hprod' hnorm,
        Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩

private lemma exists_normingPartition_singleton_mem {x : SegmentJamesSpace}
    (hx : x.IsSeparated) (k : ℕ) :
    ∃ P : SeqPartition, P.partitionNorm x = ‖x‖ ∧ {k} ∈ P.segments := by
  by_cases hL : ∀ j < k, x j = 0
  · by_cases hR : ∀ j > k, x j = 0
    · refine ⟨SeqPartition.singletons, ?_, ⟨k, rfl⟩⟩
      have hx_eq : x = x k • basisVec k := by
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp only [smul_apply, basisVec_apply, hjk, ↓reduceIte, mul_zero]
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · exact hL j hlt
          · exact hR j hgt
      change x.partitionNorm SeqPartition.singletons = ‖x‖
      rw [partitionNorm_singletons, l2Norm_def]
      have htsum : (∑' n : ℕ, (x n) ^ 2) = (x k) ^ 2 := by
        refine tsum_eq_single k fun j hjk ↦ ?_
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · simp [hL j hlt]
        · simp [hR j hgt]
      rw [htsum, Real.sqrt_sq_eq_abs]
      conv_rhs => rw [hx_eq, norm_smul, Real.norm_eq_abs, norm_basisVec, mul_one]
    · push Not at hR
      rcases hR with ⟨b, hbgt, hb⟩
      by_cases hxk : x k = 0
      · obtain ⟨P, hP⟩ := exists_normingPartition x
        refine singleton_mem_of_right_sub ((partitionNorm_restrict_Ici hL).trans hP) ?_ ?_
        · rintro I ⟨I₀, _, rfl, _⟩ _
          exact Set.inter_subset_right
        · intro I _ _ _
          rw [hxk, zero_mul]
      · have hkr : k ∈ x.range := ⟨k, k, hxk, hxk, le_rfl, le_rfl⟩
        have hk1r : k + 1 ∈ x.range := ⟨k, b, hxk, hb, Nat.le_succ k, hbgt⟩
        obtain ⟨P₂, hP₂, hsep₂⟩ := hx k hkr (k + 1) hk1r (Nat.ne_of_lt (Nat.lt_succ_self k))
        refine singleton_mem_of_right_sub ((partitionNorm_restrict_Ici hL).trans hP₂) ?_ ?_
        · rintro I ⟨I₀, _, rfl, _⟩ _
          exact Set.inter_subset_right
        · rintro I ⟨I₀, hI₀, rfl, _⟩ hkI hne
          exfalso
          apply hne
          rcases SeqPartition.subset_Iic_or_Ici_of_separates hsep₂ hI₀ with hI₀sub | hI₀sub
          · ext m
            simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_singleton_iff]
            exact ⟨fun ⟨hm1, hm2⟩ ↦ le_antisymm (hI₀sub hm1) hm2,
              fun h ↦ ⟨h ▸ hkI.1, h ▸ le_rfl⟩⟩
          · have hle : k + 1 ≤ k := hI₀sub hkI.1
            omega
  · push Not at hL
    rcases hL with ⟨a, halt, ha⟩
    by_cases hR : ∀ j > k, x j = 0
    · by_cases hxk : x k = 0
      · obtain ⟨P, hP⟩ := exists_normingPartition x
        refine singleton_mem_of_left_sub ((partitionNorm_restrict_Iic hR).trans hP) ?_ ?_
        · rintro J ⟨J₀, _, rfl, _⟩ _
          exact Set.inter_subset_right
        · intro J _ _ _
          rw [hxk, mul_zero]
      · have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le a) halt
        have hk1eq : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
        have hk1r : k - 1 ∈ x.range := ⟨a, k, ha, hxk, by omega, Nat.sub_le k 1⟩
        have hkr : k ∈ x.range := ⟨k, k, hxk, hxk, le_rfl, le_rfl⟩
        obtain ⟨P₁, hP₁, hsep₁⟩ := hx (k - 1) hk1r k hkr (by omega)
        have hsep₁' : P₁.Separates (k - 1) ((k - 1) + 1) := hk1eq.symm ▸ hsep₁
        refine singleton_mem_of_left_sub ((partitionNorm_restrict_Iic hR).trans hP₁) ?_ ?_
        · rintro J ⟨J₀, _, rfl, _⟩ _
          exact Set.inter_subset_right
        · rintro J ⟨J₀, hJ₀, rfl, _⟩ hkJ hne
          exfalso
          apply hne
          have hk_mem : k ∈ J₀ := hkJ.1
          rcases SeqPartition.subset_Iic_or_Ici_of_separates hsep₁' hJ₀ with hJ₀sub | hJ₀sub
          · have hle : k ≤ k - 1 := hJ₀sub hk_mem
            omega
          · ext m
            simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff]
            exact ⟨fun ⟨hm1, hm2⟩ ↦ le_antisymm hm2 (hk1eq ▸ hJ₀sub hm1),
              fun h ↦ ⟨h ▸ hk_mem, h ▸ le_rfl⟩⟩
    · push Not at hR
      rcases hR with ⟨b, hbgt, hb⟩
      by_cases hxk : x k = 0
      · have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le a) halt
        have hk1r : k - 1 ∈ x.range := ⟨a, b, ha, hb, by omega, by omega⟩
        have hk2r : k + 1 ∈ x.range := ⟨a, b, ha, hb, by omega, by omega⟩
        obtain ⟨P₀, hP₀, hsep₀⟩ := hx (k - 1) hk1r (k + 1) hk2r (by omega)
        by_cases hnot : ∀ I ∈ P₀.segments, k ∉ I
        · exact ⟨P₀.insertSingleton k hnot, partitionNorm_insertSingleton_eq hnot hP₀,
            Set.mem_insert _ _⟩
        · push Not at hnot
          rcases hnot with ⟨I₀, hI₀, hkI₀⟩
          by_cases hI₀eq : I₀ = {k}
          · exact ⟨P₀, hP₀, hI₀eq ▸ hI₀⟩
          · by_cases h1 : k - 1 ∈ I₀
            · have h2 : k + 1 ∉ I₀ := fun h2 ↦ hsep₀ I₀ hI₀ ⟨h1, h2⟩
              have hI₀sub : I₀ ⊆ Set.Iic k := by
                intro m hm
                by_contra hmgt
                have hgt : k + 1 ≤ m := Nat.lt_of_not_ge hmgt
                exact h2 ((P₀.isInterval_mem I₀ hI₀) k hkI₀ m hm (k + 1) (Nat.le_succ k) hgt)
              have hne_A : (I₀ \ {k}).Nonempty := by
                by_contra hemp
                rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
                exact hI₀eq (Subset.antisymm hemp (Set.singleton_subset_iff.mpr hkI₀))
              rcases hne_A with ⟨v, hvI₀, hvk⟩
              have hvk_lt : v < k := lt_of_le_of_ne (hI₀sub hvI₀) hvk
              let A : Set ℕ := I₀ ∩ Set.Iio k
              have hA_int : IsInterval A :=
                isInterval_inter (P₀.isInterval_mem I₀ hI₀) (isInterval_Iio k)
              have hA_ne : A.Nonempty := ⟨v, hvI₀, hvk_lt⟩
              have hdisj : Disjoint A {k} :=
                Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl k h.2
              have hunion : A ∪ {k} = I₀ := by
                ext m
                simp only [Set.mem_union, A, Set.mem_inter_iff, Set.mem_Iio,
                  Set.mem_singleton_iff]
                constructor
                · rintro (⟨hm, _⟩ | rfl)
                  · exact hm
                  · exact hkI₀
                · intro hm
                  have hm_le : m ≤ k := hI₀sub hm
                  rcases lt_or_eq_of_le hm_le with hlt | rfl
                  · exact Or.inl ⟨hm, hlt⟩
                  · exact Or.inr rfl
              have hprod : x.segmentSum A * x.segmentSum {k} ≤ 0 := by
                rw [segmentSum_singleton, hxk, mul_zero]
              exact ⟨P₀.replaceOneByTwo I₀ A {k} hI₀ hA_int (isInterval_singleton k) hA_ne
                  ⟨k, rfl⟩ hdisj hunion,
                partitionNorm_replaceOneByTwo_eq hI₀ hA_int (isInterval_singleton k) hA_ne
                  ⟨k, rfl⟩ hdisj hunion hprod hP₀,
                Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
            · have hI₀sub : I₀ ⊆ Set.Ici k := by
                intro m hm
                by_contra hmlt
                have hlt : m < k := Nat.lt_of_not_ge hmlt
                exact h1 ((P₀.isInterval_mem I₀ hI₀) m hm k hkI₀ (k - 1)
                  (Nat.le_sub_of_add_le hlt) (Nat.sub_le k 1))
              have hne_B : (I₀ \ {k}).Nonempty := by
                by_contra hemp
                rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
                exact hI₀eq (Subset.antisymm hemp (Set.singleton_subset_iff.mpr hkI₀))
              rcases hne_B with ⟨u, huI₀, huk⟩
              have huk_gt : k < u := lt_of_le_of_ne (hI₀sub huI₀) (Ne.symm huk)
              let B : Set ℕ := I₀ ∩ Set.Ioi k
              have hB_int : IsInterval B :=
                isInterval_inter (P₀.isInterval_mem I₀ hI₀) (isInterval_Ioi k)
              have hB_ne : B.Nonempty := ⟨u, huI₀, huk_gt⟩
              have hdisj : Disjoint {k} B :=
                Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl k h.2
              have hunion : {k} ∪ B = I₀ := by
                ext m
                simp only [Set.mem_union, Set.mem_singleton_iff, B, Set.mem_inter_iff,
                  Set.mem_Ioi]
                constructor
                · rintro (rfl | ⟨hm, _⟩)
                  · exact hkI₀
                  · exact hm
                · intro hm
                  have hm_ge : k ≤ m := hI₀sub hm
                  rcases eq_or_lt_of_le hm_ge with rfl | hlt
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hm, hlt⟩
              have hprod : x.segmentSum {k} * x.segmentSum B ≤ 0 := by
                rw [segmentSum_singleton, hxk, zero_mul]
              exact ⟨P₀.replaceOneByTwo I₀ {k} B hI₀ (isInterval_singleton k) hB_int ⟨k, rfl⟩
                  hB_ne hdisj hunion,
                partitionNorm_replaceOneByTwo_eq hI₀ (isInterval_singleton k) hB_int ⟨k, rfl⟩
                  hB_ne hdisj hunion hprod hP₀,
                Set.mem_insert _ _⟩
      · have hkpos : 0 < k := lt_of_le_of_lt (Nat.zero_le a) halt
        have hk1eq : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
        have hk1r : k - 1 ∈ x.range := ⟨a, b, ha, hb, by omega, by omega⟩
        have hkr : k ∈ x.range := ⟨k, k, hxk, hxk, le_rfl, le_rfl⟩
        have hk2r : k + 1 ∈ x.range := ⟨a, b, ha, hb, by omega, by omega⟩
        obtain ⟨P₁, hP₁, hsep₁⟩ := hx (k - 1) hk1r k hkr (by omega)
        obtain ⟨P₂, hP₂, hsep₂⟩ := hx k hkr (k + 1) hk2r (by omega)
        have hsep₁' : P₁.Separates (k - 1) ((k - 1) + 1) := hk1eq.symm ▸ hsep₁
        have hsub₁ : ∀ I ∈ P₁.segments, k ∈ I → I ⊆ Set.Ici k := by
          intro I hI hkI
          rcases SeqPartition.subset_Iic_or_Ici_of_separates hsep₁' hI with h | h
          · have hle : k ≤ k - 1 := h hkI
            omega
          · exact hk1eq ▸ h
        have hsub₂ : ∀ J ∈ P₂.segments, k ∈ J → J ⊆ Set.Iic k := by
          intro J hJ hkJ
          rcases SeqPartition.subset_Iic_or_Ici_of_separates hsep₂ hJ with h | h
          · exact h
          · have hle : k + 1 ≤ k := h hkJ
            omega
        by_cases hk1_not : ∀ I ∈ P₁.segments, k ∉ I
        · exact ⟨P₁.insertSingleton k hk1_not, partitionNorm_insertSingleton_eq hk1_not hP₁,
            Set.mem_insert _ _⟩
        · push Not at hk1_not
          rcases hk1_not with ⟨I₀, hI₀, hkI₀⟩
          by_cases hI₀eq : I₀ = {k}
          · exact ⟨P₁, hP₁, hI₀eq ▸ hI₀⟩
          · by_cases hk2_not : ∀ J ∈ P₂.segments, k ∉ J
            · exact ⟨P₂.insertSingleton k hk2_not, partitionNorm_insertSingleton_eq hk2_not hP₂,
                Set.mem_insert _ _⟩
            · push Not at hk2_not
              rcases hk2_not with ⟨J₀, hJ₀, hkJ₀⟩
              by_cases hJ₀eq : J₀ = {k}
              · exact ⟨P₂, hP₂, hJ₀eq ▸ hJ₀⟩
              · have hI₀sub : I₀ ⊆ Set.Ici k := hsub₁ I₀ hI₀ hkI₀
                have hJ₀sub : J₀ ⊆ Set.Iic k := hsub₂ J₀ hJ₀ hkJ₀
                have hne_I : (I₀ \ {k}).Nonempty := by
                  by_contra hemp
                  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
                  exact hI₀eq (Subset.antisymm hemp (Set.singleton_subset_iff.mpr hkI₀))
                rcases hne_I with ⟨u, huI₀, huk⟩
                have hu_ge : k ≤ u := hI₀sub huI₀
                have huk_gt : k < u := lt_of_le_of_ne hu_ge (Ne.symm huk)
                let B : Set ℕ := I₀ ∩ Set.Ioi k
                have hB_int : IsInterval B :=
                  isInterval_inter (P₁.isInterval_mem I₀ hI₀) (isInterval_Ioi k)
                have hB_ne : B.Nonempty := ⟨u, huI₀, huk_gt⟩
                have hdisj_kB : Disjoint {k} B :=
                  Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl k h.2
                have hunion_I₀ : {k} ∪ B = I₀ := by
                  ext m
                  simp only [Set.mem_union, Set.mem_singleton_iff, B, Set.mem_inter_iff,
                    Set.mem_Ioi]
                  constructor
                  · rintro (rfl | ⟨hm, _⟩)
                    · exact hkI₀
                    · exact hm
                  · intro hm
                    have hm_ge : k ≤ m := hI₀sub hm
                    rcases eq_or_lt_of_le hm_ge with rfl | hlt
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hm, hlt⟩
                by_cases hprodB : x k * x.segmentSum B ≤ 0
                · have hprodB' : x.segmentSum {k} * x.segmentSum B ≤ 0 := by
                    rw [segmentSum_singleton]; exact hprodB
                  exact ⟨P₁.replaceOneByTwo I₀ {k} B hI₀ (isInterval_singleton k) hB_int ⟨k, rfl⟩
                      hB_ne hdisj_kB hunion_I₀,
                    partitionNorm_replaceOneByTwo_eq hI₀ (isInterval_singleton k) hB_int ⟨k, rfl⟩
                      hB_ne hdisj_kB hunion_I₀ hprodB' hP₁,
                    Set.mem_insert _ _⟩
                · have hne_J : (J₀ \ {k}).Nonempty := by
                    by_contra hemp
                    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
                    exact hJ₀eq (Subset.antisymm hemp (Set.singleton_subset_iff.mpr hkJ₀))
                  rcases hne_J with ⟨v, hvJ₀, hvk⟩
                  have hv_le : v ≤ k := hJ₀sub hvJ₀
                  have hvk_lt : v < k := lt_of_le_of_ne hv_le hvk
                  let A : Set ℕ := J₀ ∩ Set.Iio k
                  have hA_int : IsInterval A :=
                    isInterval_inter (P₂.isInterval_mem J₀ hJ₀) (isInterval_Iio k)
                  have hA_ne : A.Nonempty := ⟨v, hvJ₀, hvk_lt⟩
                  have hdisj_Ak : Disjoint A {k} :=
                    Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl k h.2
                  have hunion_J₀ : A ∪ {k} = J₀ := by
                    ext m
                    simp only [Set.mem_union, A, Set.mem_inter_iff, Set.mem_Iio,
                      Set.mem_singleton_iff]
                    constructor
                    · rintro (⟨hm, _⟩ | rfl)
                      · exact hm
                      · exact hkJ₀
                    · intro hm
                      have hm_le : m ≤ k := hJ₀sub hm
                      rcases lt_or_eq_of_le hm_le with hlt | rfl
                      · exact Or.inl ⟨hm, hlt⟩
                      · exact Or.inr rfl
                  by_cases hprodA : x.segmentSum A * x k ≤ 0
                  · have hprodA' : x.segmentSum A * x.segmentSum {k} ≤ 0 := by
                      rw [segmentSum_singleton]; exact hprodA
                    exact ⟨P₂.replaceOneByTwo J₀ A {k} hJ₀ hA_int (isInterval_singleton k) hA_ne
                        ⟨k, rfl⟩ hdisj_Ak hunion_J₀,
                      partitionNorm_replaceOneByTwo_eq hJ₀ hA_int (isInterval_singleton k) hA_ne
                        ⟨k, rfl⟩ hdisj_Ak hunion_J₀ hprodA' hP₂,
                      Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
                  · exfalso
                    push Not at hprodB hprodA
                    have hAB_pos : 0 < x.segmentSum A * x.segmentSum B := by
                      rcases mul_pos_iff.mp hprodB with ⟨hxpos, hBpos⟩ | ⟨hxneg, hBneg⟩
                      · have hApos : 0 < x.segmentSum A := by nlinarith
                        exact mul_pos hApos hBpos
                      · have hAneg : x.segmentSum A < 0 := by nlinarith
                        exact mul_pos_of_neg_of_neg hAneg hBneg
                    have hP₁_split : ∀ K ∈ P₁.segments,
                        K ⊆ Set.Iio k ∨ K = I₀ ∨ (K ⊆ Set.Ici k ∧ K ≠ I₀) := by
                      intro K hK
                      rcases SeqPartition.subset_Iic_or_Ici_of_separates hsep₁' hK with h | h
                      · left
                        intro m hm
                        have hm_le : m ≤ k - 1 := h hm
                        simp only [Set.mem_Iio]
                        omega
                      · have hKsub : K ⊆ Set.Ici k := by
                          intro m hm
                          have hm_ge : (k - 1) + 1 ≤ m := h hm
                          simp only [Set.mem_Ici]
                          omega
                        by_cases hKI : K = I₀
                        · exact Or.inr (Or.inl hKI)
                        · exact Or.inr (Or.inr ⟨hKsub, hKI⟩)
                    have hP₂_split : ∀ K ∈ P₂.segments,
                        (K ⊆ Set.Iic k ∧ K ≠ J₀) ∨ K = J₀ ∨ K ⊆ Set.Ioi k := by
                      intro K hK
                      rcases SeqPartition.subset_Iic_or_Ici_of_separates hsep₂ hK with h | h
                      · by_cases hKJ : K = J₀
                        · exact Or.inr (Or.inl hKJ)
                        · exact Or.inl ⟨h, hKJ⟩
                      · right; right
                        intro m hm
                        have hm_ge : k + 1 ≤ m := h hm
                        simp only [Set.mem_Ioi]
                        omega
                    let L₁ : Set (Set ℕ) := {K ∈ P₁.segments | K ⊆ Set.Iio k}
                    let R₁ : Set (Set ℕ) := {K ∈ P₁.segments | K ⊆ Set.Ici k ∧ K ≠ I₀}
                    let L₂ : Set (Set ℕ) := {K ∈ P₂.segments | K ⊆ Set.Iic k ∧ K ≠ J₀}
                    let R₂ : Set (Set ℕ) := {K ∈ P₂.segments | K ⊆ Set.Ioi k}
                    let Q_split : SeqPartition :=
                      { segments := L₁ ∪ {{k}} ∪ R₂
                        isInterval_mem := by
                          rintro K ((hK | rfl) | hK)
                          · exact P₁.isInterval_mem K hK.1
                          · exact isInterval_singleton k
                          · exact P₂.isInterval_mem K hK.1
                        nonempty_mem := by
                          rintro K ((hK | rfl) | hK)
                          · exact P₁.nonempty_mem K hK.1
                          · exact ⟨k, rfl⟩
                          · exact P₂.nonempty_mem K hK.1
                        pairwiseDisjoint := by
                          rintro K₁ ((h1 | rfl) | h1) K₂ ((h2 | rfl) | h2) hne
                          · exact P₁.pairwiseDisjoint h1.1 h2.1 hne
                          · exact Set.disjoint_singleton_right.mpr fun hkK ↦ lt_irrefl k (h1.2 hkK)
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hlt : m < k := h1.2 hm1
                            have hgt : k < m := h2.2 hm2
                            omega
                          · exact Set.disjoint_singleton_left.mpr fun hkK ↦ lt_irrefl k (h2.2 hkK)
                          · exact False.elim (hne rfl)
                          · exact Set.disjoint_singleton_left.mpr fun hkK ↦ lt_irrefl k (h2.2 hkK)
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hgt : k < m := h1.2 hm1
                            have hlt : m < k := h2.2 hm2
                            omega
                          · exact Set.disjoint_singleton_right.mpr fun hkK ↦ lt_irrefl k (h1.2 hkK)
                          · exact P₂.pairwiseDisjoint h1.1 h2.1 hne }
                    let Q_merge : SeqPartition :=
                      { segments := L₂ ∪ {J₀ ∪ I₀} ∪ R₁
                        isInterval_mem := by
                          rintro K ((hK | rfl) | hK)
                          · exact P₂.isInterval_mem K hK.1
                          · exact isInterval_union_of_max_eq_min
                              (P₂.isInterval_mem J₀ hJ₀) (P₁.isInterval_mem I₀ hI₀)
                              hkJ₀ (fun _ h ↦ hJ₀sub h) hkI₀ (fun _ h ↦ hI₀sub h)
                          · exact P₁.isInterval_mem K hK.1
                        nonempty_mem := by
                          rintro K ((hK | rfl) | hK)
                          · exact P₂.nonempty_mem K hK.1
                          · exact ⟨k, Or.inl hkJ₀⟩
                          · exact P₁.nonempty_mem K hK.1
                        pairwiseDisjoint := by
                          rintro K₁ ((h1 | rfl) | h1) K₂ ((h2 | rfl) | h2) hne
                          · exact P₂.pairwiseDisjoint h1.1 h2.1 hne
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hm_le : m ≤ k := h1.2.1 hm1
                            rcases hm2 with hmJ₀ | hmI₀
                            · exact Set.disjoint_left.mp (P₂.pairwiseDisjoint h1.1 hJ₀ h1.2.2)
                                hm1 hmJ₀
                            · have hm_ge : k ≤ m := hI₀sub hmI₀
                              obtain rfl : m = k := le_antisymm hm_le hm_ge
                              exact Set.disjoint_left.mp (P₂.pairwiseDisjoint h1.1 hJ₀ h1.2.2)
                                hm1 hkJ₀
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hm_le : m ≤ k := h1.2.1 hm1
                            have hm_ge : k ≤ m := h2.2.1 hm2
                            obtain rfl : m = k := le_antisymm hm_le hm_ge
                            exact Set.disjoint_left.mp (P₂.pairwiseDisjoint h1.1 hJ₀ h1.2.2)
                              hm1 hkJ₀
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hm_le : m ≤ k := h2.2.1 hm2
                            rcases hm1 with hmJ₀ | hmI₀
                            · exact Set.disjoint_left.mp (P₂.pairwiseDisjoint h2.1 hJ₀ h2.2.2)
                                hm2 hmJ₀
                            · have hm_ge : k ≤ m := hI₀sub hmI₀
                              obtain rfl : m = k := le_antisymm hm_le hm_ge
                              exact Set.disjoint_left.mp (P₂.pairwiseDisjoint h2.1 hJ₀ h2.2.2)
                                hm2 hkJ₀
                          · exact False.elim (hne rfl)
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hm_ge : k ≤ m := h2.2.1 hm2
                            rcases hm1 with hmJ₀ | hmI₀
                            · have hm_le : m ≤ k := hJ₀sub hmJ₀
                              obtain rfl : m = k := le_antisymm hm_le hm_ge
                              exact Set.disjoint_left.mp (P₁.pairwiseDisjoint h2.1 hI₀ h2.2.2)
                                hm2 hkI₀
                            · exact Set.disjoint_left.mp (P₁.pairwiseDisjoint h2.1 hI₀ h2.2.2)
                                hm2 hmI₀
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hm_ge : k ≤ m := h1.2.1 hm1
                            have hm_le : m ≤ k := h2.2.1 hm2
                            obtain rfl : m = k := le_antisymm hm_le hm_ge
                            exact Set.disjoint_left.mp (P₂.pairwiseDisjoint h2.1 hJ₀ h2.2.2)
                              hm2 hkJ₀
                          · rw [Set.disjoint_left]
                            intro m hm1 hm2
                            have hm_ge : k ≤ m := h1.2.1 hm1
                            rcases hm2 with hmJ₀ | hmI₀
                            · have hm_le : m ≤ k := hJ₀sub hmJ₀
                              obtain rfl : m = k := le_antisymm hm_le hm_ge
                              exact Set.disjoint_left.mp (P₁.pairwiseDisjoint h1.1 hI₀ h1.2.2)
                                hm1 hkI₀
                            · exact Set.disjoint_left.mp (P₁.pairwiseDisjoint h1.1 hI₀ h1.2.2)
                                hm1 hmI₀
                          · exact P₁.pairwiseDisjoint h1.1 h2.1 hne }
                    have hP₁_eq : P₁.segments = L₁ ∪ {I₀} ∪ R₁ := by
                      ext K
                      simp only [Set.mem_union, Set.mem_singleton_iff, L₁, R₁, Set.mem_sep_iff]
                      constructor
                      · intro hK
                        rcases hP₁_split K hK with h1 | rfl | ⟨h2, h3⟩
                        · exact Or.inl (Or.inl ⟨hK, h1⟩)
                        · exact Or.inl (Or.inr rfl)
                        · exact Or.inr ⟨hK, h2, h3⟩
                      · rintro ((⟨hK, _⟩ | rfl) | ⟨hK, _, _⟩)
                        · exact hK
                        · exact hI₀
                        · exact hK
                    have hP₂_eq : P₂.segments = L₂ ∪ {J₀} ∪ R₂ := by
                      ext K
                      simp only [Set.mem_union, Set.mem_singleton_iff, L₂, R₂, Set.mem_sep_iff]
                      constructor
                      · intro hK
                        rcases hP₂_split K hK with ⟨h1, h2⟩ | rfl | h3
                        · exact Or.inl (Or.inl ⟨hK, h1, h2⟩)
                        · exact Or.inl (Or.inr rfl)
                        · exact Or.inr ⟨hK, h3⟩
                      · rintro ((⟨hK, _, _⟩ | rfl) | ⟨hK, _⟩)
                        · exact hK
                        · exact hJ₀
                        · exact hK
                    have hL₁I₀ : Disjoint L₁ {I₀} :=
                      Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl k (h.2 hkI₀)
                    have hL₁R₁ : Disjoint L₁ R₁ := by
                      rw [Set.disjoint_left]
                      intro K h1 h2
                      rcases P₁.nonempty_mem K h1.1 with ⟨m, hm⟩
                      have hlt : m < k := h1.2 hm
                      have hge : k ≤ m := h2.2.1 hm
                      omega
                    have hI₀R₁ : Disjoint {I₀} R₁ :=
                      Set.disjoint_singleton_left.mpr fun h ↦ h.2.2 rfl
                    have hL₂J₀ : Disjoint L₂ {J₀} :=
                      Set.disjoint_singleton_right.mpr fun h ↦ h.2.2 rfl
                    have hL₂R₂ : Disjoint L₂ R₂ := by
                      rw [Set.disjoint_left]
                      intro K h1 h2
                      rcases P₂.nonempty_mem K h1.1 with ⟨m, hm⟩
                      have hle : m ≤ k := h1.2.1 hm
                      have hgt : k < m := h2.2 hm
                      omega
                    have hJ₀R₂ : Disjoint {J₀} R₂ :=
                      Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl k (h.2 hkJ₀)
                    have hL₁k : Disjoint L₁ {{k}} :=
                      Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl k (h.2 rfl)
                    have hL₁R₂ : Disjoint L₁ R₂ := by
                      rw [Set.disjoint_left]
                      intro K h1 h2
                      rcases P₁.nonempty_mem K h1.1 with ⟨m, hm⟩
                      have hlt : m < k := h1.2 hm
                      have hgt : k < m := h2.2 hm
                      omega
                    have hkR₂ : Disjoint {{k}} R₂ :=
                      Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl k (h.2 rfl)
                    have hL₂JI : Disjoint L₂ {J₀ ∪ I₀} :=
                      Set.disjoint_singleton_right.mpr fun h ↦
                        absurd (h.2.1 (Or.inr huI₀)) (not_le_of_gt huk_gt)
                    have hL₂R₁ : Disjoint L₂ R₁ := by
                      rw [Set.disjoint_left]
                      intro K h1 h2
                      rcases P₂.nonempty_mem K h1.1 with ⟨m, hm⟩
                      have hle : m ≤ k := h1.2.1 hm
                      have hge : k ≤ m := h2.2.1 hm
                      have hmk : m = k := le_antisymm hle hge
                      exact h1.2.2 (P₂.pairwiseDisjoint.eq h1.1 hJ₀
                        (Set.not_disjoint_iff.mpr ⟨k, hmk ▸ hm, hkJ₀⟩))
                    have hJIR₁ : Disjoint {J₀ ∪ I₀} R₁ :=
                      Set.disjoint_singleton_left.mpr fun h ↦
                        absurd (h.2.1 (Or.inl hvJ₀)) (not_le_of_gt hvk_lt)
                    have hP₁_sq : ‖x‖ ^ 2 =
                        (∑' K : L₁, (x.segmentSum K.1) ^ 2) + (x.segmentSum I₀) ^ 2 +
                          (∑' K : R₁, (x.segmentSum K.1) ^ 2) := by
                      rw [← hP₁, partitionNorm_sq,
                        congrArg (fun S : Set (Set ℕ) ↦ ∑' K : S, (x.segmentSum K.1) ^ 2) hP₁_eq,
                        tsum_sq_partition_union₃ x P₁ L₁ {I₀} R₁
                          (fun _ h ↦ h.1) (Set.singleton_subset_iff.mpr hI₀) (fun _ h ↦ h.1)
                          hL₁I₀ hL₁R₁ hI₀R₁,
                        tsum_sq_singleton]
                    have hP₂_sq : ‖x‖ ^ 2 =
                        (∑' K : L₂, (x.segmentSum K.1) ^ 2) + (x.segmentSum J₀) ^ 2 +
                          (∑' K : R₂, (x.segmentSum K.1) ^ 2) := by
                      rw [← hP₂, partitionNorm_sq,
                        congrArg (fun S : Set (Set ℕ) ↦ ∑' K : S, (x.segmentSum K.1) ^ 2) hP₂_eq,
                        tsum_sq_partition_union₃ x P₂ L₂ {J₀} R₂
                          (fun _ h ↦ h.1) (Set.singleton_subset_iff.mpr hJ₀) (fun _ h ↦ h.1)
                          hL₂J₀ hL₂R₂ hJ₀R₂,
                        tsum_sq_singleton]
                    have hQs_sq : Q_split.partitionNorm x ^ 2 =
                        (∑' K : L₁, (x.segmentSum K.1) ^ 2) + (x k) ^ 2 +
                          (∑' K : R₂, (x.segmentSum K.1) ^ 2) := by
                      rw [partitionNorm_sq,
                        tsum_sq_partition_union₃ x Q_split L₁ {{k}} R₂
                          (fun _ h ↦ Set.mem_union_left _ (Set.mem_union_left _ h))
                          (Set.singleton_subset_iff.mpr
                            (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
                          (fun _ h ↦ Set.mem_union_right _ h)
                          hL₁k hL₁R₂ hkR₂,
                        tsum_sq_singleton, segmentSum_singleton]
                    have hQm_sq : Q_merge.partitionNorm x ^ 2 =
                        (∑' K : L₂, (x.segmentSum K.1) ^ 2) + (x.segmentSum (J₀ ∪ I₀)) ^ 2 +
                          (∑' K : R₁, (x.segmentSum K.1) ^ 2) := by
                      rw [partitionNorm_sq,
                        tsum_sq_partition_union₃ x Q_merge L₂ {J₀ ∪ I₀} R₁
                          (fun _ h ↦ Set.mem_union_left _ (Set.mem_union_left _ h))
                          (Set.singleton_subset_iff.mpr
                            (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
                          (fun _ h ↦ Set.mem_union_right _ h)
                          hL₂JI hL₂R₁ hJIR₁,
                        tsum_sq_singleton]
                    have hsum_I₀ : x.segmentSum I₀ = x k + x.segmentSum B := by
                      rw [← hunion_I₀, segmentSum_union_disjoint x (isInterval_singleton k) hB_int
                        (hunion_I₀ ▸ P₁.isInterval_mem I₀ hI₀) hdisj_kB, segmentSum_singleton]
                    have hsum_J₀ : x.segmentSum J₀ = x.segmentSum A + x k := by
                      rw [← hunion_J₀, segmentSum_union_disjoint x hA_int (isInterval_singleton k)
                        (hunion_J₀ ▸ P₂.isInterval_mem J₀ hJ₀) hdisj_Ak, segmentSum_singleton]
                    have hdisj_J₀B : Disjoint J₀ B := by
                      rw [Set.disjoint_left]
                      intro m hmJ hmB
                      have hle : m ≤ k := hJ₀sub hmJ
                      have hgt : k < m := hmB.2
                      omega
                    have hunion_JI : J₀ ∪ B = J₀ ∪ I₀ := by
                      rw [← hunion_I₀, ← Set.union_assoc,
                        Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hkJ₀)]
                    have hsum_JI : x.segmentSum (J₀ ∪ I₀) =
                        x.segmentSum A + x k + x.segmentSum B := by
                      rw [← hunion_JI]
                      have h := segmentSum_union_disjoint x (P₂.isInterval_mem J₀ hJ₀) hB_int
                        (hunion_JI ▸ Q_merge.isInterval_mem (J₀ ∪ I₀) (Or.inl (Or.inr rfl)))
                        hdisj_J₀B
                      rw [hsum_J₀] at h
                      exact h
                    have h1 : Q_split.partitionNorm x ^ 2 ≤ ‖x‖ ^ 2 :=
                      pow_le_pow_left₀ (partitionNorm_nonneg x _) (partitionNorm_le_norm x _) 2
                    have h2 : Q_merge.partitionNorm x ^ 2 ≤ ‖x‖ ^ 2 :=
                      pow_le_pow_left₀ (partitionNorm_nonneg x _) (partitionNorm_le_norm x _) 2
                    have halg : (x k) ^ 2 + (x.segmentSum A + x k + x.segmentSum B) ^ 2 =
                        (x k + x.segmentSum B) ^ 2 + (x.segmentSum A + x k) ^ 2 +
                          2 * (x.segmentSum A * x.segmentSum B) := by ring
                    rw [hQs_sq] at h1
                    rw [hQm_sq, hsum_JI] at h2
                    rw [hsum_I₀] at hP₁_sq
                    rw [hsum_J₀] at hP₂_sq
                    linarith [hP₁_sq, hP₂_sq, halg, hAB_pos, h1, h2]

private lemma exists_normingPartition_prefix_singletons {x : SegmentJamesSpace}
    (hx : x.IsSeparated) (N : ℕ) :
    ∃ P : SeqPartition, P.partitionNorm x = ‖x‖ ∧ ∀ k ≤ N, {k} ∈ P.segments := by
  induction N with
  | zero =>
    obtain ⟨P, hnorm, hk⟩ := exists_normingPartition_singleton_mem hx 0
    refine ⟨P, hnorm, fun k hk0 ↦ ?_⟩
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk0
    exact hk
  | succ N ih =>
    obtain ⟨Q, hQnorm, hQpref⟩ := ih
    obtain ⟨P, hPnorm, hPmem⟩ := exists_normingPartition_singleton_mem hx (N + 1)
    have hsepQ : Q.Separates N (N + 1) := by
      intro I hI ⟨hN, hN1⟩
      have hNI : I = {N} := by
        by_contra hne
        exact Set.disjoint_left.mp (Q.pairwiseDisjoint hI (hQpref N le_rfl) hne) hN rfl
      rw [hNI, Set.mem_singleton_iff] at hN1
      omega
    have hsepP : P.Separates N (N + 1) := by
      intro I hI ⟨hN, hN1⟩
      have hNI : I = {N + 1} := by
        by_contra hne
        exact Set.disjoint_left.mp (P.pairwiseDisjoint hI hPmem hne) hN1 rfl
      rw [hNI, Set.mem_singleton_iff] at hN
      omega
    refine ⟨SeqPartition.glueCut Q P N, partitionNorm_glueCut hsepQ hsepP hQnorm hPnorm,
      fun k hk ↦ ?_⟩
    rcases Nat.le_succ_iff.mp hk with hkN | rfl
    · exact Or.inl ⟨hQpref k hkN, Set.singleton_subset_iff.mpr hkN⟩
    · exact Or.inr ⟨hPmem, Set.singleton_subset_iff.mpr (le_rfl : N + 1 ≤ N + 1)⟩

/-- If `x : SegmentJamesSpace` is separated, then its $\ell^2$ norm equals its James norm. -/
theorem l2Norm_eq_norm_of_isSeparated {x : SegmentJamesSpace} (hx : x.IsSeparated) :
    x.l2Norm = ‖x‖ := by
  classical
  refine le_antisymm (l2Norm_le_norm x) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases Metric.mem_closure_range_iff.mp (JamesTree.denseRange_ofFinsupp x.toJamesTree) ε hε with
    ⟨f, hf⟩
  rw [dist_eq_norm, norm_sub_rev] at hf
  let y_tree := JamesTree.restrictSubtree DyadicTree.leftBranch
    DyadicTree.isCompleteSubtree_leftBranch (JamesTree.ofFinsupp f)
  have hy_sub : Function.support y_tree ⊆ DyadicTree.leftBranch := by
    intro u hu
    by_contra huL
    exact hu (JamesTree.restrictSubtree_apply_of_notMem
      DyadicTree.isCompleteSubtree_leftBranch _ huL)
  let y : SegmentJamesSpace := ⟨y_tree, hy_sub⟩
  have hxy_norm : ‖x - y‖ ≤ ε := by
    rw [← norm_toJamesTree, toJamesTree_sub, norm_sub_rev]
    have hsub : y_tree - x.toJamesTree =
        JamesTree.restrictSubtree DyadicTree.leftBranch DyadicTree.isCompleteSubtree_leftBranch
          (JamesTree.ofFinsupp f - x.toJamesTree) := by
      rw [map_sub, JamesTree.restrictSubtree_of_support_subset
        DyadicTree.isCompleteSubtree_leftBranch x.support_subset]
    rw [hsub]
    exact (JamesTree.norm_restrictSubtree_le DyadicTree.leftBranch
      DyadicTree.isCompleteSubtree_leftBranch _).trans hf.le
  let M : ℕ := f.support.sup DyadicTree.depth
  have hy_zero : ∀ n ≥ M + 1, y n = 0 := by
    intro n hn
    change y_tree (DyadicTree.leftNode n) = 0
    rw [JamesTree.restrictSubtree_apply_of_mem DyadicTree.isCompleteSubtree_leftBranch _
      (DyadicTree.leftNode_mem_leftBranch n), JamesTree.ofFinsupp_apply]
    by_contra hne
    have hmem : DyadicTree.leftNode n ∈ f.support := Finsupp.mem_support_iff.mpr hne
    have hle : (DyadicTree.leftNode n).depth ≤ M := Finset.le_sup hmem
    rw [DyadicTree.depth_leftNode] at hle
    omega
  obtain ⟨Q, hQnorm, hQpref⟩ := exists_normingPartition_prefix_singletons hx M
  have hsepQ : Q.Separates M (M + 1) := by
    intro I hI ⟨hM, hM1⟩
    have hMI : I = {M} := by
      by_contra hne
      exact Set.disjoint_left.mp (Q.pairwiseDisjoint hI (hQpref M le_rfl) hne) hM rfl
    rw [hMI, Set.mem_singleton_iff] at hM1
    omega
  let L : Set (Set ℕ) := {I ∈ Q.segments | I ⊆ Set.Iic M}
  let R : Set (Set ℕ) := {I ∈ Q.segments | I ⊆ Set.Ici (M + 1)}
  have hunion : Q.segments = L ∪ R := by
    ext I
    simp only [Set.mem_union, L, R, Set.mem_sep_iff]
    constructor
    · intro hI
      rcases SeqPartition.subset_Iic_or_Ici_of_separates hsepQ hI with h | h
      · exact Or.inl ⟨hI, h⟩
      · exact Or.inr ⟨hI, h⟩
    · rintro (⟨hI, _⟩ | ⟨hI, _⟩) <;> exact hI
  have hQsq : ‖x‖ ^ 2 =
      (∑' I : L, (x.segmentSum I.1) ^ 2) + (∑' I : R, (x.segmentSum I.1) ^ 2) := by
    rw [← hQnorm, partitionNorm_sq,
      congrArg (fun S : Set (Set ℕ) ↦ ∑' I : S, (x.segmentSum I.1) ^ 2) hunion]
    exact tsum_sq_partition_union x Q L R (fun _ h ↦ h.1) (fun _ h ↦ h.1)
      (SeqPartition.glueCut_disjoint Q Q M)
  let eL : Fin (M + 1) ≃ L :=
    { toFun := fun k ↦ ⟨{k.1}, ⟨hQpref k.1 (Nat.lt_succ_iff.mp k.2),
        Set.singleton_subset_iff.mpr (Nat.lt_succ_iff.mp k.2)⟩⟩
      invFun := fun I ↦ ⟨Classical.choose (Q.nonempty_mem I.1 I.2.1),
        Nat.lt_succ_iff.mpr (I.2.2 (Classical.choose_spec (Q.nonempty_mem I.1 I.2.1)))⟩
      left_inv := fun k ↦ by
        ext
        exact Classical.choose_spec (Q.nonempty_mem ({k.1} : Set ℕ)
          (hQpref k.1 (Nat.lt_succ_iff.mp k.2)))
      right_inv := fun I ↦ by
        apply Subtype.ext
        set c := Classical.choose (Q.nonempty_mem I.1 I.2.1)
        have hcI : c ∈ I.1 := Classical.choose_spec (Q.nonempty_mem I.1 I.2.1)
        have hcM : c ≤ M := I.2.2 hcI
        by_contra hne
        exact Set.disjoint_left.mp (Q.pairwiseDisjoint (hQpref c hcM) I.2.1 hne) rfl hcI }
  have hL_le : (∑' I : L, (x.segmentSum I.1) ^ 2) ≤ x.l2Norm ^ 2 := by
    rw [← eL.tsum_eq, tsum_fintype, l2Norm_sq]
    have hsum_eq : (∑ k : Fin (M + 1), (x.segmentSum (eL k).1) ^ 2) =
        ∑ k ∈ Finset.range (M + 1), (x k) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [eL]
    rw [hsum_eq]
    exact (summable_sq_coord x).sum_le_tsum (Finset.range (M + 1)) (fun _ _ ↦ sq_nonneg _)
  have hR_eq : (∑' I : R, (x.segmentSum I.1) ^ 2) =
      ∑' I : R, ((x - y).segmentSum I.1) ^ 2 := by
    refine tsum_congr fun I ↦ ?_
    congr 1
    exact segmentSum_congr_on x (x - y) fun n hn ↦ by
      simp [hy_zero n (I.2.2 hn)]
  have hR_le : (∑' I : R, ((x - y).segmentSum I.1) ^ 2) ≤ ε ^ 2 := by
    have h1 : (∑' I : R, ((x - y).segmentSum I.1) ^ 2) ≤
        ∑' I : Q.segments, ((x - y).segmentSum I.1) ^ 2 := by
      refine Summable.tsum_le_tsum_of_inj
        (fun I : R ↦ (⟨I.1, I.2.1⟩ : Q.segments))
        (fun (I₁ I₂ : R) (h : (⟨I₁.1, I₁.2.1⟩ : Q.segments) = ⟨I₂.1, I₂.2.1⟩) ↦
          Subtype.ext (congrArg (Subtype.val : Q.segments → Set ℕ) h))
        (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
        (summable_sq_subset (x - y) Q R (fun _ h ↦ h.1))
        (summable_sq_segmentSum (x - y) Q)
    have h2 : (∑' I : Q.segments, ((x - y).segmentSum I.1) ^ 2) ≤ ‖x - y‖ ^ 2 := by
      rw [← partitionNorm_sq]
      exact pow_le_pow_left₀ (partitionNorm_nonneg _ _) (partitionNorm_le_norm _ _) 2
    have h3 : ‖x - y‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxy_norm 2
    linarith
  have hsq : ‖x‖ ^ 2 ≤ (x.l2Norm + ε) ^ 2 := by
    nlinarith [l2Norm_nonneg x, hε.le]
  exact le_of_sq_le_sq hsq (by linarith [l2Norm_nonneg x])

end SegmentJamesSpace

end PaperLib

end
