module

public import PaperLib.Optimization.Combinatorial.Submodular

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Nested Matroids

This module develops nested matroids (`Matroid.nestedMatroid` and `Matroid.IsNested`) on arbitrary
ambient ground sets `E : Set α` via a monotone chain of constraining subsets `L : Fin m → Set α`
and upper-bound capacities `b : Fin m → ℕ`:

* **Nested independence and matroid construction**: `Matroid.NestedIndep`, `Matroid.nestedMatroid`,
  `Matroid.nestedMatroid_ground`, `Matroid.nestedMatroid_indep_iff`,
  `Matroid.nestedMatroid_indep_coe_finset_iff`, `Matroid.instFinitaryNestedMatroid`, and
  `Matroid.instFiniteNestedMatroid`.
* **Closed-form rank formulas**: `Matroid.nestedMatroid_eRk_eq`,
  `Matroid.nestedMatroid_eRk_eq_iInf_of_exists_zero`, `Matroid.nestedMatroid_finsetRk_eq`,
  `Matroid.nestedMatroid_finsetRk_eq_inf'`, and `Matroid.nestedMatroid_rk_eq`.
* **Nestedness predicate and closure properties**: `Matroid.IsNested`,
  `Matroid.isNested_nestedMatroid`, `Matroid.IsNested.finitary`, `Matroid.IsNested.restrict`,
  `Matroid.IsNested.delete`, `Matroid.IsNested.iso`, `Matroid.isNested_freeOn`,
  `Matroid.isNested_loopyOn`, and `Matroid.isNested_unifOn`.
* **Non-vacuity and separation witnesses**: `Matroid.exists_isNested_not_uniform_fin_three` and
  `Matroid.exists_not_isNested_fin_four`.

## Main declarations

* `Matroid.NestedIndep`, `Matroid.nestedMatroid`, `Matroid.nestedMatroid_ground`,
  `Matroid.nestedMatroid_indep_iff`, `Matroid.nestedMatroid_eRk_eq`,
  `Matroid.nestedMatroid_finsetRk_eq`, `Matroid.nestedMatroid_finsetRk_eq_inf'`,
  `Matroid.IsNested`, `Matroid.isNested_nestedMatroid`, `Matroid.IsNested.finitary`,
  `Matroid.IsNested.restrict`, `Matroid.IsNested.delete`, `Matroid.IsNested.iso`,
  `Matroid.isNested_freeOn`, `Matroid.isNested_loopyOn`, `Matroid.isNested_unifOn`,
  `Matroid.exists_isNested_not_uniform_fin_three`, `Matroid.exists_not_isNested_fin_four`.
-/

@[expose] public section

open Set Function

namespace Matroid

/-! ### 1. Nested Independence and Construction of `Matroid.nestedMatroid` -/

section Construction

variable {α : Type*} {E I J : Set α} {m : ℕ} {L : Fin m → Set α} {b : Fin m → ℕ}

/-- A subset `I : Set α` is *nested-independent* with respect to ambient ground set `E`, chain
`L : Fin m → Set α`, and capacities `b : Fin m → ℕ` if `I ⊆ E` and `(I ∩ L i).encard ≤ b i` for
every index `i : Fin m`. -/
def NestedIndep (E : Set α) {m : ℕ} (L : Fin m → Set α) (b : Fin m → ℕ)
    (I : Set α) : Prop :=
  I ⊆ E ∧ ∀ i : Fin m, (I ∩ L i).encard ≤ b i

/-- Unfolded definition of `Matroid.NestedIndep`. -/
lemma nestedIndep_def (E : Set α) {m : ℕ} (L : Fin m → Set α) (b : Fin m → ℕ) (I : Set α) :
    NestedIndep E L b I = (I ⊆ E ∧ ∀ i : Fin m, (I ∩ L i).encard ≤ b i) := rfl

/-- Characterization of `Matroid.NestedIndep`. -/
@[simp, grind =] lemma nestedIndep_iff :
    NestedIndep E L b I ↔ I ⊆ E ∧ ∀ i : Fin m, (I ∩ L i).encard ≤ b i := Iff.rfl

/-- The empty set is always nested-independent. -/
lemma nestedIndep_empty (E : Set α) (L : Fin m → Set α) (b : Fin m → ℕ) :
    NestedIndep E L b ∅ :=
  ⟨empty_subset E, fun i ↦ by simp⟩

/-- Nested independence is hereditary under taking subsets. -/
lemma NestedIndep.subset (hJ : NestedIndep E L b J) (hIJ : I ⊆ J) : NestedIndep E L b I :=
  ⟨hIJ.trans hJ.1, fun i ↦ (encard_mono (inter_subset_inter_left (L i) hIJ)).trans (hJ.2 i)⟩

/-- Every nested-independent set is contained in the ground set `E`. -/
lemma NestedIndep.subset_ground (hI : NestedIndep E L b I) : I ⊆ E := hI.1

/-- Every nested-independent set satisfies the chain cardinality bound at each index `i`. -/
lemma NestedIndep.encard_inter_le (hI : NestedIndep E L b I) (i : Fin m) :
    (I ∩ L i).encard ≤ b i := hI.2 i

/-- The **nested matroid** on ground set `E : Set α` defined by a monotone chain of constraining
subsets `L : Fin m → Set α` (`Monotone L`) and upper-bound capacities `b : Fin m → ℕ`: a subset
`I : Set α` is independent if and only if `I ⊆ E` and `(I ∩ L i).encard ≤ b i` for all
`i : Fin m`. -/
def nestedMatroid (E : Set α) {m : ℕ} (L : Fin m → Set α) (hL : Monotone L) (b : Fin m → ℕ) :
    Matroid α :=
  (IndepMatroid.ofFinitaryCardAugment E (NestedIndep E L b)
    (nestedIndep_empty E L b)
    (fun _ _ hJ hIJ ↦ hJ.subset hIJ)
    (by
      classical
      intro I J hI hIfin hJ hJfin hcard
      by_contra! hno
      have hsat : ∀ e ∈ J \ I, ∃ i : Fin m, e ∈ L i ∧ (I ∩ L i).encard = b i := by
        intro e ⟨heJ, heI⟩
        have hnot : ¬ NestedIndep E L b (insert e I) := hno e heJ heI
        rw [nestedIndep_iff, not_and_or, not_forall] at hnot
        rcases hnot with hsub | ⟨i, hi⟩
        · exact absurd (insert_subset (hJ.1 heJ) hI.1) hsub
        · have hle : (I ∩ L i).encard ≤ b i := hI.2 i
          by_cases heLi : e ∈ L i
          · have hins : (insert e I ∩ L i).encard ≤ (I ∩ L i).encard + 1 := by
              rw [insert_inter_of_mem heLi]
              exact encard_insert_le (I ∩ L i) e
            have hlt : (b i : ℕ∞) < (I ∩ L i).encard + 1 :=
              lt_of_not_ge fun h ↦ hi (hins.trans h)
            refine ⟨i, heLi, le_antisymm hle ?_⟩
            by_contra! hlt'
            exact hlt.not_ge (Order.add_one_le_of_lt hlt')
          · rw [insert_inter_of_notMem heLi] at hi
            exact absurd hle hi
      have hlt_enc : I.encard < J.encard := by
        rwa [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq, Nat.cast_lt]
      have hJdiff_ne : (J \ I).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
        exact hlt_enc.not_ge (encard_mono h)
      obtain ⟨e₀, he₀⟩ := hJdiff_ne
      obtain ⟨i₀, hi₀⟩ := hsat e₀ he₀
      let S : Finset (Fin m) :=
        Finset.univ.filter (fun i : Fin m ↦ ∃ e ∈ J \ I, e ∈ L i ∧ (I ∩ L i).encard = b i)
      have hSne : S.Nonempty :=
        ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e₀, he₀, hi₀⟩⟩
      let iStar : Fin m := S.max' hSne
      have hiStar_mem : iStar ∈ S := Finset.max'_mem S hSne
      obtain ⟨_, _, _, hiStar_eq⟩ := (Finset.mem_filter.mp hiStar_mem).2
      have hJdiff_sub : J \ I ⊆ L iStar := by
        intro e he
        obtain ⟨i, heiL, hieq⟩ := hsat e he
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, heiL, hieq⟩
        exact hL (Finset.le_max' S i hiS) heiL
      have hlt_inter : (I ∩ L iStar).encard < (J ∩ L iStar).encard := by
        have hI_split : I = (I ∩ J) ∪ (I \ J) := by
          ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
        have hJ_split : J = (I ∩ J) ∪ (J \ I) := by
          ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
        have hI_card : I.encard = (I ∩ J).encard + (I \ J).encard := by
          conv_lhs => rw [hI_split]
          exact encard_union_eq (disjoint_sdiff_self_right.mono_left inter_subset_right)
        have hJ_card : J.encard = (I ∩ J).encard + (J \ I).encard := by
          conv_lhs => rw [hJ_split]
          exact encard_union_eq (disjoint_sdiff_self_right.mono_left inter_subset_left)
        have hIJ_fin : (I ∩ J).encard ≠ ⊤ := (hIfin.subset inter_subset_left).encard_lt_top.ne
        rw [hI_card, hJ_card, ENat.add_lt_add_iff_left hIJ_fin] at hlt_enc
        have hIL_split : I ∩ L iStar = ((I ∩ J) ∩ L iStar) ∪ ((I \ J) ∩ L iStar) := by
          ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
        have hJL_split : J ∩ L iStar = ((I ∩ J) ∩ L iStar) ∪ (J \ I) := by
          ext x
          simp only [mem_inter_iff, mem_union, mem_sdiff]
          exact ⟨fun ⟨hxJ, hxL⟩ ↦ by by_cases hxI : x ∈ I <;> simp [hxI, hxJ, hxL],
            fun h ↦ h.elim (fun ⟨⟨_, hxJ⟩, hxL⟩ ↦ ⟨hxJ, hxL⟩) fun hJI ↦ ⟨hJI.1, hJdiff_sub hJI⟩⟩
        have hIL_card : (I ∩ L iStar).encard =
            ((I ∩ J) ∩ L iStar).encard + ((I \ J) ∩ L iStar).encard := by
          conv_lhs => rw [hIL_split]
          exact encard_union_eq (disjoint_sdiff_self_right.mono
            (inter_subset_left.trans inter_subset_right) inter_subset_left)
        have hJL_card : (J ∩ L iStar).encard =
            ((I ∩ J) ∩ L iStar).encard + (J \ I).encard := by
          conv_lhs => rw [hJL_split]
          exact encard_union_eq (disjoint_sdiff_self_right.mono_left
            (inter_subset_left.trans inter_subset_left))
        have hIJL_fin : ((I ∩ J) ∩ L iStar).encard ≠ ⊤ :=
          ((hIfin.subset inter_subset_left).subset inter_subset_left).encard_lt_top.ne
        rw [hIL_card, hJL_card, ENat.add_lt_add_iff_left hIJL_fin]
        exact (encard_mono inter_subset_left).trans_lt hlt_enc
      rw [hiStar_eq] at hlt_inter
      exact hlt_inter.not_ge (hJ.2 iStar))
    (by
      intro I hfin
      refine ⟨fun x hx ↦ (hfin {x} (singleton_subset_iff.mpr hx) (finite_singleton x)).1 rfl,
        fun i ↦ le_of_not_gt fun hlt ↦ ?_⟩
      obtain ⟨J, hJsub, hJcard⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
      have hJfin : J.Finite := finite_of_encard_eq_coe hJcard
      have hJle := (hfin J (hJsub.trans inter_subset_left) hJfin).2 i
      rw [inter_eq_self_of_subset_left (hJsub.trans inter_subset_right), hJcard] at hJle
      exact absurd (Nat.cast_le.mp hJle) (Nat.not_succ_le_self (b i)))
    (fun _ hI ↦ hI.1)).matroid

/-- The ground set of `Matroid.nestedMatroid E L hL b` is `E`. -/
@[simp, grind =] theorem nestedMatroid_ground (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) :
    (nestedMatroid E L hL b).E = E := rfl

/-- Independence characterization of `Matroid.nestedMatroid E L hL b`. -/
@[simp, grind =] theorem nestedMatroid_indep_iff (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) {I : Set α} :
    (nestedMatroid E L hL b).Indep I ↔ I ⊆ E ∧ ∀ i : Fin m, (I ∩ L i).encard ≤ b i := Iff.rfl

/-- Finite-subset independence characterization of `Matroid.nestedMatroid` using `Set.ncard`. -/
theorem nestedMatroid_indep_coe_finset_iff (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) {I : Finset α} :
    (nestedMatroid E L hL b).Indep (I : Set α) ↔
      (I : Set α) ⊆ E ∧ ∀ i : Fin m, ((I : Set α) ∩ L i).ncard ≤ b i := by
  rw [nestedMatroid_indep_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hfin : ((I : Set α) ∩ L i).Finite := I.finite_toSet.inter_of_left (L i)
  rw [← hfin.cast_ncard_eq, Nat.cast_le]

/-- Finite-subset independence characterization of `Matroid.nestedMatroid` using `Finset.filter`. -/
theorem nestedMatroid_indep_coe_finset_iff_filter (E : Set α) {m : ℕ} (L : Fin m → Set α)
    [∀ i, DecidablePred (· ∈ L i)] (hL : Monotone L) (b : Fin m → ℕ) {I : Finset α} :
    (nestedMatroid E L hL b).Indep (I : Set α) ↔
      (I : Set α) ⊆ E ∧ ∀ i : Fin m, (I.filter (· ∈ L i)).card ≤ b i := by
  rw [nestedMatroid_indep_coe_finset_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  have hcoe : ((I.filter (· ∈ L i) : Finset α) : Set α) = (I : Set α) ∩ L i := by
    ext x; simp
  rw [← hcoe, ncard_coe_finset]

/-- Every nested matroid `Matroid.nestedMatroid E L hL b` is finitary. -/
instance instFinitaryNestedMatroid (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) :
    (nestedMatroid E L hL b).Finitary := by
  rw [nestedMatroid]; infer_instance

/-- Every nested matroid on a finite ground set is finite. -/
instance instFiniteNestedMatroid (E : Set α) [Finite E] {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) :
    (nestedMatroid E L hL b).Finite :=
  ⟨‹Finite E›⟩

end Construction

/-! ### 2. Closed-Form Rank Formulas for Nested Matroids -/

section RankFormula

variable {α : Type*}

private lemma nestedMatroid_eRk_le (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) (Y : Set α) :
    (nestedMatroid E L hL b).eRk Y ≤
      min (Y ∩ E).encard (⨅ i : Fin m, (b i : ℕ∞) + ((Y ∩ E) \ L i).encard) := by
  set M := nestedMatroid E L hL b
  rw [← M.eRk_inter_ground, nestedMatroid_ground]
  set Y₀ := Y ∩ E
  refine le_min (M.eRk_le_encard Y₀) (le_iInf fun i ↦ ?_)
  obtain ⟨I, hI⟩ := M.exists_isBasis Y₀
  have hIind : M.Indep I := hI.indep
  have hIY₀ : I ⊆ Y₀ := hI.subset
  have hI_split : I = (I ∩ L i) ∪ (I \ L i) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]; tauto
  rw [← hI.encard_eq_eRk]
  have hdisj : Disjoint (I ∩ L i) (I \ L i) :=
    disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
  calc
    I.encard = (I ∩ L i).encard + (I \ L i).encard := by
      conv_lhs => rw [hI_split]
      exact encard_union_eq hdisj
    _ ≤ (b i : ℕ∞) + (Y₀ \ L i).encard :=
      add_le_add (((nestedMatroid_indep_iff E L hL b).mp hIind).2 i)
        (encard_mono (sdiff_subset_sdiff_left hIY₀))

private lemma score_lt_of_notMem_of_mem {q : ℕ} (L : Fin (q + 1) → Set α) (hL : Monotone L)
    [∀ i, DecidablePred (· ∈ L i)] {i : Fin (q + 1)} {y z : α} (hy : y ∉ L i) (hz : z ∈ L i) :
    (Finset.univ.filter (fun j : Fin (q + 1) ↦ z ∉ L j)).card <
      (Finset.univ.filter (fun j : Fin (q + 1) ↦ y ∉ L j)).card := by
  refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have hji : j < i := lt_of_not_ge fun hij ↦ hj (hL hij hz)
    exact fun hyj ↦ hy (hL hji.le hyj)
  · have hi_mem : i ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ y ∉ L j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    exact (Finset.mem_filter.mp (hsub hi_mem)).2 hz

private lemma nestedMatroid_finsetRk_ge_succ (E : Set α) {q : ℕ} (L : Fin (q + 1) → Set α)
    (hL : Monotone L) (b : Fin (q + 1) → ℕ) {Y : Finset α} (hYE : (Y : Set α) ⊆ E) :
    min Y.card (Finset.univ.inf' Finset.univ_nonempty
      fun i : Fin (q + 1) ↦ b i + ((Y : Set α) \ L i).ncard) ≤
      (nestedMatroid E L hL b).finsetRk Y := by
  classical
  set M := nestedMatroid E L hL b
  set h : ℕ := min Y.card (Finset.univ.inf' Finset.univ_nonempty
    fun i : Fin (q + 1) ↦ b i + ((Y : Set α) \ L i).ncard)
  have hhY : h ≤ Y.card := min_le_left _ _
  let score : α → ℕ := fun x ↦ (Finset.univ.filter (fun j : Fin (q + 1) ↦ x ∉ L j)).card
  let eY : Fin Y.card ≃ ↥Y := Y.equivFin.symm
  let τ : Fin Y.card ≃ ↥Y :=
    (Tuple.sort (fun k : Fin Y.card ↦ OrderDual.toDual (score (eY k).1))).trans eY
  have hτ_anti : ∀ ⦃u v : Fin Y.card⦄, u ≤ v → score (τ v).1 ≤ score (τ u).1 :=
    fun u v huv ↦ Tuple.monotone_sort (fun k : Fin Y.card ↦ OrderDual.toDual (score (eY k).1)) huv
  let pref : Finset (Fin Y.card) := Finset.univ.filter (fun k : Fin Y.card ↦ k.val < h)
  have hpref_card : pref.card = h := by
    let emb : Fin h ↪ Fin Y.card :=
      ⟨fun j : Fin h ↦ ⟨j.val, lt_of_lt_of_le j.isLt hhY⟩,
        fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
    have hbij : pref = (Finset.univ : Finset (Fin h)).map emb := by
      ext k
      simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_map, Finset.card_fin]
  let fEmb : Fin Y.card ↪ α :=
    ⟨fun k ↦ (τ k).1, Subtype.val_injective.comp τ.injective⟩
  let I : Finset α := pref.map fEmb
  have hIY : I ⊆ Y := fun x hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
    exact (τ k).2
  have hIcard : I.card = h := by
    simp [I, fEmb, hpref_card]
  have hIind : M.Indep (I : Set α) := by
    rw [nestedMatroid_indep_coe_finset_iff_filter]
    refine ⟨(Finset.coe_subset.mpr hIY).trans hYE, fun i ↦ ?_⟩
    let Yout : Finset α := Y.filter (· ∉ L i)
    have hYout_ncard : Yout.card = ((Y : Set α) \ L i).ncard := by
      have hcoe : (Yout : Set α) = (Y : Set α) \ L i := by ext x; simp [Yout]
      rw [← hcoe, ncard_coe_finset]
    by_cases hsub : I ⊆ Yout
    · have hempty : I.filter (· ∈ L i) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hxI
        exact (Finset.mem_filter.mp (hsub hxI)).2
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨z, hzI, hzYout⟩ := Finset.not_subset.mp hsub
      have hzY : z ∈ Y := hIY hzI
      have hzLi : z ∈ L i := by
        by_contra hznot
        exact hzYout (Finset.mem_filter.mpr ⟨hzY, hznot⟩)
      obtain ⟨kz, hkz_pref, hkz_eq⟩ := Finset.mem_map.mp hzI
      have hkz_lt : kz.val < h := (Finset.mem_filter.mp hkz_pref).2
      have hYout_sub : Yout ⊆ I := by
        intro y hy
        obtain ⟨hyY, hyLi⟩ := Finset.mem_filter.mp hy
        obtain ⟨ky, hky_eq⟩ := τ.surjective ⟨y, hyY⟩
        have hky_val : (τ ky).1 = y := congrArg Subtype.val hky_eq
        have hkz_val : (τ kz).1 = z := hkz_eq
        have hscore_lt : score (τ kz).1 < score (τ ky).1 := by
          rw [hkz_val, hky_val]
          exact score_lt_of_notMem_of_mem L hL hyLi hzLi
        have hky_lt_kz : ky < kz := lt_of_not_ge fun hle ↦ hscore_lt.not_ge (hτ_anti hle)
        exact Finset.mem_map.mpr ⟨ky, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_trans hky_lt_kz hkz_lt⟩, hky_val⟩
      have hI_split : I.card = (I.filter (· ∉ L i)).card + (I.filter (· ∈ L i)).card :=
        (Finset.card_filter_add_card_filter_not (s := I) (· ∈ L i)).symm.trans (add_comm _ _)
      have hIout_eq : I.filter (· ∉ L i) = Yout := by
        ext x
        simp only [Finset.mem_filter, Yout]
        exact ⟨fun ⟨hxI, hxLi⟩ ↦ ⟨hIY hxI, hxLi⟩, fun ⟨hxY, hxLi⟩ ↦
          ⟨hYout_sub (Finset.mem_filter.mpr ⟨hxY, hxLi⟩), hxLi⟩⟩
      rw [hIcard, hIout_eq, hYout_ncard] at hI_split
      have hhb : h ≤ b i + ((Y : Set α) \ L i).ncard :=
        (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      omega
  exact hIcard ▸ hIind.card_le_finsetRk_of_subset hIY

/-- Closed-form extended rank formula for `Matroid.nestedMatroid E L hL b` on an arbitrary
subset `Y : Set α`: `(nestedMatroid E L hL b).eRk Y` equals
`min (Y ∩ E).encard (⨅ i : Fin m, (b i : ℕ∞) + ((Y ∩ E) \ L i).encard)`. -/
theorem nestedMatroid_eRk_eq (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) (Y : Set α) :
    (nestedMatroid E L hL b).eRk Y =
      min (Y ∩ E).encard (⨅ i : Fin m, (b i : ℕ∞) + ((Y ∩ E) \ L i).encard) := by
  set M := nestedMatroid E L hL b
  refine le_antisymm (nestedMatroid_eRk_le E L hL b Y) ?_
  rw [← M.eRk_inter_ground, nestedMatroid_ground]
  set Y₀ := Y ∩ E
  cases m with
  | zero =>
    have hY₀ind : M.Indep Y₀ := ⟨inter_subset_right, fun i ↦ i.elim0⟩
    rw [hY₀ind.eRk_eq_encard]
    exact min_le_left _ _
  | succ q =>
    set rhs : ℕ∞ := min Y₀.encard (⨅ i : Fin (q + 1), (b i : ℕ∞) + (Y₀ \ L i).encard)
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne_top : c ≠ ⊤ := (hc.trans_le le_top).ne
    lift c to ℕ using hc_ne_top
    set k : ℕ := c + 1
    have hk_le : (k : ℕ∞) ≤ rhs := Order.add_one_le_of_lt hc
    have hkY₀ : (k : ℕ∞) ≤ Y₀.encard := hk_le.trans (min_le_left _ _)
    obtain ⟨F₀, hF₀sub, hF₀card⟩ := exists_subset_encard_eq hkY₀
    have hF₀fin : F₀.Finite := finite_of_encard_eq_coe hF₀card
    let s₀ : Finset α := hF₀fin.toFinset
    have hs₀sub : (s₀ : Set α) ⊆ Y₀ := by simpa [s₀] using hF₀sub
    have hs₀card : s₀.card = k := by
      have := hF₀card
      rw [← hF₀fin.coe_toFinset, encard_coe_eq_coe_finsetCard, Nat.cast_inj] at this
      exact this
    have hex_si : ∀ i : Fin (q + 1),
        ∃ si : Finset α, (si : Set α) ⊆ Y₀ \ L i ∧ si.card = k - b i := by
      intro i
      by_cases hkb : k ≤ b i
      · exact ⟨∅, by simp, (Nat.sub_eq_zero_of_le hkb).symm⟩
      · have hbi_lt : b i < k := Nat.lt_of_not_ge hkb
        have hki : (k : ℕ∞) ≤ (b i : ℕ∞) + (Y₀ \ L i).encard :=
          hk_le.trans ((min_le_right _ _).trans (iInf_le _ i))
        have hsub_le : ((k - b i : ℕ) : ℕ∞) ≤ (Y₀ \ L i).encard := by
          have hadd : (b i : ℕ∞) + ((k - b i : ℕ) : ℕ∞) = (k : ℕ∞) := by
            rw [← Nat.cast_add, Nat.add_sub_cancel' hbi_lt.le]
          rw [← hadd] at hki
          exact (ENat.add_le_add_iff_left (ENat.natCast_ne_top (b i))).mp hki
        obtain ⟨Fi, hFisub, hFicard⟩ := exists_subset_encard_eq hsub_le
        have hFifin : Fi.Finite := finite_of_encard_eq_coe hFicard
        refine ⟨hFifin.toFinset, by simpa using hFisub, ?_⟩
        rw [← Nat.cast_inj (R := ℕ∞), ← encard_coe_eq_coe_finsetCard, hFifin.coe_toFinset, hFicard]
    choose s hs_sub hs_card using hex_si
    classical
    let F : Finset α := s₀ ∪ Finset.univ.biUnion s
    have hFY₀ : (F : Set α) ⊆ Y₀ := by
      rw [Finset.coe_union, Finset.coe_biUnion]
      exact union_subset hs₀sub (iUnion₂_subset fun i _ ↦ (hs_sub i).trans sdiff_subset)
    have hk_le_F : k ≤ F.card := hs₀card ▸ Finset.card_le_card Finset.subset_union_left
    have hk_le_term : ∀ i : Fin (q + 1), k ≤ b i + ((F : Set α) \ L i).ncard := by
      intro i
      by_cases hkb : k ≤ b i
      · exact hkb.trans (Nat.le_add_right _ _)
      · have hsi_sub : (s i : Set α) ⊆ (F : Set α) \ L i := by
          intro x hx
          obtain ⟨hxY₀, hxLi⟩ := hs_sub i hx
          refine ⟨?_, hxLi⟩
          rw [Finset.coe_union, Finset.coe_biUnion]
          exact mem_union_right _ (mem_biUnion (Finset.mem_univ i) hx)
        have hfin_diff : ((F : Set α) \ L i).Finite := F.finite_toSet.subset sdiff_subset
        have hsi_ncard : (s i).card ≤ ((F : Set α) \ L i).ncard := by
          rw [← ncard_coe_finset]
          exact ncard_le_ncard hsi_sub
        rw [hs_card i] at hsi_ncard
        omega
    have hk_le_finsetRk : k ≤ M.finsetRk F := by
      refine le_trans ?_ (nestedMatroid_finsetRk_ge_succ E L hL b (hFY₀.trans inter_subset_right))
      exact le_min hk_le_F (Finset.le_inf' _ _ fun i _ ↦ hk_le_term i)
    have hlt_k : (c : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr (Nat.lt_succ_self c)
    refine hlt_k.trans_le ?_
    calc
      (k : ℕ∞) ≤ (M.finsetRk F : ℕ∞) := Nat.cast_le.mpr hk_le_finsetRk
      _ = M.eRk (F : Set α) := M.coe_finsetRk F
      _ ≤ M.eRk Y₀ := M.eRk_mono hFY₀

/-- When some constraining set `L i₀` has capacity `0` and is disjoint from `Y ∩ E` (in particular,
when `L 0 = ∅` and `b 0 = 0`), the ambient cardinality term in `nestedMatroid_eRk_eq` is
redundant. -/
theorem nestedMatroid_eRk_eq_iInf_of_exists_zero (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) {Y : Set α}
    (h0 : ∃ i₀ : Fin m, b i₀ = 0 ∧ Disjoint (Y ∩ E) (L i₀)) :
    (nestedMatroid E L hL b).eRk Y = ⨅ i : Fin m, (b i : ℕ∞) + ((Y ∩ E) \ L i).encard := by
  rw [nestedMatroid_eRk_eq, min_eq_right]
  obtain ⟨i₀, hb0, hdisj⟩ := h0
  refine (iInf_le (fun i : Fin m ↦ (b i : ℕ∞) + ((Y ∩ E) \ L i).encard) i₀).trans_eq ?_
  rw [hb0, Nat.cast_zero, zero_add, hdisj.sdiff_eq_left]

/-- Closed-form finite-subset rank formula `Matroid.finsetRk` for `Matroid.nestedMatroid` indexed by
`Fin (q + 1)`. -/
theorem nestedMatroid_finsetRk_eq (E : Set α) {q : ℕ} (L : Fin (q + 1) → Set α)
    (hL : Monotone L) (b : Fin (q + 1) → ℕ) {Y : Finset α} (hYE : (Y : Set α) ⊆ E) :
    (nestedMatroid E L hL b).finsetRk Y =
      min Y.card (Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin (q + 1) ↦ b i + ((Y : Set α) \ L i).ncard) := by
  refine le_antisymm ?_ (nestedMatroid_finsetRk_ge_succ E L hL b hYE)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (q + 1) ↦ b i + ((Y : Set α) \ L i).ncard)
  set infTerm : ℕ := Finset.univ.inf' Finset.univ_nonempty
    fun i : Fin (q + 1) ↦ b i + ((Y : Set α) \ L i).ncard
  have hle_enc :
      ((nestedMatroid E L hL b).finsetRk Y : ℕ∞) ≤ min (Y.card : ℕ∞) (infTerm : ℕ∞) := by
    calc
      ((nestedMatroid E L hL b).finsetRk Y : ℕ∞)
        = (nestedMatroid E L hL b).eRk (Y : Set α) := (nestedMatroid E L hL b).coe_finsetRk Y
      _ = min ((Y : Set α) ∩ E).encard
            (⨅ i : Fin (q + 1), (b i : ℕ∞) + (((Y : Set α) ∩ E) \ L i).encard) :=
          nestedMatroid_eRk_eq E L hL b (Y : Set α)
      _ = min (Y.card : ℕ∞)
            (⨅ i : Fin (q + 1), (b i : ℕ∞) + ((Y : Set α) \ L i).encard) := by
          rw [inter_eq_self_of_subset_left hYE, encard_coe_eq_coe_finsetCard]
      _ ≤ min (Y.card : ℕ∞) (infTerm : ℕ∞) := by
          refine min_le_min le_rfl ?_
          change (⨅ i : Fin (q + 1), (b i : ℕ∞) + ((Y : Set α) \ L i).encard) ≤ (infTerm : ℕ∞)
          rw [show infTerm = b i₀ + ((Y : Set α) \ L i₀).ncard from hi₀]
          refine (iInf_le (fun i : Fin (q + 1) ↦
            (b i : ℕ∞) + ((Y : Set α) \ L i).encard) i₀).trans_eq ?_
          have hfin : ((Y : Set α) \ L i₀).Finite := Y.finite_toSet.subset sdiff_subset
          rw [← hfin.cast_ncard_eq, Nat.cast_add]
  rcases le_total Y.card infTerm with hmin | hmin
  · rw [min_eq_left hmin]
    exact Nat.cast_le.mp (hle_enc.trans (min_le_left _ _))
  · rw [min_eq_right hmin]
    exact Nat.cast_le.mp (hle_enc.trans (min_le_right _ _))

/-- Simplified closed-form finite-subset rank formula for `Matroid.nestedMatroid` when `L 0 = ∅`
and `b 0 = 0`, matching `\min_{0 \le k \le q} (b_k + |Y \setminus D_k|)`. -/
theorem nestedMatroid_finsetRk_eq_inf' (E : Set α) {q : ℕ} (L : Fin (q + 1) → Set α)
    (hL : Monotone L) (b : Fin (q + 1) → ℕ) (hL0 : L 0 = ∅) (hb0 : b 0 = 0)
    {Y : Finset α} (hYE : (Y : Set α) ⊆ E) :
    (nestedMatroid E L hL b).finsetRk Y =
      Finset.univ.inf' Finset.univ_nonempty
        fun i : Fin (q + 1) ↦ b i + ((Y : Set α) \ L i).ncard := by
  rw [nestedMatroid_finsetRk_eq E L hL b hYE, min_eq_right]
  refine (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq ?_
  rw [hb0, hL0, Set.sdiff_empty, ncard_coe_finset, zero_add]

/-- Closed-form natural-number rank `Matroid.rk` for `Matroid.nestedMatroid` on finite subsets
`Y ⊆ E` when `L 0 = ∅` and `b 0 = 0`. -/
theorem nestedMatroid_rk_eq (E : Set α) {q : ℕ} (L : Fin (q + 1) → Set α)
    (hL : Monotone L) (b : Fin (q + 1) → ℕ) (hL0 : L 0 = ∅) (hb0 : b 0 = 0)
    {Y : Set α} (hYE : Y ⊆ E) (hYfin : Y.Finite) :
    (nestedMatroid E L hL b).rk Y =
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (q + 1) ↦ b i + (Y \ L i).ncard := by
  rw [← hYfin.coe_toFinset]
  exact nestedMatroid_finsetRk_eq_inf' E L hL b hL0 hb0 (by simpa using hYE)

end RankFormula

/-! ### 3. Nestedness Predicate, Closure Properties, and Special Cases -/

section IsNested

variable {α β : Type*}

/-- A matroid `M : Matroid α` is *nested* if there exist `m : ℕ`, a monotone chain of subsets
`L : Fin m → Set α`, and capacities `b : Fin m → ℕ` such that `M = nestedMatroid M.E L hL b`. -/
def IsNested (M : Matroid α) : Prop :=
  ∃ (m : ℕ) (L : Fin m → Set α) (hL : Monotone L) (b : Fin m → ℕ), M = nestedMatroid M.E L hL b

/-- Unfolded definition of `Matroid.IsNested`. -/
lemma isNested_def (M : Matroid α) :
    M.IsNested = ∃ (m : ℕ) (L : Fin m → Set α) (hL : Monotone L) (b : Fin m → ℕ),
      M = nestedMatroid M.E L hL b := rfl

/-- Characterization of `Matroid.IsNested`. -/
@[simp, grind =] lemma isNested_iff {M : Matroid α} :
    M.IsNested ↔ ∃ (m : ℕ) (L : Fin m → Set α) (hL : Monotone L) (b : Fin m → ℕ),
      M = nestedMatroid M.E L hL b := Iff.rfl

/-- Every matroid constructed by `Matroid.nestedMatroid` is nested. -/
theorem isNested_nestedMatroid (E : Set α) {m : ℕ} (L : Fin m → Set α)
    (hL : Monotone L) (b : Fin m → ℕ) :
    (nestedMatroid E L hL b).IsNested :=
  ⟨m, L, hL, b, rfl⟩

/-- Every nested matroid is finitary. -/
theorem IsNested.finitary {M : Matroid α} (hM : M.IsNested) : M.Finitary := by
  obtain ⟨m, L, hL, b, hEq⟩ := hM
  rw [hEq]
  infer_instance

/-- Restricting a nested matroid to any subset `R ⊆ M.E` yields a nested matroid. -/
theorem IsNested.restrict {M : Matroid α} (hM : M.IsNested) {R : Set α} (hRE : R ⊆ M.E) :
    (M ↾ R).IsNested := by
  obtain ⟨m, L, hL, b, hEq⟩ := hM
  refine ⟨m, L, hL, b, ext_indep (by simp) fun I _ ↦ ?_⟩
  rw [restrict_indep_iff, hEq]
  simp only [nestedMatroid_indep_iff, restrict_ground_eq]
  tauto

/-- Deleting any subset `D : Set α` from a nested matroid yields a nested matroid. -/
theorem IsNested.delete {M : Matroid α} (hM : M.IsNested) (D : Set α) :
    (M ＼ D).IsNested := by
  rw [delete_eq_restrict]
  exact hM.restrict Set.sdiff_subset

/-- Nestedness is invariant under bundled matroid isomorphisms `M.Iso N`. -/
theorem IsNested.iso {M : Matroid α} {N : Matroid β} (hM : M.IsNested) (e : M.Iso N) :
    N.IsNested := by
  obtain ⟨m, L, hL, b, hEq⟩ := hM
  let L' : Fin m → Set β := fun i ↦ e.image (L i ∩ M.E)
  have hL' : Monotone L' := fun i j hij ↦ e.image_mono (inter_subset_inter_left M.E (hL hij))
  refine ⟨m, L', hL', b, ext_indep (by simp) fun J hJN ↦ ?_⟩
  rw [nestedMatroid_indep_iff, and_iff_right hJN]
  have hsub : e.symm.image J ⊆ M.E := e.symm.image_subset_ground J
  have himg_eq : e.image (e.symm.image J) = J := e.image_symm_image hJN
  have hind_iff : N.Indep J ↔ (nestedMatroid M.E L hL b).Indep (e.symm.image J) := by
    rw [← hEq]
    exact (e.symm.indep_image_iff hJN).symm
  rw [hind_iff, nestedMatroid_indep_iff, and_iff_right hsub]
  refine forall_congr' fun i ↦ ?_
  have hinter_eq : J ∩ L' i = e.image (e.symm.image J ∩ (L i ∩ M.E)) := by
    dsimp [L']
    conv_lhs => rw [← himg_eq]
    rw [← Iso.image_inter e (e.symm.image J) (L i ∩ M.E)]
  rw [hinter_eq, e.encard_image (inter_subset_left.trans hsub)]
  have hinter_M : e.symm.image J ∩ (L i ∩ M.E) = e.symm.image J ∩ L i := by
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun ⟨hx1, hx2, _⟩ ↦ ⟨hx1, hx2⟩, fun ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2, hsub hx1⟩⟩
  rw [hinter_M]

/-- Every free matroid `freeOn E` is nested. -/
theorem isNested_freeOn (E : Set α) : (freeOn E).IsNested := by
  have hL : Monotone (Fin.elim0 : Fin 0 → Set α) := fun i ↦ i.elim0
  refine ⟨0, Fin.elim0, hL, Fin.elim0, ext_indep (by simp) fun I hIE ↦ ?_⟩
  rw [freeOn_ground] at hIE ⊢
  rw [freeOn_indep_iff, nestedMatroid_indep_iff, and_iff_right hIE]
  exact iff_of_true hIE fun i ↦ i.elim0

/-- Every loopy matroid `loopyOn E` is nested. -/
theorem isNested_loopyOn (E : Set α) : (loopyOn E).IsNested := by
  have hL : Monotone (fun _ : Fin 1 ↦ E) := fun _ _ _ ↦ Subset.rfl
  refine ⟨1, fun _ ↦ E, hL, fun _ ↦ 0, ext_indep (by simp) fun I hIE ↦ ?_⟩
  rw [loopyOn_ground] at hIE ⊢
  rw [loopyOn_indep_iff, nestedMatroid_indep_iff, Fin.forall_fin_one,
    inter_eq_self_of_subset_left hIE, and_iff_right hIE]
  simp

/-- Every uniform matroid `unifOn E k` is nested. -/
theorem isNested_unifOn (E : Set α) (k : ℕ) : (unifOn E k).IsNested := by
  have hL : Monotone (fun _ : Fin 1 ↦ E) := fun _ _ _ ↦ Subset.rfl
  refine ⟨1, fun _ ↦ E, hL, fun _ ↦ k, ext_indep (by simp) fun I hIE ↦ ?_⟩
  rw [unifOn_ground] at hIE ⊢
  rw [unifOn_indep_iff, nestedMatroid_indep_iff, Fin.forall_fin_one,
    inter_eq_self_of_subset_left hIE, and_iff_right hIE]

end IsNested

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness: there exists a nested matroid on `Fin 3` (rank `2`, ground set `Set.univ`)
that is not uniform. -/
theorem exists_isNested_not_uniform_fin_three :
    ∃ M : Matroid (Fin 3), M.IsNested ∧ M.E = Set.univ ∧ ¬ ∃ k, M = unif k 3 := by
  let L : Fin 2 → Set (Fin 3) := ![{0, 1}, Set.univ]
  have hL : Monotone L := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  let b : Fin 2 → ℕ := ![1, 2]
  let M : Matroid (Fin 3) := nestedMatroid Set.univ L hL b
  refine ⟨M, isNested_nestedMatroid Set.univ L hL b, rfl, fun ⟨k, hk⟩ ↦ ?_⟩
  have h02_ind : M.Indep ({0, 2} : Set (Fin 3)) := by
    rw [nestedMatroid_indep_iff, and_iff_right (subset_univ _)]
    intro i; fin_cases i
    · have hinter : ({0, 2} : Set (Fin 3)) ∩ {0, 1} = {0} := by ext x; simp; omega
      simp [L, b, hinter]
    · simp [L, b, encard_pair (by decide : (0 : Fin 3) ≠ 2)]
  have h01_dep : ¬ M.Indep ({0, 1} : Set (Fin 3)) := by
    rw [nestedMatroid_indep_iff, not_and_or, not_forall]
    refine Or.inr ⟨0, ?_⟩
    simp [L, b, encard_pair (by decide : (0 : Fin 3) ≠ 1)]
  rw [hk, unif_indep_iff, encard_pair (by decide : (0 : Fin 3) ≠ 2)] at h02_ind
  rw [hk, unif_indep_iff, encard_pair (by decide : (0 : Fin 3) ≠ 1)] at h01_dep
  exact h01_dep h02_ind

/-- Negative witness: the direct sum `U_{1,2} ⊕ U_{1,2}` on `Fin 4` is not a nested matroid. -/
theorem exists_not_isNested_fin_four :
    ∃ M : Matroid (Fin 4), M.E = Set.univ ∧ ¬ M.IsNested := by
  let M₁ : Matroid (Fin 4) := unifOn ({0, 1} : Set (Fin 4)) 1
  let M₂ : Matroid (Fin 4) := unifOn ({2, 3} : Set (Fin 4)) 1
  have hdisj : Disjoint M₁.E M₂.E := disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [M₁, M₂, unifOn_ground, mem_insert_iff, mem_singleton_iff] at hx1 hx2
    omega
  let M : Matroid (Fin 4) := M₁.disjointSum M₂ hdisj
  have hE : M.E = Set.univ := by
    ext x
    simp only [M, M₁, M₂, disjointSum_ground_eq, unifOn_ground, mem_union, mem_insert_iff,
      mem_singleton_iff, mem_univ, iff_true]
    fin_cases x <;> simp
  have hind_cross : ∀ (a b : Fin 4), a ∈ ({0, 1} : Set (Fin 4)) → b ∈ ({2, 3} : Set (Fin 4)) →
      M.Indep ({a, b} : Set (Fin 4)) := by
    intro a b ha hb
    have ha' : a = 0 ∨ a = 1 := ha
    have hb' : b = 2 ∨ b = 3 := hb
    rw [disjointSum_indep_iff]
    have h1 : ({a, b} : Set (Fin 4)) ∩ M₁.E = {a} := by
      ext x
      simp only [M₁, unifOn_ground, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> omega
    have h2 : ({a, b} : Set (Fin 4)) ∩ M₂.E = {b} := by
      ext x
      simp only [M₂, unifOn_ground, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, unifOn_indep_iff]; simp [ha']
    · rw [h2, unifOn_indep_iff]; simp [hb']
    · intro x hx
      simp only [M₁, M₂, unifOn_ground, mem_union, mem_insert_iff, mem_singleton_iff] at hx ⊢
      omega
  refine ⟨M, hE, fun ⟨m, L, hL, b, hEq⟩ ↦ ?_⟩
  have h02_ind := hind_cross 0 2 (by simp) (by simp)
  have h12_ind := hind_cross 1 2 (by simp) (by simp)
  have h03_ind := hind_cross 0 3 (by simp) (by simp)
  have h01_dep : ¬ M.Indep ({0, 1} : Set (Fin 4)) := by
    rw [disjointSum_indep_iff, not_and_or]
    refine Or.inl ?_
    have h1 : ({0, 1} : Set (Fin 4)) ∩ M₁.E = {0, 1} :=
      inter_eq_self_of_subset_left Subset.rfl
    rw [h1, unifOn_indep_iff, not_and_or]
    refine Or.inr ?_
    simp [encard_pair (by decide : (0 : Fin 4) ≠ 1)]
  have h23_dep : ¬ M.Indep ({2, 3} : Set (Fin 4)) := by
    rw [disjointSum_indep_iff, not_and_or, not_and_or]
    refine Or.inr (Or.inl ?_)
    have h2 : ({2, 3} : Set (Fin 4)) ∩ M₂.E = {2, 3} :=
      inter_eq_self_of_subset_left Subset.rfl
    rw [h2, unifOn_indep_iff, not_and_or]
    refine Or.inr ?_
    simp [encard_pair (by decide : (2 : Fin 4) ≠ 3)]
  rw [hEq, nestedMatroid_indep_iff, not_and_or, not_forall] at h01_dep h23_dep
  obtain ⟨i₁, hi₁⟩ := h01_dep.resolve_left (not_not.mpr (by rw [hE]; exact subset_univ _))
  obtain ⟨i₂, hi₂⟩ := h23_dep.resolve_left (not_not.mpr (by rw [hE]; exact subset_univ _))
  rw [not_le] at hi₁ hi₂
  rw [hEq, nestedMatroid_indep_iff] at h02_ind h12_ind h03_ind
  have h01_sub : ({0, 1} : Set (Fin 4)) ⊆ L i₁ := by
    by_contra hsub
    have hss : ({0, 1} : Set (Fin 4)) ∩ L i₁ ⊂ {0, 1} :=
      ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hsub (h ▸ inter_subset_right)⟩
    have hlt : (({0, 1} : Set (Fin 4)) ∩ L i₁).encard < 2 :=
      ((Set.toFinite (({0, 1} : Set (Fin 4)) ∩ L i₁)).encard_lt_encard hss).trans_eq
        (encard_pair (by decide : (0 : Fin 4) ≠ 1))
    have hle1 : (({0, 1} : Set (Fin 4)) ∩ L i₁).encard ≤ 1 := Order.le_of_lt_add_one hlt
    have hb0 : b i₁ = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp (hi₁.trans_le hle1))
    rw [hb0, Nat.cast_zero] at hi₁
    have hne : (({0, 1} : Set (Fin 4)) ∩ L i₁).Nonempty :=
      nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hi₁
    obtain ⟨x, hx01, hxL⟩ := hne
    rcases hx01 with rfl | rfl
    · have hle0 := h02_ind.2 i₁
      rw [hb0, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hle0
      have hmem : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) ∩ L i₁ := ⟨by simp, hxL⟩
      rw [hle0] at hmem
      exact hmem
    · have hle0 := h12_ind.2 i₁
      rw [hb0, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hle0
      have hmem : (1 : Fin 4) ∈ ({1, 2} : Set (Fin 4)) ∩ L i₁ := ⟨by simp, hxL⟩
      rw [hle0] at hmem
      exact hmem
  have h23_sub : ({2, 3} : Set (Fin 4)) ⊆ L i₂ := by
    by_contra hsub
    have hss : ({2, 3} : Set (Fin 4)) ∩ L i₂ ⊂ {2, 3} :=
      ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hsub (h ▸ inter_subset_right)⟩
    have hlt : (({2, 3} : Set (Fin 4)) ∩ L i₂).encard < 2 :=
      ((Set.toFinite (({2, 3} : Set (Fin 4)) ∩ L i₂)).encard_lt_encard hss).trans_eq
        (encard_pair (by decide : (2 : Fin 4) ≠ 3))
    have hle1 : (({2, 3} : Set (Fin 4)) ∩ L i₂).encard ≤ 1 := Order.le_of_lt_add_one hlt
    have hb0 : b i₂ = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp (hi₂.trans_le hle1))
    rw [hb0, Nat.cast_zero] at hi₂
    have hne : (({2, 3} : Set (Fin 4)) ∩ L i₂).Nonempty :=
      nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hi₂
    obtain ⟨x, hx23, hxL⟩ := hne
    rcases hx23 with rfl | rfl
    · have hle0 := h02_ind.2 i₂
      rw [hb0, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hle0
      have hmem : (2 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) ∩ L i₂ := ⟨by simp, hxL⟩
      rw [hle0] at hmem
      exact hmem
    · have hle0 := h03_ind.2 i₂
      rw [hb0, Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero] at hle0
      have hmem : (3 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) ∩ L i₂ := ⟨by simp, hxL⟩
      rw [hle0] at hmem
      exact hmem
  rcases le_total i₁ i₂ with hle | hle
  · have h02_L : ({0, 2} : Set (Fin 4)) ⊆ L i₂ := fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hL hle (h01_sub (mem_insert _ _))
      · exact h23_sub (mem_insert _ _)
    have hcard2 : (({0, 2} : Set (Fin 4)) ∩ L i₂).encard = 2 := by
      rw [inter_eq_self_of_subset_left h02_L, encard_pair (by decide : (0 : Fin 4) ≠ 2)]
    have hle_b := h02_ind.2 i₂
    rw [hcard2] at hle_b
    have hlt1 : (b i₂ : ℕ∞) < 2 := hi₂.trans_le
      ((encard_mono inter_subset_left).trans_eq (encard_pair (by decide : (2 : Fin 4) ≠ 3)))
    exact hlt1.not_ge hle_b
  · have h02_L : ({0, 2} : Set (Fin 4)) ⊆ L i₁ := fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact h01_sub (mem_insert _ _)
      · exact hL hle (h23_sub (mem_insert _ _))
    have hcard2 : (({0, 2} : Set (Fin 4)) ∩ L i₁).encard = 2 := by
      rw [inter_eq_self_of_subset_left h02_L, encard_pair (by decide : (0 : Fin 4) ≠ 2)]
    have hle_b := h02_ind.2 i₁
    rw [hcard2] at hle_b
    have hlt1 : (b i₁ : ℕ∞) < 2 := hi₁.trans_le
      ((encard_mono inter_subset_left).trans_eq (encard_pair (by decide : (0 : Fin 4) ≠ 1)))
    exact hlt1.not_ge hle_b

end Witnesses

end Matroid
