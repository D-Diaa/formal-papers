module

public import PaperLib.Combinatorics.Enumerative.OrderedTuplePartition.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Fin

/-!
# Gale--Rimányi--Tarasov--Varchenko Order and Shifted Concatenation

This module equips `PaperLib.OrderedTuplePartition n N w` with the
Gale--Rimányi--Tarasov--Varchenko (RTV) partial order, establishes its equivalent
prefix-counting characterization, constructs minimal and maximal partitions along with the
reversal order anti-isomorphism, proves monotonicity under transpositions and adjacent
transpositions, and develops shifted concatenation (Konno's $I + I'$), associativity,
block-permutation equivariance, and $(m, n)$-unshuffle decompositions.

## Main definitions

- `PaperLib.OrderedTuplePartition.instLE`, `PaperLib.OrderedTuplePartition.instPartialOrder`,
  `PaperLib.OrderedTuplePartition.instDecidableLE`: the Gale/RTV partial order
  `I ≤ J ↔ ∀ l a, I.sortedElem l a ≤ J.sortedElem l a`.
- `PaperLib.OrderedTuplePartition.reverseOrderIso`: order-reversing involution induced by
  `PaperLib.OrderedTuplePartition.reversePerm n`.
- `PaperLib.OrderedTuplePartition.minPartition`, `PaperLib.OrderedTuplePartition.maxPartition`:
  global minimum and maximum partitions when `∑ l, w l = n`.
- `PaperLib.OrderedTuplePartition.append`, `PaperLib.OrderedTuplePartition.blockPerm`:
  shifted concatenation $I + J$ and block permutation `σ ⊕ τ`.
- `PaperLib.OrderedTuplePartition.leftWeights`, `PaperLib.OrderedTuplePartition.rightWeights`,
  `PaperLib.OrderedTuplePartition.takeLeft`, `PaperLib.OrderedTuplePartition.dropLeft`,
  `PaperLib.OrderedTuplePartition.IsShufflePerm`,
  `PaperLib.OrderedTuplePartition.shufflePermOfSubset`: cut-splitting and $(m, n)$-unshuffle
  constructions.

## Main results

- `PaperLib.OrderedTuplePartition.le_iff_card_filter_le`: equivalent prefix-counting
  characterization via cardinalities of `(I.prefixUnion l).filter (· ≤ m)`.
- `PaperLib.OrderedTuplePartition.reversePerm_smul_le_iff`,
  `PaperLib.OrderedTuplePartition.minPartition_le`,
  `PaperLib.OrderedTuplePartition.le_maxPartition`: reversal anti-monotonicity and extremal
  bounds.
- `PaperLib.OrderedTuplePartition.lt_swap_smul`, `PaperLib.OrderedTuplePartition.swap_smul_lt`,
  `PaperLib.OrderedTuplePartition.lt_adjSwap_smul`,
  `PaperLib.OrderedTuplePartition.adjSwap_smul_lt`: strict order increase under inversions and
  adjacent transpositions.
- `PaperLib.OrderedTuplePartition.parts_append`, `PaperLib.OrderedTuplePartition.colorOf_append`,
  `PaperLib.OrderedTuplePartition.prefixUnion_append`,
  `PaperLib.OrderedTuplePartition.append_le_append_iff`,
  `PaperLib.OrderedTuplePartition.append_assoc`,
  `PaperLib.OrderedTuplePartition.reversePerm_smul_append`,
  `PaperLib.OrderedTuplePartition.blockPerm_smul_append`: algebraic and order properties of
  shifted concatenation.
- `PaperLib.OrderedTuplePartition.takeLeft_append_dropLeft`,
  `PaperLib.OrderedTuplePartition.existsUnique_shufflePerm_mul_blockPerm`,
  `PaperLib.OrderedTuplePartition.smul_append_unshuffle`: cut-splitting and $(m, n)$-unshuffle
  decompositions.

## References

- D. Gale, "Optimal assignments in an ordered set: An application of matroid theory,"
  *J. Combin. Theory* **4** (1968), no. 2, 176–180, DOI `10.1016/s0021-9800(68)80039-0`.
- R. Rimányi, V. Tarasov, and A. N. Varchenko, "Partial flag varieties, stable envelopes, and
  weight functions," *Quantum Topol.* **6** (2015), no. 2, 333–364, DOI `10.4171/qt/65`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI `10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib

namespace OrderedTuplePartition

/-! ### Gale--Rimányi--Tarasov--Varchenko partial order -/

section GaleOrder

variable {n N : ℕ} {w : Fin N → ℕ}

/-- The Gale--Rimányi--Tarasov--Varchenko partial order on `OrderedTuplePartition n N w`:
`I ≤ J` if and only if `I.sortedElem l a ≤ J.sortedElem l a` for all `l : Fin N` and
`a : Fin (prefixSize w l)`. -/
instance instLE : LE (OrderedTuplePartition n N w) where
  le I J := ∀ (l : Fin N) (a : Fin (prefixSize w l)), I.sortedElem l a ≤ J.sortedElem l a

lemma le_def (I J : OrderedTuplePartition n N w) :
    I ≤ J ↔ ∀ (l : Fin N) (a : Fin (prefixSize w l)), I.sortedElem l a ≤ J.sortedElem l a :=
  by exact Iff.rfl

/-- `OrderedTuplePartition n N w` is a partial order under the Gale/RTV order. -/
instance instPartialOrder : PartialOrder (OrderedTuplePartition n N w) where
  le_refl _ := by rw [le_def]; exact fun _ _ ↦ le_rfl
  le_trans _ _ _ hIJ hJK := by
    rw [le_def] at hIJ hJK ⊢
    exact fun l a ↦ (hIJ l a).trans (hJK l a)
  le_antisymm _ _ hIJ hJI := by
    rw [le_def] at hIJ hJI
    exact eq_of_sortedElem_eq fun l a ↦ le_antisymm (hIJ l a) (hJI l a)

instance instDecidableLE :
    DecidableRel (· ≤ · : OrderedTuplePartition n N w → OrderedTuplePartition n N w → Prop) :=
  fun I J ↦ decidable_of_iff
    (∀ (l : Fin N) (a : Fin (prefixSize w l)), I.sortedElem l a ≤ J.sortedElem l a)
    (le_def I J).symm

/-- Strict Gale/RTV order characterization: `I < J` iff `I ≤ J` and some sorted prefix element is
strictly smaller in `I` than in `J`. -/
theorem lt_iff_le_and_exists_lt (I J : OrderedTuplePartition n N w) :
    I < J ↔
      I ≤ J ∧ ∃ (l : Fin N) (a : Fin (prefixSize w l)), I.sortedElem l a < J.sortedElem l a := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨hIJ, hne⟩
    refine ⟨hIJ, ?_⟩
    by_contra hall
    push Not at hall
    exact hne (le_antisymm hIJ (by rw [le_def]; exact fun l a ↦ hall l a))
  · rintro ⟨hIJ, l, a, hlt⟩
    refine ⟨hIJ, fun heq ↦ ?_⟩
    subst heq
    exact lt_irrefl _ hlt

private lemma card_filter_prefixUnion_le (I : OrderedTuplePartition n N w) (l : Fin N)
    (m : Fin n) :
    ((I.prefixUnion l).filter (· ≤ m)).card =
      (Finset.univ.filter (fun a : Fin (prefixSize w l) ↦ I.sortedElem l a ≤ m)).card := by
  have himg :
      (Finset.univ.filter (fun a : Fin (prefixSize w l) ↦ I.sortedElem l a ≤ m)).image
          (I.sortedElem l) =
        (I.prefixUnion l).filter (· ≤ m) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ham, rfl⟩
      exact ⟨I.sortedElem_mem_prefixUnion l a, ham⟩
    · rintro ⟨hj, hjm⟩
      rw [← I.image_sortedElem_univ l] at hj
      rcases Finset.mem_image.mp hj with ⟨a, _, rfl⟩
      exact ⟨a, hjm, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ (I.sortedElem_injective l)]

/-- Equivalent prefix-counting characterization of the Gale/RTV partial order:
`I ≤ J` if and only if for every level `l : Fin N` and threshold `m : Fin n`,
`((J.prefixUnion l).filter (· ≤ m)).card ≤ ((I.prefixUnion l).filter (· ≤ m)).card`. -/
theorem le_iff_card_filter_le (I J : OrderedTuplePartition n N w) :
    I ≤ J ↔
      ∀ (l : Fin N) (m : Fin n),
        ((J.prefixUnion l).filter (· ≤ m)).card ≤ ((I.prefixUnion l).filter (· ≤ m)).card := by
  constructor
  · intro hIJ l m
    rw [le_def] at hIJ
    rw [card_filter_prefixUnion_le I l m, card_filter_prefixUnion_le J l m]
    exact Finset.card_le_card fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact (hIJ l a).trans ha
  · intro hcard
    rw [le_def]
    intro l a
    set m := J.sortedElem l a
    have hIic :
        Finset.Iic a ⊆ Finset.univ.filter (fun b : Fin (prefixSize w l) ↦ J.sortedElem l b ≤ m) :=
      fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (J.sortedElem_le_iff l).mpr (Finset.mem_Iic.mp hb)
    have hJge : a.1 + 1 ≤ ((J.prefixUnion l).filter (· ≤ m)).card := by
      rw [card_filter_prefixUnion_le J l m]
      calc a.1 + 1 = (Finset.Iic a).card := by simp [Fin.card_Iic]
        _ ≤ _ := Finset.card_le_card hIic
    have hIge : a.1 + 1 ≤ ((I.prefixUnion l).filter (· ≤ m)).card := hJge.trans (hcard l m)
    by_contra hlt
    push Not at hlt
    have hIio :
        Finset.univ.filter (fun b : Fin (prefixSize w l) ↦ I.sortedElem l b ≤ m) ⊆
          Finset.Iio a := fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact Finset.mem_Iio.mpr ((I.sortedElem_lt_iff l).mp (lt_of_le_of_lt hb hlt))
    have hIle : ((I.prefixUnion l).filter (· ≤ m)).card ≤ a.1 := by
      rw [card_filter_prefixUnion_le I l m]
      calc _ ≤ (Finset.Iio a).card := Finset.card_le_card hIio
        _ = a.1 := by simp [Fin.card_Iio]
    omega

end GaleOrder

/-! ### Reversal anti-isomorphism and extremal partitions -/

section ExtremaAndReversal

variable {n N : ℕ} {w : Fin N → ℕ}

/-- The longest reversal permutation `reversePerm n` reverses the Gale/RTV partial order. -/
@[simp, grind =]
theorem reversePerm_smul_le_iff (I J : OrderedTuplePartition n N w) :
    reversePerm n • I ≤ reversePerm n • J ↔ J ≤ I := by
  simp only [le_def, sortedElem_reversePerm_smul, Fin.rev_le_rev]
  exact ⟨fun h l a ↦ by simpa using h l a.rev, fun h l a ↦ h l a.rev⟩

/-- The longest reversal permutation `reversePerm n` reverses strict Gale/RTV order. -/
@[simp, grind =]
theorem reversePerm_smul_lt_iff (I J : OrderedTuplePartition n N w) :
    reversePerm n • I < reversePerm n • J ↔ J < I := by
  simp only [lt_iff_le_not_ge, reversePerm_smul_le_iff]

/-- Order anti-isomorphism `OrderedTuplePartition n N w ≃o (OrderedTuplePartition n N w)ᵒᵈ`
induced by the longest reversal involution `reversePerm n`. -/
def reverseOrderIso (n N : ℕ) (w : Fin N → ℕ) :
    OrderedTuplePartition n N w ≃o (OrderedTuplePartition n N w)ᵒᵈ where
  toFun I := OrderDual.toDual (reversePerm n • I)
  invFun I := reversePerm n • OrderDual.ofDual I
  left_inv I := by simp
  right_inv I := by simp
  map_rel_iff' {I J} := by
    change OrderDual.toDual (reversePerm n • I) ≤ OrderDual.toDual (reversePerm n • J) ↔ I ≤ J
    rw [OrderDual.toDual_le_toDual]
    exact reversePerm_smul_le_iff J I

lemma reverseOrderIso_def (n N : ℕ) (w : Fin N → ℕ) (I : OrderedTuplePartition n N w) :
    reverseOrderIso n N w I = OrderDual.toDual (reversePerm n • I) :=
  by rfl

@[simp, grind =]
lemma reverseOrderIso_apply (n N : ℕ) (w : Fin N → ℕ) (I : OrderedTuplePartition n N w) :
    OrderDual.ofDual (reverseOrderIso n N w I) = reversePerm n • I :=
  by rfl

@[simp, grind =]
lemma reverseOrderIso_symm_apply (n N : ℕ) (w : Fin N → ℕ)
    (I : (OrderedTuplePartition n N w)ᵒᵈ) :
    (reverseOrderIso n N w).symm I = reversePerm n • OrderDual.ofDual I :=
  by rfl

private lemma prefixSize_le_strictPrefixSize {k l : Fin N} (hkl : k < l) :
    prefixSize w k ≤ strictPrefixSize w l := by
  rw [prefixSize_def, strictPrefixSize_def]
  exact Finset.sum_le_sum_of_subset fun _ hx ↦
    Finset.mem_Iio.mpr (lt_of_le_of_lt (Finset.mem_Iic.mp hx) hkl)

/-- The minimal ordered tuple partition `I_min` for a part-size vector `w` summing to `n`,
assigning contiguous blocks `[∑_{k < l} w k, ∑_{k ≤ l} w k)` to each color `l`. -/
def minPartition (hsum : ∑ l : Fin N, w l = n) : OrderedTuplePartition n N w where
  parts l :=
    Finset.univ.filter (fun j : Fin n ↦ strictPrefixSize w l ≤ j.1 ∧ j.1 < prefixSize w l)
  pairwiseDisjoint := fun k l hkl ↦ by
    refine Finset.disjoint_filter.mpr fun j _ hk hl ↦ ?_
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have := prefixSize_le_strictPrefixSize (w := w) hlt; omega
    · have := prefixSize_le_strictPrefixSize (w := w) hgt; omega
  biUnion_eq_univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
    cases N with
    | zero =>
      have hn : n = 0 := by simpa using hsum.symm
      exact Fin.elim0 (hn ▸ j)
    | succ M =>
      have hne : (Finset.univ.filter (fun l : Fin (M + 1) ↦ j.1 < prefixSize w l)).Nonempty := by
        refine ⟨Fin.last M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [prefixSize_last, hsum]; exact j.2
      let l₀ := (Finset.univ.filter (fun l : Fin (M + 1) ↦ j.1 < prefixSize w l)).min' hne
      have hl₀_lt : j.1 < prefixSize w l₀ :=
        (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      refine ⟨l₀, ?_, hl₀_lt⟩
      by_cases hl₀0 : l₀ = 0
      · rw [hl₀0, strictPrefixSize_zero]
        exact Nat.zero_le _
      · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hl₀0
        rw [← hk, strictPrefixSize_succ]
        by_contra hlt
        push Not at hlt
        let S := Finset.univ.filter (fun l : Fin (M + 1) ↦ j.1 < prefixSize w l)
        have hmem : k.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle : l₀ ≤ k.castSucc := Finset.min'_le S k.castSucc hmem
        rw [← hk] at hle
        exact not_lt_of_ge hle k.castSucc_lt_succ
  card_parts l := by
    have hle : prefixSize w l ≤ n := (prefixSize_le_sum w l).trans_eq hsum
    have hadd := strictPrefixSize_add_part w l
    let f : Fin (w l) ↪ Fin n :=
      ⟨fun a ↦ ⟨strictPrefixSize w l + a.1, by omega⟩,
        fun a b hab ↦ Fin.ext (Nat.add_left_cancel (congr_arg Fin.val hab))⟩
    have himg : (Finset.univ : Finset (Fin (w l))).map f =
        Finset.univ.filter
          (fun j : Fin n ↦ strictPrefixSize w l ≤ j.1 ∧ j.1 < prefixSize w l) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨a, rfl⟩
        change strictPrefixSize w l ≤ strictPrefixSize w l + a.1 ∧
          strictPrefixSize w l + a.1 < prefixSize w l
        have ha : a.1 < w l := a.2
        omega
      · rintro ⟨hj1, hj2⟩
        refine ⟨⟨j.1 - strictPrefixSize w l, by omega⟩, Fin.ext ?_⟩
        change strictPrefixSize w l + (j.1 - strictPrefixSize w l) = j.1
        omega
    rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma minPartition_def (hsum : ∑ l : Fin N, w l = n) (l : Fin N) :
    (minPartition hsum).parts l =
      Finset.univ.filter (fun j : Fin n ↦ strictPrefixSize w l ≤ j.1 ∧ j.1 < prefixSize w l) :=
  by rfl

lemma mem_parts_minPartition_iff (hsum : ∑ l : Fin N, w l = n) (l : Fin N) (j : Fin n) :
    j ∈ (minPartition hsum).parts l ↔ strictPrefixSize w l ≤ j.1 ∧ j.1 < prefixSize w l := by
  simp [minPartition_def]

lemma mem_prefixUnion_minPartition_iff (hsum : ∑ l : Fin N, w l = n) (l : Fin N) (j : Fin n) :
    j ∈ (minPartition hsum).prefixUnion l ↔ j.1 < prefixSize w l := by
  rw [prefixUnion_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hkl, hjk⟩
    exact lt_of_lt_of_le ((mem_parts_minPartition_iff hsum k j).mp hjk).2
      (prefixSize_mono w (Finset.mem_Iic.mp hkl))
  · intro hj
    obtain ⟨k, hjk, _⟩ := (minPartition hsum).existsUnique_mem_parts j
    refine ⟨k, Finset.mem_Iic.mpr ?_, hjk⟩
    by_contra hgt
    push Not at hgt
    have h1 := ((mem_parts_minPartition_iff hsum k j).mp hjk).1
    have h2 := prefixSize_le_strictPrefixSize (w := w) hgt
    omega

/-- In `minPartition hsum`, the `a`-th sorted element of every prefix union has value `a`. -/
@[simp, grind =]
theorem val_sortedElem_minPartition (hsum : ∑ l : Fin N, w l = n) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    ((minPartition hsum).sortedElem l a : ℕ) = a.1 := by
  have hle : prefixSize w l ≤ n := (prefixSize_le_sum w l).trans_eq hsum
  have hfun : (fun b : Fin (prefixSize w l) ↦ Fin.castLE hle b) =
      (minPartition hsum).sortedElem l :=
    (minPartition hsum).sortedElem_eq_of_strictMono l
      (fun b ↦ (mem_prefixUnion_minPartition_iff hsum l _).mpr b.2)
      (fun _ _ hab ↦ hab)
  simpa using congr_arg Fin.val (congr_fun hfun.symm a)

/-- `minPartition hsum` is the least element of `OrderedTuplePartition n N w` in the Gale/RTV
partial order. -/
theorem minPartition_le (hsum : ∑ l : Fin N, w l = n) (I : OrderedTuplePartition n N w) :
    minPartition hsum ≤ I := by
  rw [le_def]
  intro l a
  rw [Fin.le_def, val_sortedElem_minPartition]
  exact I.le_val_sortedElem l a

/-- Any partition `I ≤ minPartition hsum` equals `minPartition hsum`. -/
lemma eq_minPartition_of_le (hsum : ∑ l : Fin N, w l = n) {I : OrderedTuplePartition n N w}
    (h : I ≤ minPartition hsum) : I = minPartition hsum :=
  le_antisymm h (minPartition_le hsum I)

/-- The maximal ordered tuple partition `I_max = reversePerm n • minPartition hsum` for a
part-size vector `w` summing to `n`. -/
def maxPartition (hsum : ∑ l : Fin N, w l = n) : OrderedTuplePartition n N w :=
  reversePerm n • minPartition hsum

lemma maxPartition_def (hsum : ∑ l : Fin N, w l = n) :
    maxPartition hsum = reversePerm n • minPartition hsum :=
  by rfl

@[simp, grind =]
lemma reversePerm_smul_minPartition (hsum : ∑ l : Fin N, w l = n) :
    reversePerm n • minPartition hsum = maxPartition hsum :=
  by rfl

@[simp, grind =]
lemma reversePerm_smul_maxPartition (hsum : ∑ l : Fin N, w l = n) :
    reversePerm n • maxPartition hsum = minPartition hsum := by
  rw [maxPartition_def, reversePerm_smul_smul]

lemma mem_prefixUnion_maxPartition_iff (hsum : ∑ l : Fin N, w l = n) (l : Fin N) (j : Fin n) :
    j ∈ (maxPartition hsum).prefixUnion l ↔ n - prefixSize w l ≤ j.1 := by
  have hle : prefixSize w l ≤ n := (prefixSize_le_sum w l).trans_eq hsum
  rw [maxPartition_def, prefixUnion_smul, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' := (mem_prefixUnion_minPartition_iff hsum l i).mp hi
    rw [Equiv.coe_toEmbedding, val_reversePerm]
    omega
  · intro hj
    refine ⟨j.rev, (mem_prefixUnion_minPartition_iff hsum l j.rev).mpr ?_, by simp⟩
    rw [Fin.val_rev]
    omega

/-- In `maxPartition hsum`, the `a`-th sorted element of the `l`-th prefix union has value
`n - prefixSize w l + a`. -/
@[simp, grind =]
theorem val_sortedElem_maxPartition (hsum : ∑ l : Fin N, w l = n) (l : Fin N)
    (a : Fin (prefixSize w l)) :
    ((maxPartition hsum).sortedElem l a : ℕ) = n - prefixSize w l + a.1 := by
  have hle : prefixSize w l ≤ n := (prefixSize_le_sum w l).trans_eq hsum
  rw [maxPartition_def, sortedElem_reversePerm_smul, Fin.val_rev, val_sortedElem_minPartition,
    Fin.val_rev]
  omega

/-- `maxPartition hsum` is the greatest element of `OrderedTuplePartition n N w` in the Gale/RTV
partial order. -/
theorem le_maxPartition (hsum : ∑ l : Fin N, w l = n) (I : OrderedTuplePartition n N w) :
    I ≤ maxPartition hsum := by
  rw [maxPartition_def, ← reversePerm_smul_le_iff, reversePerm_smul_smul]
  exact minPartition_le hsum (reversePerm n • I)

/-- Any partition `maxPartition hsum ≤ I` equals `maxPartition hsum`. -/
lemma eq_maxPartition_of_le (hsum : ∑ l : Fin N, w l = n) {I : OrderedTuplePartition n N w}
    (h : maxPartition hsum ≤ I) : I = maxPartition hsum :=
  le_antisymm (le_maxPartition hsum I) h

end ExtremaAndReversal

/-! ### Transpositions and adjacent transpositions -/

section Transpositions

variable {n N : ℕ} {w : Fin N → ℕ}

/-- Swapping two positions of the same color leaves an ordered tuple partition unchanged. -/
theorem swap_smul_eq_self (I : OrderedTuplePartition n N w) {i j : Fin n}
    (hcol : I.colorOf i = I.colorOf j) :
    Equiv.swap i j • I = I := by
  apply colorOf_injective
  ext x
  rw [colorOf_smul, Equiv.swap_inv]
  by_cases hxi : x = i
  · subst hxi; simp [hcol]
  · by_cases hxj : x = j
    · subst hxj; simp [hcol]
    · simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]

private lemma card_filter_swap_le_of_mem_not_mem {S : Finset (Fin n)} {i j : Fin n}
    (hij : i < j) (hi : i ∈ S) (hj : j ∉ S) (m : Fin n) :
    ((S.map (Equiv.swap i j).toEmbedding).filter (· ≤ m)).card ≤ (S.filter (· ≤ m)).card := by
  have hmap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
    ext x
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyi : y = i
      · subst hyi; exact Or.inl (by simp)
      · by_cases hyj : y = j
        · subst hyj; exact (hj hy).elim
        · exact Or.inr ⟨by rwa [Equiv.swap_apply_of_ne_of_ne hyi hyj],
            by rwa [Equiv.swap_apply_of_ne_of_ne hyi hyj]⟩
    · rintro (rfl | ⟨hxi, hxS⟩)
      · exact ⟨i, hi, by simp⟩
      · exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxi fun h ↦ hj (h ▸ hxS)⟩
  rw [hmap]
  by_cases hjm : j ≤ m
  · have h1 : (insert j (S.erase i)).filter (· ≤ m) = insert j ((S.filter (· ≤ m)).erase i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨h, hxm⟩ ↦ h.elim (fun h' ↦ Or.inl h') (fun ⟨hxi, hxS⟩ ↦ Or.inr ⟨hxi, hxS, hxm⟩),
        fun h ↦ h.elim (fun h' ↦ ⟨Or.inl h', h' ▸ hjm⟩)
          (fun ⟨hxi, hxS, hxm⟩ ↦ ⟨Or.inr ⟨hxi, hxS⟩, hxm⟩)⟩
    have hjnot : j ∉ (S.filter (· ≤ m)).erase i :=
      fun h ↦ hj (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    have hifilt : i ∈ S.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hi, hij.le.trans hjm⟩
    rw [h1, Finset.card_insert_of_notMem hjnot, Finset.card_erase_of_mem hifilt]
    have hpos : 0 < (S.filter (· ≤ m)).card := Finset.card_pos.mpr ⟨i, hifilt⟩
    omega
  · exact Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hx ⊢
      rcases hx with ⟨rfl | ⟨_, hxS⟩, hxm⟩
      · exact (hjm hxm).elim
      · exact ⟨hxS, hxm⟩

/-- If `i < j` and `I.colorOf i < I.colorOf j`, then swapping `i` and `j` yields a strictly larger
partition in the Gale/RTV partial order: `I < Equiv.swap i j • I`. -/
theorem lt_swap_smul (I : OrderedTuplePartition n N w) {i j : Fin n}
    (hij : i < j) (hcol : I.colorOf i < I.colorOf j) :
    I < Equiv.swap i j • I := by
  have hle : I ≤ Equiv.swap i j • I := by
    rw [le_iff_card_filter_le]
    intro l m
    rw [prefixUnion_smul]
    by_cases hi : i ∈ I.prefixUnion l
    · by_cases hj : j ∈ I.prefixUnion l
      · have hfix : (I.prefixUnion l).map (Equiv.swap i j).toEmbedding = I.prefixUnion l := by
          ext x
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, hy, rfl⟩
            by_cases hyi : y = i
            · subst hyi; simpa using hj
            · by_cases hyj : y = j
              · subst hyj; simpa using hi
              · rwa [Equiv.swap_apply_of_ne_of_ne hyi hyj]
          · intro hx
            refine ⟨Equiv.swap i j x, ?_, by simp⟩
            by_cases hxi : x = i
            · subst hxi; simpa using hj
            · by_cases hxj : x = j
              · subst hxj; simpa using hi
              · rwa [Equiv.swap_apply_of_ne_of_ne hxi hxj]
        rw [hfix]
      · exact card_filter_swap_le_of_mem_not_mem hij hi hj m
    · have hj : j ∉ I.prefixUnion l := fun hjmem ↦
        hi ((I.mem_prefixUnion_iff l i).mpr (hcol.le.trans ((I.mem_prefixUnion_iff l j).mp hjmem)))
      have hfix : (I.prefixUnion l).map (Equiv.swap i j).toEmbedding = I.prefixUnion l := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hyi : y ≠ i := fun h ↦ hi (h ▸ hy)
          have hyj : y ≠ j := fun h ↦ hj (h ▸ hy)
          rwa [Equiv.swap_apply_of_ne_of_ne hyi hyj]
        · intro hx
          have hxi : x ≠ i := fun h ↦ hi (h ▸ hx)
          have hxj : x ≠ j := fun h ↦ hj (h ▸ hx)
          exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
      rw [hfix]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hci := congr_arg (fun K ↦ K.colorOf i) heq
  rw [colorOf_smul, Equiv.swap_inv, Equiv.swap_apply_left] at hci
  exact hcol.ne hci

/-- If `i < j` and `I.colorOf j < I.colorOf i`, then swapping `i` and `j` yields a strictly smaller
partition in the Gale/RTV partial order: `Equiv.swap i j • I < I`. -/
theorem swap_smul_lt (I : OrderedTuplePartition n N w) {i j : Fin n}
    (hij : i < j) (hcol : I.colorOf j < I.colorOf i) :
    Equiv.swap i j • I < I := by
  have hcol' : (Equiv.swap i j • I).colorOf i < (Equiv.swap i j • I).colorOf j := by
    simpa [colorOf_smul] using hcol
  have hlt := lt_swap_smul (Equiv.swap i j • I) hij hcol'
  rwa [← mul_smul, Equiv.swap_mul_self, one_smul] at hlt

/-- Adjacent transposition monotonicity: if `I.colorOf i.castSucc < I.colorOf i.succ`, then
applying the adjacent transposition `s_i = Equiv.swap i.castSucc i.succ` gives a strictly larger
partition `I < s_i • I`. -/
theorem lt_adjSwap_smul {m : ℕ} (I : OrderedTuplePartition (m + 1) N w) (i : Fin m)
    (hcol : I.colorOf i.castSucc < I.colorOf i.succ) :
    I < Equiv.swap i.castSucc i.succ • I :=
  lt_swap_smul I i.castSucc_lt_succ hcol

/-- Adjacent transposition descent: if `I.colorOf i.succ < I.colorOf i.castSucc`, then applying
the adjacent transposition `s_i = Equiv.swap i.castSucc i.succ` gives a strictly smaller
partition `s_i • I < I`. -/
theorem adjSwap_smul_lt {m : ℕ} (I : OrderedTuplePartition (m + 1) N w) (i : Fin m)
    (hcol : I.colorOf i.succ < I.colorOf i.castSucc) :
    Equiv.swap i.castSucc i.succ • I < I :=
  swap_smul_lt I i.castSucc_lt_succ hcol

end Transpositions

/-! ### Shifted concatenation, associativity, and unshuffle decompositions -/

section AppendAndUnshuffle

variable {m n k N : ℕ} {w w' w'' : Fin N → ℕ}

/-- Any subset mapped via `Fin.castAddEmb n` is disjoint from any subset mapped via
`Fin.natAddEmb m`. -/
lemma disjoint_map_castAdd_natAdd (s : Finset (Fin m)) (t : Finset (Fin n)) :
    Disjoint (s.map (Fin.castAddEmb n)) (t.map (Fin.natAddEmb m)) := by
  rw [Finset.disjoint_left]
  intro x hxs hxt
  rcases Finset.mem_map.mp hxs with ⟨a, _, rfl⟩
  rcases Finset.mem_map.mp hxt with ⟨b, _, hab⟩
  have hval := congr_arg Fin.val hab
  simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.castAddEmb_apply, Fin.val_castAdd] at hval
  omega

/-- Shifted concatenation `I.append J` (Konno's $I + I'$) of `I : OrderedTuplePartition m N w`
and `J : OrderedTuplePartition n N w'`, placing `I` on `[0, m)` and `J` shifted by `m` on
`[m, m + n)`. -/
def append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    OrderedTuplePartition (m + n) N (w + w') where
  parts l := (I.parts l).map (Fin.castAddEmb n) ∪ (J.parts l).map (Fin.natAddEmb m)
  pairwiseDisjoint := fun a b hab ↦
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨(Finset.disjoint_map _).mpr (I.parts_disjoint hab),
          disjoint_map_castAdd_natAdd (I.parts a) (J.parts b)⟩,
       Finset.disjoint_union_right.mpr
        ⟨(disjoint_map_castAdd_natAdd (I.parts b) (J.parts a)).symm,
          (Finset.disjoint_map _).mpr (J.parts_disjoint hab)⟩⟩
  biUnion_eq_univ := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply, iff_true]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · obtain ⟨l, hl, _⟩ := I.existsUnique_mem_parts i
      exact ⟨l, Or.inl ⟨i, hl, rfl⟩⟩
    · obtain ⟨l, hl, _⟩ := J.existsUnique_mem_parts j
      exact ⟨l, Or.inr ⟨j, hl, rfl⟩⟩
  card_parts l := by
    rw [Finset.card_union_of_disjoint (disjoint_map_castAdd_natAdd (I.parts l) (J.parts l)),
      Finset.card_map, Finset.card_map, I.card_parts l, J.card_parts l, Pi.add_apply]

lemma append_def (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    (I.append J).parts =
      fun l ↦ (I.parts l).map (Fin.castAddEmb n) ∪ (J.parts l).map (Fin.natAddEmb m) :=
  by rfl

@[simp, grind =]
lemma parts_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w')
    (l : Fin N) :
    (I.append J).parts l =
      (I.parts l).map (Fin.castAddEmb n) ∪ (J.parts l).map (Fin.natAddEmb m) :=
  by rfl

@[simp, grind =]
lemma colorOf_append_castAdd (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w')
    (i : Fin m) :
    (I.append J).colorOf (Fin.castAdd n i) = I.colorOf i := by
  rw [colorOf_eq_iff, parts_append, Finset.mem_union]
  exact Or.inl (Finset.mem_map.mpr ⟨i, I.mem_parts_colorOf i, rfl⟩)

@[simp, grind =]
lemma colorOf_append_natAdd (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w')
    (j : Fin n) :
    (I.append J).colorOf (Fin.natAdd m j) = J.colorOf j := by
  rw [colorOf_eq_iff, parts_append, Finset.mem_union]
  exact Or.inr (Finset.mem_map.mpr ⟨j, J.mem_parts_colorOf j, rfl⟩)

/-- The color word of `I.append J` is the concatenation `Fin.addCases I.colorOf J.colorOf`. -/
theorem colorOf_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    (I.append J).colorOf = Fin.addCases I.colorOf J.colorOf := by
  ext x
  refine Fin.addCases (fun _ ↦ by simp [Fin.addCases_left])
    (fun _ ↦ by simp [Fin.addCases_right]) x

/-- The `l`-th prefix union of `I.append J` is the disjoint union of the embedded prefix unions of
`I` and `J`. -/
@[simp, grind =]
theorem prefixUnion_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w')
    (l : Fin N) :
    (I.append J).prefixUnion l =
      (I.prefixUnion l).map (Fin.castAddEmb n) ∪ (J.prefixUnion l).map (Fin.natAddEmb m) := by
  ext x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · simp only [mem_prefixUnion_iff, colorOf_append_castAdd, Finset.mem_union, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    refine ⟨fun hi ↦ Or.inl ⟨i, hi, rfl⟩, ?_⟩
    rintro (⟨i', hi', hEq⟩ | ⟨_, _, hEq⟩)
    · exact (Fin.castAdd_injective m n hEq) ▸ hi'
    · have hval := congr_arg Fin.val hEq; simp at hval; omega
  · simp only [mem_prefixUnion_iff, colorOf_append_natAdd, Finset.mem_union, Finset.mem_map,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    refine ⟨fun hj ↦ Or.inr ⟨j, hj, rfl⟩, ?_⟩
    rintro (⟨_, _, hEq⟩ | ⟨j', hj', hEq⟩)
    · have hval := congr_arg Fin.val hEq; simp at hval; omega
    · exact (Fin.natAdd_injective n m hEq) ▸ hj'

private lemma sortedElem_append_eq_addCases (I : OrderedTuplePartition m N w)
    (J : OrderedTuplePartition n N w') (l : Fin N) :
    (fun c : Fin (prefixSize (w + w') l) ↦
      Fin.addCases (fun a ↦ Fin.castAdd n (I.sortedElem l a))
        (fun b ↦ Fin.natAdd m (J.sortedElem l b))
        (c.cast (prefixSize_add w w' l))) =
      (I.append J).sortedElem l := by
  refine (I.append J).sortedElem_eq_of_strictMono l (fun c ↦ ?_) (fun c₁ c₂ hc ↦ ?_)
  · rw [prefixUnion_append, Finset.mem_union]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (c.cast (prefixSize_add w w' l))
    · rw [Fin.addCases_left]
      exact Or.inl (Finset.mem_map.mpr ⟨I.sortedElem l a, I.sortedElem_mem_prefixUnion l a, rfl⟩)
    · rw [Fin.addCases_right]
      exact Or.inr (Finset.mem_map.mpr ⟨J.sortedElem l b, J.sortedElem_mem_prefixUnion l b, rfl⟩)
  · have hc' : c₁.cast (prefixSize_add w w' l) < c₂.cast (prefixSize_add w w' l) := hc
    revert hc'
    generalize c₁.cast (prefixSize_add w w' l) = x₁
    generalize c₂.cast (prefixSize_add w w' l) = x₂
    refine Fin.addCases (fun a₁ ↦ ?_) (fun b₁ ↦ ?_) x₁
    · refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) x₂
      · intro hlt
        rw [Fin.addCases_left, Fin.addCases_left]
        have ha : a₁ < a₂ := Fin.lt_def.mpr (by
          rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at hlt
          exact hlt)
        have hI := I.sortedElem_strictMono l ha
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
        exact hI
      · intro _
        rw [Fin.addCases_left, Fin.addCases_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        exact lt_of_lt_of_le (I.sortedElem l a₁).2 (Nat.le_add_right m _)
    · refine Fin.addCases (fun a₂ ↦ ?_) (fun b₂ ↦ ?_) x₂
      · intro hlt
        exfalso
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hlt
        exact not_lt_of_ge (Nat.le_add_right (prefixSize w l) b₁.1) (lt_of_lt_of_le hlt a₂.2.le)
      · intro hlt
        rw [Fin.addCases_right, Fin.addCases_right]
        have hb : b₁ < b₂ := by
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
          exact Fin.lt_def.mpr (by omega)
        have hJ := J.sortedElem_strictMono l hb
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
        exact Nat.add_lt_add_left hJ m

/-- Sorted elements of `I.append J` on the left block recover `Fin.castAdd n (I.sortedElem l a)`. -/
@[simp, grind =]
theorem sortedElem_append_castAdd (I : OrderedTuplePartition m N w)
    (J : OrderedTuplePartition n N w') (l : Fin N) (a : Fin (prefixSize w l)) :
    (I.append J).sortedElem l
        ((Fin.castAdd (prefixSize w' l) a).cast (prefixSize_add w w' l).symm) =
      Fin.castAdd n (I.sortedElem l a) := by
  have h := congr_fun (sortedElem_append_eq_addCases I J l)
    ((Fin.castAdd (prefixSize w' l) a).cast (prefixSize_add w w' l).symm)
  simpa [Fin.addCases_left] using h.symm

/-- Sorted elements of `I.append J` on the right block recover `Fin.natAdd m (J.sortedElem l b)`. -/
@[simp, grind =]
theorem sortedElem_append_natAdd (I : OrderedTuplePartition m N w)
    (J : OrderedTuplePartition n N w') (l : Fin N) (b : Fin (prefixSize w' l)) :
    (I.append J).sortedElem l
        ((Fin.natAdd (prefixSize w l) b).cast (prefixSize_add w w' l).symm) =
      Fin.natAdd m (J.sortedElem l b) := by
  have h := congr_fun (sortedElem_append_eq_addCases I J l)
    ((Fin.natAdd (prefixSize w l) b).cast (prefixSize_add w w' l).symm)
  simpa [Fin.addCases_right] using h.symm

/-- Shifted concatenation preserves and reflects the Gale/RTV partial order componentwise:
`I₁.append J₁ ≤ I₂.append J₂ ↔ I₁ ≤ I₂ ∧ J₁ ≤ J₂`. -/
@[simp, grind =]
theorem append_le_append_iff {I₁ I₂ : OrderedTuplePartition m N w}
    {J₁ J₂ : OrderedTuplePartition n N w'} :
    I₁.append J₁ ≤ I₂.append J₂ ↔ I₁ ≤ I₂ ∧ J₁ ≤ J₂ := by
  rw [le_def, le_def, le_def]
  constructor
  · intro h
    refine ⟨fun l a ↦ ?_, fun l b ↦ ?_⟩
    · have ha := h l ((Fin.castAdd (prefixSize w' l) a).cast (prefixSize_add w w' l).symm)
      rw [sortedElem_append_castAdd, sortedElem_append_castAdd, Fin.le_def, Fin.val_castAdd,
        Fin.val_castAdd] at ha
      exact Fin.le_def.mpr ha
    · have hb := h l ((Fin.natAdd (prefixSize w l) b).cast (prefixSize_add w w' l).symm)
      rw [sortedElem_append_natAdd, sortedElem_append_natAdd, Fin.le_def, Fin.val_natAdd,
        Fin.val_natAdd] at hb
      exact Fin.le_def.mpr (Nat.le_of_add_le_add_left hb)
  · rintro ⟨hI, hJ⟩ l c
    have hc : c = (c.cast (prefixSize_add w w' l)).cast (prefixSize_add w w' l).symm := by simp
    rw [hc]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) (c.cast (prefixSize_add w w' l))
    · rw [sortedElem_append_castAdd, sortedElem_append_castAdd, Fin.le_def, Fin.val_castAdd,
        Fin.val_castAdd]
      exact hI l a
    · rw [sortedElem_append_natAdd, sortedElem_append_natAdd, Fin.le_def, Fin.val_natAdd,
        Fin.val_natAdd]
      exact Nat.add_le_add_left (hJ l b) m

/-- Associativity of shifted concatenation up to the canonical arithmetic casts. -/
theorem append_assoc (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w')
    (K : OrderedTuplePartition k N w'') :
    (I.append J).append K =
      cast (Nat.add_assoc m n k).symm (add_assoc w w' w'').symm (I.append (J.append K)) := by
  apply colorOf_injective
  ext x
  rw [colorOf_cast]
  refine Fin.addCases (fun ij ↦ ?_) (fun r ↦ ?_) x
  · rw [colorOf_append_castAdd]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ij
    · have hcast :
          (Fin.castAdd k (Fin.castAdd n i)).cast (Nat.add_assoc m n k) = Fin.castAdd (n + k) i :=
        Fin.ext rfl
      rw [colorOf_append_castAdd, hcast, colorOf_append_castAdd]
    · have hcast :
          (Fin.castAdd k (Fin.natAdd m j)).cast (Nat.add_assoc m n k) =
            Fin.natAdd m (Fin.castAdd k j) :=
        Fin.ext rfl
      rw [colorOf_append_natAdd, hcast, colorOf_append_natAdd, colorOf_append_castAdd]
  · have hcast :
        (Fin.natAdd (m + n) r).cast (Nat.add_assoc m n k) = Fin.natAdd m (Fin.natAdd n r) := by
      ext; simp [Nat.add_assoc]
    rw [colorOf_append_natAdd, hcast, colorOf_append_natAdd, colorOf_append_natAdd]

/-- Reversal anti-homomorphism for shifted concatenation: reversing `I.append J` yields the
concatenation of reversed `J` followed by reversed `I`. -/
theorem reversePerm_smul_append (I : OrderedTuplePartition m N w)
    (J : OrderedTuplePartition n N w') :
    reversePerm (m + n) • (I.append J) =
      cast (Nat.add_comm n m) (add_comm w' w) ((reversePerm n • J).append (reversePerm m • I)) := by
  apply colorOf_injective
  ext x
  rw [colorOf_smul, reversePerm_inv, reversePerm_apply, colorOf_cast]
  generalize hx' : x.cast (Nat.add_comm n m).symm = y
  have hxy : x = y.cast (Nat.add_comm n m) := by ext; simp [← hx']
  subst hxy
  refine Fin.addCases (fun j ↦ ?_) (fun i ↦ ?_) y
  · have hrev : ((Fin.castAdd m j).cast (Nat.add_comm n m)).rev = Fin.natAdd m j.rev := by
      ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]; omega
    rw [hrev, colorOf_append_natAdd, colorOf_append_castAdd, colorOf_smul, reversePerm_inv,
      reversePerm_apply]
  · have hrev : ((Fin.natAdd n i).cast (Nat.add_comm n m)).rev = Fin.castAdd n i.rev := by
      ext; simp only [Fin.val_rev, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]; omega
    rw [hrev, colorOf_append_castAdd, colorOf_append_natAdd, colorOf_smul, reversePerm_inv,
      reversePerm_apply]

/-- Direct sum (block permutation) `σ ⊕ τ ∈ Equiv.Perm (Fin (m + n))` acting as `σ` on `[0, m)`
and as `τ` shifted by `m` on `[m, m + n)`. -/
def blockPerm (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ)

lemma blockPerm_def (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    blockPerm σ τ = finSumFinEquiv.permCongr (Equiv.Perm.sumCongr σ τ) :=
  by rfl

@[simp, grind =]
lemma blockPerm_castAdd (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (i : Fin m) :
    blockPerm σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  simp [blockPerm_def, Equiv.permCongr_apply]

@[simp, grind =]
lemma blockPerm_natAdd (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    blockPerm σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  simp [blockPerm_def, Equiv.permCongr_apply]

@[simp, grind =]
lemma blockPerm_one : blockPerm (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x
  refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x

@[simp, grind =]
lemma blockPerm_mul (σ₁ σ₂ : Equiv.Perm (Fin m)) (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    blockPerm (σ₁ * σ₂) (τ₁ * τ₂) = blockPerm σ₁ τ₁ * blockPerm σ₂ τ₂ := by
  ext x
  refine Fin.addCases (fun _ ↦ by simp [Equiv.Perm.mul_apply])
    (fun _ ↦ by simp [Equiv.Perm.mul_apply]) x

@[simp, grind =]
lemma blockPerm_inv (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (blockPerm σ τ)⁻¹ = blockPerm σ⁻¹ τ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← blockPerm_mul, mul_inv_cancel, mul_inv_cancel, blockPerm_one]

/-- Block-permutation equivariance of shifted concatenation:
`(σ ⊕ τ) • (I.append J) = (σ • I).append (τ • J)`. -/
@[simp, grind =]
theorem blockPerm_smul_append (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    blockPerm σ τ • (I.append J) = (σ • I).append (τ • J) := by
  apply colorOf_injective
  ext x
  rw [colorOf_smul, blockPerm_inv]
  refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x

/-- Left-block part-size vector obtained by restricting `K : OrderedTuplePartition (m + n) N w''`
to the first `m` coordinates. -/
def leftWeights (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') (l : Fin N) : ℕ :=
  (Finset.univ.filter (fun i : Fin m ↦ K.colorOf (Fin.castAdd n i) = l)).card

lemma leftWeights_def (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') (l : Fin N) :
    leftWeights m n K l =
      (Finset.univ.filter (fun i : Fin m ↦ K.colorOf (Fin.castAdd n i) = l)).card :=
  by rfl

/-- Right-block part-size vector obtained by restricting `K : OrderedTuplePartition (m + n) N w''`
to the last `n` coordinates. -/
def rightWeights (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') (l : Fin N) : ℕ :=
  (Finset.univ.filter (fun j : Fin n ↦ K.colorOf (Fin.natAdd m j) = l)).card

lemma rightWeights_def (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') (l : Fin N) :
    rightWeights m n K l =
      (Finset.univ.filter (fun j : Fin n ↦ K.colorOf (Fin.natAdd m j) = l)).card :=
  by rfl

/-- The left and right cut weights of `K : OrderedTuplePartition (m + n) N w''` sum to `w''`. -/
@[simp, grind =]
theorem leftWeights_add_rightWeights (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') :
    leftWeights m n K + rightWeights m n K = w'' := by
  ext l
  rw [Pi.add_apply, leftWeights_def, rightWeights_def, ← K.card_filter_colorOf l]
  let sL := (Finset.univ.filter (fun i : Fin m ↦ K.colorOf (Fin.castAdd n i) = l)).map
    (Fin.castAddEmb n)
  let sR := (Finset.univ.filter (fun j : Fin n ↦ K.colorOf (Fin.natAdd m j) = l)).map
    (Fin.natAddEmb m)
  have hunion : sL ∪ sR = Finset.univ.filter (fun x : Fin (m + n) ↦ K.colorOf x = l) := by
    ext x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · simp only [sL, sR, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine ⟨?_, fun h ↦ Or.inl ⟨i, h, rfl⟩⟩
      rintro (⟨i', hi', hEq⟩ | ⟨_, _, hEq⟩)
      · exact (Fin.castAdd_injective m n hEq) ▸ hi'
      · have hval := congr_arg Fin.val hEq; simp at hval; omega
    · simp only [sL, sR, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
      refine ⟨?_, fun h ↦ Or.inr ⟨j, h, rfl⟩⟩
      rintro (⟨_, _, hEq⟩ | ⟨j', hj', hEq⟩)
      · have hval := congr_arg Fin.val hEq; simp at hval; omega
      · exact (Fin.natAdd_injective n m hEq) ▸ hj'
  rw [← hunion, Finset.card_union_of_disjoint (disjoint_map_castAdd_natAdd _ _),
    Finset.card_map, Finset.card_map]

/-- Left restriction of `K : OrderedTuplePartition (m + n) N w''` to the first `m` positions. -/
def takeLeft (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') :
    OrderedTuplePartition m N (leftWeights m n K) :=
  ofColorWord (fun i : Fin m ↦ K.colorOf (Fin.castAdd n i))
    (fun l ↦ (leftWeights_def m n K l).symm)

lemma takeLeft_def (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') :
    takeLeft m n K = ofColorWord (fun i : Fin m ↦ K.colorOf (Fin.castAdd n i))
      (fun l ↦ (leftWeights_def m n K l).symm) :=
  by rfl

@[simp, grind =]
lemma colorOf_takeLeft (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') (i : Fin m) :
    (takeLeft m n K).colorOf i = K.colorOf (Fin.castAdd n i) := by
  rw [takeLeft_def, colorOf_ofColorWord]

/-- Right restriction of `K : OrderedTuplePartition (m + n) N w''` to the last `n` positions. -/
def dropLeft (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') :
    OrderedTuplePartition n N (rightWeights m n K) :=
  ofColorWord (fun j : Fin n ↦ K.colorOf (Fin.natAdd m j))
    (fun l ↦ (rightWeights_def m n K l).symm)

lemma dropLeft_def (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') :
    dropLeft m n K = ofColorWord (fun j : Fin n ↦ K.colorOf (Fin.natAdd m j))
      (fun l ↦ (rightWeights_def m n K l).symm) :=
  by rfl

@[simp, grind =]
lemma colorOf_dropLeft (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') (j : Fin n) :
    (dropLeft m n K).colorOf j = K.colorOf (Fin.natAdd m j) := by
  rw [dropLeft_def, colorOf_ofColorWord]

/-- Reassembling the left and right cut restrictions recovers `K`. -/
@[simp, grind =]
theorem takeLeft_append_dropLeft (m n : ℕ) (K : OrderedTuplePartition (m + n) N w'') :
    cast rfl (leftWeights_add_rightWeights m n K)
      ((takeLeft m n K).append (dropLeft m n K)) = K := by
  apply colorOf_injective
  ext x
  rw [colorOf_cast]
  refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) x

@[simp, grind =]
lemma leftWeights_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    leftWeights m n (I.append J) = w := by
  ext l; simp [leftWeights_def, I.card_parts l]

@[simp, grind =]
lemma rightWeights_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    rightWeights m n (I.append J) = w' := by
  ext l; simp [rightWeights_def, J.card_parts l]

@[simp, grind =]
lemma takeLeft_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    cast rfl (leftWeights_append I J) (takeLeft m n (I.append J)) = I := by
  apply colorOf_injective; ext i; simp

@[simp, grind =]
lemma dropLeft_append (I : OrderedTuplePartition m N w) (J : OrderedTuplePartition n N w') :
    cast rfl (rightWeights_append I J) (dropLeft m n (I.append J)) = J := by
  apply colorOf_injective; ext j; simp

/-- A permutation `σ : Equiv.Perm (Fin (m + n))` is an `(m, n)`-shuffle if it is strictly
increasing on the first `m` positions and strictly increasing on the last `n` positions. -/
def IsShufflePerm (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) : Prop :=
  StrictMono (fun i : Fin m ↦ σ (Fin.castAdd n i)) ∧
    StrictMono (fun j : Fin n ↦ σ (Fin.natAdd m j))

lemma isShufflePerm_iff (m n : ℕ) (σ : Equiv.Perm (Fin (m + n))) :
    IsShufflePerm m n σ ↔
      StrictMono (fun i : Fin m ↦ σ (Fin.castAdd n i)) ∧
        StrictMono (fun j : Fin n ↦ σ (Fin.natAdd m j)) :=
  by exact Iff.rfl

/-- Map underlying `shufflePermOfSubset S hS`, sending `Fin.castAdd n i` to the `i`-th element of
`S` and `Fin.natAdd m j` to the `j`-th element of `Sᶜ`. -/
def shuffleMapOfSubset (S : Finset (Fin (m + n))) (hS : S.card = m) :
    Fin (m + n) → Fin (m + n) :=
  Fin.addCases (S.orderEmbOfFin hS)
    (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega))

lemma shuffleMapOfSubset_def (S : Finset (Fin (m + n))) (hS : S.card = m) :
    shuffleMapOfSubset S hS =
      Fin.addCases (S.orderEmbOfFin hS)
        (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega)) :=
  by rfl

@[simp, grind =]
lemma shuffleMapOfSubset_castAdd (S : Finset (Fin (m + n))) (hS : S.card = m) (i : Fin m) :
    shuffleMapOfSubset S hS (Fin.castAdd n i) = S.orderEmbOfFin hS i := by
  simp [shuffleMapOfSubset_def, Fin.addCases_left]

@[simp, grind =]
lemma shuffleMapOfSubset_natAdd (S : Finset (Fin (m + n))) (hS : S.card = m) (j : Fin n) :
    shuffleMapOfSubset S hS (Fin.natAdd m j) =
      Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) j := by
  simp [shuffleMapOfSubset_def, Fin.addCases_right]

/-- `shuffleMapOfSubset S hS` is injective on `Fin (m + n)`. -/
lemma shuffleMapOfSubset_injective (S : Finset (Fin (m + n))) (hS : S.card = m) :
    Function.Injective (shuffleMapOfSubset S hS) := by
  have hSc : Sᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  intro x y
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x <;>
    refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y
  · rw [shuffleMapOfSubset_castAdd, shuffleMapOfSubset_castAdd]
    exact fun h ↦ congr_arg (Fin.castAdd n) ((S.orderEmbOfFin hS).injective h)
  · rw [shuffleMapOfSubset_castAdd, shuffleMapOfSubset_natAdd]
    intro h
    have hmemS := Finset.orderEmbOfFin_mem S hS i₁
    have hmemSc := Finset.orderEmbOfFin_mem Sᶜ hSc j₂
    rw [h] at hmemS
    exact (Finset.mem_compl.mp hmemSc hmemS).elim
  · rw [shuffleMapOfSubset_natAdd, shuffleMapOfSubset_castAdd]
    intro h
    have hmemSc := Finset.orderEmbOfFin_mem Sᶜ hSc j₁
    have hmemS := Finset.orderEmbOfFin_mem S hS i₂
    rw [← h] at hmemS
    exact (Finset.mem_compl.mp hmemSc hmemS).elim
  · rw [shuffleMapOfSubset_natAdd, shuffleMapOfSubset_natAdd]
    exact fun h ↦ congr_arg (Fin.natAdd m) ((Sᶜ.orderEmbOfFin hSc).injective h)

/-- The canonical `(m, n)`-shuffle permutation sending `[0, m)` increasingly onto a subset
`S ⊆ Fin (m + n)` of cardinality `m` and `[m, m + n)` increasingly onto `Sᶜ`. -/
noncomputable def shufflePermOfSubset (S : Finset (Fin (m + n))) (hS : S.card = m) :
    Equiv.Perm (Fin (m + n)) :=
  Equiv.ofBijective (shuffleMapOfSubset S hS)
    (Finite.injective_iff_bijective.mp (shuffleMapOfSubset_injective S hS))

lemma shufflePermOfSubset_def (S : Finset (Fin (m + n))) (hS : S.card = m)
    (x : Fin (m + n)) :
    shufflePermOfSubset S hS x = shuffleMapOfSubset S hS x :=
  by rfl

@[simp, grind =]
lemma shufflePermOfSubset_castAdd (S : Finset (Fin (m + n))) (hS : S.card = m) (i : Fin m) :
    shufflePermOfSubset S hS (Fin.castAdd n i) = S.orderEmbOfFin hS i := by
  rw [shufflePermOfSubset_def, shuffleMapOfSubset_castAdd]

@[simp, grind =]
lemma shufflePermOfSubset_natAdd (S : Finset (Fin (m + n))) (hS : S.card = m) (j : Fin n) :
    shufflePermOfSubset S hS (Fin.natAdd m j) =
      Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega) j := by
  rw [shufflePermOfSubset_def, shuffleMapOfSubset_natAdd]

/-- `shufflePermOfSubset S hS` is an `(m, n)`-shuffle permutation. -/
theorem isShufflePerm_shufflePermOfSubset (S : Finset (Fin (m + n))) (hS : S.card = m) :
    IsShufflePerm m n (shufflePermOfSubset S hS) := by
  rw [isShufflePerm_iff]
  refine ⟨fun _ _ hab ↦ ?_, fun _ _ hab ↦ ?_⟩
  · simpa [shufflePermOfSubset_castAdd] using (S.orderEmbOfFin hS).strictMono hab
  · simpa [shufflePermOfSubset_natAdd] using
      (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega)).strictMono hab

/-- Image of `[0, m)` under any `σ : Equiv.Perm (Fin (m + n))` has cardinality `m`. -/
lemma card_image_castAdd_perm (σ : Equiv.Perm (Fin (m + n))) :
    (Finset.univ.image (fun i : Fin m ↦ σ (Fin.castAdd n i))).card = m := by
  have hinj : Function.Injective (fun i : Fin m ↦ σ (Fin.castAdd n i)) :=
    fun _ _ h ↦ Fin.castAdd_injective m n (σ.injective h)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Every `(m, n)`-shuffle permutation is uniquely determined by the image of `[0, m)`. -/
theorem eq_shufflePermOfSubset_of_isShufflePerm {τ : Equiv.Perm (Fin (m + n))}
    (hτ : IsShufflePerm m n τ) :
    τ = shufflePermOfSubset (Finset.univ.image (fun i : Fin m ↦ τ (Fin.castAdd n i)))
      (card_image_castAdd_perm τ) := by
  rw [isShufflePerm_iff] at hτ
  set S := Finset.univ.image (fun i : Fin m ↦ τ (Fin.castAdd n i))
  have hS : S.card = m := card_image_castAdd_perm τ
  have hSc : Sᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  have hL : (fun i : Fin m ↦ τ (Fin.castAdd n i)) = S.orderEmbOfFin hS :=
    Finset.orderEmbOfFin_unique hS
      (fun i ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hτ.1
  have hR : (fun j : Fin n ↦ τ (Fin.natAdd m j)) = Sᶜ.orderEmbOfFin hSc := by
    refine Finset.orderEmbOfFin_unique hSc (fun j ↦ ?_) hτ.2
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, _, hij⟩
    have hEq := congr_arg Fin.val (τ.injective hij); simp at hEq; omega
  ext x
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · rw [shufflePermOfSubset_castAdd]
    exact congr_arg Fin.val (congr_fun hL i)
  · rw [shufflePermOfSubset_natAdd]
    exact congr_arg Fin.val (congr_fun hR j)

/-- Unique `(m, n)`-unshuffle factorization of `Equiv.Perm (Fin (m + n))`: every permutation `σ`
factors uniquely as `σ = τ * blockPerm σ₁ σ₂` with `IsShufflePerm m n τ`, `σ₁ : Equiv.Perm (Fin m)`,
and `σ₂ : Equiv.Perm (Fin n)`. -/
theorem existsUnique_shufflePerm_mul_blockPerm (σ : Equiv.Perm (Fin (m + n))) :
    ∃! p : Equiv.Perm (Fin (m + n)) × Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
      IsShufflePerm m n p.1 ∧ σ = p.1 * blockPerm p.2.1 p.2.2 := by
  let S : Finset (Fin (m + n)) := Finset.univ.image (fun i : Fin m ↦ σ (Fin.castAdd n i))
  have hS : S.card = m := card_image_castAdd_perm σ
  have hSc : Sᶜ.card = n := by rw [Finset.card_compl, Fintype.card_fin, hS]; omega
  let τ : Equiv.Perm (Fin (m + n)) := shufflePermOfSubset S hS
  let σ₁Fun : Fin m → Fin m := fun i ↦
    (S.orderIsoOfFin hS).symm
      ⟨σ (Fin.castAdd n i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hσ₁Inj : Function.Injective σ₁Fun := fun _ _ hab ↦ by
    have hval := congr_arg (fun x : Fin m ↦ (S.orderIsoOfFin hS x : Fin (m + n))) hab
    simp only [σ₁Fun, OrderIso.apply_symm_apply] at hval
    exact Fin.castAdd_injective m n (σ.injective hval)
  let σ₁ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective σ₁Fun (Finite.injective_iff_bijective.mp hσ₁Inj)
  have hmemR : ∀ j : Fin n, σ (Fin.natAdd m j) ∈ Sᶜ := fun j ↦ by
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, _, hij⟩
    have hEq := congr_arg Fin.val (σ.injective hij); simp at hEq; omega
  let σ₂Fun : Fin n → Fin n :=
    fun j ↦ (Sᶜ.orderIsoOfFin hSc).symm ⟨σ (Fin.natAdd m j), hmemR j⟩
  have hσ₂Inj : Function.Injective σ₂Fun := fun _ _ hab ↦ by
    have hval := congr_arg (fun x : Fin n ↦ (Sᶜ.orderIsoOfFin hSc x : Fin (m + n))) hab
    simp only [σ₂Fun, OrderIso.apply_symm_apply] at hval
    exact Fin.natAdd_injective n m (σ.injective hval)
  let σ₂ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σ₂Fun (Finite.injective_iff_bijective.mp hσ₂Inj)
  have hfac : σ = τ * blockPerm σ₁ σ₂ := by
    apply Equiv.ext
    intro x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · rw [Equiv.Perm.mul_apply, blockPerm_castAdd, shufflePermOfSubset_castAdd]
      have h1 : σ₁ i = σ₁Fun i := rfl
      rw [h1, ← Finset.coe_orderIsoOfFin_apply]
      simp [σ₁Fun]
    · rw [Equiv.Perm.mul_apply, blockPerm_natAdd, shufflePermOfSubset_natAdd]
      have h2 : σ₂ j = σ₂Fun j := rfl
      rw [h2, ← Finset.coe_orderIsoOfFin_apply]
      simp [σ₂Fun]
  refine ⟨(τ, σ₁, σ₂), ⟨isShufflePerm_shufflePermOfSubset S hS, hfac⟩, ?_⟩
  rintro ⟨τ', σ₁', σ₂'⟩ ⟨hτ', hfac'⟩
  dsimp only at hτ' hfac'
  have hS' : Finset.univ.image (fun i : Fin m ↦ τ' (Fin.castAdd n i)) = S := by
    ext y
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hy⟩ ↦ ⟨σ₁'⁻¹ i, ?_⟩, fun ⟨i, hy⟩ ↦ ⟨σ₁' i, ?_⟩⟩
    · rw [hfac', Equiv.Perm.mul_apply, blockPerm_castAdd, Equiv.Perm.inv_def,
        σ₁'.apply_symm_apply, hy]
    · rw [← hy, hfac', Equiv.Perm.mul_apply, blockPerm_castAdd]
  have hτ_eq : τ' = τ := by
    rw [eq_shufflePermOfSubset_of_isShufflePerm hτ']
    congr 1
  subst hτ_eq
  have hblk : blockPerm σ₁' σ₂' = blockPerm σ₁ σ₂ := mul_left_cancel (hfac'.symm.trans hfac)
  have hσ₁ : σ₁' = σ₁ := by
    ext i
    have h := congr_arg (fun f : Equiv.Perm (Fin (m + n)) ↦ f (Fin.castAdd n i)) hblk
    simp only [blockPerm_castAdd] at h
    exact congr_arg Fin.val (Fin.castAdd_injective m n h)
  have hσ₂ : σ₂' = σ₂ := by
    ext j
    have h := congr_arg (fun f : Equiv.Perm (Fin (m + n)) ↦ f (Fin.natAdd m j)) hblk
    simp only [blockPerm_natAdd] at h
    exact congr_arg Fin.val (Fin.natAdd_injective n m h)
  simp [hσ₁, hσ₂]

/-- Unshuffle decomposition of a permutation acting on a shifted concatenation `I.append J`:
if `σ = τ * blockPerm σ₁ σ₂`, then `σ • (I.append J) = τ • ((σ₁ • I).append (σ₂ • J))`. -/
theorem smul_append_unshuffle (I : OrderedTuplePartition m N w)
    (J : OrderedTuplePartition n N w') {σ τ : Equiv.Perm (Fin (m + n))}
    {σ₁ : Equiv.Perm (Fin m)} {σ₂ : Equiv.Perm (Fin n)} (hfac : σ = τ * blockPerm σ₁ σ₂) :
    σ • (I.append J) = τ • ((σ₁ • I).append (σ₂ • J)) := by
  rw [hfac, mul_smul, blockPerm_smul_append]

end AppendAndUnshuffle

/-! ### Order and shuffle examples -/

section Examples

private def witnessPartition122A : OrderedTuplePartition 5 3 ![1, 2, 2] :=
  ofColorWord ![0, 1, 1, 2, 2] (by decide)

private def witnessPartition122B : OrderedTuplePartition 5 3 ![1, 2, 2] :=
  ofColorWord ![1, 0, 2, 1, 2] (by decide)

example : witnessPartition122A < witnessPartition122B := by
  have hsum : ∑ l : Fin 3, (![1, 2, 2] : Fin 3 → ℕ) l = 5 := by decide
  have hmin : witnessPartition122A = minPartition hsum := by
    apply colorOf_injective
    funext j
    have hc : witnessPartition122A.colorOf j = (![0, 1, 1, 2, 2] : Fin 5 → Fin 3) j :=
      colorOf_ofColorWord _ _ j
    rw [hc, eq_comm, colorOf_eq_iff, mem_parts_minPartition_iff, strictPrefixSize_def,
      prefixSize_def]
    fin_cases j <;> decide
  have hne : witnessPartition122A ≠ witnessPartition122B := by
    intro h
    have h0 : witnessPartition122A.colorOf 0 = witnessPartition122B.colorOf 0 :=
      congr_arg (fun I ↦ I.colorOf 0) h
    simp [witnessPartition122A, witnessPartition122B] at h0
  rw [hmin]
  exact lt_of_le_of_ne (minPartition_le hsum witnessPartition122B) (hmin ▸ hne)

example : IsShufflePerm 2 2 (1 : Equiv.Perm (Fin (2 + 2))) := by
  rw [isShufflePerm_iff]
  refine ⟨fun a b h ↦ ?_, fun a b h ↦ ?_⟩
  · change Fin.castAdd 2 a < Fin.castAdd 2 b
    rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd]
    exact h
  · change Fin.natAdd 2 a < Fin.natAdd 2 b
    rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
    exact Nat.add_lt_add_left h 2

example : ¬ IsShufflePerm 2 2 (Equiv.swap (0 : Fin (2 + 2)) 1) := by
  rw [isShufflePerm_iff]
  intro h
  have hlt := h.1 (show (0 : Fin 2) < 1 by decide)
  dsimp only at hlt
  have h0 : Fin.castAdd 2 (0 : Fin 2) = (0 : Fin (2 + 2)) := rfl
  have h1 : Fin.castAdd 2 (1 : Fin 2) = (1 : Fin (2 + 2)) := rfl
  rw [h0, h1, Equiv.swap_apply_left, Equiv.swap_apply_right] at hlt
  exact absurd hlt (by decide)

end Examples

end OrderedTuplePartition

end PaperLib
