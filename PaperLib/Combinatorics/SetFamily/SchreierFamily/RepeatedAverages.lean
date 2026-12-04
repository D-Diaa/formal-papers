module

public import PaperLib.Combinatorics.SetFamily.SchreierFamily.Convolution
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finsupp.BigOperators

/-!
# Repeated Averages and Basic Special Convex Combinations

This module develops repeated averages $a(n, L)$ over infinite sets of positive integers
$L \subseteq \mathbb{N}^+$, their support maximal initial $\mathcal{S}_n$-segments, the
Argyros--Tolias repeated averages bound on $\mathcal{S}_{n-1}$-sets, and existence of
$(n, \varepsilon)$- and $(p, n, \varepsilon)$-basic special convex combinations.

All public declarations live in `namespace PaperLib.Finset`.

## Main definitions

- `PaperLib.Finset.maxInitialSchreierSeg`, `PaperLib.Finset.schreierSegTail`: maximal initial
  $\mathcal{S}_n$-segments of an infinite set $L \subseteq \mathbb{N}^+$ and their iterated
  remainder tails.
- `PaperLib.Finset.repeatedAverage`, `PaperLib.Finset.repeatedAverageTail`: recursively averaged
  finitely supported probability distributions $a(n, L)$ on $\mathbb{N}^+$ and their support tails.
- `PaperLib.Finset.IsBasicSpecialConvexComb`, `PaperLib.Finset.IsLpBasicSpecialConvexComb`:
  $(n, \varepsilon)$-basic and $(p, n, \varepsilon)$-basic special convex combinations.

## Main results

- `PaperLib.Finset.isSchreierN_maxInitialSchreierSeg`,
  `PaperLib.Finset.eq_maxInitialSchreierSeg_of_subset`,
  `PaperLib.Finset.not_isSchreierN_insert_maxInitialSchreierSeg`,
  `PaperLib.Finset.two_pow_mul_sInf_le_sInf_sdiff`: initial-segment structure, left obstruction,
  right maximality, and exponential tail growth.
- `PaperLib.Finset.repeatedAverage_nonneg`, `PaperLib.Finset.repeatedAverage_sum_eq_one`,
  `PaperLib.Finset.support_repeatedAverage`, `PaperLib.Finset.repeatedAverage_le_inv_min_pow`,
  `PaperLib.Finset.repeatedAverage_sInf_eq`, `PaperLib.Finset.repeatedAverage_anti_of_mem_support`:
  mass, support, extremal value $(\min L)^{-n}$, and monotonicity of repeated averages.
- `PaperLib.Finset.repeatedAverage_sum_lt_three_div`: the Argyros--Tolias repeated averages bound
  $\sum_{k \in F} a(n, L)(k) < 3 / \min L$ for $F \in \mathcal{S}_{n-1}$.
- `PaperLib.Finset.exists_basicSpecialConvexComb`,
  `PaperLib.Finset.exists_lpBasicSpecialConvexComb`,
  `PaperLib.Finset.exists_basicSpecialConvexComb_subset`: existence of basic and $\ell_p$-basic
  special convex combinations on far-out maximal $\mathcal{S}_n$-subsets.

## References

- S. A. Argyros, S. Mercourakis, and A. Tsarpalias (1998), *Convex unconditionality and summability
  of weakly null sequences*, Israel Journal of Mathematics **107**, 157–193,
  `doi:10.1007/bf02764008`.
- S. A. Argyros and A. Tolias (2004), *Methods in the theory of hereditarily indecomposable Banach
  spaces*, Memoirs of the American Mathematical Society **170** (806), `doi:10.1090/memo/0806`.
- S. A. Argyros and S. Todorcevic (2005), *Ramsey Methods in Analysis*, Birkhäuser,
  `doi:10.1007/3-7643-7360-1`.

## Tags

combinatorics, set families, Schreier family, repeated averages, special convex combinations
-/

public section

open _root_.Finset
open scoped Function

namespace PaperLib.Finset

private lemma one_le_sInf_of_infinite {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) :
    1 ≤ sInf L := hpos _ (Nat.sInf_mem hL.nonempty)

private lemma sInf_le_sInf_of_subset {A B : Set ℕ} (hA : A.Infinite) (hAB : A ⊆ B) :
    sInf B ≤ sInf A := Nat.sInf_le (hAB (Nat.sInf_mem hA.nonempty))

private lemma exists_decomp_isSchreierN_succ {n : ℕ} {F : Finset ℕ}
    (hF : IsSchreierN (n + 1) F) (hFne : F.Nonempty) :
    ∃ (r : ℕ) (E : Fin r → Finset ℕ),
      1 ≤ r ∧ IsSuccessiveFamily r E ∧ (∀ i, (E i).Nonempty) ∧ (∀ i, IsSchreierN n (E i)) ∧
        univ.biUnion E = F ∧ r ≤ F.min' hFne := by
  rcases schreierConv_def.mp (isSchreierN_succ_iff.mp hF) with rfl | ⟨r, E, hr, hadm, hEn, hU⟩
  · exact absurd rfl hFne.ne_empty
  · have hEne := hadm.nonempty; have hEsucc := hadm.isSuccessiveFamily
    have hM_sch := (isSchreierN_one_iff.mp ((isFamilyAdmissible_isSchreierN_iff hEne hEsucc).mp
      hadm)).resolve_left ((univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)).image _).ne_empty
    have hstrict : StrictMono fun i ↦ (E i).min' (hEne i) := fun i j hij ↦
      (min'_le_max' _ (hEne i)).trans_lt
        ((isSuccessivePair_iff_max'_lt_min' (hEne i) (hEne j)).mp (hEsucc hij))
    have hr_le0 := hM_sch.card_le_of_mem (mem_image_of_mem _ (mem_univ (⟨0, hr⟩ : Fin r)))
    rw [card_image_of_injOn hstrict.injective.injOn, card_univ, Fintype.card_fin] at hr_le0
    have h0_le_min : (E ⟨0, hr⟩).min' (hEne ⟨0, hr⟩) ≤ F.min' hFne := by
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp (by rw [hU]; exact min'_mem F hFne)
      rcases eq_or_ne i ⟨0, hr⟩ with rfl | hne
      · exact min'_le (E _) _ hi
      · exact (hEsucc (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)) :
          (⟨0, hr⟩ : Fin r) < i) _ (min'_mem _ (hEne _)) _ hi).le
    exact ⟨r, E, hr, hEsucc, hEne, hEn, hU, hr_le0.trans h0_le_min⟩

/-! ### 1. Maximal initial Schreier segments and iterated tails -/

section MaxInitialSegment

/-- The maximal initial `𝒮_n`-segment of `L : Set ℕ`: `{sInf L}` at `n = 0`, and the union of
`sInf L` iteratively peeled maximal `𝒮_n`-segments at `n + 1`. -/
noncomputable def maxInitialSchreierSeg : ℕ → Set ℕ → Finset ℕ
  | 0, L => {sInf L}
  | n + 1, L => (univ : Finset (Fin (sInf L))).biUnion fun k ↦ maxInitialSchreierSeg n
      (Nat.rec L (fun _ M ↦ M \ (maxInitialSchreierSeg n M : Set ℕ)) (k : ℕ))

/-- Iterated remainder tail `L_k` obtained by successively peeling off `maxInitialSchreierSeg n`
`k` times starting from `L`. -/
noncomputable def schreierSegTail (n : ℕ) (L : Set ℕ) (k : ℕ) : Set ℕ :=
  Nat.rec L (fun _ M ↦ M \ (maxInitialSchreierSeg n M : Set ℕ)) k

/-- Base case `maxInitialSchreierSeg 0 L = {sInf L}`. -/
@[simp, grind =]
theorem maxInitialSchreierSeg_zero (L : Set ℕ) : maxInitialSchreierSeg 0 L = {sInf L} := by rfl

/-- Recursive unfolding of `maxInitialSchreierSeg (n + 1) L` over `schreierSegTail`. -/
theorem maxInitialSchreierSeg_succ (n : ℕ) (L : Set ℕ) :
    maxInitialSchreierSeg (n + 1) L = (univ : Finset (Fin (sInf L))).biUnion fun k ↦
      maxInitialSchreierSeg n (schreierSegTail n L k) := by rfl

/-- Base case `schreierSegTail n L 0 = L`. -/
@[simp, grind =]
theorem schreierSegTail_zero (n : ℕ) (L : Set ℕ) : schreierSegTail n L 0 = L := by rfl

/-- Step equation `schreierSegTail n L (k + 1)`. -/
theorem schreierSegTail_succ (n : ℕ) (L : Set ℕ) (k : ℕ) :
    schreierSegTail n L (k + 1) =
      schreierSegTail n L k \ (maxInitialSchreierSeg n (schreierSegTail n L k) : Set ℕ) := by rfl

/-- Each iterated tail `schreierSegTail n L k` remains infinite whenever `L` is infinite. -/
theorem schreierSegTail_infinite {L : Set ℕ} (hL : L.Infinite) (n k : ℕ) :
    (schreierSegTail n L k).Infinite := by
  induction k with
  | zero => exact hL
  | succ _ ih => rw [schreierSegTail_succ]; exact ih.sdiff (Finset.finite_toSet _)

/-- Each iterated tail `schreierSegTail n L k` is a subset of `L`. -/
theorem schreierSegTail_subset (n : ℕ) (L : Set ℕ) (k : ℕ) : schreierSegTail n L k ⊆ L := by
  induction k with | zero => exact Set.Subset.rfl | succ _ ih => exact Set.sdiff_subset.trans ih

/-- Iterated tails `schreierSegTail n L k` are antitone in the step index `k`. -/
theorem schreierSegTail_anti (n : ℕ) (L : Set ℕ) {j k : ℕ} (hjk : j ≤ k) :
    schreierSegTail n L k ⊆ schreierSegTail n L j := by
  induction hjk with | refl => exact Set.Subset.rfl | step _ ih => exact Set.sdiff_subset.trans ih

/-- Every element of `schreierSegTail n L k` is at least `1` when `L ⊆ ℕ⁺`. -/
theorem one_le_of_mem_schreierSegTail {L : Set ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    (n k : ℕ) {x : ℕ} (hx : x ∈ schreierSegTail n L k) : 1 ≤ x :=
  hpos x (schreierSegTail_subset n L k hx)

/-- `maxInitialSchreierSeg n L` is contained in `L` whenever `L` is infinite and positive. -/
theorem coe_maxInitialSchreierSeg_subset {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) : (maxInitialSchreierSeg n L : Set ℕ) ⊆ L := by
  induction n generalizing L with
  | zero =>
    rw [maxInitialSchreierSeg_zero, coe_singleton, Set.singleton_subset_iff]
    exact Nat.sInf_mem hL.nonempty
  | succ n ih =>
    intro x hx
    rw [maxInitialSchreierSeg_succ, mem_coe, mem_biUnion] at hx; obtain ⟨k, _, hxk⟩ := hx
    exact schreierSegTail_subset n L k (ih (schreierSegTail_infinite hL n k)
      (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h) hxk)

/-- `sInf L` belongs to `maxInitialSchreierSeg n L` whenever `L` is infinite and positive. -/
theorem sInf_mem_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) : sInf L ∈ maxInitialSchreierSeg n L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [maxInitialSchreierSeg_succ, mem_biUnion]
    exact ⟨⟨0, one_le_sInf_of_infinite hL hpos⟩, mem_univ _, ih⟩

/-- `maxInitialSchreierSeg n L` is non-empty whenever `L` is infinite and positive. -/
theorem maxInitialSchreierSeg_nonempty {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) : (maxInitialSchreierSeg n L).Nonempty :=
  ⟨sInf L, sInf_mem_maxInitialSchreierSeg hL hpos n⟩

/-- The minimum element of `maxInitialSchreierSeg n L` equals `sInf L`. -/
theorem min'_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    (maxInitialSchreierSeg n L).min' (maxInitialSchreierSeg_nonempty hL hpos n) = sInf L :=
  le_antisymm (min'_le _ _ (sInf_mem_maxInitialSchreierSeg hL hpos n)) (le_min' _ _ _ fun _ hx ↦
    Nat.sInf_le (coe_maxInitialSchreierSeg_subset hL hpos n (mem_coe.mpr hx)))

/-- Expresses `schreierSegTail n L r` as `L` minus the union of the first `r` blocks. -/
theorem schreierSegTail_eq_sdiff_biUnion (n : ℕ) (L : Set ℕ) (r : ℕ) :
    schreierSegTail n L r =
      L \ ↑((range r).biUnion fun k ↦ maxInitialSchreierSeg n (schreierSegTail n L k)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [schreierSegTail_succ]; nth_rw 1 [ih]; rw [range_add_one, biUnion_insert]
    ext x; simp only [Set.mem_sdiff, mem_coe, mem_union, mem_biUnion, mem_range]
    exact ⟨fun ⟨⟨hxL, hxnot⟩, hxcur⟩ ↦ ⟨hxL, fun h ↦ h.elim hxcur hxnot⟩,
      fun ⟨hxL, hnot⟩ ↦ ⟨⟨hxL, fun h ↦ hnot (Or.inr h)⟩, fun h ↦ hnot (Or.inl h)⟩⟩

/-- After `sInf L` steps, `schreierSegTail n L (sInf L) = L \ ↑(maxInitialSchreierSeg (n + 1) L)`.
-/
theorem schreierSegTail_sInf_eq_sdiff (n : ℕ) (L : Set ℕ) :
    schreierSegTail n L (sInf L) = L \ (maxInitialSchreierSeg (n + 1) L : Set ℕ) := by
  rw [schreierSegTail_eq_sdiff_biUnion, maxInitialSchreierSeg_succ]
  congr 2; ext x; simp only [mem_biUnion, mem_range, mem_univ, true_and]
  exact ⟨fun ⟨k, hk, hxk⟩ ↦ ⟨⟨k, hk⟩, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k, k.isLt, hxk⟩⟩

/-- Downward closure inside `L`: `maxInitialSchreierSeg n L` is an initial segment of `L`. -/
theorem mem_maxInitialSchreierSeg_of_le {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) {x y : ℕ} (hx : x ∈ L) (hy : y ∈ maxInitialSchreierSeg n L) (hxy : x ≤ y) :
    x ∈ maxInitialSchreierSeg n L := by
  induction n generalizing L x y with
  | zero =>
    rw [maxInitialSchreierSeg_zero, mem_singleton] at hy ⊢
    exact le_antisymm (hy ▸ hxy) (Nat.sInf_le hx)
  | succ n ih =>
    by_contra hxnot
    have hx_tail : x ∈ schreierSegTail n L (sInf L) :=
      (schreierSegTail_sInf_eq_sdiff n L).symm ▸ ⟨hx, hxnot⟩
    rw [maxInitialSchreierSeg_succ, mem_biUnion] at hy; obtain ⟨k, _, hyk⟩ := hy
    have hx_tk := schreierSegTail_anti n L k.isLt hx_tail; rw [schreierSegTail_succ] at hx_tk
    exact hx_tk.2 (ih (schreierSegTail_infinite hL n k)
      (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h) hx_tk.1 hyk hxy)

/-- Every element of `maxInitialSchreierSeg n L` is strictly less than every element of
`L \ maxInitialSchreierSeg n L`. -/
theorem lt_of_mem_maxInitialSchreierSeg_of_mem_sdiff {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) {x y : ℕ}
    (hx : x ∈ maxInitialSchreierSeg n L) (hy : y ∈ L \ (maxInitialSchreierSeg n L : Set ℕ)) :
    x < y :=
  lt_of_not_ge fun hyx ↦ hy.2 (mem_maxInitialSchreierSeg_of_le hL hpos n hy.1 hx hyx)

/-- The `sInf L` peeled blocks forming `maxInitialSchreierSeg (n + 1) L` are successive. -/
theorem isSuccessiveFamily_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    IsSuccessiveFamily (sInf L) fun k : Fin (sInf L) ↦
      maxInitialSchreierSeg n (schreierSegTail n L k) :=
  isSuccessiveFamily_iff.mpr fun i j hij _ hx y hy ↦ by
    have hy_tail := schreierSegTail_anti n L (Nat.succ_le_of_lt hij)
      (coe_maxInitialSchreierSeg_subset (schreierSegTail_infinite hL n j)
        (fun _ hz ↦ one_le_of_mem_schreierSegTail hpos n j hz) n (mem_coe.mpr hy))
    rw [schreierSegTail_succ] at hy_tail
    exact lt_of_mem_maxInitialSchreierSeg_of_mem_sdiff (schreierSegTail_infinite hL n i)
      (fun _ hz ↦ one_le_of_mem_schreierSegTail hpos n i hz) n hx hy_tail

/-- The `sInf L` peeled blocks forming `maxInitialSchreierSeg (n + 1) L` are pairwise disjoint. -/
theorem pairwise_disjoint_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    Pairwise (Disjoint on fun k : Fin (sInf L) ↦
      maxInitialSchreierSeg n (schreierSegTail n L k)) :=
  (isSuccessiveFamily_maxInitialSchreierSeg hL hpos n).pairwise_disjoint

/-- Every `maxInitialSchreierSeg n L` belongs to `IsSchreierN n`. -/
theorem isSchreierN_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) : IsSchreierN n (maxInitialSchreierSeg n L) := by
  induction n generalizing L with
  | zero =>
    rw [maxInitialSchreierSeg_zero]
    exact isSchreierN_zero_iff.mpr (Or.inr ⟨sInf L, one_le_sInf_of_infinite hL hpos, rfl⟩)
  | succ n ih =>
    have hl := one_le_sInf_of_infinite hL hpos
    let B : Fin (sInf L) → Finset ℕ := fun k ↦ maxInitialSchreierSeg n (schreierSegTail n L k)
    have hB_inf : ∀ k, (schreierSegTail n L k).Infinite := fun k ↦ schreierSegTail_infinite hL n k
    have hB_pos : ∀ k, ∀ z ∈ schreierSegTail n L k, 1 ≤ z :=
      fun k _ hz ↦ one_le_of_mem_schreierSegTail hpos n k hz
    have hB_ne : ∀ k, (B k).Nonempty :=
      fun k ↦ maxInitialSchreierSeg_nonempty (hB_inf k) (hB_pos k) n
    have hB_succ := isSuccessiveFamily_maxInitialSchreierSeg hL hpos n
    have hmin_S : IsSchreierN 1 (univ.image fun k ↦ (B k).min' (hB_ne k)) := by
      refine isSchreierN_one_iff.mpr <| Or.inr <| isSchreier_iff_forall.mpr
        ⟨(univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hl)).image _, fun y hy ↦ ?_⟩
      have hstrict : StrictMono fun k ↦ (B k).min' (hB_ne k) := fun i j hij ↦
        (min'_le_max' _ (hB_ne i)).trans_lt
          ((isSuccessivePair_iff_max'_lt_min' (hB_ne i) (hB_ne j)).mp (hB_succ hij))
      rw [card_image_of_injOn hstrict.injective.injOn, card_univ, Fintype.card_fin]
      obtain ⟨k, _, rfl⟩ := mem_image.mp hy
      exact Nat.sInf_le (schreierSegTail_subset n L k (coe_maxInitialSchreierSeg_subset
        (hB_inf k) (hB_pos k) n (mem_coe.mpr (min'_mem _ (hB_ne k)))))
    exact isSchreierN_succ_iff.mpr (schreierConv_def.mpr (Or.inr ⟨sInf L, B, hl,
      (isFamilyAdmissible_isSchreierN_iff hB_ne hB_succ).mpr hmin_S,
      fun k ↦ ih (hB_inf k) (hB_pos k), (maxInitialSchreierSeg_succ n L).symm⟩))

/-- Monotonicity of `maxInitialSchreierSeg` in the level `n`. -/
theorem maxInitialSchreierSeg_mono {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    {n m : ℕ} (hnm : n ≤ m) : maxInitialSchreierSeg n L ⊆ maxInitialSchreierSeg m L := by
  induction hnm with
  | refl => exact Subset.rfl
  | step _ ih =>
    intro x hx; rw [maxInitialSchreierSeg_succ, mem_biUnion]
    exact ⟨⟨0, one_le_sInf_of_infinite hL hpos⟩, mem_univ _, ih hx⟩

/-- At `n = 1`, `maxInitialSchreierSeg 1 L` has cardinality `sInf L`. -/
theorem card_maxInitialSchreierSeg_one {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) :
    (maxInitialSchreierSeg 1 L).card = sInf L := by
  rw [maxInitialSchreierSeg_succ,
    card_biUnion ((pairwise_disjoint_maxInitialSchreierSeg hL hpos 0).set_pairwise _)]; simp

/-- At `n = 1`, `maxInitialSchreierSeg 1 L` is a maximal Schreier set. -/
theorem isMaxSchreier_maxInitialSchreierSeg_one {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) : IsMaxSchreier (maxInitialSchreierSeg 1 L) :=
  (isMaxSchreier_iff_card_eq_min' (maxInitialSchreierSeg_nonempty hL hpos 1)).mpr
    ((card_maxInitialSchreierSeg_one hL hpos).trans (min'_maxInitialSchreierSeg hL hpos 1).symm)

/-- For `1 ≤ n`, `maxInitialSchreierSeg n L` has cardinality at least `sInf L`. -/
theorem sInf_le_card_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) : sInf L ≤ (maxInitialSchreierSeg n L).card :=
  (card_maxInitialSchreierSeg_one hL hpos).symm.trans_le
    (card_le_card (maxInitialSchreierSeg_mono hL hpos hn))

private lemma initialPrefix_lt_tail {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n k : ℕ) {a b : ℕ}
    (ha : a ∈ (range k).biUnion fun j ↦ maxInitialSchreierSeg n (schreierSegTail n L j))
    (hb : b ∈ schreierSegTail n L k) : a < b := by
  obtain ⟨j, hj, haj⟩ := mem_biUnion.mp ha
  have hb_succ := schreierSegTail_anti n L (mem_range.mp hj) hb
  rw [schreierSegTail_succ] at hb_succ
  exact lt_of_mem_maxInitialSchreierSeg_of_mem_sdiff (schreierSegTail_infinite hL n j)
    (fun _ hz ↦ one_le_of_mem_schreierSegTail hpos n j hz) n haj hb_succ

private lemma prefix_subset_of_decomp {n : ℕ}
    (ih_left : ∀ (L : Set ℕ), L.Infinite → (∀ x ∈ L, 1 ≤ x) → ∀ x, 1 ≤ x → x < sInf L →
      ¬ IsSchreierN n (insert x (maxInitialSchreierSeg n L)))
    (ih_right : ∀ (L : Set ℕ), L.Infinite → (∀ x ∈ L, 1 ≤ x) → ∀ F : Finset ℕ, ↑F ⊆ L →
      maxInitialSchreierSeg n L ⊆ F → IsSchreierN n F → F = maxInitialSchreierSeg n L)
    {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    {F : Finset ℕ} {r : ℕ} {Fᵢ : Fin r → Finset ℕ} (hr : 1 ≤ r) (hrl : r ≤ sInf L)
    (hFsucc : IsSuccessiveFamily r Fᵢ) (hFn : ∀ i, IsSchreierN n (Fᵢ i))
    (hFU : univ.biUnion Fᵢ = F) (hBF : maxInitialSchreierSeg (n + 1) L ⊆ F)
    {x₀ : ℕ} (hx₀ : x₀ = 0 ∨ (1 ≤ x₀ ∧ x₀ < sInf L ∧ x₀ ∈ Fᵢ ⟨0, hr⟩))
    (hFL : ∀ z ∈ F, z ≠ x₀ → z ∈ L) (k : ℕ) (hkr : k ≤ r) :
    ((range k).biUnion fun j ↦ if hj : j < r then Fᵢ ⟨j, hj⟩ else ∅) \ {x₀} ⊆
      (range k).biUnion fun j ↦ maxInitialSchreierSeg n (schreierSegTail n L j) := by
  let B := maxInitialSchreierSeg (n + 1) L
  let B_blk : ℕ → Finset ℕ := fun j ↦ maxInitialSchreierSeg n (schreierSegTail n L j)
  let T : ℕ → Finset ℕ := fun m ↦ (range m).biUnion B_blk
  let S : ℕ → Finset ℕ := fun m ↦ (range m).biUnion fun j ↦ if hj : j < r then Fᵢ ⟨j, hj⟩ else ∅
  change S k \ {x₀} ⊆ T k
  have hL_inf : ∀ j, (schreierSegTail n L j).Infinite := fun j ↦ schreierSegTail_infinite hL n j
  have hL_pos : ∀ j, ∀ x ∈ schreierSegTail n L j, 1 ≤ x :=
    fun j _ h ↦ one_le_of_mem_schreierSegTail hpos n j h
  have hx₀_not_F : ∀ i : Fin r, x₀ = 0 → x₀ ∉ Fᵢ i := fun i h0 hx ↦ by
    subst h0; exact (hFn i).zero_notMem hx
  induction k with
  | zero => simp [S, T]
  | succ k ihk =>
    intro a ha; obtain ⟨haS, hax⟩ := mem_sdiff.mp ha
    have hax_ne : a ≠ x₀ := fun h ↦ hax (mem_singleton.mpr h)
    dsimp only [S] at haS; rw [range_add_one, biUnion_insert] at haS
    rcases mem_union.mp haS with ha_cur | ha_prev
    · simp only [show k < r by omega, ↓reduceDIte] at ha_cur; by_contra ha_not
      have haL := hFL a (hFU ▸ mem_biUnion.mpr ⟨⟨k, by omega⟩, mem_univ _, ha_cur⟩) hax_ne
      have hk_lt_l : k < sInf L := (by omega : k < r).trans_le hrl
      have hT_sub_B : ∀ {m}, m ≤ sInf L → T m ⊆ B := fun {m} hm z hz ↦ by
        obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hz; dsimp only [B]
        rw [maxInitialSchreierSeg_succ, mem_biUnion]
        exact ⟨⟨j, (mem_range.mp hj).trans_le hm⟩, mem_univ _, hzj⟩
      have hBk_sub_T : B_blk k ⊆ T (k + 1) := fun z hz ↦ by
        dsimp only [T]; rw [range_add_one, biUnion_insert]; exact mem_union_left _ hz
      have ha_tail_succ : a ∈ schreierSegTail n L (k + 1) := by
        rw [schreierSegTail_eq_sdiff_biUnion]; exact ⟨haL, ha_not⟩
      have hBk_lt_a : ∀ z ∈ B_blk k, z < a := fun z hz ↦
        initialPrefix_lt_tail hL hpos n (k + 1) (hBk_sub_T hz) ha_tail_succ
      have hx₀_not_Bk : x₀ ∉ B_blk k := fun hxB ↦ by
        have hmemL := coe_maxInitialSchreierSeg_subset (hL_inf k) (hL_pos k) n (mem_coe.mpr hxB)
        have h1 := hL_pos k _ hmemL; have h2 := Nat.sInf_le (schreierSegTail_subset n L k hmemL)
        rcases hx₀ with rfl | ⟨_, hlt, _⟩ <;> omega
      have hBk_sub_Fk : B_blk k ⊆ Fᵢ ⟨k, by omega⟩ := fun z hzB ↦ by
        obtain ⟨i, _, hzi⟩ := mem_biUnion.mp (hFU ▸ hBF (hBk_sub_T.trans (hT_sub_B hk_lt_l) hzB))
        rcases lt_trichotomy (i : ℕ) k with hik | hieq | hki
        · have hzT : z ∈ T k := ihk (by omega) (mem_sdiff.mpr
            ⟨mem_biUnion.mpr ⟨i, mem_range.mpr hik, by simpa [i.isLt] using hzi⟩,
              notMem_singleton.mpr fun h ↦ hx₀_not_Bk (h ▸ hzB)⟩)
          have hz_tail := coe_maxInitialSchreierSeg_subset (hL_inf k) (hL_pos k) n (mem_coe.mpr hzB)
          rw [schreierSegTail_eq_sdiff_biUnion] at hz_tail; exact absurd hzT hz_tail.2
        · exact (Fin.ext hieq : i = ⟨k, by omega⟩) ▸ hzi
        · exact absurd (hFsucc (Fin.lt_def.mpr hki) a ha_cur z hzi) (not_lt.mpr (hBk_lt_a z hzB).le)
      have hx₀_not_Fk : k ≠ 0 → x₀ ∉ Fᵢ ⟨k, by omega⟩ := fun hk0 hxFk ↦ by
        rcases hx₀ with h0 | ⟨_, _, hx0⟩
        · exact hx₀_not_F ⟨k, by omega⟩ h0 hxFk
        · exact lt_irrefl x₀ (hFsucc (Fin.lt_def.mpr (Nat.pos_of_ne_zero hk0)) x₀ hx0 x₀ hxFk)
      have hFk_sub_tail_of : T k ⊆ S k → x₀ ∉ Fᵢ ⟨k, by omega⟩ →
          (Fᵢ ⟨k, by omega⟩ : Set ℕ) ⊆ schreierSegTail n L k := fun hTk hx_not z hzFk ↦ by
        have hz_not_Sk : z ∉ S k := fun hzSk ↦ by
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzSk
          have hjr : j < r := by by_contra hnot; simp [hnot] at hzj
          simp only [hjr, ↓reduceDIte] at hzj
          exact lt_irrefl z (hFsucc (Fin.lt_def.mpr (mem_range.mp hj)) z hzj z hzFk)
        rw [schreierSegTail_eq_sdiff_biUnion]
        exact ⟨hFL z (hFU ▸ mem_biUnion.mpr ⟨⟨k, by omega⟩, mem_univ _, hzFk⟩)
          (fun hzx ↦ hx_not (hzx ▸ hzFk)), fun hzT ↦ hz_not_Sk (hTk hzT)⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rcases hx₀ with h0 | ⟨hx1, hxlt, hx0⟩
        · have heq := ih_right L hL hpos (Fᵢ ⟨0, hr⟩)
            (hFk_sub_tail_of (by simp [T, S]) (hx₀_not_F ⟨0, hr⟩ h0)) hBk_sub_Fk (hFn ⟨0, hr⟩)
          exact ha_not (hBk_sub_T (by dsimp only [B_blk]; exact heq ▸ ha_cur))
        · exact absurd ((hFn ⟨0, hr⟩).subset (insert_subset_iff.mpr ⟨hx0, hBk_sub_Fk⟩))
            (ih_left L hL hpos x₀ hx1 hxlt)
      · by_cases hex : (T k \ S k).Nonempty
        · obtain ⟨z, hz⟩ := hex; obtain ⟨hzT, hzS⟩ := mem_sdiff.mp hz
          have hz_pos : 1 ≤ z := by
            obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hzT
            exact hpos z (schreierSegTail_subset n L j
              (coe_maxInitialSchreierSeg_subset (hL_inf j) (hL_pos j) n (mem_coe.mpr hzj)))
          have hzk_lt := initialPrefix_lt_tail hL hpos n k hzT (Nat.sInf_mem (hL_inf k).nonempty)
          have hz_lt_a : z < a := initialPrefix_lt_tail hL hpos n (k + 1)
            (show z ∈ (range (k + 1)).biUnion B_blk by
              rw [range_add_one, biUnion_insert]; exact mem_union_right _ hzT)
            ha_tail_succ
          have hzFk : z ∈ Fᵢ ⟨k, by omega⟩ := by
            obtain ⟨i, _, hzi⟩ := mem_biUnion.mp (hFU ▸ hBF (hT_sub_B hk_lt_l.le hzT))
            rcases lt_trichotomy (i : ℕ) k with hik | hieq | hki
            · exact absurd (mem_biUnion.mpr
                ⟨(i : ℕ), mem_range.mpr hik, by simpa [i.isLt] using hzi⟩) hzS
            · exact (Fin.ext hieq : i = ⟨k, by omega⟩) ▸ hzi
            · exact absurd (hFsucc (Fin.lt_def.mpr hki) a ha_cur z hzi) (not_lt.mpr hz_lt_a.le)
          exact absurd ((hFn ⟨k, by omega⟩).subset (insert_subset_iff.mpr ⟨hzFk, hBk_sub_Fk⟩))
            (ih_left _ (hL_inf k) (hL_pos k) z hz_pos hzk_lt)
        · have hFk_sub := hFk_sub_tail_of (sdiff_eq_empty_iff_subset.mp
            (not_nonempty_iff_eq_empty.mp hex)) (hx₀_not_Fk hk_pos.ne')
          have heq := ih_right _ (hL_inf k) (hL_pos k) (Fᵢ ⟨k, by omega⟩)
            hFk_sub hBk_sub_Fk (hFn ⟨k, by omega⟩)
          exact ha_not (hBk_sub_T (by dsimp only [B_blk]; exact heq ▸ ha_cur))
    · dsimp only [T]; rw [range_add_one, biUnion_insert]
      exact mem_union_right _ (ihk (by omega) (mem_sdiff.mpr ⟨ha_prev, hax⟩))

private lemma left_obstruction_and_right_maximality (n : ℕ) :
    (∀ (L : Set ℕ), L.Infinite → (∀ x ∈ L, 1 ≤ x) → ∀ x, 1 ≤ x → x < sInf L →
      ¬ IsSchreierN n (insert x (maxInitialSchreierSeg n L))) ∧
    (∀ (L : Set ℕ), L.Infinite → (∀ x ∈ L, 1 ≤ x) → ∀ F : Finset ℕ, ↑F ⊆ L →
      maxInitialSchreierSeg n L ⊆ F → IsSchreierN n F → F = maxInitialSchreierSeg n L) := by
  induction n with
  | zero =>
    refine ⟨fun L hL hpos x hx hlt hS ↦ ?_, fun L hL hpos F _ hBF hS ↦ ?_⟩
    · rcases isSchreierN_zero_iff.mp hS with h0 | ⟨a, _, ha⟩
      · exact insert_ne_empty x _ h0
      · have hx_eq := mem_singleton.mp (ha ▸ mem_insert_self x (maxInitialSchreierSeg 0 L))
        have hs_eq := mem_singleton.mp (ha ▸ (mem_insert_of_mem
          (sInf_mem_maxInitialSchreierSeg hL hpos 0) : sInf L ∈ insert x _))
        omega
    · rcases isSchreierN_zero_iff.mp hS with h0 | ⟨a, _, rfl⟩
      · exact absurd h0 ((maxInitialSchreierSeg_nonempty hL hpos 0).mono hBF).ne_empty
      · have hs : sInf L = a := mem_singleton.mp (hBF (sInf_mem_maxInitialSchreierSeg hL hpos 0))
        rw [maxInitialSchreierSeg_zero, hs]
  | succ n ih =>
    obtain ⟨ih_left, ih_right⟩ := ih
    refine ⟨fun L hL hpos x hx hxlt hS ↦ ?_, fun L hL hpos F hFL hBF hFS ↦ ?_⟩
    · let B := maxInitialSchreierSeg (n + 1) L; let G := insert x B
      obtain ⟨r, Gᵢ, hr, hGsucc, hGne_i, hGn, hGU, hr_le⟩ :=
        exists_decomp_isSchreierN_succ hS (insert_nonempty x B)
      have hrl : r < sInf L := (hr_le.trans (min'_le G x (mem_insert_self x B))).trans_lt hxlt
      have hxG0 : x ∈ Gᵢ ⟨0, hr⟩ := by
        obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hGU ▸ mem_insert_self x B)
        rcases eq_or_ne i ⟨0, hr⟩ with rfl | hne
        · exact hxi
        · obtain ⟨w, hw⟩ := hGne_i ⟨0, hr⟩
          have hw_lt := hGsucc
            (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0))) w hw x hxi
          have hwG : w ∈ G := by
            dsimp only [G]; rw [← hGU]; exact mem_biUnion.mpr ⟨⟨0, hr⟩, mem_univ _, hw⟩
          rcases mem_insert.mp hwG with rfl | hwB
          · exact absurd hw_lt (lt_irrefl _)
          · exact absurd hw_lt (not_lt.mpr (hxlt.trans_le (Nat.sInf_le
              (coe_maxInitialSchreierSeg_subset hL hpos (n + 1) (mem_coe.mpr hwB)))).le)
      have hsub := prefix_subset_of_decomp ih_left ih_right hL hpos hr hrl.le hGsucc hGn hGU
        (subset_insert x B) (Or.inr ⟨hx, hxlt, hxG0⟩) (fun z hzG hzx ↦
          coe_maxInitialSchreierSeg_subset hL hpos (n + 1)
            (mem_coe.mpr ((mem_insert.mp hzG).resolve_left hzx))) r le_rfl
      have hB_sub_Sr : B ⊆
          ((range r).biUnion fun j ↦ if hj : j < r then Gᵢ ⟨j, hj⟩ else ∅) \ {x} :=
        fun a haB ↦ by
          obtain ⟨i, _, hai⟩ := mem_biUnion.mp (hGU ▸ mem_insert_of_mem haB)
          have hax : a ≠ x := fun hax ↦ by
            have := Nat.sInf_le (coe_maxInitialSchreierSeg_subset hL hpos (n + 1) (mem_coe.mpr haB))
            omega
          exact mem_sdiff.mpr
            ⟨mem_biUnion.mpr ⟨i, mem_range.mpr i.isLt, by simpa [i.isLt] using hai⟩,
              notMem_singleton.mpr hax⟩
      obtain ⟨w, hw⟩ := maxInitialSchreierSeg_nonempty (schreierSegTail_infinite hL n r)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n r h) n
      have hwB : w ∈ B := by
        dsimp only [B]; rw [maxInitialSchreierSeg_succ, mem_biUnion]
        exact ⟨⟨r, hrl⟩, mem_univ _, hw⟩
      have hw_tail : w ∈ schreierSegTail n L r := coe_maxInitialSchreierSeg_subset
        (schreierSegTail_infinite hL n r) (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n r h) n
        (mem_coe.mpr hw)
      rw [schreierSegTail_eq_sdiff_biUnion] at hw_tail
      exact hw_tail.2 ((hB_sub_Sr.trans hsub) hwB)
    · let B := maxInitialSchreierSeg (n + 1) L
      have hFne : F.Nonempty := (maxInitialSchreierSeg_nonempty hL hpos (n + 1)).mono hBF
      obtain ⟨r, Fᵢ, hr, hFsucc, _, hFn, hFU, hr_le⟩ := exists_decomp_isSchreierN_succ hFS hFne
      have hrl : r ≤ sInf L := hr_le.trans <|
        min'_le F (sInf L) (hBF (sInf_mem_maxInitialSchreierSeg hL hpos (n + 1)))
      have hsub := prefix_subset_of_decomp ih_left ih_right hL hpos hr hrl hFsucc hFn hFU hBF
        (Or.inl rfl) (fun z hz _ ↦ hFL (mem_coe.mpr hz)) r le_rfl
      have hF_sub_Sr : F ⊆
          ((range r).biUnion fun j ↦ if hj : j < r then Fᵢ ⟨j, hj⟩ else ∅) \ {0} :=
        fun a haF ↦ by
          obtain ⟨i, _, hai⟩ := mem_biUnion.mp (hFU ▸ haF)
          exact mem_sdiff.mpr
            ⟨mem_biUnion.mpr ⟨i, mem_range.mpr i.isLt, by simpa [i.isLt] using hai⟩,
              notMem_singleton.mpr (Nat.pos_iff_ne_zero.mp (hFS.pos_of_mem haF))⟩
      have hTr_sub_B :
          ((range r).biUnion fun j ↦ maxInitialSchreierSeg n (schreierSegTail n L j)) ⊆ B :=
        fun z hz ↦ by
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hz; dsimp only [B]
          rw [maxInitialSchreierSeg_succ, mem_biUnion]
          exact ⟨⟨j, (mem_range.mp hj).trans_le hrl⟩, mem_univ _, hzj⟩
      exact Subset.antisymm (hF_sub_Sr.trans (hsub.trans hTr_sub_B)) hBF

/-- Left obstruction: adjoining any `x` with `1 ≤ x < sInf L` to `maxInitialSchreierSeg n L`
destroys membership in `IsSchreierN n`. -/
theorem not_isSchreierN_insert_of_lt_sInf {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) {x : ℕ} (hx : 1 ≤ x) (hxlt : x < sInf L) :
    ¬ IsSchreierN n (insert x (maxInitialSchreierSeg n L)) :=
  (left_obstruction_and_right_maximality n).1 L hL hpos x hx hxlt

/-- Right maximality: any `F ∈ IsSchreierN n` contained in `L` that contains
`maxInitialSchreierSeg n L` must equal `maxInitialSchreierSeg n L`. -/
theorem eq_maxInitialSchreierSeg_of_subset {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) {F : Finset ℕ} (hFL : ↑F ⊆ L)
    (hBF : maxInitialSchreierSeg n L ⊆ F) (hFS : IsSchreierN n F) :
    F = maxInitialSchreierSeg n L :=
  (left_obstruction_and_right_maximality n).2 L hL hpos F hFL hBF hFS

/-- No element `m ∈ L \ maxInitialSchreierSeg n L` can be adjoined to `maxInitialSchreierSeg n L`
while remaining in `IsSchreierN n`. -/
theorem not_isSchreierN_insert_maxInitialSchreierSeg {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) {m : ℕ}
    (hm : m ∈ L \ (maxInitialSchreierSeg n L : Set ℕ)) :
    ¬ IsSchreierN n (insert m (maxInitialSchreierSeg n L)) := fun hS ↦
  hm.2 ((eq_maxInitialSchreierSeg_of_subset hL hpos n (by
    rw [coe_insert, Set.insert_subset_iff]
    exact ⟨hm.1, coe_maxInitialSchreierSeg_subset hL hpos n⟩)
    (subset_insert m _) hS) ▸ mem_insert_self m _)

/-- `sInf L ≤ sInf (schreierSegTail n L k)` for all `n, k : ℕ`. -/
theorem sInf_le_sInf_schreierSegTail {L : Set ℕ} (hL : L.Infinite) (n k : ℕ) :
    sInf L ≤ sInf (schreierSegTail n L k) :=
  sInf_le_sInf_of_subset (schreierSegTail_infinite hL n k) (schreierSegTail_subset n L k)

/-- `sInf (schreierSegTail n L k)` is monotone increasing in `k`. -/
theorem sInf_schreierSegTail_mono {L : Set ℕ} (hL : L.Infinite) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    sInf (schreierSegTail n L j) ≤ sInf (schreierSegTail n L k) :=
  sInf_le_sInf_of_subset (schreierSegTail_infinite hL n k) (schreierSegTail_anti n L hjk)

/-- Removing `maxInitialSchreierSeg 0 L = {sInf L}` strictly increases `sInf`. -/
theorem sInf_sdiff_maxInitialSchreierSeg_zero {L : Set ℕ} (hL : L.Infinite) :
    sInf L + 1 ≤ sInf (L \ (maxInitialSchreierSeg 0 L : Set ℕ)) := by
  have hmem := Nat.sInf_mem (hL.sdiff (Finset.finite_toSet (maxInitialSchreierSeg 0 L))).nonempty
  have hle := Nat.sInf_le hmem.1
  have hne : sInf (L \ (maxInitialSchreierSeg 0 L : Set ℕ)) ≠ sInf L := fun heq ↦
    hmem.2 (mem_coe.mpr (maxInitialSchreierSeg_zero L ▸ mem_singleton.mpr heq))
  omega

/-- Removing `maxInitialSchreierSeg 1 L` at least doubles `sInf L`. -/
theorem two_mul_sInf_le_sInf_sdiff_one {L : Set ℕ} (hL : L.Infinite) :
    2 * sInf L ≤ sInf (L \ (maxInitialSchreierSeg 1 L : Set ℕ)) := by
  rw [← schreierSegTail_sInf_eq_sdiff]
  have hstep : ∀ k : ℕ, sInf L + k ≤ sInf (schreierSegTail 0 L k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [schreierSegTail_succ]
      have := sInf_sdiff_maxInitialSchreierSeg_zero (schreierSegTail_infinite hL 0 k); omega
  simpa [two_mul] using hstep (sInf L)

/-- Removing `maxInitialSchreierSeg 2 L` grows `sInf` at least to `2 ^ (sInf L) * sInf L`. -/
theorem two_pow_mul_sInf_le_sInf_sdiff_two {L : Set ℕ} (hL : L.Infinite) :
    2 ^ sInf L * sInf L ≤ sInf (L \ (maxInitialSchreierSeg 2 L : Set ℕ)) := by
  rw [← schreierSegTail_sInf_eq_sdiff]
  have hstep : ∀ k : ℕ, 2 ^ k * sInf L ≤ sInf (schreierSegTail 1 L k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [schreierSegTail_succ, Nat.pow_succ']
      calc 2 * 2 ^ k * sInf L = 2 * (2 ^ k * sInf L) := by ring
        _ ≤ 2 * sInf (schreierSegTail 1 L k) := Nat.mul_le_mul_left 2 ih
        _ ≤ _ := two_mul_sInf_le_sInf_sdiff_one (schreierSegTail_infinite hL 1 k)
  exact hstep (sInf L)

/-- For all `1 ≤ n`, removing `maxInitialSchreierSeg n L` at least doubles `sInf L`. -/
theorem two_mul_sInf_le_sInf_sdiff {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    2 * sInf L ≤ sInf (L \ (maxInitialSchreierSeg n L : Set ℕ)) :=
  (two_mul_sInf_le_sInf_sdiff_one hL).trans <|
    sInf_le_sInf_of_subset (hL.sdiff (Finset.finite_toSet _))
      (Set.sdiff_subset_sdiff_right (coe_subset.mpr (maxInitialSchreierSeg_mono hL hpos hn)))

/-- For all `2 ≤ n`, removing `maxInitialSchreierSeg n L` bounds `sInf` below by
`2 ^ (sInf L) * sInf L`. -/
theorem two_pow_mul_sInf_le_sInf_sdiff {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) {n : ℕ} (hn : 2 ≤ n) :
    2 ^ sInf L * sInf L ≤ sInf (L \ (maxInitialSchreierSeg n L : Set ℕ)) :=
  (two_pow_mul_sInf_le_sInf_sdiff_two hL).trans <|
    sInf_le_sInf_of_subset (hL.sdiff (Finset.finite_toSet _))
      (Set.sdiff_subset_sdiff_right (coe_subset.mpr (maxInitialSchreierSeg_mono hL hpos hn)))

/-- For `1 ≤ n`, consecutive tails satisfy `2 * sInf (tail k) ≤ sInf (tail (k + 1))`. -/
theorem two_mul_sInf_schreierSegTail_le_succ {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * sInf (schreierSegTail n L k) ≤ sInf (schreierSegTail n L (k + 1)) :=
  two_mul_sInf_le_sInf_sdiff (schreierSegTail_infinite hL n k)
    (fun _ hz ↦ one_le_of_mem_schreierSegTail hpos n k hz) hn

/-- For `2 ≤ n`, consecutive tails satisfy
`2 ^ (sInf (tail k)) * sInf (tail k) ≤ sInf (tail (k + 1))`. -/
theorem two_pow_mul_sInf_schreierSegTail_le_succ {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    2 ^ sInf (schreierSegTail n L k) * sInf (schreierSegTail n L k) ≤
      sInf (schreierSegTail n L (k + 1)) :=
  two_pow_mul_sInf_le_sInf_sdiff (schreierSegTail_infinite hL n k)
    (fun _ hz ↦ one_le_of_mem_schreierSegTail hpos n k hz) hn

end MaxInitialSegment

/-! ### 2. Repeated averages and basic structural properties -/

section RepeatedAverage

/-- The `n`-th repeated average `a(n, L) : ℕ →₀ ℝ` associated to `L : Set ℕ`, averaging
repeatedly over `sInf L` successive maximal initial `n`-segments. -/
noncomputable def repeatedAverage : ℕ → Set ℕ → (ℕ →₀ ℝ)
  | 0, L => Finsupp.single (sInf L) 1
  | n + 1, L => (1 / ((sInf L : ℕ) : ℝ)) • ∑ k : Fin (sInf L), repeatedAverage n
      (Nat.rec L (fun _ M ↦ M \ ((repeatedAverage n M).support : Set ℕ)) (k : ℕ))

/-- Iterated remainder tail along the supports of `repeatedAverage n`. -/
noncomputable def repeatedAverageTail (n : ℕ) (L : Set ℕ) (k : ℕ) : Set ℕ :=
  Nat.rec L (fun _ M ↦ M \ ((repeatedAverage n M).support : Set ℕ)) k

/-- Base case `repeatedAverage 0 L = Finsupp.single (sInf L) 1`. -/
@[simp, grind =]
theorem repeatedAverage_zero (L : Set ℕ) :
    repeatedAverage 0 L = Finsupp.single (sInf L) 1 := by rfl

/-- Recursive unfolding of `repeatedAverage (n + 1) L`. -/
theorem repeatedAverage_succ (n : ℕ) (L : Set ℕ) :
    repeatedAverage (n + 1) L = (1 / ((sInf L : ℕ) : ℝ)) • ∑ k : Fin (sInf L),
      repeatedAverage n (repeatedAverageTail n L k) := by rfl

/-- Base case `repeatedAverageTail n L 0 = L`. -/
@[simp, grind =]
theorem repeatedAverageTail_zero (n : ℕ) (L : Set ℕ) : repeatedAverageTail n L 0 = L := by rfl

/-- Step equation for `repeatedAverageTail n L (k + 1)`. -/
theorem repeatedAverageTail_succ (n : ℕ) (L : Set ℕ) (k : ℕ) :
    repeatedAverageTail n L (k + 1) = repeatedAverageTail n L k \
      ((repeatedAverage n (repeatedAverageTail n L k)).support : Set ℕ) := by rfl

/-- All values of `repeatedAverage n L` are non-negative. -/
theorem repeatedAverage_nonneg (n : ℕ) (L : Set ℕ) (x : ℕ) : 0 ≤ repeatedAverage n L x := by
  induction n generalizing L with
  | zero => rw [repeatedAverage_zero, Finsupp.single_apply]; split_ifs <;> norm_num
  | succ n ih =>
    rw [repeatedAverage_succ, Finsupp.smul_apply, smul_eq_mul, sum_apply']
    exact mul_nonneg (by positivity) (sum_nonneg fun k _ ↦ ih _)

private lemma tail_eq_schreierSegTail_of_supp {n : ℕ}
    (hsupp : ∀ (L : Set ℕ), L.Infinite → (∀ x ∈ L, 1 ≤ x) →
      (repeatedAverage n L).support = maxInitialSchreierSeg n L)
    {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (k : ℕ) :
    repeatedAverageTail n L k = schreierSegTail n L k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatedAverageTail_succ, schreierSegTail_succ, ih,
      hsupp (schreierSegTail n L k) (schreierSegTail_infinite hL n k)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h)]

/-- The support of `repeatedAverage n L` equals `maxInitialSchreierSeg n L`. -/
theorem support_repeatedAverage {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    (repeatedAverage n L).support = maxInitialSchreierSeg n L := by
  induction n generalizing L with
  | zero =>
    rw [repeatedAverage_zero, maxInitialSchreierSeg_zero, Finsupp.support_single _ one_ne_zero]
  | succ n ih =>
    have hl : 1 ≤ sInf L := one_le_sInf_of_infinite hL hpos
    have hc : (1 / ((sInf L : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [repeatedAverage_succ, Finsupp.support_smul_eq hc, maxInitialSchreierSeg_succ]
    ext x; rw [Finsupp.mem_support_iff, sum_apply', mem_biUnion]
    have hsum_ne : (∑ k : Fin (sInf L), repeatedAverage n (repeatedAverageTail n L k) x ≠ 0) ↔
        ∃ k : Fin (sInf L), repeatedAverage n (repeatedAverageTail n L k) x ≠ 0 := by
      refine ⟨fun hne ↦ by_contra fun hnone ↦ ?_, fun ⟨k₀, hk₀⟩ hzero ↦ ?_⟩
      · push Not at hnone; exact hne (sum_eq_zero fun k _ ↦ hnone k)
      · have hpos_k0 := lt_of_le_of_ne (repeatedAverage_nonneg n _ x) hk₀.symm
        have hle := single_le_sum (f := fun k : Fin (sInf L) ↦
          repeatedAverage n (repeatedAverageTail n L k) x)
          (fun k _ ↦ repeatedAverage_nonneg n _ x) (mem_univ k₀)
        linarith
    rw [hsum_ne]; constructor
    · rintro ⟨k, hk⟩
      rw [tail_eq_schreierSegTail_of_supp (fun _ hL' hpos' ↦ ih hL' hpos') hL hpos k] at hk
      exact ⟨k, mem_univ k, (ih (schreierSegTail_infinite hL n k)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h)) ▸ Finsupp.mem_support_iff.mpr hk⟩
    · rintro ⟨k, _, hxk⟩; refine ⟨k, ?_⟩
      rw [tail_eq_schreierSegTail_of_supp (fun _ hL' hpos' ↦ ih hL' hpos') hL hpos k]
      exact Finsupp.mem_support_iff.mp ((ih (schreierSegTail_infinite hL n k)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h)).symm ▸ hxk)

/-- For infinite positive `L`, `repeatedAverageTail n L k = schreierSegTail n L k`. -/
theorem repeatedAverageTail_eq_schreierSegTail {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n k : ℕ) : repeatedAverageTail n L k = schreierSegTail n L k :=
  tail_eq_schreierSegTail_of_supp (fun _ hL' hpos' ↦ support_repeatedAverage hL' hpos' n) hL hpos k

/-- Total mass of `repeatedAverage n L` equals `1`. -/
theorem repeatedAverage_sum_eq_one {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    (repeatedAverage n L).sum (fun _ v ↦ v) = 1 := by
  induction n generalizing L with
  | zero => rw [repeatedAverage_zero, Finsupp.sum_single_index rfl]
  | succ n ih =>
    have hl := one_le_sInf_of_infinite hL hpos
    have hne : ((sInf L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [repeatedAverage_succ, Finsupp.sum_smul_index (fun _ ↦ rfl)]
    let U := (univ : Finset (Fin (sInf L))).biUnion
      fun k ↦ (repeatedAverage n (repeatedAverageTail n L k)).support
    have hsupp_sub :
        (∑ k : Fin (sInf L), repeatedAverage n (repeatedAverageTail n L k)).support ⊆ U := by
      intro x hx; rw [Finsupp.mem_support_iff, sum_apply'] at hx; by_contra hnot
      simp only [U, mem_biUnion, mem_univ, true_and, not_exists, Finsupp.notMem_support_iff] at hnot
      exact hx (sum_eq_zero fun k _ ↦ hnot k)
    have hcomm : (∑ k : Fin (sInf L), repeatedAverage n (repeatedAverageTail n L k)).sum
        (fun _ v ↦ v) =
        ∑ k : Fin (sInf L), (repeatedAverage n (repeatedAverageTail n L k)).sum (fun _ v ↦ v) := by
      rw [Finsupp.sum_of_support_subset _ hsupp_sub _ (fun _ _ ↦ rfl)]
      simp_rw [sum_apply']; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_; symm
      exact Finsupp.sum_of_support_subset _ (subset_biUnion_of_mem (fun j : Fin (sInf L) ↦
        (repeatedAverage n (repeatedAverageTail n L j)).support) (mem_univ k)) _ (fun _ _ ↦ rfl)
    have hterm : ∀ k : Fin (sInf L),
        (repeatedAverage n (repeatedAverageTail n L k)).sum (fun _ v ↦ v) = 1 := fun k ↦ by
      rw [repeatedAverageTail_eq_schreierSegTail hL hpos n k]
      exact ih (schreierSegTail_infinite hL n k)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h)
    calc (∑ k : Fin (sInf L), repeatedAverage n (repeatedAverageTail n L k)).sum
          (fun _ a ↦ 1 / ((sInf L : ℕ) : ℝ) * a)
        = (1 / ((sInf L : ℕ) : ℝ)) * (∑ k : Fin (sInf L),
            repeatedAverage n (repeatedAverageTail n L k)).sum (fun _ v ↦ v) := by
              simp only [Finsupp.sum, ← mul_sum]
      _ = (1 / ((sInf L : ℕ) : ℝ)) * ((sInf L : ℕ) : ℝ) := by rw [hcomm]; simp [hterm]
      _ = 1 := by field_simp [hne]

/-- The support of `repeatedAverage n L` belongs to `IsSchreierN n`. -/
theorem isSchreierN_support_repeatedAverage {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) : IsSchreierN n (repeatedAverage n L).support :=
  support_repeatedAverage hL hpos n ▸ isSchreierN_maxInitialSchreierSeg hL hpos n

/-- The support of `repeatedAverage n L` is contained in `L`. -/
theorem coe_support_repeatedAverage_subset {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) : ((repeatedAverage n L).support : Set ℕ) ⊆ L :=
  (coe_subset.mpr (support_repeatedAverage hL hpos n).le).trans
    (coe_maxInitialSchreierSeg_subset hL hpos n)

/-- Initial segment property for `(repeatedAverage n L).support` inside `L`. -/
theorem mem_support_repeatedAverage_of_le {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) {x y : ℕ} (hx : x ∈ L) (hy : y ∈ (repeatedAverage n L).support) (hxy : x ≤ y) :
    x ∈ (repeatedAverage n L).support :=
  support_repeatedAverage hL hpos n ▸ mem_maxInitialSchreierSeg_of_le hL hpos n hx
    (support_repeatedAverage hL hpos n ▸ hy) hxy

/-- Maximality of `(repeatedAverage n L).support`: any `F ∈ IsSchreierN n` contained in `L` that
contains `(repeatedAverage n L).support` equals `(repeatedAverage n L).support`. -/
theorem eq_support_repeatedAverage_of_subset {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) {F : Finset ℕ} (hFL : ↑F ⊆ L) (hBF : (repeatedAverage n L).support ⊆ F)
    (hFS : IsSchreierN n F) : F = (repeatedAverage n L).support :=
  (eq_maxInitialSchreierSeg_of_subset hL hpos n hFL
    (support_repeatedAverage hL hpos n ▸ hBF) hFS).trans (support_repeatedAverage hL hpos n).symm

/-- No element of `L \ (repeatedAverage n L).support` can be adjoined while staying in
`IsSchreierN n`. -/
theorem not_isSchreierN_insert_support_repeatedAverage {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) {m : ℕ}
    (hm : m ∈ L \ ((repeatedAverage n L).support : Set ℕ)) :
    ¬ IsSchreierN n (insert m (repeatedAverage n L).support) := by
  rw [support_repeatedAverage hL hpos n] at hm ⊢
  exact not_isSchreierN_insert_maxInitialSchreierSeg hL hpos n hm

/-- For `1 ≤ n`, `(repeatedAverage n L).support` has cardinality at least `sInf L`. -/
theorem sInf_le_card_support_repeatedAverage {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    sInf L ≤ (repeatedAverage n L).support.card :=
  (support_repeatedAverage hL hpos n).symm ▸ sInf_le_card_maxInitialSchreierSeg hL hpos hn

/-- On the `j`-th block `maxInitialSchreierSeg n (schreierSegTail n L j)`,
`repeatedAverage (n + 1) L x = ((sInf L : ℕ) : ℝ)⁻¹ * repeatedAverage n (schreierSegTail n L j) x`.
-/
theorem repeatedAverage_succ_apply_of_mem {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) {j : Fin (sInf L)} {x : ℕ} (hx : x ∈ maxInitialSchreierSeg n (schreierSegTail n L j)) :
    repeatedAverage (n + 1) L x =
      ((sInf L : ℕ) : ℝ)⁻¹ * repeatedAverage n (schreierSegTail n L j) x := by
  rw [repeatedAverage_succ, Finsupp.smul_apply, smul_eq_mul, sum_apply', one_div]; congr 1
  rw [sum_eq_single j]
  · rw [repeatedAverageTail_eq_schreierSegTail hL hpos n j]
  · intro k _ hkj; rw [repeatedAverageTail_eq_schreierSegTail hL hpos n k]
    refine Finsupp.notMem_support_iff.mp ?_
    rw [support_repeatedAverage (schreierSegTail_infinite hL n k)
      (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n k h) n]
    exact disjoint_left.mp (pairwise_disjoint_maxInitialSchreierSeg hL hpos n hkj.symm) hx
  · intro h; exact absurd (mem_univ j) h

/-- Explicit evaluation at `n = 1`: `repeatedAverage 1 L` equals `((sInf L : ℕ) : ℝ)⁻¹` on
`maxInitialSchreierSeg 1 L` and `0` elsewhere. -/
theorem repeatedAverage_one_apply {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (x : ℕ) :
    repeatedAverage 1 L x =
      if x ∈ maxInitialSchreierSeg 1 L then ((sInf L : ℕ) : ℝ)⁻¹ else 0 := by
  split_ifs with hx
  · rw [maxInitialSchreierSeg_succ, mem_biUnion] at hx; obtain ⟨j, _, hxj⟩ := hx
    rw [repeatedAverage_succ_apply_of_mem hL hpos 0 hxj, repeatedAverage_zero]
    rw [maxInitialSchreierSeg_zero, mem_singleton] at hxj; simp [hxj]
  · refine Finsupp.notMem_support_iff.mp ?_; rwa [support_repeatedAverage hL hpos 1]

/-- Upper bound `repeatedAverage n L k ≤ (((sInf L : ℕ) : ℝ)⁻¹) ^ n` for all `k : ℕ`. -/
theorem repeatedAverage_le_inv_min_pow {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n k : ℕ) : repeatedAverage n L k ≤ (((sInf L : ℕ) : ℝ)⁻¹) ^ n := by
  induction n generalizing L with
  | zero => rw [repeatedAverage_zero, Finsupp.single_apply, pow_zero]; split_ifs <;> norm_num
  | succ n ih =>
    by_cases hk : k ∈ maxInitialSchreierSeg (n + 1) L
    · rw [maxInitialSchreierSeg_succ, mem_biUnion] at hk; obtain ⟨j, _, hkj⟩ := hk
      rw [repeatedAverage_succ_apply_of_mem hL hpos n hkj, pow_succ']
      exact mul_le_mul_of_nonneg_left ((ih (schreierSegTail_infinite hL n j)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n j h)).trans (pow_le_pow_left₀
        (by positivity) (inv_anti₀ (Nat.cast_pos.mpr (one_le_sInf_of_infinite hL hpos))
        (Nat.cast_le.mpr (sInf_le_sInf_schreierSegTail hL n j))) n)) (by positivity)
    · rw [Finsupp.notMem_support_iff.mp (by rwa [support_repeatedAverage hL hpos (n + 1)])]
      positivity

/-- Exact attainment of the maximum value at `sInf L`:
`repeatedAverage n L (sInf L) = (((sInf L : ℕ) : ℝ)⁻¹) ^ n`. -/
theorem repeatedAverage_sInf_eq {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    repeatedAverage n L (sInf L) = (((sInf L : ℕ) : ℝ)⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : sInf L ∈ maxInitialSchreierSeg n
        (schreierSegTail n L (⟨0, one_le_sInf_of_infinite hL hpos⟩ : Fin (sInf L))) := by
      simpa using sInf_mem_maxInitialSchreierSeg hL hpos n
    rw [repeatedAverage_succ_apply_of_mem hL hpos n hmem, schreierSegTail_zero, ih, pow_succ']

/-- The supremum of `repeatedAverage n L` over its support equals
`(((sInf L : ℕ) : ℝ)⁻¹) ^ n`. -/
theorem sup'_support_repeatedAverage {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (n : ℕ) :
    (repeatedAverage n L).support.sup'
        (by rw [support_repeatedAverage hL hpos n]; exact maxInitialSchreierSeg_nonempty hL hpos n)
        (fun k ↦ repeatedAverage n L k) = (((sInf L : ℕ) : ℝ)⁻¹) ^ n :=
  le_antisymm (sup'_le _ _ fun k _ ↦ repeatedAverage_le_inv_min_pow hL hpos n k) <| by
    rw [← repeatedAverage_sInf_eq hL hpos n]
    exact le_sup' (fun k ↦ repeatedAverage n L k)
      (by rw [support_repeatedAverage hL hpos n]; exact sInf_mem_maxInitialSchreierSeg hL hpos n)

private lemma inv_pow_le_repeatedAverage {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) {z x : ℕ} (hz : 1 ≤ z) (hle : ∀ w ∈ maxInitialSchreierSeg n L, w ≤ z)
    (hx : x ∈ maxInitialSchreierSeg n L) : ((z : ℝ)⁻¹) ^ n ≤ repeatedAverage n L x := by
  induction n generalizing L with
  | zero => rw [maxInitialSchreierSeg_zero, mem_singleton] at hx; simp [hx]
  | succ n ih =>
    rw [maxInitialSchreierSeg_succ, mem_biUnion] at hx; obtain ⟨j, _, hxj⟩ := hx
    rw [repeatedAverage_succ_apply_of_mem hL hpos n hxj, pow_succ']
    have hmem_sub : maxInitialSchreierSeg n (schreierSegTail n L j) ⊆
        maxInitialSchreierSeg (n + 1) L := fun w hw ↦ by
      rw [maxInitialSchreierSeg_succ, mem_biUnion]; exact ⟨j, mem_univ _, hw⟩
    exact mul_le_mul (inv_anti₀ (Nat.cast_pos.mpr (one_le_sInf_of_infinite hL hpos))
      (Nat.cast_le.mpr (hle (sInf L) (sInf_mem_maxInitialSchreierSeg hL hpos (n + 1)))))
      (ih (schreierSegTail_infinite hL n j) (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n j h)
        (fun w hw ↦ hle w (hmem_sub hw)) hxj) (by positivity) (by positivity)

/-- `repeatedAverage n L` is monotone decreasing on its support. -/
theorem repeatedAverage_anti_of_mem_support {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) {x y : ℕ} (hx : x ∈ (repeatedAverage n L).support)
    (hy : y ∈ (repeatedAverage n L).support) (hxy : x ≤ y) :
    repeatedAverage n L y ≤ repeatedAverage n L x := by
  rw [support_repeatedAverage hL hpos n] at hx hy
  induction n generalizing L with
  | zero => rw [maxInitialSchreierSeg_zero, mem_singleton] at hx hy; rw [hx, hy]
  | succ n ih =>
    have hx' := hx; have hy' := hy; rw [maxInitialSchreierSeg_succ, mem_biUnion] at hx' hy'
    obtain ⟨i, _, hxi⟩ := hx'; obtain ⟨j, _, hyj⟩ := hy'
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [repeatedAverage_succ_apply_of_mem hL hpos n hxi,
        repeatedAverage_succ_apply_of_mem hL hpos n hyj]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let z := sInf (schreierSegTail n L ((i : ℕ) + 1))
      have hz_pos : 1 ≤ z := one_le_sInf_of_infinite (schreierSegTail_infinite hL n (i + 1))
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n (i + 1) h)
      have hle_z : ∀ w ∈ maxInitialSchreierSeg n (schreierSegTail n L i), w ≤ z := fun w hw ↦ by
        have hz_mem := Nat.sInf_mem (schreierSegTail_infinite hL n (i + 1)).nonempty
        rw [schreierSegTail_succ] at hz_mem
        exact (lt_of_mem_maxInitialSchreierSeg_of_mem_sdiff (schreierSegTail_infinite hL n i)
          (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n i h) n hw hz_mem).le
      exact ((repeatedAverage_le_inv_min_pow (schreierSegTail_infinite hL n j)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n j h) n y).trans
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (Nat.cast_pos.mpr hz_pos)
          (Nat.cast_le.mpr (sInf_schreierSegTail_mono hL n (Nat.succ_le_of_lt hij)))) n)).trans
        (inv_pow_le_repeatedAverage (schreierSegTail_infinite hL n i)
          (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n i h) n hz_pos hle_z hxi)
    · rw [repeatedAverage_succ_apply_of_mem hL hpos n hxi,
        repeatedAverage_succ_apply_of_mem hL hpos n hyj]
      exact mul_le_mul_of_nonneg_left (ih (schreierSegTail_infinite hL n i)
        (fun _ h ↦ one_le_of_mem_schreierSegTail hpos n i h) hxi hyj) (by positivity)
    · have := isSuccessiveFamily_maxInitialSchreierSeg hL hpos n hji y hyj x hxi; omega

end RepeatedAverage

/-! ### 3. The repeated averages bound (AT Proposition 2.13) -/

section RepeatedAverageBound

/-- For any finite set `F : Finset ℕ` and infinite positive `L`, the sum of `repeatedAverage n L`
over `F` is at most `1`. -/
theorem repeatedAverage_sum_le_one {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x)
    (n : ℕ) (F : Finset ℕ) : ∑ k ∈ F, repeatedAverage n L k ≤ 1 := by
  rw [← sum_subset inter_subset_left fun k hk hkn ↦ Finsupp.notMem_support_iff.mp fun hks ↦
    hkn (mem_inter.mpr ⟨hk, hks⟩), ← repeatedAverage_sum_eq_one hL hpos n, Finsupp.sum]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun k _ _ ↦ repeatedAverage_nonneg n L k

private lemma geom_sum_half_lt_two (K : ℕ) : ∑ s ∈ range K, ((1 / 2 : ℝ) ^ s) < 2 := by
  have hformula : ∀ m : ℕ, ∑ s ∈ range m, ((1 / 2 : ℝ) ^ s) = 2 - 2 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [hformula K]; have hpos : 0 < 2 * (1 / 2 : ℝ) ^ K := by positivity
  linarith

private lemma split_fin_sum_from {l : ℕ} (S : Fin l → ℝ) {j₀ j₁ : Fin l}
    (hj₁ : (j₁ : ℕ) = (j₀ : ℕ) + 1) (hzero : ∀ j : Fin l, j < j₀ → S j = 0) :
    ∑ j : Fin l, S j = S j₀ + ∑ j ∈ univ.filter (j₁ ≤ ·), S j := by
  rw [← add_sum_erase _ S (mem_univ j₀)]; congr 1
  rw [← sum_filter_add_sum_filter_not (univ.erase j₀) (j₁ ≤ ·)]
  have h1 : (univ.erase j₀).filter (j₁ ≤ ·) = univ.filter (j₁ ≤ ·) := by
    ext j; simp only [mem_filter, mem_erase, ne_eq, mem_univ, and_true, true_and]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦
      ⟨Fin.ne_of_gt (Fin.lt_def.mpr (by have := Fin.le_def.mp h; omega)), h⟩⟩
  have h2 : ∑ j ∈ (univ.erase j₀).filter (fun j ↦ ¬ j₁ ≤ j), S j = 0 := sum_eq_zero fun j hj ↦ by
    have h' := mem_filter.mp hj
    have hjne : (j : ℕ) ≠ (j₀ : ℕ) := fun h ↦ (mem_erase.mp h'.1).1 (Fin.ext h)
    have hnot : ¬ (j₀ : ℕ) + 1 ≤ (j : ℕ) := by rw [← hj₁]; exact h'.2
    exact hzero j (Fin.lt_def.mpr (by omega))
  rw [h1, h2, add_zero]

private lemma repeatedAverage_sum_tail_zero_lt {L : Set ℕ} (hL : L.Infinite)
    (hpos : ∀ x ∈ L, 1 ≤ x) {F : Finset ℕ} (hF : IsSchreierN 1 F) (hFne : F.Nonempty)
    {j₀ : Fin (sInf L)} (hj₁_lt : (j₀ : ℕ) + 1 < sInf L)
    (hS_lt : ∀ j : Fin (sInf L), j < j₀ → ∑ k ∈ F, repeatedAverage 1 (schreierSegTail 1 L j) k = 0)
    {x₀ : ℕ} (hx₀F : x₀ ∈ F)
    (hx₀B : x₀ ∈ maxInitialSchreierSeg 1 (schreierSegTail 1 L j₀)) :
    ∑ j : Fin (sInf L), ∑ k ∈ F, repeatedAverage 1 (schreierSegTail 1 L j) k < 3 := by
  let T := schreierSegTail 1 L; let B : ℕ → Finset ℕ := fun j ↦ maxInitialSchreierSeg 1 (T j)
  let S : Fin (sInf L) → ℝ := fun j ↦ ∑ k ∈ F, repeatedAverage 1 (T j) k
  have hT_inf : ∀ j, (T j).Infinite := fun j ↦ schreierSegTail_infinite hL 1 j
  have hT_pos : ∀ j, ∀ x ∈ T j, 1 ≤ x := fun j _ h ↦ one_le_of_mem_schreierSegTail hpos 1 j h
  let j₁ : Fin (sInf L) := ⟨(j₀ : ℕ) + 1, hj₁_lt⟩
  let I_tail := univ.filter fun j : Fin (sInf L) ↦ j₁ ≤ j
  have hx₀_lt_Tj1 : x₀ < sInf (T j₁) := by
    have hs_mem : sInf (T j₁) ∈ T ((j₀ : ℕ) + 1) := Nat.sInf_mem (hT_inf j₁).nonempty
    dsimp only [T] at hs_mem; rw [schreierSegTail_succ] at hs_mem
    exact lt_of_mem_maxInitialSchreierSeg_of_mem_sdiff (hT_inf j₀) (hT_pos j₀) 1 hx₀B hs_mem
  let F_tail := I_tail.biUnion fun j ↦ F ∩ B j
  have hcard_tail : F_tail.card < sInf (T j₁) := by
    have hdisj_0 : Disjoint (F ∩ B j₀) F_tail := disjoint_left.mpr fun x hx0 hxt ↦ by
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hxt
      have hj_lt : j₀ < j := Fin.lt_def.mpr
        (by have := Fin.le_def.mp (mem_filter.mp hj).2; dsimp [j₁] at this; omega)
      exact disjoint_left.mp (pairwise_disjoint_maxInitialSchreierSeg hL hpos 1 hj_lt.ne)
        (mem_inter.mp hx0).2 (mem_inter.mp hxj).2
    have hcard_sum : (F ∩ B j₀).card + F_tail.card ≤ F.card :=
      (card_union_of_disjoint hdisj_0).symm.trans_le <| card_le_card
        (union_subset inter_subset_left (biUnion_subset.mpr fun _ _ ↦ inter_subset_left))
    have h0_pos : 1 ≤ (F ∩ B j₀).card := card_pos.mpr ⟨x₀, mem_inter.mpr ⟨hx₀F, hx₀B⟩⟩
    have hF_le := ((isSchreierN_one_iff.mp hF).resolve_left hFne.ne_empty).card_le_of_mem hx₀F
    omega
  have htail_sum : ∑ j ∈ I_tail, S j < 1 := by
    have hle_j : ∀ j ∈ I_tail,
        S j ≤ ((F ∩ B j).card : ℝ) * ((sInf (T j₁) : ℕ) : ℝ)⁻¹ := fun j hj ↦ by
      have hSj_sub : S j = ∑ k ∈ F ∩ B j, repeatedAverage 1 (T j) k := by
        dsimp only [S]; symm
        refine sum_subset inter_subset_left fun k hk hkn ↦ Finsupp.notMem_support_iff.mp ?_
        rw [support_repeatedAverage (hT_inf j) (hT_pos j) 1]
        exact fun hkB ↦ hkn (mem_inter.mpr ⟨hk, hkB⟩)
      rw [hSj_sub]
      calc ∑ k ∈ F ∩ B j, repeatedAverage 1 (T j) k
          ≤ ∑ _ ∈ F ∩ B j, ((sInf (T j) : ℕ) : ℝ)⁻¹ := sum_le_sum fun k _ ↦ by
              simpa using repeatedAverage_le_inv_min_pow (hT_inf j) (hT_pos j) 1 k
        _ = ((F ∩ B j).card : ℝ) * ((sInf (T j) : ℕ) : ℝ)⁻¹ := by simp
        _ ≤ ((F ∩ B j).card : ℝ) * ((sInf (T j₁) : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left
              (inv_anti₀ (Nat.cast_pos.mpr (one_le_sInf_of_infinite (hT_inf j₁) (hT_pos j₁)))
                (Nat.cast_le.mpr (sInf_schreierSegTail_mono hL 1 (mem_filter.mp hj).2)))
              (Nat.cast_nonneg _)
    have hcard_eq : F_tail.card = ∑ j ∈ I_tail, (F ∩ B j).card := card_biUnion fun _ _ _ _ hab ↦
      (pairwise_disjoint_maxInitialSchreierSeg hL hpos 1 hab).mono
        inter_subset_right inter_subset_right
    have hpos_T1 : (0 : ℝ) < ((sInf (T j₁) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (one_le_sInf_of_infinite (hT_inf j₁) (hT_pos j₁))
    calc ∑ j ∈ I_tail, S j
        ≤ ∑ j ∈ I_tail, ((F ∩ B j).card : ℝ) * ((sInf (T j₁) : ℕ) : ℝ)⁻¹ := sum_le_sum hle_j
      _ = (F_tail.card : ℝ) * ((sInf (T j₁) : ℕ) : ℝ)⁻¹ := by rw [← sum_mul, hcard_eq, Nat.cast_sum]
      _ < ((sInf (T j₁) : ℕ) : ℝ) * ((sInf (T j₁) : ℕ) : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hcard_tail) (inv_pos.mpr hpos_T1)
      _ = 1 := mul_inv_cancel₀ hpos_T1.ne'
  rw [split_fin_sum_from S (rfl : (j₁ : ℕ) = (j₀ : ℕ) + 1) hS_lt]
  have h0_le := repeatedAverage_sum_le_one (hT_inf j₀) (hT_pos j₀) 1 F; linarith

private lemma repeatedAverage_sum_tail_succ_lt {p : ℕ}
    (ih : ∀ {L : Set ℕ}, L.Infinite → (∀ x ∈ L, 1 ≤ x) → ∀ {F : Finset ℕ}, IsSchreierN (p + 1) F →
      ∑ k ∈ F, repeatedAverage (p + 2) L k < 3 / ((sInf L : ℕ) : ℝ))
    {L : Set ℕ} (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) (hl2 : 2 ≤ sInf L)
    {F : Finset ℕ} (hF : IsSchreierN (p + 2) F) (hFne : F.Nonempty)
    {j₀ : Fin (sInf L)} (hj₁_lt : (j₀ : ℕ) + 1 < sInf L)
    (hS_lt : ∀ j : Fin (sInf L), j < j₀ →
      ∑ k ∈ F, repeatedAverage (p + 2) (schreierSegTail (p + 2) L j) k = 0)
    {x₀ : ℕ} (hx₀F : x₀ ∈ F)
    (hx₀B : x₀ ∈ maxInitialSchreierSeg (p + 2) (schreierSegTail (p + 2) L j₀)) :
    ∑ j : Fin (sInf L), ∑ k ∈ F, repeatedAverage (p + 2) (schreierSegTail (p + 2) L j) k < 3 := by
  let T := schreierSegTail (p + 2) L
  let S : Fin (sInf L) → ℝ := fun j ↦ ∑ k ∈ F, repeatedAverage (p + 2) (T j) k
  have hT_inf : ∀ j, (T j).Infinite := fun j ↦ schreierSegTail_infinite hL (p + 2) j
  have hT_pos : ∀ j, ∀ x ∈ T j, 1 ≤ x :=
    fun j _ h ↦ one_le_of_mem_schreierSegTail hpos (p + 2) j h
  have hS_le_one : ∀ j : Fin (sInf L), S j ≤ 1 :=
    fun j ↦ repeatedAverage_sum_le_one (hT_inf j) (hT_pos j) (p + 2) F
  let j₁ : Fin (sInf L) := ⟨(j₀ : ℕ) + 1, hj₁_lt⟩
  have hx₀_lt_Tj1 : x₀ < sInf (T j₁) := by
    have hs_mem := Nat.sInf_mem (hT_inf j₁).nonempty
    dsimp only [T] at hs_mem; rw [schreierSegTail_succ] at hs_mem
    exact lt_of_mem_maxInitialSchreierSeg_of_mem_sdiff (hT_inf j₀) (hT_pos j₀) (p + 2) hx₀B hs_mem
  obtain ⟨r, E, hr, hEsucc, _, hEn, hEU, hr_le⟩ := exists_decomp_isSchreierN_succ hF hFne
  let M := sInf (T j₁)
  have hr_lt_M : r < M := (hr_le.trans (min'_le F x₀ hx₀F)).trans_lt hx₀_lt_Tj1
  have hM8 : 8 ≤ M := by
    have h1 : 8 ≤ sInf (T 1) := by
      rw [show T 1 = L \ (maxInitialSchreierSeg (p + 2) L : Set ℕ) from rfl]
      have h2 := two_pow_mul_sInf_le_sInf_sdiff hL hpos (show 2 ≤ p + 2 by omega)
      have := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hl2) hl2; omega
    exact h1.trans (sInf_schreierSegTail_mono hL (p + 2) (by change 1 ≤ (j₀ : ℕ) + 1; omega))
  by_cases hlast2 : (j₀ : ℕ) + 2 = sInf L
  · rw [split_fin_sum_from S (rfl : (j₁ : ℕ) = (j₀ : ℕ) + 1) hS_lt]
    have hrest_eq : ∑ j ∈ univ.filter (j₁ ≤ ·), S j = S j₁ := sum_eq_single j₁ (fun j hj hne ↦ by
      have hge := Fin.le_def.mp (mem_filter.mp hj).2
      exact absurd (Fin.ext (by dsimp [j₁] at hge ⊢; have := j.isLt; omega)) hne)
      (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ _, le_rfl⟩) h)
    rw [hrest_eq]; have h0 := hS_le_one j₀; have h1 := hS_le_one j₁; linarith
  · have hj₂_lt : (j₀ : ℕ) + 2 < sInf L := by omega
    let I_rest := univ.filter fun j : Fin (sInf L) ↦ (j₀ : ℕ) + 2 ≤ (j : ℕ)
    have hI_rest_ne : I_rest.Nonempty :=
      ⟨⟨(j₀ : ℕ) + 2, hj₂_lt⟩, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
    have hsplit : ∑ j : Fin (sInf L), S j = S j₀ + S j₁ + ∑ j ∈ I_rest, S j := by
      rw [split_fin_sum_from S (rfl : (j₁ : ℕ) = (j₀ : ℕ) + 1) hS_lt, add_assoc]
      congr 1; rw [← add_sum_erase _ S (mem_filter.mpr ⟨mem_univ j₁, le_rfl⟩)]; congr 1
      refine sum_congr (by ext j; simp only [mem_erase, ne_eq, mem_filter, mem_univ, true_and,
        I_rest, Fin.ext_iff, Fin.le_def]; dsimp [j₁]; omega) fun _ _ ↦ rfl
    have hTj_growth : ∀ s : ℕ, 2 ^ s * (2 ^ M * M) ≤ sInf (T ((j₀ : ℕ) + 2 + s)) := fun s ↦ by
      induction s with
      | zero =>
        rw [show (j₀ : ℕ) + 2 + 0 = (j₁ : ℕ) + 1 from rfl, pow_zero, one_mul]
        exact two_pow_mul_sInf_schreierSegTail_le_succ hL hpos (by omega) j₁
      | succ s ihs =>
        rw [Nat.pow_succ']
        have hstep := two_mul_sInf_schreierSegTail_le_succ hL hpos
          (by omega : 1 ≤ p + 2) ((j₀ : ℕ) + 2 + s)
        rw [show (j₀ : ℕ) + 2 + s + 1 = (j₀ : ℕ) + 2 + (s + 1) by omega] at hstep
        calc 2 * 2 ^ s * (2 ^ M * M) = 2 * (2 ^ s * (2 ^ M * M)) := by ring
          _ ≤ 2 * sInf (T ((j₀ : ℕ) + 2 + s)) := Nat.mul_le_mul_left 2 ihs
          _ ≤ sInf (T ((j₀ : ℕ) + 2 + (s + 1))) := hstep
    have hSj_bound : ∀ j ∈ I_rest,
        S j < 3 / (2 ^ M : ℝ) * (1 / 2 : ℝ) ^ ((j : ℕ) - ((j₀ : ℕ) + 2)) := fun j hj ↦ by
      have hj_ge := (mem_filter.mp hj).2
      let s := (j : ℕ) - ((j₀ : ℕ) + 2); have hj_eq : (j : ℕ) = (j₀ : ℕ) + 2 + s := by omega
      have hdecomp_sum : S j = ∑ i : Fin r, ∑ k ∈ E i, repeatedAverage (p + 2) (T j) k := by
        dsimp only [S]; rw [← hEU, sum_biUnion (hEsucc.pairwise_disjoint.set_pairwise _)]
      have hsum_lt : S j < (r : ℝ) * (3 / ((sInf (T j) : ℕ) : ℝ)) := by
        have hlt := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr))
          fun i _ ↦ ih (hT_inf j) (hT_pos j) (hEn i)
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        rwa [hdecomp_sum]
      have hTj_pos : (0 : ℝ) < ((sInf (T j) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (one_le_sInf_of_infinite (hT_inf j) (hT_pos j))
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hpow_M_pos : (0 : ℝ) < (2 ^ M : ℝ) := by positivity
      have hgrow : (2 ^ s * 2 ^ M * M : ℝ) ≤ ((sInf (T j) : ℕ) : ℝ) := by
        have hnat := hTj_growth s; rw [← hj_eq] at hnat
        exact_mod_cast (by linarith : 2 ^ s * 2 ^ M * M ≤ sInf (T j))
      calc S j < (r : ℝ) * (3 / ((sInf (T j) : ℕ) : ℝ)) := hsum_lt
        _ ≤ (M : ℝ) * (3 / ((sInf (T j) : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr_lt_M.le) (by positivity)
        _ ≤ (M : ℝ) * (3 / (2 ^ s * 2 ^ M * M : ℝ)) := by gcongr
        _ = 3 / (2 ^ M : ℝ) * (1 / 2 : ℝ) ^ s := by
              have h2s : (2 ^ s : ℝ) ≠ 0 := by positivity
              rw [one_div, inv_pow]; field_simp [hM_pos.ne', hpow_M_pos.ne', h2s]
    have hrest_lt : ∑ j ∈ I_rest, S j < 1 := by
      let f : ℕ → ℝ := fun s ↦ 3 / (2 ^ M : ℝ) * (1 / 2 : ℝ) ^ s
      have himg : I_rest.image (fun j : Fin (sInf L) ↦ (j : ℕ) - ((j₀ : ℕ) + 2)) ⊆ range (sInf L) :=
        image_subset_iff.mpr fun j _ ↦ mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun j : Fin (sInf L) ↦ (j : ℕ) - ((j₀ : ℕ) + 2)) I_rest :=
        fun a ha b hb hab ↦ Fin.ext (by
          have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; dsimp at hab; omega)
      have h2 : ∑ j ∈ I_rest, f ((j : ℕ) - ((j₀ : ℕ) + 2)) ≤ ∑ s ∈ range (sInf L), f s := by
        rw [← sum_image hinj]
        exact sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by dsimp [f]; positivity)
      have h3 : ∑ s ∈ range (sInf L), f s < 3 / (2 ^ M : ℝ) * 2 := by
        dsimp only [f]; rw [← mul_sum]
        exact mul_lt_mul_of_pos_left (geom_sum_half_lt_two (sInf L)) (by positivity)
      have hpow8 : (2 ^ 8 : ℝ) ≤ (2 ^ M : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hM8
      have h4 : 3 / (2 ^ M : ℝ) * 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow8)
          (by norm_num)).trans (by norm_num)
      exact lt_of_lt_of_le (sum_lt_sum_of_nonempty hI_rest_ne hSj_bound)
        (le_trans h2 (le_trans h3.le h4))
    rw [hsplit]; have h0 := hS_le_one j₀; have h1 := hS_le_one j₁; linarith

/-- **Argyros--Tolias Repeated Averages Bound**: for `1 ≤ n`, infinite positive `L`, and any
`F : Finset ℕ` with `IsSchreierN (n - 1) F`,
`∑ k ∈ F, repeatedAverage n L k < 3 / ((sInf L : ℕ) : ℝ)`. -/
theorem repeatedAverage_sum_lt_three_div {n : ℕ} (hn : 1 ≤ n) {L : Set ℕ}
    (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) {F : Finset ℕ} (hF : IsSchreierN (n - 1) F) :
    ∑ k ∈ F, repeatedAverage n L k < 3 / ((sInf L : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn; simp only [Nat.add_sub_cancel] at hF
  induction m generalizing L F with
  | zero =>
    have hl_pos : (0 : ℝ) < ((sInf L : ℕ) : ℝ) := Nat.cast_pos.mpr (one_le_sInf_of_infinite hL hpos)
    rcases isSchreierN_zero_iff.mp hF with rfl | ⟨a, _, rfl⟩
    · rw [sum_empty]; exact div_pos (by norm_num) hl_pos
    · rw [sum_singleton]
      have hle := repeatedAverage_le_inv_min_pow hL hpos 1 a; rw [pow_one, ← one_div] at hle
      exact hle.trans_lt (div_lt_div_of_pos_right (by norm_num) hl_pos)
  | succ m ih =>
    have hl := one_le_sInf_of_infinite hL hpos
    by_cases hl1 : sInf L = 1
    · rw [hl1, Nat.cast_one, div_one]
      exact (repeatedAverage_sum_le_one hL hpos (m + 2) F).trans_lt (by norm_num)
    have hl2 : 2 ≤ sInf L := by omega
    by_cases hFne : F.Nonempty
    · let T := schreierSegTail (m + 1) L
      let B : ℕ → Finset ℕ := fun j ↦ maxInitialSchreierSeg (m + 1) (T j)
      let S : Fin (sInf L) → ℝ := fun j ↦ ∑ k ∈ F, repeatedAverage (m + 1) (T j) k
      have hT_inf : ∀ j, (T j).Infinite := fun j ↦ schreierSegTail_infinite hL (m + 1) j
      have hT_pos : ∀ j, ∀ x ∈ T j, 1 ≤ x :=
        fun j _ h ↦ one_le_of_mem_schreierSegTail hpos (m + 1) j h
      have hsum_eq : ∑ k ∈ F, repeatedAverage (m + 2) L k =
          (1 / ((sInf L : ℕ) : ℝ)) * ∑ j : Fin (sInf L), S j := by
        have hstep : ∀ k : ℕ, repeatedAverage (m + 2) L k =
            (1 / ((sInf L : ℕ) : ℝ)) * ∑ j : Fin (sInf L), repeatedAverage (m + 1) (T j) k := by
          intro k; rw [repeatedAverage_succ, Finsupp.smul_apply, smul_eq_mul, sum_apply']
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [repeatedAverageTail_eq_schreierSegTail hL hpos (m + 1) j]
        simp_rw [hstep, ← mul_sum]; rw [Finset.sum_comm]
      rw [hsum_eq, show 3 / ((sInf L : ℕ) : ℝ) = (1 / ((sInf L : ℕ) : ℝ)) * 3 by ring]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      have hS_zero : ∀ j : Fin (sInf L), Disjoint F (B j) → S j = 0 := fun j hdisj ↦
        sum_eq_zero fun k hk ↦ Finsupp.notMem_support_iff.mp <| by
          rw [support_repeatedAverage (hT_inf j) (hT_pos j) (m + 1)]
          exact disjoint_left.mp hdisj hk
      let J : Finset (Fin (sInf L)) := univ.filter fun j ↦ (F ∩ B j).Nonempty
      by_cases hJ : J.Nonempty
      · let j₀ := J.min' hJ
        have hS_lt_j0 : ∀ j : Fin (sInf L), j < j₀ → S j = 0 := fun j hj ↦
          hS_zero j (disjoint_left.mpr fun x hxF hxB ↦ not_le_of_gt hj
            (min'_le J j (mem_filter.mpr ⟨mem_univ j, ⟨x, mem_inter.mpr ⟨hxF, hxB⟩⟩⟩)))
        by_cases hlast : (j₀ : ℕ) + 1 = sInf L
        · rw [sum_eq_single j₀ (fun j _ hjne ↦ hS_lt_j0 j
            (lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hjne)) (fun h ↦ absurd (mem_univ j₀) h)]
          exact (repeatedAverage_sum_le_one (hT_inf j₀) (hT_pos j₀) (m + 1) F).trans_lt
            (by norm_num)
        · obtain ⟨x₀, hx₀⟩ := (mem_filter.mp (min'_mem J hJ)).2
          obtain ⟨hx₀F, hx₀B⟩ := mem_inter.mp hx₀
          cases m with
          | zero =>
            exact repeatedAverage_sum_tail_zero_lt hL hpos hF hFne (by omega) hS_lt_j0 hx₀F hx₀B
          | succ p =>
            exact repeatedAverage_sum_tail_succ_lt (fun {M} hM hMp {G} hG ↦ by exact ih hM hMp hG)
              hL hpos hl2 hF hFne (by omega) hS_lt_j0 hx₀F hx₀B
      · rw [sum_eq_zero fun j _ ↦ hS_zero j (disjoint_left.mpr fun x hxF hxB ↦
          hJ ⟨j, mem_filter.mpr ⟨mem_univ j, ⟨x, mem_inter.mpr ⟨hxF, hxB⟩⟩⟩⟩)]; norm_num
    · rw [not_nonempty_iff_eq_empty.mp hFne, sum_empty]
      exact div_pos (by norm_num) (Nat.cast_pos.mpr hl)

end RepeatedAverageBound

/-! ### 4. Basic and `ℓ_p`-basic special convex combinations -/

section SpecialConvexCombinations

/-- A finitely supported function `x : ℕ →₀ ℝ` is an `(n, ε)`-basic special convex combination if
it is non-negative, sums to `1`, has `IsSchreierN n x.support`, and gives sum `< ε` on every
`G ⊆ x.support` belonging to `IsSchreierN (n - 1)`. -/
def IsBasicSpecialConvexComb (n : ℕ) (ε : ℝ) (x : ℕ →₀ ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ x.sum (fun _ v ↦ v) = 1 ∧ IsSchreierN n x.support ∧
    ∀ G : Finset ℕ, G ⊆ x.support → IsSchreierN (n - 1) G → ∑ i ∈ G, x i < ε

/-- Definitional unfolding of `PaperLib.Finset.IsBasicSpecialConvexComb`. -/
theorem isBasicSpecialConvexComb_def {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ} :
    IsBasicSpecialConvexComb n ε x ↔ (∀ i, 0 ≤ x i) ∧ x.sum (fun _ v ↦ v) = 1 ∧
      IsSchreierN n x.support ∧
        ∀ G : Finset ℕ, G ⊆ x.support → IsSchreierN (n - 1) G → ∑ i ∈ G, x i < ε := Iff.rfl

/-- Equivalent characterization quantifying over all `G ∈ IsSchreierN (n - 1)` without requiring
`G ⊆ x.support`. -/
theorem isBasicSpecialConvexComb_iff_forall {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ} :
    IsBasicSpecialConvexComb n ε x ↔ (∀ i, 0 ≤ x i) ∧ x.sum (fun _ v ↦ v) = 1 ∧
      IsSchreierN n x.support ∧
        ∀ G : Finset ℕ, IsSchreierN (n - 1) G → ∑ i ∈ G, x i < ε := by
  refine ⟨fun ⟨hn, hs, hS, hlt⟩ ↦ ⟨hn, hs, hS, fun G hG ↦ ?_⟩,
    fun ⟨hn, hs, hS, hlt⟩ ↦ ⟨hn, hs, hS, fun G _ hG ↦ hlt G hG⟩⟩
  rw [← sum_subset inter_subset_left fun i hi hin ↦ Finsupp.notMem_support_iff.mp fun his ↦
    hin (mem_inter.mpr ⟨hi, his⟩)]
  exact hlt (G ∩ x.support) inter_subset_right (hG.subset inter_subset_left)

/-- Non-negativity projection for `IsBasicSpecialConvexComb`. -/
theorem IsBasicSpecialConvexComb.nonneg {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsBasicSpecialConvexComb n ε x) (i : ℕ) : 0 ≤ x i := hx.1 i

/-- Total mass projection for `IsBasicSpecialConvexComb`. -/
theorem IsBasicSpecialConvexComb.sum_eq_one {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsBasicSpecialConvexComb n ε x) : x.sum (fun _ v ↦ v) = 1 := hx.2.1

/-- Support regularity projection for `IsBasicSpecialConvexComb`. -/
theorem IsBasicSpecialConvexComb.isSchreierN_support {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsBasicSpecialConvexComb n ε x) : IsSchreierN n x.support := hx.2.2.1

/-- Small-subset bound projection for `IsBasicSpecialConvexComb`. -/
theorem IsBasicSpecialConvexComb.sum_lt {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsBasicSpecialConvexComb n ε x) {G : Finset ℕ} (hG : IsSchreierN (n - 1) G) :
    ∑ i ∈ G, x i < ε := (isBasicSpecialConvexComb_iff_forall.mp hx).2.2.2 G hG

/-- Every `(n, ε)`-basic special convex combination satisfies `0 < ε`. -/
theorem IsBasicSpecialConvexComb.pos_eps {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsBasicSpecialConvexComb n ε x) : 0 < ε := by
  simpa using hx.sum_lt (isSchreierN_empty (n - 1))

/-- For `1 ≤ n` and `3 / ((sInf L : ℕ) : ℝ) ≤ ε`, `repeatedAverage n L` is an `(n, ε)`-basic
special convex combination. -/
theorem repeatedAverage_isBasicSpecialConvexComb {n : ℕ} (hn : 1 ≤ n) {L : Set ℕ}
    (hL : L.Infinite) (hpos : ∀ x ∈ L, 1 ≤ x) {ε : ℝ} (hε : 3 / ((sInf L : ℕ) : ℝ) ≤ ε) :
    IsBasicSpecialConvexComb n ε (repeatedAverage n L) :=
  ⟨repeatedAverage_nonneg n L, repeatedAverage_sum_eq_one hL hpos n,
    isSchreierN_support_repeatedAverage hL hpos n, fun _ _ hG ↦
      (repeatedAverage_sum_lt_three_div hn hL hpos hG).trans_le hε⟩

/-- A finitely supported function `x : ℕ →₀ ℝ` is a `(p, n, ε)`-basic special convex combination
if `x i = (c i) ^ (1 / p)` (with matching support) for some `(n, ε)`-basic special convex
combination `c`. -/
def IsLpBasicSpecialConvexComb (p : ℝ) (n : ℕ) (ε : ℝ) (x : ℕ →₀ ℝ) : Prop :=
  ∃ c : ℕ →₀ ℝ, IsBasicSpecialConvexComb n ε c ∧ x.support = c.support ∧ ∀ i, x i = (c i) ^ (1 / p)

/-- Definitional unfolding of `PaperLib.Finset.IsLpBasicSpecialConvexComb`. -/
theorem isLpBasicSpecialConvexComb_def {p : ℝ} {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ} :
    IsLpBasicSpecialConvexComb p n ε x ↔ ∃ c : ℕ →₀ ℝ,
      IsBasicSpecialConvexComb n ε c ∧ x.support = c.support ∧ ∀ i, x i = (c i) ^ (1 / p) := Iff.rfl

/-- At `p = 1`, `IsLpBasicSpecialConvexComb 1 n ε x` coincides with
`IsBasicSpecialConvexComb n ε x`. -/
@[simp, grind =]
theorem isLpBasicSpecialConvexComb_one_iff {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ} :
    IsLpBasicSpecialConvexComb 1 n ε x ↔ IsBasicSpecialConvexComb n ε x :=
  ⟨fun ⟨c, hc, _, hval⟩ ↦ (Finsupp.ext fun i ↦ by simp [hval i] : x = c) ▸ hc,
   fun hx ↦ ⟨x, hx, rfl, fun i ↦ by simp⟩⟩

/-- Non-negativity of a `(p, n, ε)`-basic special convex combination. -/
theorem IsLpBasicSpecialConvexComb.nonneg {p : ℝ} {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsLpBasicSpecialConvexComb p n ε x) (i : ℕ) : 0 ≤ x i := by
  obtain ⟨c, hc, -, hval⟩ := hx; rw [hval i]; exact Real.rpow_nonneg (hc.nonneg i) _

/-- Any `(p, n, ε)`-basic special convex combination must have `p ≠ 0`. -/
theorem IsLpBasicSpecialConvexComb.ne_zero {p : ℝ} {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsLpBasicSpecialConvexComb p n ε x) : p ≠ 0 := by
  rintro rfl; obtain ⟨c, -, -, hval⟩ := hx; let i := x.support.sup id + 1
  have hi_not : i ∉ x.support := fun hi ↦ by
    have hle : id i ≤ x.support.sup id := le_sup (f := id) hi
    change i ≤ x.support.sup id at hle; omega
  have hx0 : x i = 0 := Finsupp.notMem_support_iff.mp hi_not
  have hx1 : x i = 1 := by simp [hval i]
  linarith

/-- Support regularity for `IsLpBasicSpecialConvexComb`. -/
theorem IsLpBasicSpecialConvexComb.isSchreierN_support {p : ℝ} {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsLpBasicSpecialConvexComb p n ε x) : IsSchreierN n x.support := by
  obtain ⟨c, hc, hsupp, -⟩ := hx; exact hsupp ▸ hc.isSchreierN_support

/-- Unit `ℓ_p` mass of a `(p, n, ε)`-basic special convex combination. -/
theorem IsLpBasicSpecialConvexComb.sum_rpow_eq_one {p : ℝ} {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsLpBasicSpecialConvexComb p n ε x) : ∑ i ∈ x.support, (x i) ^ p = 1 := by
  have hp0 := hx.ne_zero; obtain ⟨c, hc, hsupp, hval⟩ := hx; rw [hsupp]
  calc ∑ i ∈ c.support, (x i) ^ p = ∑ i ∈ c.support, c i := sum_congr rfl fun i _ ↦ by
        rw [hval i, one_div, Real.rpow_inv_rpow (hc.nonneg i) hp0]
    _ = 1 := hc.sum_eq_one

/-- Small-subset `ℓ_p` bound for a `(p, n, ε)`-basic special convex combination. -/
theorem IsLpBasicSpecialConvexComb.sum_rpow_lt {p : ℝ} {n : ℕ} {ε : ℝ} {x : ℕ →₀ ℝ}
    (hx : IsLpBasicSpecialConvexComb p n ε x) {G : Finset ℕ} (hG : IsSchreierN (n - 1) G) :
    ∑ i ∈ G, (x i) ^ p < ε := by
  have hp0 := hx.ne_zero; obtain ⟨c, hc, -, hval⟩ := hx
  rw [sum_congr rfl fun i _ ↦ by rw [hval i, one_div, Real.rpow_inv_rpow (hc.nonneg i) hp0]]
  exact hc.sum_lt hG

/-- Every `(n, ε)`-basic special convex combination induces a `(p, n, ε)`-basic special convex
combination with identical support whenever `p ≠ 0`. -/
theorem IsBasicSpecialConvexComb.isLpBasicSpecialConvexComb {n : ℕ} {ε : ℝ} {c : ℕ →₀ ℝ}
    (hc : IsBasicSpecialConvexComb n ε c) {p : ℝ} (hp : p ≠ 0) :
    ∃ x : ℕ →₀ ℝ, IsLpBasicSpecialConvexComb p n ε x ∧ x.support = c.support := by
  have hp_inv : 1 / p ≠ 0 := one_div_ne_zero hp
  let x := c.mapRange (fun t : ℝ ↦ t ^ (1 / p)) (Real.zero_rpow hp_inv)
  have hsupp : x.support = c.support := by
    ext i; simp only [x, Finsupp.mem_support_iff, Finsupp.mapRange_apply]
    exact Real.rpow_ne_zero (hc.nonneg i) hp_inv
  exact ⟨x, ⟨c, hc, hsupp, fun i ↦ Finsupp.mapRange_apply⟩, hsupp⟩

/-- **Existence of `(n, ε)`-basic special convex combinations**: for every infinite `M ⊆ ℕ⁺`,
`n ≥ 1`, and `ε > 0`, there exists `k` such that every maximal `𝒮_n`-subset `F ⊆ M` lying in
`[k, ∞)` is the support of an `(n, ε)`-basic special convex combination. -/
theorem exists_basicSpecialConvexComb {M : Set ℕ} (hM : M.Infinite) (hpos : ∀ x ∈ M, 1 ≤ x)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ F : Finset ℕ, (↑F ⊆ M) → IsSchreierN n F →
      (∀ G : Finset ℕ, ↑G ⊆ M → F ⊂ G → ¬ IsSchreierN n G) →
      (∀ m ∈ F, k ≤ m) → ∃ x : ℕ →₀ ℝ, IsBasicSpecialConvexComb n ε x ∧ x.support = F := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (3 / ε) 1)
  have hk1 : 1 ≤ k := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hk).le
  refine ⟨k, fun F hFM hFn hFmax hkF ↦ ?_⟩
  have hFne : F.Nonempty := by
    by_contra hFempty; rw [not_nonempty_iff_eq_empty.mp hFempty] at hFmax
    obtain ⟨a, ha⟩ := hM.nonempty
    exact hFmax {a} (by simpa using ha) (empty_ssubset.mpr (singleton_nonempty a))
      (isSchreierN_singleton_iff.mpr (hpos a ha))
  let L : Set ℕ := (F : Set ℕ) ∪ (M ∩ Set.Ioi (F.max' hFne))
  have hL_inf : L.Infinite := ((by ext z; simp [Set.mem_Ioi, Set.mem_Iic, not_le] :
    M ∩ Set.Ioi (F.max' hFne) = M \ Set.Iic (F.max' hFne)) ▸
      hM.sdiff (Set.finite_Iic (F.max' hFne))).mono Set.subset_union_right
  have hL_pos : ∀ z ∈ L, 1 ≤ z :=
    fun z hz ↦ hz.elim (fun hzF ↦ hpos z (hFM hzF)) (fun hzM ↦ hpos z hzM.1)
  have hk_le_sInf : k ≤ sInf L := by
    rcases Nat.sInf_mem hL_inf.nonempty with hsF | ⟨_, hs_gt⟩
    · exact hkF (sInf L) hsF
    · obtain ⟨m, hmF⟩ := hFne
      exact ((hkF m hmF).trans (le_max' F m hmF)).trans (Set.mem_Ioi.mp hs_gt).le
  have hBF : maxInitialSchreierSeg n L ⊆ F := by
    by_contra hnot; obtain ⟨z, hzB, hzF⟩ := not_subset.mp hnot
    have hzL := coe_maxInitialSchreierSeg_subset hL_inf hL_pos n (mem_coe.mpr hzB)
    have hz_gt : F.max' hFne < z := hzL.elim (fun h ↦ absurd h hzF) (fun h ↦ Set.mem_Ioi.mp h.2)
    have hFB : F ⊂ maxInitialSchreierSeg n L := ⟨fun y hyF ↦ mem_maxInitialSchreierSeg_of_le
      hL_inf hL_pos n (Set.mem_union_left _ hyF) hzB ((le_max' F y hyF).trans hz_gt.le),
      fun h ↦ hzF (h hzB)⟩
    exact hFmax _ ((coe_maxInitialSchreierSeg_subset hL_inf hL_pos n).trans
      (Set.union_subset hFM Set.inter_subset_left)) hFB
      (isSchreierN_maxInitialSchreierSeg hL_inf hL_pos n)
  have h3_le : 3 / ((sInf L : ℕ) : ℝ) ≤ ε := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hL_cast : (k : ℝ) ≤ ((sInf L : ℕ) : ℝ) := Nat.cast_le.mpr hk_le_sInf
    exact (div_le_div_of_nonneg_left (by norm_num) hk_pos hL_cast).trans
      ((div_lt_iff₀ hk_pos).mpr (by
        linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_left _ _) hk)])).le
  exact ⟨repeatedAverage n L, repeatedAverage_isBasicSpecialConvexComb hn hL_inf hL_pos h3_le,
    (support_repeatedAverage hL_inf hL_pos n).trans
      (eq_maxInitialSchreierSeg_of_subset hL_inf hL_pos n Set.subset_union_left hBF hFn).symm⟩

/-- **Existence of `(p, n, ε)`-basic special convex combinations**: for `0 < p`, infinite
`M ⊆ ℕ⁺`, `n ≥ 1`, and `ε > 0`, every far-out maximal `𝒮_n`-subset `F ⊆ M` is the support of
a `(p, n, ε)`-basic special convex combination. -/
theorem exists_lpBasicSpecialConvexComb {M : Set ℕ} (hM : M.Infinite) (hpos : ∀ x ∈ M, 1 ≤ x)
    {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ F : Finset ℕ, (↑F ⊆ M) → IsSchreierN n F →
      (∀ G : Finset ℕ, ↑G ⊆ M → F ⊂ G → ¬ IsSchreierN n G) →
      (∀ m ∈ F, k ≤ m) → ∃ x : ℕ →₀ ℝ, IsLpBasicSpecialConvexComb p n ε x ∧ x.support = F := by
  obtain ⟨k, hk⟩ := exists_basicSpecialConvexComb hM hpos hn hε
  refine ⟨k, fun F hFM hFn hFmax hkF ↦ ?_⟩
  obtain ⟨c, hc, rfl⟩ := hk F hFM hFn hFmax hkF; exact hc.isLpBasicSpecialConvexComb hp.ne'

/-- Direct existence of an `(n, ε)`-basic special convex combination supported in `M ∩ [k, ∞)`
for any infinite `M ⊆ ℕ⁺`, `n ≥ 1`, `ε > 0`, and `k : ℕ`. -/
theorem exists_basicSpecialConvexComb_subset {M : Set ℕ} (hM : M.Infinite)
    (hpos : ∀ x ∈ M, 1 ≤ x) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ x : ℕ →₀ ℝ,
      IsBasicSpecialConvexComb n ε x ∧ (x.support : Set ℕ) ⊆ M ∧ ∀ m ∈ x.support, k ≤ m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε); let m0 := max k (max N 1); let L := M ∩ Set.Ici m0
  have hL_inf : L.Infinite := ((by ext z; simp [L, Set.mem_Ici, Set.mem_Iio, not_lt] :
    L = M \ Set.Iio m0) ▸ hM.sdiff (Set.finite_Iio _))
  have hL_pos : ∀ z ∈ L, 1 ≤ z := fun z hz ↦ hpos z hz.1
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := by
    have : 1 ≤ m0 := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast (by omega : 0 < m0)
  have h3_le : 3 / ((sInf L : ℕ) : ℝ) ≤ ε := by
    have hL_cast : (m0 : ℝ) ≤ ((sInf L : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.sInf_mem hL_inf.nonempty).2
    have hN_lt : 3 / ε < (m0 : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
    exact (div_le_div_of_nonneg_left (by norm_num) hm0_pos hL_cast).trans
      ((div_lt_iff₀ hm0_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hN_lt])).le
  refine ⟨repeatedAverage n L, repeatedAverage_isBasicSpecialConvexComb hn hL_inf hL_pos h3_le,
    (coe_support_repeatedAverage_subset hL_inf hL_pos n).trans Set.inter_subset_left, fun m hm ↦
      (le_max_left k _).trans (coe_support_repeatedAverage_subset hL_inf hL_pos n hm).2⟩

/-! ### 5. Benchmark evaluations and sharpness witnesses -/

/-- On `Set.Ici 2 = {2, 3, 4, ...}`, the maximal initial `𝒮_1`-segment is `{2, 3}`. -/
theorem maxInitialSchreierSeg_one_Ici_two : maxInitialSchreierSeg 1 (Set.Ici 2) = {2, 3} := by
  have hsInf : sInf (Set.Ici 2) = 2 := by simp
  have ht0 : schreierSegTail 0 (Set.Ici 2) 0 = Set.Ici 2 := rfl
  have ht1 : schreierSegTail 0 (Set.Ici 2) 1 = Set.Ici 3 := by
    rw [schreierSegTail_succ, ht0, maxInitialSchreierSeg_zero, hsInf]
    ext x; simp [Set.mem_Ici]; omega
  rw [maxInitialSchreierSeg_succ, hsInf]; ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton]; constructor
  · rintro ⟨⟨_ | _ | j, hj⟩, hx⟩
    · simp only [ht0, maxInitialSchreierSeg_zero, hsInf, mem_singleton] at hx; exact Or.inl hx
    · simp only [ht1, maxInitialSchreierSeg_zero, mem_singleton] at hx
      exact Or.inr (hx.trans (by simp))
    · omega
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, by simp [ht0, hsInf]⟩
    · exact ⟨⟨1, by omega⟩, by simp [ht1]⟩

/-- Positive benchmark: `repeatedAverage 1 (Set.Ici 2)` is a `(1, 1)`-basic special convex
combination (since `∑_{k ∈ G} ≤ 1/2 < 1` for `G ∈ 𝒮_0`). -/
theorem repeatedAverage_one_Ici_two_isBasicSpecialConvexComb :
    IsBasicSpecialConvexComb 1 1 (repeatedAverage 1 (Set.Ici 2)) := by
  have hL := Set.Ici_infinite 2
  have hpos : ∀ x ∈ Set.Ici 2, 1 ≤ x := fun _ hx ↦ le_trans (by omega) (Set.mem_Ici.mp hx)
  refine ⟨repeatedAverage_nonneg 1 (Set.Ici 2), repeatedAverage_sum_eq_one hL hpos 1,
    isSchreierN_support_repeatedAverage hL hpos 1, fun G _ hG ↦ ?_⟩
  rcases isSchreierN_zero_iff.mp hG with rfl | ⟨a, _, rfl⟩
  · norm_num
  · rw [sum_singleton, repeatedAverage_one_apply hL hpos a]
    have hs : sInf (Set.Ici 2) = 2 := by simp
    split_ifs <;> norm_num [hs]

/-- Sharpness benchmark: `repeatedAverage 1 (Set.Ici 2)` fails to be a `(1, 1 / 2)`-basic
special convex combination, since `{2} ∈ 𝒮_0` carries mass `1 / 2`. -/
theorem not_isBasicSpecialConvexComb_repeatedAverage_one_Ici_two :
    ¬ IsBasicSpecialConvexComb 1 (1 / 2) (repeatedAverage 1 (Set.Ici 2)) := by
  have hL := Set.Ici_infinite 2
  have hpos : ∀ x ∈ Set.Ici 2, 1 ≤ x := fun _ hx ↦ le_trans (by omega) (Set.mem_Ici.mp hx)
  intro h
  have h2m : (2 : ℕ) ∈ maxInitialSchreierSeg 1 (Set.Ici 2) := by
    rw [maxInitialSchreierSeg_one_Ici_two]; simp
  have hlt := h.2.2.2 {2} (singleton_subset_iff.mpr
    (by rw [support_repeatedAverage hL hpos 1]; exact h2m))
    (isSchreierN_singleton_iff.mpr (by omega))
  rw [sum_singleton, repeatedAverage_one_apply hL hpos 2] at hlt
  have hs : sInf (Set.Ici 2) = 2 := by simp
  simp only [h2m, ↓reduceIte, hs, one_div] at hlt; exact lt_irrefl _ hlt

/-- Positive benchmark at `p = 2`: `repeatedAverage 1 (Set.Ici 2)` yields a `(2, 1, 1)`-basic
special convex combination with support `{2, 3}`. -/
theorem repeatedAverage_one_Ici_two_isLpBasicSpecialConvexComb_two :
    ∃ x : ℕ →₀ ℝ, IsLpBasicSpecialConvexComb 2 1 1 x ∧ x.support = {2, 3} := by
  obtain ⟨x, hx, hsupp⟩ :=
    repeatedAverage_one_Ici_two_isBasicSpecialConvexComb.isLpBasicSpecialConvexComb
      (by norm_num : (2 : ℝ) ≠ 0)
  exact ⟨x, hx, hsupp.trans ((support_repeatedAverage (Set.Ici_infinite 2)
    (fun _ hx ↦ le_trans (by omega) (Set.mem_Ici.mp hx)) 1).trans
      maxInitialSchreierSeg_one_Ici_two)⟩

end SpecialConvexCombinations

end PaperLib.Finset
