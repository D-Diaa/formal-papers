module

public import PaperLib.Combinatorics.Additive.ZeroSum.Constant
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Fintype

import Mathlib.Logic.Equiv.Fintype

/-!
# Index-Counted Zero-Sum Subsequence Multiplicities `(k | X)`

This module defines index-counted zero-sum subsequence multiplicities
`PaperLib.Finset.zeroSumCount`, `PaperLib.Finset.zeroSumCountInt`, and
`PaperLib.Multiset.zeroSumCount` (corresponding to Reiher's $\reih{k}{X}$ notation), together
with their monotonicity, embedding-invariance, and complementary-size double-counting identities
modulo $p$.

## Main declarations

* `PaperLib.Finset.zeroSumCount`, `PaperLib.Finset.zeroSumCount_def`,
  `PaperLib.Finset.zeroSumCount_zero`, `PaperLib.Finset.zeroSumCount_of_card_lt`,
  `PaperLib.Finset.zeroSumCount_pos_iff`, `PaperLib.Finset.zeroSumCount_eq_zero_iff`,
  `PaperLib.Finset.zeroSumCount_eq_zero_of_subset`,
  `PaperLib.Finset.zeroSumCount_map_embedding`.
* `PaperLib.Finset.zeroSumCountInt`, `PaperLib.Finset.zeroSumCountInt_def`,
  `PaperLib.Finset.zeroSumCountInt_natCast`, `PaperLib.Finset.zeroSumCountInt_zero`,
  `PaperLib.Finset.zeroSumCountInt_of_neg`, `PaperLib.Finset.zeroSumCountInt_of_card_lt`.
* `PaperLib.Finset.sum_powersetCard_zeroSumCount`,
  `PaperLib.Finset.sum_powersetCard_sub_zeroSumCount`,
  `PaperLib.Finset.sum_powersetCard_sub_zeroSumCountInt`: double-counting identities over
  $m$-element and complementary $(|s| - n)$-element subsets.
* `PaperLib.Multiset.zeroSumCount`, `PaperLib.Multiset.zeroSumCount_def`,
  `PaperLib.Multiset.zeroSumCount_zero`, `PaperLib.Multiset.zeroSumCount_of_neg`,
  `PaperLib.Multiset.zeroSumCount_of_card_lt`,
  `PaperLib.Multiset.zeroSumCount_pos_iff_hasZeroSumSubseq`,
  `PaperLib.Multiset.zeroSumCount_eq_zero_iff`, `PaperLib.Multiset.zeroSumCount_eq_zero_of_le`,
  `PaperLib.Multiset.zeroSumCount_map_val_eq`.
-/

public section

namespace PaperLib

namespace Finset

open _root_.Finset

section ZeroSumCount

variable {ι ι' G : Type*} [AddCommMonoid G]

/-- The number of $k$-element subsets $t \subseteq s$ whose indexed sum $\sum_{i \in t} g(i)$
equals $0$. -/
@[expose] noncomputable def zeroSumCount (s : Finset ι) (g : ι → G) (k : ℕ) : ℕ := by
  classical exact ((s.powersetCard k).filter (fun t ↦ ∑ i ∈ t, g i = 0)).card

/-- Definitional unfolding of `PaperLib.Finset.zeroSumCount`. -/
theorem zeroSumCount_def (s : Finset ι) (g : ι → G) (k : ℕ) :
    zeroSumCount s g k = by
      classical exact ((s.powersetCard k).filter (fun t ↦ ∑ i ∈ t, g i = 0)).card := rfl

/-- For $k = 0$, the empty subset is the unique zero-sum subset, so `zeroSumCount s g 0 = 1`. -/
@[simp]
theorem zeroSumCount_zero (s : Finset ι) (g : ι → G) : zeroSumCount s g 0 = 1 := by
  classical rw [zeroSumCount_def, Finset.powersetCard_zero, Finset.filter_singleton]; simp

/-- When $s.\mathrm{card} < k$, there are no $k$-element subsets of $s$, so
`zeroSumCount s g k = 0`. -/
theorem zeroSumCount_of_card_lt {s : Finset ι} (g : ι → G) {k : ℕ} (hk : s.card < k) :
    zeroSumCount s g k = 0 := by
  classical
  rw [zeroSumCount_def, Finset.powersetCard_eq_empty.mpr hk, Finset.filter_empty, Finset.card_empty]

/-- Positivity characterization of `PaperLib.Finset.zeroSumCount`. -/
theorem zeroSumCount_pos_iff {s : Finset ι} {g : ι → G} {k : ℕ} :
    0 < zeroSumCount s g k ↔ ∃ t ⊆ s, t.card = k ∧ ∑ i ∈ t, g i = 0 := by
  classical
  rw [zeroSumCount_def, Finset.card_pos]
  simp [Finset.Nonempty, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

/-- Vanishing characterization of `PaperLib.Finset.zeroSumCount`. -/
theorem zeroSumCount_eq_zero_iff {s : Finset ι} {g : ι → G} {k : ℕ} :
    zeroSumCount s g k = 0 ↔ ¬ ∃ t ⊆ s, t.card = k ∧ ∑ i ∈ t, g i = 0 := by
  rw [← zeroSumCount_pos_iff, Nat.pos_iff_ne_zero, not_not]

/-- If `zeroSumCount s g k = 0` and `u ⊆ s`, then `zeroSumCount u g k = 0`. -/
theorem zeroSumCount_eq_zero_of_subset {u s : Finset ι} (hus : u ⊆ s) {g : ι → G} {k : ℕ}
    (hs : zeroSumCount s g k = 0) : zeroSumCount u g k = 0 := by
  rw [zeroSumCount_eq_zero_iff] at hs ⊢
  exact fun ⟨t, htu, hc, hsum⟩ ↦ hs ⟨t, htu.trans hus, hc, hsum⟩

/-- Pushing forward `PaperLib.Finset.zeroSumCount` along a `Finset.map` by an embedding
`e : ι ↪ ι'`. -/
theorem zeroSumCount_map_embedding (e : ι ↪ ι') (s : Finset ι) (g' : ι' → G) (k : ℕ) :
    zeroSumCount (s.map e) g' k = zeroSumCount s (fun i ↦ g' (e i)) k := by
  classical
  rw [zeroSumCount_def, zeroSumCount_def, Finset.powersetCard_map]
  refine (Finset.card_bij (fun (t : Finset ι) _ ↦ Finset.map e t) ?_ ?_ ?_).symm
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_map.mpr ⟨t, ht.1, Finset.mapEmbedding_apply⟩,
      by simpa [Finset.sum_map] using ht.2⟩
  · intro t₁ _ t₂ _ heq; exact Finset.map_inj.mp heq
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_map] at hu
    rcases hu with ⟨⟨t, ht, rfl⟩, hsum⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, by simpa [Finset.mapEmbedding_apply, Finset.sum_map]
      using hsum⟩, Finset.mapEmbedding_apply⟩

/-- Integer-indexed version of `PaperLib.Finset.zeroSumCount`, returning $0$ for negative $k$. -/
@[expose] noncomputable def zeroSumCountInt (s : Finset ι) (g : ι → G) (k : ℤ) : ℕ :=
  if 0 ≤ k then zeroSumCount s g k.toNat else 0

/-- Definitional unfolding of `PaperLib.Finset.zeroSumCountInt`. -/
theorem zeroSumCountInt_def (s : Finset ι) (g : ι → G) (k : ℤ) :
    zeroSumCountInt s g k = if 0 ≤ k then zeroSumCount s g k.toNat else 0 := rfl

/-- On nonnegative integer casts `k : ℕ`, `zeroSumCountInt` equals `zeroSumCount`. -/
@[simp]
theorem zeroSumCountInt_natCast (s : Finset ι) (g : ι → G) (k : ℕ) :
    zeroSumCountInt s g (k : ℤ) = zeroSumCount s g k := by simp [zeroSumCountInt_def]

/-- At $k = 0$, `zeroSumCountInt s g 0 = 1`. -/
@[simp]
theorem zeroSumCountInt_zero (s : Finset ι) (g : ι → G) : zeroSumCountInt s g 0 = 1 := by
  simpa using zeroSumCountInt_natCast s g 0

/-- When $k < 0$, `zeroSumCountInt s g k = 0`. -/
theorem zeroSumCountInt_of_neg (s : Finset ι) (g : ι → G) {k : ℤ} (hk : k < 0) :
    zeroSumCountInt s g k = 0 := by rw [zeroSumCountInt_def, ite_eq_right_iff]; intro; omega

/-- When $(s.\mathrm{card} : \mathbb{Z}) < k$, `zeroSumCountInt s g k = 0`. -/
theorem zeroSumCountInt_of_card_lt {s : Finset ι} (g : ι → G) {k : ℤ}
    (hk : (s.card : ℤ) < k) : zeroSumCountInt s g k = 0 := by
  rw [zeroSumCountInt_def]; split_ifs with h0
  · exact zeroSumCount_of_card_lt g (by omega)
  · rfl

/-- **Double-counting identity**: for $k \le m$, summing `zeroSumCount u g k` over all
$m$-element subsets $u \subseteq s$ gives `(s.card - k).choose (m - k) * zeroSumCount s g k`. -/
theorem sum_powersetCard_zeroSumCount (s : Finset ι) (g : ι → G) {m k : ℕ} (hkm : k ≤ m) :
    (∑ u ∈ s.powersetCard m, zeroSumCount u g k) =
      (s.card - k).choose (m - k) * zeroSumCount s g k := by
  classical
  let Z : Finset (Finset ι) := (s.powersetCard k).filter (fun t ↦ ∑ i ∈ t, g i = 0)
  have hLHS : (∑ u ∈ s.powersetCard m, zeroSumCount u g k) =
      ∑ u ∈ s.powersetCard m, ∑ t ∈ Z, if t ⊆ u then 1 else 0 := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hus : u ⊆ s := (Finset.mem_powersetCard.mp hu).1
    rw [zeroSumCount_def, ← Finset.card_filter]
    congr 1; ext t
    simp only [Z, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨⟨⟨h.1.1.trans hus, h.1.2⟩, h.2⟩, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩⟩
  rw [hLHS, Finset.sum_comm]
  have hinner : ∀ t ∈ Z,
      (∑ u ∈ s.powersetCard m, if t ⊆ u then 1 else 0) = (s.card - k).choose (m - k) := by
    intro t ht
    obtain ⟨hts, htc⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1
    rw [← Finset.card_filter,
      Finset.card_filter_powersetCard_subset t s m hts (htc.symm ▸ hkm), htc]
  calc
    ∑ t ∈ Z, ∑ u ∈ s.powersetCard m, (if t ⊆ u then 1 else 0)
      = ∑ _t ∈ Z, (s.card - k).choose (m - k) := Finset.sum_congr rfl hinner
    _ = Z.card * (s.card - k).choose (m - k) := by simp
    _ = (s.card - k).choose (m - k) * zeroSumCount s g k := by rw [mul_comm, zeroSumCount_def]

/-- **Complementary-size double-counting identity**: for $n \le s.\mathrm{card}$, summing
`zeroSumCount u g k` over all `(s.card - n)`-element subsets $u \subseteq s$ gives
`(s.card - k).choose n * zeroSumCount s g k`. -/
theorem sum_powersetCard_sub_zeroSumCount (s : Finset ι) (g : ι → G) {n k : ℕ}
    (hns : n ≤ s.card) :
    (∑ u ∈ s.powersetCard (s.card - n), zeroSumCount u g k) =
      (s.card - k).choose n * zeroSumCount s g k := by
  by_cases hkn : k ≤ s.card - n
  · rw [sum_powersetCard_zeroSumCount s g hkn, show s.card - n - k = s.card - k - n by omega,
      Nat.choose_symm (by omega : n ≤ s.card - k)]
  · have hlt : s.card - n < k := Nat.lt_of_not_ge hkn
    have hLHS : ∑ u ∈ s.powersetCard (s.card - n), zeroSumCount u g k = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by
        have huc := (Finset.mem_powersetCard.mp hu).2
        exact zeroSumCount_of_card_lt g (by omega)
    rw [hLHS]
    rcases le_or_gt k s.card with hks | hsk
    · rw [Nat.choose_eq_zero_of_lt (by omega : s.card - k < n), zero_mul]
    · rw [zeroSumCount_of_card_lt g hsk, mul_zero]

/-- Integer-indexed complementary-size double-counting identity: for $n \le s.\mathrm{card}$ and
any $k \in \mathbb{Z}$, summing `zeroSumCountInt u g k` over all `(s.card - n)`-element
subsets $u \subseteq s$ gives `((s.card : ℤ) - k).toNat.choose n * zeroSumCountInt s g k`. -/
theorem sum_powersetCard_sub_zeroSumCountInt (s : Finset ι) (g : ι → G) {n : ℕ} (k : ℤ)
    (hns : n ≤ s.card) :
    (∑ u ∈ s.powersetCard (s.card - n), zeroSumCountInt u g k) =
      ((s.card : ℤ) - k).toNat.choose n * zeroSumCountInt s g k := by
  by_cases hk0 : 0 ≤ k
  · lift k to ℕ using hk0 with kNat
    simp_rw [zeroSumCountInt_natCast]
    by_cases hks : kNat ≤ s.card
    · rw [show ((s.card : ℤ) - (kNat : ℤ)).toNat = s.card - kNat by omega]
      exact sum_powersetCard_sub_zeroSumCount s g hns
    · have hlt : s.card < kNat := Nat.lt_of_not_ge hks
      have hLHS : ∑ u ∈ s.powersetCard (s.card - n), zeroSumCount u g kNat = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have huc := (Finset.mem_powersetCard.mp hu).2
          exact zeroSumCount_of_card_lt g (by omega)
      rw [hLHS, zeroSumCount_of_card_lt g hlt, mul_zero]
  · simp [zeroSumCountInt_of_neg _ g (Int.lt_of_not_ge hk0)]

end ZeroSumCount

end Finset

namespace Multiset

open _root_.Multiset

section ZeroSumCount

variable {G : Type*} [AddCommMonoid G]

/-- The index-counted number $\reih{k}{X}$ of submultisets of $X$ of length $k$ whose sum is $0$,
defined as `PaperLib.Finset.zeroSumCountInt X.toEnumFinset Prod.fst k`. -/
@[expose] noncomputable def zeroSumCount (X : Multiset G) (k : ℤ) : ℕ := by
  classical exact Finset.zeroSumCountInt X.toEnumFinset Prod.fst k

/-- Definitional unfolding of `PaperLib.Multiset.zeroSumCount`. -/
theorem zeroSumCount_def (X : Multiset G) (k : ℤ) :
    zeroSumCount X k = by
      classical exact Finset.zeroSumCountInt X.toEnumFinset Prod.fst k := rfl

/-- At $k = 0$, $\reih{0}{X} = 1$. -/
@[simp]
theorem zeroSumCount_zero (X : Multiset G) : zeroSumCount X 0 = 1 := by
  classical rw [zeroSumCount_def, Finset.zeroSumCountInt_zero]

/-- When $k < 0$, $\reih{k}{X} = 0$. -/
theorem zeroSumCount_of_neg (X : Multiset G) {k : ℤ} (hk : k < 0) : zeroSumCount X k = 0 := by
  classical rw [zeroSumCount_def, Finset.zeroSumCountInt_of_neg _ _ hk]

/-- When $|X| < k$, $\reih{k}{X} = 0$. -/
theorem zeroSumCount_of_card_lt (X : Multiset G) {k : ℤ} (hk : (X.card : ℤ) < k) :
    zeroSumCount X k = 0 := by
  classical
  rw [zeroSumCount_def]
  exact Finset.zeroSumCountInt_of_card_lt _ (by simpa [Multiset.card_toEnumFinset] using hk)

/-- Positivity of $\reih{k}{X}$ for $k \in \mathbb{N}$ is equivalent to
`PaperLib.Multiset.HasZeroSumSubseq k X`. -/
theorem zeroSumCount_pos_iff_hasZeroSumSubseq (X : Multiset G) (k : ℕ) :
    0 < zeroSumCount X (k : ℤ) ↔ HasZeroSumSubseq k X := by
  classical
  rw [zeroSumCount_def, Finset.zeroSumCountInt_natCast, Finset.zeroSumCount_pos_iff,
    hasZeroSumSubseq_iff]
  constructor
  · rintro ⟨t, hts, htc, htsum⟩
    exact ⟨t.1.map Prod.fst, Multiset.map_fst_le_of_subset_toEnumFinset hts, by simpa using htc,
      htsum⟩
  · rintro ⟨T, hTX, hTc, hTsum⟩
    refine ⟨T.toEnumFinset, Multiset.toEnumFinset_mono hTX,
      by simpa [Multiset.card_toEnumFinset] using hTc, ?_⟩
    have hsum : (∑ i ∈ T.toEnumFinset, i.1) = T.sum := by
      change (T.toEnumFinset.val.map Prod.fst).sum = T.sum
      rw [Multiset.map_toEnumFinset_fst]
    exact hsum.trans hTsum

/-- Vanishing of $\reih{k}{X}$ for $k \in \mathbb{N}$ is equivalent to
`¬ PaperLib.Multiset.HasZeroSumSubseq k X`. -/
theorem zeroSumCount_eq_zero_iff (X : Multiset G) (k : ℕ) :
    zeroSumCount X (k : ℤ) = 0 ↔ ¬ HasZeroSumSubseq k X := by
  rw [← zeroSumCount_pos_iff_hasZeroSumSubseq, Nat.pos_iff_ne_zero, not_not]

/-- Monotonicity of vanishing: if $\reih{k}{X} = 0$ and $Y \le X$, then $\reih{k}{Y} = 0$. -/
theorem zeroSumCount_eq_zero_of_le {Y X : Multiset G} (hYX : Y ≤ X) {k : ℤ}
    (hX : zeroSumCount X k = 0) : zeroSumCount Y k = 0 := by
  by_cases hk0 : 0 ≤ k
  · lift k to ℕ using hk0 with kNat
    rw [zeroSumCount_eq_zero_iff] at hX ⊢
    exact fun hY ↦ hX (hY.mono hYX)
  · exact zeroSumCount_of_neg Y (Int.lt_of_not_ge hk0)

/-- Evaluating `PaperLib.Finset.zeroSumCountInt` on any finset `t : Finset (G × ℕ)` yields
`PaperLib.Multiset.zeroSumCount (t.1.map Prod.fst) k`. -/
theorem zeroSumCount_map_val_eq (t : Finset (G × ℕ)) (k : ℤ) :
    Finset.zeroSumCountInt t Prod.fst k = zeroSumCount (t.1.map Prod.fst) k := by
  classical
  by_cases hk0 : 0 ≤ k
  · lift k to ℕ using hk0 with kNat
    rw [Finset.zeroSumCountInt_natCast, zeroSumCount_def, Finset.zeroSumCountInt_natCast]
    let m : Multiset G := t.1.map Prod.fst
    have hcard_fiber (a : G) :
        Fintype.card {p : t // p.1.1 = a} = Fintype.card {q : m.toEnumFinset // q.1.1 = a} := by
      have hsub : ∀ s : Finset (G × ℕ), Fintype.card {p : s // p.1.1 = a} =
          (s.filter (fun p : G × ℕ ↦ p.1 = a)).card := fun s ↦ by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun p ↦ ⟨p.1.1, Finset.mem_filter.mpr ⟨p.1.2, p.2⟩⟩
            invFun := fun q ↦ ⟨⟨q.1, (Finset.mem_filter.mp q.2).1⟩, (Finset.mem_filter.mp q.2).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hsub t, hsub m.toEnumFinset, Multiset.toEnumFinset_filter_eq, Finset.card_product,
        Finset.card_singleton, one_mul, Finset.card_range, Multiset.count_map]
      simp only [Finset.card_def, Finset.filter_val, eq_comm (a := a)]
    let eSub : t ≃ m.toEnumFinset :=
      Equiv.ofFiberEquiv (f := fun p : t ↦ p.1.1) (g := fun q : m.toEnumFinset ↦ q.1.1)
        fun a ↦ Fintype.equivOfCardEq (hcard_fiber a)
    let emb : t ↪ G × ℕ := eSub.toEmbedding.trans (Function.Embedding.subtype _)
    have hemb_map : (Finset.univ : Finset t).map emb = m.toEnumFinset := by
      ext q
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Equiv.toEmbedding_apply,
        Function.Embedding.trans_apply, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ (eSub p).2, fun hq ↦ ⟨eSub.symm ⟨q, hq⟩, by simp⟩⟩
    have hid_map : (Finset.univ : Finset t).map (Function.Embedding.subtype _) = t := by ext; simp
    have hf_eq : ∀ p : t, (emb p).1 = p.1.1 := fun p ↦
      Equiv.ofFiberEquiv_map (f := fun p : t ↦ p.1.1) (g := fun q : m.toEnumFinset ↦ q.1.1)
        (fun a ↦ Fintype.equivOfCardEq (hcard_fiber a)) p
    rw [← hemb_map, Finset.zeroSumCount_map_embedding]
    conv_lhs => rw [← hid_map, Finset.zeroSumCount_map_embedding]
    exact congrArg (fun f ↦ Finset.zeroSumCount (Finset.univ : Finset t) f kNat)
      (funext fun p ↦ (hf_eq p).symm)
  · have hneg : k < 0 := Int.lt_of_not_ge hk0
    rw [Finset.zeroSumCountInt_of_neg _ _ hneg, zeroSumCount_of_neg _ hneg]

end ZeroSumCount

end Multiset

end PaperLib

end
