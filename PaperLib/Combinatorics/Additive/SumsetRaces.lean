/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import PaperLib.Combinatorics.Additive.ShapleyFolkman

/-!
# Sumset Size Races and Prescribed Iterated Sumset Differences

Relative order types on `Fin n`-indexed tuples (`PaperLib.Fin.HasSameOrderType`,
`PaperLib.Fin.orderTypeRank`) and three unconditional iterated-sumset realization theorems, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
Fox–Kravitz–Zhang exact integer differences (`PaperLib.Finset.fox_kravitz_zhang_n`,
`PaperLib.Finset.fox_kravitz_zhang`), Kravitz all-horizon sumset size races
(`PaperLib.Finset.kravitz_sumset_race`), and non-torsion locally compact Hausdorff abelian
Haar-measure sumset races (`PaperLib.MeasureTheory.lca_nonTorsion_haar_sumset_race`).

## Main definitions

* `PaperLib.Fin.HasSameOrderType`: equivalence of relative order types for two `Fin n`-indexed
  tuples in arbitrary preorders.
* `PaperLib.Fin.orderTypeRank`: canonical positive integer rank `1 + #{j | u j < u i}` of
  coordinate `i` in a linearly ordered tuple `u`.

## Main results

* `PaperLib.Fin.HasSameOrderType.refl`, `PaperLib.Fin.HasSameOrderType.symm`,
  `PaperLib.Fin.HasSameOrderType.trans`, `PaperLib.Fin.HasSameOrderType.lt_iff`,
  `PaperLib.Fin.HasSameOrderType.eq_iff`, `PaperLib.Fin.HasSameOrderType.comp_strictMono`,
  `PaperLib.Fin.HasSameOrderType.smul_pos`, `PaperLib.Fin.HasSameOrderType.mul_pos_right`:
  equivalence-relation, monotonicity, and positive-scaling invariance API for relative order types.
* `PaperLib.Fin.orderTypeRank_pos`, `PaperLib.Fin.orderTypeRank_le`,
  `PaperLib.Fin.hasSameOrderType_orderTypeRank`: range bounds `1 ≤ orderTypeRank u i ≤ n` and
  order-type faithfulness of canonical ranks.
* `PaperLib.Finset.fox_kravitz_zhang_n`, `PaperLib.Finset.fox_kravitz_zhang`: exact realization
  of arbitrary integer iterated-sumset cardinality difference tables for `n + 1` and `2` sets.
* `PaperLib.Finset.kravitz_sumset_race`: realization of arbitrary prescribed finite-horizon order
  types for `1 ≤ h ≤ H` together with an arbitrary asymptotic order type for all `h > H`.
* `PaperLib.MeasureTheory.lca_nonTorsion_haar_sumset_race`: Haar-measure sumset race realization by
  open, Borel measurable, nonempty, finite-measure subsets in any non-torsion locally compact
  Hausdorff abelian group.

## Implementation notes

The integer realization theorems use an iterative base-extension step appending shifted intervals
intersected with triangular gadgets `({0, 1} : Finset ℕ) ∪ Icc (r + 1) L`. For the Haar-measure
realization on a non-torsion LCA group `G`, an infinite-order element `g₀ : G` embeds a Kravitz
integer family into `G`, and a symmetric precompact open neighborhood `U` of `0` keeps all
translates in `h A i` pairwise disjoint up to horizon `H`.

## References

* P. Erdős and M. B. Nathanson, *Oscillations of bases for the natural numbers*,
  Proc. Amer. Math. Soc. 53 (1975), 253–258, `doi:10.1090/s0002-9939-1975-0384739-8`.
* M. B. Nathanson, *Additive Number Theory*, Graduate Texts in Mathematics, vol. 164, Springer,
  1996, `doi:10.1007/978-1-4757-3845-2`.
* M. B. Nathanson and I. Z. Ruzsa, *Polynomial growth of sumsets in abelian semigroups*,
  J. Théor. Nombres Bordeaux 14 (2002), 553–560, `doi:10.5802/jtnb.374`.
* B. Bajnok, *Additive Combinatorics*, Chapman and Hall/CRC, 2018, `doi:10.1201/9781351137621`.
* N. Kravitz, *Relative sizes of iterated sumsets*, J. Number Theory 270 (2025), 114–129,
  `doi:10.1016/j.jnt.2025.01.007`.
* J. Fox, N. Kravitz, and S. Zhang, *Finer control on relative sizes of iterated sumsets*,
  Electron. J. Combin. 33 (2026), `doi:10.37236/14406`.

## Tags

additive combinatorics, iterated sumset, sumset race, order type, Haar measure
-/

public section

open scoped BigOperators Pointwise ENNReal Topology

/-! ### Section 1: Relative-order tuples and canonical ranks -/

namespace PaperLib.Fin

section OrderType

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ] {n : ℕ}

/-- Two `n`-tuples in preorders have the same relative order type when `u i ≤ u j ↔ v i ≤ v j`. -/
@[expose]
def HasSameOrderType (u : Fin n → α) (v : Fin n → β) : Prop :=
  ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j

/-- Definitional unfolding of `PaperLib.Fin.HasSameOrderType`. -/
theorem hasSameOrderType_def (u : Fin n → α) (v : Fin n → β) :
    HasSameOrderType u v = ∀ i j : Fin n, (u i ≤ u j ↔ v i ≤ v j) := rfl

/-- Characterization of `PaperLib.Fin.HasSameOrderType` via pairwise comparisons. -/
@[grind =]
theorem hasSameOrderType_iff {u : Fin n → α} {v : Fin n → β} :
    HasSameOrderType u v ↔ ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j := Iff.rfl

/-- Reflexivity of relative order equivalence. -/
theorem HasSameOrderType.refl (u : Fin n → α) : HasSameOrderType u u := fun _ _ ↦ Iff.rfl

/-- Symmetry of relative order equivalence. -/
theorem HasSameOrderType.symm {u : Fin n → α} {v : Fin n → β} (h : HasSameOrderType u v) :
    HasSameOrderType v u := fun i j ↦ (h i j).symm

/-- Transitivity of relative order equivalence. -/
theorem HasSameOrderType.trans {u : Fin n → α} {v : Fin n → β} {w : Fin n → γ}
    (huv : HasSameOrderType u v) (hvw : HasSameOrderType v w) : HasSameOrderType u w :=
  fun i j ↦ (huv i j).trans (hvw i j)

/-- Pairwise non-strict comparison equivalence from `PaperLib.Fin.HasSameOrderType`. -/
theorem HasSameOrderType.le_iff {u : Fin n → α} {v : Fin n → β} (h : HasSameOrderType u v)
    (i j : Fin n) : u i ≤ u j ↔ v i ≤ v j := h i j

/-- Pairwise strict comparison equivalence from `PaperLib.Fin.HasSameOrderType` in arbitrary
preorders. -/
theorem HasSameOrderType.lt_iff {u : Fin n → α} {v : Fin n → β} (h : HasSameOrderType u v)
    (i j : Fin n) : u i < u j ↔ v i < v j := by
  simp only [lt_iff_le_not_ge, h i j, h j i]

/-- Pairwise equality equivalence from `PaperLib.Fin.HasSameOrderType` in partial orders. -/
theorem HasSameOrderType.eq_iff {α' β' : Type*} [PartialOrder α'] [PartialOrder β']
    {u : Fin n → α'} {v : Fin n → β'} (h : HasSameOrderType u v) (i j : Fin n) :
    u i = u j ↔ v i = v j := by
  simp only [le_antisymm_iff, h i j, h j i]

/-- Composing a linearly ordered tuple with a strictly monotone map preserves order type. -/
theorem HasSameOrderType.comp_strictMono {α' : Type*} [LinearOrder α']
    {u : Fin n → α'} {v : Fin n → β} {f : α' → γ} (hf : StrictMono f)
    (h : HasSameOrderType u v) : HasSameOrderType (f ∘ u) v :=
  fun i j ↦ hf.le_iff_le.trans (h i j)

/-- Left-multiplying an `ℝ≥0∞`-valued tuple by a positive finite scalar preserves order type. -/
theorem HasSameOrderType.smul_pos {u : Fin n → ℝ≥0∞} {v : Fin n → β} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : HasSameOrderType u v) :
    HasSameOrderType (fun i ↦ c * u i) v :=
  fun i j ↦ (ENNReal.mul_le_mul_iff_right hc0 hctop).trans (h i j)

/-- Right-multiplying an `ℝ≥0∞`-valued tuple by a positive finite scalar preserves order type. -/
theorem HasSameOrderType.mul_pos_right {u : Fin n → ℝ≥0∞} {v : Fin n → β} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (h : HasSameOrderType u v) :
    HasSameOrderType (fun i ↦ u i * c) v :=
  fun i j ↦ (ENNReal.mul_le_mul_iff_left hc0 hctop).trans (h i j)

end OrderType

section Rank

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- Canonical positive integer rank `1 + #{j | u j < u i}` of coordinate `i` in `u`. -/
@[expose]
def orderTypeRank (u : Fin n → α) (i : Fin n) : ℕ :=
  1 + (Finset.univ.filter fun j : Fin n ↦ u j < u i).card

/-- Definitional unfolding of `PaperLib.Fin.orderTypeRank`. -/
theorem orderTypeRank_def (u : Fin n → α) (i : Fin n) :
    orderTypeRank u i = 1 + (Finset.univ.filter fun j : Fin n ↦ u j < u i).card := rfl

/-- Every coordinate of `PaperLib.Fin.orderTypeRank u` is at least `1`. -/
theorem orderTypeRank_pos (u : Fin n → α) (i : Fin n) : 1 ≤ orderTypeRank u i :=
  Nat.le_add_right 1 _

/-- Every coordinate of `PaperLib.Fin.orderTypeRank u` is at most `n`. -/
theorem orderTypeRank_le (u : Fin n → α) (i : Fin n) : orderTypeRank u i ≤ n := by
  have hc := Finset.card_le_card
    (Finset.subset_univ (insert i (Finset.univ.filter fun j : Fin n ↦ u j < u i)))
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_univ, Fintype.card_fin] at hc
  simpa [orderTypeRank, add_comm] using hc

/-- The rank tuple `PaperLib.Fin.orderTypeRank u` has the same relative order type as `u`. -/
theorem hasSameOrderType_orderTypeRank (u : Fin n → α) : HasSameOrderType (orderTypeRank u) u := by
  intro i j
  refine ⟨fun hij ↦ ?_, fun hij ↦ Nat.add_le_add_left (Finset.card_le_card fun k hk ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hij⟩) 1⟩
  by_contra hji
  have hlt : u j < u i := lt_of_not_ge hji
  have hss : (Finset.univ.filter fun k : Fin n ↦ u k < u j) ⊂
      (Finset.univ.filter fun k : Fin n ↦ u k < u i) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hlt⟩,
        fun heq ↦ by
          have hj : j ∈ Finset.univ.filter (fun k ↦ u k < u i) := by simp [hlt]
          rw [← heq] at hj
          simp at hj⟩
  have hcard := Finset.card_lt_card hss
  simp only [orderTypeRank] at hij
  omega

end Rank

example : HasSameOrderType (orderTypeRank ![(7 : ℤ), 3, 2, 9, 3, 5]) ![(7 : ℤ), 3, 2, 9, 3, 5] :=
  hasSameOrderType_orderTypeRank _

end PaperLib.Fin

/-! ### Section 2: Iterative interval-gadget construction, Fox–Kravitz–Zhang, and Kravitz -/

namespace PaperLib.Finset

open _root_.Finset

private lemma mul_mem_nsmul_nat {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) : ∀ h : ℕ, h * a ∈ h • S
  | 0 => by simp
  | h + 1 => by
    rw [succ_nsmul, Nat.add_mul, one_mul]
    exact add_mem_add (mul_mem_nsmul_nat ha h) ha

private lemma mem_nsmul_of_zero_mem {S : Finset ℕ} (h0 : 0 ∈ S) {x : ℕ} (hx : x ∈ S)
    {h : ℕ} (hh : 1 ≤ h) : x ∈ h • S := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  have h0k : 0 ∈ k • S := by simpa using mul_mem_nsmul_nat h0 k
  rw [succ_nsmul]
  simpa using add_mem_add h0k hx

private lemma mem_nsmul_zero_one : ∀ {h x : ℕ}, x ≤ h → x ∈ h • ({0, 1} : Finset ℕ)
  | 0, _, hx => by simp [Nat.eq_zero_of_le_zero hx]
  | k + 1, x, hx => by
    rw [succ_nsmul]
    by_cases hxk : x ≤ k
    · simpa using add_mem_add (mem_nsmul_zero_one hxk) (by simp : (0 : ℕ) ∈ ({0, 1} : Finset ℕ))
    · have hadd := add_mem_add (mem_nsmul_zero_one (by omega : x - 1 ≤ k))
        (by simp : (1 : ℕ) ∈ ({0, 1} : Finset ℕ))
      rwa [show x - 1 + 1 = x by omega] at hadd

private lemma Icc_add_Icc_nat {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    Icc a b + Icc c d = Icc (a + c) (b + d) := by
  ext z
  simp only [mem_add, mem_Icc]
  refine ⟨fun ⟨_, ⟨_, _⟩, _, ⟨_, _⟩, _⟩ ↦ by omega, fun ⟨_, _⟩ ↦ ?_⟩
  by_cases hmid : z ≤ b + c
  · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
  · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

private lemma nsmul_Icc_nat_eq {a b : ℕ} (hab : a ≤ b) :
    ∀ h : ℕ, h • Icc a b = Icc (h * a) (h * b)
  | 0 => by simp only [zero_nsmul, zero_mul, Icc_self]; rfl
  | h + 1 => by
    rw [succ_nsmul, nsmul_Icc_nat_eq hab h, Icc_add_Icc_nat (Nat.mul_le_mul_left h hab) hab,
      Nat.add_mul, Nat.add_mul, one_mul, one_mul]

private lemma nsmul_add_Icc_eq {S : Finset ℕ} {M a_lo a_hi : ℕ}
    (h0 : 0 ∈ S) (hM : M ∈ S) (hsub : S ⊆ Icc 0 M) (hlen : a_lo + M ≤ a_hi) :
    ∀ a : ℕ, a • S + Icc a_lo a_hi = Icc a_lo (a_hi + a * M)
  | 0 => by simp
  | a + 1 => by
    rw [succ_nsmul, add_comm (a • S), add_assoc, nsmul_add_Icc_eq h0 hM hsub hlen a]
    ext x
    simp only [mem_add, mem_Icc, Nat.add_mul, one_mul]
    refine ⟨fun ⟨_, hs, _, _, _⟩ ↦ by have := (mem_Icc.mp (hsub hs)).2; omega, fun _ ↦ ?_⟩
    by_cases hle : x ≤ a_hi + a * M
    · exact ⟨0, h0, x, ⟨by omega, hle⟩, zero_add x⟩
    · exact ⟨M, hM, x - M, ⟨by omega, by omega⟩, by omega⟩

private lemma add_image_add_left (X Y : Finset ℕ) (c : ℕ) :
    X + Y.image (c + ·) = (X + Y).image (c + ·) := by
  ext z
  simp only [mem_add, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by omega⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, c + y, ⟨y, hy, rfl⟩, by omega⟩

private lemma nsmul_image_add_left (S : Finset ℕ) (K : ℕ) :
    ∀ b : ℕ, b • S.image (K + ·) = (b • S).image (b * K + ·)
  | 0 => by ext z; simp
  | b + 1 => by
    rw [succ_nsmul, succ_nsmul, nsmul_image_add_left S K b, add_image_add_left]
    ext z
    simp only [mem_image, mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by rw [Nat.add_mul, one_mul]; omega⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨b * K + x + y, ⟨b * K + x, ⟨x, hx, rfl⟩, y, hy, rfl⟩,
        by rw [Nat.add_mul, one_mul]; omega⟩

private lemma nsmul_union_eq_biUnion (S I : Finset ℕ) :
    ∀ h : ℕ, h • (S ∪ I) = (Icc 0 h).biUnion fun b ↦ (h - b) • S + b • I
  | 0 => by simp
  | h + 1 => by
    rw [succ_nsmul, nsmul_union_eq_biUnion S I h]
    ext x
    simp only [mem_add, mem_biUnion, mem_Icc, mem_union]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨b, ⟨_, _⟩, u, hu, v, hv, rfl⟩, z, hzS | hzI, rfl⟩
      · exact ⟨b, ⟨Nat.zero_le _, by omega⟩, u + z,
          (by rw [show h + 1 - b = h - b + 1 by omega, succ_nsmul]; exact add_mem_add hu hzS),
          v, hv, by omega⟩
      · exact ⟨b + 1, ⟨Nat.zero_le _, by omega⟩, u, by simpa [Nat.succ_sub_succ_eq_sub] using hu,
          v + z, (by rw [succ_nsmul]; exact add_mem_add hv hzI), by omega⟩
    · rintro ⟨_ | b', ⟨_, _⟩, u, hu, v, hv, rfl⟩
      · simp only [Nat.sub_zero, succ_nsmul, zero_nsmul, mem_add, mem_zero] at hu hv
        rcases hu with ⟨u₁, hu₁, s, hs, rfl⟩
        subst hv
        exact ⟨u₁, ⟨0, ⟨le_rfl, Nat.zero_le _⟩, u₁, hu₁, 0, by simp, add_zero _⟩, s, Or.inl hs, rfl⟩
      · simp only [Nat.succ_sub_succ_eq_sub, succ_nsmul, mem_add] at hu hv
        rcases hv with ⟨v₁, hv₁, t, ht, rfl⟩
        exact ⟨u + v₁, ⟨b', ⟨Nat.zero_le _, by omega⟩, u, hu, v₁, hv₁, rfl⟩, t, Or.inr ht, by omega⟩

private lemma nsmul_le_mul {A : Finset ℕ} {hi : ℕ} (hA : ∀ a ∈ A, a ≤ hi) :
    ∀ {h x : ℕ}, x ∈ h • A → x ≤ h * hi
  | 0, x, hx => by simp only [zero_nsmul, mem_zero] at hx; subst hx; simp
  | h + 1, x, hx => by
    rw [succ_nsmul, mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    have hy_le := nsmul_le_mul hA hy
    have ha_le := hA a ha
    rw [Nat.add_mul, one_mul]
    omega

private lemma card_nsmul_union_shift {A J : Finset ℕ} {M N H K m : ℕ}
    (hA : ∀ a ∈ A, a ≤ M) (hJ : ∀ a ∈ J, a ≤ N) (hMN : M ≤ N) (hK : H * N < K) (hm : m ≤ H) :
    #(m • (A ∪ J.image (K + ·))) = ∑ b ∈ Icc 0 m, #((m - b) • A + b • J) := by
  rw [nsmul_union_eq_biUnion, card_biUnion]
  · refine sum_congr rfl fun b _ ↦ ?_
    rw [nsmul_image_add_left, add_image_add_left, card_image_of_injective _ (add_right_injective _)]
  · have hb : ∀ b ∈ Icc 0 m, ∀ y ∈ (m - b) • A + b • J.image (K + ·),
        b * K ≤ y ∧ y < (b + 1) * K := fun b hb y hy ↦ by
      rw [nsmul_image_add_left, add_image_add_left] at hy
      rcases mem_image.mp hy with ⟨w, hw, rfl⟩
      rcases mem_add.mp hw with ⟨u, hu, v, hv, rfl⟩
      have hu_le := nsmul_le_mul hA hu
      have hv_le := nsmul_le_mul hJ hv
      have hm_le := Nat.mul_le_mul_left (m - b) hMN
      have hmH := Nat.mul_le_mul_right N hm
      have hsumN : b * N + (m - b) * N = m * N := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (mem_Icc.mp hb).2]
      have hKadd : (b + 1) * K = b * K + K := by ring
      omega
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Function.onFun, disjoint_left]
    intro z hz1 hz2
    have h1 := hb b₁ (mem_coe.mp hb₁) z hz1
    have h2 := hb b₂ (mem_coe.mp hb₂) z hz2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := Nat.mul_le_mul_right K (show b₁ + 1 ≤ b₂ by omega)
      omega
    · have := Nat.mul_le_mul_right K (show b₂ + 1 ≤ b₁ by omega)
      omega

private def triGadget (L r : ℕ) : Finset ℕ :=
  ({0, 1} : Finset ℕ) ∪ Icc (r + 1) L

private lemma mem_nsmul_triGadget_bound {L r : ℕ} :
    ∀ {h x : ℕ}, x ∈ h • triGadget L r → x ≤ h ∨ r + 1 ≤ x
  | 0, _, hx => by simp only [zero_nsmul, mem_zero] at hx; omega
  | h + 1, _, hx => by
    rw [succ_nsmul, mem_add] at hx
    rcases hx with ⟨y, hy, a, ha, rfl⟩
    have hy_bd := mem_nsmul_triGadget_bound hy
    simp only [triGadget, mem_union, mem_insert, mem_singleton, mem_Icc] at ha
    omega

private lemma nsmul_triGadget_inter_Icc_eq {L r h : ℕ} (hh : 1 ≤ h) :
    (h • triGadget L r) ∩ Icc 0 L = Icc 0 (min h L) ∪ Icc (r + 1) L := by
  ext x
  simp only [mem_inter, mem_union, mem_Icc]
  refine ⟨fun ⟨hx, _, hxL⟩ ↦ (mem_nsmul_triGadget_bound hx).imp
    (fun h1 ↦ ⟨Nat.zero_le _, le_min h1 hxL⟩) (fun h2 ↦ ⟨h2, hxL⟩), ?_⟩
  rintro (⟨_, hxm⟩ | ⟨hxr, hxL⟩)
  · exact ⟨(nsmul_subset_nsmul subset_union_left (by simp) le_rfl)
      (mem_nsmul_zero_one (hxm.trans (min_le_left _ _))),
      Nat.zero_le _, hxm.trans (min_le_right _ _)⟩
  · exact ⟨mem_nsmul_of_zero_mem (by simp)
      (mem_union_right _ (mem_Icc.mpr ⟨hxr, hxL⟩)) hh, Nat.zero_le _, hxL⟩

private lemma card_nsmul_triGadget_inter_Icc {L r h : ℕ} (hr : r ≤ L) (hh : 1 ≤ h) :
    #((h • triGadget L r) ∩ Icc 0 L) = L + 1 - (r - h) := by
  rw [nsmul_triGadget_inter_Icc_eq hh]
  by_cases hhr : h ≤ r
  · rw [min_eq_left (hhr.trans hr), card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [mem_Icc] at h1 h2; omega), Nat.card_Icc, Nat.card_Icc]
    omega
  · rw [show Icc 0 (min h L) ∪ Icc (r + 1) L = Icc 0 L by
      ext x; simp only [mem_union, mem_Icc]; omega, Nat.card_Icc]
    omega

private lemma nsmul_unshifted_block {L N : ℕ} {P : Finset ℕ} (h0 : 0 ∈ P) (hP : P ⊆ Icc 0 L)
    (hN : 2 * L + 2 ≤ N) :
    ∀ {b : ℕ}, 1 ≤ b → b • (P ∪ Icc (L + 1) N) = ((b • P) ∩ Icc 0 L) ∪ Icc (L + 1) (b * N)
  | 0, hb => by omega
  | 1, _ => by simp only [one_nsmul, one_mul, inter_eq_left.mpr hP]
  | b + 2, _ => by
    set m := b + 1
    rw [show b + 2 = m + 1 from rfl, succ_nsmul,
      nsmul_unshifted_block h0 hP hN (b := m) (by omega)]
    have hmN := Nat.le_mul_of_pos_left N (show 1 ≤ m by omega)
    have hmul : (m + 1) * N = m * N + N := by ring
    ext x
    simp only [mem_add, mem_union, mem_inter, mem_Icc]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      have hzN : z ≤ N := hz.elim (fun h ↦ (mem_Icc.mp (hP h)).2.trans (by omega)) (·.2)
      have hyN : y ≤ m * N := hy.elim (fun h ↦ h.2.2.trans (by omega)) (·.2)
      by_cases hhi : L + 1 ≤ y + z
      · exact Or.inr ⟨hhi, by omega⟩
      · have hmem : y + z ∈ (m + 1) • P := by
          rw [succ_nsmul]
          exact add_mem_add (hy.elim (·.1) (by omega)) (hz.elim id (by omega))
        exact Or.inl ⟨hmem, Nat.zero_le _, by omega⟩
    · rintro (⟨hu, _, huL⟩ | ⟨hlo, hhi⟩)
      · rw [succ_nsmul, mem_add] at hu
        rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        exact ⟨u₁, Or.inl ⟨hu₁, Nat.zero_le _, by omega⟩, u₂, Or.inl hu₂, rfl⟩
      · by_cases hlow : x ≤ N
        · exact ⟨0, Or.inl ⟨by simpa using mul_mem_nsmul_nat h0 m, le_rfl, Nat.zero_le _⟩,
            x, Or.inr ⟨hlo, hlow⟩, zero_add x⟩
        · have hx : x ∈ Icc (L + 1) (m * N) + Icc (L + 1) N := by
            rw [Icc_add_Icc_nat (by omega) (by omega), mem_Icc]
            omega
          rcases mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
          exact ⟨y, Or.inr (mem_Icc.mp hy), z, Or.inr (mem_Icc.mp hz), rfl⟩

private lemma append_gadget_step {n H L M : ℕ} (hH : 1 ≤ H) (hL : 1 ≤ L)
    (A : Fin n → Finset ℕ) (hIcc : ∀ i, Icc 0 L ⊆ A i) (hM : ∀ i, M ∈ A i)
    (hsub : ∀ i, A i ⊆ Icc 0 M) (P : Fin n → Finset ℕ)
    (hP0 : ∀ i, 0 ∈ P i) (hPsub : ∀ i, P i ⊆ Icc 0 L) :
    ∃ (A' : Fin n → Finset ℕ) (M' : ℕ) (C_step : Fin H → ℕ),
      (∀ i, Icc 0 L ⊆ A' i) ∧ (∀ i, M' ∈ A' i) ∧ (∀ i, A' i ⊆ Icc 0 M') ∧
      (∀ h : Fin H, ∀ i : Fin n,
        #((h.1 + 1) • A' i) = #((h.1 + 1) • A i) + C_step h + #(((h.1 + 1) • P i) ∩ Icc 0 L)) ∧
      (∀ h : ℕ, H < h → ∀ i j : Fin n, h • A i = h • A j →
        (h • P i) ∩ Icc 0 L = Icc 0 L → (h • P j) ∩ Icc 0 L = Icc 0 L → h • A' i = h • A' j) := by
  -- Step 1: Set block size `N` and shift `K`, and bound elements of `J i`.
  let N : ℕ := M + 2 * L + 2
  let K : ℕ := H * N + 1
  let J : Fin n → Finset ℕ := fun i ↦ P i ∪ Icc (L + 1) N
  let A' : Fin n → Finset ℕ := fun i ↦ A i ∪ (J i).image (K + ·)
  have h0A : ∀ i, 0 ∈ A i := fun i ↦ hIcc i (mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hJ_bds : ∀ i, ∀ u ∈ J i, u ≤ N := fun i u hu ↦ (mem_union.mp hu).elim
    (fun h ↦ (mem_Icc.mp (hPsub i h)).2.trans (by omega)) (fun h ↦ (mem_Icc.mp h).2)
  -- Step 2: Identify every intermediate mixed block `(h - b) • A i + b • J i` as a full interval.
  have hmid : ∀ (i : Fin n) {h b : ℕ}, 1 ≤ b → b < h →
      (h - b) • A i + b • J i = Icc 0 (b * N + (h - b) * M) := fun i h b hb1 hbh ↦ by
    have hbl := nsmul_unshifted_block (N := N) (hP0 i) (hPsub i) (by omega) hb1
    have hlen : L + 1 + M ≤ b * N := (by omega : L + 1 + M ≤ N).trans (Nat.le_mul_of_pos_left N hb1)
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases mem_add.mp hx with ⟨u, hu, v, hv, rfl⟩
      have hu_le := nsmul_le_mul (fun a ha ↦ (mem_Icc.mp (hsub i ha)).2) hu
      have hv_le := nsmul_le_mul (hJ_bds i) hv
      exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    · have hx2 := (mem_Icc.mp hx).2
      by_cases hlow : x ≤ L
      · exact mem_add.mpr ⟨x, mem_nsmul_of_zero_mem (h0A i)
          (hIcc i (mem_Icc.mpr ⟨Nat.zero_le _, hlow⟩)) (by omega), 0,
          hbl ▸ mem_union_left _ (mem_inter.mpr ⟨by simpa using mul_mem_nsmul_nat (hP0 i) b,
            mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩⟩), add_zero x⟩
      · have hxmem : x ∈ (h - b) • A i + Icc (L + 1) (b * N) := by
          rw [nsmul_add_Icc_eq (h0A i) (hM i) (hsub i) hlen (h - b), mem_Icc]
          exact ⟨by omega, hx2⟩
        rcases mem_add.mp hxmem with ⟨u, hu, v, hv, rfl⟩
        exact mem_add.mpr ⟨u, hu, v, hbl ▸ mem_union_right _ hv, rfl⟩
  -- Step 3: Verify invariants, finite-horizon cardinalities, and post-horizon stabilization.
  refine ⟨A', K + N, fun h ↦
      (∑ b ∈ Icc 1 h.1, (b * N + (h.1 + 1 - b) * M + 1)) + ((h.1 + 1) * N - L),
    fun i ↦ (hIcc i).trans subset_union_left,
    fun i ↦ mem_union_right _ (mem_image.mpr ⟨N, mem_union_right _ (mem_Icc.mpr ⟨by omega, le_rfl⟩),
      rfl⟩),
    fun i z hz ↦ (mem_union.mp hz).elim
      (fun h1 ↦ mem_Icc.mpr ⟨Nat.zero_le _, (mem_Icc.mp (hsub i h1)).2.trans (by omega)⟩)
      (fun h2 ↦ by
        rcases mem_image.mp h2 with ⟨u, hu, rfl⟩
        have := hJ_bds i u hu
        exact mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
    fun h i ↦ ?_, fun h hh i j hAeq hPi hPj ↦ ?_⟩
  · set m := h.1 + 1
    have hm1 : 1 ≤ m := Nat.succ_pos h.1
    rw [card_nsmul_union_shift (fun a ha ↦ (mem_Icc.mp (hsub i ha)).2) (hJ_bds i) (by omega)
        (by omega) (Nat.succ_le_of_lt h.2),
      show Icc 0 m = insert 0 (insert m (Icc 1 h.1)) by
        ext b; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp [m]), sum_insert (by simp [m]),
      show #((m - 0) • A i + 0 • J i) = #(m • A i) by simp,
      show #((m - m) • A i + m • J i) = #((m • P i) ∩ Icc 0 L) + (m * N - L) by
        simp only [Nat.sub_self, zero_nsmul, zero_add]
        rw [nsmul_unshifted_block (N := N) (hP0 i) (hPsub i) (by omega) hm1,
          card_union_of_disjoint (disjoint_left.mpr fun z hz1 hz2 ↦ by
            have := (mem_Icc.mp (mem_inter.mp hz1).2).2
            have := (mem_Icc.mp hz2).1
            omega),
          Nat.card_Icc]
        have := Nat.le_mul_of_pos_left N hm1
        omega,
      sum_congr rfl fun b hb ↦ show #((m - b) • A i + b • J i) = b * N + (m - b) * M + 1 by
        rw [hmid i (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega), Nat.card_Icc]
        omega]
    dsimp only [m]
    omega
  · rw [nsmul_union_eq_biUnion, nsmul_union_eq_biUnion]
    refine biUnion_congr rfl fun b hb ↦ ?_
    have hbh := (mem_Icc.mp hb).2
    by_cases hb0 : b = 0
    · subst hb0; simp [hAeq]
    · by_cases hbm : b = h
      · subst hbm
        simp only [Nat.sub_self, zero_nsmul, zero_add, nsmul_image_add_left]
        rw [nsmul_unshifted_block (N := N) (hP0 i) (hPsub i) (by omega) (by omega),
          nsmul_unshifted_block (N := N) (hP0 j) (hPsub j) (by omega) (by omega), hPi, hPj]
      · simp only [nsmul_image_add_left, add_image_add_left]
        rw [hmid i (by omega) (by omega), hmid j (by omega) (by omega)]

private theorem exists_finset_nat_horizon_control {n H : ℕ} (hH : 1 ≤ H)
    (w : Fin n → Fin H → ℕ) :
    ∃ (A : Fin n → Finset ℕ) (C_fin : Fin H → ℕ) (M_A : ℕ),
      (∀ i, Icc 0 (H + 1) ⊆ A i) ∧ (∀ i, M_A ∈ A i) ∧ (∀ i, A i ⊆ Icc 0 M_A) ∧
      (∀ h : Fin H, ∀ i : Fin n, #((h.1 + 1) • A i) = C_fin h + w i h) ∧
      (∀ h : ℕ, H < h → ∀ i j : Fin n, h • A i = h • A j) := by
  classical
  -- Step 1: Set `L = H + 1` and record basic `triGadget` invariants for induction on weight sum.
  set L := H + 1
  have hL : 1 ≤ L := by omega
  have htri0 : ∀ r, 0 ∈ triGadget L r := fun r ↦ by simp [triGadget]
  have htriS : ∀ r, triGadget L r ⊆ Icc 0 L := fun r x hx ↦ by
    simp only [triGadget, mem_union, mem_insert, mem_singleton, mem_Icc] at hx ⊢
    omega
  have htrifull : ∀ {h r}, H < h → (h • triGadget L r) ∩ Icc 0 L = Icc 0 L := fun {h r} hh ↦ by
    rw [nsmul_triGadget_inter_Icc_eq (by omega), min_eq_right (by omega)]
    ext x
    simp only [mem_union, mem_Icc]
    omega
  -- Step 2: Induct on the total weight `s = ∑ p, w p.1 p.2`.
  generalize hs : (∑ p : Fin n × Fin H, w p.1 p.2) = s
  induction s generalizing w with
  | zero =>
    have hw0 : ∀ i r, w i r = 0 := fun i r ↦ Nat.eq_zero_of_le_zero
      ((single_le_sum (f := fun p : Fin n × Fin H ↦ w p.1 p.2) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ (i, r))).trans hs.le)
    refine ⟨fun _ ↦ Icc 0 L, fun h ↦ (h.1 + 1) * L + 1, L, fun _ ↦ Subset.rfl,
      fun _ ↦ mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, fun _ ↦ Subset.rfl, fun h i ↦ ?_,
      fun _ _ _ _ ↦ rfl⟩
    rw [nsmul_Icc_nat_eq (Nat.zero_le L), Nat.card_Icc, hw0 i h, mul_zero]
    dsimp only
    omega
  | succ s ih =>
    -- Step 3: Decrement one positive weight `(i₀, r₀)` and apply `append_gadget_step` twice.
    have hex : ∃ p₀ : Fin n × Fin H, 0 < w p₀.1 p₀.2 := by
      by_contra hnone
      push Not at hnone
      have := sum_eq_zero fun p (_ : p ∈ univ) ↦ Nat.eq_zero_of_le_zero (hnone p)
      omega
    rcases hex with ⟨⟨i₀, r₀⟩, hpos⟩
    dsimp only at hpos
    let w' : Fin n → Fin H → ℕ := fun i r ↦ if (i, r) = (i₀, r₀) then w i r - 1 else w i r
    have hsum' : (∑ p : Fin n × Fin H, w' p.1 p.2) = s := by
      have h1 : ∑ p ∈ univ.erase (i₀, r₀), w' p.1 p.2 = ∑ p ∈ univ.erase (i₀, r₀), w p.1 p.2 :=
        sum_congr rfl fun ⟨i, r⟩ hp ↦ by
          dsimp only [w']
          split_ifs with h
          · exact absurd h (mem_erase.mp hp).1
          · rfl
      have h2 := add_sum_erase univ (fun p : Fin n × Fin H ↦ w' p.1 p.2) (mem_univ (i₀, r₀))
      have h3 := add_sum_erase univ (fun p : Fin n × Fin H ↦ w p.1 p.2) (mem_univ (i₀, r₀))
      have h4 : w' i₀ r₀ = w i₀ r₀ - 1 := by simp [w']
      dsimp only at h2 h3
      omega
    obtain ⟨A, C_fin, M_A, hIcc, hMA, hsub, hfin, hgt⟩ := ih w' hsum'
    obtain ⟨A₁, M₁, C₁, hIcc₁, hM₁, hsub₁, hfin₁, hgt₁⟩ := append_gadget_step hH hL A hIcc hMA hsub
      (fun i ↦ triGadget L (if i = i₀ then r₀.1 + 1 else r₀.1)) (fun _ ↦ htri0 _) (fun _ ↦ htriS _)
    obtain ⟨A₂, M₂, C₂, hIcc₂, hM₂, hsub₂, hfin₂, hgt₂⟩ := append_gadget_step hH hL A₁ hIcc₁ hM₁
      hsub₁ (fun i ↦ triGadget L (if i = i₀ then r₀.1 + 1 else r₀.1 + 2))
      (fun _ ↦ htri0 _) (fun _ ↦ htriS _)
    refine ⟨A₂, fun h ↦ C_fin h + C₁ h + C₂ h + #(((h.1 + 1) • triGadget L r₀.1) ∩ Icc 0 L) +
        #(((h.1 + 1) • triGadget L (r₀.1 + 2)) ∩ Icc 0 L),
      M₂, hIcc₂, hM₂, hsub₂, fun h i ↦ ?_, fun h hh i j ↦
      hgt₂ h hh i j (hgt₁ h hh i j (hgt h hh i j) (htrifull hh) (htrifull hh))
        (htrifull hh) (htrifull hh)⟩
    rw [hfin₂ h i, hfin₁ h i, hfin h i]
    have hsd : #(((h.1 + 1) • triGadget L (r₀.1 + 1)) ∩ Icc 0 L) +
        #(((h.1 + 1) • triGadget L (r₀.1 + 1)) ∩ Icc 0 L) =
        #(((h.1 + 1) • triGadget L r₀.1) ∩ Icc 0 L) +
        #(((h.1 + 1) • triGadget L (r₀.1 + 2)) ∩ Icc 0 L) + if h = r₀ then 1 else 0 := by
      have hr2 := r₀.2
      rw [card_nsmul_triGadget_inter_Icc (by omega) (Nat.succ_pos _),
        card_nsmul_triGadget_inter_Icc (by omega) (Nat.succ_pos _),
        card_nsmul_triGadget_inter_Icc (by omega) (Nat.succ_pos _)]
      by_cases hr : h = r₀
      · subst hr; simp; omega
      · have : h.1 ≠ r₀.1 := fun e ↦ hr (Fin.ext e)
        simp [hr]
        omega
    simp only [w', Prod.mk.injEq]
    by_cases hi : i = i₀
    · subst hi
      by_cases hr : h = r₀
      · subst hr; simp only [↓reduceIte, and_self] at hsd ⊢; omega
      · simp only [↓reduceIte, hr, and_false] at hsd ⊢; omega
    · simp [hi]; omega

private lemma card_nsmul_image_intCast (A : Finset ℕ) (h : ℕ) :
    #(h • A.image (Nat.cast : ℕ → ℤ)) = #(h • A) := by
  have heq : h • A.image (Nat.cast : ℕ → ℤ) = (h • A).image (Nat.cast : ℕ → ℤ) := by
    induction h with
    | zero => ext z; simp
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul, ih]
      ext z
      simp only [mem_add, mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, Nat.cast_add a b⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨(a : ℤ), ⟨a, ha, rfl⟩, (b : ℤ), ⟨b, hb, rfl⟩, (Nat.cast_add a b).symm⟩
  rw [heq, card_image_of_injective _ Nat.cast_injective]

/-- **Fox–Kravitz–Zhang exact difference theorem (`n + 1` sets)**: for any `n, H : ℕ` and any
integer difference table `t : Fin H → Fin n → ℤ`, there exist nonempty finite subsets
`B : Fin (n + 1) → Finset ℤ` such that
`(#((h.1 + 1) • B i.castSucc) : ℤ) - (#((h.1 + 1) • B i.succ) : ℤ) = t h i` for all `h, i`. -/
theorem fox_kravitz_zhang_n {n H : ℕ} (t : Fin H → Fin n → ℤ) :
    ∃ B : Fin (n + 1) → Finset ℤ, (∀ i, (B i).Nonempty) ∧
      ∀ h : Fin H, ∀ i : Fin n,
        (#((h.1 + 1) • B i.castSucc) : ℤ) - (#((h.1 + 1) • B i.succ) : ℤ) = t h i := by
  by_cases hH : H = 0
  · subst hH
    exact ⟨fun _ ↦ {0}, fun _ ↦ singleton_nonempty 0, fun h ↦ Fin.elim0 h⟩
  · -- Step 1: Convert prescribed differences `t` into nonnegative weights `w` via shifted cumsums.
    let s : Fin H → Fin (n + 1) → ℤ := fun h j ↦
      - ∑ k ∈ univ.filter (fun k : Fin n ↦ k.1 < j.1), t h k
    have hs_diff : ∀ h : Fin H, ∀ i : Fin n, s h i.castSucc - s h i.succ = t h i := fun h i ↦ by
      have hf : univ.filter (fun k : Fin n ↦ k.1 < i.succ.1) =
          insert i (univ.filter (fun k : Fin n ↦ k.1 < i.castSucc.1)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_succ,
          Fin.val_castSucc, Fin.ext_iff]
        omega
      dsimp only [s]
      rw [hf, sum_insert (by simp)]
      ring
    let m : Fin H → ℕ := fun h ↦ univ.sup fun j : Fin (n + 1) ↦ (- s h j).toNat
    let w : Fin (n + 1) → Fin H → ℕ := fun j h ↦ (s h j + (m h : ℤ)).toNat
    have hw_cast : ∀ j h, (w j h : ℤ) = s h j + (m h : ℤ) := fun j h ↦ Int.toNat_of_nonneg (by
      have : (- s h j).toNat ≤ m h :=
        le_sup (f := fun x : Fin (n + 1) ↦ (- s h x).toNat) (mem_univ j)
      omega)
    -- Step 2: Realize `w` on `ℕ` using `exists_finset_nat_horizon_control` and embed into `ℤ`.
    obtain ⟨A, C_fin, _, hIcc, _, _, hfin, _⟩ :=
      exists_finset_nat_horizon_control (Nat.pos_of_ne_zero hH) w
    refine ⟨fun i ↦ (A i).image (Nat.cast : ℕ → ℤ),
      fun i ↦ ⟨0, mem_image.mpr ⟨0, hIcc i (mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), rfl⟩⟩,
      fun h i ↦ ?_⟩
    rw [card_nsmul_image_intCast, card_nsmul_image_intCast, hfin h i.castSucc, hfin h i.succ]
    push_cast
    rw [hw_cast i.castSucc h, hw_cast i.succ h]
    linarith [hs_diff h i]

/-- **Fox–Kravitz–Zhang exact difference theorem (`2` sets)**: for any `H : ℕ` and any integer
sequence `t : Fin H → ℤ`, there exist nonempty finite subsets `A, B : Finset ℤ` such that
`(#((h.1 + 1) • A) : ℤ) - (#((h.1 + 1) • B) : ℤ) = t h` for all `h : Fin H`. -/
theorem fox_kravitz_zhang {H : ℕ} (t : Fin H → ℤ) :
    ∃ A B : Finset ℤ, A.Nonempty ∧ B.Nonempty ∧
      ∀ h : Fin H, (#((h.1 + 1) • A) : ℤ) - (#((h.1 + 1) • B) : ℤ) = t h := by
  obtain ⟨B, hne, hdiff⟩ := fox_kravitz_zhang_n (n := 1) (fun h (_ : Fin 1) ↦ t h)
  exact ⟨B 0, B 1, hne 0, hne 1, fun h ↦ hdiff h 0⟩

/-- **Kravitz all-horizon sumset size race theorem**: for any `n, H : ℕ`, any finite sequence of
relative order types `τ : Fin H → Fin n → α`, and any asymptotic order type `τ_inf : Fin n → β`
in linear orders, there exist nonempty finite subsets `A : Fin n → Finset ℤ` such that
`PaperLib.Fin.HasSameOrderType (fun i ↦ #((h.1 + 1) • A i)) (τ h)` for every `h : Fin H` and
`PaperLib.Fin.HasSameOrderType (fun i ↦ #(h • A i)) τ_inf` for every `h > H`. -/
theorem kravitz_sumset_race {α β : Type*} [LinearOrder α] [LinearOrder β]
    {n H : ℕ} (τ : Fin H → Fin n → α) (τ_inf : Fin n → β) :
    ∃ A : Fin n → Finset ℤ, (∀ i, (A i).Nonempty) ∧
      (∀ h : Fin H, PaperLib.Fin.HasSameOrderType (fun i ↦ #((h.1 + 1) • A i)) (τ h)) ∧
      (∀ h : ℕ, H < h → PaperLib.Fin.HasSameOrderType (fun i ↦ #(h • A i)) τ_inf) := by
  -- Step 1: Normalize `τ_inf` to positive integer ranks `r i ≤ n` and handle `H = 0` directly.
  let r : Fin n → ℕ := PaperLib.Fin.orderTypeRank τ_inf
  have hr_le : ∀ i, r i ≤ n := PaperLib.Fin.orderTypeRank_le τ_inf
  have hr_ord : PaperLib.Fin.HasSameOrderType r τ_inf :=
    PaperLib.Fin.hasSameOrderType_orderTypeRank τ_inf
  by_cases hH : H = 0
  · subst hH
    refine ⟨fun i ↦ (Icc 0 (r i)).image (Nat.cast : ℕ → ℤ),
      fun i ↦ ⟨0, mem_image.mpr ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, rfl⟩⟩,
      fun h ↦ Fin.elim0 h, fun h hh i j ↦ ?_⟩
    dsimp only
    rw [card_nsmul_image_intCast, card_nsmul_image_intCast,
      nsmul_Icc_nat_eq (Nat.zero_le _), nsmul_Icc_nat_eq (Nat.zero_le _),
      Nat.card_Icc, Nat.card_Icc, mul_zero]
    exact (by
      simp only [Nat.sub_zero, Nat.add_le_add_iff_right]
      exact mul_le_mul_iff_right₀ hh :
        h * r i + 1 - 0 ≤ h * r j + 1 - 0 ↔ r i ≤ r j).trans (hr_ord i j)
  · -- Step 2: For `H ≥ 1`, realize compensating finite-horizon weights `w` via `S i`,
    -- then adjoin shifted intervals `J i = Icc 0 (M_S + r i)` at separation `K`.
    let tri : ℕ → ℕ := fun m ↦ ∑ b ∈ Icc 1 m, b
    let w : Fin n → Fin H → ℕ := fun i h ↦
      (n - r i) * tri (h.1 + 1) + PaperLib.Fin.orderTypeRank (τ h) i
    obtain ⟨S, C_fin, M_S, hIcc, hMS, hsub, hfin, hgt⟩ :=
      exists_finset_nat_horizon_control (Nat.pos_of_ne_zero hH) w
    have h0 : ∀ i, 0 ∈ S i := fun i ↦ hIcc i (mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
    let K : ℕ := H * (M_S + n) + 1
    let J : Fin n → Finset ℕ := fun i ↦ Icc 0 (M_S + r i)
    let A_nat : Fin n → Finset ℕ := fun i ↦ S i ∪ (J i).image (K + ·)
    have hblk : ∀ (i : Fin n) {h b : ℕ}, 1 ≤ b → b ≤ h →
        (h - b) • S i + b • J i = Icc 0 (h * M_S + b * r i) := fun i h b hb1 hbh ↦ by
      have hlen : 0 + M_S ≤ b * (M_S + r i) := by
        have := Nat.le_mul_of_pos_left M_S hb1
        rw [mul_add]
        omega
      rw [nsmul_Icc_nat_eq (Nat.zero_le _) b, mul_zero,
        nsmul_add_Icc_eq (h0 i) (hMS i) (hsub i) hlen (h - b)]
      congr 1
      zify [hbh]
      ring
    refine ⟨fun i ↦ (A_nat i).image (Nat.cast : ℕ → ℤ),
      fun i ↦ ⟨0, mem_image.mpr ⟨0, mem_union_left _ (h0 i), rfl⟩⟩, fun h i j ↦ ?_,
      fun h hh i j ↦ ?_⟩
    · -- Step 3: Finite-horizon exact order-type verification for `1 ≤ h.1 + 1 ≤ H`.
      dsimp only
      set m := h.1 + 1
      have hcard : ∀ k : Fin n, #(m • A_nat k) =
          C_fin h + m * (m * M_S + 1) + n * tri m +
            PaperLib.Fin.orderTypeRank (τ h) k := fun k ↦ by
        rw [card_nsmul_union_shift (fun a ha ↦ (mem_Icc.mp (hsub k ha)).2)
            (fun a ha ↦ (mem_Icc.mp ha).2.trans (by have := hr_le k; omega))
            (Nat.le_add_right M_S n) (by omega) (Nat.succ_le_of_lt h.2),
          show Icc 0 m = insert 0 (Icc 1 m) by ext b; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp), Nat.sub_zero, zero_nsmul, add_zero, hfin h k,
          sum_congr rfl fun b hb ↦ show #((m - b) • S k + b • J k) = (m * M_S + 1) + r k * b by
            rw [hblk k (mem_Icc.mp hb).1 (mem_Icc.mp hb).2, Nat.card_Icc]
            have := mul_comm b (r k)
            omega,
          sum_add_distrib, sum_const, Nat.card_Icc, smul_eq_mul, ← mul_sum,
          show m + 1 - 1 = m by omega]
        have htri_sum : (n - r k) * tri m + r k * tri m = n * tri m := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (hr_le k)]
        change C_fin h + ((n - r k) * tri m + PaperLib.Fin.orderTypeRank (τ h) k) +
          (m * (m * M_S + 1) + r k * tri m) = _
        omega
      rw [card_nsmul_image_intCast, card_nsmul_image_intCast, hcard i, hcard j]
      exact (by
        omega : C_fin h + m * (m * M_S + 1) + n * tri m + PaperLib.Fin.orderTypeRank (τ h) i ≤
          C_fin h + m * (m * M_S + 1) + n * tri m + PaperLib.Fin.orderTypeRank (τ h) j ↔
          PaperLib.Fin.orderTypeRank (τ h) i ≤ PaperLib.Fin.orderTypeRank (τ h) j).trans
        (PaperLib.Fin.hasSameOrderType_orderTypeRank (τ h) i j)
    · -- Step 4: Post-horizon (`h > H`) inclusion monotonicity and strict maximum separation.
      dsimp only
      rw [card_nsmul_image_intCast, card_nsmul_image_intCast]
      have hsub_le : ∀ a b : Fin n, r a ≤ r b → h • A_nat a ⊆ h • A_nat b := fun a b hab ↦ by
        rw [nsmul_union_eq_biUnion, nsmul_union_eq_biUnion]
        refine biUnion_mono fun c hc ↦ ?_
        by_cases hc0 : c = 0
        · subst hc0; simp [hgt h hh a b]
        · rw [nsmul_image_add_left, add_image_add_left, nsmul_image_add_left, add_image_add_left,
            hblk a (by omega) (mem_Icc.mp hc).2, hblk b (by omega) (mem_Icc.mp hc).2]
          exact image_subset_image
            (Icc_subset_Icc_right (by have := Nat.mul_le_mul_left c hab; omega))
      refine (show #(h • A_nat i) ≤ #(h • A_nat j) ↔ r i ≤ r j from
        ⟨fun hij ↦ by
          by_contra hlt
          have hji : r j < r i := lt_of_not_ge hlt
          have hss : h • A_nat j ⊂ h • A_nat i := _root_.Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub_le j i hji.le, fun heq ↦ by
              have hmem : h * (K + (M_S + r i)) ∈ h • A_nat i :=
                mul_mem_nsmul_nat (mem_union_right _ (mem_image.mpr
                  ⟨M_S + r i, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩, rfl⟩)) h
              have hle := nsmul_le_mul (hi := K + (M_S + r j)) (fun a ha ↦ (mem_union.mp ha).elim
                (fun hS ↦ (mem_Icc.mp (hsub j hS)).2.trans (by omega))
                (fun hI ↦ by
                  rcases mem_image.mp hI with ⟨u, hu, rfl⟩
                  have := (mem_Icc.mp hu).2
                  omega)) (heq ▸ hmem)
              have hlt_mul := Nat.mul_lt_mul_of_pos_left
                (by omega : K + (M_S + r j) < K + (M_S + r i)) (by omega : 0 < h)
              omega⟩
          exact absurd (card_lt_card hss) (not_lt.mpr hij),
        fun hij ↦ card_le_card (hsub_le i j hij)⟩).trans (hr_ord i j)

end PaperLib.Finset

/-! ### Section 3: Haar-measure sumset races in non-torsion LCA groups -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

private lemma zsmul_injective_of_addOrderOf_eq_zero {G : Type*} [AddCommGroup G]
    {g : G} (hg : addOrderOf g = 0) : Function.Injective (fun k : ℤ ↦ k • g) := by
  intro k₁ k₂ hEq
  dsimp only at hEq
  by_contra hne
  have hsub : (k₁ - k₂) • g = 0 := by rw [sub_zsmul, hEq]; abel
  have hnat : (k₁ - k₂).natAbs • g = 0 := by
    rcases Int.natAbs_eq (k₁ - k₂) with h | h
    · simpa [← natCast_zsmul, ← h] using hsub
    · have hneg : -(((k₁ - k₂).natAbs : ℤ) • g) = 0 := by rw [← neg_zsmul, ← h]; exact hsub
      simpa [← natCast_zsmul] using neg_eq_zero.mp hneg
  exact (addOrderOf_eq_zero_iff'.mp hg _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))) hnat

private lemma exists_open_nhds_zero_sumsetNsmul_subset {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] :
    ∀ (m : ℕ) {W : Set G}, W ∈ 𝓝 (0 : G) →
      ∃ U : Set G, IsOpen U ∧ (0 : G) ∈ U ∧ Set.sumsetNsmul m U ⊆ W
  | 0, _, hW => ⟨Set.univ, isOpen_univ, trivial, by simp [mem_of_mem_nhds hW]⟩
  | m + 1, W, hW => by
    have hpre : (fun p : G × G ↦ p.1 + p.2) ⁻¹' W ∈ 𝓝 ((0 : G), (0 : G)) := by
      simpa using continuous_add.continuousAt.preimage_mem_nhds (by simpa using hW)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨T₁, hT₁, T₂, hT₂, hsub⟩
    obtain ⟨U₁, hU₁o, hU₁0, hU₁s⟩ := exists_open_nhds_zero_sumsetNsmul_subset m hT₁
    obtain ⟨V₂, hV₂s, hV₂o, hV₂0⟩ := mem_nhds_iff.mp hT₂
    refine ⟨U₁ ∩ V₂, hU₁o.inter hV₂o, ⟨hU₁0, hV₂0⟩, fun z hz ↦ ?_⟩
    rw [Set.sumsetNsmul_succ] at hz
    rcases Set.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    exact hsub (Set.mk_mem_prod
      (hU₁s (Set.sumsetNsmul_mono m Set.inter_subset_left hx)) (hV₂s hy.2))

private lemma neg_mem_sumsetNsmul {G : Type*} [AddCommGroup G] {U : Set G}
    (hsym : ∀ x ∈ U, -x ∈ U) : ∀ {h : ℕ} {x : G}, x ∈ Set.sumsetNsmul h U →
      -x ∈ Set.sumsetNsmul h U
  | 0, _, hx => by simp only [Set.sumsetNsmul_zero, Set.mem_singleton_iff] at hx ⊢; simp [hx]
  | h + 1, _, hx => by
    rw [Set.sumsetNsmul_succ, Set.mem_add] at hx ⊢
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨-y, neg_mem_sumsetNsmul hsym hy, -z, hsym z hz, (neg_add y z).symm⟩

private lemma isCompact_sumsetNsmul {G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] {K : Set G} (hK : IsCompact K) : ∀ h : ℕ, IsCompact (Set.sumsetNsmul h K)
  | 0 => by simp
  | h + 1 => by
    rw [Set.sumsetNsmul_succ]
    exact (isCompact_sumsetNsmul hK h).add hK

private lemma sumsetNsmul_biUnion_vadd {G : Type*} [AddCommGroup G] (g : G) (S : Finset ℤ)
    (U : Set G) : ∀ h : ℕ,
      Set.sumsetNsmul h (⋃ b ∈ S, b • g +ᵥ U) = ⋃ c ∈ h • S, c • g +ᵥ Set.sumsetNsmul h U
  | 0 => by simp
  | h + 1 => by
    rw [Set.sumsetNsmul_succ, sumsetNsmul_biUnion_vadd g S U h, succ_nsmul]
    ext z
    simp only [Set.mem_add, Set.mem_iUnion, Set.mem_vadd_set, _root_.Finset.mem_add, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨c, hc, x, hx, rfl⟩, _, ⟨b, hb, y, hy, rfl⟩, rfl⟩
      exact ⟨c + b, ⟨c, hc, b, hb, rfl⟩, x + y, Set.add_mem_add hx hy, by simp [add_zsmul]; abel⟩
    · rintro ⟨_, ⟨c, hc, b, hb, rfl⟩, _, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨c • g + x, ⟨c, hc, x, hx, rfl⟩, b • g + y, ⟨b, hb, y, hy, rfl⟩,
        by simp [add_zsmul]; abel⟩

/-- **Haar-measure sumset race theorem for non-torsion LCA groups**: in any locally compact
Hausdorff topological abelian group `G` containing an element of infinite additive order and
equipped with an additive Haar measure `μ`, any finite sequence of relative order types
`u : Fin H → Fin n → α` in a linear order is realized by the Haar measures
`μ (Set.sumsetNsmul (h.1 + 1) (A i))` of open, measurable, nonempty, finite-measure subsets
`A i ⊆ G`. -/
theorem lca_nonTorsion_haar_sumset_race {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    (hnt : ∃ g : G, addOrderOf g = 0) {α : Type*} [LinearOrder α]
    {n H : ℕ} (u : Fin H → Fin n → α) :
    ∃ A : Fin n → Set G,
      (∀ i, IsOpen (A i)) ∧ (∀ i, MeasurableSet (A i)) ∧
      (∀ i, (A i).Nonempty) ∧ (∀ i, μ (A i) < ⊤) ∧
      ∀ h : Fin H, PaperLib.Fin.HasSameOrderType
        (fun i ↦ μ (Set.sumsetNsmul (h.1 + 1) (A i))) (u h) := by
  classical
  -- Step 1: Realize the order types in `ℤ` via `kravitz_sumset_race` and embed via `k ↦ k • g₀`.
  obtain ⟨g₀, hg₀⟩ := hnt
  have hginj := zsmul_injective_of_addOrderOf_eq_zero hg₀
  obtain ⟨B, hBne, hBrace, _⟩ := PaperLib.Finset.kravitz_sumset_race u (fun _ : Fin n ↦ (0 : ℕ))
  let S : Finset ℤ := _root_.Finset.univ.biUnion fun i ↦
    _root_.Finset.univ.biUnion fun h : Fin H ↦ (h.1 + 1) • B i
  let F : Finset G := ((S - S).erase 0).image fun d ↦ d • g₀
  have h0F : (0 : G) ∉ (F : Set G) := by
    simp only [_root_.Finset.mem_coe, F, _root_.Finset.mem_image, _root_.Finset.mem_erase]
    rintro ⟨d, ⟨hd0, _⟩, hdg⟩
    exact hd0 (hginj (by simpa using hdg))
  -- Step 2: Isolate a symmetric, precompact, open `0`-neighborhood `U` with `(2H) U ∩ F = ∅`.
  obtain ⟨U₀, hU₀o, hU₀0, hU₀s⟩ := exists_open_nhds_zero_sumsetNsmul_subset (2 * H)
    (F.finite_toSet.isClosed.isOpen_compl.mem_nhds h0F)
  obtain ⟨K, hKcpt, hKnhds⟩ := exists_compact_mem_nhds (0 : G)
  let V : Set G := U₀ ∩ (-U₀)
  let U : Set G := V ∩ interior K
  have hUo : IsOpen U := (hU₀o.inter hU₀o.neg).inter isOpen_interior
  have hU0 : (0 : G) ∈ U := ⟨⟨hU₀0, by simpa using hU₀0⟩, mem_interior_iff_mem_nhds.mpr hKnhds⟩
  have hVsym : ∀ x ∈ V, -x ∈ V := fun x ⟨h1, h2⟩ ↦ ⟨by simpa using h2, by simpa using h1⟩
  have hUK : U ⊆ K := Set.inter_subset_right.trans interior_subset
  -- Step 3: Form the fattened open sets `A i = ⋃ b ∈ B i, b • g₀ +ᵥ U` and check regularity.
  let A : Fin n → Set G := fun i ↦ ⋃ b ∈ B i, b • g₀ +ᵥ U
  have hAo : ∀ i, IsOpen (A i) := fun i ↦ isOpen_biUnion fun b _ ↦ hUo.vadd (b • g₀)
  refine ⟨A, hAo, fun i ↦ (hAo i).measurableSet,
    fun i ↦ let ⟨b, hb⟩ := hBne i; ⟨b • g₀ + 0, Set.mem_biUnion hb ⟨0, hU0, rfl⟩⟩,
    fun i ↦ lt_of_le_of_lt (measure_mono (Set.iUnion₂_mono fun _ _ _ ⟨x, hx, hzx⟩ ↦
      ⟨x, hUK hx, hzx⟩ : A i ⊆ ⋃ b ∈ B i, b • g₀ +ᵥ K))
      ((B i).isCompact_biUnion fun b _ ↦ hKcpt.vadd (b • g₀)).measure_lt_top, fun h ↦ ?_⟩
  -- Step 4: For each `m = h.1 + 1`, verify disjointness of `m U`-translates and scale order type.
  set m := h.1 + 1
  set Um := Set.sumsetNsmul m U
  have hUmo : IsOpen Um := by
    dsimp only [Um, m]
    rw [Set.sumsetNsmul_succ]
    exact hUo.add_left
  have hUm0 : μ Um ≠ 0 :=
    hUmo.measure_ne_zero μ ⟨0, by simpa [Um] using Set.nsmul_mem_sumsetNsmul hU0 m⟩
  have hUmtop : μ Um ≠ ⊤ := (lt_of_le_of_lt (measure_mono (Set.sumsetNsmul_mono m hUK))
    (isCompact_sumsetNsmul hKcpt m).measure_lt_top).ne
  have hmeas : ∀ i : Fin n, μ (Set.sumsetNsmul m (A i)) = ((m • B i).card : ℝ≥0∞) * μ Um := by
    intro i
    rw [sumsetNsmul_biUnion_vadd g₀ (B i) U m]
    have hdisj : Set.PairwiseDisjoint (↑(m • B i) : Set ℤ) (fun c ↦ c • g₀ +ᵥ Um) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      have hdiff : (c₁ - c₂) • g₀ = y - x := by
        rw [sub_zsmul]
        simp only [vadd_eq_add] at hxy
        exact eq_sub_of_add_eq (by rw [add_assoc, add_comm (-(c₂ • g₀)), ← add_assoc, ← hxy]; abel)
      have hcS : ∀ c ∈ m • B i, c ∈ S := fun c hc ↦ _root_.Finset.mem_biUnion.mpr
        ⟨i, _root_.Finset.mem_univ _, _root_.Finset.mem_biUnion.mpr
          ⟨h, _root_.Finset.mem_univ _, hc⟩⟩
      have hmemF : (c₁ - c₂) • g₀ ∈ (F : Set G) := _root_.Finset.mem_coe.mpr
        (_root_.Finset.mem_image.mpr ⟨c₁ - c₂, _root_.Finset.mem_erase.mpr
          ⟨sub_ne_zero.mpr hne, _root_.Finset.sub_mem_sub
            (hcS c₁ (_root_.Finset.mem_coe.mp hc₁)) (hcS c₂ (_root_.Finset.mem_coe.mp hc₂))⟩, rfl⟩)
      have h1 : y - x ∈ Set.sumsetNsmul (m + m) U₀ := by
        simpa [sub_eq_add_neg] using Set.sumsetNsmul_mono (m + m) Set.inter_subset_left
          (Set.sumsetNsmul_add m m V ▸ Set.add_mem_add
            (Set.sumsetNsmul_mono m Set.inter_subset_left hy)
            (neg_mem_sumsetNsmul hVsym (Set.sumsetNsmul_mono m Set.inter_subset_left hx)))
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show m + m ≤ 2 * H by have := h.2; omega)
      have h0k : (0 : G) ∈ Set.sumsetNsmul k U₀ := by simpa using Set.nsmul_mem_sumsetNsmul hU₀0 k
      exact hU₀s (by rw [hk, Set.sumsetNsmul_add]; simpa using Set.add_mem_add h1 h0k)
        (hdiff ▸ hmemF)
    rw [measure_biUnion_finset hdisj fun c _ ↦ (hUmo.vadd (c • g₀)).measurableSet]
    have hvadd : ∀ c : ℤ, μ (c • g₀ +ᵥ Um) = μ Um := fun c ↦ by
      rw [show c • g₀ +ᵥ Um = (fun z ↦ -(c • g₀) + z) ⁻¹' Um by
        ext z
        simp only [Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
        exact ⟨fun ⟨x, hx, hzx⟩ ↦ by rw [← hzx]; simpa using hx,
          fun hz ↦ ⟨-(c • g₀) + z, hz, by abel⟩⟩, measure_preimage_add]
    simp [hvadd]
  have hscaled := ((hBrace h).comp_strictMono Nat.strictMono_cast).mul_pos_right hUm0 hUmtop
  intro i j
  simpa only [hmeas i, hmeas j, Function.comp_apply, m] using hscaled i j

example : ∃ g : ℤ, addOrderOf g = 0 :=
  ⟨1, addOrderOf_eq_zero_iff'.mpr fun n hn ↦ by simpa using hn.ne'⟩

end PaperLib.MeasureTheory
