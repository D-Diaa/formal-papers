/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.ArchimedeanBorelWeight
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.EndoscopicCharacterLift
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Dimension
import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Tableau
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Arthur Parameter Weights, Harish-Chandra Parity Shifts, Weyl Dimension, and Block Shuffles

For a definite unitary group $\mathrm{U}(n)$, irreducible algebraic representations are indexed by
dominant weights $d \in \mathrm{DominantWeight}\,n$, whose half-integral Harish-Chandra
infinitesimal character $\lambda^{\mathrm{HC}}(d)_k = d_k + \frac{n - 1}{2} - k \in \mathbb{Q}$
governs $L$-algebraic vs $C$-algebraic integrality parity (Clozel 1990; Buzzard–Gee 2014), the
Weyl dimension formula, and multi-block Adams–Johnson / Arthur endoscopic packets attached to
partitions $N = \sum_{a = 0}^{r - 1} m_a$ (Adams–Johnson 1987; Labesse 2011; Shin 2011; Mok 2015).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `hcInfChar`, `IsLAlgebraicInfChar`, `IsHalfIntegralInfChar`: Harish-Chandra infinitesimal
  character $d_k + (n - 1)/2 - k$ and $L$-algebraic / strict half-integral predicates.
- `weylDimRat`: Weyl dimension product formula in Harish-Chandra coordinates.
- `IsBlockShuffle`, `blockShuffleFinset`, `parabolicMultiBlockPermHom`, `multiBlockCosetEquiv`,
  `arthurBlockParityShift`, `blockShuffleWeight`, `adamsJohnsonSign`, `adamsJohnsonPacketSize`,
  `blockShuffleDual`: multi-block Adams–Johnson shuffles, coset bijection, Arthur parity shifts
  $\delta_a = (N - m_a)/2$, block weight extraction, packet size, and shuffle duality.

## Main results

- `strictAnti_hcInfChar`, `hcInfChar_eq_iff`, `hcInfChar_parity_dichotomy`,
  `isLAlgebraicInfChar_pm_half_toggle`, `hcInfChar_dual`, `hcInfChar_dual_multiset`,
  `isRegularCAlgebraicWeight_iff_hcInfChar`: monotonicity, parity dichotomy, $\pm 1/2$ toggling,
  and duality.
- `weylDimRat_eq_weylDimension`, `weylDimRat_pos`, `weylDimRat_shift`, `weylDimRat_dual`,
  `compactWeylCharacter_zero_eq_weylDimRat`, `weylDimRat_fin_two`, `weylDimRat_fin_three`,
  `weylDimRat_fin_four`: Weyl dimension formula, identity-angle bridge, and low-rank closed forms.
- `sign_parabolicMultiBlockPermHom`, `existsUnique_blockShuffle_mul_parabolic`,
  `card_blockShuffle_mul_prod_factorial`, `isBlockShuffle_fin2_iff_isShufflePerm`,
  `card_blockShuffle_fin2`, `arthurBlockParityShift_mem_range_intCast_iff`,
  `hcInfChar_blockShuffleWeight`, `blockShuffleWeight_injective_pair`,
  `existsUnique_dominantWeight_blockShuffle_iff_injective`,
  `blockShuffleWeight_fin2_eq_endoscopicWeight`: multi-block shuffle parameterization and recovery.
- `adamsJohnsonPacketSize_mul_prod_factorial`, `sum_blockShuffleWeight_add_cross`,
  `sum_blockShuffleWeight_add_parityShift`, `sign_blockShuffleDual`,
  `sum_adamsJohnsonSign_mul_prod_compactWeylNumerator`,
  `sum_adamsJohnsonSign_eq_zero_of_odd_cross`: conservation laws and alternating sign sums.
- `concrete_u2_standard_weight`, `concrete_u3_adjoint_weight`,
  `concrete_u4_two_one_one_adamsJohnson`, `concrete_u3_two_one_adamsJohnson`,
  `exists_even_rank_hcInfChar_not_int`, `not_untwisted_hcInfChar_match_three_to_two_one`,
  `exists_nonBlockShuffle_fails_antitone`: concrete realizations and sharpness counterexamples.

## References

- J. Adams and J. F. Johnson, *Endoscopic groups and packets of non-tempered representations*,
  Compositio Math. **64** (1987), no. 3, 271–309.
- K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, LMS Lecture Note Ser. **414**, Cambridge Univ. Press (2014), 135–187.
- L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*,
  Perspectives in Mathematics **10**, Academic Press (1990), 77–159.
- J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque **336**, SMF (2011),
  §5.1–5.3.
- C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*,
  Mem. Amer. Math. Soc. **235** (2015), no. 1108, §2.1 & §7.
- S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645–1741.

## Tags

Harish-Chandra infinitesimal character, L-algebraic, C-algebraic, Weyl dimension formula,
Adams-Johnson packet, Arthur parameter, endoscopic shuffle, definite unitary group
-/

public noncomputable section

open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ### 1. Harish-Chandra Infinitesimal Characters and Integrality Parity Dichotomy -/

section HarishChandraInfChar

/-- Half-integral Harish-Chandra infinitesimal character
$\lambda^{\mathrm{HC}}(d)_k = d_k + \frac{n - 1}{2} - k \in \mathbb{Q}$ attached to a dominant
weight $d : \mathrm{DominantWeight}\,n$ of $\mathrm{U}(n)$ (Clozel 1990, §3; Labesse 2011, §5.1;
Buzzard–Gee 2014, §3). -/
@[expose]
def hcInfChar {n : ℕ} (d : TauCeti.DominantWeight n) (k : Fin n) : ℚ :=
  (d.1 k : ℚ) + ((n : ℚ) - 1) / 2 - (k.1 : ℚ)

/-- An infinitesimal character $v : \mathrm{Fin}\,n \to \mathbb{Q}$ is **$L$-algebraic**
(integral) if every coordinate lies in $\mathbb{Z} \subset \mathbb{Q}$ (Buzzard–Gee 2014). -/
@[expose]
def IsLAlgebraicInfChar {n : ℕ} (v : Fin n → ℚ) : Prop :=
  ∀ k : Fin n, v k ∈ Set.range (Int.cast : ℤ → ℚ)

/-- An infinitesimal character $v : \mathrm{Fin}\,n \to \mathbb{Q}$ is **strictly half-integral**
($C$-algebraic non-$L$-algebraic) if every coordinate lies in $\mathbb{Z} + \frac{1}{2}$
(Buzzard–Gee 2014). -/
@[expose]
def IsHalfIntegralInfChar {n : ℕ} (v : Fin n → ℚ) : Prop :=
  ∀ k : Fin n, v k + (1 : ℚ) / 2 ∈ Set.range (Int.cast : ℤ → ℚ)

/-- Bridge between `hcInfChar` and `CompactWeylCharacter.compactWeylShift`. -/
theorem hcInfChar_eq_compactWeylShift {n : ℕ} (d : TauCeti.DominantWeight n) (k : Fin n) :
    hcInfChar d k = ((d.1 k + compactWeylShift n k : ℤ) : ℚ) - ((n : ℚ) - 1) / 2 := by
  have hsh : compactWeylShift n k = (n : ℤ) - 1 - (k.1 : ℤ) := by
    have hrev := compactWeylShift_rev n (Fin.rev k)
    rw [Fin.rev_rev] at hrev; rw [hrev, Fin.val_rev]; have := k.2; omega
  dsimp only [hcInfChar]; rw [hsh]; push_cast; ring

/-- Bridge between `hcInfChar` and `harishChandraDoubledParam` of `ArchimedeanWeightLift` /
`ArchimedeanBorelWeight`. -/
theorem two_mul_hcInfChar_eq_harishChandraDoubledParam {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) (τ : E →+* ℂ) (ha : Antitone (a τ)) (k : Fin n) :
    2 * hcInfChar ⟨a τ, ha⟩ k = (harishChandraDoubledParam a τ k : ℚ) := by
  rw [← two_mul_add_compactWeylShift_sub_eq_harishChandraDoubledParam,
    hcInfChar_eq_compactWeylShift]
  push_cast; ring

@[simp]
theorem hcInfChar_zero (n : ℕ) (k : Fin n) :
    hcInfChar (0 : TauCeti.DominantWeight n) k = ((n : ℚ) - 1) / 2 - (k.1 : ℚ) := by
  dsimp only [hcInfChar]; simp only [TauCeti.DominantWeight.zero_apply, Int.cast_zero, zero_add]

theorem hcInfChar_sub {n : ℕ} (d : TauCeti.DominantWeight n) (i j : Fin n) :
    hcInfChar d i - hcInfChar d j = (d.1 i : ℚ) - (d.1 j : ℚ) + ((j.1 : ℚ) - (i.1 : ℚ)) := by
  dsimp only [hcInfChar]; ring

theorem hcInfChar_zero_sub (n : ℕ) (i j : Fin n) :
    hcInfChar (0 : TauCeti.DominantWeight n) i - hcInfChar (0 : TauCeti.DominantWeight n) j =
      (j.1 : ℚ) - (i.1 : ℚ) := by rw [hcInfChar_sub]; simp

@[simp]
theorem hcInfChar_shift {n : ℕ} (d : TauCeti.DominantWeight n) (m : ℤ) (k : Fin n) :
    hcInfChar (d.shift m) k = hcInfChar d k + (m : ℚ) := by
  dsimp only [hcInfChar]; rw [TauCeti.DominantWeight.shift_apply]; push_cast; ring

/-- Strict monotonicity (`StrictAnti`) of `hcInfChar d` for every dominant weight `d`. -/
theorem strictAnti_hcInfChar {n : ℕ} (d : TauCeti.DominantWeight n) : StrictAnti (hcInfChar d) :=
  fun i j hij ↦ by
    have hle : (d.1 j : ℚ) ≤ (d.1 i : ℚ) := Int.cast_le.mpr (d.antitone hij.le)
    have hlt : (i.1 : ℚ) < (j.1 : ℚ) := Nat.cast_lt.mpr hij
    dsimp only [hcInfChar]; linarith

theorem hcInfChar_injective_coord {n : ℕ} (d : TauCeti.DominantWeight n) :
    Function.Injective (hcInfChar d) := (strictAnti_hcInfChar d).injective

theorem hcInfChar_sub_pos_of_lt {n : ℕ} (d : TauCeti.DominantWeight n) {i j : Fin n}
    (hij : i < j) : 0 < hcInfChar d i - hcInfChar d j := sub_pos.mpr (strictAnti_hcInfChar d hij)

/-- Two dominant weights have equal Harish-Chandra infinitesimal characters iff they are equal. -/
theorem hcInfChar_eq_iff {n : ℕ} (d₁ d₂ : TauCeti.DominantWeight n) :
    hcInfChar d₁ = hcInfChar d₂ ↔ d₁ = d₂ :=
  ⟨fun h ↦ Subtype.ext (funext fun k ↦ by
    have hk := congrFun h k; dsimp only [hcInfChar] at hk
    exact Int.cast_injective (by linarith : (d₁.1 k : ℚ) = (d₂.1 k : ℚ))), fun h ↦ h ▸ rfl⟩

theorem injective_hcInfChar (n : ℕ) : Function.Injective (hcInfChar (n := n)) :=
  fun _ _ h ↦ (hcInfChar_eq_iff _ _).mp h

/-- Exact sum conservation: $\sum_{k = 0}^{n - 1} \lambda^{\mathrm{HC}}(d)_k = \sum_k d_k$. -/
theorem sum_hcInfChar {n : ℕ} (d : TauCeti.DominantWeight n) :
    (∑ k : Fin n, hcInfChar d k) = ((∑ k : Fin n, d.1 k : ℤ) : ℚ) := by
  have hshift : (∑ k : Fin n, (((n : ℚ) - 1) / 2 - (k.1 : ℚ))) = 0 := by
    have hrev := Equiv.sum_comp Fin.revPerm (fun k : Fin n ↦ ((n : ℚ) - 1) / 2 - (k.1 : ℚ))
    have hneg : (∑ k : Fin n, (((n : ℚ) - 1) / 2 - ((Fin.revPerm k).1 : ℚ))) =
        -(∑ k : Fin n, (((n : ℚ) - 1) / 2 - (k.1 : ℚ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcast : ((Fin.revPerm k).1 : ℚ) = (n : ℚ) - 1 - (k.1 : ℚ) := by
        change ((n - (k.1 + 1) : ℕ) : ℚ) = _; rw [Nat.cast_sub k.2]; push_cast; ring
      rw [hcast]; ring
    linarith
  calc (∑ k : Fin n, hcInfChar d k)
      = (∑ k : Fin n, (d.1 k : ℚ)) + ∑ k : Fin n, (((n : ℚ) - 1) / 2 - (k.1 : ℚ)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [hcInfChar]; ring
    _ = ((∑ k : Fin n, d.1 k : ℤ) : ℚ) := by rw [hshift, add_zero, Int.cast_sum]

/-- **Exact integrality criterion**: $\lambda^{\mathrm{HC}}(d)_k \in \mathbb{Z}$ iff `Odd n`
(Clozel 1990; Buzzard–Gee 2014). -/
theorem hcInfChar_mem_range_intCast_iff {n : ℕ} (d : TauCeti.DominantWeight n) (k : Fin n) :
    hcInfChar d k ∈ Set.range (Int.cast : ℤ → ℚ) ↔ Odd n := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, ht⟩ ↦
    ⟨d.1 k + (t : ℤ) - (k.1 : ℤ), by subst ht; dsimp only [hcInfChar]; push_cast; ring⟩⟩
  have h2 : ((2 * m : ℤ) : ℚ) = ((2 * d.1 k + (n : ℤ) - 1 - 2 * (k.1 : ℤ) : ℤ) : ℚ) := by
    dsimp only [hcInfChar] at hm; push_cast; linarith
  have := Int.cast_injective h2; have := Nat.zero_lt_of_lt k.2; exact ⟨(n - 1) / 2, by omega⟩

/-- **Exact strict half-integrality criterion**:
$\lambda^{\mathrm{HC}}(d)_k + \frac{1}{2} \in \mathbb{Z}$ iff `Even n`. -/
theorem hcInfChar_add_half_mem_range_intCast_iff {n : ℕ} (d : TauCeti.DominantWeight n)
    (k : Fin n) : hcInfChar d k + (1 : ℚ) / 2 ∈ Set.range (Int.cast : ℤ → ℚ) ↔ Even n := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨t, ht⟩ ↦
    ⟨d.1 k + (t : ℤ) - (k.1 : ℤ), by subst ht; dsimp only [hcInfChar]; push_cast; ring⟩⟩
  have h2 : ((2 * m : ℤ) : ℚ) = ((2 * d.1 k + (n : ℤ) - 2 * (k.1 : ℤ) : ℤ) : ℚ) := by
    dsimp only [hcInfChar] at hm; push_cast; linarith
  have := Int.cast_injective h2; exact ⟨n / 2, by omega⟩

theorem isLAlgebraicInfChar_hcInfChar_iff {n : ℕ} (hn : 0 < n) (d : TauCeti.DominantWeight n) :
    IsLAlgebraicInfChar (hcInfChar d) ↔ Odd n :=
  ⟨fun h ↦ (hcInfChar_mem_range_intCast_iff d ⟨0, hn⟩).mp (h ⟨0, hn⟩),
   fun h k ↦ (hcInfChar_mem_range_intCast_iff d k).mpr h⟩

theorem isHalfIntegralInfChar_hcInfChar_iff {n : ℕ} (hn : 0 < n) (d : TauCeti.DominantWeight n) :
    IsHalfIntegralInfChar (hcInfChar d) ↔ Even n :=
  ⟨fun h ↦ (hcInfChar_add_half_mem_range_intCast_iff d ⟨0, hn⟩).mp (h ⟨0, hn⟩),
   fun h k ↦ (hcInfChar_add_half_mem_range_intCast_iff d k).mpr h⟩

/-- **Exact Parity Integrality Dichotomy** (Clozel 1990; Buzzard–Gee 2014): for $n > 0$, either
`Odd n` and `hcInfChar d` is $L$-algebraic (never half-integral), or `Even n` and `hcInfChar d`
is strictly half-integral (never integral). -/
theorem hcInfChar_parity_dichotomy {n : ℕ} (hn : 0 < n) (d : TauCeti.DominantWeight n) :
    (Odd n ∧ IsLAlgebraicInfChar (hcInfChar d) ∧
        ∀ k : Fin n, hcInfChar d k + (1 : ℚ) / 2 ∉ Set.range (Int.cast : ℤ → ℚ)) ∨
      (Even n ∧ IsHalfIntegralInfChar (hcInfChar d) ∧
        ∀ k : Fin n, hcInfChar d k ∉ Set.range (Int.cast : ℤ → ℚ)) := by
  rcases Nat.even_or_odd n with hev | hodd
  · exact Or.inr ⟨hev, (isHalfIntegralInfChar_hcInfChar_iff hn d).mpr hev, fun k hk ↦
      (Nat.not_odd_iff_even.mpr hev) ((hcInfChar_mem_range_intCast_iff d k).mp hk)⟩
  · exact Or.inl ⟨hodd, (isLAlgebraicInfChar_hcInfChar_iff hn d).mpr hodd, fun k hk ↦
      (Nat.not_even_iff_odd.mpr hodd) ((hcInfChar_add_half_mem_range_intCast_iff d k).mp hk)⟩

/-- **Clozel–Buzzard–Gee $\pm \frac{1}{2}$ Twist Toggling**: shifting any rational tuple $v$ by
$+\frac{1}{2}$ or $-\frac{1}{2}$ toggles `IsLAlgebraicInfChar ↔ IsHalfIntegralInfChar`. -/
theorem isLAlgebraicInfChar_pm_half_toggle {n : ℕ} (v : Fin n → ℚ) :
    (IsLAlgebraicInfChar (fun k ↦ v k + (1 : ℚ) / 2) ↔ IsHalfIntegralInfChar v) ∧
      (IsHalfIntegralInfChar (fun k ↦ v k + (1 : ℚ) / 2) ↔ IsLAlgebraicInfChar v) ∧
      (IsLAlgebraicInfChar (fun k ↦ v k - (1 : ℚ) / 2) ↔ IsHalfIntegralInfChar v) ∧
      (IsHalfIntegralInfChar (fun k ↦ v k - (1 : ℚ) / 2) ↔ IsLAlgebraicInfChar v) :=
  ⟨Iff.rfl,
   ⟨fun h k ↦ let ⟨m, hm⟩ := h k; ⟨m - 1, by push_cast; linarith⟩,
    fun h k ↦ let ⟨m, hm⟩ := h k; ⟨m + 1, by push_cast; linarith⟩⟩,
   ⟨fun h k ↦ let ⟨m, hm⟩ := h k; ⟨m + 1, by push_cast; linarith⟩,
    fun h k ↦ let ⟨m, hm⟩ := h k; ⟨m - 1, by push_cast; linarith⟩⟩,
   ⟨fun h k ↦ let ⟨m, hm⟩ := h k; ⟨m, by linarith⟩,
    fun h k ↦ let ⟨m, hm⟩ := h k; ⟨m, by linarith⟩⟩⟩

/-- Twisting `hcInfChar d` by $\pm \frac{1}{2}$ yields an $L$-algebraic tuple for $n > 0$
iff `Even n`. -/
theorem isLAlgebraicInfChar_hcInfChar_pm_half_iff {n : ℕ} (hn : 0 < n)
    (d : TauCeti.DominantWeight n) :
    (IsLAlgebraicInfChar (fun k ↦ hcInfChar d k + (1 : ℚ) / 2) ↔ Even n) ∧
      (IsLAlgebraicInfChar (fun k ↦ hcInfChar d k - (1 : ℚ) / 2) ↔ Even n) :=
  ⟨(isLAlgebraicInfChar_pm_half_toggle _).1.trans (isHalfIntegralInfChar_hcInfChar_iff hn d),
   (isLAlgebraicInfChar_pm_half_toggle _).2.2.1.trans (isHalfIntegralInfChar_hcInfChar_iff hn d)⟩

/-- **Exact contragredient duality**: $\lambda^{\mathrm{HC}}(d^*)_k =
-\lambda^{\mathrm{HC}}(d)_{n - 1 - k}$. -/
theorem hcInfChar_dual {n : ℕ} (d : TauCeti.DominantWeight n) (k : Fin n) :
    hcInfChar d.dual k = -hcInfChar d (Fin.rev k) := by
  have hrev : ((Fin.rev k).1 : ℚ) = (n : ℚ) - 1 - (k.1 : ℚ) := by
    rw [Fin.val_rev, Nat.cast_sub k.2]; push_cast; ring
  dsimp only [hcInfChar]; rw [TauCeti.DominantWeight.dual_apply, hrev]; push_cast; ring

/-- **Contragredient multiset negation**. -/
theorem hcInfChar_dual_multiset {n : ℕ} (d : TauCeti.DominantWeight n) :
    Finset.univ.val.map (hcInfChar d.dual) =
      Finset.univ.val.map (fun k : Fin n ↦ -hcInfChar d k) := by
  have hrev_univ : Finset.univ.val.map (Fin.revPerm : Fin n → Fin n) = Finset.univ.val := by
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
      congrArg Finset.val (Finset.map_univ_equiv (Fin.revPerm : Fin n ≃ Fin n))
  rw [show hcInfChar d.dual = (fun k : Fin n ↦ -hcInfChar d k) ∘ Fin.revPerm from
    funext (hcInfChar_dual d), ← Multiset.map_map, hrev_univ]

/-- **Self-dual multiset invariance**: if `d.dual = d`, the multiset of `hcInfChar d` is
invariant under negation. -/
theorem hcInfChar_selfDual_multiset_eq_neg {n : ℕ} {d : TauCeti.DominantWeight n}
    (hd : d.dual = d) :
    Finset.univ.val.map (hcInfChar d) = Finset.univ.val.map (fun k : Fin n ↦ -hcInfChar d k) := by
  rw [← hcInfChar_dual_multiset d, hd]

/-- **Bridge to `IsRegularCAlgebraicWeight`**: `a` is a regular $C$-algebraic
conjugate-self-dual weight iff each $a_\tau$ is `Antitone` and complex conjugation of $\tau$
negates and reverses `hcInfChar`. -/
theorem isRegularCAlgebraicWeight_iff_hcInfChar {E : Type*} [Field E] {n : ℕ}
    (a : (E →+* ℂ) → Fin n → ℤ) :
    IsRegularCAlgebraicWeight a ↔
      ∃ ha : ∀ τ : E →+* ℂ, Antitone (a τ),
        ∀ (τ : E →+* ℂ) (k : Fin n),
          hcInfChar ⟨a ((starRingEnd ℂ).comp τ), ha _⟩ (Fin.rev k) =
            -hcInfChar ⟨a τ, ha τ⟩ k := by
  rw [isRegularCAlgebraicWeight_iff]
  refine ⟨fun ⟨ha, hsym⟩ ↦ ⟨ha, fun τ k ↦ ?_⟩, fun ⟨ha, hhc⟩ ↦ ⟨ha, fun τ k ↦ ?_⟩⟩
  · have hreg := (isRegularCAlgebraicWeight_iff a).mpr ⟨ha, hsym⟩
    have h2 : 2 * hcInfChar ⟨a ((starRingEnd ℂ).comp τ), ha _⟩ (Fin.rev k) =
        2 * (-hcInfChar ⟨a τ, ha τ⟩ k) := by
      rw [two_mul_hcInfChar_eq_harishChandraDoubledParam, mul_neg,
        two_mul_hcInfChar_eq_harishChandraDoubledParam,
        harishChandraDoubledParam_conj_rev hreg τ k, Int.cast_neg]
    linarith
  · have hrev : ((Fin.rev k).1 : ℚ) = (n : ℚ) - 1 - (k.1 : ℚ) := by
      rw [Fin.val_rev, Nat.cast_sub k.2]; push_cast; ring
    have heq := hhc τ k; dsimp only [hcInfChar] at heq; rw [hrev] at heq
    exact Int.cast_injective (by
      simpa only [Int.cast_zero] using
        (by push_cast; linarith : ((a ((starRingEnd ℂ).comp τ) (Fin.rev k) + a τ k : ℤ) : ℚ) = 0))

/-- **Conjugate-self-dual multiset invariance for `IsRegularCAlgebraicWeight`**:
the dominant weight at $\bar{\tau}$ equals the dual of the dominant weight at $\tau$, and its
unordered Harish-Chandra multiset equals the negated multiset at $\tau$. -/
theorem hcInfChar_conj_multiset_of_isRegularCAlgebraicWeight {E : Type*} [Field E] {n : ℕ}
    {a : (E →+* ℂ) → Fin n → ℤ} (ha : IsRegularCAlgebraicWeight a)
    (τ : E →+* ℂ) :
    let hanti := ((isRegularCAlgebraicWeight_iff a).mp ha).1
    (⟨a ((starRingEnd ℂ).comp τ), hanti _⟩ : TauCeti.DominantWeight n) =
        TauCeti.DominantWeight.dual ⟨a τ, hanti τ⟩ ∧
      Finset.univ.val.map (hcInfChar (⟨a ((starRingEnd ℂ).comp τ), hanti _⟩ :
        TauCeti.DominantWeight n)) =
        Finset.univ.val.map (fun k : Fin n ↦
          -hcInfChar (⟨a τ, hanti τ⟩ : TauCeti.DominantWeight n) k) := by
  intro hanti
  have hdual : (⟨a ((starRingEnd ℂ).comp τ), hanti _⟩ : TauCeti.DominantWeight n) =
      TauCeti.DominantWeight.dual ⟨a τ, hanti τ⟩ := by
    ext k
    have hsym := ((isRegularCAlgebraicWeight_iff a).mp ha).2 τ (Fin.rev k)
    rw [Fin.rev_rev] at hsym; rw [TauCeti.DominantWeight.dual_apply]; linarith
  exact ⟨hdual, hdual ▸ hcInfChar_dual_multiset ⟨a τ, hanti τ⟩⟩

end HarishChandraInfChar

/-! ### 2. Exact Weyl Dimension Formula and Limit-Value Bridge to `CompactWeylCharacter` -/

section WeylDimensionFormula

/-- **Weyl Dimension Formula for $\mathrm{U}(n)$** in Harish-Chandra coordinates:
$\dim_{\mathbb{Q}} V_d = \prod_{0 \le i < j < n}
\frac{\lambda^{\mathrm{HC}}(d)_i - \lambda^{\mathrm{HC}}(d)_j}
{\lambda^{\mathrm{HC}}(0)_i - \lambda^{\mathrm{HC}}(0)_j}$. -/
@[expose]
def weylDimRat {n : ℕ} (d : TauCeti.DominantWeight n) : ℚ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (hcInfChar d i - hcInfChar d j) /
      (hcInfChar (0 : TauCeti.DominantWeight n) i -
        hcInfChar (0 : TauCeti.DominantWeight n) j)

/-- Exact identification of `weylDimRat d` with `TauCeti.weylDimension d`. -/
theorem weylDimRat_eq_weylDimension {n : ℕ} (d : TauCeti.DominantWeight n) :
    weylDimRat d = (TauCeti.weylDimension d : ℚ) := by
  rw [TauCeti.weylDimension_eq_prod_prod_div]; unfold weylDimRat
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
    rw [hcInfChar_sub, hcInfChar_zero_sub]

theorem weylDimRat_pos {n : ℕ} (d : TauCeti.DominantWeight n) : 0 < weylDimRat d :=
  weylDimRat_eq_weylDimension d ▸ Nat.cast_pos.mpr (TauCeti.weylDimension_pos d)

theorem weylDimRat_mem_range_pos_natCast {n : ℕ} (d : TauCeti.DominantWeight n) :
    ∃ m : ℕ, 0 < m ∧ weylDimRat d = (m : ℚ) :=
  ⟨TauCeti.weylDimension d, TauCeti.weylDimension_pos d, weylDimRat_eq_weylDimension d⟩

@[simp]
theorem weylDimRat_zero (n : ℕ) : weylDimRat (0 : TauCeti.DominantWeight n) = 1 := by
  rw [weylDimRat_eq_weylDimension,
    TauCeti.weylDimension_eq_one_of_forall_eq (c := 0) (fun _ ↦ rfl), Nat.cast_one]

theorem weylDimRat_eq_one_of_forall_eq {n : ℕ} {d : TauCeti.DominantWeight n} {c : ℤ}
    (h : ∀ k : Fin n, d.1 k = c) : weylDimRat d = 1 := by
  rw [weylDimRat_eq_weylDimension, TauCeti.weylDimension_eq_one_of_forall_eq h, Nat.cast_one]

/-- **Determinant-twist invariance of `weylDimRat`**. -/
@[simp]
theorem weylDimRat_shift {n : ℕ} (d : TauCeti.DominantWeight n) (c : ℤ) :
    weylDimRat (d.shift c) = weylDimRat d := by
  rw [weylDimRat_eq_weylDimension, TauCeti.weylDimension_shift, ← weylDimRat_eq_weylDimension]

theorem weylDimRat_add_const {n : ℕ} (d : TauCeti.DominantWeight n) (c : ℤ) :
    weylDimRat (d + ⟨fun _ ↦ c, antitone_const⟩) = weylDimRat d := weylDimRat_shift d c

@[simp]
theorem weylDimRat_dual {n : ℕ} (d : TauCeti.DominantWeight n) :
    weylDimRat d.dual = weylDimRat d := by
  unfold weylDimRat; rw [Finset.prod_sigma', Finset.prod_sigma']
  have hmem : ∀ p : (_ : Fin n) × Fin n, p ∈ Finset.univ.sigma (fun i ↦ Finset.Ioi i) →
      (⟨Fin.rev p.2, Fin.rev p.1⟩ : (_ : Fin n) × Fin n) ∈
        Finset.univ.sigma (fun i ↦ Finset.Ioi i) := fun _ hp ↦ by
    simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] using
      Fin.rev_lt_rev.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2)
  refine Finset.prod_nbij' (fun p ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩)
    (fun p ↦ ⟨Fin.rev p.2, Fin.rev p.1⟩) hmem hmem
    (fun _ _ ↦ by ext <;> simp [Fin.rev_rev]) (fun _ _ ↦ by ext <;> simp [Fin.rev_rev])
    fun p _ ↦ by
      dsimp only; rw [hcInfChar_dual, hcInfChar_dual, hcInfChar_zero_sub, hcInfChar_zero_sub,
        Fin.val_rev, Fin.val_rev, Nat.cast_sub p.1.2, Nat.cast_sub p.2.2]; push_cast; ring

@[simp]
theorem weylDimension_dual {n : ℕ} (d : TauCeti.DominantWeight n) :
    TauCeti.weylDimension d.dual = TauCeti.weylDimension d :=
  Nat.cast_injective (by
    rw [← weylDimRat_eq_weylDimension, ← weylDimRat_eq_weylDimension, weylDimRat_dual])

/-- **Exact Identity-Angle Bridge to `CompactWeylCharacter`**: $\chi_d(0) = \dim V_d$. -/
theorem compactWeylCharacter_zero_eq_weylDimension {n : ℕ} (d : TauCeti.DominantWeight n) :
    compactWeylCharacter d 0 = (TauCeti.weylDimension d : ℂ) := by
  rw [compactWeylCharacter_zero_angle,
    show (1 : Fin n → ℂ) = fun _ : Fin n ↦ (1 : ℂ) from rfl,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT,
    ← TauCeti.card_gtPattern_topRow_eq_card_ssyt n d.detShiftShape d.colLen_zero_detShiftShape_le]
  have hcard : Nat.card {P : TauCeti.GTPattern n //
        ∀ i : Fin n, P.topRow i = (d.detShiftShape.rowLen i : ℤ)} =
      Nat.card {P : TauCeti.GTPattern n //
        P.topRow = (TauCeti.weightOfShape n d.detShiftShape).1} :=
    Nat.card_congr <| Equiv.subtypeEquivRight fun _ ↦ by
      simp only [funext_iff, TauCeti.weightOfShape_apply]
  rw [hcard, TauCeti.GTPattern.card_topRow_eq_weylDimension,
    TauCeti.DominantWeight.weightOfShape_detShiftShape, TauCeti.weylDimension_shift]

/-- **Limit-Value Bridge**: `compactWeylCharacter d 0 = (weylDimRat d : ℂ)`. -/
theorem compactWeylCharacter_zero_eq_weylDimRat {n : ℕ} (d : TauCeti.DominantWeight n) :
    compactWeylCharacter d 0 = (weylDimRat d : ℂ) := by
  rw [compactWeylCharacter_zero_eq_weylDimension, weylDimRat_eq_weylDimension, Rat.cast_natCast]

@[simp]
theorem weylDimRat_fin_one (d : TauCeti.DominantWeight 1) : weylDimRat d = 1 := by
  rw [weylDimRat_eq_weylDimension, TauCeti.weylDimension_fin_one, Nat.cast_one]

/-- **Exact rank-$2$ closed form**: $\dim V_{(a, b)} = a - b + 1$. -/
theorem weylDimRat_fin_two (d : TauCeti.DominantWeight 2) :
    weylDimRat d = (d.1 0 : ℚ) - (d.1 1 : ℚ) + 1 := by
  rw [weylDimRat_eq_weylDimension]
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_one] using
    congrArg (Int.cast : ℤ → ℚ) (TauCeti.weylDimension_fin_two d)

/-- **Exact rank-$3$ closed form**:
$\dim V_{(a, b, c)} = \frac{1}{2}(a - b + 1)(b - c + 1)(a - c + 2)$. -/
theorem weylDimRat_fin_three (d : TauCeti.DominantWeight 3) :
    weylDimRat d =
      ((d.1 0 : ℚ) - (d.1 1 : ℚ) + 1) * ((d.1 1 : ℚ) - (d.1 2 : ℚ) + 1) *
        ((d.1 0 : ℚ) - (d.1 2 : ℚ) + 2) / 2 := by
  unfold weylDimRat; rw [Fin.prod_univ_three]
  rw [show Finset.Ioi (0 : Fin 3) = {1, 2} from by ext j; fin_cases j <;> simp,
    show Finset.Ioi (1 : Fin 3) = {2} from by ext j; fin_cases j <;> simp,
    show Finset.Ioi (2 : Fin 3) = ∅ from by ext j; fin_cases j <;> simp,
    Finset.prod_insert (by simp : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))), Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  simp only [hcInfChar_sub, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num; ring

/-- **Exact rank-$4$ closed form**:
$\dim V_{(a, b, c, e)} = \frac{1}{12}(a - b + 1)(a - c + 2)(a - e + 3)
(b - c + 1)(b - e + 2)(c - e + 1)$. -/
theorem weylDimRat_fin_four (d : TauCeti.DominantWeight 4) :
    weylDimRat d =
      ((d.1 0 : ℚ) - (d.1 1 : ℚ) + 1) * ((d.1 0 : ℚ) - (d.1 2 : ℚ) + 2) *
        ((d.1 0 : ℚ) - (d.1 3 : ℚ) + 3) * ((d.1 1 : ℚ) - (d.1 2 : ℚ) + 1) *
        ((d.1 1 : ℚ) - (d.1 3 : ℚ) + 2) * ((d.1 2 : ℚ) - (d.1 3 : ℚ) + 1) / 12 := by
  unfold weylDimRat; have h23 : (2 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by simp
  rw [Fin.prod_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1, 2, 3} from by ext j; fin_cases j <;> simp,
    show Finset.Ioi (1 : Fin 4) = {2, 3} from by ext j; fin_cases j <;> simp,
    show Finset.Ioi (2 : Fin 4) = {3} from by ext j; fin_cases j <;> simp,
    show Finset.Ioi (3 : Fin 4) = ∅ from by ext j; fin_cases j <;> simp,
    Finset.prod_insert (by simp : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.prod_insert h23, Finset.prod_insert h23, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one]
  simp only [hcInfChar_sub]; norm_num; ring

end WeylDimensionFormula

/-! ### 3. Multi-Block Adams–Johnson / Arthur Endoscopic Shuffle Parameterization -/

section MultiBlockShuffles

private lemma perm_apply_inv_aux {α : Type*} (τ : Equiv.Perm α) (x : α) : τ (τ⁻¹ x) = x :=
  (congrArg (fun p : Equiv.Perm α ↦ p x) (mul_inv_cancel τ))

private lemma perm_inv_apply_aux {α : Type*} (τ : Equiv.Perm α) (x : α) : τ⁻¹ (τ x) = x :=
  (congrArg (fun p : Equiv.Perm α ↦ p x) (inv_mul_cancel τ))

private lemma strictMono_perm_eq_one_aux {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hle : ∀ (f : Equiv.Perm (Fin n)), StrictMono f → ∀ i : Fin n, i ≤ f i := fun f hf i ↦ by
    let g : ℕ → ℕ := fun k ↦ if hk : k < n then (f ⟨k, hk⟩).1 else k + n
    have hg : StrictMono g := fun a b hab ↦ by
      dsimp only [g]; split_ifs with ha hb
      · exact hf hab
      · have := (f ⟨a, ha⟩).2; omega
      · omega
      · omega
    have hi := hg.id_le i.1; dsimp only [g] at hi; rw [dite_eq_left i.2] at hi; exact hi
  have hτ_inv : StrictMono (τ⁻¹ : Equiv.Perm (Fin n)) := fun a b hab ↦ by
    by_contra hnot; have h := hτ.monotone (not_lt.mp hnot)
    rw [perm_apply_inv_aux, perm_apply_inv_aux] at h; exact (not_le_of_gt hab) h
  ext i; have h1 := hle τ hτ i; have h2 := hle τ⁻¹ hτ_inv (τ i)
  rw [perm_inv_apply_aux] at h2; exact congrArg Fin.val (le_antisymm h1 h2).symm

private lemma eq_and_perm_eq_of_strictAnti_comp_eq_rat {n : ℕ} {μ₁ μ₂ : Fin n → ℚ}
    (hμ₁ : StrictAnti μ₁) (hμ₂ : StrictAnti μ₂)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hcomp : μ₁ ∘ σ₁ = μ₂ ∘ σ₂) : μ₁ = μ₂ ∧ σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₁ * σ₂⁻¹
  have hτ_eq : ∀ k : Fin n, μ₁ (τ k) = μ₂ k := fun k ↦ by
    change μ₁ (σ₁ (σ₂⁻¹ k)) = μ₂ k
    simpa only [Function.comp_apply, perm_apply_inv_aux] using congrFun hcomp (σ₂⁻¹ k)
  have hτ1 : τ = 1 := strictMono_perm_eq_one_aux fun i j hij ↦ by
    have hlt : μ₁ (τ j) < μ₁ (τ i) := by rw [hτ_eq i, hτ_eq j]; exact hμ₂ hij
    by_contra hnot; exact (not_le_of_gt hlt) (hμ₁.antitone (not_lt.mp hnot))
  exact ⟨funext fun k ↦ by simpa only [hτ1, Equiv.Perm.one_apply] using hτ_eq k,
    mul_inv_eq_one.mp hτ1⟩

private lemma strictMono_fin_sub_le {k N : ℕ} {f : Fin k → Fin N} (hf : StrictMono f)
    {j₁ j₂ : Fin k} (hj : j₁ ≤ j₂) :
    (j₂.1 : ℤ) - (j₁.1 : ℤ) ≤ ((f j₂).1 : ℤ) - ((f j₁).1 : ℤ) := by
  suffices h : ∀ d a : ℕ, ∀ ha : a + d < k,
      (d : ℤ) ≤ ((f ⟨a + d, ha⟩).1 : ℤ) - ((f ⟨a, by omega⟩).1 : ℤ) by
    have hle : j₁.1 ≤ j₂.1 := hj; have hstep := h (j₂.1 - j₁.1) j₁.1 (by omega)
    rw [show (⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩ : Fin k) = j₂ from Fin.ext (Nat.add_sub_of_le hle),
      show (⟨j₁.1, by omega⟩ : Fin k) = j₁ from Fin.ext rfl] at hstep; omega
  intro d; induction d with
  | zero => intro _ _; simp
  | succ d ih =>
    intro a ha; have := ih a (by omega)
    have : (f ⟨a + d, by omega⟩).1 < (f ⟨a + (d + 1), ha⟩).1 :=
      hf (show (⟨a + d, by omega⟩ : Fin k) < ⟨a + (d + 1), ha⟩ by simp [Fin.lt_def])
    omega

private lemma fin2_castAdd_eq_sigma (n₁ n₂ : ℕ) (i : Fin n₁) :
    (finCongr (show ∑ a : Fin 2, ![n₁, n₂] a = n₁ + n₂ from by rw [Fin.sum_univ_two]; rfl)).symm
        (Fin.castAdd n₂ i) = finSigmaFinEquiv (n := ![n₁, n₂]) ⟨0, i⟩ :=
  Fin.ext <| by change i.1 = _; rw [finSigmaFinEquiv_apply]; simp

private lemma fin2_natAdd_eq_sigma (n₁ n₂ : ℕ) (j : Fin n₂) :
    (finCongr (show ∑ a : Fin 2, ![n₁, n₂] a = n₁ + n₂ from by rw [Fin.sum_univ_two]; rfl)).symm
        (Fin.natAdd n₁ j) = finSigmaFinEquiv (n := ![n₁, n₂]) ⟨1, j⟩ :=
  Fin.ext <| by change n₁ + j.1 = _; rw [finSigmaFinEquiv_apply]; simp

/-- **Multi-block Adams–Johnson / Arthur endoscopic shuffle**: for an $r$-block partition
$m : \mathrm{Fin}\,r \to \mathbb{N}$ of $N = \sum_a m_a$, $w \in S_N$ is an *$m$-block shuffle*
if $w$ is strictly increasing on each block $j \mapsto e\langle a, j\rangle$
(Adams–Johnson 1987; Labesse 2011, §5.1–5.3; Mok 2015, §2.1). -/
@[expose]
def IsBlockShuffle {r : ℕ} (m : Fin r → ℕ) (w : Equiv.Perm (Fin (∑ a, m a))) : Prop :=
  ∀ a : Fin r, StrictMono (fun j : Fin (m a) ↦ w (finSigmaFinEquiv ⟨a, j⟩))

instance instDecidableIsBlockShuffle {r : ℕ} (m : Fin r → ℕ)
    (w : Equiv.Perm (Fin (∑ a, m a))) : Decidable (IsBlockShuffle m w) :=
  Fintype.decidableForallFintype

/-- Finite set of all $m$-block shuffles in $S_N$. -/
@[expose]
def blockShuffleFinset {r : ℕ} (m : Fin r → ℕ) : Finset (Equiv.Perm (Fin (∑ a, m a))) :=
  Finset.univ.filter (IsBlockShuffle m)

@[simp]
theorem mem_blockShuffleFinset {r : ℕ} (m : Fin r → ℕ) (w : Equiv.Perm (Fin (∑ a, m a))) :
    w ∈ blockShuffleFinset m ↔ IsBlockShuffle m w := by simp [blockShuffleFinset]

theorem isBlockShuffle_one {r : ℕ} (m : Fin r → ℕ) : IsBlockShuffle m 1 := fun a j₁ j₂ hj ↦ by
  dsimp only
  rw [Equiv.Perm.one_apply, Equiv.Perm.one_apply, Fin.lt_def, finSigmaFinEquiv_apply,
    finSigmaFinEquiv_apply]
  exact Nat.add_lt_add_left hj _

/-- Parabolic block-diagonal permutation homomorphism
$\prod_{a = 0}^{r - 1} S_{m_a} \hookrightarrow S_N$. -/
def parabolicMultiBlockPermHom {r : ℕ} (m : Fin r → ℕ) :
    ((a : Fin r) → Equiv.Perm (Fin (m a))) →* Equiv.Perm (Fin (∑ a, m a)) where
  toFun σ :=
    finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight fun a ↦ σ a).trans finSigmaFinEquiv)
  map_one' := by ext k; simp [Equiv.Perm.one_apply]
  map_mul' _ _ := by ext k; simp [Equiv.Perm.mul_apply]

@[simp]
theorem parabolicMultiBlockPermHom_apply {r : ℕ} (m : Fin r → ℕ)
    (σ : (a : Fin r) → Equiv.Perm (Fin (m a))) (a : Fin r) (j : Fin (m a)) :
    parabolicMultiBlockPermHom m σ (finSigmaFinEquiv ⟨a, j⟩) = finSigmaFinEquiv ⟨a, σ a j⟩ := by
  simp [parabolicMultiBlockPermHom]

theorem parabolicMultiBlockPermHom_injective {r : ℕ} (m : Fin r → ℕ) :
    Function.Injective (parabolicMultiBlockPermHom m) := by
  intro σ₁ σ₂ h; funext a; ext j
  have hk := congrArg (fun p : Equiv.Perm (Fin (∑ b, m b)) ↦ p (finSigmaFinEquiv ⟨a, j⟩)) h
  rw [parabolicMultiBlockPermHom_apply, parabolicMultiBlockPermHom_apply] at hk
  exact congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective hk)).2)

/-- **Sign multiplicativity on parabolic block permutations**:
$\mathrm{sgn}(P_m(\sigma)) = \prod_{a = 0}^{r - 1} \mathrm{sgn}(\sigma_a)$. -/
theorem sign_parabolicMultiBlockPermHom {r : ℕ} (m : Fin r → ℕ)
    (σ : (a : Fin r) → Equiv.Perm (Fin (m a))) :
    Equiv.Perm.sign (parabolicMultiBlockPermHom m σ) = ∏ a : Fin r, Equiv.Perm.sign (σ a) := by
  let restrict : Finset (Fin r) → (a : Fin r) → Equiv.Perm (Fin (m a)) :=
    fun s a ↦ if a ∈ s then σ a else 1
  have hsingle : ∀ a : Fin r,
      Equiv.Perm.sign (parabolicMultiBlockPermHom m (restrict {a})) = Equiv.Perm.sign (σ a) := by
    intro a
    have hsigma : ∀ (p : (b : Fin r) × Fin (m b)) (hp : p.1 = a),
        (⟨a, Fin.cast (congrArg m hp) p.2⟩ : (b : Fin r) × Fin (m b)) = p := by
      rintro ⟨b, j⟩ rfl; rfl
    let emb : Fin (m a) ≃ {k : Fin (∑ b, m b) // (finSigmaFinEquiv.symm k).1 = a} :=
      { toFun := fun j ↦ ⟨finSigmaFinEquiv ⟨a, j⟩, by simp⟩
        invFun := fun k ↦ Fin.cast (congrArg m k.2) (finSigmaFinEquiv.symm k.1).2
        left_inv := fun j ↦ Fin.ext <| by
          simpa only [Fin.val_cast] using congrArg (fun p : (b : Fin r) × Fin (m b) ↦ p.2.1)
            (Equiv.symm_apply_apply (finSigmaFinEquiv (n := m)) ⟨a, j⟩)
        right_inv := fun ⟨k, hk⟩ ↦ Subtype.ext <| by
          dsimp only; rw [hsigma _ hk, Equiv.apply_symm_apply] }
    have heq : parabolicMultiBlockPermHom m (restrict {a}) = (σ a).extendDomain emb := by
      ext k; rcases hk : finSigmaFinEquiv.symm k with ⟨b, j⟩
      have hk' : k = finSigmaFinEquiv ⟨b, j⟩ :=
        (Equiv.apply_symm_apply finSigmaFinEquiv k).symm.trans (congrArg finSigmaFinEquiv hk)
      rw [hk', parabolicMultiBlockPermHom_apply]
      by_cases hba : b = a
      · subst hba
        have hmem : (finSigmaFinEquiv.symm (finSigmaFinEquiv (n := m) ⟨b, j⟩)).1 = b := by simp
        rw [Equiv.Perm.extendDomain_apply_subtype _ emb hmem,
          show emb.symm ⟨finSigmaFinEquiv ⟨b, j⟩, hmem⟩ = j from Equiv.symm_apply_apply emb j]
        simp [restrict, emb]
      · rw [Equiv.Perm.extendDomain_apply_not_subtype _ emb (by simpa using hba)]
        simp [restrict, hba]
    rw [heq, Equiv.Perm.sign_extendDomain]
  suffices hs : ∀ s : Finset (Fin r),
      Equiv.Perm.sign (parabolicMultiBlockPermHom m (restrict s)) =
        ∏ a ∈ s, Equiv.Perm.sign (σ a) by
    simpa only [show restrict Finset.univ = σ from funext fun a ↦ by simp [restrict]] using
      hs Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    rw [show restrict ∅ = 1 from funext fun _ ↦ by simp [restrict], map_one, map_one,
      Finset.prod_empty]
  | insert a t hat ih =>
    have hmul : restrict (insert a t) = restrict {a} * restrict t := funext fun b ↦ by
      by_cases hba : b = a <;> simp [restrict, hba, hat]
    rw [hmul, map_mul, map_mul, hsingle a, ih, Finset.prod_insert hat]

/-- **Unique Multi-Block Parabolic Coset Factorization**: every $\tau \in S_N$ factors uniquely as
$\tau = w \cdot P_m(\sigma)$ with `IsBlockShuffle m w`. -/
theorem existsUnique_blockShuffle_mul_parabolic {r : ℕ} (m : Fin r → ℕ)
    (τ : Equiv.Perm (Fin (∑ a, m a))) :
    ∃! p : {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w} ×
        ((a : Fin r) → Equiv.Perm (Fin (m a))),
      τ = p.1.1 * parabolicMultiBlockPermHom m p.2 := by
  let f : (a : Fin r) → Fin (m a) → Fin (∑ b, m b) := fun a j ↦ τ (finSigmaFinEquiv ⟨a, j⟩)
  let σ : (a : Fin r) → Equiv.Perm (Fin (m a)) := fun a ↦ (Tuple.sort (f a))⁻¹
  let w : Equiv.Perm (Fin (∑ a, m a)) := τ * (parabolicMultiBlockPermHom m σ)⁻¹
  have hw : IsBlockShuffle m w := fun a ↦ by
    have hfinj : Function.Injective (f a) := fun _ _ h ↦
      eq_of_heq (Sigma.mk.inj_iff.mp (finSigmaFinEquiv.injective (τ.injective h))).2
    have hfun : (fun j : Fin (m a) ↦ w (finSigmaFinEquiv ⟨a, j⟩)) = f a ∘ Tuple.sort (f a) :=
      funext fun j ↦ by
        change τ ((parabolicMultiBlockPermHom m σ)⁻¹ (finSigmaFinEquiv ⟨a, j⟩)) = _
        rw [← map_inv, parabolicMultiBlockPermHom_apply]; simp [σ, f]
    rw [hfun]
    exact (Tuple.monotone_sort (f a)).strictMono_of_injective
      (hfinj.comp (Tuple.sort (f a)).injective)
  refine ⟨(⟨w, hw⟩, σ), by simp [w], fun ⟨⟨w', hw'⟩, σ'⟩ hfac ↦ ?_⟩
  have h1 : w * parabolicMultiBlockPermHom m σ = w' * parabolicMultiBlockPermHom m σ' := by
    simpa [w] using hfac
  have hσ : σ' = σ := funext fun a ↦ by
    let ρ : Equiv.Perm (Fin (m a)) := σ' a * (σ a)⁻¹
    have hρ_eq : ∀ j : Fin (m a),
        w (finSigmaFinEquiv ⟨a, j⟩) = w' (finSigmaFinEquiv ⟨a, ρ j⟩) := fun j ↦ by
      simpa only [ρ, Equiv.Perm.mul_apply, parabolicMultiBlockPermHom_apply, perm_apply_inv_aux]
        using congrArg (fun p : Equiv.Perm (Fin (∑ b, m b)) ↦ p (finSigmaFinEquiv ⟨a, (σ a)⁻¹ j⟩))
          h1
    exact mul_inv_eq_one.mp <| strictMono_perm_eq_one_aux fun j₁ j₂ hj ↦ by
      have hlt : w' (finSigmaFinEquiv ⟨a, ρ j₁⟩) < w' (finSigmaFinEquiv ⟨a, ρ j₂⟩) := by
        rw [← hρ_eq j₁, ← hρ_eq j₂]; exact hw a hj
      by_contra hnot; exact (not_le_of_gt hlt) ((hw' a).monotone (not_lt.mp hnot))
  exact Prod.ext (Subtype.ext (by subst hσ; exact (mul_right_cancel h1).symm)) hσ

/-- Explicit parabolic coset bijection
$\mathrm{Sh}(m) \times \prod_{a = 0}^{r - 1} S_{m_a} \simeq S_N$. -/
def multiBlockCosetEquiv {r : ℕ} (m : Fin r → ℕ) :
    {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w} ×
        ((a : Fin r) → Equiv.Perm (Fin (m a))) ≃
      Equiv.Perm (Fin (∑ a, m a)) :=
  Equiv.ofBijective (fun p ↦ p.1.1 * parabolicMultiBlockPermHom m p.2)
    ⟨fun p₁ p₂ h ↦
      ExistsUnique.unique
        (existsUnique_blockShuffle_mul_parabolic m (p₁.1.1 * parabolicMultiBlockPermHom m p₁.2))
        rfl h,
     fun τ ↦ by
      obtain ⟨p, hp, _⟩ := existsUnique_blockShuffle_mul_parabolic m τ; exact ⟨p, hp.symm⟩⟩

@[simp]
theorem multiBlockCosetEquiv_apply {r : ℕ} (m : Fin r → ℕ)
    (w : {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w})
    (σ : (a : Fin r) → Equiv.Perm (Fin (m a))) :
    multiBlockCosetEquiv m (w, σ) = w.1 * parabolicMultiBlockPermHom m σ := by rfl

/-- **Exact Multinomial Cardinality Formula**:
$\#\{w \in S_N \mid \mathrm{IsBlockShuffle}\,m\,w\} \cdot \prod_{a = 0}^{r - 1} m_a! = N!$. -/
theorem card_blockShuffle_mul_prod_factorial {r : ℕ} (m : Fin r → ℕ) :
    Fintype.card {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w} *
        (∏ a : Fin r, (m a).factorial) =
      (∑ a : Fin r, m a).factorial := by
  have hcard := Fintype.card_congr (multiBlockCosetEquiv m)
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin] at hcard
  simpa only [Fintype.card_perm, Fintype.card_fin] using hcard

theorem card_blockShuffleFinset_mul_prod_factorial {r : ℕ} (m : Fin r → ℕ) :
    (blockShuffleFinset m).card * (∏ a : Fin r, (m a).factorial) =
      (∑ a : Fin r, m a).factorial := by
  rw [← card_blockShuffle_mul_prod_factorial m, blockShuffleFinset, ← Fintype.card_subtype]

/-- **2-Block Bridge to `EndoscopicCharacterLift.IsShufflePerm`**: for `m = ![n₁, n₂]`,
`IsBlockShuffle ![n₁, n₂] w` is equivalent to `IsShufflePerm n₁ n₂`. -/
theorem isBlockShuffle_fin2_iff_isShufflePerm (n₁ n₂ : ℕ)
    (w : Equiv.Perm (Fin (∑ a : Fin 2, ![n₁, n₂] a))) :
    let e : Fin (∑ a : Fin 2, ![n₁, n₂] a) ≃ Fin (n₁ + n₂) :=
      finCongr (show ∑ a : Fin 2, ![n₁, n₂] a = n₁ + n₂ from by rw [Fin.sum_univ_two]; rfl)
    IsBlockShuffle ![n₁, n₂] w ↔ IsShufflePerm n₁ n₂ (e.symm.trans (w.trans e)) := by
  intro e
  have he_lt : ∀ x y : Fin (∑ a : Fin 2, ![n₁, n₂] a), e x < e y ↔ x < y := fun _ _ ↦ Iff.rfl
  refine ⟨fun hw ↦ ⟨fun i₁ i₂ hi ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩, fun ⟨hL, hR⟩ a ↦
    Fin.cases (fun (i₁ i₂ : Fin n₁) hi ↦ ?_)
      (Fin.cases (fun (j₁ j₂ : Fin n₂) hj ↦ ?_) (fun i ↦ i.elim0)) a⟩
  · change e (w (e.symm (Fin.castAdd n₂ i₁))) < e (w (e.symm (Fin.castAdd n₂ i₂)))
    rw [he_lt, fin2_castAdd_eq_sigma, fin2_castAdd_eq_sigma]; exact hw 0 hi
  · change e (w (e.symm (Fin.natAdd n₁ j₁))) < e (w (e.symm (Fin.natAdd n₁ j₂)))
    rw [he_lt, fin2_natAdd_eq_sigma, fin2_natAdd_eq_sigma]; exact hw 1 hj
  · have hlt : e (w (e.symm (Fin.castAdd n₂ i₁))) < e (w (e.symm (Fin.castAdd n₂ i₂))) := hL hi
    rwa [he_lt, fin2_castAdd_eq_sigma, fin2_castAdd_eq_sigma] at hlt
  · have hlt : e (w (e.symm (Fin.natAdd n₁ j₁))) < e (w (e.symm (Fin.natAdd n₁ j₂))) := hR hj
    rwa [he_lt, fin2_natAdd_eq_sigma, fin2_natAdd_eq_sigma] at hlt

/-- **Binomial Specialization at $r = 2$**:
`Fintype.card {w // IsBlockShuffle ![n₁, n₂] w} = (n₁ + n₂).choose n₁`. -/
theorem card_blockShuffle_fin2 (n₁ n₂ : ℕ) :
    Fintype.card {w : Equiv.Perm (Fin (∑ a : Fin 2, ![n₁, n₂] a)) // IsBlockShuffle ![n₁, n₂] w} =
      (n₁ + n₂).choose n₁ := by
  have hmul := card_blockShuffle_mul_prod_factorial ![n₁, n₂]
  rw [show ∏ a : Fin 2, (![n₁, n₂] a).factorial = n₁.factorial * n₂.factorial from by
    rw [Fin.prod_univ_two]; rfl] at hmul
  conv_rhs at hmul =>
    rw [show ∑ a : Fin 2, ![n₁, n₂] a = n₁ + n₂ from by rw [Fin.sum_univ_two]; rfl]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n₁ n₂)
  rw [Nat.add_sub_cancel_left] at hchoose
  exact Nat.eq_of_mul_eq_mul_right (mul_pos (Nat.factorial_pos n₁) (Nat.factorial_pos n₂))
    (hmul.trans (by linarith))

/-- **Arthur–Labesse Half-Integer Parity Shift**: $\delta_a = \frac{N - m_a}{2}$
(Labesse 2011, §5.2; Mok 2015, §2.1). -/
@[expose]
def arthurBlockParityShift {r : ℕ} (m : Fin r → ℕ) (a : Fin r) : ℚ :=
  (((∑ b : Fin r, m b : ℕ) : ℚ) - (m a : ℚ)) / 2

/-- **Rogawski–Mok Endoscopic Twist Integrality Rule**:
$\delta_a = \frac{N - m_a}{2} \in \mathbb{Z} \iff N \equiv m_a \pmod 2$. -/
theorem arthurBlockParityShift_mem_range_intCast_iff {r : ℕ} (m : Fin r → ℕ) (a : Fin r) :
    arthurBlockParityShift m a ∈ Set.range (Int.cast : ℤ → ℚ) ↔
      (∑ b : Fin r, m b) ≡ m a [MOD 2] :=
  (clozelHalfShift_mem_range_intCast_iff (m a) (∑ b : Fin r, m b)).trans Nat.ModEq.comm

/-- **Block-Shuffle Weight Extraction**: given $d \in \mathrm{DominantWeight}\,N$ and an $m$-block
shuffle $w$, $(d_a)_j = d_{w(e\langle a, j\rangle)} + j - w(e\langle a, j\rangle)$. -/
def blockShuffleWeight {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) (a : Fin r) :
    TauCeti.DominantWeight (m a) :=
  ⟨fun j ↦ d.1 (w (finSigmaFinEquiv ⟨a, j⟩)) + (j.1 : ℤ) -
      ((w (finSigmaFinEquiv ⟨a, j⟩)).1 : ℤ),
   fun j₁ j₂ hj ↦ by
     have hstep := strictMono_fin_sub_le (hw a) hj
     have hd : d.1 (w (finSigmaFinEquiv ⟨a, j₂⟩)) ≤ d.1 (w (finSigmaFinEquiv ⟨a, j₁⟩)) :=
       d.antitone ((hw a).monotone hj)
     linarith⟩

@[simp]
theorem blockShuffleWeight_apply {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) (a : Fin r) (j : Fin (m a)) :
    (blockShuffleWeight d w hw a).1 j =
      d.1 (w (finSigmaFinEquiv ⟨a, j⟩)) + (j.1 : ℤ) - ((w (finSigmaFinEquiv ⟨a, j⟩)).1 : ℤ) := by
  rfl

/-- **Exact Infinitesimal-Character Extraction Formula**: `hcInfChar (blockShuffleWeight d w hw a)`
equals the $a$-th block of `hcInfChar d ∘ w` shifted by $\frac{m_a - N}{2} = -\delta_a$. -/
theorem hcInfChar_blockShuffleWeight {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) (a : Fin r) (j : Fin (m a)) :
    hcInfChar (blockShuffleWeight d w hw a) j =
      hcInfChar d (w (finSigmaFinEquiv ⟨a, j⟩)) - arthurBlockParityShift m a := by
  dsimp only [hcInfChar, blockShuffleWeight, arthurBlockParityShift]; push_cast; ring

theorem hcInfChar_blockShuffleWeight_add_shift {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) (a : Fin r) (j : Fin (m a)) :
    hcInfChar (blockShuffleWeight d w hw a) j + arthurBlockParityShift m a =
      hcInfChar d (w (finSigmaFinEquiv ⟨a, j⟩)) := by rw [hcInfChar_blockShuffleWeight]; ring

/-- **Exact Disjointness Across Blocks**: the combined shifted infinitesimal character map
$(a, j) \mapsto \lambda^{\mathrm{HC}}(d_a)_j + \delta_a$ is injective across all blocks. -/
theorem hcInfChar_blockShuffleWeight_shifted_injective {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) :
    Function.Injective (fun p : (a : Fin r) × Fin (m a) ↦
      hcInfChar (blockShuffleWeight d w hw p.1) p.2 + arthurBlockParityShift m p.1) := by
  intro p₁ p₂ h; dsimp only at h
  rw [hcInfChar_blockShuffleWeight_add_shift, hcInfChar_blockShuffleWeight_add_shift] at h
  exact finSigmaFinEquiv.injective (w.injective (hcInfChar_injective_coord d h))

/-- **Exact Uniqueness Theorem**: the ordered block weight tuple `blockShuffleWeight d w hw`
uniquely determines BOTH `d` and `w`. -/
theorem blockShuffleWeight_injective_pair {r : ℕ} {m : Fin r → ℕ}
    {d₁ d₂ : TauCeti.DominantWeight (∑ a, m a)}
    {w₁ w₂ : Equiv.Perm (Fin (∑ a, m a))}
    (hw₁ : IsBlockShuffle m w₁) (hw₂ : IsBlockShuffle m w₂)
    (heq : blockShuffleWeight d₁ w₁ hw₁ = blockShuffleWeight d₂ w₂ hw₂) :
    d₁ = d₂ ∧ w₁ = w₂ := by
  have hcomp : hcInfChar d₁ ∘ w₁ = hcInfChar d₂ ∘ w₂ := funext fun k ↦ by
    rcases hk : finSigmaFinEquiv.symm k with ⟨a, j⟩
    have hk' : k = finSigmaFinEquiv ⟨a, j⟩ :=
      (Equiv.apply_symm_apply finSigmaFinEquiv k).symm.trans (congrArg finSigmaFinEquiv hk)
    rw [hk']
    change hcInfChar d₁ (w₁ (finSigmaFinEquiv ⟨a, j⟩)) =
      hcInfChar d₂ (w₂ (finSigmaFinEquiv ⟨a, j⟩))
    rw [← hcInfChar_blockShuffleWeight_add_shift d₁ w₁ hw₁,
      ← hcInfChar_blockShuffleWeight_add_shift d₂ w₂ hw₂, heq]
  have ⟨hhc, hw⟩ := eq_and_perm_eq_of_strictAnti_comp_eq_rat
    (strictAnti_hcInfChar d₁) (strictAnti_hcInfChar d₂) hcomp
  exact ⟨injective_hcInfChar _ hhc, hw⟩

/-- **Full Bijective Recovery Theorem for Multi-Block Endoscopic Weights**: an $r$-tuple
$d_{\mathrm{blk}}$ arises as `blockShuffleWeight d w hw` for a **unique** pair $(d, w)$
(`IsBlockShuffle m w`) iff its shifted infinitesimal characters
$(a, j) \mapsto \lambda^{\mathrm{HC}}(d_{\mathrm{blk}, a})_j + \delta_a$ are pairwise distinct. -/
theorem existsUnique_dominantWeight_blockShuffle_iff_injective {r : ℕ} {m : Fin r → ℕ}
    (d_blk : (a : Fin r) → TauCeti.DominantWeight (m a)) :
    (∃! p : TauCeti.DominantWeight (∑ a, m a) ×
        {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w},
      blockShuffleWeight p.1 p.2.1 p.2.2 = d_blk) ↔
    Function.Injective (fun p : (a : Fin r) × Fin (m a) ↦
      hcInfChar (d_blk p.1) p.2 + arthurBlockParityShift m p.1) := by
  refine ⟨fun ⟨⟨d, ⟨w, hw⟩⟩, h, _⟩ ↦ h ▸ hcInfChar_blockShuffleWeight_shifted_injective d w hw,
    fun hinj ↦ ?_⟩
  set N : ℕ := ∑ a : Fin r, m a
  let ψ : Fin N → ℚ := fun k ↦
    let p := finSigmaFinEquiv.symm k
    hcInfChar (d_blk p.1) p.2 + arthurBlockParityShift m p.1
  let s : Equiv.Perm (Fin N) := Tuple.sort (fun k ↦ -ψ k)
  let w : Equiv.Perm (Fin N) := s⁻¹
  have hμ_anti : StrictAnti (ψ ∘ s) := by
    have hneg_inj : Function.Injective (fun k ↦ -ψ k) := fun _ _ h ↦
      (hinj.comp finSigmaFinEquiv.symm.injective) (neg_inj.mp h)
    have hsm : StrictMono ((fun k ↦ -ψ k) ∘ s) :=
      (Tuple.monotone_sort _).strictMono_of_injective (hneg_inj.comp s.injective)
    intro i j hij; have hlt : -ψ (s i) < -ψ (s j) := hsm hij; change ψ (s j) < ψ (s i); linarith
  have hw : IsBlockShuffle m w := fun a j₁ j₂ hj ↦ by
    have hgt : ψ (finSigmaFinEquiv ⟨a, j₂⟩) < ψ (finSigmaFinEquiv ⟨a, j₁⟩) := by
      dsimp only [ψ]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      linarith [strictAnti_hcInfChar (d_blk a) hj]
    have hgt' : (ψ ∘ s) (w (finSigmaFinEquiv ⟨a, j₂⟩)) <
        (ψ ∘ s) (w (finSigmaFinEquiv ⟨a, j₁⟩)) := by
      change ψ (s (s⁻¹ _)) < ψ (s (s⁻¹ _)); rwa [perm_apply_inv_aux, perm_apply_inv_aux]
    by_contra hnot; exact (not_le_of_gt hgt') (hμ_anti.antitone (not_lt.mp hnot))
  let raw : Fin N → ℤ := fun k ↦
    let p := finSigmaFinEquiv.symm (s k); (d_blk p.1).1 p.2 - (p.2.1 : ℤ) + (k.1 : ℤ)
  have hraw_eq : ∀ k : Fin N, (raw k : ℚ) + ((N : ℚ) - 1) / 2 - (k.1 : ℚ) = ψ (s k) := fun k ↦ by
    dsimp only [raw, ψ, hcInfChar, arthurBlockParityShift]; change _ = _ + ((N : ℚ) - _) / 2
    push_cast; ring
  have hraw_succ : ∀ (a : ℕ) (ha : a + 1 < N), raw ⟨a + 1, ha⟩ ≤ raw ⟨a, by omega⟩ := fun a ha ↦ by
    have hdiff : ψ (s ⟨a + 1, ha⟩) < ψ (s ⟨a, by omega⟩) :=
      hμ_anti (show (⟨a, by omega⟩ : Fin N) < ⟨a + 1, ha⟩ by simp [Fin.lt_def])
    have h1 := hraw_eq ⟨a, by omega⟩; have h2 := hraw_eq ⟨a + 1, ha⟩
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2
    have hq : ((raw ⟨a + 1, ha⟩ - ((a + 1 : ℕ) : ℤ) : ℤ) : ℚ) <
        ((raw ⟨a, by omega⟩ - (a : ℤ) : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_lt.mp hq; omega
  have hraw_anti : Antitone raw := fun i j hij ↦ by
    suffices h : ∀ d a : ℕ, ∀ ha : a + d < N, raw ⟨a + d, ha⟩ ≤ raw ⟨a, by omega⟩ by
      have hle : i.1 ≤ j.1 := hij; have hs := h (j.1 - i.1) i.1 (by omega)
      rwa [show (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin N) = j from Fin.ext (Nat.add_sub_of_le hle),
        show (⟨i.1, by omega⟩ : Fin N) = i from Fin.ext rfl] at hs
    intro d; induction d with
    | zero => intro _ _; exact le_rfl
    | succ d ih => intro a ha; exact (hraw_succ (a + d) ha).trans (ih a (by omega))
  let d : TauCeti.DominantWeight N := ⟨raw, hraw_anti⟩
  have hrec : blockShuffleWeight d w hw = d_blk := funext fun a ↦
    injective_hcInfChar (m a) <| funext fun j ↦ by
      have h1 := hcInfChar_blockShuffleWeight_add_shift d w hw a j
      have hhc_w : hcInfChar d (w (finSigmaFinEquiv ⟨a, j⟩)) = ψ (finSigmaFinEquiv ⟨a, j⟩) := by
        have h2 := hraw_eq (w (finSigmaFinEquiv ⟨a, j⟩))
        change (raw (w (finSigmaFinEquiv ⟨a, j⟩)) : ℚ) + ((N : ℚ) - 1) / 2 - _ = _
        rw [h2]; dsimp only [w]; rw [perm_apply_inv_aux]
      rw [hhc_w] at h1; dsimp only [ψ] at h1; rw [Equiv.symm_apply_apply] at h1; linarith
  exact ⟨(d, ⟨w, hw⟩), hrec, fun ⟨d', ⟨w', hw'⟩⟩ h' ↦
    let ⟨hd_eq, hw_eq⟩ := blockShuffleWeight_injective_pair hw' hw (h'.trans hrec.symm)
    Prod.ext hd_eq (Subtype.ext hw_eq)⟩

/-- **2-Block Weight Bridge to `EndoscopicCharacterLift`**: shifting `blockShuffleWeight` by
$n_2$ on block $0$ and $n_1$ on block $1$ recovers `endoscopicWeightLeft` and
`endoscopicWeightRight`. -/
theorem blockShuffleWeight_fin2_eq_endoscopicWeight (n₁ n₂ : ℕ)
    (d : TauCeti.DominantWeight (∑ a : Fin 2, ![n₁, n₂] a))
    (w : Equiv.Perm (Fin (∑ a : Fin 2, ![n₁, n₂] a))) (hw : IsBlockShuffle ![n₁, n₂] w) :
    let e : Fin (∑ a : Fin 2, ![n₁, n₂] a) ≃ Fin (n₁ + n₂) :=
      finCongr (show ∑ a : Fin 2, ![n₁, n₂] a = n₁ + n₂ from by rw [Fin.sum_univ_two]; rfl)
    let d' : TauCeti.DominantWeight (n₁ + n₂) := ⟨d.1 ∘ e.symm, fun _ _ hij ↦ d.antitone hij⟩
    let w' : Equiv.Perm (Fin (n₁ + n₂)) := e.symm.trans (w.trans e)
    let hw' : IsShufflePerm n₁ n₂ w' := (isBlockShuffle_fin2_iff_isShufflePerm n₁ n₂ w).mp hw
    (blockShuffleWeight d w hw 0).shift n₂ = endoscopicWeightLeft d' w' hw' ∧
      (blockShuffleWeight d w hw 1).shift n₁ = endoscopicWeightRight d' w' hw' := by
  intro e d' w' hw'
  have hsumq : ((∑ a : Fin 2, ![n₁, n₂] a : ℕ) : ℚ) = (n₁ : ℚ) + (n₂ : ℚ) := by
    rw [Fin.sum_univ_two]; push_cast; rfl
  have hhc_d' : ∀ x, hcInfChar d' (e x) = hcInfChar d x := fun x ↦ by
    dsimp only [hcInfChar, d', Function.comp_apply]; rw [Equiv.symm_apply_apply, hsumq]; simp [e]
  have hhc_ecl := harishChandraDoubledParam_endoscopicWeight (E := ℂ)
    (fun _ ↦ d'.1) (RingHom.id ℂ) d'.antitone w' hw'
  refine ⟨injective_hcInfChar n₁ (funext fun i ↦ ?_), injective_hcInfChar n₂ (funext fun j ↦ ?_)⟩
  · have hR := congrArg (Int.cast : ℤ → ℚ) (hhc_ecl.1 i)
    rw [← two_mul_hcInfChar_eq_harishChandraDoubledParam _ _ (endoscopicWeightLeft d' w' hw').2,
      Int.cast_add, ← two_mul_hcInfChar_eq_harishChandraDoubledParam _ _ d'.2,
      show w' (Fin.castAdd n₂ i) = e (w (finSigmaFinEquiv (n := ![n₁, n₂]) ⟨0, i⟩)) from by
        change e (w (e.symm (Fin.castAdd n₂ i))) = _; rw [fin2_castAdd_eq_sigma], hhc_d'] at hR
    have hL : hcInfChar (n := n₁) ((blockShuffleWeight d w hw 0).shift n₂) i =
        hcInfChar d (w (finSigmaFinEquiv (n := ![n₁, n₂]) ⟨0, i⟩)) + (n₂ : ℚ) / 2 := by
      let i' : Fin (![n₁, n₂] 0) := i
      have h12 : hcInfChar ((blockShuffleWeight d w hw 0).shift n₂) i' =
          hcInfChar d (w (finSigmaFinEquiv (n := ![n₁, n₂]) ⟨0, i'⟩)) + (n₂ : ℚ) / 2 := by
        rw [hcInfChar_shift, hcInfChar_blockShuffleWeight]; dsimp only [arthurBlockParityShift]
        rw [hsumq]; simp only [Matrix.cons_val_zero]; push_cast; ring
      exact h12
    change 2 * hcInfChar (endoscopicWeightLeft d' w' hw') i = _ at hR
    simp only [Int.cast_natCast] at hR; linarith
  · have hR := congrArg (Int.cast : ℤ → ℚ) (hhc_ecl.2 j)
    rw [← two_mul_hcInfChar_eq_harishChandraDoubledParam _ _ (endoscopicWeightRight d' w' hw').2,
      Int.cast_add, ← two_mul_hcInfChar_eq_harishChandraDoubledParam _ _ d'.2,
      show w' (Fin.natAdd n₁ j) = e (w (finSigmaFinEquiv (n := ![n₁, n₂]) ⟨1, j⟩)) from by
        change e (w (e.symm (Fin.natAdd n₁ j))) = _; rw [fin2_natAdd_eq_sigma], hhc_d'] at hR
    have hL : hcInfChar (n := n₂) ((blockShuffleWeight d w hw 1).shift n₁) j =
        hcInfChar d (w (finSigmaFinEquiv (n := ![n₁, n₂]) ⟨1, j⟩)) + (n₁ : ℚ) / 2 := by
      let j' : Fin (![n₁, n₂] 1) := j
      have h12 : hcInfChar ((blockShuffleWeight d w hw 1).shift n₁) j' =
          hcInfChar d (w (finSigmaFinEquiv (n := ![n₁, n₂]) ⟨1, j'⟩)) + (n₁ : ℚ) / 2 := by
        rw [hcInfChar_shift, hcInfChar_blockShuffleWeight]; dsimp only [arthurBlockParityShift]
        rw [hsumq]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; push_cast; ring
      exact h12
    change 2 * hcInfChar (endoscopicWeightRight d' w' hw') j = _ at hR
    simp only [Int.cast_natCast] at hR; linarith

end MultiBlockShuffles

/-! ### 4. Adams–Johnson Packet Size, Conservation Laws, and Alternating Euler–Poincaré Sign Sum -/

section AdamsJohnsonPackets

/-- Adams–Johnson signed length $\mathrm{sgn}(w) \in \{1, -1\} \subset \mathbb{Z}$. -/
@[expose]
def adamsJohnsonSign {r : ℕ} {m : Fin r → ℕ} (w : Equiv.Perm (Fin (∑ a, m a))) : ℤ :=
  (Equiv.Perm.sign w : ℤ)

/-- Adams–Johnson packet cardinality $\#\mathrm{Sh}(m)$ (Adams–Johnson 1987; Labesse 2011, §5.3). -/
@[expose]
def adamsJohnsonPacketSize {r : ℕ} (m : Fin r → ℕ) : ℕ :=
  (blockShuffleFinset m).card

@[simp]
theorem adamsJohnsonSign_one {r : ℕ} (m : Fin r → ℕ) : adamsJohnsonSign (m := m) 1 = 1 := by
  simp [adamsJohnsonSign]

theorem adamsJohnsonSign_eq_one_or_neg_one {r : ℕ} {m : Fin r → ℕ}
    (w : Equiv.Perm (Fin (∑ a, m a))) :
    adamsJohnsonSign (m := m) w = 1 ∨ adamsJohnsonSign (m := m) w = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h | h <;> simp [adamsJohnsonSign, h]

theorem adamsJohnsonPacketSize_mul_prod_factorial {r : ℕ} (m : Fin r → ℕ) :
    adamsJohnsonPacketSize m * (∏ a : Fin r, (m a).factorial) = (∑ a : Fin r, m a).factorial :=
  card_blockShuffleFinset_mul_prod_factorial m

theorem adamsJohnsonPacketSize_pos {r : ℕ} (m : Fin r → ℕ) : 0 < adamsJohnsonPacketSize m :=
  Finset.card_pos.mpr ⟨1, (mem_blockShuffleFinset m 1).mpr (isBlockShuffle_one m)⟩

private lemma two_mul_sum_fin_val (k : ℕ) :
    2 * (∑ j : Fin k, (j.1 : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, mul_add]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private lemma two_mul_sum_cross_eq {r : ℕ} (m : Fin r → ℕ) :
    2 * (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, (m a : ℤ) * (m b : ℤ)) =
      ((∑ a : Fin r, m a : ℕ) : ℤ) ^ 2 - ∑ a : Fin r, ((m a : ℤ) ^ 2) := by
  have hsq : (((∑ a : Fin r, m a : ℕ) : ℤ) ^ 2) =
      ∑ a : Fin r, ∑ b : Fin r, (m a : ℤ) * (m b : ℤ) := by
    rw [sq, Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hsplit : ∀ a : Fin r, (∑ b : Fin r, (m a : ℤ) * (m b : ℤ)) =
      (m a : ℤ) ^ 2 + (∑ b ∈ Finset.Ioi a, (m a : ℤ) * (m b : ℤ)) +
        ∑ b ∈ Finset.Iio a, (m a : ℤ) * (m b : ℤ) := fun a ↦ by
    have hd1 : Disjoint ({a} : Finset (Fin r)) (Finset.Ioi a) := by simp
    have hd2 : Disjoint ({a} ∪ Finset.Ioi a) (Finset.Iio a) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioi, Finset.mem_Iio] at h1 h2
        rcases h1 with rfl | _ <;> exact lt_irrefl _ (by omega : x < x)
    have hu : ({a} ∪ Finset.Ioi a) ∪ Finset.Iio a = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioi, Finset.mem_Iio,
        Finset.mem_univ, iff_true]
      rcases lt_trichotomy x a with h | rfl | h
      · exact Or.inr h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr h)
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, sq]
  have hsym : (∑ a : Fin r, ∑ b ∈ Finset.Iio a, (m a : ℤ) * (m b : ℤ)) =
      ∑ a : Fin r, ∑ b ∈ Finset.Ioi a, (m a : ℤ) * (m b : ℤ) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ mul_comm _ _)
  rw [hsq]; simp_rw [hsplit, Finset.sum_add_distrib]; rw [hsym]; ring

private lemma choose_two_sum_eq {r : ℕ} (m : Fin r → ℕ) :
    (∑ a : Fin r, m a).choose 2 =
      (∑ a : Fin r, (m a).choose 2) + ∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b := by
  have h2c : ∀ k : ℕ, (2 * (k.choose 2 : ℤ)) = (k : ℤ) ^ 2 - (k : ℤ) := fun k ↦ by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    cases k with
    | zero => simp
    | succ t => have hq : (2 * ((t + 1).choose 2 : ℕ) : ℤ) = ((t + 1) * t : ℤ) := by
                  exact_mod_cast hnat
                push_cast at hq ⊢; linarith
  have hz : (2 * ((∑ a : Fin r, m a).choose 2 : ℤ)) =
      2 * (((∑ a : Fin r, (m a).choose 2) +
        ∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b : ℕ) : ℤ) := by
    have hcross := two_mul_sum_cross_eq m; push_cast
    rw [h2c, mul_add, Finset.mul_sum, Finset.sum_congr rfl (fun a _ ↦ h2c (m a)),
      Finset.sum_sub_distrib, hcross, Nat.cast_sum]; ring
  exact_mod_cast mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) hz

/-- **Exact Integer Determinant-Sum Conservation**: across any $m$-block shuffle $w$,
$\sum_a \sum_j (d_a)_j + \sum_{a < b} m_a m_b = \sum_k d_k$. -/
theorem sum_blockShuffleWeight_add_cross {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) :
    (∑ a : Fin r, ∑ j : Fin (m a), (blockShuffleWeight d w hw a).1 j) +
        (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, (m a : ℤ) * (m b : ℤ)) =
      ∑ k : Fin (∑ a, m a), d.1 k := by
  have hsum_d : (∑ a : Fin r, ∑ j : Fin (m a), d.1 (w (finSigmaFinEquiv ⟨a, j⟩))) =
      ∑ k : Fin (∑ a, m a), d.1 k :=
    (Fintype.sum_sigma (fun p : (a : Fin r) × Fin (m a) ↦ d.1 (w (finSigmaFinEquiv p)))).symm.trans
      (Equiv.sum_comp (finSigmaFinEquiv.trans w) d.1)
  have hsum_w : (∑ a : Fin r, ∑ j : Fin (m a), ((w (finSigmaFinEquiv ⟨a, j⟩)).1 : ℤ)) =
      ∑ k : Fin (∑ a, m a), (k.1 : ℤ) :=
    (Fintype.sum_sigma (fun p : (a : Fin r) × Fin (m a) ↦
      ((w (finSigmaFinEquiv p)).1 : ℤ))).symm.trans
      (Equiv.sum_comp (finSigmaFinEquiv.trans w) (fun k : Fin (∑ a, m a) ↦ (k.1 : ℤ)))
  have hsplit : (∑ a : Fin r, ∑ j : Fin (m a), (blockShuffleWeight d w hw a).1 j) =
      (∑ k : Fin (∑ a, m a), d.1 k) + (∑ a : Fin r, ∑ j : Fin (m a), (j.1 : ℤ)) -
        (∑ k : Fin (∑ a, m a), (k.1 : ℤ)) := by
    simp only [blockShuffleWeight_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_d,
      hsum_w]
  have h2 : 2 * ((∑ a : Fin r, ∑ j : Fin (m a), (j.1 : ℤ)) - (∑ k : Fin (∑ a, m a), (k.1 : ℤ)) +
        (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, (m a : ℤ) * (m b : ℤ))) = 0 := by
    rw [mul_add, mul_sub, Finset.mul_sum]; simp_rw [two_mul_sum_fin_val]
    rw [two_mul_sum_cross_eq, Finset.sum_congr rfl fun a _ ↦
      (show (m a : ℤ) * ((m a : ℤ) - 1) = (m a : ℤ) ^ 2 - (m a : ℤ) by ring),
      Finset.sum_sub_distrib, Nat.cast_sum]; ring
  linarith

/-- **Rational Determinant-Sum Conservation with Arthur Parity Shifts**:
$\sum_a \sum_j (d_a)_j + \sum_a m_a \delta_a = \sum_k d_k$. -/
theorem sum_blockShuffleWeight_add_parityShift {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) :
    (∑ a : Fin r, ∑ j : Fin (m a), ((blockShuffleWeight d w hw a).1 j : ℚ)) +
        (∑ a : Fin r, (m a : ℚ) * arthurBlockParityShift m a) =
      ∑ k : Fin (∑ a, m a), (d.1 k : ℚ) := by
  have hshift : (∑ a : Fin r, (m a : ℚ) * arthurBlockParityShift m a) =
      ((∑ a : Fin r, ∑ b ∈ Finset.Ioi a, (m a : ℤ) * (m b : ℤ) : ℤ) : ℚ) := by
    have h2 := congrArg (Int.cast : ℤ → ℚ) (two_mul_sum_cross_eq m); push_cast at h2
    have hlhs : 2 * (∑ a : Fin r, (m a : ℚ) * arthurBlockParityShift m a) =
        (∑ a : Fin r, (m a : ℚ)) ^ 2 - ∑ a : Fin r, (m a : ℚ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ ↦
        (by dsimp only [arthurBlockParityShift]; rw [Nat.cast_sum]; ring :
          2 * ((m a : ℚ) * arthurBlockParityShift m a) =
            (m a : ℚ) * (∑ b : Fin r, (m b : ℚ)) - (m a : ℚ) ^ 2),
        Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
    push_cast; linarith
  have hbase := congrArg (Int.cast : ℤ → ℚ) (sum_blockShuffleWeight_add_cross d w hw)
  push_cast at hbase; rw [hshift]
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hbase

/-- **Contragredient Shuffle Involution**: $w^* = w_0 \cdot w \cdot P_m(w_{0, a})$. -/
def blockShuffleDual {r : ℕ} (m : Fin r → ℕ) (w : Equiv.Perm (Fin (∑ a, m a))) :
    Equiv.Perm (Fin (∑ a, m a)) :=
  Fin.revPerm * w * parabolicMultiBlockPermHom m (fun _ ↦ Fin.revPerm)

theorem isBlockShuffle_blockShuffleDual {r : ℕ} {m : Fin r → ℕ}
    {w : Equiv.Perm (Fin (∑ a, m a))} (hw : IsBlockShuffle m w) :
    IsBlockShuffle m (blockShuffleDual m w) := fun a j₁ j₂ hj ↦ by
  change Fin.rev (w (parabolicMultiBlockPermHom m (fun _ ↦ Fin.revPerm)
      (finSigmaFinEquiv ⟨a, j₁⟩))) <
    Fin.rev (w (parabolicMultiBlockPermHom m (fun _ ↦ Fin.revPerm) (finSigmaFinEquiv ⟨a, j₂⟩)))
  rw [parabolicMultiBlockPermHom_apply, parabolicMultiBlockPermHom_apply]
  exact Fin.rev_lt_rev.mpr (hw a (Fin.rev_lt_rev.mpr hj))

@[simp]
theorem blockShuffleDual_involutive {r : ℕ} (m : Fin r → ℕ) (w : Equiv.Perm (Fin (∑ a, m a))) :
    blockShuffleDual m (blockShuffleDual m w) = w := by
  have hrev2 : ∀ k : ℕ, (Fin.revPerm : Equiv.Perm (Fin k)) * Fin.revPerm = 1 := fun k ↦ by
    ext i; simp [Equiv.Perm.mul_apply, Fin.rev_rev]
  unfold blockShuffleDual
  rw [← mul_assoc Fin.revPerm (Fin.revPerm * w), ← mul_assoc Fin.revPerm Fin.revPerm w,
    hrev2, one_mul, mul_assoc, ← map_mul,
    show ((fun _ : Fin r ↦ Fin.revPerm) * (fun _ : Fin r ↦ Fin.revPerm)) = 1 from
      funext fun a ↦ hrev2 (m a), map_one, mul_one]

/-- **Exact Sign Law of `blockShuffleDual`**:
$\mathrm{sgn}(w^*) = (-1)^{\sum_{a < b} m_a m_b} \mathrm{sgn}(w)$. -/
theorem sign_blockShuffleDual {r : ℕ} (m : Fin r → ℕ) (w : Equiv.Perm (Fin (∑ a, m a))) :
    Equiv.Perm.sign (blockShuffleDual m w) =
      (-1 : ℤˣ) ^ (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b) * Equiv.Perm.sign w := by
  unfold blockShuffleDual
  rw [map_mul, map_mul, sign_revPerm, sign_parabolicMultiBlockPermHom]
  simp_rw [sign_revPerm]; rw [Finset.prod_pow_eq_pow_sum, choose_two_sum_eq m, pow_add]
  set s := ∑ a : Fin r, (m a).choose 2; set c := ∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b
  have hsq : (-1 : ℤˣ) ^ s * (-1 : ℤˣ) ^ s = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc ((-1 : ℤˣ) ^ s * (-1 : ℤˣ) ^ c) * Equiv.Perm.sign w * (-1 : ℤˣ) ^ s
      = ((-1 : ℤˣ) ^ s * (-1 : ℤˣ) ^ s) * ((-1 : ℤˣ) ^ c * Equiv.Perm.sign w) := by ac_rfl
    _ = (-1 : ℤˣ) ^ c * Equiv.Perm.sign w := by rw [hsq, one_mul]

/-- **Contragredient Infinitesimal-Character Duality under `blockShuffleDual`**. -/
theorem hcInfChar_blockShuffleWeight_dual {r : ℕ} {m : Fin r → ℕ}
    (d : TauCeti.DominantWeight (∑ a, m a))
    (w : Equiv.Perm (Fin (∑ a, m a))) (hw : IsBlockShuffle m w) (a : Fin r) (j : Fin (m a)) :
    hcInfChar (blockShuffleWeight d.dual (blockShuffleDual m w)
        (isBlockShuffle_blockShuffleDual hw) a) j + arthurBlockParityShift m a =
      -(hcInfChar (blockShuffleWeight d w hw a) (Fin.rev j) + arthurBlockParityShift m a) := by
  rw [hcInfChar_blockShuffleWeight_add_shift, hcInfChar_blockShuffleWeight_add_shift]
  change hcInfChar d.dual (Fin.rev (w (parabolicMultiBlockPermHom m (fun _ ↦ Fin.revPerm)
      (finSigmaFinEquiv ⟨a, j⟩)))) = _
  rw [parabolicMultiBlockPermHom_apply, hcInfChar_dual, Fin.rev_rev]; rfl

/-- **Multi-Block Signed-Alternator Factorization Identity**: summing
$\mathrm{sgn}(w) \prod_a A_{f \circ w_a}(\theta_a)$ over `blockShuffleFinset m` equals the
ambient Weyl alternating numerator $A_f(\theta_{\mathrm{flat}})$. -/
theorem sum_adamsJohnsonSign_mul_prod_compactWeylNumerator {r : ℕ} (m : Fin r → ℕ)
    (f : Fin (∑ a, m a) → ℤ) (θ : (a : Fin r) → Fin (m a) → ℝ) :
    (∑ w ∈ blockShuffleFinset m,
        (adamsJohnsonSign (m := m) w : ℂ) *
          ∏ a : Fin r, compactWeylNumerator (fun j ↦ f (w (finSigmaFinEquiv ⟨a, j⟩))) (θ a)) =
      compactWeylNumerator f
        (fun k ↦ θ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) := by
  have hterm : ∀ w : Equiv.Perm (Fin (∑ a, m a)),
      (adamsJohnsonSign (m := m) w : ℂ) *
        (∏ a : Fin r, compactWeylNumerator (fun j ↦ f (w (finSigmaFinEquiv ⟨a, j⟩))) (θ a)) =
      ∑ σ : (a : Fin r) → Equiv.Perm (Fin (m a)),
        ((Equiv.Perm.sign (w * parabolicMultiBlockPermHom m σ) : ℤ) : ℂ) *
          ∏ k : Fin (∑ a, m a), Complex.exp
            (Complex.I * (f ((w * parabolicMultiBlockPermHom m σ) k) : ℂ) *
              (θ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 : ℂ)) := fun w ↦ by
    simp_rw [compactWeylNumerator_eq_det, Matrix.det_apply', Matrix.of_apply]
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    congr 1
    · rw [map_mul, sign_parabolicMultiBlockPermHom]; dsimp only [adamsJohnsonSign]; push_cast; rfl
    · rw [← Fintype.prod_sigma (fun p : (a : Fin r) × Fin (m a) ↦ Complex.exp
        (Complex.I * (f (w (finSigmaFinEquiv ⟨p.1, σ p.1 p.2⟩)) : ℂ) * (θ p.1 p.2 : ℂ)))]
      refine (Equiv.prod_comp finSigmaFinEquiv.symm _).symm.trans
        (Finset.prod_congr rfl fun k _ ↦ ?_)
      rcases hk : finSigmaFinEquiv.symm k with ⟨a, j⟩
      have hk' : k = finSigmaFinEquiv ⟨a, j⟩ :=
        (Equiv.apply_symm_apply finSigmaFinEquiv k).symm.trans (congrArg finSigmaFinEquiv hk)
      conv_rhs => rw [hk']
      rw [Equiv.Perm.mul_apply, parabolicMultiBlockPermHom_apply]
  have hsub : (∑ w ∈ blockShuffleFinset m,
        (adamsJohnsonSign (m := m) w : ℂ) *
          ∏ a : Fin r, compactWeylNumerator (fun j ↦ f (w (finSigmaFinEquiv ⟨a, j⟩))) (θ a)) =
      ∑ w : {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w},
        (adamsJohnsonSign (m := m) w.1 : ℂ) *
          ∏ a : Fin r, compactWeylNumerator (fun j ↦ f (w.1 (finSigmaFinEquiv ⟨a, j⟩))) (θ a) :=
    Finset.sum_bij' (fun w hw ↦ ⟨w, (mem_blockShuffleFinset m w).mp hw⟩) (fun w _ ↦ w.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun w _ ↦ (mem_blockShuffleFinset m w.1).mpr w.2)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hsub]; simp_rw [hterm]
  rw [← Fintype.sum_prod_type', compactWeylNumerator_eq_det, Matrix.det_apply']
  have hcoe : ∀ x : {w : Equiv.Perm (Fin (∑ a, m a)) // IsBlockShuffle m w} ×
      ((a : Fin r) → Equiv.Perm (Fin (m a))),
      multiBlockCosetEquiv m x = x.1.1 * parabolicMultiBlockPermHom m x.2 := fun ⟨_, _⟩ ↦ rfl
  simpa only [Matrix.of_apply, hcoe] using Equiv.sum_comp (multiBlockCosetEquiv m)
    (fun τ ↦ ((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ k : Fin (∑ a, m a), Complex.exp
      (Complex.I * (f (τ k) : ℂ) *
        (θ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 : ℂ)))

/-- **Alternating Euler–Poincaré Sign Sum Vanishing (Odd Cross-Dimension)**: whenever
$\sum_{a < b} m_a m_b$ is odd, $\sum_{w \in \mathrm{Sh}(m)} \mathrm{sgn}(w) = 0$. -/
theorem sum_adamsJohnsonSign_eq_zero_of_odd_cross {r : ℕ} {m : Fin r → ℕ}
    (hodd : Odd (∑ a : Fin r, ∑ b ∈ Finset.Ioi a, m a * m b)) :
    (∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) w) = 0 := by
  have hinv : (∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) (blockShuffleDual m w)) =
      ∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) w :=
    Finset.sum_nbij' (blockShuffleDual m) (blockShuffleDual m)
      (fun _ hw ↦ (mem_blockShuffleFinset m _).mpr
        (isBlockShuffle_blockShuffleDual ((mem_blockShuffleFinset m _).mp hw)))
      (fun _ hw ↦ (mem_blockShuffleFinset m _).mpr
        (isBlockShuffle_blockShuffleDual ((mem_blockShuffleFinset m _).mp hw)))
      (fun w _ ↦ blockShuffleDual_involutive m w) (fun w _ ↦ blockShuffleDual_involutive m w)
      (fun _ _ ↦ rfl)
  have hneg : (∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) (blockShuffleDual m w)) =
      -(∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) w) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by
      dsimp only [adamsJohnsonSign]
      rw [sign_blockShuffleDual, hodd.neg_one_pow, Units.val_mul, Units.val_neg, Units.val_one]
      ring
  linarith

end AdamsJohnsonPackets

/-! ### 5. Concrete Realizations and Hypothesis-Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

/-- **Concrete $\mathrm{U}(2)$ standard representation** $d = (1, 0)$:
strictly half-integral `hcInfChar d = (3/2, -1/2)`, $\dim = 2$, and $\chi_{(1, 0)}(0) = 2$. -/
theorem concrete_u2_standard_weight :
    let d : TauCeti.DominantWeight 2 :=
      ⟨![1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    hcInfChar d 0 = 3 / 2 ∧ hcInfChar d 1 = -1 / 2 ∧
      IsHalfIntegralInfChar (hcInfChar d) ∧
      weylDimRat d = 2 ∧ compactWeylCharacter d 0 = 2 := by
  intro d
  have hdim : weylDimRat d = 2 := by rw [weylDimRat_fin_two]; dsimp only [d]; norm_num
  exact ⟨by dsimp only [hcInfChar, d]; norm_num, by dsimp only [hcInfChar, d]; norm_num,
    (isHalfIntegralInfChar_hcInfChar_iff (by omega) d).mpr ⟨1, rfl⟩, hdim,
    by rw [compactWeylCharacter_zero_eq_weylDimRat, hdim]; norm_num⟩

/-- **Concrete $\mathrm{U}(3)$ adjoint representation** $d = (2, 1, 0)$:
$L$-algebraic `hcInfChar d = (3, 1, -1)`, $\dim = 8$, and $\chi_{(2, 1, 0)}(0) = 8$. -/
theorem concrete_u3_adjoint_weight :
    let d : TauCeti.DominantWeight 3 :=
      ⟨![2, 1, 0], fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩
    hcInfChar d 0 = 3 ∧ hcInfChar d 1 = 1 ∧ hcInfChar d 2 = -1 ∧
      IsLAlgebraicInfChar (hcInfChar d) ∧
      weylDimRat d = 8 ∧ compactWeylCharacter d 0 = 8 := by
  intro d
  have hdim : weylDimRat d = 8 := by rw [weylDimRat_fin_three]; dsimp only [d]; norm_num
  exact ⟨by dsimp only [hcInfChar, d]; norm_num, by dsimp only [hcInfChar, d]; norm_num,
    by dsimp only [hcInfChar, d]; norm_num,
    (isLAlgebraicInfChar_hcInfChar_iff (by omega) d).mpr ⟨1, rfl⟩, hdim,
    by rw [compactWeylCharacter_zero_eq_weylDimRat, hdim]; norm_num⟩

/-- **Concrete $\mathrm{U}(4) \to \mathrm{U}(2) \times \mathrm{U}(1) \times \mathrm{U}(1)$
Adams–Johnson Packet Realization**: $m = (2, 1, 1)$ has $12$ block shuffles, parity shifts
$(1, 3/2, 3/2)$, vanishing alternating sign sum $0$, and explicit extracted weights at $d = 0$
for the identity shuffle ($+1$) and transposition $(1\;2)$ ($-1$). -/
theorem concrete_u4_two_one_one_adamsJohnson :
    let m : Fin 3 → ℕ := ![2, 1, 1]
    adamsJohnsonPacketSize m = 12 ∧ arthurBlockParityShift m 0 = 1 ∧
      arthurBlockParityShift m 1 = 3 / 2 ∧ arthurBlockParityShift m 2 = 3 / 2 ∧
      (∑ w ∈ blockShuffleFinset m, adamsJohnsonSign (m := m) w) = 0 ∧
      (blockShuffleWeight (m := m) 0 1 (isBlockShuffle_one m) 0).1 = ![0, 0] ∧
      (blockShuffleWeight (m := m) 0 1 (isBlockShuffle_one m) 1).1 = ![-2] ∧
      (blockShuffleWeight (m := m) 0 1 (isBlockShuffle_one m) 2).1 = ![-3] ∧
      ∃ (w₁ : Equiv.Perm (Fin (∑ a : Fin 3, m a))) (hw₁ : IsBlockShuffle m w₁),
        adamsJohnsonSign (m := m) w₁ = -1 ∧
          (blockShuffleWeight (m := m) 0 w₁ hw₁ 0).1 = ![0, -1] ∧
          (blockShuffleWeight (m := m) 0 w₁ hw₁ 1).1 = ![-1] ∧
          (blockShuffleWeight (m := m) 0 w₁ hw₁ 2).1 = ![-3] := by
  intro m
  have hsum : ∑ a : Fin 3, m a = 4 := by rw [Fin.sum_univ_three]; simp [m]
  have hprod : ∏ a : Fin 3, (m a).factorial = 2 := by rw [Fin.prod_univ_three]; simp [m]
  have hcard : adamsJohnsonPacketSize m = 12 := by
    have hmul := adamsJohnsonPacketSize_mul_prod_factorial m
    rw [hsum, hprod] at hmul; norm_num [Nat.factorial] at hmul; omega
  have hcross : (∑ a : Fin 3, ∑ b ∈ Finset.Ioi a, m a * m b) = 5 := by
    rw [Fin.sum_univ_three,
      show Finset.Ioi (0 : Fin 3) = {1, 2} from by ext j; fin_cases j <;> simp,
      show Finset.Ioi (1 : Fin 3) = {2} from by ext j; fin_cases j <;> simp,
      show Finset.Ioi (2 : Fin 3) = ∅ from by ext j; fin_cases j <;> simp]
    simp [m]
  let idx0 : Fin (∑ a : Fin 3, m a) := finSigmaFinEquiv ⟨0, ⟨0, by simp [m]⟩⟩
  let idx1 : Fin (∑ a : Fin 3, m a) := finSigmaFinEquiv ⟨0, ⟨1, by simp [m]⟩⟩
  let idx2 : Fin (∑ a : Fin 3, m a) := finSigmaFinEquiv ⟨1, ⟨0, by simp [m]⟩⟩
  let idx3 : Fin (∑ a : Fin 3, m a) := finSigmaFinEquiv ⟨2, ⟨0, by simp [m]⟩⟩
  have hv0 : idx0.1 = 0 := by simp [idx0, finSigmaFinEquiv_apply, m]
  have hv1 : idx1.1 = 1 := by simp [idx1, finSigmaFinEquiv_apply, m]
  have hv2 : idx2.1 = 2 := by simp [idx2, finSigmaFinEquiv_apply, m]
  have hv3 : idx3.1 = 3 := by simp [idx3, finSigmaFinEquiv_apply, Fin.sum_univ_two, m]
  let w₁ : Equiv.Perm (Fin (∑ a : Fin 3, m a)) := Equiv.swap idx1 idx2
  have hne : ∀ x y : Fin (∑ a : Fin 3, m a), x.1 ≠ y.1 → x ≠ y := fun _ _ h h' ↦ h (congrArg _ h')
  have hw₁_0 : w₁ idx0 = idx0 := Equiv.swap_apply_of_ne_of_ne
    (hne _ _ (by omega)) (hne _ _ (by omega))
  have hw₁_1 : w₁ idx1 = idx2 := Equiv.swap_apply_left idx1 idx2
  have hw₁_2 : w₁ idx2 = idx1 := Equiv.swap_apply_right idx1 idx2
  have hw₁_3 : w₁ idx3 = idx3 := Equiv.swap_apply_of_ne_of_ne
    (hne _ _ (by omega)) (hne _ _ (by omega))
  have hw₁ : IsBlockShuffle m w₁ := fun a j₁ j₂ hj ↦ by
    fin_cases a
    · fin_cases j₁ <;> fin_cases j₂
      · exact (lt_irrefl _ hj).elim
      · change (w₁ idx0).1 < (w₁ idx1).1; rw [hw₁_0, hw₁_1, hv0, hv2]; omega
      · exact (not_lt_of_ge (by simp : (0 : Fin 2) ≤ 1) hj).elim
      · exact (lt_irrefl _ hj).elim
    · fin_cases j₁; fin_cases j₂; exact (lt_irrefl _ hj).elim
    · fin_cases j₁; fin_cases j₂; exact (lt_irrefl _ hj).elim
  have hsh : ∀ k : Fin 3, arthurBlockParityShift m k = (4 - (m k : ℚ)) / 2 := fun k ↦ by
    dsimp only [arthurBlockParityShift]; rw [hsum]; norm_num
  refine ⟨hcard, by rw [hsh]; simp [m]; norm_num, by rw [hsh]; simp [m]; norm_num,
    by rw [hsh]; simp [m]; norm_num,
    sum_adamsJohnsonSign_eq_zero_of_odd_cross (by rw [hcross]; exact ⟨2, rfl⟩),
    funext fun j ↦ by fin_cases j <;>
      [exact (by change (0 : ℤ) + 0 - (idx0.1 : ℤ) = 0; rw [hv0]; norm_num);
       exact (by change (0 : ℤ) + 1 - (idx1.1 : ℤ) = 0; rw [hv1]; norm_num)],
    funext fun j ↦ by fin_cases j; change (0 : ℤ) + 0 - (idx2.1 : ℤ) = -2; rw [hv2]; norm_num,
    funext fun j ↦ by fin_cases j; change (0 : ℤ) + 0 - (idx3.1 : ℤ) = -3; rw [hv3]; norm_num,
    w₁, hw₁, by dsimp only [adamsJohnsonSign, w₁]
                rw [Equiv.Perm.sign_swap (hne _ _ (by omega))]; rfl,
    funext fun j ↦ by fin_cases j <;>
      [exact (by change (0 : ℤ) + 0 - ((w₁ idx0).1 : ℤ) = 0; rw [hw₁_0, hv0]; norm_num);
       exact (by change (0 : ℤ) + 1 - ((w₁ idx1).1 : ℤ) = -1; rw [hw₁_1, hv2]; norm_num)],
    funext fun j ↦ by
      fin_cases j; change (0 : ℤ) + 0 - ((w₁ idx2).1 : ℤ) = -1; rw [hw₁_2, hv1]; norm_num,
    funext fun j ↦ by
      fin_cases j; change (0 : ℤ) + 0 - ((w₁ idx3).1 : ℤ) = -3; rw [hw₁_3, hv3]; norm_num⟩

/-- **Concrete $\mathrm{U}(3) \to \mathrm{U}(2) \times \mathrm{U}(1)$ Realization**. -/
theorem concrete_u3_two_one_adamsJohnson :
    let m : Fin 2 → ℕ := ![2, 1]
    adamsJohnsonPacketSize m = 3 ∧ arthurBlockParityShift m 0 = 1 / 2 ∧
      arthurBlockParityShift m 1 = 1 := by
  intro m; have hsum : ∑ a : Fin 2, m a = 3 := by rw [Fin.sum_univ_two]; simp [m]
  have hmul := adamsJohnsonPacketSize_mul_prod_factorial m
  rw [hsum, show ∏ a : Fin 2, (m a).factorial = 2 from by rw [Fin.prod_univ_two]; simp [m]] at hmul
  norm_num [Nat.factorial] at hmul
  exact ⟨by omega, by dsimp only [arthurBlockParityShift]; rw [hsum]; simp [m]; norm_num,
    by dsimp only [arthurBlockParityShift]; rw [hsum]; simp [m]; norm_num⟩

/-- **Sharpness Counterexample #1 (Parity Dichotomy)**: at $n = 2$, `hcInfChar 0 = (1/2, -1/2)`
fails integrality (`¬ IsLAlgebraicInfChar`); at $n = 3$, `hcInfChar 0` fails half-integrality. -/
theorem exists_even_rank_hcInfChar_not_int :
    Even (2 : ℕ) ∧ hcInfChar (0 : TauCeti.DominantWeight 2) 0 = 1 / 2 ∧
      hcInfChar (0 : TauCeti.DominantWeight 2) 1 = -1 / 2 ∧
      hcInfChar (0 : TauCeti.DominantWeight 2) 0 ∉ Set.range (Int.cast : ℤ → ℚ) ∧
      hcInfChar (0 : TauCeti.DominantWeight 2) 1 ∉ Set.range (Int.cast : ℤ → ℚ) ∧
      ¬ IsLAlgebraicInfChar (hcInfChar (0 : TauCeti.DominantWeight 2)) ∧
      ¬ IsHalfIntegralInfChar (hcInfChar (0 : TauCeti.DominantWeight 3)) := by
  have hnot : ∀ k : Fin 2,
      hcInfChar (0 : TauCeti.DominantWeight 2) k ∉ Set.range (Int.cast : ℤ → ℚ) := fun k ↦ by
    rw [hcInfChar_mem_range_intCast_iff]; exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩
  exact ⟨⟨1, rfl⟩, by rw [hcInfChar_zero]; norm_num, by rw [hcInfChar_zero]; norm_num, hnot 0,
    hnot 1, fun h ↦ hnot 0 (h 0), fun h ↦ (Nat.not_even_iff_odd.mpr ⟨1, rfl⟩)
      ((isHalfIntegralInfChar_hcInfChar_iff (by omega) (0 : TauCeti.DominantWeight 3)).mp h)⟩

/-- **Sharpness Counterexample #2 (Necessity of the Half-Integer Parity Shift on
$\mathrm{U}(3) \to \mathrm{U}(2) \times \mathrm{U}(1)$)**: $\delta_0 = 1/2 \notin \mathbb{Z}$, and
without it NO $d_0 \in \mathrm{DominantWeight}\,2$ can match any coordinate of `hcInfChar d` for
ANY $d \in \mathrm{DominantWeight}\,3$. -/
theorem not_untwisted_hcInfChar_match_three_to_two_one :
    arthurBlockParityShift ![2, 1] 0 ∉ Set.range (Int.cast : ℤ → ℚ) ∧
      ∀ (d : TauCeti.DominantWeight 3) (d₀ : TauCeti.DominantWeight 2) (i : Fin 2) (k : Fin 3),
        hcInfChar d₀ i ≠ hcInfChar d k := by
  refine ⟨?_, fun d d₀ i k h ↦ (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩)
    ((hcInfChar_mem_range_intCast_iff d₀ i).mp
      (by rw [h, hcInfChar_mem_range_intCast_iff]; exact ⟨1, rfl⟩))⟩
  rw [arthurBlockParityShift_mem_range_intCast_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  intro hmod; have : (2 + 1) % 2 = 2 % 2 := hmod; omega

/-- **Sharpness Counterexample #3 (Necessity of `IsBlockShuffle` for Dominance)**: on
$m = (2, 1)$ at $d = 0$, swapping positions $0$ and $1$ violates `IsBlockShuffle ![2, 1]` and
yields the non-antitone sequence $(-1, 1)$ on block $0$. -/
theorem exists_nonBlockShuffle_fails_antitone :
    let m : Fin 2 → ℕ := ![2, 1]
    let j0 : Fin (m 0) := ⟨0, by simp [m]⟩
    let j1 : Fin (m 0) := ⟨1, by simp [m]⟩
    let p0 : Fin (∑ a : Fin 2, m a) := finSigmaFinEquiv ⟨0, j0⟩
    let p1 : Fin (∑ a : Fin 2, m a) := finSigmaFinEquiv ⟨0, j1⟩
    let w : Equiv.Perm (Fin (∑ a : Fin 2, m a)) := Equiv.swap p0 p1
    ¬ IsBlockShuffle m w ∧
      ¬ Antitone (fun j : Fin (m 0) ↦
        (0 : TauCeti.DominantWeight (∑ a : Fin 2, m a)).1 (w (finSigmaFinEquiv ⟨0, j⟩)) +
          (j.1 : ℤ) - ((w (finSigmaFinEquiv ⟨0, j⟩)).1 : ℤ)) := by
  intro m j0 j1 p0 p1 w
  have hp0 : p0.1 = 0 := by simp [p0, j0, finSigmaFinEquiv_apply, m]
  have hp1 : p1.1 = 1 := by simp [p1, j1, finSigmaFinEquiv_apply, m]
  have hlt01 : j0 < j1 := by simp [j0, j1, Fin.lt_def]
  refine ⟨fun hw ↦ ?_, fun hanti ↦ ?_⟩
  · have hlt : (w p0).1 < (w p1).1 := hw 0 hlt01
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hp0, hp1] at hlt; omega
  · have hle := hanti (le_of_lt hlt01)
    change (0 : ℤ) + (j1.1 : ℤ) - ((w p1).1 : ℤ) ≤ (0 : ℤ) + (j0.1 : ℤ) - ((w p0).1 : ℤ) at hle
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hp0, hp1] at hle; dsimp only [j0, j1] at hle
    omega

end ConcreteRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
