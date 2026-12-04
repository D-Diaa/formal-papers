module

public import PaperLib.Analysis.DiscreteMarcinkiewicz.CircularMetric

import Mathlib.Data.Nat.Log

/-!
# Symmetric Representatives and Canonical Dyadic Frequency Blocks on `ZMod (2 * L)`

Constructs the canonical symmetric integer frequency interval $I_L = [-L + 1, L] \cap \mathbb{Z}$,
its bijection with $\mathbb{Z}/(2L)\mathbb{Z}$ via `ZMod.symmRep`, and the dyadic frequency
partition $D(\ell) \cap I_L$ (`ZMod.dyadicBlock`) matching `lp37.tex:1496–1500`:

* $\ell = 0$: $D(0) \cap I_L = \{0\} \cap I_L$,
* $\ell > 0$: $D(\ell) \cap I_L = [2^{\ell - 1}, 2^\ell - 1] \cap I_L$,
* $\ell < 0$: $D(\ell) \cap I_L = [-2^{|\ell|} + 1, -2^{|\ell| - 1}] \cap I_L$.

Each nonempty dyadic block is a contiguous integer interval mapping order-preservingly modulo $2L$
onto a single non-wrapping interval `[dyadicBlockLo L ℓ, dyadicBlockHi L ℓ]` inside
$[0, 2L - 1]$.

## Main declarations

* `ZMod.symmInterval`, `ZMod.symmRep`, `ZMod.symmRep_mem_symmInterval`, `ZMod.intCast_symmRep`,
  `ZMod.val_intCast_of_mem_symmInterval`, `ZMod.symmRep_intCast`, `ZMod.symmRep_injective`,
  `ZMod.circDistNat_eq_natAbs_symmRep`: bijection between $I_L$ and `ZMod (2 * L)`.
* `ZMod.dyadicBlock`, `ZMod.dyadicBlock_nonempty_iff`, `ZMod.activeDyadicIndices`,
  `ZMod.mem_activeDyadicIndices_iff`, `ZMod.disjoint_dyadicBlock`,
  `ZMod.biUnion_dyadicBlock_eq_symmInterval`: canonical dyadic partition of $I_L$.
* `ZMod.dyadicBlockLo`, `ZMod.dyadicBlockHi`, `ZMod.dyadicBlockLo_le_hi_and_lt`,
  `ZMod.mem_dyadicBlock_iff_val_mem_Icc`, `ZMod.existsUnique_activeDyadic_of_zmod`,
  `ZMod.val_le_val_iff_of_mem_dyadicBlock`, `ZMod.dyadicBlock_eq_Icc_min_max`:
  order-preserving modular endpoints for each active dyadic block.
-/

public section

open scoped BigOperators ZMod

namespace ZMod

/-! ### 1. Symmetric Interval Representatives on `ZMod (2 * L)` -/

section SymmInterval

/-- The symmetric integer frequency interval $I_L = [-L + 1, L] \cap \mathbb{Z}$. -/
def symmInterval (L : ℕ) : Finset ℤ := Finset.Icc (-(L : ℤ) + 1) (L : ℤ)

/-- Definitional formula for `ZMod.symmInterval`. -/
theorem symmInterval_def (L : ℕ) :
    symmInterval L = Finset.Icc (-(L : ℤ) + 1) (L : ℤ) := by rfl

@[simp, grind =]
theorem mem_symmInterval_iff (L : ℕ) (ν : ℤ) :
    ν ∈ symmInterval L ↔ -(L : ℤ) + 1 ≤ ν ∧ ν ≤ (L : ℤ) := by
  simp [symmInterval_def]

/-- Canonical symmetric representative in $I_L = [-L + 1, L]$ of an element of `ZMod (2 * L)`. -/
def symmRep (L : ℕ) (x : ZMod (2 * L)) : ℤ :=
  if x.val ≤ L then (x.val : ℤ) else (x.val : ℤ) - (2 * L : ℤ)

/-- Definitional formula for `ZMod.symmRep`. -/
theorem symmRep_def (L : ℕ) (x : ZMod (2 * L)) :
    symmRep L x = if x.val ≤ L then (x.val : ℤ) else (x.val : ℤ) - (2 * L : ℤ) := by rfl

theorem symmRep_mem_symmInterval {L : ℕ} (hL : 1 ≤ L) (x : ZMod (2 * L)) :
    symmRep L x ∈ symmInterval L := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hlt : x.val < 2 * L := x.val_lt
  rw [symmRep_def, mem_symmInterval_iff]
  split_ifs <;> omega

@[simp]
theorem intCast_symmRep (L : ℕ) [NeZero (2 * L)] (x : ZMod (2 * L)) :
    ((symmRep L x : ℤ) : ZMod (2 * L)) = x := by
  rw [symmRep_def]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h2 : ((2 * L : ℤ) : ZMod (2 * L)) = 0 := by
      rw [show (2 * L : ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
        ZMod.natCast_self]
    rw [h2, sub_zero]

theorem val_intCast_of_mem_symmInterval {L : ℕ} {ν : ℤ} (hν : ν ∈ symmInterval L) :
    ((ν : ZMod (2 * L)).val : ℤ) = if 0 ≤ ν then ν else ν + (2 * L : ℤ) := by
  rw [mem_symmInterval_iff] at hν
  have : NeZero (2 * L) := ⟨by omega⟩
  split_ifs with h0
  · lift ν to ℕ using h0
    rw [Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
  · have hpos : 0 ≤ ν + (2 * L : ℤ) := by omega
    have hcast : (ν : ZMod (2 * L)) = ((ν + (2 * L : ℤ)).toNat : ZMod (2 * L)) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos, Int.cast_add]
      have h2 : ((2 * L : ℤ) : ZMod (2 * L)) = 0 := by
        rw [show (2 * L : ℤ) = ((2 * L : ℕ) : ℤ) by push_cast; ring, Int.cast_natCast,
          ZMod.natCast_self]
      rw [h2, add_zero]
    rw [hcast, ZMod.val_natCast_of_lt (by omega), Int.toNat_of_nonneg hpos]

theorem symmRep_intCast {L : ℕ} {ν : ℤ} (hν : ν ∈ symmInterval L) :
    symmRep L (ν : ZMod (2 * L)) = ν := by
  have hv := val_intCast_of_mem_symmInterval hν
  rw [mem_symmInterval_iff] at hν
  rw [symmRep_def]
  split_ifs at hv ⊢ <;> omega

theorem symmRep_injective {L : ℕ} (hL : 1 ≤ L) : Function.Injective (symmRep L) := by
  have : NeZero (2 * L) := ⟨by omega⟩
  intro x y h
  have := congrArg (Int.cast (R := ZMod (2 * L))) h
  rwa [intCast_symmRep, intCast_symmRep] at this

theorem circDistNat_eq_natAbs_symmRep {L : ℕ} (hL : 1 ≤ L) (x : ZMod (2 * L)) :
    circDistNat (2 * L) x = (symmRep L x).natAbs := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hlt : x.val < 2 * L := x.val_lt
  rw [circDistNat_def, symmRep_def]
  split_ifs <;> omega

theorem intCast_symmInterval_injOn (L : ℕ) :
    Set.InjOn (Int.cast : ℤ → ZMod (2 * L)) (symmInterval L) := by
  intro a ha b hb hab
  have ha' := symmRep_intCast (L := L) ha
  have hb' := symmRep_intCast (L := L) hb
  rw [hab] at ha'
  exact ha'.symm.trans hb'

end SymmInterval

/-! ### 2. Canonical Dyadic Blocks and Active Indices -/

section DyadicBlocks

/-- Canonical integer dyadic block $D(\ell) \cap I_L$:
* $\ell = 0$: $\{0\} \cap I_L$,
* $\ell > 0$ ($n = \ell$): $[2^{n-1}, 2^n - 1] \cap I_L$,
* $\ell < 0$ ($n = -\ell$): $[-2^n + 1, -2^{n-1}] \cap I_L$. -/
def dyadicBlock (L : ℕ) (ℓ : ℤ) : Finset ℤ :=
  if ℓ = 0 then {0} ∩ symmInterval L
  else if 0 < ℓ then
    let n := ℓ.toNat
    Finset.Icc ((2 : ℤ) ^ (n - 1)) ((2 : ℤ) ^ n - 1) ∩ symmInterval L
  else
    let n := (-ℓ).toNat
    Finset.Icc (-(2 : ℤ) ^ n + 1) (-(2 : ℤ) ^ (n - 1)) ∩ symmInterval L

/-- Definitional formula for `ZMod.dyadicBlock`. -/
theorem dyadicBlock_def (L : ℕ) (ℓ : ℤ) :
    dyadicBlock L ℓ =
      if ℓ = 0 then {0} ∩ symmInterval L
      else if 0 < ℓ then
        Finset.Icc ((2 : ℤ) ^ (ℓ.toNat - 1)) ((2 : ℤ) ^ ℓ.toNat - 1) ∩ symmInterval L
      else
        Finset.Icc (-(2 : ℤ) ^ (-ℓ).toNat + 1) (-(2 : ℤ) ^ ((-ℓ).toNat - 1)) ∩ symmInterval L := by
  rfl

theorem dyadicBlock_subset_symmInterval (L : ℕ) (ℓ : ℤ) :
    dyadicBlock L ℓ ⊆ symmInterval L := by
  rw [dyadicBlock_def]; split_ifs <;> exact Finset.inter_subset_right

@[simp]
theorem dyadicBlock_zero_of_pos {L : ℕ} (hL : 1 ≤ L) :
    dyadicBlock L 0 = {0} := by
  ext ν
  simp only [dyadicBlock_def, ↓reduceIte, Finset.mem_inter, Finset.mem_singleton,
    mem_symmInterval_iff, and_iff_left_iff_imp]
  rintro rfl; omega

theorem dyadicBlock_eq_Icc_of_pos (L : ℕ) {ℓ : ℤ} (hℓ : 0 < ℓ) :
    dyadicBlock L ℓ = Finset.Icc ((2 : ℤ) ^ (ℓ.toNat - 1)) (min ((2 : ℤ) ^ ℓ.toNat - 1) L) := by
  ext ν
  simp only [dyadicBlock_def, hℓ.ne', ↓reduceIte, hℓ, Finset.mem_inter, Finset.mem_Icc,
    mem_symmInterval_iff, le_min_iff]
  have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.toNat - 1) := one_le_pow₀ (by norm_num)
  constructor <;> intro h <;> omega

theorem dyadicBlock_eq_Icc_of_neg (L : ℕ) {ℓ : ℤ} (hℓ : ℓ < 0) :
    dyadicBlock L ℓ =
      Finset.Icc (max (-(2 : ℤ) ^ (-ℓ).toNat + 1) (-(L : ℤ) + 1))
        (-(2 : ℤ) ^ ((-ℓ).toNat - 1)) := by
  ext ν
  simp only [dyadicBlock_def, hℓ.ne, ↓reduceIte, not_lt.mpr hℓ.le, Finset.mem_inter,
    Finset.mem_Icc, mem_symmInterval_iff, max_le_iff]
  have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ ((-ℓ).toNat - 1) := one_le_pow₀ (by norm_num)
  constructor <;> intro h <;> omega

theorem mem_dyadicBlock_iff_pos {L : ℕ} {ℓ ν : ℤ} (hℓ : 0 < ℓ) :
    ν ∈ dyadicBlock L ℓ ↔
      (2 : ℤ) ^ (ℓ.toNat - 1) ≤ ν ∧ ν ≤ (2 : ℤ) ^ ℓ.toNat - 1 ∧ ν ∈ symmInterval L := by
  simp [dyadicBlock_def, hℓ.ne', hℓ, and_assoc]

theorem mem_dyadicBlock_iff_neg {L : ℕ} {ℓ ν : ℤ} (hℓ : ℓ < 0) :
    ν ∈ dyadicBlock L ℓ ↔
      -(2 : ℤ) ^ (-ℓ).toNat + 1 ≤ ν ∧ ν ≤ -(2 : ℤ) ^ ((-ℓ).toNat - 1) ∧ ν ∈ symmInterval L := by
  simp [dyadicBlock_def, hℓ.ne, not_lt.mpr hℓ.le, and_assoc]

theorem natAbs_bounds_of_mem_dyadicBlock {L : ℕ} {ℓ ν : ℤ} (hν : ν ∈ dyadicBlock L ℓ) :
    (ℓ = 0 ∧ ν = 0) ∨
      (1 ≤ ℓ.natAbs ∧ 2 ^ (ℓ.natAbs - 1) ≤ ν.natAbs ∧ ν.natAbs < 2 ^ ℓ.natAbs) := by
  rcases lt_trichotomy ℓ 0 with hneg | rfl | hpos
  · right
    rw [mem_dyadicBlock_iff_neg hneg] at hν
    have hn : (-ℓ).toNat = ℓ.natAbs := by omega
    rw [hn] at hν
    have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.natAbs - 1) := one_le_pow₀ (by norm_num)
    have h1 : (2 : ℤ) ^ (ℓ.natAbs - 1) ≤ -ν := by omega
    have h2 : -ν < (2 : ℤ) ^ ℓ.natAbs := by omega
    have hcast : (-ν : ℤ) = (ν.natAbs : ℤ) := by omega
    rw [hcast] at h1 h2
    exact ⟨by omega, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · left
    rw [dyadicBlock_def] at hν
    simp only [↓reduceIte, Finset.mem_inter, Finset.mem_singleton] at hν
    exact ⟨rfl, hν.1⟩
  · right
    rw [mem_dyadicBlock_iff_pos hpos] at hν
    have hn : ℓ.toNat = ℓ.natAbs := by omega
    rw [hn] at hν
    have hpow1 : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.natAbs - 1) := one_le_pow₀ (by norm_num)
    have h1 : (2 : ℤ) ^ (ℓ.natAbs - 1) ≤ ν := by omega
    have h2 : ν < (2 : ℤ) ^ ℓ.natAbs := by omega
    have hcast : ν = (ν.natAbs : ℤ) := by omega
    rw [hcast] at h1 h2
    exact ⟨by omega, by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma two_pow_pred_le_sub_one_nat {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ 2 ^ n - 1 := by
  have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ 2 (by norm_num)
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

private lemma two_pow_pred_le_sub_one_int {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℤ) ^ (n - 1) ≤ (2 : ℤ) ^ n - 1 := by
  have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (n - 1) := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  omega

theorem dyadicBlock_nonempty_iff {L : ℕ} (hL : 1 ≤ L) (ℓ : ℤ) :
    (dyadicBlock L ℓ).Nonempty ↔
      ℓ = 0 ∨ (0 < ℓ ∧ 2 ^ (ℓ.natAbs - 1) ≤ L) ∨ (ℓ < 0 ∧ 2 ^ (ℓ.natAbs - 1) ≤ L - 1) := by
  rcases lt_trichotomy ℓ 0 with hneg | rfl | hpos
  · constructor
    · rintro ⟨ν, hν⟩
      right; right; refine ⟨hneg, ?_⟩
      rw [mem_dyadicBlock_iff_neg hneg] at hν
      have hn : (-ℓ).toNat = ℓ.natAbs := by omega
      rw [hn, mem_symmInterval_iff] at hν
      have hcast : ((2 ^ (ℓ.natAbs - 1) : ℕ) : ℤ) ≤ ((L - 1 : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast hcast
    · rintro (h0 | ⟨hp, _⟩ | ⟨_, hle⟩)
      · omega
      · omega
      · refine ⟨-(2 : ℤ) ^ ((-ℓ).toNat - 1), ?_⟩
        rw [mem_dyadicBlock_iff_neg hneg, mem_symmInterval_iff]
        have hn : (-ℓ).toNat = ℓ.natAbs := by omega
        rw [hn]
        have h1 : (2 : ℤ) ^ (ℓ.natAbs - 1) ≤ (2 : ℤ) ^ ℓ.natAbs - 1 :=
          two_pow_pred_le_sub_one_int (by omega)
        have h2 : (2 : ℤ) ^ (ℓ.natAbs - 1) ≤ ((L - 1 : ℕ) : ℤ) := by exact_mod_cast hle
        have h3 : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.natAbs - 1) := one_le_pow₀ (by norm_num)
        omega
  · simp [dyadicBlock_zero_of_pos hL]
  · constructor
    · rintro ⟨ν, hν⟩
      right; left; refine ⟨hpos, ?_⟩
      rw [mem_dyadicBlock_iff_pos hpos] at hν
      have hn : ℓ.toNat = ℓ.natAbs := by omega
      rw [hn, mem_symmInterval_iff] at hν
      have hcast : ((2 ^ (ℓ.natAbs - 1) : ℕ) : ℤ) ≤ (L : ℤ) := by push_cast; omega
      exact_mod_cast hcast
    · rintro (h0 | ⟨_, hle⟩ | ⟨hn, _⟩)
      · omega
      · refine ⟨(2 : ℤ) ^ (ℓ.toNat - 1), ?_⟩
        rw [mem_dyadicBlock_iff_pos hpos, mem_symmInterval_iff]
        have hn : ℓ.toNat = ℓ.natAbs := by omega
        rw [hn]
        have h1 : (2 : ℤ) ^ (ℓ.natAbs - 1) ≤ (2 : ℤ) ^ ℓ.natAbs - 1 :=
          two_pow_pred_le_sub_one_int (by omega)
        have h2 : (2 : ℤ) ^ (ℓ.natAbs - 1) ≤ (L : ℤ) := by exact_mod_cast hle
        have h3 : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.natAbs - 1) := one_le_pow₀ (by norm_num)
        omega
      · omega

/-- The finite set of dyadic indices $\ell \in \mathbb{Z}$ for which
$D(\ell) \cap I_L \ne \emptyset$. -/
def activeDyadicIndices (L : ℕ) : Finset ℤ :=
  (Finset.Icc (-((Nat.log 2 L + 1 : ℕ) : ℤ)) ((Nat.log 2 L + 1 : ℕ) : ℤ)).filter
    fun ℓ ↦ (dyadicBlock L ℓ).Nonempty

/-- Definitional formula for `ZMod.activeDyadicIndices`. -/
theorem activeDyadicIndices_def (L : ℕ) :
    activeDyadicIndices L =
      (Finset.Icc (-((Nat.log 2 L + 1 : ℕ) : ℤ)) ((Nat.log 2 L + 1 : ℕ) : ℤ)).filter
        fun ℓ ↦ (dyadicBlock L ℓ).Nonempty := by rfl

theorem mem_activeDyadicIndices_iff (L : ℕ) (ℓ : ℤ) :
    ℓ ∈ activeDyadicIndices L ↔ (dyadicBlock L ℓ).Nonempty := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, h⟩
    by_cases hL : L = 0
    · subst hL
      rcases h with ⟨ν, hν⟩
      have := dyadicBlock_subset_symmInterval 0 ℓ hν
      rw [mem_symmInterval_iff] at this; omega
    · have hL1 : 1 ≤ L := by omega
      have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
      rcases (dyadicBlock_nonempty_iff hL1 ℓ).mp h with rfl | ⟨_, hle⟩ | ⟨_, hle⟩
      · omega
      · have hle' : ℓ.natAbs - 1 ≤ Nat.log 2 L := by
          by_contra hgt; push Not at hgt
          have : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ (ℓ.natAbs - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega
      · have hle' : ℓ.natAbs - 1 ≤ Nat.log 2 L := by
          by_contra hgt; push Not at hgt
          have : 2 ^ (Nat.log 2 L + 1) ≤ 2 ^ (ℓ.natAbs - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega

theorem zero_mem_activeDyadicIndices {L : ℕ} (hL : 1 ≤ L) :
    (0 : ℤ) ∈ activeDyadicIndices L := by
  rw [mem_activeDyadicIndices_iff, dyadicBlock_zero_of_pos hL]
  exact Finset.singleton_nonempty 0

theorem activeDyadicIndices_nonempty {L : ℕ} (hL : 1 ≤ L) :
    (activeDyadicIndices L).Nonempty :=
  ⟨0, zero_mem_activeDyadicIndices hL⟩

theorem natAbs_le_of_mem_activeDyadicIndices {L : ℕ} {ℓ : ℤ}
    (hℓ : ℓ ∈ activeDyadicIndices L) :
    ℓ.natAbs ≤ Nat.log 2 L + 1 := by
  have hmem := (Finset.mem_filter.mp hℓ).1
  rw [Finset.mem_Icc] at hmem
  omega

/-- Distinct dyadic blocks $D(\ell_1) \cap I_L$ and $D(\ell_2) \cap I_L$ are pairwise disjoint. -/
theorem disjoint_dyadicBlock (L : ℕ) {ℓ₁ ℓ₂ : ℤ} (h : ℓ₁ ≠ ℓ₂) :
    Disjoint (dyadicBlock L ℓ₁) (dyadicBlock L ℓ₂) := by
  refine Finset.disjoint_left.mpr fun ν h1 h2 ↦ h ?_
  have hsgn : ∀ {ℓ : ℤ}, ν ∈ dyadicBlock L ℓ →
      (ℓ = 0 ↔ ν = 0) ∧ (0 < ℓ ↔ 0 < ν) ∧ (ℓ < 0 ↔ ν < 0) := by
    intro ℓ hν
    rcases lt_trichotomy ℓ 0 with hn | rfl | hp
    · rw [mem_dyadicBlock_iff_neg hn] at hν
      have : (1 : ℤ) ≤ (2 : ℤ) ^ ((-ℓ).toNat - 1) := one_le_pow₀ (by norm_num)
      omega
    · rw [dyadicBlock_def] at hν; simp only [↓reduceIte, Finset.mem_inter,
        Finset.mem_singleton] at hν; omega
    · rw [mem_dyadicBlock_iff_pos hp] at hν
      have : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.toNat - 1) := one_le_pow₀ (by norm_num)
      omega
  have h1' := natAbs_bounds_of_mem_dyadicBlock h1
  have h2' := natAbs_bounds_of_mem_dyadicBlock h2
  have s1 := hsgn h1; have s2 := hsgn h2
  rcases h1' with ⟨rfl, rfl⟩ | ⟨hn1, ha1, hb1⟩
  · omega
  · rcases h2' with ⟨rfl, rfl⟩ | ⟨hn2, ha2, hb2⟩
    · omega
    · have heq : ℓ₁.natAbs = ℓ₂.natAbs := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : 2 ^ ℓ₁.natAbs ≤ 2 ^ (ℓ₂.natAbs - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · have : 2 ^ ℓ₂.natAbs ≤ 2 ^ (ℓ₁.natAbs - 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      omega

/-- The active dyadic blocks form a disjoint partition of $I_L = [-L+1, L]$. -/
theorem biUnion_dyadicBlock_eq_symmInterval (L : ℕ) :
    (activeDyadicIndices L).biUnion (dyadicBlock L) = symmInterval L := by
  ext ν
  simp only [Finset.mem_biUnion, mem_activeDyadicIndices_iff]
  constructor
  · rintro ⟨ℓ, _, hν⟩; exact dyadicBlock_subset_symmInterval L ℓ hν
  · intro hν
    rcases lt_trichotomy ν 0 with hneg | rfl | hpos
    · let n : ℕ := Nat.log 2 ν.natAbs + 1
      refine ⟨-(n : ℤ), ⟨ν, ?_⟩, ?_⟩
      all_goals
        rw [mem_dyadicBlock_iff_neg (by omega)]
        have hn : (-(-(n : ℤ))).toNat = n := by omega
        rw [hn]
        have hlo : 2 ^ (n - 1) ≤ ν.natAbs := by
          simpa [n] using Nat.pow_log_le_self 2 (by omega)
        have hhi : ν.natAbs < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) ν.natAbs
        have hlo' : ((2 ^ (n - 1) : ℕ) : ℤ) ≤ -ν := by
          have : (ν.natAbs : ℤ) = -ν := by omega
          rw [← this]; exact_mod_cast hlo
        have hhi' : -ν < ((2 ^ n : ℕ) : ℤ) := by
          have : (ν.natAbs : ℤ) = -ν := by omega
          rw [← this]; exact_mod_cast hhi
        push_cast at hlo' hhi'
        exact ⟨by omega, by omega, hν⟩
    · refine ⟨0, ⟨0, ?_⟩, ?_⟩
      all_goals simp [dyadicBlock_def, hν]
    · let n : ℕ := Nat.log 2 ν.natAbs + 1
      refine ⟨(n : ℤ), ⟨ν, ?_⟩, ?_⟩
      all_goals
        rw [mem_dyadicBlock_iff_pos (by omega)]
        have hn : ((n : ℤ)).toNat = n := by omega
        rw [hn]
        have hlo : 2 ^ (n - 1) ≤ ν.natAbs := by
          simpa [n] using Nat.pow_log_le_self 2 (by omega)
        have hhi : ν.natAbs < 2 ^ n := Nat.lt_pow_succ_log_self (by norm_num) ν.natAbs
        have hlo' : ((2 ^ (n - 1) : ℕ) : ℤ) ≤ ν := by
          have : (ν.natAbs : ℤ) = ν := by omega
          rw [← this]; exact_mod_cast hlo
        have hhi' : ν < ((2 ^ n : ℕ) : ℤ) := by
          have : (ν.natAbs : ℤ) = ν := by omega
          rw [← this]; exact_mod_cast hhi
        push_cast at hlo' hhi'
        exact ⟨by omega, by omega, hν⟩

/-- Lower endpoint (in `[0, 2 * L - 1]`) of the image of `dyadicBlock L ℓ` inside `ZMod (2 * L)`. -/
def dyadicBlockLo (L : ℕ) (ℓ : ℤ) : ℕ :=
  if ℓ = 0 then 0
  else if 0 < ℓ then 2 ^ (ℓ.natAbs - 1)
  else 2 * L - min (2 ^ ℓ.natAbs - 1) (L - 1)

/-- Upper endpoint (in `[0, 2 * L - 1]`) of the image of `dyadicBlock L ℓ` inside `ZMod (2 * L)`. -/
def dyadicBlockHi (L : ℕ) (ℓ : ℤ) : ℕ :=
  if ℓ = 0 then 0
  else if 0 < ℓ then min (2 ^ ℓ.natAbs - 1) L
  else 2 * L - 2 ^ (ℓ.natAbs - 1)

theorem dyadicBlockLo_def (L : ℕ) (ℓ : ℤ) :
    dyadicBlockLo L ℓ =
      if ℓ = 0 then 0
      else if 0 < ℓ then 2 ^ (ℓ.natAbs - 1)
      else 2 * L - min (2 ^ ℓ.natAbs - 1) (L - 1) := by rfl

theorem dyadicBlockHi_def (L : ℕ) (ℓ : ℤ) :
    dyadicBlockHi L ℓ =
      if ℓ = 0 then 0
      else if 0 < ℓ then min (2 ^ ℓ.natAbs - 1) L
      else 2 * L - 2 ^ (ℓ.natAbs - 1) := by rfl

theorem dyadicBlockLo_le_hi_and_lt {L : ℕ} (hL : 1 ≤ L) {ℓ : ℤ}
    (hℓ : ℓ ∈ activeDyadicIndices L) :
    dyadicBlockLo L ℓ ≤ dyadicBlockHi L ℓ ∧ dyadicBlockHi L ℓ < 2 * L := by
  rw [mem_activeDyadicIndices_iff, dyadicBlock_nonempty_iff hL] at hℓ
  rw [dyadicBlockLo_def, dyadicBlockHi_def]
  rcases hℓ with rfl | ⟨hp, hle⟩ | ⟨hn, hle⟩
  · simp; omega
  · simp only [hp.ne', ↓reduceIte, hp]
    have hpow := two_pow_pred_le_sub_one_nat (n := ℓ.natAbs) (by omega)
    omega
  · simp only [hn.ne, ↓reduceIte, not_lt.mpr hn.le]
    have h1 : 1 ≤ 2 ^ (ℓ.natAbs - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow := two_pow_pred_le_sub_one_nat (n := ℓ.natAbs) (by omega)
    omega

theorem mem_dyadicBlock_iff_val_mem_Icc {L : ℕ} (hL : 1 ≤ L) {ℓ : ℤ}
    (hℓ : ℓ ∈ activeDyadicIndices L) (k : ZMod (2 * L)) :
    symmRep L k ∈ dyadicBlock L ℓ ↔
      dyadicBlockLo L ℓ ≤ k.val ∧ k.val ≤ dyadicBlockHi L ℓ := by
  have : NeZero (2 * L) := ⟨by omega⟩
  have hklt : k.val < 2 * L := k.val_lt
  have hkmem : symmRep L k ∈ symmInterval L := symmRep_mem_symmInterval hL k
  rw [mem_activeDyadicIndices_iff, dyadicBlock_nonempty_iff hL] at hℓ
  rcases hℓ with rfl | ⟨hp, hle⟩ | ⟨hn, hle⟩
  · rw [dyadicBlock_zero_of_pos hL, dyadicBlockLo_def, dyadicBlockHi_def]
    simp only [↓reduceIte, Finset.mem_singleton, symmRep_def]
    split_ifs <;> omega
  · rw [mem_dyadicBlock_iff_pos hp, dyadicBlockLo_def, dyadicBlockHi_def]
    simp only [hp.ne', ↓reduceIte, hp, hkmem, and_true]
    rw [symmRep_def]
    have hn : ℓ.toNat = ℓ.natAbs := by omega
    rw [hn]
    have h1 : 1 ≤ 2 ^ (ℓ.natAbs - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ ℓ.natAbs := Nat.one_le_pow _ 2 (by norm_num)
    have hp1 : (2 : ℤ) ^ (ℓ.natAbs - 1) = ((2 ^ (ℓ.natAbs - 1) : ℕ) : ℤ) := by norm_cast
    have hp2 : (2 : ℤ) ^ ℓ.natAbs = ((2 ^ ℓ.natAbs : ℕ) : ℤ) := by norm_cast
    rw [hp1, hp2]
    split_ifs <;> omega
  · rw [mem_dyadicBlock_iff_neg hn, dyadicBlockLo_def, dyadicBlockHi_def]
    simp only [hn.ne, ↓reduceIte, not_lt.mpr hn.le, hkmem, and_true]
    rw [symmRep_def]
    have hn' : (-ℓ).toNat = ℓ.natAbs := by omega
    rw [hn']
    have h1 : 1 ≤ 2 ^ (ℓ.natAbs - 1) := Nat.one_le_pow _ 2 (by norm_num)
    have h2 : 1 ≤ 2 ^ ℓ.natAbs := Nat.one_le_pow _ 2 (by norm_num)
    have hp1 : (2 : ℤ) ^ (ℓ.natAbs - 1) = ((2 ^ (ℓ.natAbs - 1) : ℕ) : ℤ) := by norm_cast
    have hp2 : (2 : ℤ) ^ ℓ.natAbs = ((2 ^ ℓ.natAbs : ℕ) : ℤ) := by norm_cast
    rw [hp1, hp2]
    split_ifs <;> omega

/-- Exact bijection between `activeDyadicIndices L` and a partition of `ZMod (2 * L)`: for every
`k : ZMod (2 * L)`, there is a unique `ℓ ∈ activeDyadicIndices L` with
`symmRep L k ∈ dyadicBlock L ℓ`. -/
theorem existsUnique_activeDyadic_of_zmod {L : ℕ} (hL : 1 ≤ L) (k : ZMod (2 * L)) :
    ∃! ℓ : ℤ, ℓ ∈ activeDyadicIndices L ∧ symmRep L k ∈ dyadicBlock L ℓ := by
  have hk : symmRep L k ∈ symmInterval L := symmRep_mem_symmInterval hL k
  rw [← biUnion_dyadicBlock_eq_symmInterval L, Finset.mem_biUnion] at hk
  rcases hk with ⟨ℓ, hℓ, hmem⟩
  refine ⟨ℓ, ⟨hℓ, hmem⟩, fun ℓ' ⟨_, hmem'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disjoint_dyadicBlock L hne) hmem' hmem

/-- Order-preserving property of `ZMod.val` on each dyadic block: for `a, b ∈ dyadicBlock L ℓ`,
`a ≤ b ↔ (a : ZMod (2 * L)).val ≤ (b : ZMod (2 * L)).val`. -/
theorem val_le_val_iff_of_mem_dyadicBlock {L : ℕ} {ℓ a b : ℤ}
    (ha : a ∈ dyadicBlock L ℓ) (hb : b ∈ dyadicBlock L ℓ) :
    (a : ZMod (2 * L)).val ≤ (b : ZMod (2 * L)).val ↔ a ≤ b := by
  have hva := val_intCast_of_mem_symmInterval (dyadicBlock_subset_symmInterval L ℓ ha)
  have hvb := val_intCast_of_mem_symmInterval (dyadicBlock_subset_symmInterval L ℓ hb)
  rcases lt_trichotomy ℓ 0 with hn | rfl | hp
  · rw [mem_dyadicBlock_iff_neg hn] at ha hb
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ ((-ℓ).toNat - 1) := one_le_pow₀ (by norm_num)
    have ha0 : ¬ 0 ≤ a := by omega
    have hb0 : ¬ 0 ≤ b := by omega
    simp only [ha0, hb0, ↓reduceIte] at hva hvb
    omega
  · rw [dyadicBlock_def] at ha hb
    simp only [↓reduceIte, Finset.mem_inter, Finset.mem_singleton] at ha hb
    simp [ha.1, hb.1]
  · rw [mem_dyadicBlock_iff_pos hp] at ha hb
    have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (ℓ.toNat - 1) := one_le_pow₀ (by norm_num)
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    simp only [ha0, hb0, ↓reduceIte] at hva hvb
    omega

/-- Every nonempty `dyadicBlock L ℓ` is a contiguous integer interval `[min', max']`. -/
theorem dyadicBlock_eq_Icc_min_max {L : ℕ} (hL : 1 ≤ L) {ℓ : ℤ}
    (hℓ : (dyadicBlock L ℓ).Nonempty) :
    dyadicBlock L ℓ = Finset.Icc ((dyadicBlock L ℓ).min' hℓ) ((dyadicBlock L ℓ).max' hℓ) := by
  have hconv : ∀ (s : Finset ℤ) (a b : ℤ) (hne : s.Nonempty),
      s = Finset.Icc a b → s = Finset.Icc (s.min' hne) (s.max' hne) := by
    rintro s a b hne rfl
    rcases hne with ⟨c, hc⟩
    have hab : a ≤ b := by rw [Finset.mem_Icc] at hc; omega
    have hmin : (Finset.Icc a b).min' ⟨c, hc⟩ = a :=
      le_antisymm (Finset.min'_le _ a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩))
        (Finset.le_min' _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).1)
    have hmax : (Finset.Icc a b).max' ⟨c, hc⟩ = b :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ (Finset.mem_Icc.mp hx).2)
        (Finset.le_max' _ b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩))
    rw [hmin, hmax]
  rcases lt_trichotomy ℓ 0 with hn | rfl | hp
  · exact hconv _ _ _ hℓ (dyadicBlock_eq_Icc_of_neg L hn)
  · exact hconv _ 0 0 hℓ (by rw [dyadicBlock_zero_of_pos hL]; ext x; simp)
  · exact hconv _ _ _ hℓ (dyadicBlock_eq_Icc_of_pos L hp)

end DyadicBlocks

end ZMod
