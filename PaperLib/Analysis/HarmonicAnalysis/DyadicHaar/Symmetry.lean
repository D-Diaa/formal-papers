module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicHaar.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Dyadic-XOR Symmetries of Dyadic Boxes and Haar Wavelets

This module defines the $1$-dimensional and $d$-dimensional bitwise dyadic-XOR symmetries
(`dyadicXor1D` and `dyadicXorMap`) on the half-open unit cube $[0, 1)^d \subset \mathbb{R}^d$
(extended as the identity outside $[0, 1)^d$), establishes that they are measurable,
involutive, measure-preserving, and transitive on same-order `DyadicBox`es inside $[0, 1)^d$,
computes their exact signed permutation action on 1D and $d$-dimensional Haar wavelets, and
proves the odd-function Haar sum invariance theorem `sum_odd_haarFun_dyadicXorMap`.

## Main declarations

* `PaperLib.MeasureTheory.dyadicXor1D`: 1D bitwise dyadic-XOR transformation on $[0, 1)$ at
  resolution $\ell$ with shift $m$, extended by the identity outside $[0, 1)$.
* `PaperLib.MeasureTheory.dyadicXor1D_involutive`, `PaperLib.MeasureTheory.measurable_dyadicXor1D`,
  `PaperLib.MeasureTheory.measurePreserving_dyadicXor1D`,
  `PaperLib.MeasureTheory.measurePreserving_dyadicXor1D_Ico`:
  involution, measurability, and Lebesgue measure preservation of `dyadicXor1D`.
* `PaperLib.MeasureTheory.dyadicXor1D_preimage_dyadicInterval1D`: exact permutation action of
  `dyadicXor1D` on 1D dyadic intervals of order $s \le \ell$.
* `PaperLib.MeasureTheory.dyadicXorHaarPos`, `PaperLib.MeasureTheory.dyadicXorHaarSign`,
  `PaperLib.MeasureTheory.haar1D_dyadicXor1D`: exact signed permutation action on all valid 1D Haar
  wavelets.
* `PaperLib.MeasureTheory.dyadicXorMap`: coordinatewise $d$-dimensional dyadic-XOR map.
* `PaperLib.MeasureTheory.measurePreserving_dyadicXorMap_unitCube`: measure preservation on
  `unitCube d` via `measurePreserving_pi`.
* `PaperLib.MeasureTheory.exists_dyadicXorMap_preimage_dyadicBox`: transitivity of `dyadicXorMap` on
  `SubUnitCube` dyadic boxes of equal coordinate orders.
* `PaperLib.MeasureTheory.dyadicXorHaarIndex`, `PaperLib.MeasureTheory.dyadicXorHaarIndexSign`,
  `PaperLib.MeasureTheory.haarFun_dyadicXorMap`: signed involution action on `HaarIndex d` and
  `HaarIndex.haarFun`.
* `PaperLib.MeasureTheory.sum_odd_haarFun_dyadicXorMap`: invariance of odd-function Haar sums under
  `dyadicXorMap`.
* `PaperLib.MeasureTheory.exists_dyadicXorMap_ne_id`: nontriviality witness for `[NeZero d]`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Bitwise Arithmetic Helpers -/

private lemma xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private lemma xor_div_two_pow (a b r : ℕ) :
    (a ^^^ b) / 2 ^ r = (a / 2 ^ r) ^^^ (b / 2 ^ r) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two_pow, Nat.testBit_xor]

private lemma xor_two_mul_add_pow (j r m' d : ℕ) (hr : r < 2 ^ d) :
    (j * 2 ^ d + r) ^^^ (m' * 2 ^ d) = (j ^^^ m') * 2 ^ d + r := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have hmod (q : ℕ) : (q * 2 ^ d + r).testBit i = r.testBit i := by
      rw [Nat.mul_comm q (2 ^ d), Nat.testBit_two_pow_mul_add q hr i,
        ite_eq_left_of_eq_true _ _ (eq_true hi)]
    have hm : (m' * 2 ^ d).testBit i = false := by
      simp [Nat.testBit_mul_two_pow, hi]
    simp [Nat.testBit_xor, hmod j, hmod (j ^^^ m'), hm]
  · have hge : d ≤ i := Nat.le_of_not_lt hi
    have hdiv (q : ℕ) : (q * 2 ^ d + r).testBit i = q.testBit (i - d) := by
      rw [Nat.mul_comm q (2 ^ d), Nat.testBit_two_pow_mul_add q hr i,
        ite_eq_right_of_eq_false _ _ (eq_false hi)]
    rw [Nat.testBit_xor, hdiv j, hdiv (j ^^^ m'), Nat.testBit_mul_two_pow,
      decide_eq_true hge, Bool.true_and, Nat.testBit_xor]

private lemma xor_two_mul (a b : ℕ) : (2 * a) ^^^ (2 * b) = 2 * (a ^^^ b) := by
  simpa [mul_comm, pow_one] using xor_two_mul_add_pow a 0 b 1 (by norm_num)

private lemma xor_two_mul_add_one (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b) = 2 * (a ^^^ b) + 1 := by
  simpa [mul_comm, pow_one] using xor_two_mul_add_pow a 1 b 1 (by norm_num)

private lemma xor_two_mul_xor_two_mul_add_one (a b : ℕ) :
    (2 * a) ^^^ (2 * b + 1) = 2 * (a ^^^ b) + 1 := by
  rw [Nat.xor_comm, xor_two_mul_add_one, Nat.xor_comm]

private lemma xor_two_mul_add_one_both (a b : ℕ) :
    (2 * a + 1) ^^^ (2 * b + 1) = 2 * (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i =>
    have h1 (q : ℕ) : (2 * q + 1).testBit (i + 1) = q.testBit i := by
      rw [show 2 * q + 1 = 2 ^ 1 * q + 1 by ring,
        Nat.testBit_two_pow_mul_add q (by norm_num : 1 < 2 ^ 1) (i + 1)]
      simp
    have h2 (q : ℕ) : (2 * q).testBit (i + 1) = q.testBit i := by
      rw [show 2 * q = 2 ^ 1 * q + 0 by ring,
        Nat.testBit_two_pow_mul_add q (by norm_num : 0 < 2 ^ 1) (i + 1)]
      simp
    rw [Nat.testBit_xor, h1 a, h1 b, h2 (a ^^^ b), Nat.testBit_xor]

private lemma mul_two_pow_lt {a k d : ℕ} (ha : a < 2 ^ k) (hkd : k ≤ d) :
    a * 2 ^ (d - k) < 2 ^ d := by
  calc a * 2 ^ (d - k)
      < 2 ^ k * 2 ^ (d - k) := Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos _)
    _ = 2 ^ d := by rw [← Nat.pow_add, Nat.add_sub_of_le hkd]

private lemma div_two_pow_lt {a d k : ℕ} (ha : a < 2 ^ d) (hkd : k ≤ d) :
    a / 2 ^ (d - k) < 2 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le hkd]
  exact ha

/-! ### 2. 1D Dyadic Interval and Floor Helpers -/

private lemma floor_mul_two_pow_lt {ℓ : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊x * (2 : ℝ) ^ ℓ⌋₊ < 2 ^ ℓ := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  rw [Nat.floor_lt (mul_nonneg hx.1 h2.le)]
  simpa using mul_lt_mul_of_pos_right hx.2 h2

private lemma mem_dyadicInterval1D_iff_floor {ℓ k : ℕ} (hk : k < 2 ^ ℓ) {x : ℝ} :
    x ∈ dyadicInterval1D (ℓ : ℤ) (k : ℤ) ↔
      x ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊x * (2 : ℝ) ^ ℓ⌋₊ = k := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have hzpos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos two_pos _
  have hinv : ((2 : ℝ) ^ ℓ)⁻¹ = (2 : ℝ) ^ (-(ℓ : ℤ)) := by rw [zpow_neg, zpow_natCast]
  constructor
  · intro hx
    have hxIco : x ∈ Set.Ico (0 : ℝ) 1 :=
      dyadicInterval1D_subset_Ico (Int.natCast_nonneg k) (by exact_mod_cast hk) hx
    rw [mem_dyadicInterval1D] at hx
    have hL : (k : ℝ) ≤ x * (2 : ℝ) ^ ℓ := by
      have := mul_le_mul_of_nonneg_right hx.1 h2pos.le
      rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2pos.ne', mul_one] at this
      exact_mod_cast this
    have hR : x * (2 : ℝ) ^ ℓ < (k : ℝ) + 1 := by
      have := mul_lt_mul_of_pos_right hx.2 h2pos
      rw [mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ h2pos.ne', mul_one] at this
      exact_mod_cast this
    exact ⟨hxIco, (Nat.floor_eq_iff (mul_nonneg hxIco.1 h2pos.le)).mpr ⟨hL, hR⟩⟩
  · rintro ⟨hxIco, rfl⟩
    have hnonneg : 0 ≤ x * (2 : ℝ) ^ ℓ := mul_nonneg hxIco.1 h2pos.le
    rw [mem_dyadicInterval1D]
    refine ⟨?_, ?_⟩
    · have hL := mul_le_mul_of_nonneg_right (Nat.floor_le hnonneg) hzpos.le
      rw [mul_assoc, ← hinv, mul_inv_cancel₀ h2pos.ne', mul_one] at hL
      simpa only [Int.cast_natCast, zpow_neg, zpow_natCast] using hL
    · have hR := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x * (2 : ℝ) ^ ℓ)) hzpos
      rw [mul_assoc, ← hinv, mul_inv_cancel₀ h2pos.ne', mul_one] at hR
      simpa only [Int.cast_natCast, zpow_neg, zpow_natCast] using hR

private lemma floor_mul_two_pow_sub {ℓ s : ℕ} (hs : s ≤ ℓ) {x : ℝ} (hx : 0 ≤ x) :
    ⌊x * (2 : ℝ) ^ s⌋₊ = ⌊x * (2 : ℝ) ^ ℓ⌋₊ / 2 ^ (ℓ - s) := by
  set q := ⌊x * (2 : ℝ) ^ s⌋₊
  set j := ⌊x * (2 : ℝ) ^ ℓ⌋₊
  have hs_nonneg : 0 ≤ x * (2 : ℝ) ^ s := mul_nonneg hx (by positivity)
  have hℓ_nonneg : 0 ≤ x * (2 : ℝ) ^ ℓ := mul_nonneg hx (by positivity)
  have hpow : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ s * (2 : ℝ) ^ (ℓ - s) := by
    rw [← pow_add, Nat.add_sub_of_le hs]
  have hL_real : ((q * 2 ^ (ℓ - s) : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ ℓ := by
    push_cast
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hs_nonneg) (by positivity)
  have hR_real : x * (2 : ℝ) ^ ℓ < (((q + 1) * 2 ^ (ℓ - s) : ℕ) : ℝ) := by
    push_cast
    rw [hpow, ← mul_assoc]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by positivity)
  have hL : q * 2 ^ (ℓ - s) ≤ j := (Nat.le_floor_iff hℓ_nonneg).mpr hL_real
  have hR : j < (q + 1) * 2 ^ (ℓ - s) := by
    have hlt : (j : ℝ) < (((q + 1) * 2 ^ (ℓ - s) : ℕ) : ℝ) :=
      (Nat.floor_le hℓ_nonneg).trans_lt hR_real
    exact_mod_cast hlt
  have hdiv : j / 2 ^ (ℓ - s) = q := by
    have h1 : q ≤ j / 2 ^ (ℓ - s) := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hL
    have h2 : j / 2 ^ (ℓ - s) < q + 1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hR
    omega
  exact hdiv.symm

private lemma iUnion_range_dyadicInterval1D (ℓ : ℕ) :
    (⋃ k ∈ Finset.range (2 ^ ℓ), dyadicInterval1D (ℓ : ℤ) (k : ℤ)) = Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦
    dyadicInterval1D_subset_Ico (Int.natCast_nonneg k) (by exact_mod_cast hk) hkx,
    fun hx ↦ ⟨⌊x * (2 : ℝ) ^ ℓ⌋₊, floor_mul_two_pow_lt hx,
      (mem_dyadicInterval1D_iff_floor (floor_mul_two_pow_lt hx)).mpr ⟨hx, rfl⟩⟩⟩

/-! ### 3. 1D Bitwise Dyadic-XOR Map -/

/-- The 1D bitwise dyadic-XOR transformation on $[0, 1)$ at resolution $\ell$ with shift $m$,
extended by the identity outside $[0, 1)$. -/
noncomputable def dyadicXor1D (ℓ m : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (0 : ℝ) 1 then
    let k : ℕ := ⌊x * (2 : ℝ) ^ ℓ⌋₊
    let k' : ℕ := k ^^^ (m % 2 ^ ℓ)
    x + ((k' : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))
  else x

theorem dyadicXor1D_def (ℓ m : ℕ) (x : ℝ) :
    dyadicXor1D ℓ m x =
      if x ∈ Set.Ico (0 : ℝ) 1 then
        let k : ℕ := ⌊x * (2 : ℝ) ^ ℓ⌋₊
        let k' : ℕ := k ^^^ (m % 2 ^ ℓ)
        x + ((k' : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))
      else x := by rfl

@[simp, grind =] theorem dyadicXor1D_of_notMem {ℓ m : ℕ} {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    dyadicXor1D ℓ m x = x := by simp only [dyadicXor1D, hx, ↓reduceIte]

private lemma dyadicXor1D_mem_dyadicInterval1D_of_mem {ℓ m : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    dyadicXor1D ℓ m x ∈
      dyadicInterval1D (ℓ : ℤ) (((⌊x * (2 : ℝ) ^ ℓ⌋₊ ^^^ (m % 2 ^ ℓ)) : ℕ) : ℤ) := by
  set k := ⌊x * (2 : ℝ) ^ ℓ⌋₊
  set k' := k ^^^ (m % 2 ^ ℓ)
  have hk_lt : k < 2 ^ ℓ := floor_mul_two_pow_lt hx
  have hkx : x ∈ dyadicInterval1D (ℓ : ℤ) (k : ℤ) :=
    (mem_dyadicInterval1D_iff_floor hk_lt).mpr ⟨hx, rfl⟩
  rw [mem_dyadicInterval1D] at hkx ⊢
  simp only [Int.cast_natCast] at hkx ⊢
  simp only [dyadicXor1D, hx, ↓reduceIte]
  change (k' : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤
      x + ((k' : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ)) ∧
    x + ((k' : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ)) <
      ((k' : ℝ) + 1) * (2 : ℝ) ^ (-(ℓ : ℤ))
  constructor <;> linarith [hkx.1, hkx.2]

theorem dyadicXor1D_mem_Ico_iff (ℓ m : ℕ) {x : ℝ} :
    dyadicXor1D ℓ m x ∈ Set.Ico (0 : ℝ) 1 ↔ x ∈ Set.Ico (0 : ℝ) 1 := by
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · refine iff_of_true ?_ hx
    have hk' : ⌊x * (2 : ℝ) ^ ℓ⌋₊ ^^^ (m % 2 ^ ℓ) < 2 ^ ℓ :=
      Nat.xor_lt_two_pow (floor_mul_two_pow_lt hx) (Nat.mod_lt m (Nat.two_pow_pos ℓ))
    exact dyadicInterval1D_subset_Ico (Int.natCast_nonneg _) (by exact_mod_cast hk')
      (dyadicXor1D_mem_dyadicInterval1D_of_mem hx)
  · simp [hx]

private lemma floor_dyadicXor1D_mul_two_pow {ℓ m : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊dyadicXor1D ℓ m x * (2 : ℝ) ^ ℓ⌋₊ = ⌊x * (2 : ℝ) ^ ℓ⌋₊ ^^^ (m % 2 ^ ℓ) := by
  have hk' : ⌊x * (2 : ℝ) ^ ℓ⌋₊ ^^^ (m % 2 ^ ℓ) < 2 ^ ℓ :=
    Nat.xor_lt_two_pow (floor_mul_two_pow_lt hx) (Nat.mod_lt m (Nat.two_pow_pos ℓ))
  exact ((mem_dyadicInterval1D_iff_floor hk').mp
    (dyadicXor1D_mem_dyadicInterval1D_of_mem hx)).2

/-- `dyadicXor1D ℓ m` is an involution on $\mathbb{R}$. -/
theorem dyadicXor1D_involutive (ℓ m : ℕ) : Function.Involutive (dyadicXor1D ℓ m) := by
  intro x
  by_cases hx : x ∈ Set.Ico (0 : ℝ) 1
  · set y := dyadicXor1D ℓ m x
    have hy : y ∈ Set.Ico (0 : ℝ) 1 := (dyadicXor1D_mem_Ico_iff ℓ m).mpr hx
    have hfl : ⌊y * (2 : ℝ) ^ ℓ⌋₊ = ⌊x * (2 : ℝ) ^ ℓ⌋₊ ^^^ (m % 2 ^ ℓ) :=
      floor_dyadicXor1D_mul_two_pow hx
    have hy_eq : y = x + (((⌊x * (2 : ℝ) ^ ℓ⌋₊ ^^^ (m % 2 ^ ℓ) : ℕ) : ℝ) -
        (⌊x * (2 : ℝ) ^ ℓ⌋₊ : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      simp only [y, dyadicXor1D, hx, ↓reduceIte]
    rw [dyadicXor1D_def, ite_eq_left_of_eq_true _ _ (eq_true hy)]
    dsimp only
    rw [hfl, xor_cancel_right, hy_eq]
    ring
  · simp [hx]

@[simp] theorem dyadicXor1D_dyadicXor1D (ℓ m : ℕ) (x : ℝ) :
    dyadicXor1D ℓ m (dyadicXor1D ℓ m x) = x :=
  dyadicXor1D_involutive ℓ m x

@[fun_prop] theorem measurable_dyadicXor1D (ℓ m : ℕ) : Measurable (dyadicXor1D ℓ m) := by
  have hfloor : Measurable (fun x : ℝ ↦ ⌊x * (2 : ℝ) ^ ℓ⌋₊) :=
    (measurable_id.mul_const _).nat_floor
  have hshift : Measurable (fun k : ℕ ↦
      (((k ^^^ (m % 2 ^ ℓ) : ℕ) : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))) :=
    measurable_of_countable _
  refine Measurable.ite measurableSet_Ico ?_ measurable_id
  exact measurable_id.add (hshift.comp hfloor)

private lemma dyadicXor1D_preimage_inter_dyadicInterval1D {ℓ m k : ℕ} (hk : k < 2 ^ ℓ)
    (s : Set ℝ) :
    dyadicXor1D ℓ m ⁻¹' s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ) =
      (fun x ↦ x + (((k ^^^ (m % 2 ^ ℓ) : ℕ) : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))) ⁻¹'
        (s ∩ dyadicInterval1D (ℓ : ℤ) (((k ^^^ (m % 2 ^ ℓ) : ℕ) : ℤ))) := by
  set c : ℝ := (((k ^^^ (m % 2 ^ ℓ) : ℕ) : ℝ) - (k : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ))
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨hxs, hxk⟩
    have hx_fl := (mem_dyadicInterval1D_iff_floor hk).mp hxk
    have hfx : dyadicXor1D ℓ m x = x + c := by
      simp only [dyadicXor1D, hx_fl.1, ↓reduceIte, hx_fl.2, c]
    refine ⟨hfx ▸ hxs, ?_⟩
    rw [mem_dyadicInterval1D] at hxk ⊢
    simp only [Int.cast_natCast] at hxk ⊢
    dsimp only [c]
    constructor <;> linarith [hxk.1, hxk.2]
  · rintro ⟨hxs, hxk'⟩
    have hxk : x ∈ dyadicInterval1D (ℓ : ℤ) (k : ℤ) := by
      rw [mem_dyadicInterval1D] at hxk' ⊢
      simp only [Int.cast_natCast] at hxk' ⊢
      dsimp only [c] at hxk'
      constructor <;> linarith [hxk'.1, hxk'.2]
    have hx_fl := (mem_dyadicInterval1D_iff_floor hk).mp hxk
    have hfx : dyadicXor1D ℓ m x = x + c := by
      simp only [dyadicXor1D, hx_fl.1, ↓reduceIte, hx_fl.2, c]
    exact ⟨hfx ▸ hxs, hxk⟩

/-- `dyadicXor1D ℓ m` preserves Lebesgue measure `volume` on $\mathbb{R}$. -/
theorem measurePreserving_dyadicXor1D (ℓ m : ℕ) :
    MeasurePreserving (dyadicXor1D ℓ m) volume volume := by
  refine ⟨measurable_dyadicXor1D ℓ m, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_dyadicXor1D ℓ m) hs]
  set f := dyadicXor1D ℓ m
  have hpart : f ⁻¹' s = (s ∩ (Set.Ico (0 : ℝ) 1)ᶜ) ∪ (f ⁻¹' s ∩ Set.Ico (0 : ℝ) 1) := by
    ext x
    by_cases hx : x ∈ Set.Ico (0 : ℝ) 1 <;> simp [f, hx]
  have hdisj_top : Disjoint (s ∩ (Set.Ico (0 : ℝ) 1)ᶜ) (f ⁻¹' s ∩ Set.Ico (0 : ℝ) 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.2
  have hm_top2 : MeasurableSet (f ⁻¹' s ∩ Set.Ico (0 : ℝ) 1) :=
    (hs.preimage (measurable_dyadicXor1D ℓ m)).inter measurableSet_Ico
  have hU_eq : f ⁻¹' s ∩ Set.Ico (0 : ℝ) 1 =
      ⋃ k ∈ Finset.range (2 ^ ℓ), (f ⁻¹' s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := by
    rw [← iUnion_range_dyadicInterval1D ℓ, Set.inter_iUnion₂]
  have hS_eq : s ∩ Set.Ico (0 : ℝ) 1 =
      ⋃ k ∈ Finset.range (2 ^ ℓ), (s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := by
    rw [← iUnion_range_dyadicInterval1D ℓ, Set.inter_iUnion₂]
  have hdisj_k : (Finset.range (2 ^ ℓ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ f ⁻¹' s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := fun i _ j _ hij ↦
    (disjoint_dyadicInterval1D_of_ne (by exact_mod_cast hij)).mono Set.inter_subset_right
      Set.inter_subset_right
  have hdisj_s : (Finset.range (2 ^ ℓ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := fun i _ j _ hij ↦
    (disjoint_dyadicInterval1D_of_ne (by exact_mod_cast hij)).mono Set.inter_subset_right
      Set.inter_subset_right
  have hm_k : ∀ k ∈ Finset.range (2 ^ ℓ),
      MeasurableSet (f ⁻¹' s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := fun k _ ↦
    (hs.preimage (measurable_dyadicXor1D ℓ m)).inter (measurableSet_dyadicInterval1D _ _)
  have hm_s : ∀ k ∈ Finset.range (2 ^ ℓ),
      MeasurableSet (s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := fun k _ ↦
    hs.inter (measurableSet_dyadicInterval1D _ _)
  have hsum :
      ∑ k ∈ Finset.range (2 ^ ℓ), volume (f ⁻¹' s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) =
        ∑ k ∈ Finset.range (2 ^ ℓ), volume (s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) := by
    have hterm :
        ∀ k ∈ Finset.range (2 ^ ℓ),
          volume (f ⁻¹' s ∩ dyadicInterval1D (ℓ : ℤ) (k : ℤ)) =
            volume (s ∩ dyadicInterval1D (ℓ : ℤ) (((k ^^^ (m % 2 ^ ℓ) : ℕ) : ℤ))) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [dyadicXor1D_preimage_inter_dyadicInterval1D hk s, measure_preimage_add_right]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij' (fun k _ ↦ k ^^^ (m % 2 ^ ℓ)) (fun k _ ↦ k ^^^ (m % 2 ^ ℓ)) ?_ ?_
      ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      exact Nat.xor_lt_two_pow hk (Nat.mod_lt m (Nat.two_pow_pos ℓ))
    · intro k hk
      rw [Finset.mem_range] at hk ⊢
      exact Nat.xor_lt_two_pow hk (Nat.mod_lt m (Nat.two_pow_pos ℓ))
    · intro k _; exact xor_cancel_right k (m % 2 ^ ℓ)
    · intro k _; exact xor_cancel_right k (m % 2 ^ ℓ)
    · intro _ _; rfl
  rw [hpart, measure_union hdisj_top hm_top2, hU_eq, measure_biUnion_finset hdisj_k hm_k, hsum,
    ← measure_biUnion_finset hdisj_s hm_s, ← hS_eq, add_comm, ← Set.sdiff_eq]
  exact measure_inter_add_sdiff s measurableSet_Ico

/-- `dyadicXor1D ℓ m` preserves Lebesgue measure restricted to $[0, 1)$. -/
theorem measurePreserving_dyadicXor1D_Ico (ℓ m : ℕ) :
    MeasurePreserving (dyadicXor1D ℓ m)
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have hpre : dyadicXor1D ℓ m ⁻¹' Set.Ico (0 : ℝ) 1 = Set.Ico (0 : ℝ) 1 := by
    ext x; exact dyadicXor1D_mem_Ico_iff ℓ m
  have hmp := (measurePreserving_dyadicXor1D ℓ m).restrict_preimage
    (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
  rwa [hpre] at hmp

/-- Action of `dyadicXor1D ℓ m` on 1D dyadic intervals of order $s \le \ell$. -/
theorem dyadicXor1D_preimage_dyadicInterval1D {ℓ m s k : ℕ} (hs : s ≤ ℓ) (hk : k < 2 ^ s) :
    dyadicXor1D ℓ m ⁻¹' dyadicInterval1D (s : ℤ) (k : ℤ) =
      dyadicInterval1D (s : ℤ) ((k ^^^ ((m % 2 ^ ℓ) / 2 ^ (ℓ - s)) : ℕ) : ℤ) := by
  set q := (m % 2 ^ ℓ) / 2 ^ (ℓ - s)
  have hq : q < 2 ^ s := div_two_pow_lt (Nat.mod_lt m (Nat.two_pow_pos ℓ)) hs
  have hk' : k ^^^ q < 2 ^ s := Nat.xor_lt_two_pow hk hq
  ext x
  rw [Set.mem_preimage, mem_dyadicInterval1D_iff_floor hk, mem_dyadicInterval1D_iff_floor hk',
    dyadicXor1D_mem_Ico_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [floor_mul_two_pow_sub hs (dyadicXor1D_mem_Ico_iff ℓ m |>.mpr hx).1,
    floor_dyadicXor1D_mul_two_pow hx, xor_div_two_pow,
    floor_mul_two_pow_sub hs hx.1]
  exact ⟨fun h ↦ by rw [← h, xor_cancel_right], fun h ↦ by rw [h, xor_cancel_right]⟩

private lemma floor_dyadicXor1D_mul_two_pow_ge {ℓ m s : ℕ} (hs : ℓ ≤ s) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊dyadicXor1D ℓ m x * (2 : ℝ) ^ s⌋₊ =
      ⌊x * (2 : ℝ) ^ s⌋₊ ^^^ ((m % 2 ^ ℓ) * 2 ^ (s - ℓ)) := by
  set d := s - ℓ
  set j := ⌊x * (2 : ℝ) ^ ℓ⌋₊
  set m' := m % 2 ^ ℓ
  set j' := j ^^^ m'
  set u := ⌊x * (2 : ℝ) ^ s⌋₊
  set q := u / 2 ^ d
  set r := u % 2 ^ d
  have hq_eq : q = j := (floor_mul_two_pow_sub hs hx.1).symm
  have hu_eq : j * 2 ^ d + r = u := by rw [← hq_eq, mul_comm]; exact Nat.div_add_mod u (2 ^ d)
  have hr_lt : r < 2 ^ d := Nat.mod_lt u (Nat.two_pow_pos d)
  have hy : dyadicXor1D ℓ m x = x + ((j' : ℝ) - (j : ℝ)) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    simp only [dyadicXor1D, hx, ↓reduceIte, j, m', j']
  have h2pow : (2 : ℝ) ^ (-(ℓ : ℤ)) * (2 : ℝ) ^ s = (2 : ℝ) ^ d := by
    rw [zpow_neg, zpow_natCast, show s = ℓ + d from (Nat.add_sub_of_le hs).symm, pow_add,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hy_mul : dyadicXor1D ℓ m x * (2 : ℝ) ^ s =
      x * (2 : ℝ) ^ s + ((j' : ℝ) - (j : ℝ)) * (2 : ℝ) ^ d := by
    rw [hy, add_mul, mul_assoc, h2pow]
  have hux : (u : ℝ) ≤ x * (2 : ℝ) ^ s ∧ x * (2 : ℝ) ^ s < (u : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg hx.1 (by positivity)), Nat.lt_floor_add_one _⟩
  have hu_real : (j : ℝ) * (2 : ℝ) ^ d + (r : ℝ) = (u : ℝ) := by exact_mod_cast hu_eq
  have hus : ((j' * 2 ^ d + r : ℕ) : ℝ) = (u : ℝ) + ((j' : ℝ) - (j : ℝ)) * (2 : ℝ) ^ d := by
    push_cast
    linarith [hu_real]
  have hfl : ⌊dyadicXor1D ℓ m x * (2 : ℝ) ^ s⌋₊ = j' * 2 ^ d + r := by
    refine (Nat.floor_eq_iff (mul_nonneg (dyadicXor1D_mem_Ico_iff ℓ m |>.mpr hx).1
      (by positivity))).mpr ?_
    rw [hus, hy_mul]
    exact ⟨by linarith [hux.1], by linarith [hux.2]⟩
  rw [hfl, ← hu_eq]
  exact (xor_two_mul_add_pow j r m' d hr_lt).symm

private lemma dyadicXor1D_preimage_dyadicInterval1D_of_le {ℓ m s k : ℕ} (hs : ℓ ≤ s)
    (hk : k < 2 ^ s) :
    dyadicXor1D ℓ m ⁻¹' dyadicInterval1D (s : ℤ) (k : ℤ) =
      dyadicInterval1D (s : ℤ) ((k ^^^ ((m % 2 ^ ℓ) * 2 ^ (s - ℓ)) : ℕ) : ℤ) := by
  set q := (m % 2 ^ ℓ) * 2 ^ (s - ℓ)
  have hq : q < 2 ^ s := mul_two_pow_lt (Nat.mod_lt m (Nat.two_pow_pos ℓ)) hs
  have hk' : k ^^^ q < 2 ^ s := Nat.xor_lt_two_pow hk hq
  ext x
  rw [Set.mem_preimage, mem_dyadicInterval1D_iff_floor hk, mem_dyadicInterval1D_iff_floor hk',
    dyadicXor1D_mem_Ico_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [floor_dyadicXor1D_mul_two_pow_ge hs hx]
  exact ⟨fun h ↦ by rw [← h, xor_cancel_right], fun h ↦ by rw [h, xor_cancel_right]⟩

/-! ### 4. Action on 1D Haar Wavelets -/

/-- Transformed Haar position under `dyadicXor1D ℓ m` for a 1D Haar wavelet of order `s` and
position `p`. -/
def dyadicXorHaarPos (ℓ m s p : ℕ) : ℕ :=
  match s with
  | 0 => 0
  | r + 1 =>
      if r ≤ ℓ then p ^^^ ((m % 2 ^ ℓ) / 2 ^ (ℓ - r))
      else p ^^^ ((m % 2 ^ ℓ) * 2 ^ (r - ℓ))

theorem dyadicXorHaarPos_def (ℓ m s p : ℕ) :
    dyadicXorHaarPos ℓ m s p =
      match s with
      | 0 => 0
      | r + 1 =>
          if r ≤ ℓ then p ^^^ ((m % 2 ^ ℓ) / 2 ^ (ℓ - r))
          else p ^^^ ((m % 2 ^ ℓ) * 2 ^ (r - ℓ)) := by rfl

@[simp, grind =] theorem dyadicXorHaarPos_zero (ℓ m p : ℕ) :
    dyadicXorHaarPos ℓ m 0 p = 0 := by rfl

@[simp, grind =] theorem dyadicXorHaarPos_succ (ℓ m r p : ℕ) :
    dyadicXorHaarPos ℓ m (r + 1) p =
      if r ≤ ℓ then p ^^^ ((m % 2 ^ ℓ) / 2 ^ (ℓ - r))
      else p ^^^ ((m % 2 ^ ℓ) * 2 ^ (r - ℓ)) := by rfl

/-- Sign $\pm 1$ picked up by a 1D Haar wavelet of order `s` under `dyadicXor1D ℓ m`. -/
def dyadicXorHaarSign (ℓ m s : ℕ) : ℝ :=
  if 1 ≤ s ∧ s ≤ ℓ ∧ (m % 2 ^ ℓ) / 2 ^ (ℓ - s) % 2 = 1 then -1 else 1

theorem dyadicXorHaarSign_def (ℓ m s : ℕ) :
    dyadicXorHaarSign ℓ m s =
      if 1 ≤ s ∧ s ≤ ℓ ∧ (m % 2 ^ ℓ) / 2 ^ (ℓ - s) % 2 = 1 then -1 else 1 := by rfl

@[simp, grind =] theorem dyadicXorHaarSign_zero (ℓ m : ℕ) :
    dyadicXorHaarSign ℓ m 0 = 1 := by simp [dyadicXorHaarSign]

/-- `dyadicXorHaarPos` preserves the Haar position bound `p < haarPosBound s`. -/
theorem dyadicXorHaarPos_lt (ℓ m : ℕ) {s p : ℕ} (hp : p < haarPosBound s) :
    dyadicXorHaarPos ℓ m s p < haarPosBound s := by
  cases s with
  | zero => simp
  | succ r =>
    rw [haarPosBound_succ] at hp ⊢
    rw [dyadicXorHaarPos_succ]
    split_ifs with hle
    · exact Nat.xor_lt_two_pow hp (div_two_pow_lt (Nat.mod_lt m (Nat.two_pow_pos ℓ)) hle)
    · exact Nat.xor_lt_two_pow hp (mul_two_pow_lt (Nat.mod_lt m (Nat.two_pow_pos ℓ))
        (Nat.le_of_not_ge hle))

/-- `dyadicXorHaarPos ℓ m s` is an involution on valid positions `p < haarPosBound s`. -/
theorem dyadicXorHaarPos_involutive (ℓ m : ℕ) {s p : ℕ} (hp : p < haarPosBound s) :
    dyadicXorHaarPos ℓ m s (dyadicXorHaarPos ℓ m s p) = p := by
  cases s with
  | zero =>
    rw [haarPosBound_zero] at hp
    simp [Nat.lt_one_iff.mp hp]
  | succ r =>
    rw [dyadicXorHaarPos_succ]
    split_ifs with hle
    · simp [hle, xor_cancel_right]
    · simp [hle, xor_cancel_right]

/-- Every `dyadicXorHaarSign` lies in $\{-1, 1\}$. -/
theorem dyadicXorHaarSign_mem (ℓ m s : ℕ) :
    dyadicXorHaarSign ℓ m s = -1 ∨ dyadicXorHaarSign ℓ m s = 1 := by
  rw [dyadicXorHaarSign_def]
  split_ifs <;> simp

@[simp] theorem dyadicXorHaarSign_sq (ℓ m s : ℕ) :
    dyadicXorHaarSign ℓ m s * dyadicXorHaarSign ℓ m s = 1 := by
  rcases dyadicXorHaarSign_mem ℓ m s with h | h <;> rw [h] <;> norm_num

/-- Exact signed permutation action of `dyadicXor1D ℓ m` on every valid 1D Haar wavelet. -/
theorem haar1D_dyadicXor1D (ℓ m : ℕ) {s p : ℕ} (hp : p < haarPosBound s) (x : ℝ) :
    haar1D s p (dyadicXor1D ℓ m x) =
      dyadicXorHaarSign ℓ m s * haar1D s (dyadicXorHaarPos ℓ m s p) x := by
  classical
  cases s with
  | zero =>
    rw [dyadicXorHaarSign_zero, one_mul, dyadicXorHaarPos_zero, haar1D_zero, haar1D_zero]
    simp only [Set.indicator_apply, Pi.one_apply, dyadicXor1D_mem_Ico_iff]
  | succ r =>
    rw [haarPosBound_succ] at hp
    have h2p : 2 * p < 2 ^ (r + 1) := by rw [pow_succ']; omega
    have h2p1 : 2 * p + 1 < 2 ^ (r + 1) := by rw [pow_succ']; omega
    by_cases hrl : r + 1 ≤ ℓ
    · have hle : r ≤ ℓ := Nat.le_of_succ_le hrl
      set m' := m % 2 ^ ℓ
      set q := m' / 2 ^ (ℓ - (r + 1))
      set q₀ := m' / 2 ^ (ℓ - r)
      set p' := p ^^^ q₀
      have hpos_eq : dyadicXorHaarPos ℓ m (r + 1) p = p' := by
        simp [dyadicXorHaarPos_succ, hle, m', q₀, p']
      have hq_div : q / 2 = q₀ := by
        dsimp only [q, q₀]
        rw [show ℓ - r = (ℓ - (r + 1)) + 1 by omega, pow_succ, Nat.div_div_eq_div_mul]
      have hpre_even := dyadicXor1D_preimage_dyadicInterval1D (m := m) hrl h2p
      have hpre_odd := dyadicXor1D_preimage_dyadicInterval1D (m := m) hrl h2p1
      have hmem_even :
          dyadicXor1D ℓ m x ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (p : ℤ)) ↔
            x ∈ dyadicInterval1D ((r : ℤ) + 1) (((2 * p) ^^^ q : ℕ) : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_mul] using Set.ext_iff.mp hpre_even x
      have hmem_odd :
          dyadicXor1D ℓ m x ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (p : ℤ) + 1) ↔
            x ∈ dyadicInterval1D ((r : ℤ) + 1) (((2 * p + 1) ^^^ q : ℕ) : ℤ) := by
        simpa [Nat.cast_add, Nat.cast_mul] using Set.ext_iff.mp hpre_odd x
      rw [hpos_eq, haar1D_succ, haar1D_succ]
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [hmem_even, hmem_odd]
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · have hsign : dyadicXorHaarSign ℓ m (r + 1) = 1 := by
          simp only [dyadicXorHaarSign_def]
          rw [ite_eq_right_of_eq_false _ _ (by simp [m', q, hq0])]
        have hq_eq : q = 2 * q₀ := by omega
        have he1 : (2 * p) ^^^ q = 2 * p' := by rw [hq_eq, xor_two_mul]
        have ho1 : (2 * p + 1) ^^^ q = 2 * p' + 1 := by rw [hq_eq, xor_two_mul_add_one]
        rw [hsign, one_mul, he1, ho1]
        push_cast; rfl
      · have hsign : dyadicXorHaarSign ℓ m (r + 1) = -1 := by
          simp only [dyadicXorHaarSign_def]
          rw [ite_eq_left_of_eq_true _ _ (by simp [hrl, m', q, hq1])]
        have hq_eq : q = 2 * q₀ + 1 := by omega
        have he1 : (2 * p) ^^^ q = 2 * p' + 1 := by rw [hq_eq, xor_two_mul_xor_two_mul_add_one]
        have ho1 : (2 * p + 1) ^^^ q = 2 * p' := by rw [hq_eq, xor_two_mul_add_one_both]
        rw [hsign, he1, ho1]
        push_cast; ring
    · have hlr : ℓ ≤ r := by omega
      have hlr1 : ℓ ≤ r + 1 := Nat.le_succ_of_le hlr
      have hsign : dyadicXorHaarSign ℓ m (r + 1) = 1 := by
        simp only [dyadicXorHaarSign_def]
        rw [ite_eq_right_of_eq_false _ _ (by simp [hrl])]
      set m' := m % 2 ^ ℓ
      set q₀ := m' * 2 ^ (r - ℓ)
      set p' := p ^^^ q₀
      have hpos_eq : dyadicXorHaarPos ℓ m (r + 1) p = p' := by
        rw [dyadicXorHaarPos_succ]
        split_ifs with hle
        · have heq : r = ℓ := by omega
          subst heq
          simp [m', q₀, p']
        · rfl
      have hq_eq : m' * 2 ^ (r + 1 - ℓ) = 2 * q₀ := by
        rw [show r + 1 - ℓ = (r - ℓ) + 1 by omega, pow_succ, ← mul_assoc, mul_comm (m' * _)]
      have he1 : (2 * p) ^^^ (m' * 2 ^ (r + 1 - ℓ)) = 2 * p' := by rw [hq_eq, xor_two_mul]
      have ho1 : (2 * p + 1) ^^^ (m' * 2 ^ (r + 1 - ℓ)) = 2 * p' + 1 := by
        rw [hq_eq, xor_two_mul_add_one]
      have hpre_even := dyadicXor1D_preimage_dyadicInterval1D_of_le (m := m) hlr1 h2p
      have hpre_odd := dyadicXor1D_preimage_dyadicInterval1D_of_le (m := m) hlr1 h2p1
      have hmem_even :
          dyadicXor1D ℓ m x ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (p : ℤ)) ↔
            x ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (p' : ℤ)) := by
        simpa [Nat.cast_add, Nat.cast_mul, he1, m'] using Set.ext_iff.mp hpre_even x
      have hmem_odd :
          dyadicXor1D ℓ m x ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (p : ℤ) + 1) ↔
            x ∈ dyadicInterval1D ((r : ℤ) + 1) (2 * (p' : ℤ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_mul, ho1, m'] using Set.ext_iff.mp hpre_odd x
      rw [hpos_eq, hsign, one_mul, haar1D_succ, haar1D_succ]
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [hmem_even, hmem_odd]

/-! ### 5. Multidimensional Dyadic-XOR Map and Haar Symmetry -/

/-- Coordinatewise $d$-dimensional bitwise dyadic-XOR map on $\mathbb{R}^d$. -/
noncomputable def dyadicXorMap {d : ℕ} (ℓ m : Fin d → ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ dyadicXor1D (ℓ i) (m i) (x i)

theorem dyadicXorMap_def {d : ℕ} (ℓ m : Fin d → ℕ) (x : Fin d → ℝ) :
    dyadicXorMap ℓ m x = fun i ↦ dyadicXor1D (ℓ i) (m i) (x i) := by rfl

@[simp, grind =] theorem dyadicXorMap_apply {d : ℕ} (ℓ m : Fin d → ℕ) (x : Fin d → ℝ)
    (i : Fin d) : dyadicXorMap ℓ m x i = dyadicXor1D (ℓ i) (m i) (x i) := by rfl

/-- `dyadicXorMap ℓ m` is an involution on $\mathbb{R}^d$. -/
theorem dyadicXorMap_involutive {d : ℕ} (ℓ m : Fin d → ℕ) :
    Function.Involutive (dyadicXorMap ℓ m) := fun x ↦ by
  ext i
  exact dyadicXor1D_involutive (ℓ i) (m i) (x i)

@[simp] theorem dyadicXorMap_dyadicXorMap {d : ℕ} (ℓ m : Fin d → ℕ) (x : Fin d → ℝ) :
    dyadicXorMap ℓ m (dyadicXorMap ℓ m x) = x :=
  dyadicXorMap_involutive ℓ m x

/-- `dyadicXorMap ℓ m` is a bijection on $\mathbb{R}^d$. -/
theorem dyadicXorMap_bijective {d : ℕ} (ℓ m : Fin d → ℕ) :
    Function.Bijective (dyadicXorMap ℓ m) :=
  (dyadicXorMap_involutive ℓ m).bijective

theorem dyadicXorMap_mem_unitCube_iff {d : ℕ} (ℓ m : Fin d → ℕ)
    {x : Fin d → ℝ} : dyadicXorMap ℓ m x ∈ unitCube d ↔ x ∈ unitCube d := by
  simp only [mem_unitCube, dyadicXorMap_apply, dyadicXor1D_mem_Ico_iff]

@[fun_prop] theorem measurable_dyadicXorMap {d : ℕ} (ℓ m : Fin d → ℕ) :
    Measurable (dyadicXorMap ℓ m) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_dyadicXor1D (ℓ i) (m i)).comp (measurable_pi_apply i)

/-- `dyadicXorMap ℓ m` preserves Lebesgue measure restricted to `unitCube d`. -/
theorem measurePreserving_dyadicXorMap_unitCube {d : ℕ} (ℓ m : Fin d → ℕ) :
    MeasurePreserving (dyadicXorMap ℓ m)
      (volume.restrict (unitCube d)) (volume.restrict (unitCube d)) := by
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  rw [hmeas]
  exact measurePreserving_pi _ _ fun i ↦ measurePreserving_dyadicXor1D_Ico (ℓ i) (m i)

/-- Transitivity of `dyadicXorMap` on `SubUnitCube` dyadic boxes of matching coordinate orders. -/
theorem exists_dyadicXorMap_preimage_dyadicBox {d : ℕ} {B₁ B₂ : DyadicBox d}
    (hB₁ : B₁.SubUnitCube) (hB₂ : B₂.SubUnitCube) (hord : B₁.order = B₂.order) :
    ∃ m : Fin d → ℕ, (∀ i, m i < 2 ^ B₁.order i) ∧
      dyadicXorMap B₁.order m ⁻¹' B₂.toSet = B₁.toSet := by
  have hk₁ (i : Fin d) : (B₁.pos i).toNat < 2 ^ B₁.order i := by
    exact_mod_cast (Int.toNat_of_nonneg (hB₁.pos_nonneg i)).symm ▸ hB₁.pos_lt i
  have hk₂ (i : Fin d) : (B₂.pos i).toNat < 2 ^ B₁.order i := by
    have hlt := hB₂.pos_lt i
    rw [← hord] at hlt
    exact_mod_cast (Int.toNat_of_nonneg (hB₂.pos_nonneg i)).symm ▸ hlt
  refine ⟨fun i ↦ (B₁.pos i).toNat ^^^ (B₂.pos i).toNat,
    fun i ↦ Nat.xor_lt_two_pow (hk₁ i) (hk₂ i), ?_⟩
  ext x
  simp only [Set.mem_preimage, DyadicBox.mem_toSet, dyadicXorMap_apply]
  refine forall_congr' fun i ↦ ?_
  have h1_cast : ((B₁.pos i).toNat : ℤ) = B₁.pos i := Int.toNat_of_nonneg (hB₁.pos_nonneg i)
  have h2_cast : ((B₂.pos i).toNat : ℤ) = B₂.pos i := Int.toNat_of_nonneg (hB₂.pos_nonneg i)
  have hxor_lt : (B₁.pos i).toNat ^^^ (B₂.pos i).toNat < 2 ^ B₁.order i :=
    Nat.xor_lt_two_pow (hk₁ i) (hk₂ i)
  have hpre := dyadicXor1D_preimage_dyadicInterval1D
    (ℓ := B₁.order i) (m := (B₁.pos i).toNat ^^^ (B₂.pos i).toNat) le_rfl (hk₂ i)
  have hpre_x := Set.ext_iff.mp hpre (x i)
  simp only [Nat.sub_self, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hxor_lt,
    Set.mem_preimage] at hpre_x
  rw [Nat.xor_comm (B₂.pos i).toNat, xor_cancel_right] at hpre_x
  rw [← hord, ← h2_cast, ← h1_cast]
  exact hpre_x

/-- Transformed `HaarIndex` under the $d$-dimensional dyadic-XOR symmetry `(ℓ, m)`. -/
def dyadicXorHaarIndex {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) : HaarIndex d :=
  ⟨H.shape, fun i ↦ dyadicXorHaarPos (ℓ i) (m i) (H.shape i) (H.pos i)⟩

/-- Sign $\pm 1$ picked up by `H.haarFun` under the $d$-dimensional dyadic-XOR symmetry `(ℓ, m)`. -/
def dyadicXorHaarIndexSign {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) : ℝ :=
  ∏ i, dyadicXorHaarSign (ℓ i) (m i) (H.shape i)

theorem dyadicXorHaarIndex_def {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) :
    dyadicXorHaarIndex ℓ m H =
      ⟨H.shape, fun i ↦ dyadicXorHaarPos (ℓ i) (m i) (H.shape i) (H.pos i)⟩ := by rfl

@[simp, grind =] theorem dyadicXorHaarIndex_shape {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) :
    (dyadicXorHaarIndex ℓ m H).shape = H.shape := by rfl

@[simp, grind =] theorem dyadicXorHaarIndex_pos {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d)
    (i : Fin d) :
    (dyadicXorHaarIndex ℓ m H).pos i = dyadicXorHaarPos (ℓ i) (m i) (H.shape i) (H.pos i) := by rfl

theorem dyadicXorHaarIndexSign_def {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) :
    dyadicXorHaarIndexSign ℓ m H = ∏ i, dyadicXorHaarSign (ℓ i) (m i) (H.shape i) := by rfl

/-- Every `dyadicXorHaarIndexSign` lies in $\{-1, 1\}$. -/
theorem dyadicXorHaarIndexSign_mem {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) :
    dyadicXorHaarIndexSign ℓ m H = -1 ∨ dyadicXorHaarIndexSign ℓ m H = 1 :=
  Finset.prod_induction (fun i ↦ dyadicXorHaarSign (ℓ i) (m i) (H.shape i))
    (fun y : ℝ ↦ y = -1 ∨ y = 1)
    (fun _ _ ha hb ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num)
    (Or.inr rfl) (fun i _ ↦ dyadicXorHaarSign_mem (ℓ i) (m i) (H.shape i))

@[simp] theorem dyadicXorHaarIndexSign_sq {d : ℕ} (ℓ m : Fin d → ℕ) (H : HaarIndex d) :
    dyadicXorHaarIndexSign ℓ m H * dyadicXorHaarIndexSign ℓ m H = 1 := by
  rcases dyadicXorHaarIndexSign_mem ℓ m H with h | h <;> rw [h] <;> norm_num

/-- `dyadicXorHaarIndex ℓ m` is an involution on `InUnitCube` Haar indices. -/
theorem dyadicXorHaarIndex_involutive {d : ℕ} (ℓ m : Fin d → ℕ) {H : HaarIndex d}
    (hH : H.InUnitCube) :
    dyadicXorHaarIndex ℓ m (dyadicXorHaarIndex ℓ m H) = H := by
  ext i
  · rfl
  · exact dyadicXorHaarPos_involutive (ℓ i) (m i) (hH i)

/-- `dyadicXorHaarIndex ℓ m` preserves `HaarIndex.InUnitCube`. -/
theorem dyadicXorHaarIndex_inUnitCube {d : ℕ} (ℓ m : Fin d → ℕ) {H : HaarIndex d}
    (hH : H.InUnitCube) : (dyadicXorHaarIndex ℓ m H).InUnitCube := fun i ↦
  dyadicXorHaarPos_lt (ℓ i) (m i) (hH i)

@[simp, grind =] theorem dyadicXorHaarIndex_totalOrder {d : ℕ} (ℓ m : Fin d → ℕ)
    (H : HaarIndex d) : (dyadicXorHaarIndex ℓ m H).totalOrder = H.totalOrder := by
  rw [HaarIndex.totalOrder_def, HaarIndex.totalOrder_def, dyadicXorHaarIndex_shape]

/-- Membership of `dyadicXorHaarIndex ℓ m H` in `haarFinset d h₀ h₁` for `InUnitCube` indices. -/
theorem dyadicXorHaarIndex_mem_haarFinset_iff {d h₀ h₁ : ℕ} (ℓ m : Fin d → ℕ) {H : HaarIndex d}
    (hH : H.InUnitCube) :
    dyadicXorHaarIndex ℓ m H ∈ haarFinset d h₀ h₁ ↔ H ∈ haarFinset d h₀ h₁ := by
  simp only [mem_haarFinset_iff, dyadicXorHaarIndex_totalOrder]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hH, h⟩, fun ⟨_, h⟩ ↦ ⟨dyadicXorHaarIndex_inUnitCube ℓ m hH, h⟩⟩

/-- Signed permutation action of `dyadicXorMap ℓ m` on a valid $d$-dimensional Haar wavelet. -/
theorem haarFun_dyadicXorMap {d : ℕ} (ℓ m : Fin d → ℕ) {H : HaarIndex d} (hH : H.InUnitCube)
    (x : Fin d → ℝ) :
    H.haarFun (dyadicXorMap ℓ m x) =
      dyadicXorHaarIndexSign ℓ m H * (dyadicXorHaarIndex ℓ m H).haarFun x := by
  rw [HaarIndex.haarFun_def, HaarIndex.haarFun_def, dyadicXorHaarIndexSign_def]
  simp_rw [dyadicXorMap_apply, dyadicXorHaarIndex_shape, dyadicXorHaarIndex_pos,
    haar1D_dyadicXor1D (ℓ _) (m _) (hH _), Finset.prod_mul_distrib]

/-- Odd-function Haar sum invariance under the dyadic-XOR symmetry `dyadicXorMap ℓ m`. -/
theorem sum_odd_haarFun_dyadicXorMap {d n h₀ h₁ : ℕ} (ℓ m : Fin d → ℕ) {φ : ℝ → ℝ}
    (hφ : ∀ t, φ (-t) = -φ t) (z : Fin n → Fin d → ℝ) (x : Fin d → ℝ) :
    ∑ H ∈ haarFinset d h₀ h₁,
        φ (∑ k, H.haarFun (dyadicXorMap ℓ m (z k))) * H.haarFun (dyadicXorMap ℓ m x) =
      ∑ H ∈ haarFinset d h₀ h₁, φ (∑ k, H.haarFun (z k)) * H.haarFun x := by
  have hterm : ∀ H ∈ haarFinset d h₀ h₁,
      φ (∑ k, H.haarFun (dyadicXorMap ℓ m (z k))) * H.haarFun (dyadicXorMap ℓ m x) =
        φ (∑ k, (dyadicXorHaarIndex ℓ m H).haarFun (z k)) *
          (dyadicXorHaarIndex ℓ m H).haarFun x := by
    intro H hmem
    have hH : H.InUnitCube := (mem_haarFinset_iff.mp hmem).1
    simp_rw [haarFun_dyadicXorMap ℓ m hH]
    rw [← Finset.mul_sum]
    rcases dyadicXorHaarIndexSign_mem ℓ m H with hsign | hsign
    · rw [hsign]
      simp only [neg_one_mul]
      rw [hφ, neg_mul_neg]
    · rw [hsign, one_mul, one_mul]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij' (fun H _ ↦ dyadicXorHaarIndex ℓ m H)
    (fun H _ ↦ dyadicXorHaarIndex ℓ m H) ?_ ?_ ?_ ?_ ?_
  · intro H hmem
    exact (dyadicXorHaarIndex_mem_haarFinset_iff ℓ m (mem_haarFinset_iff.mp hmem).1).mpr hmem
  · intro H hmem
    exact (dyadicXorHaarIndex_mem_haarFinset_iff ℓ m (mem_haarFinset_iff.mp hmem).1).mpr hmem
  · intro H hmem; exact dyadicXorHaarIndex_involutive ℓ m (mem_haarFinset_iff.mp hmem).1
  · intro H hmem; exact dyadicXorHaarIndex_involutive ℓ m (mem_haarFinset_iff.mp hmem).1
  · intro _ _; rfl

/-- In positive dimension, there exist nontrivial dyadic-XOR symmetries distinct from the
identity map. -/
theorem exists_dyadicXorMap_ne_id (d : ℕ) [NeZero d] :
    ∃ ℓ m : Fin d → ℕ, dyadicXorMap ℓ m ≠ id := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have h0 := congrFun (congrFun h (0 : Fin d → ℝ)) i₀
  have hx0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  simp only [dyadicXorMap_apply, Pi.zero_apply, dyadicXor1D, hx0, ↓reduceIte, id_eq] at h0
  norm_num at h0

end PaperLib.MeasureTheory
