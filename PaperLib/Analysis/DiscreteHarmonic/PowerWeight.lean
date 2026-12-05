module

public import PaperLib.Analysis.DiscreteHarmonic.Muckenhoupt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Power Weights, Power-Sum Asymptotics, and Muckenhoupt Characterizations

Foundational theory of discrete power weights `ω_β(k) = |k|^β` (`k ≠ 0`), `ω_β(0) = 1` on `ℤ`
and their restrictions to `ℕ`, including algebraic and positivity API, sharp two-sided finite
power-sum asymptotics on `Icc 1 N`, origin-centered symmetric intervals `S_{0, N}`, far-from-origin
(Type II) symmetric intervals `S_{m, N}`, and general bounded discrete intervals, culminating in the
complete characterizations of `ω_β ∈ A₁`, `ω_β ∈ Aₚ` (`1 < p`), and `ω_β ∈ A_∞` on `ℤ` and `ℕ`.

## Main declarations

* `MeasureTheory.discretePowerWeight`, `MeasureTheory.natDiscretePowerWeight`: discrete power
  weights on `ℤ` and `ℕ`, with positivity, symmetry, scaling, and `rpow` algebraic API.
* `MeasureTheory.sum_Icc_rpow_le`, `MeasureTheory.le_sum_Icc_rpow`,
  `MeasureTheory.discreteWeightSum_powerWeight_symmZero`,
  `MeasureTheory.discreteWeightSum_powerWeight_symmZero_bounds`: sharp two-sided finite power-sum
  asymptotics on `Finset.Icc 1 N` and origin-centered intervals `S_{0, N}` for `-1 < β`.
* `MeasureTheory.abs_bounds_of_mem_discreteSymmInterval_typeII`,
  `MeasureTheory.discretePowerWeight_bounds_of_typeII`,
  `MeasureTheory.discreteWeightSum_powerWeight_typeII_bounds`: pointwise and weight-sum
  equivalence on Type II symmetric intervals (`m ≠ 0`, `2 * N ≤ m.natAbs`) for arbitrary `β : ℝ`.
* `MeasureTheory.natDiscreteWeightSum_powerWeight_Icc_avg_bounds`,
  `MeasureTheory.discreteWeightSum_powerWeight_Icc_avg_bounds`: uniform two-sided interval-average
  asymptotics on arbitrary bounded discrete intervals in `ℕ` and `ℤ` for `-1 < β`.
* `MeasureTheory.isDiscreteA1_discretePowerWeight_iff`,
  `MeasureTheory.isDiscreteAp_discretePowerWeight_iff`,
  `MeasureTheory.isDiscreteAInfty_discretePowerWeight_iff`, and `ℕ` counterparts
  (`isNatDiscreteA1_natDiscretePowerWeight_iff`, `isNatDiscreteAp_natDiscretePowerWeight_iff`,
  `isNatDiscreteAInfty_natDiscretePowerWeight_iff`): sharp Muckenhoupt characterizations of
  discrete power weights.
-/

open Finset Set
open scoped BigOperators ENNReal

namespace MeasureTheory

/-! ### 1. Discrete Power Weights on `ℤ` and `ℕ` -/

/-- The discrete power weight on `ℤ`: `ω_β(0) = 1` and `ω_β(k) = |k|^β` for `k ≠ 0`. -/
@[expose] public noncomputable def discretePowerWeight (β : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 else (|k| : ℝ) ^ β

/-- The discrete power weight on `ℕ`: `ω_β(0) = 1` and `ω_β(n) = n^β` for `n ≠ 0`. -/
@[expose] public noncomputable def natDiscretePowerWeight (β : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else (n : ℝ) ^ β

public theorem discretePowerWeight_def (β : ℝ) (k : ℤ) :
    discretePowerWeight β k = if k = 0 then 1 else (|k| : ℝ) ^ β := rfl

@[simp] public theorem discretePowerWeight_zero (β : ℝ) : discretePowerWeight β 0 = 1 := by
  simp [discretePowerWeight]

@[simp] public theorem discretePowerWeight_of_ne_zero (β : ℝ) {k : ℤ} (hk : k ≠ 0) :
    discretePowerWeight β k = (|k| : ℝ) ^ β := by simp [discretePowerWeight, hk]

@[simp] public theorem discretePowerWeight_neg (β : ℝ) (k : ℤ) :
    discretePowerWeight β (-k) = discretePowerWeight β k := by
  by_cases hk : k = 0 <;> simp [discretePowerWeight, hk]

public theorem natDiscretePowerWeight_def (β : ℝ) (n : ℕ) :
    natDiscretePowerWeight β n = if n = 0 then 1 else (n : ℝ) ^ β := rfl

@[simp] public theorem natDiscretePowerWeight_zero (β : ℝ) : natDiscretePowerWeight β 0 = 1 := by
  simp [natDiscretePowerWeight]

@[simp] public theorem natDiscretePowerWeight_of_ne_zero (β : ℝ) {n : ℕ} (hn : n ≠ 0) :
    natDiscretePowerWeight β n = (n : ℝ) ^ β := by simp [natDiscretePowerWeight, hn]

public theorem natDiscretePowerWeight_one (β : ℝ) : natDiscretePowerWeight β 1 = 1 := by
  simp

@[simp] public theorem discretePowerWeight_natCast (β : ℝ) (n : ℕ) :
    discretePowerWeight β (n : ℤ) = natDiscretePowerWeight β n := by
  by_cases hn : n = 0 <;> simp [discretePowerWeight, natDiscretePowerWeight, hn]

public theorem discretePowerWeight_eq_natAbs (β : ℝ) (k : ℤ) :
    discretePowerWeight β k = natDiscretePowerWeight β k.natAbs := by
  by_cases hk : k = 0 <;> simp [discretePowerWeight, natDiscretePowerWeight, hk]

public theorem natDiscretePowerWeight_pos (β : ℝ) (n : ℕ) : 0 < natDiscretePowerWeight β n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [natDiscretePowerWeight_of_ne_zero β hn]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) β

public theorem natDiscretePowerWeight_nonneg (β : ℝ) (n : ℕ) : 0 ≤ natDiscretePowerWeight β n :=
  (natDiscretePowerWeight_pos β n).le

public theorem isNatDiscreteWeight_natDiscretePowerWeight (β : ℝ) :
    IsNatDiscreteWeight (natDiscretePowerWeight β) := natDiscretePowerWeight_pos β

public theorem discretePowerWeight_pos (β : ℝ) (k : ℤ) : 0 < discretePowerWeight β k := by
  rw [discretePowerWeight_eq_natAbs]; exact natDiscretePowerWeight_pos β k.natAbs

public theorem discretePowerWeight_nonneg (β : ℝ) (k : ℤ) : 0 ≤ discretePowerWeight β k :=
  (discretePowerWeight_pos β k).le

public theorem isDiscreteWeight_discretePowerWeight (β : ℝ) :
    IsDiscreteWeight (discretePowerWeight β) := discretePowerWeight_pos β

public theorem natDiscretePowerWeight_rpow (β s : ℝ) (n : ℕ) :
    (natDiscretePowerWeight β n) ^ s = natDiscretePowerWeight (β * s) n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [natDiscretePowerWeight_of_ne_zero β hn, natDiscretePowerWeight_of_ne_zero (β * s) hn,
      ← Real.rpow_mul (Nat.cast_nonneg n)]

public theorem discretePowerWeight_rpow (β s : ℝ) (k : ℤ) :
    (discretePowerWeight β k) ^ s = discretePowerWeight (β * s) k := by
  rw [discretePowerWeight_eq_natAbs, discretePowerWeight_eq_natAbs]
  exact natDiscretePowerWeight_rpow β s k.natAbs

@[simp] public theorem natDiscretePowerWeight_zero_exp :
    natDiscretePowerWeight 0 = fun _ ↦ (1 : ℝ) := by
  ext n; by_cases hn : n = 0 <;> simp [hn]

@[simp] public theorem discretePowerWeight_zero_exp :
    discretePowerWeight 0 = fun _ ↦ (1 : ℝ) := by
  ext k; rw [discretePowerWeight_eq_natAbs, natDiscretePowerWeight_zero_exp]

/-! ### 2. Sharp Finite Power-Sum Asymptotics -/

private lemma rpow_add_one_eq_mul {x : ℝ} (hx : 0 < x) (β : ℝ) : x ^ (β + 1) = x * x ^ β := by
  rw [Real.rpow_add hx, Real.rpow_one, mul_comm]

private lemma rpow_bounds_of_scale {c₁ c₂ x y : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hy : 0 < y)
    (h1 : c₁ * y ≤ x) (h2 : x ≤ c₂ * y) (β : ℝ) :
    min (c₁ ^ β) (c₂ ^ β) * y ^ β ≤ x ^ β ∧ x ^ β ≤ max (c₁ ^ β) (c₂ ^ β) * y ^ β := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos hc₁ hy) h1
  have hm1 : (c₁ * y) ^ β = c₁ ^ β * y ^ β := Real.mul_rpow hc₁.le hy.le
  have hm2 : (c₂ * y) ^ β = c₂ ^ β * y ^ β := Real.mul_rpow hc₂.le hy.le
  rcases le_total 0 β with hβ | hβ
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy.le β)).trans
        (hm1 ▸ Real.rpow_le_rpow (by positivity) h1 hβ),
      ((Real.rpow_le_rpow hx.le h2 hβ).trans_eq hm2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le β))⟩
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.le β)).trans
        (hm2 ▸ Real.rpow_le_rpow_of_nonpos hx h2 hβ),
      ((Real.rpow_le_rpow_of_nonpos (mul_pos hc₁ hy) h1 hβ).trans_eq hm1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le β))⟩

private lemma sum_Icc_natPowerWeight_eq (β : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, natDiscretePowerWeight β n = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β :=
  Finset.sum_congr rfl fun _ hn ↦
    natDiscretePowerWeight_of_ne_zero β (by have := (Finset.mem_Icc.mp hn).1; omega)

private lemma sum_Icc_rpow_le_of_nonneg {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ (N : ℝ) ^ (β + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) ^ β :=
      Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow (Nat.cast_nonneg n)
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) hβ
    _ = (N : ℝ) ^ (β + 1) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      show N + 1 - 1 = N by omega, rpow_add_one_eq_mul hNpos β]

private lemma le_sum_Icc_rpow_of_nonpos {β : ℝ} (hβ : β ≤ 0) {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (β + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  calc
    (N : ℝ) ^ (β + 1) = ∑ _n ∈ Finset.Icc 1 N, (N : ℝ) ^ β := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, show N + 1 - 1 = N by omega,
        rpow_add_one_eq_mul hNpos β]
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β :=
      Finset.sum_le_sum fun n hn ↦ Real.rpow_le_rpow_of_nonpos
        (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) hβ

private lemma le_sum_Icc_upper_half_rpow {β : ℝ} {a b : ℕ} (hb : 1 ≤ b) (hab : 2 * a ≤ b) :
    (1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1 * (b : ℝ) ^ (β + 1) ≤
      ∑ n ∈ Finset.Icc a b, natDiscretePowerWeight β n := by
  set m : ℕ := (b + 1) / 2
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcard : (b : ℝ) / 2 ≤ ((Finset.Icc m b).card : ℝ) := by
    have hnat : b ≤ 2 * (Finset.Icc m b).card := by rw [Nat.card_Icc]; omega
    linarith [show (b : ℝ) ≤ 2 * ((Finset.Icc m b).card : ℝ) by exact_mod_cast hnat]
  have hterm : ∀ n ∈ Finset.Icc m b,
      min ((1 / 2 : ℝ) ^ β) 1 * (b : ℝ) ^ β ≤ natDiscretePowerWeight β n := by
    intro n hn; rw [Finset.mem_Icc] at hn; rw [natDiscretePowerWeight_of_ne_zero β (by omega)]
    have hlow : (1 / 2 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by
      linarith [show (b : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast (by omega : b ≤ 2 * n)]
    simpa [Real.one_rpow] using (rpow_bounds_of_scale (by norm_num : (0 : ℝ) < 1 / 2)
      zero_lt_one hbpos hlow (by simpa using Nat.cast_le (α := ℝ).mpr hn.2) β).1
  calc
    (1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1 * (b : ℝ) ^ (β + 1)
      = ((b : ℝ) / 2) * (min ((1 / 2 : ℝ) ^ β) 1 * (b : ℝ) ^ β) := by
          rw [rpow_add_one_eq_mul hbpos β]; ring
    _ ≤ ((Finset.Icc m b).card : ℝ) * (min ((1 / 2 : ℝ) ^ β) 1 * (b : ℝ) ^ β) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg (le_min (by positivity) zero_le_one)
            (Real.rpow_nonneg hbpos.le β))
    _ = ∑ _n ∈ Finset.Icc m b, (min ((1 / 2 : ℝ) ^ β) 1 * (b : ℝ) ^ β) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Icc m b, natDiscretePowerWeight β n := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc a b, natDiscretePowerWeight β n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
            fun k _ _ ↦ natDiscretePowerWeight_nonneg β k

private lemma rpow_le_diff_rpow_add_one {β : ℝ} (hβ1 : -1 < β) (hβ0 : β < 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (β + 1) * (k : ℝ) ^ β ≤ (k : ℝ) ^ (β + 1) - ((k - 1 : ℕ) : ℝ) ^ (β + 1) := by
  have hβp : 0 < β + 1 := by linarith
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [Real.zero_rpow hβp.ne']; linarith
  · have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
    have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by rw [Nat.cast_sub hk]; push_cast; ring
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (β + 1)) (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
      fun t ht ↦ (Real.continuousAt_rpow_const t (β + 1)
        (Or.inl (hk1_pos.trans_le ht.1).ne')).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (β + 1)) ((β + 1) * t ^ β) t := fun t ht ↦ by
      simpa [add_sub_cancel_right] using
        Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl (hk1_pos.trans ht.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (β + 1))
      (fun t ↦ (β + 1) * t ^ β) hlt hcont hderiv
    rw [hdiff, div_one] at hslope; rw [← hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hk1_pos.trans hc.1) hc.2.le hβ0.le) hβp.le

private lemma sum_Icc_rpow_le_of_neg {β : ℝ} (hβ1 : -1 < β) (hβ0 : β < 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ (β + 1)⁻¹ * (N : ℝ) ^ (β + 1) := by
  have hβp : 0 < β + 1 := by linarith
  suffices h : (β + 1) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ (N : ℝ) ^ (β + 1) by
    rwa [← le_div_iff₀' hβp, div_eq_inv_mul] at h
  induction N with
  | zero => simp [Real.zero_rpow hβp.ne']
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by rw [Finset.mem_Icc]; omega), mul_add]
    have hstep := rpow_le_diff_rpow_add_one hβ1 hβ0 (by omega : 1 ≤ N + 1)
    rw [Nat.add_sub_cancel] at hstep; linarith

/-- Sharp upper power-sum bound on `Icc 1 N` with explicit constant for `-1 < β`. -/
public theorem sum_Icc_rpow_le_explicit {β : ℝ} (hβ : -1 < β) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ max 1 (β + 1)⁻¹ * (N : ℝ) ^ (β + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases le_or_gt 0 β with h0 | h0
  · exact (sum_Icc_rpow_le_of_nonneg h0 hN).trans <| by
      simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (β + 1)⁻¹)
        (Real.rpow_nonneg hNpos.le (β + 1))
  · exact (sum_Icc_rpow_le_of_neg hβ h0 N).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 (β + 1)⁻¹) (Real.rpow_nonneg hNpos.le (β + 1)))

/-- Sharp upper power-sum bound on `Icc 1 N` for `-1 < β`: `∑_{n=1}^N n^β ≤ C · N^{β+1}`. -/
public theorem sum_Icc_rpow_le {β : ℝ} (hβ : -1 < β) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ C * (N : ℝ) ^ (β + 1) :=
  ⟨max 1 (β + 1)⁻¹, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun _ hN ↦ sum_Icc_rpow_le_explicit hβ hN⟩

/-- Sharp lower power-sum bound on `Icc 1 N` with explicit constant for arbitrary `β : ℝ`. -/
public theorem le_sum_Icc_rpow_explicit (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1 * (N : ℝ) ^ (β + 1) ≤
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β := by
  have hcoeff : (1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1 ≤ 1 := by
    linarith [min_le_right ((1 / 2 : ℝ) ^ β) 1]
  rcases eq_or_lt_of_le hN with rfl | hN2
  · simp; linarith
  · rcases le_or_gt 0 β with h0 | h0
    · rw [← sum_Icc_natPowerWeight_eq]; exact le_sum_Icc_upper_half_rpow (a := 1) hN (by omega)
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      exact ((mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hNpos.le (β + 1))).trans_eq
        (one_mul _)).trans (le_sum_Icc_rpow_of_nonpos h0.le hN)

/-- Sharp lower power-sum bound on `Icc 1 N` for arbitrary `β : ℝ`:
`c · N^{β+1} ≤ ∑_{n=1}^N n^β`. -/
public theorem le_sum_Icc_rpow (β : ℝ) :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N → c * (N : ℝ) ^ (β + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β :=
  ⟨(1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1,
    mul_pos (by norm_num) (lt_min (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one),
    fun _ hN ↦ le_sum_Icc_rpow_explicit β hN⟩

private lemma discreteWeightSum_powerWeight_Icc_of_nonneg (β : ℝ) {a b : ℤ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) =
      natDiscreteWeightSum (natDiscretePowerWeight β) (Finset.Icc a.natAbs b.natAbs) ∧
    (Finset.Icc a b).card = (Finset.Icc a.natAbs b.natAbs).card := by
  have hbij : Finset.Icc a b = (Finset.Icc a.natAbs b.natAbs).map Nat.castEmbedding := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Nat.castEmbedding_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k.natAbs, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨n, ⟨h1, h2⟩, hnk⟩ ↦ hnk ▸ ⟨by omega, by omega⟩⟩
  rw [hbij, Finset.card_map, discreteWeightSum_def, natDiscreteWeightSum_def, Finset.sum_map]
  exact ⟨Finset.sum_congr rfl fun n _ ↦ discretePowerWeight_natCast β n, rfl⟩

private lemma discreteWeightSum_powerWeight_Icc_neg (β : ℝ) (a b : ℤ) :
    discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) =
      discreteWeightSum (discretePowerWeight β) (Finset.Icc (-b) (-a)) ∧
    (Finset.Icc a b).card = (Finset.Icc (-b) (-a)).card := by
  have hbij : Finset.Icc (-b) (-a) = (Finset.Icc a b).map ⟨Neg.neg, neg_injective⟩ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨-k, ⟨by omega, by omega⟩, neg_neg k⟩,
      fun ⟨j, ⟨h1, h2⟩, hjk⟩ ↦ hjk ▸ ⟨by omega, by omega⟩⟩
  rw [hbij, Finset.card_map, discreteWeightSum_def, discreteWeightSum_def, Finset.sum_map]
  exact ⟨(Finset.sum_congr rfl fun k _ ↦ discretePowerWeight_neg β k).symm, rfl⟩

private lemma discreteWeightSum_powerWeight_Icc_one_nat (β : ℝ) (n : ℕ) :
    discreteWeightSum (discretePowerWeight β) (Finset.Icc (1 : ℤ) (n : ℤ)) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [(discreteWeightSum_powerWeight_Icc_of_nonneg β zero_le_one (by omega)).1,
      natDiscreteWeightSum_def, Int.natAbs_natCast]
    exact sum_Icc_natPowerWeight_eq β n

private lemma discreteWeightSum_powerWeight_Icc_neg_pos (β : ℝ) (A B : ℕ) :
    discreteWeightSum (discretePowerWeight β) (Finset.Icc (-(A : ℤ)) (B : ℤ)) =
      1 + (∑ k ∈ Finset.Icc 1 B, (k : ℝ) ^ β) + ∑ k ∈ Finset.Icc 1 A, (k : ℝ) ^ β := by
  have hpart : Finset.Icc (-(A : ℤ)) (B : ℤ) =
      insert 0 (Finset.Icc (1 : ℤ) (B : ℤ) ∪ Finset.Icc (-(A : ℤ)) (-1 : ℤ)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc (1 : ℤ) (B : ℤ)) (Finset.Icc (-(A : ℤ)) (-1 : ℤ)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
  have hneg : discreteWeightSum (discretePowerWeight β) (Finset.Icc (-(A : ℤ)) (-1 : ℤ)) =
      ∑ k ∈ Finset.Icc 1 A, (k : ℝ) ^ β := by
    simpa [discreteWeightSum_powerWeight_Icc_one_nat β A] using
      (discreteWeightSum_powerWeight_Icc_neg β (-(A : ℤ)) (-1 : ℤ)).1
  rw [discreteWeightSum_def, hpart,
    Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega),
    discretePowerWeight_zero, Finset.sum_union hdisj, ← discreteWeightSum_def,
    ← discreteWeightSum_def, discreteWeightSum_powerWeight_Icc_one_nat, hneg]
  ring

/-- Exact decomposition of the power-weight sum on origin-centered symmetric intervals `S_{0, N}`:
`ω_β(S_{0, N}) = 1 + 2 ∑_{n=1}^N n^β`. -/
public theorem discreteWeightSum_powerWeight_symmZero (β : ℝ) (N : ℕ) :
    discreteWeightSum (discretePowerWeight β) (discreteSymmInterval 0 N) =
      1 + 2 * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β := by
  rw [discreteSymmInterval_def, zero_sub, zero_add,
    discreteWeightSum_powerWeight_Icc_neg_pos]; ring

/-- Sharp two-sided asymptotics of `ω_β(S_{0, N})` for `-1 < β`, valid for all `N : ℕ` (including
`N = 0`): `c (N + 1)^{β+1} ≤ ω_β(S_{0, N}) ≤ C (N + 1)^{β+1}`. -/
public theorem discreteWeightSum_powerWeight_symmZero_bounds {β : ℝ} (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ,
      c * ((N : ℝ) + 1) ^ (β + 1) ≤
        discreteWeightSum (discretePowerWeight β) (discreteSymmInterval 0 N) ∧
      discreteWeightSum (discretePowerWeight β) (discreteSymmInterval 0 N) ≤
        C * ((N : ℝ) + 1) ^ (β + 1) := by
  have hβp : 0 < β + 1 := by linarith
  set c₀ : ℝ := (1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1
  have hc₀ : 0 < c₀ :=
    mul_pos (by norm_num) (lt_min (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one)
  set C₀ : ℝ := max 1 (β + 1)⁻¹
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min 1 (2 * c₀ / (2 : ℝ) ^ (β + 1)), 1 + 2 * C₀,
    lt_min zero_lt_one (div_pos (by positivity) (Real.rpow_pos_of_pos two_pos _)), by positivity,
    fun N ↦ ?_⟩
  rw [discreteWeightSum_powerWeight_symmZero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one,
      Finset.Icc_eq_empty_of_lt (by norm_num : (0 : ℕ) < 1), Finset.sum_empty, mul_zero, add_zero]
    exact ⟨min_le_left _ _, by linarith⟩
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hlow_sum : c₀ * (N : ℝ) ^ (β + 1) ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β :=
      le_sum_Icc_rpow_explicit β hN
    have hup_sum : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ β ≤ C₀ * (N : ℝ) ^ (β + 1) :=
      sum_Icc_rpow_le_explicit hβ hN
    have hpow_le : ((N : ℝ) + 1) ^ (β + 1) ≤ (2 : ℝ) ^ (β + 1) * (N : ℝ) ^ (β + 1) := by
      rw [← Real.mul_rpow (by positivity) hNpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hβp.le
    have hpow_ge := Real.rpow_le_rpow hNpos.le (by linarith : (N : ℝ) ≤ (N : ℝ) + 1) hβp.le
    have hone_le := Real.one_le_rpow (by linarith : (1 : ℝ) ≤ (N : ℝ) + 1) hβp.le
    refine ⟨?_, ?_⟩
    · have h1 : (2 * c₀ / (2 : ℝ) ^ (β + 1)) * ((N : ℝ) + 1) ^ (β + 1) ≤
          2 * c₀ * (N : ℝ) ^ (β + 1) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
        linarith [mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ 2 * c₀ by positivity)]
      linarith [mul_le_mul_of_nonneg_right (min_le_right 1 (2 * c₀ / (2 : ℝ) ^ (β + 1)))
        (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) (β + 1))]
    · linarith [mul_le_mul_of_nonneg_left
        (hup_sum.trans (mul_le_mul_of_nonneg_left hpow_ge hC₀.le)) (by norm_num : (0 : ℝ) ≤ 2)]

/-- On a Type II symmetric interval (`m ≠ 0`, `2 * N ≤ m.natAbs`), every `k ∈ S_{m, N}` is
nonzero and satisfies `|m| / 2 ≤ |k| ≤ (3 / 2) |m|`. -/
public theorem abs_bounds_of_mem_discreteSymmInterval_typeII {m k : ℤ} {N : ℕ}
    (hm : m ≠ 0) (hN : 2 * N ≤ m.natAbs) (hk : k ∈ discreteSymmInterval m N) :
    k ≠ 0 ∧ (|m| : ℝ) / 2 ≤ (|k| : ℝ) ∧ (|k| : ℝ) ≤ (3 / 2 : ℝ) * (|m| : ℝ) := by
  rw [mem_discreteSymmInterval] at hk
  have habs : ∀ z : ℤ, (|z| : ℝ) = (z.natAbs : ℝ) := fun z ↦ by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [habs m, habs k]
  have h1 : (m.natAbs : ℝ) ≤ 2 * (k.natAbs : ℝ) := by
    exact_mod_cast (by omega : m.natAbs ≤ 2 * k.natAbs)
  have h2 : 2 * (k.natAbs : ℝ) ≤ 3 * (m.natAbs : ℝ) := by
    exact_mod_cast (by omega : 2 * k.natAbs ≤ 3 * m.natAbs)
  exact ⟨by omega, by linarith, by linarith⟩

/-- Pointwise equivalence of `discretePowerWeight β` with `|m|^β` on Type II symmetric intervals
(`m ≠ 0`, `2 * N ≤ m.natAbs`) for arbitrary `β : ℝ`. -/
public theorem discretePowerWeight_bounds_of_typeII (β : ℝ) {m k : ℤ} {N : ℕ}
    (hm : m ≠ 0) (hN : 2 * N ≤ m.natAbs) (hk : k ∈ discreteSymmInterval m N) :
    min ((1 / 2 : ℝ) ^ β) ((3 / 2 : ℝ) ^ β) * (|m| : ℝ) ^ β ≤ discretePowerWeight β k ∧
      discretePowerWeight β k ≤ max ((1 / 2 : ℝ) ^ β) ((3 / 2 : ℝ) ^ β) * (|m| : ℝ) ^ β := by
  obtain ⟨hkne, hlow, hup⟩ := abs_bounds_of_mem_discreteSymmInterval_typeII hm hN hk
  rw [discretePowerWeight_of_ne_zero β hkne]
  exact rpow_bounds_of_scale (by norm_num) (by norm_num) (abs_pos.mpr (Int.cast_ne_zero.mpr hm))
    (by linarith) hup β

/-- Weight-sum equivalence of `discretePowerWeight β` on Type II symmetric intervals
(`m ≠ 0`, `2 * N ≤ m.natAbs`) for arbitrary `β : ℝ`:
`ω_β(S_{m, N}) ≍ (2N + 1) |m|^β`. -/
public theorem discreteWeightSum_powerWeight_typeII_bounds (β : ℝ) {m : ℤ} {N : ℕ}
    (hm : m ≠ 0) (hN : 2 * N ≤ m.natAbs) :
    min ((1 / 2 : ℝ) ^ β) ((3 / 2 : ℝ) ^ β) * ((2 * (N : ℝ) + 1) * (|m| : ℝ) ^ β) ≤
      discreteWeightSum (discretePowerWeight β) (discreteSymmInterval m N) ∧
    discreteWeightSum (discretePowerWeight β) (discreteSymmInterval m N) ≤
      max ((1 / 2 : ℝ) ^ β) ((3 / 2 : ℝ) ^ β) * ((2 * (N : ℝ) + 1) * (|m| : ℝ) ^ β) := by
  have hcard : ((discreteSymmInterval m N).card : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [card_discreteSymmInterval]; push_cast; ring
  rw [discreteWeightSum_def]
  exact ⟨(Finset.sum_le_sum fun k hk ↦ (discretePowerWeight_bounds_of_typeII β hm hN hk).1).trans'
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring_nf; rfl),
    (Finset.sum_le_sum fun k hk ↦ (discretePowerWeight_bounds_of_typeII β hm hN hk).2).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring_nf; rfl)⟩

/-- Uniform two-sided interval-average bounds for `natDiscretePowerWeight β` on arbitrary bounded
intervals `Finset.Icc a b ⊂ ℕ` when `-1 < β`. -/
public theorem natDiscreteWeightSum_powerWeight_Icc_avg_bounds {β : ℝ} (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a b : ℕ, a ≤ b →
      c * ((max b 1 : ℕ) : ℝ) ^ β ≤
        natDiscreteWeightSum (natDiscretePowerWeight β) (Finset.Icc a b) /
          ((Finset.Icc a b).card : ℝ) ∧
      natDiscreteWeightSum (natDiscretePowerWeight β) (Finset.Icc a b) /
          ((Finset.Icc a b).card : ℝ) ≤
        C * ((max b 1 : ℕ) : ℝ) ^ β := by
  have hβp : 0 < β + 1 := by linarith
  set m₀ : ℝ := min ((1 / 2 : ℝ) ^ β) 1; set M₀ : ℝ := max ((1 / 2 : ℝ) ^ β) 1
  set C₀ : ℝ := max 1 (β + 1)⁻¹
  have hm₀ : 0 < m₀ := lt_min (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(1 / 4 : ℝ) * m₀, max M₀ (2 * (1 + C₀)), by positivity,
    lt_of_lt_of_le hM₀ (le_max_left _ _), fun a b hab ↦ ?_⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have ha := Nat.eq_zero_of_le_zero hab; subst ha
    simp only [Finset.Icc_self, natDiscreteWeightSum_singleton, natDiscretePowerWeight_zero,
      Finset.card_singleton, Nat.cast_one, div_one, max_eq_right zero_le_one, Real.one_rpow,
      mul_one]
    exact ⟨by linarith [min_le_right ((1 / 2 : ℝ) ^ β) 1],
      (le_max_right M₀ (2 * (1 + C₀))).trans' (by linarith)⟩
  · rw [max_eq_left hb]
    have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hcard_pos : (0 : ℝ) < ((Finset.Icc a b).card : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show 0 < b + 1 - a by omega)
    rw [le_div_iff₀ hcard_pos, div_le_iff₀ hcard_pos, natDiscreteWeightSum_def]
    by_cases h2a : 2 * a ≤ b
    · have hcard_low : (b : ℝ) / 2 ≤ ((Finset.Icc a b).card : ℝ) := by
        have hnat : b ≤ 2 * (Finset.Icc a b).card := by rw [Nat.card_Icc]; omega
        linarith [show (b : ℝ) ≤ 2 * ((Finset.Icc a b).card : ℝ) by exact_mod_cast hnat]
      have hcard_up : ((Finset.Icc a b).card : ℝ) ≤ 2 * (b : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (show b + 1 - a ≤ 2 * b by omega)
      refine ⟨((mul_le_mul_of_nonneg_left hcard_up (by positivity)).trans_eq
          (by rw [rpow_add_one_eq_mul hbpos β]; ring)).trans (le_sum_Icc_upper_half_rpow hb h2a),
        ?_⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc a b)
        (t := insert 0 (Finset.Icc 1 b)) (fun k hk ↦ by
          simp only [Finset.mem_Icc, Finset.mem_insert] at hk ⊢; omega)
        (fun k _ _ ↦ natDiscretePowerWeight_nonneg β k)
      rw [Finset.sum_insert (by simp), natDiscretePowerWeight_zero, sum_Icc_natPowerWeight_eq] at h1
      have hup : ∑ n ∈ Finset.Icc 1 b, (n : ℝ) ^ β ≤ C₀ * (b : ℝ) ^ (β + 1) :=
        sum_Icc_rpow_le_explicit hβ hb
      have hsum_le : ∑ n ∈ Finset.Icc a b, natDiscretePowerWeight β n ≤
          (1 + C₀) * (b : ℝ) ^ (β + 1) := by
        linarith [Real.one_le_rpow (Nat.one_le_cast.mpr hb) hβp.le]
      exact (hsum_le.trans_eq (by rw [rpow_add_one_eq_mul hbpos β]; ring)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hbpos.le β))
          hcard_low (by positivity) (by positivity))
    · have hterm : ∀ k ∈ Finset.Icc a b, m₀ * (b : ℝ) ^ β ≤ natDiscretePowerWeight β k ∧
          natDiscretePowerWeight β k ≤ M₀ * (b : ℝ) ^ β := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [natDiscretePowerWeight_of_ne_zero β (by omega)]
        have hlow : (1 / 2 : ℝ) * (b : ℝ) ≤ (k : ℝ) := by
          linarith [show (b : ℝ) ≤ 2 * (k : ℝ) by exact_mod_cast (by omega : b ≤ 2 * k)]
        have h := rpow_bounds_of_scale (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hbpos hlow
          (by simpa using Nat.cast_le (α := ℝ).mpr hk.2) β
        rw [Real.one_rpow] at h; exact h
      exact ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith : (1 / 4 : ℝ) * m₀ ≤ m₀) (Real.rpow_nonneg hbpos.le β)) hcard_pos.le).trans
          ((Finset.sum_le_sum fun k hk ↦ (hterm k hk).1).trans'
            (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])),
        ((Finset.sum_le_sum fun k hk ↦ (hterm k hk).2).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hbpos.le β)) hcard_pos.le)⟩

/-- Uniform two-sided interval-average bounds for `discretePowerWeight β` on arbitrary bounded
intervals `Finset.Icc a b ⊂ ℤ` when `-1 < β`. -/
public theorem discreteWeightSum_powerWeight_Icc_avg_bounds {β : ℝ} (hβ : -1 < β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a b : ℤ, a ≤ b →
      c * ((max (max a.natAbs b.natAbs) 1 : ℕ) : ℝ) ^ β ≤
        discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) /
          ((Finset.Icc a b).card : ℝ) ∧
      discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) /
          ((Finset.Icc a b).card : ℝ) ≤
        C * ((max (max a.natAbs b.natAbs) 1 : ℕ) : ℝ) ^ β := by
  have hβp : 0 < β + 1 := by linarith
  obtain ⟨cₙ, Cₙ, hcₙ, hCₙ, hnat⟩ := natDiscreteWeightSum_powerWeight_Icc_avg_bounds hβ
  set c₀ : ℝ := (1 / 2 : ℝ) * min ((1 / 2 : ℝ) ^ β) 1; set C₀ : ℝ := max 1 (β + 1)⁻¹
  have hc₀ : 0 < c₀ :=
    mul_pos (by norm_num) (lt_min (Real.rpow_pos_of_pos (by norm_num) _) zero_lt_one)
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min cₙ (c₀ / 3), max Cₙ (1 + 2 * C₀), lt_min hcₙ (by positivity),
    lt_of_lt_of_le hCₙ (le_max_left _ _), fun a b hab ↦ ?_⟩
  by_cases ha : 0 ≤ a
  · rw [max_eq_right (by omega : a.natAbs ≤ b.natAbs)]
    obtain ⟨hsum, hcard⟩ := discreteWeightSum_powerWeight_Icc_of_nonneg β ha hab
    rw [hsum, hcard]; obtain ⟨h1, h2⟩ := hnat a.natAbs b.natAbs (by omega)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1,
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · by_cases hb : b ≤ 0
    · have hba : b.natAbs ≤ a.natAbs := by
        have := Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0)
        have := Int.ofNat_natAbs_of_nonpos hb; omega
      rw [max_eq_left hba]
      obtain ⟨hsum1, hcard1⟩ := discreteWeightSum_powerWeight_Icc_neg β a b
      obtain ⟨hsum2, hcard2⟩ := discreteWeightSum_powerWeight_Icc_of_nonneg β (a := -b) (b := -a)
        (by omega) (by omega)
      rw [hsum1, hcard1, hsum2, hcard2, Int.natAbs_neg, Int.natAbs_neg]
      obtain ⟨h1, h2⟩ := hnat b.natAbs a.natAbs hba
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    · set A : ℕ := a.natAbs; set B : ℕ := b.natAbs; set M : ℕ := max A B
      have hA1 : 1 ≤ A := by omega
      have hB1 : 1 ≤ B := by omega
      have hM1 : 1 ≤ M := le_trans hA1 (le_max_left A B)
      rw [max_eq_left hM1]
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      have hcard_pos : (0 : ℝ) < ((Finset.Icc a b).card : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (show 0 < (b + 1 - a).toNat by omega)
      have hcard_low : (M : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (show M ≤ (b + 1 - a).toNat by omega)
      have hcard_up : ((Finset.Icc a b).card : ℝ) ≤ 3 * (M : ℝ) := by
        rw [Int.card_Icc]; exact_mod_cast (show (b + 1 - a).toNat ≤ 3 * M by omega)
      have hW_eq : discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) =
          1 + (∑ k ∈ Finset.Icc 1 B, (k : ℝ) ^ β) + ∑ k ∈ Finset.Icc 1 A, (k : ℝ) ^ β := by
        have ha' : a = -(A : ℤ) := by have := Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0); omega
        rw [ha', show b = (B : ℤ) by omega]; exact discreteWeightSum_powerWeight_Icc_neg_pos β A B
      have hW_low : c₀ * (M : ℝ) ^ (β + 1) ≤
          discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) := by
        rw [hW_eq]
        have hS1 : 0 ≤ ∑ k ∈ Finset.Icc 1 B, (k : ℝ) ^ β :=
          Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) β
        have hS2 : 0 ≤ ∑ k ∈ Finset.Icc 1 A, (k : ℝ) ^ β :=
          Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) β
        rcases le_total A B with hAB | hBA
        · have : c₀ * (B : ℝ) ^ (β + 1) ≤ ∑ k ∈ Finset.Icc 1 B, (k : ℝ) ^ β :=
            le_sum_Icc_rpow_explicit β hB1
          rw [show M = B from max_eq_right hAB]; linarith
        · have : c₀ * (A : ℝ) ^ (β + 1) ≤ ∑ k ∈ Finset.Icc 1 A, (k : ℝ) ^ β :=
            le_sum_Icc_rpow_explicit β hA1
          rw [show M = A from max_eq_left hBA]; linarith
      have hW_up : discreteWeightSum (discretePowerWeight β) (Finset.Icc a b) ≤
          (1 + 2 * C₀) * (M : ℝ) ^ (β + 1) := by
        rw [hW_eq]
        have hB_le : ∑ k ∈ Finset.Icc 1 B, (k : ℝ) ^ β ≤ C₀ * (M : ℝ) ^ (β + 1) :=
          (sum_Icc_rpow_le_explicit hβ hB1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg B) (Nat.cast_le.mpr (le_max_right A B)) hβp.le)
            hC₀.le)
        have hA_le : ∑ k ∈ Finset.Icc 1 A, (k : ℝ) ^ β ≤ C₀ * (M : ℝ) ^ (β + 1) :=
          (sum_Icc_rpow_le_explicit hβ hA1).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg A) (Nat.cast_le.mpr (le_max_left A B)) hβp.le)
            hC₀.le)
        linarith [Real.one_le_rpow (Nat.one_le_cast.mpr hM1) hβp.le]
      rw [le_div_iff₀ hcard_pos, div_le_iff₀ hcard_pos]
      exact ⟨((mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (Real.rpow_nonneg hMpos.le β)) hcard_up hcard_pos.le (by positivity)).trans_eq
          (by rw [rpow_add_one_eq_mul hMpos β]; ring)).trans hW_low,
        (hW_up.trans_eq (by rw [rpow_add_one_eq_mul hMpos β]; ring)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hMpos.le β))
            hcard_low hMpos.le (by positivity))⟩

/-! ### 3. Divergence Bounds and Muckenhoupt Characterizations -/

private lemma harmonic_dyadic_ge (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (k : ℝ)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpart : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ m) ∪ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, pow_succ]; omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m))
        (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; rw [Finset.mem_Icc] at hk1 hk2; omega
    have hcard : ((Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card : ℝ) = (2 ^ m : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show 2 ^ (m + 1) + 1 - (2 ^ m + 1) = 2 ^ m by
        rw [pow_succ]; omega)
    have htail : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (k : ℝ)⁻¹ := by
      refine (Finset.sum_le_sum fun k hk ↦ inv_anti₀
        (Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hk).1; omega))
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2)).trans' ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      field_simp; rfl
    rw [hpart, Finset.sum_union hdisj, Nat.cast_add, Nat.cast_one]; linarith

private lemma harmonic_le_sum_Icc_rpow_div {β : ℝ} (hβ : β ≤ -1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc (1 : ℕ) N, (k : ℝ)⁻¹ ≤
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β) / (N : ℝ) ^ (β + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
  have hrpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hkpos hNpos)
    ((div_le_one hNpos).mpr (Nat.cast_le.mpr hk.2)) hβ
  have hlhs : ((k : ℝ) / (N : ℝ)) ^ (-1 : ℝ) / (N : ℝ) = (k : ℝ)⁻¹ := by
    rw [Real.rpow_neg_one, inv_div]; field_simp
  have hrhs : ((k : ℝ) / (N : ℝ)) ^ β / (N : ℝ) = (k : ℝ) ^ β / (N : ℝ) ^ (β + 1) := by
    rw [Real.div_rpow hkpos.le hNpos.le, div_div, mul_comm ((N : ℝ) ^ β),
      ← rpow_add_one_eq_mul hNpos β]
  rw [← hlhs, ← hrhs]; exact div_le_div_of_nonneg_right hrpow hNpos.le

private lemma not_isNatDiscreteA1_natPowerWeight_of_le_neg_one {β : ℝ} (hβ : β ≤ -1) :
    ¬ IsNatDiscreteA1 (natDiscretePowerWeight β) := fun hA1 ↦ by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * natDiscreteA1Norm (natDiscretePowerWeight β))
  set N : ℕ := 2 ^ m; have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hbd := hA1.avg_le_norm_mul (isNatDiscreteInterval_Icc hN1)
    (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)
  rw [natDiscreteWeightSum_def, sum_Icc_natPowerWeight_eq,
    natDiscretePowerWeight_of_ne_zero β (by omega), Nat.card_Icc,
    show N + 1 - 1 = N by omega] at hbd
  have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hNpos β)).mpr hbd
  rw [div_div, ← rpow_add_one_eq_mul hNpos β] at hdiv
  linarith [(harmonic_dyadic_ge m).trans (harmonic_le_sum_Icc_rpow_div hβ hN1)]

private lemma not_isNatDiscreteA1_natPowerWeight_of_pos {β : ℝ} (hβ : 0 < β) :
    ¬ IsNatDiscreteA1 (natDiscretePowerWeight β) := fun hA1 ↦ by
  set C : ℝ := max (natDiscreteA1Norm (natDiscretePowerWeight β)) 1
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (4 * C) ^ (1 / β) + 1)
  have hN1 : 1 ≤ N := by
    have : 0 ≤ 2 * (4 * C) ^ (1 / β) := by positivity
    exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hbd := hA1.avg_le_norm_mul (isNatDiscreteInterval_Icc (Nat.zero_le N))
    (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩)
  rw [natDiscreteWeightSum_def, natDiscretePowerWeight_zero, mul_one,
    Nat.card_Icc, Nat.sub_zero, Nat.cast_add, Nat.cast_one] at hbd
  have hlow := le_sum_Icc_upper_half_rpow (β := β) (a := 0) hN1 (by omega)
  rw [min_eq_left (Real.rpow_le_one (by norm_num) (by norm_num) hβ.le)] at hlow
  have h4C : 4 * C < (1 / 2 : ℝ) ^ β * (N : ℝ) ^ β := by
    have hpow := Real.rpow_lt_rpow (by positivity)
      (show (4 * C) ^ (1 / β) < (N : ℝ) / 2 by linarith) hβ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one,
      show (N : ℝ) / 2 = (1 / 2 : ℝ) * (N : ℝ) by ring,
      Real.mul_rpow (by norm_num) hNpos.le] at hpow
  have havg_ge : (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ β * (N : ℝ) ^ β) ≤
      (∑ k ∈ Finset.Icc 0 N, natDiscretePowerWeight β k) / ((N : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hN_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith [Nat.one_le_cast (α := ℝ).mpr hN1]
    exact ((mul_le_mul_of_nonneg_left hN_le (by positivity)).trans_eq
      (by rw [rpow_add_one_eq_mul hNpos β]; ring)).trans hlow
  linarith [le_max_left (natDiscreteA1Norm (natDiscretePowerWeight β)) 1]

private lemma not_isNatDiscreteAp_natPowerWeight_of_le_neg_one {p β : ℝ}
    (hp : 1 < p) (hβ : β ≤ -1) : ¬ IsNatDiscreteAp p (natDiscretePowerWeight β) := fun hAp ↦ by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set β' : ℝ := -β / (p - 1); have hβ' : 0 < β' := div_pos (by linarith) hp1
  set c : ℝ := ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ β') ^ (p - 1)
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (natDiscreteApNorm p (natDiscretePowerWeight β) / c))
  set N : ℕ := 2 ^ m; have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hbd := hAp.pairing_le_norm hp (isNatDiscreteInterval_Icc hN1)
  rw [natDiscreteWeightSum_def, sum_Icc_natPowerWeight_eq, Nat.card_Icc,
    show N + 1 - 1 = N by omega, show ∑ k ∈ Finset.Icc 1 N,
        (natDiscretePowerWeight β k) ^ (-(1 / (p - 1))) = ∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β' by
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [natDiscretePowerWeight_rpow, show β * -(1 / (p - 1)) = β' by dsimp only [β']; ring,
          natDiscretePowerWeight_of_ne_zero β' (by have := (Finset.mem_Icc.mp hk).1; omega)]] at hbd
  have hlow2 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ β' * (N : ℝ) ^ β' ≤
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β') / (N : ℝ) := by
    rw [le_div_iff₀ hNpos]
    have h := le_sum_Icc_rpow_explicit β' hN1
    rw [min_eq_left (Real.rpow_le_one (by norm_num) (by norm_num) hβ'.le),
      rpow_add_one_eq_mul hNpos β'] at h
    linarith
  have hpow2 := Real.rpow_le_rpow (by positivity) hlow2 hp1.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le β'), ← Real.rpow_mul hNpos.le,
    show β' * (p - 1) = -β by dsimp only [β']; field_simp] at hpow2
  have hmul := (mul_le_mul_of_nonneg_left hpow2 (div_nonneg
    (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) β) hNpos.le)).trans hbd
  rw [show ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β) / (N : ℝ)) * (c * (N : ℝ) ^ (-β)) =
      c * ((∑ k ∈ Finset.Icc 1 N, (k : ℝ) ^ β) / (N : ℝ) ^ (β + 1)) by
        rw [Real.rpow_neg hNpos.le, rpow_add_one_eq_mul hNpos β]; field_simp] at hmul
  linarith [(harmonic_dyadic_ge m).trans (harmonic_le_sum_Icc_rpow_div hβ hN1),
    (le_div_iff₀' hc).mpr hmul]

private lemma natDiscreteAp_dual_of_natDiscreteAp {p : ℝ} (hp : 1 < p) {ω : ℕ → ℝ}
    (hω : IsNatDiscreteAp p ω) :
    IsNatDiscreteAp (p / (p - 1)) (fun k ↦ (ω k) ^ (-(1 / (p - 1)))) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hq1 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  have hq1_pos : 0 < p / (p - 1) - 1 := sub_pos.mpr hq
  refine ⟨fun k ↦ Real.rpow_pos_of_pos (hω.isNatDiscreteWeight.pos k) _, hq.le,
    lt_of_le_of_lt (b := ENNReal.ofReal (natDiscreteApNorm p ω ^ (p / (p - 1) - 1)))
      ((natDiscreteApChar_le_iff hq).mpr fun J hJ ↦ ?_) ENNReal.ofReal_lt_top⟩
  rw [natDiscreteApTerm_def]
  have hW : 0 ≤ natDiscreteWeightSum ω J / (J.card : ℝ) :=
    div_nonneg (hω.isNatDiscreteWeight.natDiscreteWeightSum_nonneg J) (Nat.cast_nonneg _)
  have hS : 0 ≤ (∑ k ∈ J, (ω k) ^ (-(1 / (p - 1)))) / (J.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hω.isNatDiscreteWeight.nonneg k) _)
      (Nat.cast_nonneg _)
  have hpow := Real.rpow_le_rpow (by positivity) (hω.pairing_le_norm hp hJ) hq1_pos.le
  rw [Real.mul_rpow hW (by positivity), ← Real.rpow_mul hS, mul_comm,
    show (p - 1) * (p / (p - 1) - 1) = 1 by rw [hq1]; exact mul_one_div_cancel hp1.ne',
    Real.rpow_one] at hpow
  have hdual_w : ∀ k : ℕ, ((ω k) ^ (-(1 / (p - 1)))) ^ (-(1 / (p / (p - 1) - 1))) = ω k :=
    fun k ↦ by
      rw [← Real.rpow_mul (hω.isNatDiscreteWeight.nonneg k), hq1,
        show -(1 / (p - 1)) * -(1 / (1 / (p - 1))) = 1 by field_simp, Real.rpow_one]
  exact ENNReal.ofReal_le_ofReal (by simpa only [natDiscreteWeightSum_def, hdual_w] using hpow)

/-- Sharp characterization of discrete power weights in `A₁(ℤ)`:
`ω_β ∈ A₁(ℤ) ↔ -1 < β ∧ β ≤ 0`. -/
public theorem isDiscreteA1_discretePowerWeight_iff (β : ℝ) :
    IsDiscreteA1 (discretePowerWeight β) ↔ -1 < β ∧ β ≤ 0 := by
  constructor
  · intro hA1
    have hle := natDiscreteApChar_comp_natCast_le le_rfl (discretePowerWeight β)
    simp only [natDiscreteApChar_one, discreteApChar_one, discretePowerWeight_natCast] at hle
    have hnat : IsNatDiscreteA1 (natDiscretePowerWeight β) :=
      ⟨isNatDiscreteWeight_natDiscretePowerWeight β, hle.trans_lt hA1.char_lt_top⟩
    exact ⟨by_contra fun h ↦ not_isNatDiscreteA1_natPowerWeight_of_le_neg_one (not_lt.mp h) hnat,
      by_contra fun h ↦ not_isNatDiscreteA1_natPowerWeight_of_pos (not_le.mp h) hnat⟩
  · rintro ⟨hβ1, hβ0⟩
    obtain ⟨_, C, _, hC, havg⟩ := discreteWeightSum_powerWeight_Icc_avg_bounds hβ1
    refine (isDiscreteA1_iff_max_inv (isDiscreteWeight_discretePowerWeight β)).mpr ⟨C, hC, ?_⟩
    rintro J ⟨a, b, hab, rfl⟩ k hk
    set M : ℕ := max (max a.natAbs b.natAbs) 1
    have hwk_ge : (M : ℝ) ^ β ≤ discretePowerWeight β k := by
      rw [discretePowerWeight_eq_natAbs]
      by_cases hk0 : k.natAbs = 0
      · rw [hk0, natDiscretePowerWeight_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr (le_max_right _ _)) hβ0
      · rw [natDiscretePowerWeight_of_ne_zero β hk0]; rw [Finset.mem_Icc] at hk
        exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
          (Nat.cast_le.mpr (le_trans (by omega : k.natAbs ≤ max a.natAbs b.natAbs)
            (le_max_left _ _))) hβ0
    rw [← div_eq_mul_inv, div_le_iff₀ (discretePowerWeight_pos β k)]
    exact (havg a b hab).2.trans (mul_le_mul_of_nonneg_left hwk_ge hC.le)

/-- Sharp characterization of discrete power weights in `A₁(ℕ)`:
`ω_β ∈ A₁(ℕ) ↔ -1 < β ∧ β ≤ 0`. -/
public theorem isNatDiscreteA1_natDiscretePowerWeight_iff (β : ℝ) :
    IsNatDiscreteA1 (natDiscretePowerWeight β) ↔ -1 < β ∧ β ≤ 0 := by
  refine ⟨fun hA1 ↦ ⟨by_contra fun h ↦
      not_isNatDiscreteA1_natPowerWeight_of_le_neg_one (not_lt.mp h) hA1,
    by_contra fun h ↦ not_isNatDiscreteA1_natPowerWeight_of_pos (not_le.mp h) hA1⟩, fun hβ ↦ ?_⟩
  have hle := natDiscreteApChar_comp_natCast_le le_rfl (discretePowerWeight β)
  simp only [natDiscreteApChar_one, discreteApChar_one, discretePowerWeight_natCast] at hle
  exact ⟨isNatDiscreteWeight_natDiscretePowerWeight β,
    hle.trans_lt ((isDiscreteA1_discretePowerWeight_iff β).mpr hβ).char_lt_top⟩

private lemma neg_one_lt_and_lt_sub_one_of_isNatDiscreteAp {p : ℝ} (hp : 1 < p) {β : ℝ}
    (hAp : IsNatDiscreteAp p (natDiscretePowerWeight β)) : -1 < β ∧ β < p - 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 < p / (p - 1) := by rw [one_lt_div hp1]; linarith
  have hdual := natDiscreteAp_dual_of_natDiscreteAp hp hAp
  rw [show (fun k ↦ (natDiscretePowerWeight β k) ^ (-(1 / (p - 1)))) =
      natDiscretePowerWeight (-β / (p - 1)) by
        ext k; rw [natDiscretePowerWeight_rpow]; congr 1; ring] at hdual
  have hβ2' : -1 < -β / (p - 1) := by_contra fun h ↦
    not_isNatDiscreteAp_natPowerWeight_of_le_neg_one hq (not_lt.mp h) hdual
  exact ⟨by_contra fun h ↦ not_isNatDiscreteAp_natPowerWeight_of_le_neg_one hp (not_lt.mp h) hAp,
    by linarith [(lt_div_iff₀ hp1).mp hβ2']⟩

/-- Sharp characterization of discrete power weights in `Aₚ(ℤ)` for `1 < p`:
`ω_β ∈ Aₚ(ℤ) ↔ -1 < β ∧ β < p - 1`. -/
public theorem isDiscreteAp_discretePowerWeight_iff {p : ℝ} (hp : 1 < p) (β : ℝ) :
    IsDiscreteAp p (discretePowerWeight β) ↔ -1 < β ∧ β < p - 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  constructor
  · intro hAp
    have hle := natDiscreteApChar_comp_natCast_le hp.le (discretePowerWeight β)
    simp only [discretePowerWeight_natCast] at hle
    exact neg_one_lt_and_lt_sub_one_of_isNatDiscreteAp hp
      ⟨isNatDiscreteWeight_natDiscretePowerWeight β, hp.le, hle.trans_lt hAp.char_lt_top⟩
  · rintro ⟨hβ1, hβ2⟩
    set β' : ℝ := -β / (p - 1)
    obtain ⟨_, C₁, _, hC₁, havg₁⟩ := discreteWeightSum_powerWeight_Icc_avg_bounds hβ1
    obtain ⟨_, C₂, _, hC₂, havg₂⟩ := discreteWeightSum_powerWeight_Icc_avg_bounds
      (show -1 < β' by rw [lt_div_iff₀ hp1]; linarith)
    refine ⟨isDiscreteWeight_discretePowerWeight β, hp.le,
      lt_of_le_of_lt (b := ENNReal.ofReal (C₁ * C₂ ^ (p - 1)))
        ((discreteApChar_le_iff hp).mpr ?_) ENNReal.ofReal_lt_top⟩
    rintro J ⟨a, b, hab, rfl⟩
    set M : ℕ := max (max a.natAbs b.natAbs) 1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [discreteApTerm_def, show ∑ k ∈ Finset.Icc a b,
        (discretePowerWeight β k) ^ (-(1 / (p - 1))) =
        discreteWeightSum (discretePowerWeight β') (Finset.Icc a b) by
      rw [discreteWeightSum_def]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [discretePowerWeight_rpow]; congr 1; dsimp only [β']; ring]
    have hS0 : 0 ≤ discreteWeightSum (discretePowerWeight β') (Finset.Icc a b) /
        ((Finset.Icc a b).card : ℝ) :=
      div_nonneg ((isDiscreteWeight_discretePowerWeight β').discreteWeightSum_nonneg _)
        (Nat.cast_nonneg _)
    have hpow2 := Real.rpow_le_rpow hS0 (havg₂ a b hab).2 hp1.le
    rw [Real.mul_rpow hC₂.le (Real.rpow_nonneg hMpos.le β'), ← Real.rpow_mul hMpos.le,
      show β' * (p - 1) = -β by dsimp only [β']; field_simp] at hpow2
    refine ENNReal.ofReal_le_ofReal <| (mul_le_mul (havg₁ a b hab).2 hpow2
      (Real.rpow_nonneg hS0 _) (by positivity)).trans_eq ?_
    rw [show (C₁ * (M : ℝ) ^ β) * (C₂ ^ (p - 1) * (M : ℝ) ^ (-β)) =
      C₁ * C₂ ^ (p - 1) * ((M : ℝ) ^ β * (M : ℝ) ^ (-β)) by ring,
      ← Real.rpow_add hMpos, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Sharp characterization of discrete power weights in `Aₚ(ℕ)` for `1 < p`:
`ω_β ∈ Aₚ(ℕ) ↔ -1 < β ∧ β < p - 1`. -/
public theorem isNatDiscreteAp_natDiscretePowerWeight_iff {p : ℝ} (hp : 1 < p) (β : ℝ) :
    IsNatDiscreteAp p (natDiscretePowerWeight β) ↔ -1 < β ∧ β < p - 1 := by
  refine ⟨neg_one_lt_and_lt_sub_one_of_isNatDiscreteAp hp, fun hβ ↦ ?_⟩
  have hle := natDiscreteApChar_comp_natCast_le hp.le (discretePowerWeight β)
  simp only [discretePowerWeight_natCast] at hle
  exact ⟨isNatDiscreteWeight_natDiscretePowerWeight β, hp.le,
    hle.trans_lt ((isDiscreteAp_discretePowerWeight_iff hp β).mpr hβ).char_lt_top⟩

/-- Sharp characterization of discrete power weights in `A_∞(ℤ)`: `ω_β ∈ A_∞(ℤ) ↔ -1 < β`. -/
public theorem isDiscreteAInfty_discretePowerWeight_iff (β : ℝ) :
    IsDiscreteAInfty (discretePowerWeight β) ↔ -1 < β := by
  refine ⟨fun ⟨p, hp, hAp⟩ ↦ ?_, fun hβ ↦ ((isDiscreteAp_discretePowerWeight_iff
      (lt_of_lt_of_le one_lt_two (le_max_left 2 (β + 2))) β).mpr
    ⟨hβ, by linarith [le_max_right 2 (β + 2)]⟩).isDiscreteAInfty⟩
  rcases eq_or_lt_of_le hp with rfl | hp'
  · exact ((isDiscreteA1_discretePowerWeight_iff β).mp (isDiscreteAp_one_iff.mp hAp)).1
  · exact ((isDiscreteAp_discretePowerWeight_iff hp' β).mp hAp).1

/-- Sharp characterization of discrete power weights in `A_∞(ℕ)`: `ω_β ∈ A_∞(ℕ) ↔ -1 < β`. -/
public theorem isNatDiscreteAInfty_natDiscretePowerWeight_iff (β : ℝ) :
    IsNatDiscreteAInfty (natDiscretePowerWeight β) ↔ -1 < β := by
  refine ⟨fun ⟨p, hp, hAp⟩ ↦ ?_, fun hβ ↦ ((isNatDiscreteAp_natDiscretePowerWeight_iff
      (lt_of_lt_of_le one_lt_two (le_max_left 2 (β + 2))) β).mpr
    ⟨hβ, by linarith [le_max_right 2 (β + 2)]⟩).isNatDiscreteAInfty⟩
  rcases eq_or_lt_of_le hp with rfl | hp'
  · exact ((isNatDiscreteA1_natDiscretePowerWeight_iff β).mp (isNatDiscreteAp_one_iff.mp hAp)).1
  · exact ((isNatDiscreteAp_natDiscretePowerWeight_iff hp' β).mp hAp).1

end MeasureTheory
