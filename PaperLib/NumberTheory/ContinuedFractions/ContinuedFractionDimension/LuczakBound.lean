module

public import PaperLib.NumberTheory.ContinuedFractions.ContinuedFractionDimension.DigitCylinder

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.ContinuedFractions.Luczak
import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import PaperLib.NumberTheory.ContinuedFractions.ContinuedFractionDimension.ScaledBlock

/-!
# Ramharter's Exact Formula and Łuczak's Super-Exponential Hausdorff Dimension Theorem

Determines the exact Hausdorff dimension of the set `nondecDigitSet` of numbers in `(0, 1)` with
non-decreasing regular continued-fraction partial quotients (Ramharter 1985) and of all four
super-exponential partial-quotient sets for bases `a > 1` and `b > 1` (Łuczak 1997):

1. **Super-exponential partial-quotient sets (`superExpLimsupSet`, `superExpSet`,
   `superExpNondecLimsupSet`, `superExpNondecSet`)**:
   - `superExpLimsupSet a b = {x ∈ (0, 1) | ∃ᶠ n in atTop, a ^ (b ^ n) ≤ cfDigit x n}`,
   - `superExpSet a b = {x ∈ (0, 1) | ∀ n ≥ 1, a ^ (b ^ n) ≤ cfDigit x n}`,
   - `superExpNondecLimsupSet a b = superExpLimsupSet a b ∩ nondecDigitSet`,
   - `superExpNondecSet a b = superExpSet a b ∩ nondecDigitSet`,
   together with inclusion lemmas and irrationality for `a > 1`, `b > 1`.
2. **Ramharter's exact formula (`dimH_nondecDigitSet`)**: pairs the dyadic scaled-block lower bound
   `dimH (scaledBlockSet (fun n ↦ 2 ^ n)) = 1 / 2` with `dimH_nondecDigitSet_le` to prove
   `dimH nondecDigitSet = 1 / 2`.
3. **Łuczak's super-exponential dimension theorem (`le_dimH_superExpNondecSet`,
   `dimH_superExpLimsupSet_le`, `dimH_superExpNondecSet`, `dimH_superExpSet`,
   `dimH_superExpNondecLimsupSet`, `dimH_superExpLimsupSet`)**: for all real `a > 1` and `b > 1`,
   all four sets have Hausdorff dimension `ENNReal.ofReal (1 / (b + 1))`, proved via the
   monotone scaled-block lower bound `t_n = max 2 ⌈a ^ (b ^ n)⌉₊` and Łuczak's bounded-product
   tail-cylinder dyadic shell covering.

## Main declarations

- **Super-exponential sets**: `PaperLib.GenContFract.superExpLimsupSet`,
  `PaperLib.GenContFract.superExpLimsupSet_def`, `PaperLib.GenContFract.mem_superExpLimsupSet_iff`,
  `PaperLib.GenContFract.superExpSet`, `PaperLib.GenContFract.superExpSet_def`,
  `PaperLib.GenContFract.mem_superExpSet_iff`, `PaperLib.GenContFract.superExpNondecLimsupSet`,
  `PaperLib.GenContFract.superExpNondecLimsupSet_def`,
  `PaperLib.GenContFract.mem_superExpNondecLimsupSet_iff`,
  `PaperLib.GenContFract.superExpNondecSet`, `PaperLib.GenContFract.superExpNondecSet_def`,
  `PaperLib.GenContFract.mem_superExpNondecSet_iff`,
  `PaperLib.GenContFract.superExpLimsupSet_subset_Ioo`,
  `PaperLib.GenContFract.superExpSet_subset_Ioo`,
  `PaperLib.GenContFract.superExpNondecLimsupSet_subset_nondecDigitSet`,
  `PaperLib.GenContFract.superExpNondecSet_subset_nondecDigitSet`,
  `PaperLib.GenContFract.superExpSet_subset_superExpLimsupSet`,
  `PaperLib.GenContFract.superExpNondecSet_subset_superExpSet`,
  `PaperLib.GenContFract.superExpNondecSet_subset_superExpNondecLimsupSet`,
  `PaperLib.GenContFract.superExpNondecLimsupSet_subset_superExpLimsupSet`,
  `PaperLib.GenContFract.superExpNondecSet_subset_superExpLimsupSet`,
  `PaperLib.GenContFract.irrational_of_mem_superExpLimsupSet`.
- **Ramharter's exact theorem**: `PaperLib.GenContFract.dimH_nondecDigitSet`.
- **Łuczak's super-exponential theorem & witness**:
  `PaperLib.GenContFract.le_dimH_superExpNondecSet`,
  `PaperLib.GenContFract.dimH_superExpLimsupSet_le`,
  `PaperLib.GenContFract.dimH_superExpNondecSet`, `PaperLib.GenContFract.dimH_superExpSet`,
  `PaperLib.GenContFract.dimH_superExpNondecLimsupSet`,
  `PaperLib.GenContFract.dimH_superExpLimsupSet`,
  `PaperLib.GenContFract.infEvalInt_mem_superExpNondecSet`.
-/

public section

namespace PaperLib.GenContFract

open _root_.GenContFract
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Super-Exponential Partial-Quotient Sets -/

section SuperExpDefs

/-- Limsup super-exponential partial-quotient set
`{x ∈ (0, 1) | ∃ᶠ n in atTop, a ^ (b ^ n) ≤ cfDigit x n}`. -/
noncomputable def superExpLimsupSet (a b : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∃ᶠ n in atTop, a ^ (b ^ n) ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `PaperLib.GenContFract.superExpLimsupSet`. -/
theorem superExpLimsupSet_def (a b : ℝ) :
    superExpLimsupSet a b =
      {x ∈ Ioo (0 : ℝ) 1 | ∃ᶠ n in atTop, a ^ (b ^ n) ≤ (cfDigit x n : ℝ)} := by rfl

@[grind =]
theorem mem_superExpLimsupSet_iff {a b x : ℝ} :
    x ∈ superExpLimsupSet a b ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∃ᶠ n in atTop, a ^ (b ^ n) ≤ (cfDigit x n : ℝ) := by rfl

/-- Uniform super-exponential partial-quotient set
`{x ∈ (0, 1) | ∀ n ≥ 1, a ^ (b ^ n) ≤ cfDigit x n}`. -/
noncomputable def superExpSet (a b : ℝ) : Set ℝ :=
  {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → a ^ (b ^ n) ≤ (cfDigit x n : ℝ)}

/-- Definitional unfolding of `PaperLib.GenContFract.superExpSet`. -/
theorem superExpSet_def (a b : ℝ) :
    superExpSet a b =
      {x ∈ Ioo (0 : ℝ) 1 | ∀ n, 1 ≤ n → a ^ (b ^ n) ≤ (cfDigit x n : ℝ)} := by rfl

@[grind =]
theorem mem_superExpSet_iff {a b x : ℝ} :
    x ∈ superExpSet a b ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ ∀ n, 1 ≤ n → a ^ (b ^ n) ≤ (cfDigit x n : ℝ) := by rfl

/-- Non-decreasing limsup super-exponential partial-quotient set
`superExpLimsupSet a b ∩ nondecDigitSet`. -/
noncomputable def superExpNondecLimsupSet (a b : ℝ) : Set ℝ :=
  superExpLimsupSet a b ∩ nondecDigitSet

/-- Definitional unfolding of `PaperLib.GenContFract.superExpNondecLimsupSet`. -/
theorem superExpNondecLimsupSet_def (a b : ℝ) :
    superExpNondecLimsupSet a b = superExpLimsupSet a b ∩ nondecDigitSet := by rfl

@[grind =]
theorem mem_superExpNondecLimsupSet_iff {a b x : ℝ} :
    x ∈ superExpNondecLimsupSet a b ↔ x ∈ superExpLimsupSet a b ∧ x ∈ nondecDigitSet := by rfl

/-- Non-decreasing uniform super-exponential partial-quotient set
`superExpSet a b ∩ nondecDigitSet`. -/
noncomputable def superExpNondecSet (a b : ℝ) : Set ℝ := superExpSet a b ∩ nondecDigitSet

/-- Definitional unfolding of `PaperLib.GenContFract.superExpNondecSet`. -/
theorem superExpNondecSet_def (a b : ℝ) :
    superExpNondecSet a b = superExpSet a b ∩ nondecDigitSet := by rfl

@[grind =]
theorem mem_superExpNondecSet_iff {a b x : ℝ} :
    x ∈ superExpNondecSet a b ↔ x ∈ superExpSet a b ∧ x ∈ nondecDigitSet := by rfl

/-- Inclusion `superExpLimsupSet a b ⊆ (0, 1)`. -/
theorem superExpLimsupSet_subset_Ioo (a b : ℝ) : superExpLimsupSet a b ⊆ Ioo (0 : ℝ) 1 := by
  exact fun _ hx ↦ hx.1

/-- Inclusion `superExpSet a b ⊆ (0, 1)`. -/
theorem superExpSet_subset_Ioo (a b : ℝ) : superExpSet a b ⊆ Ioo (0 : ℝ) 1 := by
  exact fun _ hx ↦ hx.1

/-- Inclusion `superExpNondecLimsupSet a b ⊆ nondecDigitSet`. -/
theorem superExpNondecLimsupSet_subset_nondecDigitSet (a b : ℝ) :
    superExpNondecLimsupSet a b ⊆ nondecDigitSet := by exact fun _ hx ↦ hx.2

/-- Inclusion `superExpNondecSet a b ⊆ nondecDigitSet`. -/
theorem superExpNondecSet_subset_nondecDigitSet (a b : ℝ) :
    superExpNondecSet a b ⊆ nondecDigitSet := by exact fun _ hx ↦ hx.2

/-- Every point of `superExpSet a b` belongs to `superExpLimsupSet a b`. -/
theorem superExpSet_subset_superExpLimsupSet (a b : ℝ) :
    superExpSet a b ⊆ superExpLimsupSet a b := by
  exact fun _ hx ↦ ⟨hx.1, (eventually_ge_atTop 1 |>.mono fun n hn ↦ hx.2 n hn).frequently⟩

/-- Every point of `superExpNondecSet a b` belongs to `superExpSet a b`. -/
theorem superExpNondecSet_subset_superExpSet (a b : ℝ) :
    superExpNondecSet a b ⊆ superExpSet a b := by exact fun _ hx ↦ hx.1

/-- Every point of `superExpNondecSet a b` belongs to `superExpNondecLimsupSet a b`. -/
theorem superExpNondecSet_subset_superExpNondecLimsupSet (a b : ℝ) :
    superExpNondecSet a b ⊆ superExpNondecLimsupSet a b := by
  exact fun _ hx ↦ ⟨superExpSet_subset_superExpLimsupSet a b hx.1, hx.2⟩

/-- Every point of `superExpNondecLimsupSet a b` belongs to `superExpLimsupSet a b`. -/
theorem superExpNondecLimsupSet_subset_superExpLimsupSet (a b : ℝ) :
    superExpNondecLimsupSet a b ⊆ superExpLimsupSet a b := by exact fun _ hx ↦ hx.1

/-- Every point of `superExpNondecSet a b` belongs to `superExpLimsupSet a b`. -/
theorem superExpNondecSet_subset_superExpLimsupSet (a b : ℝ) :
    superExpNondecSet a b ⊆ superExpLimsupSet a b := by
  exact (superExpNondecSet_subset_superExpSet a b).trans (superExpSet_subset_superExpLimsupSet a b)

/-- When `1 < a` and `1 < b`, every element of `superExpLimsupSet a b` is irrational. -/
theorem irrational_of_mem_superExpLimsupSet {a b x : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hx : x ∈ superExpLimsupSet a b) : Irrational x := by
  by_contra hrat
  have hev0 := eventually_cfDigit_eq_zero_of_not_irrational (Ioo_subset_Ico_self hx.1) hrat
  obtain ⟨n, h0, hge⟩ := (hev0.and_frequently hx.2).exists
  have h1lt : (1 : ℝ) < a ^ (b ^ n) :=
    Real.one_lt_rpow ha (pow_pos (by linarith) n)
  rw [h0, Nat.cast_zero] at hge
  linarith

end SuperExpDefs

/-! ### 2. Ramharter's Exact Hausdorff Dimension Formula -/

section RamharterExact

/-- **Ramharter's exact theorem (1985)**: the set `nondecDigitSet` of numbers in `(0, 1)` with
non-decreasing continued-fraction partial quotients has Hausdorff dimension `1 / 2`. -/
theorem dimH_nondecDigitSet : dimH nondecDigitSet = 1 / 2 := by
  refine le_antisymm dimH_nondecDigitSet_le ?_
  have ht_mono : ∀ n, 1 ≤ n → (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := fun n _ ↦
    Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
  have hsub : scaledBlockSet (fun n ↦ 2 ^ n) ⊆ nondecDigitSet := fun x hx ↦ by
    have hlt := scaledBlockSet_subset_of_monotone ht_mono hx
    exact mem_nondecDigitSet_iff.mpr ⟨hlt.1, fun n hn ↦ (hlt.2 n hn).le⟩
  exact dimH_scaledBlockSet_two_pow ▸ dimH_mono hsub

end RamharterExact

/-! ### 3. Private Asymptotic and Growth Helpers -/

section AsymptoticHelpers

private lemma tendsto_nat_pow_div_pow_zero {b : ℝ} (hb : 1 < b) (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d / b ^ n) atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  have hlog : 0 < Real.log b := Real.log_pos hb
  have h1 : Tendsto (fun x : ℝ ↦ x ^ d * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d
  have h2 : Tendsto (fun n : ℕ ↦ Real.log b * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hlog tendsto_natCast_atTop_atTop
  have h3 := (h1.comp h2).div_const (Real.log b ^ d)
  rw [zero_div] at h3
  refine h3.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hbn : b ^ n = Real.exp (Real.log b * (n : ℝ)) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hb0]
  rw [mul_pow, Real.exp_neg, ← div_eq_mul_inv, ← hbn]
  field_simp [(pow_pos hlog d).ne']

private lemma sum_geom_range_le_inv_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, x ^ i ≤ (1 - x)⁻¹ := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, le_div_iff₀ h1x]
  have hid := geom_sum_mul_neg x n
  have hpow : 0 ≤ x ^ n := pow_nonneg hx0 n
  linarith

private lemma sum_geom_Icc_one {b : ℝ} (hb : b ≠ 1) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, b ^ k) = b * (b ^ n - 1) / (b - 1) := by
  have hIcc : (∑ k ∈ Finset.Icc 1 n, b ^ k) = ∑ j ∈ Finset.range n, b ^ (j + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_comm]
  rw [hIcc]
  have hmul : (∑ j ∈ Finset.range n, b ^ (j + 1)) * (b - 1) = b * (b ^ n - 1) := by
    have h1 : (∑ j ∈ Finset.range n, b ^ (j + 1)) = b * ∑ j ∈ Finset.range n, b ^ j := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [h1, mul_assoc, geom_sum_mul b n]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hb) hmul

private lemma rpow_geom_bounds {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (k : ℕ) :
    a ^ (b ^ k) ≤ ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ) ∧
      ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ) ≤ 2 * a ^ (b ^ k) := by
  have hb_ge : 1 ≤ b ^ k := one_le_pow₀ hb.le
  have ha_ge : a ≤ a ^ (b ^ k) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ha.le hb_ge
  have h1 : a ^ (b ^ k) ≤ ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈a ^ (b ^ k)⌉₊)
  have h2 : ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ) ≤ 2 * a ^ (b ^ k) := by
    rcases le_or_gt ⌈a ^ (b ^ k)⌉₊ 2 with hle | hgt
    · rw [max_eq_left hle]; norm_num; linarith
    · rw [max_eq_right hgt.le]
      have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a ^ (b ^ k))).le
      linarith
  exact ⟨h1, h2⟩

private lemma log_rpow_geom_bounds {a b : ℝ} (ha : 1 < a) (hb : 1 < b) (k : ℕ) :
    b ^ k * Real.log a ≤ Real.log ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ) ∧
      Real.log ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ) ≤ b ^ k * Real.log a + Real.log 2 := by
  obtain ⟨h1, h2⟩ := rpow_geom_bounds ha hb k
  have ha0 : 0 < a := by linarith
  have hp0 : 0 < a ^ (b ^ k) := Real.rpow_pos_of_pos ha0 _
  refine ⟨?_, ?_⟩
  · have hlog := Real.log_le_log hp0 h1
    rwa [Real.log_rpow ha0] at hlog
  · have hlog := Real.log_le_log (lt_of_lt_of_le hp0 h1) h2
    rw [Real.log_mul (by norm_num) hp0.ne', Real.log_rpow ha0] at hlog
    linarith

private lemma tendsto_scaledBlockRatio_superExp {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    Tendsto (fun n : ℕ ↦
      (2 * Real.log ((n + 1).factorial : ℝ) +
        Real.log ((max 2 ⌈a ^ (b ^ (n + 1))⌉₊ : ℕ) : ℝ)) /
        Real.log (∏ k ∈ Finset.Icc 1 n, ((max 2 ⌈a ^ (b ^ k)⌉₊ : ℕ) : ℝ)))
      atTop (𝓝 (b - 1)) := by
  let t : ℕ → ℕ := fun k ↦ max 2 ⌈a ^ (b ^ k)⌉₊
  have ht2 : ∀ k, 2 ≤ t k := fun k ↦ le_max_left 2 _
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hb0 : 0 < b := by linarith
  have hb1 : b ≠ 1 := hb.ne'
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb
  let C : ℕ → ℝ := fun n ↦ b ^ n * Real.log a
  have hC_pos : ∀ n, 0 < C n := fun n ↦ mul_pos (pow_pos hb0 n) hloga
  have hnum_tend : Tendsto (fun n : ℕ ↦
      (2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) / C n)
      atTop (𝓝 b) := by
    have h_err : Tendsto (fun n : ℕ ↦
        (2 * ((n + 1 : ℝ) ^ 2) + Real.log 2) / C n) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          (2 / Real.log a) * (((n + 1 : ℕ) : ℝ) ^ 2 / b ^ (n + 1)) * b) atTop (𝓝 0) := by
        have hpow := (tendsto_nat_pow_div_pow_zero hb 2).comp (tendsto_add_atTop_nat 1)
        have hmul := (hpow.const_mul (2 / Real.log a)).mul_const b
        rw [mul_zero, zero_mul] at hmul
        exact hmul.congr fun _ ↦ rfl
      have h2 : Tendsto (fun n : ℕ ↦ (Real.log 2 / Real.log a) * ((n : ℝ) ^ 0 / b ^ n))
          atTop (𝓝 0) := by
        have hmul := (tendsto_nat_pow_div_pow_zero hb 0).const_mul (Real.log 2 / Real.log a)
        rwa [mul_zero] at hmul
      simpa only [add_zero] using (h1.add h2).congr fun n ↦ by
        dsimp only [C]
        push_cast
        rw [pow_succ']
        field_simp [(pow_pos hb0 n).ne', hb0.ne', hloga.ne']
        ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using h_err.const_add b) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hfac : 0 ≤ Real.log ((n + 1).factorial : ℝ) :=
        Real.log_nonneg (by exact_mod_cast Nat.factorial_pos (n + 1))
      have hlogt := (log_rpow_geom_bounds ha hb (n + 1)).1
      rw [le_div_iff₀ (hC_pos n)]
      have hpow : b * C n = b ^ (n + 1) * Real.log a := by dsimp [C]; rw [pow_succ']; ring
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hfac_le : Real.log ((n + 1).factorial : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by
        have h1 : ((n + 1).factorial : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (n + 1) := by
          exact_mod_cast Nat.factorial_le_pow (n + 1)
        have h2 := Real.log_le_log (by exact_mod_cast Nat.factorial_pos (n + 1)) h1
        rw [Real.log_pow] at h2
        have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
        push_cast at h2 h3
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
      have hlogt := (log_rpow_geom_bounds ha hb (n + 1)).2
      rw [div_le_iff₀ (hC_pos n)]
      have hmul_eq : (b + (2 * ((n + 1 : ℝ) ^ 2) + Real.log 2) / C n) * C n =
          b ^ (n + 1) * Real.log a + 2 * ((n + 1 : ℝ) ^ 2) + Real.log 2 := by
        dsimp only [C]; field_simp [(pow_pos hb0 n).ne', hloga.ne']; rw [pow_succ']; ring
      linarith
  have hden_tend : Tendsto (fun n : ℕ ↦
      Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) / C n)
      atTop (𝓝 (b / (b - 1))) := by
    have hgeom : Tendsto (fun n : ℕ ↦ b * (b ^ n - 1) / ((b - 1) * b ^ n))
        atTop (𝓝 (b / (b - 1))) := by
      have hinv : Tendsto (fun n : ℕ ↦ (b⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb)
      have hlim : Tendsto (fun n : ℕ ↦ (b / (b - 1)) * (1 - (b⁻¹) ^ n))
          atTop (𝓝 (b / (b - 1))) := by
        simpa only [sub_zero, mul_one] using (hinv.const_sub 1).const_mul (b / (b - 1))
      refine hlim.congr fun n ↦ ?_
      rw [inv_pow]
      field_simp [(pow_pos hb0 n).ne', hbm1.ne']
    have herr : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log 2 / C n) atTop (𝓝 0) := by
      have h := (tendsto_nat_pow_div_pow_zero hb 1).const_mul (Real.log 2 / Real.log a)
      rw [mul_zero] at h
      refine h.congr fun n ↦ ?_
      dsimp only [C]; rw [pow_one]; field_simp [(pow_pos hb0 n).ne', hloga.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgeom
      (by simpa only [add_zero] using hgeom.add herr) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hlogp : Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 n, Real.log (t k : ℝ) :=
        Real.log_prod (s := Finset.Icc 1 n) (f := fun k ↦ (t k : ℝ))
          fun k _ ↦ by exact_mod_cast (by have := ht2 k; omega : t k ≠ 0)
      have hsum_lo : (∑ k ∈ Finset.Icc 1 n, b ^ k) * Real.log a ≤
          ∑ k ∈ Finset.Icc 1 n, Real.log (t k : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ ↦ (log_rpow_geom_bounds ha hb k).1
      rw [sum_geom_Icc_one hb1 n] at hsum_lo
      rw [hlogp, div_le_div_iff₀ (mul_pos hbm1 (pow_pos hb0 n)) (hC_pos n)]
      dsimp only [C]
      calc b * (b ^ n - 1) * (b ^ n * Real.log a)
          = (b * (b ^ n - 1) / (b - 1) * Real.log a) * ((b - 1) * b ^ n) := by
              field_simp [hbm1.ne']
        _ ≤ (∑ k ∈ Finset.Icc 1 n, Real.log (t k : ℝ)) * ((b - 1) * b ^ n) :=
              mul_le_mul_of_nonneg_right hsum_lo (mul_nonneg hbm1.le (pow_nonneg hb0.le n))
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hlogp : Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 n, Real.log (t k : ℝ) :=
        Real.log_prod (s := Finset.Icc 1 n) (f := fun k ↦ (t k : ℝ))
          fun k _ ↦ by exact_mod_cast (by have := ht2 k; omega : t k ≠ 0)
      have hsum_hi : ∑ k ∈ Finset.Icc 1 n, Real.log (t k : ℝ) ≤
          (∑ k ∈ Finset.Icc 1 n, b ^ k) * Real.log a + (n : ℝ) * Real.log 2 := by
        calc ∑ k ∈ Finset.Icc 1 n, Real.log (t k : ℝ)
            ≤ ∑ k ∈ Finset.Icc 1 n, (b ^ k * Real.log a + Real.log 2) :=
              Finset.sum_le_sum fun k _ ↦ (log_rpow_geom_bounds ha hb k).2
          _ = (∑ k ∈ Finset.Icc 1 n, b ^ k) * Real.log a + (n : ℝ) * Real.log 2 := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc,
                Nat.add_sub_cancel, nsmul_eq_mul]
      rw [sum_geom_Icc_one hb1 n] at hsum_hi
      rw [hlogp, div_le_iff₀ (hC_pos n)]
      have hmul_eq : (b * (b ^ n - 1) / ((b - 1) * b ^ n) + (n : ℝ) * Real.log 2 / C n) * C n =
          b * (b ^ n - 1) / (b - 1) * Real.log a + (n : ℝ) * Real.log 2 := by
        dsimp only [C]; field_simp [(pow_pos hb0 n).ne', hbm1.ne', hloga.ne']
      linarith
  have hdiv := hnum_tend.div hden_tend (div_ne_zero hb0.ne' hbm1.ne')
  have hlim_eq : b / (b / (b - 1)) = b - 1 := by field_simp [hb0.ne', hbm1.ne']
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rw [Pi.div_apply]
  dsimp only [t]
  field_simp [(hC_pos n).ne']

private lemma real_pow_mul_exp_neg_le {η : ℝ} (hη : 0 < η) {u : ℝ} (hu : 0 < u)
    {m : ℕ} (hm : 1 ≤ m) :
    u ^ m * Real.exp (-η * u) ≤ ((m : ℝ) / η) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (η / (m : ℝ)) * u ≤ Real.exp ((η / (m : ℝ)) * u) := by
    linarith [Real.add_one_le_exp ((η / (m : ℝ)) * u - 1),
      Real.exp_le_exp.mpr (by linarith : (η / (m : ℝ)) * u - 1 ≤ (η / (m : ℝ)) * u)]
  have h2 : u * Real.exp (-(η / (m : ℝ)) * u) ≤ (m : ℝ) / η := by
    rw [show -(η / (m : ℝ)) * u = -((η / (m : ℝ)) * u) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hη]
    rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos,
      show η * u / (m : ℝ) = (η / (m : ℝ)) * u by ring] at h1
    linarith
  have hpow := pow_le_pow_left₀ (mul_nonneg hu.le (Real.exp_pos _).le) h2 m
  rwa [mul_pow, ← Real.exp_nat_mul,
    show (m : ℝ) * (-(η / (m : ℝ)) * u) = -η * u by field_simp [hm_pos.ne']] at hpow

end AsymptoticHelpers

/-! ### 4. Private Łuczak Tail-Cylinder Covering Helpers -/

section LuczakCoveringHelpers

private def luczakWord {m : ℕ} (σ : Fin m → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ m then σ ⟨j - 1, by omega⟩ else 1

private lemma one_le_luczakWord {m : ℕ} {σ : Fin m → ℕ} (hσ : ∀ i, 1 ≤ σ i) (j : ℕ) :
    1 ≤ luczakWord σ j := by
  unfold luczakWord; split_ifs with h <;> [exact hσ ⟨j - 1, by omega⟩; exact le_rfl]

private lemma luczakWord_apply {m : ℕ} (σ : Fin m → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    luczakWord σ j = σ ⟨j - 1, by omega⟩ := by
  unfold luczakWord; split_ifs with h <;> [rfl; exact absurd ⟨hj1, hjm⟩ h]

private noncomputable def luczakTailInterval (m : ℕ) (σ : Fin m → ℕ) (M : ℝ) : Set ℝ :=
  cylinderParamEval (luczakWord σ) m '' Icc (0 : ℝ) (1 / M)

private lemma mem_luczakTailInterval_of_cfDigit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hirr : Irrational x) {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM_pos : 0 < M)
    (hMn : M ≤ (cfDigit x n : ℝ)) :
    x ∈ luczakTailInterval (n - 1) (fun i : Fin (n - 1) ↦ cfDigit x (i.1 + 1)) M := by
  let m := n - 1
  let σ : Fin m → ℕ := fun i ↦ cfDigit x (i.1 + 1)
  have hx01 : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have h1 : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit hx01).mp hirr
  have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ luczakWord σ j := fun j _ _ ↦
    one_le_luczakWord (fun i ↦ h1 (i.1 + 1) (by omega)) j
  have hxt : x = cylinderParamEval (luczakWord σ) m (gaussMap^[m] x) := by
    rw [cylinderParamEval_eq_foldr ha (iterate_gaussMap_mem_Ico hx01 m).1]
    have hmap : (List.range m).map (fun i ↦ (luczakWord σ (i + 1) : ℝ)) =
        (List.range m).map (fun i ↦ (cfDigit x (i + 1) : ℝ)) :=
      List.map_congr_left fun i hi ↦ by
        have hi' : i < m := List.mem_range.mp hi
        rw [luczakWord_apply σ (by omega) (by omega)]
        simp [σ]
    rw [hmap, ← eq_foldr_gaussBranch_cfDigit hx01 m]
  refine ⟨gaussMap^[m] x, ?_, hxt.symm⟩
  have htail := iterate_gaussMap_mem_Ico hx01 m
  have htail_pos : 0 < gaussMap^[m] x :=
    (one_le_cfDigit_succ_iff hx01 m).mp (h1 (m + 1) (by omega))
  have hdig_eq : (cfDigit x n : ℝ) = ⌊(gaussMap^[m] x)⁻¹⌋ := by
    have hmn : m + 1 = n := by omega
    rw [← hmn, ← Int.cast_natCast, cfDigit_succ_cast_int hx01 m, gaussDigit_eq_floor_inv]
  have hinv_ge : M ≤ (gaussMap^[m] x)⁻¹ :=
    hMn.trans (hdig_eq ▸ Int.floor_le ((gaussMap^[m] x)⁻¹))
  exact ⟨htail.1, by rw [one_div]; exact (le_inv_comm₀ hM_pos htail_pos).mp hinv_ge⟩

private lemma ediam_luczakTailInterval_le {m : ℕ} {σ : Fin m → ℕ}
    (hσ : ∀ i, 1 ≤ σ i) {M : ℝ} (hM_pos : 0 < M) :
    Metric.ediam (luczakTailInterval m σ M) ≤
      ENNReal.ofReal ((1 / M) * (∏ i : Fin m, (σ i : ℝ)) ^ (-2 : ℝ)) := by
  have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ luczakWord σ j := fun j _ _ ↦ one_le_luczakWord hσ j
  have hprod_eq : (∏ i : Fin m, σ i) = ∏ j ∈ Finset.Icc 1 m, luczakWord σ j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [luczakWord_apply σ (by omega) (by omega)]
      exact congrArg σ (Fin.ext (by dsimp; omega))
  have hq_ge : ∏ i : Fin m, (σ i : ℝ) ≤ cfDenSeq (luczakWord σ) m := by
    have hnat : ∏ i : Fin m, σ i ≤ cfDenSeq (luczakWord σ) m := by
      rw [hprod_eq, ← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range,
        Nat.add_sub_cancel, cfDenSeq_def]
      simpa only [Nat.add_comm] using prod_le_cfDen (R := ℕ) fun _ _ ↦ Nat.zero_le _
    exact_mod_cast hnat
  have hprod_pos : 0 < ∏ i : Fin m, (σ i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hσ i)
  refine Metric.ediam_le fun x hx y hy ↦ ?_
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  have hsub := cylinderParamEval_sub ha hs.1 ht.1
  have hq_pos : (0 : ℝ) < cfDenSeq (luczakWord σ) m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp_nn : (0 : ℝ) ≤ cfDenPrev (luczakWord σ) m := Nat.cast_nonneg _
  have hden_s : (cfDenSeq (luczakWord σ) m : ℝ) ≤
      (cfDenSeq (luczakWord σ) m : ℝ) + s * (cfDenPrev (luczakWord σ) m : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg hs.1 hqp_nn)
  have hden_t : (cfDenSeq (luczakWord σ) m : ℝ) ≤
      (cfDenSeq (luczakWord σ) m : ℝ) + t * (cfDenPrev (luczakWord σ) m : ℝ) :=
    le_add_of_nonneg_right (mul_nonneg ht.1 hqp_nn)
  have hden_prod : (cfDenSeq (luczakWord σ) m : ℝ) ^ 2 ≤
      ((cfDenSeq (luczakWord σ) m : ℝ) + t * (cfDenPrev (luczakWord σ) m : ℝ)) *
        ((cfDenSeq (luczakWord σ) m : ℝ) + s * (cfDenPrev (luczakWord σ) m : ℝ)) := by
    have _hs_pos : 0 < (cfDenSeq (luczakWord σ) m : ℝ) + s * (cfDenPrev (luczakWord σ) m : ℝ) := by
      linarith [hq_pos]
    nlinarith
  have hts_abs : |t - s| ≤ 1 / M := by
    rw [abs_le]
    have hs1 := hs.1; have hs2 := hs.2; have ht1 := ht.1; have ht2 := ht.2
    exact ⟨by linarith, by linarith⟩
  have hdist : dist (cylinderParamEval (luczakWord σ) m s)
      (cylinderParamEval (luczakWord σ) m t) ≤
      (1 / M) * (∏ i : Fin m, (σ i : ℝ)) ^ (-2 : ℝ) := by
    rw [Real.dist_eq, abs_sub_comm, hsub, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (mul_pos (cylinderParamEval_den_pos ha ht.1)
        (cylinderParamEval_den_pos ha hs.1))]
    calc |t - s| / (((cfDenSeq (luczakWord σ) m : ℝ) + t * (cfDenPrev (luczakWord σ) m : ℝ)) *
            ((cfDenSeq (luczakWord σ) m : ℝ) + s * (cfDenPrev (luczakWord σ) m : ℝ)))
        ≤ (1 / M) / (∏ i : Fin m, (σ i : ℝ)) ^ 2 :=
          div_le_div₀ (by positivity) hts_abs (sq_pos_of_pos hprod_pos)
            (le_trans (pow_le_pow_left₀ hprod_pos.le hq_ge 2) hden_prod)
      _ = (1 / M) * (∏ i : Fin m, (σ i : ℝ)) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hprod_pos.le,
            Real.rpow_natCast, div_eq_mul_inv, one_div]
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hdist

private lemma frequently_prod_Icc_le_rpow_of_mem_superExpLimsupSet {a b β x : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hβ1 : 1 < β) (hβb : β < b)
    (hx : x ∈ superExpLimsupSet a b) :
    let c : ℝ := a ^ ((b - β) / (2 * b))
    ∃ᶠ n in atTop,
      c ^ (b ^ n) ≤ (cfDigit x n : ℝ) ∧
        (∏ j ∈ Finset.Icc 1 (n - 1), (cfDigit x j : ℝ)) ≤
          (cfDigit x n : ℝ) ^ (1 / (β - 1)) := by
  intro c
  have hirr := irrational_of_mem_superExpLimsupSet ha hb hx
  have h1 : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx.1)).mp hirr
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ha0 _
  have hlogc : Real.log c = (b - β) / (2 * b) * Real.log a := by
    dsimp only [c]; rw [Real.log_rpow ha0]
  have hlogc_nn : 0 ≤ Real.log c := by rw [hlogc]; positivity
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N₁, hN₁⟩ := hnot
  let N₀ := max N₁ 2
  let L : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Icc 1 m, Real.log (cfDigit x j : ℝ)
  have hL_nn : ∀ m, 0 ≤ L m := fun m ↦ Finset.sum_nonneg fun j hj ↦
    Real.log_nonneg (by exact_mod_cast h1 j (Finset.mem_Icc.mp hj).1)
  have hstep : ∀ n, N₀ ≤ n → L n ≤ β * L (n - 1) + b ^ n * Real.log c := by
    intro n hn
    have hn1 : 1 ≤ n := by have := le_max_right N₁ 2; omega
    have hL_succ : L n = L (n - 1) + Real.log (cfDigit x n : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      rw [Nat.add_sub_cancel]
      dsimp only [L]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top (by omega),
        Finset.Ico_add_one_right_eq_Icc]
    have hfail := hN₁ n (le_trans (le_max_left N₁ 2) hn)
    have hdig_pos : (0 : ℝ) < (cfDigit x n : ℝ) := Nat.cast_pos.mpr (h1 n hn1)
    by_cases hc_le : c ^ (b ^ n) ≤ (cfDigit x n : ℝ)
    · push Not at hfail
      have hgt := hfail hc_le
      have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos hdig_pos _) hgt
      rw [Real.log_rpow hdig_pos, Real.log_prod (s := Finset.Icc 1 (n - 1))
        (f := fun j ↦ (cfDigit x j : ℝ))
        fun j hj ↦ (Nat.cast_pos.mpr (h1 j (Finset.mem_Icc.mp hj).1)).ne'] at hlog_lt
      have hlog_le : Real.log (cfDigit x n : ℝ) ≤ (β - 1) * L (n - 1) := by
        rw [one_div, inv_mul_eq_div, div_lt_iff₀ (sub_pos.mpr hβ1)] at hlog_lt
        linarith
      have : 0 ≤ b ^ n * Real.log c := mul_nonneg (pow_nonneg hb0.le n) hlogc_nn
      linarith
    · push Not at hc_le
      have hlog_lt := Real.log_lt_log hdig_pos hc_le
      rw [Real.log_rpow hc_pos] at hlog_lt
      have : L (n - 1) ≤ β * L (n - 1) := le_mul_of_one_le_left (hL_nn _) hβ1.le
      linarith
  have hiter : ∀ k : ℕ, L (N₀ + k) ≤
      β ^ k * L N₀ + Real.log c * b ^ (N₀ + k) * ∑ i ∈ Finset.range k, (β / b) ^ i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_step := hstep (N₀ + k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hk_step
      have hsum_split : ∑ i ∈ Finset.range (k + 1), (β / b) ^ i =
          1 + (β / b) * ∑ i ∈ Finset.range k, (β / b) ^ i := by
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1; simp_rw [pow_succ', ← Finset.mul_sum]
      calc L (N₀ + (k + 1)) = L (N₀ + k + 1) := by ring_nf
        _ ≤ β * L (N₀ + k) + b ^ (N₀ + k + 1) * Real.log c := hk_step
        _ ≤ β * (β ^ k * L N₀ + Real.log c * b ^ (N₀ + k) *
              ∑ i ∈ Finset.range k, (β / b) ^ i) + b ^ (N₀ + k + 1) * Real.log c := by
            gcongr
        _ = β ^ (k + 1) * L N₀ + Real.log c * b ^ (N₀ + (k + 1)) *
              (1 + (β / b) * ∑ i ∈ Finset.range k, (β / b) ^ i) := by
            rw [pow_succ' β k, show N₀ + (k + 1) = N₀ + k + 1 by omega, pow_succ' b (N₀ + k)]
            field_simp [hb0.ne']; ring
        _ = β ^ (k + 1) * L N₀ + Real.log c * b ^ (N₀ + (k + 1)) *
              ∑ i ∈ Finset.range (k + 1), (β / b) ^ i := by rw [← hsum_split]
  have hgeom_bound : ∀ k : ℕ,
      Real.log c * ∑ i ∈ Finset.range k, (β / b) ^ i ≤ (1 / 2) * Real.log a := fun k ↦ by
    have hsum := sum_geom_range_le_inv_sub (div_nonneg (by linarith) hb0.le)
      ((div_lt_one hb0).mpr hβb) k
    have hinv : (1 - β / b)⁻¹ = b / (b - β) := by field_simp [hb0.ne', (sub_pos.mpr hβb).ne']
    rw [hinv] at hsum
    calc Real.log c * ∑ i ∈ Finset.range k, (β / b) ^ i
        ≤ Real.log c * (b / (b - β)) := mul_le_mul_of_nonneg_left hsum hlogc_nn
      _ = (1 / 2) * Real.log a := by
          rw [hlogc]; field_simp [hb0.ne', (sub_pos.mpr hβb).ne']
  have htend0 : Tendsto (fun k : ℕ ↦ (β / b) ^ k * (L N₀ / b ^ N₀)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (by linarith) hb0.le) ((div_lt_one hb0).mpr hβb)).mul_const (L N₀ / b ^ N₀)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    (htend0.eventually (gt_mem_nhds (by linarith : 0 < (1 / 2) * Real.log a)))
  obtain ⟨n, hge, hn_big⟩ := Filter.frequently_atTop.mp hx.2 (N₀ + K)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
  have h_assoc : N₀ + K + d = N₀ + (K + d) := Nat.add_assoc N₀ K d
  rw [h_assoc] at hn_big
  let k := K + d
  have hlog_dig_le : Real.log (cfDigit x (N₀ + k) : ℝ) ≤ L (N₀ + k) :=
    Finset.single_le_sum (f := fun j ↦ Real.log (cfDigit x j : ℝ))
      (fun j hj ↦ Real.log_nonneg (by exact_mod_cast h1 j (Finset.mem_Icc.mp hj).1))
      (Finset.mem_Icc.mpr ⟨by have := le_max_right N₁ 2; omega, le_rfl⟩)
  have hbn_pos : 0 < b ^ (N₀ + k) := pow_pos hb0 _
  have hdiv_le : L (N₀ + k) / b ^ (N₀ + k) ≤
      (β / b) ^ k * (L N₀ / b ^ N₀) + (1 / 2) * Real.log a := by
    rw [div_le_iff₀ hbn_pos]
    calc L (N₀ + k)
        ≤ β ^ k * L N₀ + Real.log c * b ^ (N₀ + k) * ∑ i ∈ Finset.range k, (β / b) ^ i :=
          hiter k
      _ = ((β / b) ^ k * (L N₀ / b ^ N₀) +
            Real.log c * ∑ i ∈ Finset.range k, (β / b) ^ i) * b ^ (N₀ + k) := by
          rw [div_pow, pow_add]; field_simp [(pow_pos hb0 N₀).ne', (pow_pos hb0 k).ne']; ring
      _ ≤ ((β / b) ^ k * (L N₀ / b ^ N₀) + (1 / 2) * Real.log a) * b ^ (N₀ + k) :=
          mul_le_mul_of_nonneg_right (add_le_add_right (hgeom_bound k) _) hbn_pos.le
  have hk_ge : K ≤ k := Nat.le_add_right K d
  have hlt_loga : Real.log (cfDigit x (N₀ + k) : ℝ) / b ^ (N₀ + k) < Real.log a := by
    have h1' : L (N₀ + k) / b ^ (N₀ + k) < Real.log a := by linarith [hK k hk_ge]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hlog_dig_le hbn_pos.le) h1'
  rw [div_lt_iff₀ hbn_pos, mul_comm] at hlt_loga
  have hdig_pos : (0 : ℝ) < (cfDigit x (N₀ + k) : ℝ) :=
    Nat.cast_pos.mpr (h1 (N₀ + k) (by have := le_max_right N₁ 2; omega))
  have hlt_pow := (Real.log_lt_log_iff hdig_pos (Real.rpow_pos_of_pos ha0 _)).mp
    (by rwa [Real.log_rpow ha0])
  change a ^ (b ^ (N₀ + k)) ≤ (cfDigit x (N₀ + k) : ℝ) at hn_big
  linarith

private lemma dyadic_shell_sum_le {s β c b : ℝ} (hs0 : 0 < s) (hs_half : s < 1 / 2)
    (hβ1 : 1 < β) (hc1 : 1 < c) {n : ℕ} (hn : 2 ≤ n) (hc2 : 2 ≤ c ^ (b ^ n)) (k : ℕ) :
    let M : ℝ := c ^ (b ^ n) * (2 : ℝ) ^ k
    let X : ℝ := (2 * M) ^ (1 / (β - 1))
    let δ : ℝ := (s * (β + 1) - 1) / (β - 1)
    (∑ σ ∈ Nat.boundedProdTuples ⌊X⌋₊ (n - 1),
        Metric.ediam (luczakTailInterval (n - 1) σ M) ^ s) ≤
      ENNReal.ofReal (2 ^ ((1 - 2 * s) / (β - 1) + 1) *
        (1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2) *
        c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k) := by
  intro M X δ
  have hc0 : 0 < c := by linarith
  have hM_ge2 : 2 ≤ M := by
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    dsimp only [M]; nlinarith [hc2]
  have hM_pos : 0 < M := by linarith
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ1
  have hX_gt1 : 1 < X := Real.one_lt_rpow (by linarith) (div_pos zero_lt_one hβm1)
  have hX_pos : 0 < X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX_gt1.le
  let S := Nat.boundedProdTuples ⌊X⌋₊ (n - 1)
  let L : ℕ := Nat.log 2 ⌊X⌋₊
  let shell (σ : Fin (n - 1) → ℕ) : ℕ := Nat.log 2 (∏ i : Fin (n - 1), σ i)
  have hmaps : ∀ σ ∈ S, shell σ ∈ Finset.range (L + 1) := by
    intro σ hσ
    rw [Nat.mem_boundedProdTuples_iff] at hσ
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right hσ.2
  have hterm_le : ∀ σ ∈ S, Metric.ediam (luczakTailInterval (n - 1) σ M) ^ s ≤
      ENNReal.ofReal (((1 / M) * ((2 : ℝ) ^ shell σ) ^ (-2 : ℝ)) ^ s) := by
    intro σ hσ
    rw [Nat.mem_boundedProdTuples_iff] at hσ
    have hP_pos_nat : 0 < ∏ i : Fin (n - 1), σ i := Finset.prod_pos fun i _ ↦ hσ.1 i
    have h2_le_P : (2 : ℝ) ^ shell σ ≤ ∏ i : Fin (n - 1), (σ i : ℝ) := by
      have hnat := Nat.pow_log_le_self 2 hP_pos_nat.ne'
      exact_mod_cast hnat
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ shell σ := by positivity
    refine (ENNReal.rpow_le_rpow (ediam_luczakTailInterval_le hσ.1 hM_pos) hs0.le).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hs0.le)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos h2_pos h2_le_P (by norm_num)) (by positivity)
  have hfiber_le : ∀ ℓ ∈ Finset.range (L + 1),
      (∑ σ ∈ S.filter (fun σ ↦ shell σ = ℓ),
        ENNReal.ofReal (((1 / M) * ((2 : ℝ) ^ shell σ) ^ (-2 : ℝ)) ^ s)) ≤
      ENNReal.ofReal (2 ^ ((1 - 2 * s) / (β - 1) + 1) * (1 + Real.log X) ^ (n - 2) *
        c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k) := by
    intro ℓ hℓ
    rw [Finset.mem_range, Nat.lt_succ_iff] at hℓ
    have hcongr : (∑ σ ∈ S.filter (fun σ ↦ shell σ = ℓ),
        ENNReal.ofReal (((1 / M) * ((2 : ℝ) ^ shell σ) ^ (-2 : ℝ)) ^ s)) =
        ENNReal.ofReal (((S.filter (fun σ ↦ shell σ = ℓ)).card : ℝ) *
          ((1 / M) * ((2 : ℝ) ^ ℓ) ^ (-2 : ℝ)) ^ s) := by
      rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]]
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    rw [hcongr]
    refine ENNReal.ofReal_le_ofReal ?_
    let B_nat : ℕ := min (2 ^ (ℓ + 1)) ⌊X⌋₊
    have hB1 : 1 ≤ B_nat := le_min (Nat.one_le_two_pow) (Nat.floor_pos.mpr hX_gt1.le)
    have hsub_B : S.filter (fun σ ↦ shell σ = ℓ) ⊆ Nat.boundedProdTuples B_nat (n - 1) := by
      intro σ hσ
      obtain ⟨hσS, hsh⟩ := Finset.mem_filter.mp hσ
      rw [Nat.mem_boundedProdTuples_iff] at hσS ⊢
      refine ⟨hσS.1, le_min ?_ hσS.2⟩
      rw [← hsh]
      exact (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _).le
    have hcard_le : ((S.filter (fun σ ↦ shell σ = ℓ)).card : ℝ) ≤
        (2 : ℝ) ^ (ℓ + 1) * (1 + Real.log X) ^ (n - 2) := by
      have h1 : ((S.filter (fun σ ↦ shell σ = ℓ)).card : ℝ) ≤
          (B_nat : ℝ) * (1 + Real.log (B_nat : ℝ)) ^ (n - 1 - 1) :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub_B)).trans
          (Nat.boundedProdTuples_card_le hB1 (by omega))
      have hB_le_pow : (B_nat : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
        exact_mod_cast min_le_left (2 ^ (ℓ + 1)) ⌊X⌋₊
      have hB_le_X : (B_nat : ℝ) ≤ X :=
        (by exact_mod_cast min_le_right (2 ^ (ℓ + 1)) ⌊X⌋₊ : (B_nat : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
          (Nat.floor_le hX_pos.le)
      have hB_pos : (0 : ℝ) < B_nat := Nat.cast_pos.mpr hB1
      have hlogB : 1 + Real.log (B_nat : ℝ) ≤ 1 + Real.log X := by
        linarith [Real.log_le_log hB_pos hB_le_X]
      have hnm2 : n - 1 - 1 = n - 2 := by omega
      rw [hnm2] at h1
      exact h1.trans (mul_le_mul hB_le_pow
        (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hB1 : (1 : ℝ) ≤ B_nat)])
          hlogB _)
        (pow_nonneg (by linarith [Real.log_nonneg (by exact_mod_cast hB1 : (1 : ℝ) ≤ B_nat)]) _)
        (by positivity))
    have h2l_le_X : (2 : ℝ) ^ ℓ ≤ X := by
      have h1 : 2 ^ ℓ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hℓ
      have h2 : 2 ^ L ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hX_gt1.le).ne'
      exact (by exact_mod_cast h1.trans h2 : (2 : ℝ) ^ ℓ ≤ (⌊X⌋₊ : ℝ)).trans
        (Nat.floor_le hX_pos.le)
    have hpow_rewrite : (2 : ℝ) ^ (ℓ + 1) * ((1 / M) * ((2 : ℝ) ^ ℓ) ^ (-2 : ℝ)) ^ s =
        2 * (M ^ (-s) * ((2 : ℝ) ^ ℓ) ^ (1 - 2 * s)) := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
      rw [pow_succ', Real.mul_rpow (by positivity) (Real.rpow_nonneg h2pos.le _),
        one_div, Real.inv_rpow hM_pos.le, Real.rpow_neg hM_pos.le, ← Real.rpow_mul h2pos.le]
      have hsplit : ((2 : ℝ) ^ ℓ) ^ (1 - 2 * s) =
          (2 : ℝ) ^ ℓ * ((2 : ℝ) ^ ℓ) ^ ((-2 : ℝ) * s) := by
        rw [← Real.rpow_one_add' h2pos.le (by linarith : (1 : ℝ) + (-2 : ℝ) * s ≠ 0)]
        congr 1; ring
      rw [hsplit]
      ring
    have hMX_eq : M ^ (-s) * X ^ (1 - 2 * s) =
        2 ^ ((1 - 2 * s) / (β - 1)) * c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by
      have hX_pow : X ^ (1 - 2 * s) =
          2 ^ ((1 - 2 * s) / (β - 1)) * M ^ ((1 - 2 * s) / (β - 1)) := by
        dsimp only [X]
        rw [← Real.rpow_mul (by linarith), Real.mul_rpow (by norm_num) hM_pos.le]
        ring_nf
      have hexp_eq : -s + (1 - 2 * s) / (β - 1) = -δ := by
        dsimp only [δ]; field_simp [hβm1.ne']; ring
      have hM_comb : M ^ (-s) * M ^ ((1 - 2 * s) / (β - 1)) = M ^ (-δ) := by
        rw [← Real.rpow_add hM_pos, hexp_eq]
      have hM_split : M ^ (-δ) = c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by
        dsimp only [M]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hc0 _).le (by positivity),
          ← Real.rpow_mul hc0.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) k, ← Real.rpow_mul (by norm_num)]
        congr 1 <;> [congr 1; congr 1] <;> ring
      rw [hX_pow]
      calc M ^ (-s) * (2 ^ ((1 - 2 * s) / (β - 1)) * M ^ ((1 - 2 * s) / (β - 1)))
          = 2 ^ ((1 - 2 * s) / (β - 1)) * (M ^ (-s) * M ^ ((1 - 2 * s) / (β - 1))) := by ring
        _ = 2 ^ ((1 - 2 * s) / (β - 1)) * (c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k) := by
            rw [hM_comb, hM_split]
        _ = 2 ^ ((1 - 2 * s) / (β - 1)) * c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by ring
    calc ((S.filter (fun σ ↦ shell σ = ℓ)).card : ℝ) * ((1 / M) * ((2 : ℝ) ^ ℓ) ^ (-2 : ℝ)) ^ s
        ≤ ((2 : ℝ) ^ (ℓ + 1) * (1 + Real.log X) ^ (n - 2)) *
            ((1 / M) * ((2 : ℝ) ^ ℓ) ^ (-2 : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 + Real.log X) ^ (n - 2) *
            ((2 : ℝ) ^ (ℓ + 1) * ((1 / M) * ((2 : ℝ) ^ ℓ) ^ (-2 : ℝ)) ^ s) := by ring
      _ = (1 + Real.log X) ^ (n - 2) * (2 * (M ^ (-s) * ((2 : ℝ) ^ ℓ) ^ (1 - 2 * s))) := by
          rw [hpow_rewrite]
      _ ≤ (1 + Real.log X) ^ (n - 2) * (2 * (M ^ (-s) * X ^ (1 - 2 * s))) := by
          have h12s : 0 ≤ 1 - 2 * s := by linarith
          gcongr
      _ = 2 ^ ((1 - 2 * s) / (β - 1) + 1) * (1 + Real.log X) ^ (n - 2) *
            c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by
          rw [hMX_eq, Real.rpow_add two_pos, Real.rpow_one]
          ring
  have hL_le : (L : ℝ) + 1 ≤ 1 + Real.log X / Real.log 2 := by
    have h2L : (2 : ℝ) ^ L ≤ X := by
      have hnat := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hX_gt1.le).ne'
      exact (by exact_mod_cast hnat : (2 : ℝ) ^ L ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX_pos.le)
    have hlog := Real.log_le_log (by positivity) h2L
    rw [Real.log_pow] at hlog
    have hdiv := (le_div_iff₀ hlog2).mpr hlog
    linarith
  have hcoeff_nn : 0 ≤ 2 ^ ((1 - 2 * s) / (β - 1) + 1) *
      (1 + Real.log X) ^ (n - 2) * c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (Real.rpow_pos_of_pos hc0 _).le) (by positivity)
  calc ∑ σ ∈ S, Metric.ediam (luczakTailInterval (n - 1) σ M) ^ s
      ≤ ∑ σ ∈ S, ENNReal.ofReal (((1 / M) * ((2 : ℝ) ^ shell σ) ^ (-2 : ℝ)) ^ s) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ ℓ ∈ Finset.range (L + 1),
          ∑ σ ∈ S.filter (fun σ ↦ shell σ = ℓ),
            ENNReal.ofReal (((1 / M) * ((2 : ℝ) ^ shell σ) ^ (-2 : ℝ)) ^ s) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _ℓ ∈ Finset.range (L + 1),
          ENNReal.ofReal (2 ^ ((1 - 2 * s) / (β - 1) + 1) * (1 + Real.log X) ^ (n - 2) *
            c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k) :=
        Finset.sum_le_sum hfiber_le
    _ = ENNReal.ofReal (((L : ℝ) + 1) * (2 ^ ((1 - 2 * s) / (β - 1) + 1) *
          (1 + Real.log X) ^ (n - 2) * c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          Nat.cast_add, Nat.cast_one, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ ((1 - 2 * s) / (β - 1) + 1) *
          (1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2) *
          c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc ((L : ℝ) + 1) * (2 ^ ((1 - 2 * s) / (β - 1) + 1) *
              (1 + Real.log X) ^ (n - 2) * c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k)
            ≤ (1 + Real.log X / Real.log 2) * (2 ^ ((1 - 2 * s) / (β - 1) + 1) *
              (1 + Real.log X) ^ (n - 2) * c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k) :=
              mul_le_mul_of_nonneg_right hL_le hcoeff_nn
          _ = 2 ^ ((1 - 2 * s) / (β - 1) + 1) *
              (1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2) *
              c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by ring

private noncomputable def luczakTerm (b c δ C₀ C₁ η : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then
    C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) * c ^ (-δ * b ^ n)
  else 0

private lemma ofReal_tsum_subtype (f : ℕ → ℝ) (M : ℕ)
    (h_nn : ∀ n, 0 ≤ f n) (h_sum : Summable (fun n : {n : ℕ // M ≤ n} ↦ f n.1)) :
    (∑' n : {n : ℕ // M ≤ n}, ENNReal.ofReal (f n.1)) =
      ENNReal.ofReal (∑' n : {n : ℕ // M ≤ n}, f n.1) := by
  let e : ℕ ≃ {n : ℕ // M ≤ n} :=
    ⟨fun k ↦ ⟨k + M, by omega⟩, fun x ↦ x.1 - M,
      fun k ↦ Nat.add_sub_cancel k M, fun x ↦ Subtype.ext (Nat.sub_add_cancel x.2)⟩
  rw [← e.tsum_eq (fun x ↦ ENNReal.ofReal (f x.1)), ← e.tsum_eq (fun x ↦ f x.1)]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ h_nn (k + M)) (e.summable_iff.mpr h_sum)).symm

private lemma k_series_sum_le {s β c b : ℝ} (hs0 : 0 < s) (hs_half : s < 1 / 2)
    (hβ1 : 1 < β) (hb : 1 < b) (hc1 : 1 < c)
    (hδ : 0 < (s * (β + 1) - 1) / (β - 1)) {n : ℕ} (hn : 2 ≤ n) (hc2 : 2 ≤ c ^ (b ^ n)) :
    let δ : ℝ := (s * (β + 1) - 1) / (β - 1)
    let η : ℝ := (δ / 2) * Real.log 2
    let C₀ : ℝ := 1 + (Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2))
    let C₁ : ℝ := 2 ^ ((1 - 2 * s) / (β - 1) + 1 + δ / 2) * (1 - 2 ^ (-δ / 2))⁻¹
    (∑' k : ℕ, ∑ σ ∈ Nat.boundedProdTuples
        ⌊(2 * (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n - 1),
        Metric.ediam (luczakTailInterval (n - 1) σ (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ s) ≤
      ENNReal.ofReal (luczakTerm b c δ C₀ C₁ η n) := by
  intro δ η C₀ C₁
  have hc0 : 0 < c := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogc : 0 < Real.log c := Real.log_pos hc1
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ1
  have hη : 0 < η := by dsimp only [η]; positivity
  have hmin_pos : 0 < min 1 (Real.log 2) := lt_min zero_lt_one hlog2
  have h2d_lt1 : (2 : ℝ) ^ (-δ / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : (∑' k : ℕ, ((2 : ℝ) ^ (-δ / 2)) ^ k) = (1 - 2 ^ (-δ / 2))⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) h2d_lt1
  have hterm_k : ∀ k : ℕ,
      (∑ σ ∈ Nat.boundedProdTuples
          ⌊(2 * (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n - 1),
        Metric.ediam (luczakTailInterval (n - 1) σ (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ s) ≤
      ENNReal.ofReal (C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
        c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2))) *
      ENNReal.ofReal (((2 : ℝ) ^ (-δ / 2)) ^ k) := by
    intro k
    let M : ℝ := c ^ (b ^ n) * (2 : ℝ) ^ k
    let X : ℝ := (2 * M) ^ (1 / (β - 1))
    have hlogX_eq : Real.log X =
        (((k : ℝ) + 1) * Real.log 2 + b ^ n * Real.log c) / (β - 1) := by
      have h2M : 2 * M = (2 : ℝ) ^ (k + 1) * c ^ (b ^ n) := by
        dsimp only [M]; rw [pow_succ']; ring
      dsimp only [X]
      rw [h2M, Real.log_rpow (by positivity),
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hc0 _).ne',
        Real.log_pow, Real.log_rpow hc0, Nat.cast_add, Nat.cast_one]
      ring
    have hbn_ge1 : (1 : ℝ) ≤ b ^ n := one_le_pow₀ (by linarith)
    have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hX_poly : Real.log X ≤
        ((Real.log 2 + Real.log c) / (β - 1)) * (b ^ n + 1) * ((k : ℝ) + 1) := by
      rw [hlogX_eq, div_le_iff₀ hβm1]
      have hnum : ((k : ℝ) + 1) * Real.log 2 + b ^ n * Real.log c ≤
          (Real.log 2 + Real.log c) * (b ^ n + 1) * ((k : ℝ) + 1) := by
        have hpos1 : 0 ≤ b ^ n * ((k : ℝ) + 1) * Real.log 2 := by positivity
        have hpos2 : 0 ≤ (b ^ n * (k : ℝ) + (k : ℝ) + 1) * Real.log c := by
          have : 0 ≤ b ^ n * (k : ℝ) + (k : ℝ) + 1 := by positivity
          positivity
        have heq : (Real.log 2 + Real.log c) * (b ^ n + 1) * ((k : ℝ) + 1) =
            ((k : ℝ) + 1) * Real.log 2 + b ^ n * Real.log c +
              (b ^ n * ((k : ℝ) + 1) * Real.log 2 +
                (b ^ n * (k : ℝ) + (k : ℝ) + 1) * Real.log c) := by ring
        linarith [heq]
      calc ((k : ℝ) + 1) * Real.log 2 + b ^ n * Real.log c
          ≤ (Real.log 2 + Real.log c) * (b ^ n + 1) * ((k : ℝ) + 1) := hnum
        _ = (Real.log 2 + Real.log c) / (β - 1) * (b ^ n + 1) * ((k : ℝ) + 1) * (β - 1) := by
            field_simp [hβm1.ne']
    have hprod_ge1 : (1 : ℝ) ≤ (b ^ n + 1) * ((k : ℝ) + 1) := by nlinarith [hk1_ge1]
    have h1_logX : 1 + Real.log X ≤ C₀ * (b ^ n + 1) * ((k : ℝ) + 1) := by
      have hmin1 : min 1 (Real.log 2) ≤ 1 := min_le_left 1 (Real.log 2)
      have hfrac : (Real.log 2 + Real.log c) / (β - 1) ≤
          (Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hβm1 hmin_pos)
          (mul_le_of_le_one_right hβm1.le hmin1)
      have hmul_le : ((Real.log 2 + Real.log c) / (β - 1)) * (b ^ n + 1) * ((k : ℝ) + 1) ≤
          ((Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2))) *
            (b ^ n + 1) * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfrac (by positivity)) (by positivity)
      dsimp only [C₀]
      linarith
    have h1_log2X : 1 + Real.log X / Real.log 2 ≤ C₀ * (b ^ n + 1) * ((k : ℝ) + 1) := by
      have hmin2 : min 1 (Real.log 2) ≤ Real.log 2 := min_le_right 1 (Real.log 2)
      have hfrac2 : (Real.log 2 + Real.log c) / ((β - 1) * Real.log 2) ≤
          (Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hβm1 hmin_pos)
          (mul_le_mul_of_nonneg_left hmin2 hβm1.le)
      have hdiv_le : Real.log X / Real.log 2 ≤
          ((Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2))) *
            (b ^ n + 1) * ((k : ℝ) + 1) := by
        calc Real.log X / Real.log 2
            ≤ (((Real.log 2 + Real.log c) / (β - 1)) * (b ^ n + 1) * ((k : ℝ) + 1)) /
                Real.log 2 := div_le_div_of_nonneg_right hX_poly hlog2.le
          _ = ((Real.log 2 + Real.log c) / ((β - 1) * Real.log 2)) *
                (b ^ n + 1) * ((k : ℝ) + 1) := by field_simp [hβm1.ne', hlog2.ne']
          _ ≤ ((Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2))) *
                (b ^ n + 1) * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hfrac2 (by positivity)) (by positivity)
      dsimp only [C₀]
      linarith
    have hlog_prod : (1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2) ≤
        (C₀ * (b ^ n + 1)) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) := by
      have hX_gt1 : 1 < X := by
        dsimp only [X]
        have hM2 : 2 ≤ M := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          dsimp only [M]; nlinarith
        exact Real.one_lt_rpow (by linarith) (div_pos zero_lt_one hβm1)
      have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX_gt1.le
      calc (1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2)
          ≤ (C₀ * (b ^ n + 1) * ((k : ℝ) + 1)) *
              (C₀ * (b ^ n + 1) * ((k : ℝ) + 1)) ^ (n - 2) :=
            mul_le_mul h1_log2X (pow_le_pow_left₀ (by linarith) h1_logX _)
              (pow_nonneg (by linarith) _) (by positivity)
        _ = (C₀ * (b ^ n + 1) * ((k : ℝ) + 1)) ^ (n - 1) := by
            have hnm : n - 2 + 1 = n - 1 := by omega
            conv_rhs => rw [← hnm, pow_succ']
        _ = (C₀ * (b ^ n + 1)) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1) := mul_pow _ _ _
    have hk_exp : ((k : ℝ) + 1) ^ (n - 1) * (2 ^ (-δ)) ^ k ≤
        2 ^ (δ / 2) * (((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) * ((2 : ℝ) ^ (-δ / 2)) ^ k := by
      have h2split : (2 ^ (-δ)) ^ k =
          2 ^ (δ / 2) * Real.exp (-η * ((k : ℝ) + 1)) * ((2 : ℝ) ^ (-δ / 2)) ^ k := by
        have h1 : (2 : ℝ) ^ (-δ) = (2 : ℝ) ^ (-δ / 2) * (2 : ℝ) ^ (-δ / 2) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have h2 : ((2 : ℝ) ^ (-δ / 2)) ^ k = 2 ^ (δ / 2) * Real.exp (-η * ((k : ℝ) + 1)) := by
          dsimp only [η]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ / 2)) k, ← Real.rpow_mul (by norm_num),
            Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
          congr 1; ring
        rw [h1, mul_pow, h2]
      rw [h2split]
      have hpeak := real_pow_mul_exp_neg_le hη (by positivity : (0 : ℝ) < (k : ℝ) + 1)
        (by omega : 1 ≤ n - 1)
      calc ((k : ℝ) + 1) ^ (n - 1) *
            (2 ^ (δ / 2) * Real.exp (-η * ((k : ℝ) + 1)) * ((2 : ℝ) ^ (-δ / 2)) ^ k)
          = 2 ^ (δ / 2) * (((k : ℝ) + 1) ^ (n - 1) * Real.exp (-η * ((k : ℝ) + 1))) *
              ((2 : ℝ) ^ (-δ / 2)) ^ k := by ring
        _ ≤ 2 ^ (δ / 2) * (((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) * ((2 : ℝ) ^ (-δ / 2)) ^ k := by
            gcongr
    refine (dyadic_shell_sum_le hs0 hs_half hβ1 hc1 hn hc2 k).trans ?_
    have hnn_left : 0 ≤ C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
        c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C₁]; positivity) (by positivity))
        (Real.rpow_pos_of_pos hc0 _).le) (sub_nonneg.mpr h2d_lt1.le)
    rw [← ENNReal.ofReal_mul hnn_left]
    refine ENNReal.ofReal_le_ofReal ?_
    have hC₁_cancel : C₁ * (1 - 2 ^ (-δ / 2)) = 2 ^ ((1 - 2 * s) / (β - 1) + 1 + δ / 2) := by
      dsimp only [C₁]
      rw [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h2d_lt1.ne'), mul_one]
    have h2_add : (2 : ℝ) ^ ((1 - 2 * s) / (β - 1) + 1) * (2 : ℝ) ^ (δ / 2) =
        (2 : ℝ) ^ ((1 - 2 * s) / (β - 1) + 1 + δ / 2) := by
      rw [← Real.rpow_add two_pos]
    calc 2 ^ ((1 - 2 * s) / (β - 1) + 1) *
          (1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2) *
          c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k
        = 2 ^ ((1 - 2 * s) / (β - 1) + 1) *
            ((1 + Real.log X / Real.log 2) * (1 + Real.log X) ^ (n - 2)) *
            c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by ring
      _ ≤ 2 ^ ((1 - 2 * s) / (β - 1) + 1) *
            ((C₀ * (b ^ n + 1)) ^ (n - 1) * ((k : ℝ) + 1) ^ (n - 1)) *
            c ^ (-δ * b ^ n) * (2 ^ (-δ)) ^ k := by gcongr
      _ = 2 ^ ((1 - 2 * s) / (β - 1) + 1) * (C₀ * (b ^ n + 1)) ^ (n - 1) *
            c ^ (-δ * b ^ n) * (((k : ℝ) + 1) ^ (n - 1) * (2 ^ (-δ)) ^ k) := by ring
      _ ≤ 2 ^ ((1 - 2 * s) / (β - 1) + 1) * (C₀ * (b ^ n + 1)) ^ (n - 1) *
            c ^ (-δ * b ^ n) *
            (2 ^ (δ / 2) * (((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) * ((2 : ℝ) ^ (-δ / 2)) ^ k) := by
          gcongr
      _ = (2 ^ ((1 - 2 * s) / (β - 1) + 1) * (2 : ℝ) ^ (δ / 2)) *
            ((C₀ * (b ^ n + 1)) ^ (n - 1) * (((n - 1 : ℕ) : ℝ) / η) ^ (n - 1)) *
            c ^ (-δ * b ^ n) * ((2 : ℝ) ^ (-δ / 2)) ^ k := by ring
      _ = C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
            c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2)) * ((2 : ℝ) ^ (-δ / 2)) ^ k := by
          rw [← mul_pow, ← mul_div_assoc, h2_add, ← hC₁_cancel]
          ring
  have hpref_nn : 0 ≤ C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
      c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [C₁]; positivity) (by positivity))
      (Real.rpow_pos_of_pos hc0 _).le) (sub_nonneg.mpr h2d_lt1.le)
  have hresult : (∑' k : ℕ, ∑ σ ∈ Nat.boundedProdTuples
          ⌊(2 * (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n - 1),
          Metric.ediam (luczakTailInterval (n - 1) σ (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ s) ≤
      ENNReal.ofReal (C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
        c ^ (-δ * b ^ n)) := by
    calc (∑' k : ℕ, ∑ σ ∈ Nat.boundedProdTuples
            ⌊(2 * (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n - 1),
            Metric.ediam (luczakTailInterval (n - 1) σ (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ s)
        ≤ ∑' k : ℕ, ENNReal.ofReal (C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
            c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2))) *
            ENNReal.ofReal (((2 : ℝ) ^ (-δ / 2)) ^ k) := tsum_le_tsum hterm_k
      _ = ENNReal.ofReal (C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
            c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2))) *
            ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-δ / 2)) ^ k) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
            c ^ (-δ * b ^ n) * (1 - 2 ^ (-δ / 2))) *
            ENNReal.ofReal (∑' k : ℕ, ((2 : ℝ) ^ (-δ / 2)) ^ k) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
            (summable_geometric_of_lt_one (by positivity) h2d_lt1)]
      _ = ENNReal.ofReal (C₁ * (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) *
            c ^ (-δ * b ^ n)) := by
          rw [hgeom, ← ENNReal.ofReal_mul hpref_nn]
          congr 1
          rw [mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h2d_lt1.ne'), mul_one]
  simpa only [luczakTerm, hn, ↓reduceIte] using hresult

private lemma n_tail_summable_and_tendsto {b c δ C₀ C₁ η : ℝ} (hb : 1 < b) (hc1 : 1 < c)
    (hδ : 0 < δ) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hη : 0 < η) :
    Summable (luczakTerm b c δ C₀ C₁ η) ∧
      Tendsto (fun N : ℕ ↦ ∑' n : {n : ℕ // N ≤ n}, luczakTerm b c δ C₀ C₁ η n.1)
        atTop (𝓝 0) := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlogc : 0 < Real.log c := Real.log_pos hc1
  let K : ℝ := |Real.log (2 * C₀ / η)| + 1 + Real.log b
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have htend0 : Tendsto (fun n : ℕ ↦ (K + 1) * ((n : ℝ) ^ 2 / b ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nat_pow_div_pow_zero hb 2).const_mul (K + 1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (htend0.eventually (gt_mem_nhds (mul_pos hδ hlogc)))
  have hdom : ∀ n : ℕ, max N₂ 2 ≤ n → luczakTerm b c δ C₀ C₁ η n ≤ C₁ * (Real.exp (-1)) ^ n := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right N₂ 2) hn
    have hnN : N₂ ≤ n := le_trans (le_max_left N₂ 2) hn
    simp only [luczakTerm, hn2, ↓reduceIte]
    have hbn_ge1 : (1 : ℝ) ≤ b ^ n := one_le_pow₀ hb.le
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hbase_le : C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η ≤ (2 * C₀ / η) * (n : ℝ) * b ^ n := by
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hbn2 : b ^ n + 1 ≤ 2 * b ^ n := by linarith
      rw [div_le_iff₀ hη]
      have h1 : C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) ≤ C₀ * (2 * b ^ n) * (n : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbn2 hC₀.le) hnm1 (Nat.cast_nonneg _) (by positivity)
      calc C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ)
          ≤ C₀ * (2 * b ^ n) * (n : ℝ) := h1
        _ = (2 * C₀ / η) * (n : ℝ) * b ^ n * η := by field_simp [hη.ne']
    have hpow_le : (C₀ * (b ^ n + 1) * ((n - 1 : ℕ) : ℝ) / η) ^ (n - 1) ≤
        ((2 * C₀ / η) * (n : ℝ) * b ^ n) ^ (n - 1) :=
      pow_le_pow_left₀ (by positivity) hbase_le _
    have hlog_bound : Real.log (((2 * C₀ / η) * (n : ℝ) * b ^ n) ^ (n - 1) *
        c ^ (-δ * b ^ n)) ≤ -(n : ℝ) := by
      rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hc0 _).ne',
        Real.log_pow, Real.log_rpow hc0,
        Real.log_mul (by positivity) (pow_pos hb0 n).ne',
        Real.log_mul (by positivity) hn_pos.ne', Real.log_pow]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hlogn : Real.log (n : ℝ) ≤ n := by
        linarith [Real.log_le_sub_one_of_pos hn_pos]
      have hsum_le : Real.log (2 * C₀ / η) + Real.log (n : ℝ) + (n : ℝ) * Real.log b ≤
          K * (n : ℝ) := by
        have h1 : Real.log (2 * C₀ / η) ≤ |Real.log (2 * C₀ / η)| * (n : ℝ) := by
          nlinarith [abs_nonneg (Real.log (2 * C₀ / η)), le_abs_self (Real.log (2 * C₀ / η))]
        dsimp only [K]; nlinarith
      have hpart1 : ((n - 1 : ℕ) : ℝ) *
          (Real.log (2 * C₀ / η) + Real.log (n : ℝ) + (n : ℝ) * Real.log b) ≤
          K * (n : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hK_nn hn_pos.le]
      have hpart2 : (K + 1) * (n : ℝ) ^ 2 ≤ δ * Real.log c * b ^ n := by
        have h := hN₂ n hnN
        rw [← mul_div_assoc, div_lt_iff₀ (pow_pos hb0 n)] at h
        linarith
      have hneg_eq : -δ * b ^ n * Real.log c = -(δ * Real.log c * b ^ n) := by ring
      nlinarith [hneg_eq, hn1]
    have hexp_bound : ((2 * C₀ / η) * (n : ℝ) * b ^ n) ^ (n - 1) * c ^ (-δ * b ^ n) ≤
        (Real.exp (-1)) ^ n := by
      calc ((2 * C₀ / η) * (n : ℝ) * b ^ n) ^ (n - 1) * c ^ (-δ * b ^ n)
          = Real.exp (Real.log (((2 * C₀ / η) * (n : ℝ) * b ^ n) ^ (n - 1) *
              c ^ (-δ * b ^ n))) :=
            (Real.exp_log (mul_pos (by positivity) (Real.rpow_pos_of_pos hc0 _))).symm
        _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr hlog_bound
        _ = (Real.exp (-1)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hc0 _).le) hC₁.le).trans
      (mul_le_mul_of_nonneg_left hexp_bound hC₁.le)
  have hgeom_sum : Summable (fun n : ℕ ↦ C₁ * (Real.exp (-1)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left C₁
  have hA_nn : ∀ n, 0 ≤ luczakTerm b c δ C₀ C₁ η n := fun n ↦ by
    dsimp only [luczakTerm]; split_ifs with hn2 <;> positivity
  have hA_sum : Summable (luczakTerm b c δ C₀ C₁ η) := by
    rw [← summable_nat_add_iff (max N₂ 2)]
    exact Summable.of_nonneg_of_le (fun k ↦ hA_nn (k + max N₂ 2))
      (fun k ↦ hdom (k + max N₂ 2) (by omega))
      ((summable_nat_add_iff (max N₂ 2)).mpr hgeom_sum)
  refine ⟨hA_sum, ?_⟩
  have htail := hA_sum.hasSum.tendsto_sum_nat
  have hdiff : Tendsto (fun N : ℕ ↦
      (∑' n : ℕ, luczakTerm b c δ C₀ C₁ η n) - ∑ n ∈ Finset.range N, luczakTerm b c δ C₀ C₁ η n)
      atTop (𝓝 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, luczakTerm b c δ C₀ C₁ η n)).sub htail
  refine hdiff.congr fun N ↦ ?_
  rw [← hA_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
  let e : {n : ℕ // N ≤ n} ≃ ℕ :=
    ⟨fun x ↦ x.1 - N, fun k ↦ ⟨k + N, by omega⟩,
      fun x ↦ Subtype.ext (Nat.sub_add_cancel x.2), fun k ↦ Nat.add_sub_cancel k N⟩
  rw [← e.tsum_eq]
  exact tsum_congr fun x ↦ by dsimp [e]; rw [Nat.sub_add_cancel x.2]

private abbrev LuczakCoverIndex (c b β : ℝ) (N₀ m : ℕ) : Type :=
  Σ (n : {n : ℕ // N₀ + m ≤ n}) (k : ℕ),
    ↥(Nat.boundedProdTuples ⌊(2 * (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n.1 - 1))

private noncomputable def luczakCoverSet (c b β : ℝ) (N₀ m : ℕ)
    (p : LuczakCoverIndex c b β N₀ m) : Set ℝ :=
  luczakTailInterval (p.1.1 - 1) p.2.2.1 (c ^ (b ^ p.1.1) * (2 : ℝ) ^ p.2.1)

private lemma dimH_superExpLimsupSet_le_of_btwn {a b s : ℝ} (ha : 1 < a) (hb : 1 < b)
    (hs_lo : 1 / (b + 1) < s) (hs_hi : s < 1 / 2) :
    dimH (superExpLimsupSet a b) ≤ ENNReal.ofReal s := by
  have hs0 : 0 < s := lt_trans (div_pos zero_lt_one (by linarith)) hs_lo
  have hinv_lo : 1 < 1 / s - 1 := by
    rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hs0]; linarith
  have hinv_hi : 1 / s - 1 < b := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hs0]
    have := (div_lt_iff₀ (by linarith : 0 < b + 1)).mp hs_lo
    linarith
  let β : ℝ := ((1 / s - 1) + b) / 2
  have hβ_gt : 1 / s - 1 < β := by dsimp [β]; linarith
  have hβ1 : 1 < β := lt_trans hinv_lo hβ_gt
  have hβb : β < b := by dsimp [β]; linarith
  have hβm1 : 0 < β - 1 := sub_pos.mpr hβ1
  let δ : ℝ := (s * (β + 1) - 1) / (β - 1)
  have hδ : 0 < δ := by
    have h1 : 1 < s * (β + 1) := by
      have := (div_lt_iff₀ hs0).mp (by linarith : 1 / s < β + 1)
      linarith
    dsimp only [δ]; exact div_pos (by linarith) hβm1
  let c : ℝ := a ^ ((b - β) / (2 * b))
  have hc1 : 1 < c := Real.one_lt_rpow ha (div_pos (sub_pos.mpr hβb) (by linarith))
  have hc0 : 0 < c := by linarith
  have hlogc : 0 < Real.log c := Real.log_pos hc1
  have hc_tend : Tendsto (fun n : ℕ ↦ c ^ (b ^ n)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log c * b ^ n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop hlogc (tendsto_pow_atTop_atTop_of_one_lt hb))
    refine h1.congr fun n ↦ ?_
    rw [Real.rpow_def_of_pos hc0, mul_comm]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hc_tend.eventually (eventually_ge_atTop 2))
  have hc2 : ∀ n, max N₁ 2 ≤ n → 2 ≤ c ^ (b ^ n) := fun n hn ↦
    hN₁ n (le_trans (le_max_left N₁ 2) hn)
  let η : ℝ := (δ / 2) * Real.log 2
  let C₀ : ℝ := 1 + (Real.log 2 + Real.log c) / ((β - 1) * min 1 (Real.log 2))
  let C₁ : ℝ := 2 ^ ((1 - 2 * s) / (β - 1) + 1 + δ / 2) * (1 - 2 ^ (-δ / 2))⁻¹
  have hη : 0 < η := by dsimp only [η]; positivity
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC₁ : 0 < C₁ := by
    dsimp only [C₁]
    have hlt1 : (2 : ℝ) ^ (-δ / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr hlt1))
  obtain ⟨hA_sum, hA_tend⟩ := n_tail_summable_and_tendsto hb hc1 hδ hC₀ hC₁ hη
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hA_tend.eventually (gt_mem_nhds zero_lt_one))
  let N₀ : ℕ := max (max N₁ 2) N₂
  let r : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (c ^ (-b ^ (N₀ + m)))
  have hr : Tendsto r atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hadd : Tendsto (fun m : ℕ ↦ N₀ + m) atTop atTop :=
      (tendsto_add_atTop_nat N₀).congr fun m ↦ Nat.add_comm m N₀
    have h1 : Tendsto (fun m : ℕ ↦ Real.exp (-(Real.log c * b ^ (N₀ + m)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hlogc ((tendsto_pow_atTop_atTop_of_one_lt hb).comp hadd))
    refine h1.congr fun m ↦ ?_
    rw [Real.rpow_def_of_pos hc0]; congr 1; ring
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs0.le hr (luczakCoverSet c b β N₀)
    (M := 1) ENNReal.one_ne_top (fun m p ↦ ?_) (fun m x hx ↦ ?_) (fun m ↦ ?_)
  · have hnN₀ : max N₁ 2 ≤ p.1.1 :=
      le_trans (le_max_left _ N₂) (le_trans (Nat.le_add_right N₀ m) p.1.2)
    have hM_pos : 0 < c ^ (b ^ p.1.1) * (2 : ℝ) ^ p.2.1 := by
      have := hc2 p.1.1 hnN₀; have : (1 : ℝ) ≤ (2 : ℝ) ^ p.2.1 := one_le_pow₀ (by norm_num)
      positivity
    have hσ := (Nat.mem_boundedProdTuples_iff.mp p.2.2.2).1
    dsimp only [luczakCoverSet]
    refine (ediam_luczakTailInterval_le hσ hM_pos).trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod_ge1 : (1 : ℝ) ≤ ∏ i : Fin (p.1.1 - 1), (p.2.2.1 i : ℝ) := by
      exact_mod_cast Finset.one_le_prod fun i _ ↦ hσ i
    have hrpow_le1 : (∏ i : Fin (p.1.1 - 1), (p.2.2.1 i : ℝ)) ^ (-2 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hprod_ge1 (by norm_num)
    have hM_ge : c ^ (b ^ (N₀ + m)) ≤ c ^ (b ^ p.1.1) * (2 : ℝ) ^ p.2.1 := by
      have hbn : b ^ (N₀ + m) ≤ b ^ p.1.1 := pow_le_pow_right₀ hb.le p.1.2
      have hcb : c ^ (b ^ (N₀ + m)) ≤ c ^ (b ^ p.1.1) :=
        Real.rpow_le_rpow_of_exponent_le hc1.le hbn
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ p.2.1 := one_le_pow₀ (by norm_num)
      nlinarith
    calc (1 / (c ^ (b ^ p.1.1) * (2 : ℝ) ^ p.2.1)) *
          (∏ i : Fin (p.1.1 - 1), (p.2.2.1 i : ℝ)) ^ (-2 : ℝ)
        ≤ (1 / (c ^ (b ^ p.1.1) * (2 : ℝ) ^ p.2.1)) * 1 :=
          mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
      _ = 1 / (c ^ (b ^ p.1.1) * (2 : ℝ) ^ p.2.1) := mul_one _
      _ ≤ 1 / c ^ (b ^ (N₀ + m)) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hc0 _) hM_ge
      _ = c ^ (-b ^ (N₀ + m)) := by rw [Real.rpow_neg hc0.le, one_div]
  · have hirr := irrational_of_mem_superExpLimsupSet ha hb hx
    have h1 := (irrational_iff_forall_one_le_cfDigit (Ioo_subset_Ico_self hx.1)).mp hirr
    have hfreq := frequently_prod_Icc_le_rpow_of_mem_superExpLimsupSet ha hb hβ1 hβb hx
    obtain ⟨n, hn_ge, hcn, hprod_le⟩ := Filter.frequently_atTop.mp hfreq (N₀ + m)
    have hnN₀ : max N₁ 2 ≤ n :=
      le_trans (le_max_left _ N₂) (le_trans (Nat.le_add_right N₀ m) hn_ge)
    have hn2 : 2 ≤ n := le_trans (le_max_right N₁ 2) hnN₀
    have hcb_pos : 0 < c ^ (b ^ n) := Real.rpow_pos_of_pos hc0 _
    have hratio_ge1 : 1 ≤ (cfDigit x n : ℝ) / c ^ (b ^ n) := (one_le_div hcb_pos).mpr hcn
    let k : ℕ := Nat.log 2 ⌊(cfDigit x n : ℝ) / c ^ (b ^ n)⌋₊
    have hfl_pos : 1 ≤ ⌊(cfDigit x n : ℝ) / c ^ (b ^ n)⌋₊ := Nat.floor_pos.mpr hratio_ge1
    have hfl_ne : ⌊(cfDigit x n : ℝ) / c ^ (b ^ n)⌋₊ ≠ 0 := by omega
    have hMk_le : c ^ (b ^ n) * (2 : ℝ) ^ k ≤ (cfDigit x n : ℝ) := by
      have hpow : (2 : ℝ) ^ k ≤ (cfDigit x n : ℝ) / c ^ (b ^ n) :=
        (by exact_mod_cast Nat.pow_log_le_self 2 hfl_ne :
          (2 : ℝ) ^ k ≤ (⌊(cfDigit x n : ℝ) / c ^ (b ^ n)⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      rwa [le_div_iff₀ hcb_pos, mul_comm] at hpow
    have hlt_2Mk : (cfDigit x n : ℝ) ≤ 2 * (c ^ (b ^ n) * (2 : ℝ) ^ k) := by
      have hpow : (cfDigit x n : ℝ) / c ^ (b ^ n) ≤ (2 : ℝ) ^ (k + 1) := by
        have h1' : (cfDigit x n : ℝ) / c ^ (b ^ n) ≤
            (⌊(cfDigit x n : ℝ) / c ^ (b ^ n)⌋₊ : ℝ) + 1 :=
          (Nat.lt_floor_add_one _).le
        have h2' : (⌊(cfDigit x n : ℝ) / c ^ (b ^ n)⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
        exact h1'.trans h2'
      rw [div_le_iff₀ hcb_pos] at hpow
      calc (cfDigit x n : ℝ) ≤ (2 : ℝ) ^ (k + 1) * c ^ (b ^ n) := hpow
        _ = 2 * (c ^ (b ^ n) * (2 : ℝ) ^ k) := by rw [pow_succ']; ring
    let σ : Fin (n - 1) → ℕ := fun i ↦ cfDigit x (i.1 + 1)
    have hσ_mem : σ ∈ Nat.boundedProdTuples
        ⌊(2 * (c ^ (b ^ n) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n - 1) := by
      rw [Nat.mem_boundedProdTuples_floor_iff (by positivity)]
      refine ⟨fun i ↦ h1 (i.1 + 1) (by omega), ?_⟩
      have hprod_eq : (∏ i : Fin (n - 1), (σ i : ℝ)) =
          ∏ j ∈ Finset.Icc 1 (n - 1), (cfDigit x j : ℝ) := by
        rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
          ← Fin.prod_univ_eq_prod_range]
        exact Finset.prod_congr rfl fun i _ ↦ by dsimp [σ]; rw [Nat.add_comm 1 i.1]
      rw [hprod_eq]
      exact hprod_le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hlt_2Mk (by positivity))
    have hM_pos : 0 < c ^ (b ^ n) * (2 : ℝ) ^ k := by positivity
    exact mem_iUnion.mpr ⟨⟨⟨n, hn_ge⟩, k, ⟨σ, hσ_mem⟩⟩,
      mem_luczakTailInterval_of_cfDigit hx.1 hirr hn2 hM_pos hMk_le⟩
  · have hA_nn : ∀ n, 0 ≤ luczakTerm b c δ C₀ C₁ η n := fun n ↦ by
      dsimp only [luczakTerm]; split_ifs with hn2 <;> positivity
    have hA_sub_sum : Summable (fun n : {n : ℕ // N₀ + m ≤ n} ↦ luczakTerm b c δ C₀ C₁ η n.1) :=
      hA_sum.comp_injective Subtype.val_injective
    have htail_le : (∑' n : {n : ℕ // N₀ + m ≤ n}, luczakTerm b c δ C₀ C₁ η n.1) ≤ 1 := by
      have hrew : ∀ N : ℕ, (∑' n : {n : ℕ // N ≤ n}, luczakTerm b c δ C₀ C₁ η n.1) =
          (∑' n : ℕ, luczakTerm b c δ C₀ C₁ η n) -
            ∑ n ∈ Finset.range N, luczakTerm b c δ C₀ C₁ η n := fun N ↦ by
        rw [← hA_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
        let e : {n : ℕ // N ≤ n} ≃ ℕ :=
          ⟨fun x ↦ x.1 - N, fun k ↦ ⟨k + N, by omega⟩,
            fun x ↦ Subtype.ext (Nat.sub_add_cancel x.2), fun k ↦ Nat.add_sub_cancel k N⟩
        rw [← e.tsum_eq]
        exact tsum_congr fun x ↦ by dsimp [e]; rw [Nat.sub_add_cancel x.2]
      have hsum_mono : ∑ n ∈ Finset.range N₀, luczakTerm b c δ C₀ C₁ η n ≤
          ∑ n ∈ Finset.range (N₀ + m), luczakTerm b c δ C₀ C₁ η n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right N₀ m))
          fun _ _ _ ↦ hA_nn _
      have hN0_le : (∑' n : {n : ℕ // N₀ ≤ n}, luczakTerm b c δ C₀ C₁ η n.1) ≤ 1 :=
        (hN₂ N₀ (le_max_right _ N₂)).le
      rw [hrew (N₀ + m)]; rw [hrew N₀] at hN0_le; linarith
    have hsplit : (∑' p : LuczakCoverIndex c b β N₀ m,
        Metric.ediam (luczakCoverSet c b β N₀ m p) ^ s) =
        ∑' n : {n : ℕ // N₀ + m ≤ n}, ∑' k : ℕ,
          ∑ σ ∈ Nat.boundedProdTuples
              ⌊(2 * (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n.1 - 1),
            Metric.ediam (luczakTailInterval (n.1 - 1) σ (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ s := by
      dsimp only [LuczakCoverIndex, luczakCoverSet]
      rw [tsum_sigma']
      refine tsum_congr fun n ↦ ?_
      rw [tsum_sigma']
      refine tsum_congr fun k ↦ ?_
      rw [tsum_fintype]
      exact Finset.sum_coe_sort
        (Nat.boundedProdTuples ⌊(2 * (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n.1 - 1))
        (fun σ ↦ Metric.ediam (luczakTailInterval (n.1 - 1) σ (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ s)
    calc (∑' p : LuczakCoverIndex c b β N₀ m, Metric.ediam (luczakCoverSet c b β N₀ m p) ^ s)
        = ∑' n : {n : ℕ // N₀ + m ≤ n}, ∑' k : ℕ,
            ∑ σ ∈ Nat.boundedProdTuples
                ⌊(2 * (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ (1 / (β - 1))⌋₊ (n.1 - 1),
              Metric.ediam (luczakTailInterval (n.1 - 1) σ (c ^ (b ^ n.1) * (2 : ℝ) ^ k)) ^ s :=
          hsplit
      _ ≤ ∑' n : {n : ℕ // N₀ + m ≤ n}, ENNReal.ofReal (luczakTerm b c δ C₀ C₁ η n.1) := by
          refine tsum_le_tsum fun n ↦ ?_
          have hnN₀ : max N₁ 2 ≤ n.1 :=
            le_trans (le_max_left _ N₂) (le_trans (Nat.le_add_right N₀ m) n.2)
          have hn2 : 2 ≤ n.1 := le_trans (le_max_right N₁ 2) hnN₀
          exact k_series_sum_le hs0 hs_hi hβ1 hb hc1 hδ hn2 (hc2 n.1 hnN₀)
      _ = ENNReal.ofReal (∑' n : {n : ℕ // N₀ + m ≤ n}, luczakTerm b c δ C₀ C₁ η n.1) :=
          ofReal_tsum_subtype (luczakTerm b c δ C₀ C₁ η) (N₀ + m) hA_nn hA_sub_sum
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal htail_le
      _ = 1 := ENNReal.ofReal_one

end LuczakCoveringHelpers

/-! ### 5. Łuczak's Super-Exponential Hausdorff Dimension Theorem and Witnesses -/

section LuczakSuperExp

/-- **Łuczak's theorem (lower bound, 1997)**: for all real `1 < a` and `1 < b`,
`ENNReal.ofReal (1 / (b + 1)) ≤ dimH (superExpNondecSet a b)`. -/
theorem le_dimH_superExpNondecSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ENNReal.ofReal (1 / (b + 1)) ≤ dimH (superExpNondecSet a b) := by
  let t : ℕ → ℕ := fun n ↦ max 2 ⌈a ^ (b ^ n)⌉₊
  have ht2 : ∀ n, 1 ≤ n → 2 ≤ t n := fun n _ ↦ le_max_left 2 _
  have ht_mono : ∀ n, 1 ≤ n → t n ≤ t (n + 1) := fun n _ ↦ by
    have hpow : b ^ n ≤ b ^ (n + 1) := pow_le_pow_right₀ hb.le (Nat.le_succ n)
    have hrpow : a ^ (b ^ n) ≤ a ^ (b ^ (n + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ha.le hpow
    exact max_le_max_left 2 (Nat.ceil_mono hrpow)
  have hsub : scaledBlockSet t ⊆ superExpNondecSet a b := by
    intro x hx
    have hlt := scaledBlockSet_subset_of_monotone ht_mono hx
    refine ⟨⟨hlt.1, fun n hn ↦ ?_⟩, mem_nondecDigitSet_iff.mpr ⟨hlt.1, fun n hn ↦ (hlt.2 n hn).le⟩⟩
    have h1 : a ^ (b ^ n) ≤ (t n : ℝ) := (rpow_geom_bounds ha hb n).1
    have h2 : t n ≤ cfDigit x n := by
      have := ((mem_scaledBlockSet_iff.mp hx).2 n hn).1
      nlinarith
    exact h1.trans (by exact_mod_cast h2)
  have hexp : scaledBlockExp t = ENNReal.ofReal (b - 1) := by
    rw [scaledBlockExp_def]
    have h_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal
        ((2 * Real.log ((n + 1).factorial : ℝ) + Real.log (t (n + 1) : ℝ)) /
          Real.log (∏ k ∈ Finset.Icc 1 n, (t k : ℝ)))) atTop (𝓝 (ENNReal.ofReal (b - 1))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_scaledBlockRatio_superExp ha hb)
    exact h_enn.limsup_eq
  have hdim_eq : dimH (scaledBlockSet t) = ENNReal.ofReal (1 / (b + 1)) := by
    rw [dimH_scaledBlockSet ht2, hexp]
    have hbm1 : 0 ≤ b - 1 := by linarith
    have hbp1 : 0 < b + 1 := by linarith
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
    rw [h2, ← ENNReal.ofReal_add (by norm_num) hbm1, show (2 : ℝ) + (b - 1) = b + 1 by ring,
      one_div, ← ENNReal.ofReal_inv_of_pos hbp1, ← one_div]
  exact hdim_eq ▸ dimH_mono hsub

/-- **Łuczak's theorem (upper bound, 1997)**: for all real `1 < a` and `1 < b`,
`dimH (superExpLimsupSet a b) ≤ ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_superExpLimsupSet_le {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (superExpLimsupSet a b) ≤ ENNReal.ofReal (1 / (b + 1)) := by
  have hlt_half : 1 / (b + 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]; linarith
  have hnn : 0 ≤ 1 / (b + 1) := by positivity
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεpos : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
  let δ : ℝ := min ((ε : ℝ) / 2) ((1 / 2 - 1 / (b + 1)) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_le_ε : δ ≤ (ε : ℝ) := (min_le_left _ _).trans (by linarith)
  have hs_lo : 1 / (b + 1) < 1 / (b + 1) + δ := by linarith
  have hs_hi : 1 / (b + 1) + δ < 1 / 2 := by
    have := min_le_right ((ε : ℝ) / 2) ((1 / 2 - 1 / (b + 1)) / 2)
    linarith
  calc dimH (superExpLimsupSet a b)
      ≤ ENNReal.ofReal (1 / (b + 1) + δ) :=
        dimH_superExpLimsupSet_le_of_btwn ha hb hs_lo hs_hi
    _ = ENNReal.ofReal (1 / (b + 1)) + ENNReal.ofReal δ := ENNReal.ofReal_add hnn hδ_pos.le
    _ ≤ ENNReal.ofReal (1 / (b + 1)) + ε := by
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hδ_le_ε

/-- **Łuczak's super-exponential theorem (uniform non-decreasing set)**: for all real `1 < a`
and `1 < b`, `dimH (superExpNondecSet a b) = ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_superExpNondecSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (superExpNondecSet a b) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm ((dimH_mono (superExpNondecSet_subset_superExpLimsupSet a b)).trans
    (dimH_superExpLimsupSet_le ha hb)) (le_dimH_superExpNondecSet ha hb)

/-- **Łuczak's super-exponential theorem (uniform set)**: for all real `1 < a` and `1 < b`,
`dimH (superExpSet a b) = ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_superExpSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (superExpSet a b) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm ((dimH_mono (superExpSet_subset_superExpLimsupSet a b)).trans
    (dimH_superExpLimsupSet_le ha hb))
    ((le_dimH_superExpNondecSet ha hb).trans
      (dimH_mono (superExpNondecSet_subset_superExpSet a b)))

/-- **Łuczak's super-exponential theorem (non-decreasing limsup set)**: for all real `1 < a`
and `1 < b`, `dimH (superExpNondecLimsupSet a b) = ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_superExpNondecLimsupSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (superExpNondecLimsupSet a b) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm
    ((dimH_mono (superExpNondecLimsupSet_subset_superExpLimsupSet a b)).trans
      (dimH_superExpLimsupSet_le ha hb))
    ((le_dimH_superExpNondecSet ha hb).trans
      (dimH_mono (superExpNondecSet_subset_superExpNondecLimsupSet a b)))

/-- **Łuczak's super-exponential theorem (limsup set)**: for all real `1 < a` and `1 < b`,
`dimH (superExpLimsupSet a b) = ENNReal.ofReal (1 / (b + 1))`. -/
theorem dimH_superExpLimsupSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    dimH (superExpLimsupSet a b) = ENNReal.ofReal (1 / (b + 1)) :=
  le_antisymm (dimH_superExpLimsupSet_le ha hb) ((le_dimH_superExpNondecSet ha hb).trans
    (dimH_mono (superExpNondecSet_subset_superExpLimsupSet a b)))

/-- Non-emptiness witness for `superExpNondecSet a b` when `1 < a` and `1 < b`: the infinite
regular continued fraction `[0; d_1, d_2, …]` with `d_n = max 1 ⌈a ^ (b ^ n)⌉₊` lies in
`superExpNondecSet a b`. -/
theorem infEvalInt_mem_superExpNondecSet {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    infEvalInt 0 (fun n ↦ max 1 ⌈a ^ (b ^ n)⌉₊) ∈ superExpNondecSet a b := by
  let d : ℕ → ℕ := fun n ↦ max 1 ⌈a ^ (b ^ n)⌉₊
  have hd1 : ∀ i, 1 ≤ i → 1 ≤ d i := fun _ _ ↦ le_max_left 1 _
  have hx01 : infEvalInt 0 d ∈ Ioo (0 : ℝ) 1 :=
    ⟨infEvalInt_zero_pos hd1, infEvalInt_zero_lt_one hd1⟩
  have hdig : ∀ n, 1 ≤ n → cfDigit (infEvalInt 0 d) n = d n :=
    fun n hn ↦ cfDigit_infEvalInt_zero hd1 hn
  refine ⟨⟨hx01, fun n hn ↦ ?_⟩, mem_nondecDigitSet_iff.mpr ⟨hx01, fun n hn ↦ ?_⟩⟩
  · rw [hdig n hn]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈a ^ (b ^ n)⌉₊)
  · rw [hdig n hn, hdig (n + 1) (by omega)]
    exact max_le_max_left 1 (Nat.ceil_mono
      (Real.rpow_le_rpow_of_exponent_le ha.le (pow_le_pow_right₀ hb.le (Nat.le_succ n))))

/-- Concrete witness for Łuczak's theorem at `(a, b) = (2, 2)`: all four super-exponential sets
have Hausdorff dimension `ENNReal.ofReal (1 / 3)`, `infEvalInt 0 (fun n ↦ 2 ^ (2 ^ n))` belongs to
`superExpNondecSet 2 2`, and `(√5 - 1) / 2` does not belong to `superExpLimsupSet 2 2`. -/
private theorem superExp_two_two_witness :
    dimH (superExpNondecSet 2 2) = ENNReal.ofReal (1 / 3) ∧
      dimH (superExpSet 2 2) = ENNReal.ofReal (1 / 3) ∧
      dimH (superExpNondecLimsupSet 2 2) = ENNReal.ofReal (1 / 3) ∧
      dimH (superExpLimsupSet 2 2) = ENNReal.ofReal (1 / 3) ∧
      infEvalInt 0 (fun n ↦ 2 ^ (2 ^ n)) ∈ superExpNondecSet 2 2 ∧
      (√5 - 1) / 2 ∉ superExpLimsupSet 2 2 := by
  have ha : (1 : ℝ) < 2 := by norm_num
  have hmem : infEvalInt 0 (fun n ↦ 2 ^ (2 ^ n)) ∈ superExpNondecSet 2 2 := by
    have heq : (fun n : ℕ ↦ max 1 ⌈(2 : ℝ) ^ ((2 : ℝ) ^ n)⌉₊) = fun n ↦ 2 ^ (2 ^ n) := by
      ext n
      have hcast : ((2 ^ (2 ^ n) : ℕ) : ℝ) = (2 : ℝ) ^ ((2 : ℝ) ^ n) := by
        push_cast; rw [← Real.rpow_natCast]; push_cast; rfl
      rw [← hcast, Nat.ceil_natCast]
      exact Nat.max_eq_right (Nat.one_le_two_pow)
    simpa only [heq] using infEvalInt_mem_superExpNondecSet ha ha
  have hnmem : (√5 - 1) / 2 ∉ superExpLimsupSet 2 2 := by
    rintro ⟨_, hfreq⟩
    obtain ⟨n, hn1, hge⟩ := Filter.frequently_atTop.mp hfreq 1
    rw [golden_ratio_infEval_witness.2.2.2.2.2 n hn1, Nat.cast_one] at hge
    have h1lt : (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) ^ n) :=
      Real.one_lt_rpow ha (pow_pos (by norm_num) n)
    linarith
  refine ⟨?_, ?_, ?_, ?_, hmem, hnmem⟩
  · simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using dimH_superExpNondecSet ha ha
  · simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using dimH_superExpSet ha ha
  · simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using dimH_superExpNondecLimsupSet ha ha
  · simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using dimH_superExpLimsupSet ha ha

end LuczakSuperExp

end PaperLib.GenContFract
