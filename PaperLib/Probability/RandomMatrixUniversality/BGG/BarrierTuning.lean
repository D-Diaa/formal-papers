/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BarrierDomination
public import PaperLib.Probability.RandomMatrixUniversality.BGG.LocalizedBlock
public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockLeibniz

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tuned Parameter Instantiation for the Zero-Constant Fractional Barrier

Instantiates `BarrierDomination.tricomi_zero_const_barrier_dominance` at the explicit
asymptotic tuning
* `Δ₀ := 10 * bulkRigidityScale N κ' τ` (`~ N ^ (-1 + 4τ)` with `τ ≤ 1 / 1000`),
* `L_0 := (N : ℝ) ^ (-(24 / 25 : ℝ))`,
and wraps the profiles `(φ, φ', b, b')` with `Icc s_L s_R` indicators so they are
globally `Measurable`, `C¹` on the open window `Ioo s_L s_R`, `ContinuousOn` on each
rigidity box interval `[γ_{a+k} - Δ₀, γ_{a+k} + Δ₀] ⊆ Ioo s_L s_R`, satisfy quantitative
interior decay `O(N ^ (-(1 / 25 : ℝ)))`, and satisfy the two-sided wall-augmented discrete
operator inequality on `rigidBlockDomain`.

## Main theorems
- `measurable_indicator_Icc_of_continuousOn`: global Borel measurability of the `Icc`
  indicator of any `ContinuousOn` function.
- `rigidityTol_le_bulkRigidityScale_of_le`: bulk rigidity tolerance bound using the
  sharper upper hypothesis `k.val ≤ (1 - κ' / 2) * N`.
- `classicalIncLoc_sub_ge_real`: real-valued spacing lower bound
  `π * ((k.val - j.val) / N) ≤ classicalIncLoc N k - classicalIncLoc N j`
  (companion to `WeylLocalized.classicalIncLoc_sub_ge`).
- `interior_sep_of_extRigid`: separation `(1 / 4) * N ^ (-3/4)` of interior block coordinates
  `k ∈ [K/4, 3K/4]` from the boundary particles `y_L, y_R`.
- `tricomi_tuned_barrier_of_extRigid`: master parameter-tuned barrier existence theorem.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Real
open scoped Topology BigOperators
open PaperLib.Probability.RandomMatrixUniversality.BGG

namespace ProbabilityTheory

/-! ### 1. Measurability, bulk tolerance, and classical spacing helpers -/

/-- Global Borel measurability of `(Icc a b).indicator f` for any `f` continuous on `[a, b]`. -/
theorem measurable_indicator_Icc_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Measurable ((Icc a b).indicator f) := by
  refine measurable_of_isClosed fun s hs ↦ ?_
  have h1 : MeasurableSet (Icc a b ∩ f ⁻¹' s) :=
    (hf.preimage_isClosed_of_isClosed isClosed_Icc hs).measurableSet
  by_cases h0 : (0 : ℝ) ∈ s
  · have heq : (Icc a b).indicator f ⁻¹' s = (Icc a b ∩ f ⁻¹' s) ∪ (Icc a b)ᶜ := by
      ext x; by_cases hx : x ∈ Icc a b <;> simp [Set.indicator, hx, h0]
    rw [heq]
    exact h1.union isClosed_Icc.measurableSet.compl
  · have heq : (Icc a b).indicator f ⁻¹' s = Icc a b ∩ f ⁻¹' s := by
      ext x; by_cases hx : x ∈ Icc a b <;> simp [Set.indicator, hx, h0]
    rw [heq]
    exact h1

/-- Stronger bulk tolerance lemma: uses `(k.val : ℝ) ≤ (1 - κ' / 2) * N` rather than
`(k.val + 1 : ℝ) ≤ (1 - κ' / 2) * N`. -/
theorem rigidityTol_le_bulkRigidityScale_of_le {N : ℕ} (hN : 1 ≤ N) {κ' τ : ℝ} (hκ' : 0 < κ')
    {k : Fin N} (hkL : (κ' / 2) * (N : ℝ) ≤ (k.val + 1 : ℝ))
    (hkR : (k.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ)) :
    rigidityTol N τ k ≤ bulkRigidityScale N κ' τ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmin_ge : (κ' / 2) * (N : ℝ) ≤ ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) := by
    rw [Nat.cast_min, le_min_iff]
    refine ⟨by exact_mod_cast hkL, ?_⟩
    rw [Nat.cast_sub k.isLt.le]
    linarith only [hkR]
  have hκ2_pos : 0 < κ' / 2 := by positivity
  have hrpow_le : ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      ((κ' / 2) * (N : ℝ)) ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hκ2_pos hN_pos) hmin_ge (by norm_num)
  rw [Real.mul_rpow hκ2_pos.le hN_pos.le] at hrpow_le
  rw [rigidityTol_def, bulkRigidityScale_def]
  have hN_pow : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ)) =
      (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; ring
  calc 40 * (N : ℝ) ^ (4 * τ) *
        ((min (k.val + 1) (N - k.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) *
        (N : ℝ) ^ (-(2 / 3 : ℝ))
      ≤ 40 * (N : ℝ) ^ (4 * τ) *
          ((κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 / 3 : ℝ))) *
          (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
          (by positivity)
    _ = 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) *
          ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(2 / 3 : ℝ))) := by ring
    _ = 40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by rw [hN_pow]

/-- Real-subtraction classical spacing lower bound:
`π * ((k.val - j.val) / N) ≤ classicalIncLoc N k - classicalIncLoc N j` for `j ≤ k`.
Companion to `WeylLocalized.classicalIncLoc_sub_ge` (which uses `ℕ`-subtraction). -/
theorem classicalIncLoc_sub_ge_real {N : ℕ} {j k : Fin N} (hjk : j ≤ k) :
    Real.pi * (((k.val : ℝ) - (j.val : ℝ)) / (N : ℝ)) ≤
      classicalIncLoc N k - classicalIncLoc N j := by
  have hN1 : 1 ≤ N := Fin.pos j
  have hsp := classicalIncLoc_sub_ge hN1 hjk
  rw [Nat.cast_sub hjk] at hsp
  linarith only [hsp, show Real.pi * (((k.val : ℝ) - (j.val : ℝ)) / (N : ℝ)) =
    Real.pi * ((k.val : ℝ) - (j.val : ℝ)) / (N : ℝ) by ring]

/-! ### 2. Private asymptotic and transfer helpers -/

/-- Explicit threshold helper for negative-exponent powers on `ℕ`:
for any `C : ℝ`, `α < 0`, and `ε > 0`, there exists `N₀ ≥ 1` with `C * N ^ α ≤ ε` for `N ≥ N₀`. -/
private lemma exists_nat_rpow_neg_le {C α ε : ℝ} (hα : α < 0) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → C * (N : ℝ) ^ α ≤ ε := by
  set C' := max 0 C
  have hC'_nn : 0 ≤ C' := le_max_left 0 C
  have hC_le : C ≤ C' := le_max_right 0 C
  have hma : 0 < -α := neg_pos.mpr hα
  set B := (C' / ε) ^ (-α)⁻¹
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 B)
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ N := (le_max_left 1 N₀).trans hN
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hBN : B ≤ (N : ℝ) := by
    have h1 : max 1 B ≤ (N₀ : ℝ) := hN₀
    have h2 : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right 1 N₀).trans hN)
    exact (le_max_right 1 B).trans (h1.trans h2)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (div_nonneg hC'_nn hε.le) _
  have hpow : C' / ε ≤ (N : ℝ) ^ (-α) := by
    have h1 := Real.rpow_le_rpow hB_nn hBN hma.le
    have hinv : B ^ (-α) = C' / ε := by
      dsimp only [B]
      rw [← Real.rpow_mul (div_nonneg hC'_nn hε.le), inv_mul_cancel₀ hma.ne', Real.rpow_one]
    linarith only [h1, hinv]
  have hNα_pos : 0 < (N : ℝ) ^ (-α) := Real.rpow_pos_of_pos hN_pos _
  calc C * (N : ℝ) ^ α ≤ C' * (N : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
    _ = C' / (N : ℝ) ^ (-α) := by
        rw [Real.rpow_neg hN_pos.le, div_inv_eq_mul]
    _ ≤ ε := by
        rw [div_le_iff₀ hNα_pos]
        have := (div_le_iff₀ hε).mp hpow
        linarith only [this]

/-- Elementary log bound: `1 + max 0 (log (4 / N^(-24/25))) ≤ 100 * N^(1/100)` for `N ≥ 1`. -/
private lemma one_add_max_log_four_div_rpow_le {N : ℕ} (hN : 1 ≤ N) :
    1 + max 0 (Real.log (4 / (N : ℝ) ^ (-(24 / 25 : ℝ)))) ≤ 100 * (N : ℝ) ^ (1 / 100 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hN100_ge1 : 1 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hlogN : Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 100 : ℝ))
    rw [Real.log_rpow hN_pos] at h1
    linarith only [h1]
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith only [this]
  have hlog_eq : Real.log (4 / (N : ℝ) ^ (-(24 / 25 : ℝ))) =
      Real.log 4 + (24 / 25 : ℝ) * Real.log (N : ℝ) := by
    rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos hN_pos _).ne',
      Real.log_rpow hN_pos]
    ring
  have hlog_le : Real.log (4 / (N : ℝ) ^ (-(24 / 25 : ℝ))) ≤ 99 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    rw [hlog_eq]
    linarith only [hlog4, hlogN, hN100_ge1]
  have hmax_le : max 0 (Real.log (4 / (N : ℝ) ^ (-(24 / 25 : ℝ)))) ≤
      99 * (N : ℝ) ^ (1 / 100 : ℝ) :=
    max_le (by positivity) hlog_le
  linarith only [hmax_le, hN100_ge1]

/-- Congruence of `blockDiscreteOp` when `φ, φ'` are indicator-wrapped on `Icc s_L s_R`
containing every block coordinate `u j`. -/
private lemma blockDiscreteOp_indicator_eq {N a K : ℕ} {s_L s_R : ℝ}
    (y : BlockExt N a K → ℝ) (f f' f'' : ℝ → ℝ) (u : Fin K → ℝ) (k : Fin K)
    (hu : ∀ j : Fin K, u j ∈ Icc s_L s_R) :
    blockDiscreteOp y ((Icc s_L s_R).indicator f) ((Icc s_L s_R).indicator f') f'' u k =
      blockDiscreteOp y f f' f'' u k := by
  rw [blockDiscreteOp_def, blockDiscreteOp_def]
  rw [Set.indicator_of_mem (hu k), Set.indicator_of_mem (hu k)]
  have hsum : ∑ j ∈ Finset.univ.erase k,
      (f (u k) - (Icc s_L s_R).indicator f (u j)) / (u k - u j) ^ 2 =
      ∑ j ∈ Finset.univ.erase k, (f (u k) - f (u j)) / (u k - u j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [Set.indicator_of_mem (hu j)]
  rw [hsum]

/-- Transfer `HasDerivAt` through `Set.indicator (Icc s_L s_R)` at any interior point
`t ∈ Ioo s_L s_R`. -/
private lemma hasDerivAt_indicator_Icc_of_mem_Ioo {s_L s_R t : ℝ} {f f' : ℝ → ℝ}
    (ht : t ∈ Ioo s_L s_R) (hd : HasDerivAt f (f' t) t) :
    HasDerivAt ((Icc s_L s_R).indicator f) (f' t) t := by
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
  exact Set.indicator_of_mem (show x ∈ Icc s_L s_R from ⟨hx.1.le, hx.2.le⟩) f

/-- Bulk rigidity bounds at the two adjacent exterior boundary particles `a - 1` and `a + K`. -/
private lemma extRigid_boundary_tol {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {κ' τ : ℝ} (hκ' : 0 < κ') (hNκ : 2 ≤ κ' * (N : ℝ))
    (ha_lo : κ' * (N : ℝ) ≤ (a + 1 : ℝ)) (ha_hi : ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ))
    {y : BlockExt N a K → ℝ} (hy : y ∈ extRigidEvent N a K τ) :
    |y (blockLeftIdx ha hN) - classicalIncLoc N (blockLeftIdx ha hN).1| ≤
        bulkRigidityScale N κ' τ ∧
    |y (blockRightIdx hN) - classicalIncLoc N (blockRightIdx hN).1| ≤
        bulkRigidityScale N κ' τ := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hy' := (extRigidEvent_def N a K τ ▸ hy).2
  constructor
  · refine (hy' (blockLeftIdx ha hN)).trans
      (rigidityTol_le_bulkRigidityScale_of_le hN1 hκ' ?_ ?_)
    · have hval : (blockLeftIdx ha hN).1.val = a - 1 := by rw [blockLeftIdx_def]
      rw [hval, Nat.cast_sub ha, Nat.cast_one]
      linarith only [ha_lo, hNκ]
    · have hval : (blockLeftIdx ha hN).1.val = a - 1 := by rw [blockLeftIdx_def]
      rw [hval]
      have hle : ((a - 1 : ℕ) : ℝ) ≤ ((a + K : ℕ) : ℝ) := by
        exact_mod_cast (by omega : a - 1 ≤ a + K)
      linarith only [hle, ha_hi, hκ', hN_pos, mul_pos hκ' hN_pos]
  · refine (hy' (blockRightIdx hN)).trans
      (rigidityTol_le_bulkRigidityScale_of_le hN1 hκ' ?_ ?_)
    · have hval : (blockRightIdx hN).1.val = a + K := by rw [blockRightIdx_def]
      rw [hval]
      have hge : (a + 1 : ℝ) ≤ ((a + K : ℕ) : ℝ) + 1 := by
        push_cast; linarith only [Nat.cast_nonneg (α := ℝ) K]
      linarith only [hge, ha_lo, mul_pos hκ' hN_pos]
    · have hval : (blockRightIdx hN).1.val = a + K := by rw [blockRightIdx_def]
      rw [hval]
      linarith only [ha_hi, mul_pos hκ' hN_pos]

/-! ### 3. Interior separation lemma -/

/-- Interior separation from boundary particles: for `k ∈ [K/4, 3K/4]` inside a block of size
`K ≥ (1/2) * N^(1/4)`, every rigid configuration `u ∈ rigidBlockDomain ha hN (10 * B) y`
stays at distance at least `(1 / 4) * N^(-3/4)` from both `y_L` and `y_R`. -/
theorem interior_sep_of_extRigid {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ N₁ : ℕ, ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
      N₁ ≤ N →
      κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
      ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
      (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
      ∀ {y : BlockExt N a K → ℝ}, y ∈ extRigidEvent N a K τ →
      ∀ {u : Fin K → ℝ}, u ∈ rigidBlockDomain ha hN (10 * bulkRigidityScale N κ' τ) y →
      ∀ {k : Fin K}, (K : ℝ) / 4 ≤ (k.val : ℝ) → (k.val : ℝ) ≤ 3 * (K : ℝ) / 4 →
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
          min (u k - y (blockLeftIdx ha hN)) (y (blockRightIdx hN) - u k) := by
  have _ := hτ_pos
  have hκ'_pos : 0 < κ' := hκ'.1
  set C_B := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  obtain ⟨N_a, hNa1, hNa⟩ := exists_nat_rpow_neg_le (C := 2) (α := -(1 : ℝ)) (ε := κ')
    (by norm_num) hκ'_pos
  obtain ⟨N_b, hNb1, hNb⟩ := exists_nat_rpow_neg_le (C := 11 * C_B)
    (α := -(123 / 500 : ℝ)) (ε := 1 / 8) (by norm_num) (by norm_num)
  refine ⟨max N_a N_b, fun N a K ha hN hN_ge ha_lo ha_hi hK_lo y hy u hu k hkL hkR ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_trans hNa1 (le_max_left N_a N_b)) hN_ge
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1R
  have hNκ : 2 ≤ κ' * (N : ℝ) := by
    have h1 := hNa N ((le_max_left N_a N_b).trans hN_ge)
    rw [Real.rpow_neg_one] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 hN_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one] at hmul
    exact hmul
  have hbd := extRigid_boundary_tol ha hN hκ'_pos hNκ ha_lo ha_hi hy
  have hbx := (rigidBlockBox_def N a K (le_of_lt hN) (10 * bulkRigidityScale N κ' τ) ▸
    (rigidBlockDomain_def ha hN (10 * bulkRigidityScale N κ' τ) y ▸ hu).2) k
  have hB_le : 11 * bulkRigidityScale N κ' τ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    have h1 := hNb N ((le_max_right N_a N_b).trans hN_ge)
    have hexp : -(1 : ℝ) + 4 * τ ≤ -(123 / 500 : ℝ) + -(3 / 4 : ℝ) := by linarith only [hτ_le]
    have hrpow : (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) ≤
        (N : ℝ) ^ (-(123 / 500 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le hN1R hexp).trans_eq (Real.rpow_add hN_pos _ _)
    rw [bulkRigidityScale_def]
    calc 11 * (40 * (κ' / 2) ^ (-(1 / 3 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
        = (11 * C_B) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by dsimp only [C_B]; ring
      _ ≤ (11 * C_B) * ((N : ℝ) ^ (-(123 / 500 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (11 * C_B * (N : ℝ) ^ (-(123 / 500 : ℝ))) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by ring
      _ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpow_div : (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hgap_scale : (3 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      Real.pi * (((K : ℝ) / 4) / (N : ℝ)) := by
    have h1 : (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) / 4 := by linarith only [hK_lo]
    calc (3 / 8 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))
        = 3 * ((1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) / (N : ℝ)) := by rw [← hpow_div]; ring
      _ ≤ Real.pi * (((K : ℝ) / 4) / (N : ℝ)) :=
          mul_le_mul hpi3.le (div_le_div_of_nonneg_right h1 hN_pos.le)
            (by positivity) Real.pi_pos.le
  refine le_min ?_ ?_
  · have hle : (blockLeftIdx ha hN).1 ≤ blockIdx (le_of_lt hN) k := by
      rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
    have hsp := classicalIncLoc_sub_ge_real hle
    have hdiff : (((blockIdx (le_of_lt hN) k).val : ℝ) -
        ((blockLeftIdx ha hN).1.val : ℝ)) ≥ (K : ℝ) / 4 := by
      rw [blockIdx_def, blockLeftIdx_def]; dsimp
      rw [Nat.cast_add, Nat.cast_sub ha, Nat.cast_one]
      linarith only [hkL]
    have hsp' : Real.pi * (((K : ℝ) / 4) / (N : ℝ)) ≤
        classicalIncLoc N (blockIdx (le_of_lt hN) k) -
          classicalIncLoc N (blockLeftIdx ha hN).1 :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff hN_pos.le)
        Real.pi_pos.le).trans hsp
    have hu_lo := (abs_lt.mp hbx).1
    have hy_hi := (abs_le.mp hbd.1).2
    linarith only [hgap_scale, hsp', hu_lo, hy_hi, hB_le]
  · have hle : blockIdx (le_of_lt hN) k ≤ (blockRightIdx hN).1 := by
      rw [Fin.le_def, blockIdx_def, blockRightIdx_def]; dsimp; omega
    have hsp := classicalIncLoc_sub_ge_real hle
    have hdiff : (((blockRightIdx hN).1.val : ℝ) -
        ((blockIdx (le_of_lt hN) k).val : ℝ)) ≥ (K : ℝ) / 4 := by
      rw [blockRightIdx_def, blockIdx_def]; dsimp
      rw [Nat.cast_add, Nat.cast_add]
      linarith only [hkR]
    have hsp' : Real.pi * (((K : ℝ) / 4) / (N : ℝ)) ≤
        classicalIncLoc N (blockRightIdx hN).1 -
          classicalIncLoc N (blockIdx (le_of_lt hN) k) :=
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff hN_pos.le)
        Real.pi_pos.le).trans hsp
    have hu_hi := (abs_lt.mp hbx).2
    have hy_lo := (abs_le.mp hbd.2).1
    linarith only [hgap_scale, hsp', hu_hi, hy_lo, hB_le]

/-! ### 4. Master parameter-tuned zero-constant barrier theorem -/

/-- Asymptotic threshold pack delivering all 10 parameter inequalities required by
`tricomi_zero_const_barrier_dominance` at `Δ₀ = 10 * bulkRigidityScale N κ' τ` and
`L_0 = N ^ (-24/25)` simultaneously for all `N ≥ N₀`. -/
private lemma exists_tuned_thresholds {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_le : τ ≤ 1 / 1000) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let Δ₀ := 10 * bulkRigidityScale N κ' τ
      let L_0 := (N : ℝ) ^ (-(24 / 25 : ℝ))
      let w := (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ)
      16 ≤ κ' * (N : ℝ) ∧
      4 ≤ (N : ℝ) * L_0 ∧
      2 * L_0 ≤ κ' * Real.pi / 8 ∧
      L_0 ≤ κ' * Real.pi / 32 ∧
      Δ₀ + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32 ∧
      3 / (2 * (N : ℝ)) + Real.pi⁻¹ * (Δ₀ + 2 * L_0) ≤ 3 * κ' / 8 ∧
      Δ₀ + w ≤ L_0 / 16 ∧
      Δ₀ * (1 / (12 * L_0) + 1 / (κ' * Real.pi / 4)) ≤ 1 ∧
      tricomiErrBulk κ' * ((Δ₀ + w) / L_0) *
        (1 + max 0 (Real.log (4 / L_0))) ≤ 16 ∧
      tricomiErrEdge κ' * ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ₀ + 4) /
        ((N : ℝ) * L_0 ^ (1 / 4 : ℝ))) ≤ 16 := by
  have hκ'_pos : 0 < κ' := hκ'.1
  set C_B := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  set C_w := 2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  have hCw_pos : 0 < C_w := by
    have : 0 < Real.sqrt (κ' * Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [C_w]; positivity
  obtain ⟨N₁, hN₁, h1⟩ := exists_nat_rpow_neg_le (C := 16) (α := -(1 : ℝ)) (ε := κ')
    (by norm_num) hκ'_pos
  obtain ⟨N₂, _, h2⟩ := exists_nat_rpow_neg_le (C := 4) (α := -(1 / 25 : ℝ)) (ε := 1)
    (by norm_num) one_pos
  obtain ⟨N₃, _, h3⟩ := exists_nat_rpow_neg_le (C := 1) (α := -(24 / 25 : ℝ))
    (ε := κ' * Real.pi / 32) (by norm_num) (by positivity)
  obtain ⟨N₄, _, h4⟩ := exists_nat_rpow_neg_le (C := 10 * C_B + 40)
    (α := -(497 / 750 : ℝ)) (ε := κ' * Real.pi / 32) (by norm_num) (by positivity)
  obtain ⟨N₅, _, h5⟩ := exists_nat_rpow_neg_le (C := 3 / 2 + Real.pi⁻¹ * (10 * C_B + 2))
    (α := -(24 / 25 : ℝ)) (ε := 3 * κ' / 8) (by norm_num) (by positivity)
  obtain ⟨N₆, _, h6⟩ := exists_nat_rpow_neg_le (C := 10 * C_B + C_w)
    (α := -(9 / 250 : ℝ)) (ε := 1 / 16) (by norm_num) (by norm_num)
  obtain ⟨N₇, _, h7⟩ := exists_nat_rpow_neg_le
    (C := 10 * C_B * (1 / 12 + 1 / (κ' * Real.pi / 4)))
    (α := -(9 / 250 : ℝ)) (ε := 1) (by norm_num) one_pos
  obtain ⟨N₈, _, h8⟩ := exists_nat_rpow_neg_le
    (C := 100 * tricomiErrBulk κ' * (10 * C_B + C_w))
    (α := -(13 / 500 : ℝ)) (ε := 16) (by norm_num) (by norm_num)
  obtain ⟨N₉, _, h9⟩ := exists_nat_rpow_neg_le
    (C := tricomiErrEdge κ' * (124 + 10 * C_B))
    (α := -(189 / 250 : ℝ)) (ε := 16) (by norm_num) (by norm_num)
  set N₀ := max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ (max N₇ (max N₈ N₉)))))))
  have hN₀1 : 1 ≤ N₀ := hN₁.trans (le_max_left _ _)
  refine ⟨N₀, hN₀1, fun N hN ↦ ?_⟩
  have h1' : N₁ ≤ N := (le_max_left _ _).trans hN
  have h2' : N₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have h3' : N₃ ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have h4' : N₄ ≤ N := ((le_max_left _ _).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))).trans hN
  have h5' : N₅ ≤ N := ((le_max_left _ _).trans ((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))).trans hN
  have h6' : N₆ ≤ N := ((le_max_left _ _).trans (((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _))).trans hN
  have h7' : N₇ ≤ N := ((le_max_left _ _).trans ((((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _))).trans hN
  have h8' : N₈ ≤ N := ((le_max_left _ _).trans (((((((le_max_right _ _).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))).trans hN
  have h9' : N₉ ≤ N := ((((((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hN
  have hN1 : 1 ≤ N := hN₀1.trans hN
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1R
  intro Δ₀ L_0 w
  have hL0_pos : 0 < L_0 := Real.rpow_pos_of_pos hN_pos _
  have hΔ₀_eq : Δ₀ = 10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [Δ₀, C_B]; rw [bulkRigidityScale_def]; ring
  have hΔ₀_le_249 : Δ₀ ≤ 10 * C_B * (N : ℝ) ^ (-(249 / 250 : ℝ)) := by
    rw [hΔ₀_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hτ_le])) (by positivity)
  have hw_eq : w = C_w * (N : ℝ) ^ (-(1 : ℝ)) := by
    dsimp only [w, C_w]; rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hw_le_249 : w ≤ C_w * (N : ℝ) ^ (-(249 / 250 : ℝ)) := by
    rw [hw_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)) hCw_pos.le
  have hsum_div : (Δ₀ + w) / L_0 ≤ (10 * C_B + C_w) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by
    have hnum : Δ₀ + w ≤ (10 * C_B + C_w) * (N : ℝ) ^ (-(249 / 250 : ℝ)) := by
      linarith only [hΔ₀_le_249, hw_le_249]
    calc (Δ₀ + w) / L_0 ≤ (10 * C_B + C_w) * (N : ℝ) ^ (-(249 / 250 : ℝ)) / L_0 :=
          div_le_div_of_nonneg_right hnum hL0_pos.le
      _ = (10 * C_B + C_w) * ((N : ℝ) ^ (-(249 / 250 : ℝ)) / (N : ℝ) ^ (-(24 / 25 : ℝ))) := by
          dsimp only [L_0]; ring
      _ = (10 * C_B + C_w) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by
          rw [← Real.rpow_sub hN_pos]; congr 2; norm_num
  have hEB_nn : 0 ≤ tricomiErrBulk κ' := by
    have hK0 : 0 ≤ tricomiDivK0 κ' := by rw [tricomiDivK0_def, tricomiRhoLow_def]; positivity
    have hK1f : 0 ≤ tricomiDivK1 κ' 2 := by
      rw [tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]; positivity
    have hK2f : 0 ≤ tricomiDivK2 κ' 2 5 := by
      rw [tricomiDivK2_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def]; positivity
    have hK3f : 0 ≤ tricomiDivK3 κ' 2 5 18 := by
      rw [tricomiDivK3_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity
    have hK1b : 0 ≤ tricomiDivK1 κ' (1 / 4) := by
      rw [tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]; positivity
    have hK2b : 0 ≤ tricomiDivK2 κ' (1 / 4) (5 / 16) := by
      rw [tricomiDivK2_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def]; positivity
    have hK3b : 0 ≤ tricomiDivK3 κ' (1 / 4) (5 / 16) (45 / 64) := by
      rw [tricomiDivK3_def, tricomiRhoLow_def, rhoB1_def, rhoB2_def, rhoB3_def]; positivity
    rw [tricomiErrBulk_def]; positivity
  have hEE_nn : 0 ≤ tricomiErrEdge κ' := by
    have hK0 : 0 ≤ tricomiDivK0 κ' := by rw [tricomiDivK0_def, tricomiRhoLow_def]; positivity
    have hK1f : 0 ≤ tricomiDivK1 κ' 2 := by
      rw [tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]; positivity
    have hK1b : 0 ≤ tricomiDivK1 κ' (1 / 4) := by
      rw [tricomiDivK1_def, tricomiRhoLow_def, rhoB1_def]; positivity
    rw [tricomiErrEdge_def]; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h1 N h1'
    rw [Real.rpow_neg_one] at this
    have hmul := mul_le_mul_of_nonneg_right this hN_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hN_pos.ne', mul_one] at hmul
    exact hmul
  · have := h2 N h2'
    have hprod : (N : ℝ) * L_0 = (N : ℝ) ^ (1 / 25 : ℝ) := by
      dsimp only [L_0]
      rw [show (N : ℝ) * (N : ℝ) ^ (-(24 / 25 : ℝ)) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(24 / 25 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hN_pos]
      congr 1; norm_num
    rw [hprod]
    have hpos : 0 < (N : ℝ) ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    have hmul := mul_le_mul_of_nonneg_right this hpos.le
    rw [mul_assoc, ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul
  · have := h3 N h3'; simp only [one_mul] at this
    have hpk : 0 < κ' * Real.pi := mul_pos hκ'_pos Real.pi_pos
    dsimp only [L_0]; linarith only [this, hpk]
  · have := h3 N h3'; simpa only [one_mul] using this
  · have hA : Δ₀ ≤ 10 * C_B * (N : ℝ) ^ (-(497 / 750 : ℝ)) :=
      hΔ₀_le_249.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)) (by positivity))
    have hB : 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤
        40 * (N : ℝ) ^ (-(497 / 750 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hτ_le])) (by norm_num)
    have := h4 N h4'
    linarith only [hA, hB, this, show (10 * C_B + 40) * (N : ℝ) ^ (-(497 / 750 : ℝ)) =
      10 * C_B * (N : ℝ) ^ (-(497 / 750 : ℝ)) + 40 * (N : ℝ) ^ (-(497 / 750 : ℝ)) by ring]
  · have hinvN : (N : ℝ) ^ (-(1 : ℝ)) ≤ L_0 :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)
    have h3N : 3 / (2 * (N : ℝ)) ≤ (3 / 2) * L_0 := by
      rw [show 3 / (2 * (N : ℝ)) = (3 / 2) * (N : ℝ) ^ (-(1 : ℝ)) by
        rw [Real.rpow_neg_one]; ring]
      exact mul_le_mul_of_nonneg_left hinvN (by norm_num)
    have hΔL : Δ₀ ≤ 10 * C_B * L_0 :=
      hΔ₀_le_249.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)) (by positivity))
    have hpi : Real.pi⁻¹ * (Δ₀ + 2 * L_0) ≤ Real.pi⁻¹ * (10 * C_B + 2) * L_0 := by
      have : Δ₀ + 2 * L_0 ≤ (10 * C_B + 2) * L_0 := by linarith only [hΔL]
      calc Real.pi⁻¹ * (Δ₀ + 2 * L_0) ≤ Real.pi⁻¹ * ((10 * C_B + 2) * L_0) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = Real.pi⁻¹ * (10 * C_B + 2) * L_0 := by ring
    have := h5 N h5'
    linarith only [h3N, hpi, this, show (3 / 2 + Real.pi⁻¹ * (10 * C_B + 2)) * L_0 =
      (3 / 2) * L_0 + Real.pi⁻¹ * (10 * C_B + 2) * L_0 by ring]
  · have := (div_le_iff₀ hL0_pos).mp (hsum_div.trans (h6 N h6'))
    linarith only [this]
  · have h1r : Δ₀ / L_0 ≤ 10 * C_B * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by
      calc Δ₀ / L_0 ≤ 10 * C_B * (N : ℝ) ^ (-(249 / 250 : ℝ)) / L_0 :=
            div_le_div_of_nonneg_right hΔ₀_le_249 hL0_pos.le
        _ = 10 * C_B * ((N : ℝ) ^ (-(249 / 250 : ℝ)) / (N : ℝ) ^ (-(24 / 25 : ℝ))) := by
            dsimp only [L_0]; ring
        _ = 10 * C_B * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by
            rw [← Real.rpow_sub hN_pos]; congr 2; norm_num
    have h2r : Δ₀ ≤ 10 * C_B * (N : ℝ) ^ (-(9 / 250 : ℝ)) :=
      hΔ₀_le_249.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN1R (by norm_num)) (by positivity))
    have ha : Δ₀ * (1 / (12 * L_0)) ≤ (10 * C_B * (1 / 12)) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by
      calc Δ₀ * (1 / (12 * L_0)) = (1 / 12) * (Δ₀ / L_0) := by ring
        _ ≤ (1 / 12) * (10 * C_B * (N : ℝ) ^ (-(9 / 250 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1r (by norm_num)
        _ = (10 * C_B * (1 / 12)) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by ring
    have hb : Δ₀ * (1 / (κ' * Real.pi / 4)) ≤
        (10 * C_B * (1 / (κ' * Real.pi / 4))) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by
      calc Δ₀ * (1 / (κ' * Real.pi / 4))
          ≤ (10 * C_B * (N : ℝ) ^ (-(9 / 250 : ℝ))) * (1 / (κ' * Real.pi / 4)) :=
            mul_le_mul_of_nonneg_right h2r (by positivity)
        _ = (10 * C_B * (1 / (κ' * Real.pi / 4))) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by ring
    have := h7 N h7'
    calc Δ₀ * (1 / (12 * L_0) + 1 / (κ' * Real.pi / 4))
        = Δ₀ * (1 / (12 * L_0)) + Δ₀ * (1 / (κ' * Real.pi / 4)) := by ring
      _ ≤ (10 * C_B * (1 / 12)) * (N : ℝ) ^ (-(9 / 250 : ℝ)) +
            (10 * C_B * (1 / (κ' * Real.pi / 4))) * (N : ℝ) ^ (-(9 / 250 : ℝ)) :=
          add_le_add ha hb
      _ = 10 * C_B * (1 / 12 + 1 / (κ' * Real.pi / 4)) * (N : ℝ) ^ (-(9 / 250 : ℝ)) := by ring
      _ ≤ 1 := this
  · have hlog := one_add_max_log_four_div_rpow_le hN1
    have hmul := mul_le_mul hsum_div hlog (by positivity) (by positivity)
    have hcomb : ((10 * C_B + C_w) * (N : ℝ) ^ (-(9 / 250 : ℝ))) *
        (100 * (N : ℝ) ^ (1 / 100 : ℝ)) =
        100 * (10 * C_B + C_w) * (N : ℝ) ^ (-(13 / 500 : ℝ)) := by
      calc _ = 100 * (10 * C_B + C_w) *
              ((N : ℝ) ^ (-(9 / 250 : ℝ)) * (N : ℝ) ^ (1 / 100 : ℝ)) := by ring
        _ = 100 * (10 * C_B + C_w) * (N : ℝ) ^ (-(13 / 500 : ℝ)) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    calc tricomiErrBulk κ' * ((Δ₀ + w) / L_0) * (1 + max 0 (Real.log (4 / L_0)))
        = tricomiErrBulk κ' * (((Δ₀ + w) / L_0) * (1 + max 0 (Real.log (4 / L_0)))) := by ring
      _ ≤ tricomiErrBulk κ' * (100 * (10 * C_B + C_w) * (N : ℝ) ^ (-(13 / 500 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hcomb ▸ hmul) hEB_nn
      _ = (100 * tricomiErrBulk κ' * (10 * C_B + C_w)) * (N : ℝ) ^ (-(13 / 500 : ℝ)) := by ring
      _ ≤ 16 := h8 N h8'
  · have hND : (N : ℝ) * Δ₀ = 10 * C_B * (N : ℝ) ^ (4 * τ) := by
      rw [hΔ₀_eq]
      calc (N : ℝ) * (10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ))
          = 10 * C_B * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
            rw [Real.rpow_one]; ring
        _ = 10 * C_B * (N : ℝ) ^ (4 * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    have htau_le : (N : ℝ) ^ (4 * τ) ≤ (N : ℝ) ^ (1 / 250 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hτ_le])
    have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 250 : ℝ) := Real.one_le_rpow hN1R (by norm_num)
    have hnum : 120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ₀ + 4 ≤
        (124 + 10 * C_B) * (N : ℝ) ^ (1 / 250 : ℝ) := by
      rw [hND]
      linarith only [mul_le_mul_of_nonneg_left htau_le (by positivity : (0 : ℝ) ≤ 120 + 10 * C_B),
        mul_le_mul_of_nonneg_left hone_le (by norm_num : (0 : ℝ) ≤ 4),
        show 120 * (N : ℝ) ^ (4 * τ) + 10 * C_B * (N : ℝ) ^ (4 * τ) =
          (120 + 10 * C_B) * (N : ℝ) ^ (4 * τ) by ring]
    have hden : (N : ℝ) * L_0 ^ (1 / 4 : ℝ) = (N : ℝ) ^ (19 / 25 : ℝ) := by
      dsimp only [L_0]
      rw [← Real.rpow_mul hN_pos.le, show (N : ℝ) * (N : ℝ) ^ (-(24 / 25 : ℝ) * (1 / 4 : ℝ)) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(24 / 25 : ℝ) * (1 / 4 : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hN_pos]
      congr 1; norm_num
    have hrat : (120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ₀ + 4) /
        ((N : ℝ) * L_0 ^ (1 / 4 : ℝ)) ≤
        (124 + 10 * C_B) * (N : ℝ) ^ (-(189 / 250 : ℝ)) := by
      rw [hden]
      calc _ ≤ (124 + 10 * C_B) * (N : ℝ) ^ (1 / 250 : ℝ) / (N : ℝ) ^ (19 / 25 : ℝ) :=
            div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hN_pos.le _)
        _ = (124 + 10 * C_B) * ((N : ℝ) ^ (1 / 250 : ℝ) / (N : ℝ) ^ (19 / 25 : ℝ)) := by ring
        _ = (124 + 10 * C_B) * (N : ℝ) ^ (-(189 / 250 : ℝ)) := by
            rw [← Real.rpow_sub hN_pos]; congr 2; norm_num
    calc tricomiErrEdge κ' * ((120 * (N : ℝ) ^ (4 * τ) + (N : ℝ) * Δ₀ + 4) /
            ((N : ℝ) * L_0 ^ (1 / 4 : ℝ)))
        ≤ tricomiErrEdge κ' * ((124 + 10 * C_B) * (N : ℝ) ^ (-(189 / 250 : ℝ))) :=
          mul_le_mul_of_nonneg_left hrat hEE_nn
      _ = tricomiErrEdge κ' * (124 + 10 * C_B) * (N : ℝ) ^ (-(189 / 250 : ℝ)) := by ring
      _ ≤ 16 := h9 N h9'

/-- **Master parameter-tuned zero-constant barrier theorem**:
instantiates `tricomi_zero_const_barrier_dominance` at `Δ₀ = 10 * bulkRigidityScale N κ' τ` and
`L_0 = N ^ (-24/25)` with `Icc s_L s_R`-indicator profiles `(φ, φ', b, b')`, giving global
measurability, `C¹` derivatives on `Ioo s_L s_R`, continuity on each rigidity box interval,
uniform/interior decay bounds `O(N^(-1/25))`, and two-sided wall-augmented discrete operator
domination on `rigidBlockDomain`. -/
theorem tricomi_tuned_barrier_of_extRigid {κ' τ : ℝ}
    (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 1000) :
    ∃ (N₀ : ℕ) (C_phi0 C_phi1 C_bar : ℝ),
      0 < C_phi0 ∧ 0 < C_phi1 ∧ 0 < C_bar ∧
      ∀ (N a K : ℕ) (ha : 1 ≤ a) (hN : a + K < N),
        N₀ ≤ N →
        κ' * (N : ℝ) ≤ (a + 1 : ℝ) →
        ((a + K : ℕ) : ℝ) ≤ (1 - κ') * (N : ℝ) →
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) →
        (K : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) →
        ∀ {y y' : BlockExt N a K → ℝ},
          y ∈ extRigidEvent N a K τ → y' ∈ extRigidEvent N a K τ →
          ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
            let Δ₀ := 10 * bulkRigidityScale N κ' τ
            let L_0 := (N : ℝ) ^ (-(24 / 25 : ℝ))
            let y_s := extInterp y y' s
            let y_L := y_s (blockLeftIdx ha hN)
            let y_R := y_s (blockRightIdx hN)
            let s_L := y_L - L_0
            let s_R := y_R + L_0
            let w_L := y_L - 2 * L_0
            let w_R := y_R + 2 * L_0
            let yL' := y_L - 4 * L_0
            let yR' := y_R + 4 * L_0
            let S_far := Finset.univ.filter fun r : BlockExt N a K ↦
              y_s r ≤ y_L - 3 * L_0 ∨ y_R + 3 * L_0 ≤ y_s r
            let M_far := tricomiFarEnv N κ' τ Δ₀
            let c_b := tricomiBarrierCoeff 256 κ' * M_far * L_0 ^ (1 / 4 : ℝ)
            let φ := (Icc s_L s_R).indicator (farPhi w_L w_R S_far y y' y_s)
            let φ' := (Icc s_L s_R).indicator (farPhiDeriv w_L w_R S_far y y' y_s)
            let φ'' := farPhiDeriv2 w_L w_R S_far y y' y_s
            let b := (Icc s_L s_R).indicator (barrierFn c_b yL' yR')
            let b' := (Icc s_L s_R).indicator (barrierDeriv c_b yL' yR')
            let b'' := barrierDeriv2 c_b yL' yR'
            0 < Δ₀ ∧ 0 < M_far ∧
            (∀ k : Fin K,
              Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
                  (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀) ⊆ Ioo s_L s_R) ∧
            Measurable φ ∧ Measurable φ' ∧ Measurable b ∧ Measurable b' ∧
            (∀ t ∈ Ioo s_L s_R,
              HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧
              HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t) ∧
            (∀ k : Fin K,
              ContinuousOn φ (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
                (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)) ∧
              ContinuousOn φ' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
                (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)) ∧
              ContinuousOn b (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
                (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀)) ∧
              ContinuousOn b' (Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
                (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀))) ∧
            (∀ t ∈ Ioo s_L s_R, |φ t| ≤ C_phi0 * Δ₀ ∧ 0 ≤ b t ∧ Δ₀ * |b' t| ≤ b t) ∧
            (∀ t ∈ Ioo s_L s_R,
              min (t - y_L) (y_R - t) ≥ (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) →
              |φ' t| ≤ C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)) ∧
              (N : ℝ) * b t ≤ C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ))) ∧
            (∀ u ∈ rigidBlockDomain ha hN Δ₀ y_s, ∀ k : Fin K,
              |(∑ r : BlockExt N a K, (y' r - y r) / (u k - y_s r) ^ 2) -
                  blockDiscreteOp y_s φ φ' φ'' u k| ≤
                blockDiscreteOp y_s b b' b'' u k +
                  ((1 / Δ₀ ^ 2) * wallPhiDeriv2
                      ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b (u k) +
                    (1 / Δ₀) * wallPhiDeriv
                      ((u k - classicalIncLoc N (blockIdx (le_of_lt hN) k)) / Δ₀) * b' (u k))) := by
  have _ := hτ_pos
  have hκ'_pos : 0 < κ' := hκ'.1
  set C_B := 40 * (κ' / 2) ^ (-(1 / 3 : ℝ))
  have hCB_pos : 0 < C_B := by dsimp only [C_B]; positivity
  set C_env := 12 / Real.pi + (480 / (Real.pi * (κ' * Real.pi / 16) ^ 2)) / (10 * C_B)
  have hCenv_pos : 0 < C_env := by dsimp only [C_env]; positivity
  have hρ0_pos : 0 < tricomiRhoLow κ' := by
    rw [tricomiRhoLow_def]
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hK0_pos : 0 < tricomiDivK0 κ' := by rw [tricomiDivK0_def]; positivity
  have hK1_pos : 0 < tricomiDivK1 κ' 2 := by
    rw [tricomiDivK1_def, rhoB1_def]
    have : 0 < tricomiRhoLow κ' := hρ0_pos
    positivity
  have hCb_pos : 0 < tricomiBarrierCoeff 256 κ' := tricomiBarrierCoeff_pos 256 κ'
  set C_phi0 := tricomiDivK0 κ' * C_env
  set C_phi1 := 40 * tricomiDivK1 κ' 2 * C_env * C_B
  set C_bar := 40 * (tricomiBarrierCoeff 256 κ' / tricomiRhoLow κ') * C_env * C_B
  obtain ⟨N₀, hN₀1, hthr⟩ := exists_tuned_thresholds hκ' hτ_le
  refine ⟨N₀, C_phi0, C_phi1, C_bar, by positivity, by positivity, by positivity, ?_⟩
  intro N a K ha hN hN_ge ha_lo ha_hi _hK_lo _hK_hi y y' hy hy' s hs
    Δ₀ L_0 y_s y_L y_R s_L s_R w_L w_R yL' yR' S_far M_far c_b φ φ' φ'' b b' b''
  have hN1 : 1 ≤ N := hN₀1.trans hN_ge
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1R
  have hT := hthr N hN_ge
  have hN_bulk : 16 ≤ κ' * (N : ℝ) := hT.1
  have hNL0 : 4 ≤ (N : ℝ) * L_0 := hT.2.1
  have hL0_cap : 2 * L_0 ≤ κ' * Real.pi / 8 := hT.2.2.1
  have hnear_sep : L_0 ≤ κ' * Real.pi / 32 := hT.2.2.2.1
  have hedge_sep : Δ₀ + 40 * (N : ℝ) ^ (-(2 / 3 : ℝ) + 4 * τ) ≤ κ' * Real.pi / 32 :=
    hT.2.2.2.2.1
  have hcdf_err : 3 / (2 * (N : ℝ)) + Real.pi⁻¹ * (Δ₀ + 2 * L_0) ≤ 3 * κ' / 8 :=
    hT.2.2.2.2.2.1
  have hRL : Δ₀ + (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) ≤ L_0 / 16 :=
    hT.2.2.2.2.2.2.1
  have hwall_ratio : Δ₀ * (1 / (12 * L_0) + 1 / (κ' * Real.pi / 4)) ≤ 1 :=
    hT.2.2.2.2.2.2.2.1
  have hbulk_scale := hT.2.2.2.2.2.2.2.2.1
  have hedge_scale := hT.2.2.2.2.2.2.2.2.2
  have hL0_pos : 0 < L_0 := Real.rpow_pos_of_pos hN_pos _
  have hB_pos : 0 < bulkRigidityScale N κ' τ := by
    rw [bulkRigidityScale_def]; positivity
  have hΔ0_pos : 0 < Δ₀ := by dsimp only [Δ₀]; positivity
  have hΔ0_eq : Δ₀ = 10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ) := by
    dsimp only [Δ₀, C_B]; rw [bulkRigidityScale_def]; ring
  have hMfar_eq : M_far = C_env * Δ₀ := by
    dsimp only [M_far, C_env]
    rw [tricomiFarEnv_def, hΔ0_eq]
    field_simp [hCB_pos.ne']
  have hMfar_pos : 0 < M_far := by rw [hMfar_eq]; positivity
  have hys_rig : y_s ∈ extRigidEvent N a K τ := extInterp_mem_extRigidEvent hy hy' hs
  have hys_weyl : y_s ∈ extWeylChamber N a K := (extRigidEvent_def N a K τ ▸ hys_rig).1
  have hy_all := (extRigidEvent_def N a K τ ▸ hy).2
  have hy'_all := (extRigidEvent_def N a K τ ▸ hy').2
  have hys_all_raw := (extRigidEvent_def N a K τ ▸ hys_rig).2
  have hbd_ys := extRigid_boundary_tol ha hN hκ'_pos (by linarith only [hN_bulk])
    ha_lo ha_hi hys_rig
  have hΔ0_le_L0 : Δ₀ ≤ L_0 / 16 := by
    have hw_nn : 0 ≤ (2 * Real.pi / Real.sqrt (κ' * Real.pi / 2)) / (N : ℝ) := by positivity
    linarith only [hRL, hw_nn]
  -- Semicircle CDF margins on `w_L = y_L - 2 * L_0` and `w_R = y_R + 2 * L_0`.
  have hwL_cdf : 5 * κ' / 8 ≤ cdf (semicircleReal 0 1) w_L := by
    set γL := classicalIncLoc N (blockLeftIdx ha hN).1
    have hγL_cdf : κ' - 3 / (2 * (N : ℝ)) ≤ cdf (semicircleReal 0 1) γL := by
      rw [cdf_classicalIncLoc_eq]
      have hval : (blockLeftIdx ha hN).1.val = a - 1 := by rw [blockLeftIdx_def]
      rw [hval, Nat.cast_sub ha, Nat.cast_one]
      have hnum : κ' * (N : ℝ) - 3 / 2 ≤ ((a : ℝ) - 1 + 1 / 2) := by linarith only [ha_lo]
      calc κ' - 3 / (2 * (N : ℝ)) = (κ' * (N : ℝ) - 3 / 2) / (N : ℝ) := by
            field_simp [hN_pos.ne']
        _ ≤ ((a : ℝ) - 1 + 1 / 2) / (N : ℝ) := div_le_div_of_nonneg_right hnum hN_pos.le
    by_cases hle : w_L ≤ γL
    · have hsub := cdf_semicircle_sub_le hle
      have hgap : γL - w_L ≤ Δ₀ + 2 * L_0 := by
        have hlo := (abs_le.mp hbd_ys.1).1
        dsimp only [w_L, y_L, γL, Δ₀] at hlo ⊢
        linarith only [hlo, hB_pos]
      have hmul : Real.pi⁻¹ * (γL - w_L) ≤ Real.pi⁻¹ * (Δ₀ + 2 * L_0) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      linarith only [hγL_cdf, hsub, hmul, hcdf_err]
    · push Not at hle
      have hmono := (cdf (semicircleReal 0 1)).mono hle.le
      have hnn : 0 ≤ Real.pi⁻¹ * (Δ₀ + 2 * L_0) := by positivity
      linarith only [hγL_cdf, hmono, hcdf_err, hnn]
  have hwR_cdf : cdf (semicircleReal 0 1) w_R ≤ 1 - 5 * κ' / 8 := by
    set γR := classicalIncLoc N (blockRightIdx hN).1
    have hγR_cdf : cdf (semicircleReal 0 1) γR ≤ 1 - κ' + 1 / (2 * (N : ℝ)) := by
      rw [cdf_classicalIncLoc_eq]
      have hval : (blockRightIdx hN).1.val = a + K := by rw [blockRightIdx_def]
      rw [hval]
      have hnum : ((a + K : ℕ) : ℝ) + 1 / 2 ≤ (1 - κ') * (N : ℝ) + 1 / 2 := by
        linarith only [ha_hi]
      calc (((a + K : ℕ) : ℝ) + 1 / 2) / (N : ℝ)
          ≤ ((1 - κ') * (N : ℝ) + 1 / 2) / (N : ℝ) := div_le_div_of_nonneg_right hnum hN_pos.le
        _ = 1 - κ' + 1 / (2 * (N : ℝ)) := by field_simp [hN_pos.ne']
    by_cases hle : γR ≤ w_R
    · have hsub := cdf_semicircle_sub_le hle
      have hgap : w_R - γR ≤ Δ₀ + 2 * L_0 := by
        have hhi := (abs_le.mp hbd_ys.2).2
        dsimp only [w_R, y_R, γR, Δ₀] at hhi ⊢
        linarith only [hhi, hB_pos]
      have hmul : Real.pi⁻¹ * (w_R - γR) ≤ Real.pi⁻¹ * (Δ₀ + 2 * L_0) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
      have hinvN : 1 / (2 * (N : ℝ)) ≤ 3 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hγR_cdf, hsub, hmul, hcdf_err, hinvN]
    · push Not at hle
      have hmono := (cdf (semicircleReal 0 1)).mono hle.le
      have hnn : 0 ≤ Real.pi⁻¹ * (Δ₀ + 2 * L_0) := by positivity
      have hinvN : 1 / (2 * (N : ℝ)) ≤ 3 / (2 * (N : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hγR_cdf, hmono, hcdf_err, hnn, hinvN]
  -- Rigidity hypotheses for `tricomi_zero_const_barrier_dominance`.
  have hdiff_all : ∀ r : BlockExt N a K, |y' r - y r| ≤ 2 * rigidityTol N τ r.1 := fun r ↦ by
    have htri : |y' r - y r| ≤ |y' r - classicalIncLoc N r.1| + |y r - classicalIncLoc N r.1| := by
      calc |y' r - y r| = |(y' r - classicalIncLoc N r.1) - (y r - classicalIncLoc N r.1)| := by
            ring_nf
        _ ≤ _ := abs_sub _ _
    linarith only [htri, hy_all r, hy'_all r]
  have hdiff_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y' r - y r| ≤ 2 * Δ₀ := fun r h1 h2 ↦ by
    have htol := rigidityTol_le_bulkRigidityScale_of_le (τ := τ) hN1 hκ'_pos h1 h2
    have h10 : bulkRigidityScale N κ' τ ≤ Δ₀ := by dsimp only [Δ₀]; linarith only [hB_pos]
    linarith only [hdiff_all r, htol, h10]
  have hys_bulk : ∀ r : BlockExt N a K, (κ' / 2) * (N : ℝ) ≤ (r.1.val + 1 : ℝ) →
      (r.1.val : ℝ) ≤ (1 - κ' / 2) * (N : ℝ) → |y_s r - classicalIncLoc N r.1| ≤ Δ₀ :=
    fun r h1 h2 ↦ (hys_all_raw r).trans
      ((rigidityTol_le_bulkRigidityScale_of_le hN1 hκ'_pos h1 h2).trans
        (by dsimp only [Δ₀]; linarith only [hB_pos]))
  have hys_all : ∀ r : BlockExt N a K,
      |y_s r - classicalIncLoc N r.1| ≤ Δ₀ + rigidityTol N τ r.1 := fun r ↦
    (hys_all_raw r).trans (by linarith only [hΔ0_pos])
  -- Invoke `tricomi_zero_const_barrier_dominance`.
  have hdom := tricomi_zero_const_barrier_dominance
    (c₀ := 256) (ε_bulk := 16) (ε_edge := 16) (q := 5 * κ' / 8)
    (α_s := 1) (α_w := 2) (α_f := 3) (α_b := 4)
    ha hN hκ' hΔ0_pos hΔ0_pos le_rfl hN_bulk hL0_pos hNL0
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [hL0_cap, hL0_pos, hκ'_pos, Real.pi_pos, mul_pos hκ'_pos Real.pi_pos])
    y y' y_s hys_weyl hwL_cdf hwR_cdf hedge_sep (by linarith only [hnear_sep])
    hdiff_bulk hdiff_all hys_bulk hys_all hRL
    (by have : (4 : ℝ) * (4 - 1) * L_0 = 12 * L_0 := by ring
        rwa [this]) hbulk_scale hedge_scale
  dsimp only at hdom
  simp only [one_mul] at hdom
  set φ₀ := farPhi w_L w_R S_far y y' y_s
  set φ₀' := farPhiDeriv w_L w_R S_far y y' y_s
  set b₀ := barrierFn c_b yL' yR'
  set b₀' := barrierDeriv c_b yL' yR'
  have hderiv := hdom.1
  have hφ_bds := hdom.2.1
  have hb_bds := hdom.2.2.1
  have hop_dom := hdom.2.2.2
  -- Rigidity intervals lie inside `Ioo s_L s_R`.
  have hbox_sub : ∀ k : Fin K,
      Icc (classicalIncLoc N (blockIdx (le_of_lt hN) k) - Δ₀)
          (classicalIncLoc N (blockIdx (le_of_lt hN) k) + Δ₀) ⊆ Ioo s_L s_R := by
    intro k t ht
    have hmonoL : classicalIncLoc N (blockLeftIdx ha hN).1 ≤
        classicalIncLoc N (blockIdx (le_of_lt hN) k) :=
      (strictMono_classicalIncLoc N).monotone (by
        rw [Fin.le_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega)
    have hmonoR : classicalIncLoc N (blockIdx (le_of_lt hN) k) ≤
        classicalIncLoc N (blockRightIdx hN).1 :=
      (strictMono_classicalIncLoc N).monotone (by
        rw [Fin.le_def, blockIdx_def, blockRightIdx_def]; dsimp; omega)
    have hL_hi := (abs_le.mp hbd_ys.1).2
    have hR_lo := (abs_le.mp hbd_ys.2).1
    refine ⟨?_, ?_⟩
    · dsimp only [s_L, y_L, Δ₀] at hL_hi hΔ0_le_L0 ⊢
      linarith only [ht.1, hmonoL, hL_hi, hΔ0_le_L0, hB_pos, hL0_pos]
    · dsimp only [s_R, y_R, Δ₀] at hR_lo hΔ0_le_L0 ⊢
      linarith only [ht.2, hmonoR, hR_lo, hΔ0_le_L0, hB_pos, hL0_pos]
  -- Continuity of underlying `φ₀, φ₀', b₀, b₀'` on `Icc s_L s_R` (for measurability).
  have hcont_φ₀ : ContinuousOn φ₀ (Icc s_L s_R) := fun t ht ↦
    ((hderiv t ht).1.1.continuousAt).continuousWithinAt
  have hcont_φ₀' : ContinuousOn φ₀' (Icc s_L s_R) := fun t ht ↦
    ((hderiv t ht).1.2.1.continuousAt).continuousWithinAt
  have hcont_b₀ : ContinuousOn b₀ (Icc s_L s_R) := fun t ht ↦
    ((hderiv t ht).2.1.continuousAt).continuousWithinAt
  have hcont_b₀' : ContinuousOn b₀' (Icc s_L s_R) := fun t ht ↦
    ((hderiv t ht).2.2.1.continuousAt).continuousWithinAt
  -- Derivatives of the indicator-wrapped profiles on `Ioo s_L s_R`.
  have hderiv_ind : ∀ t ∈ Ioo s_L s_R,
      HasDerivAt φ (φ' t) t ∧ HasDerivAt φ' (φ'' t) t ∧
      HasDerivAt b (b' t) t ∧ HasDerivAt b' (b'' t) t := by
    intro t ht
    have ht_cc : t ∈ Icc s_L s_R := ⟨ht.1.le, ht.2.le⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show φ' t = φ₀' t from Set.indicator_of_mem ht_cc φ₀']
      exact hasDerivAt_indicator_Icc_of_mem_Ioo ht (hderiv t ht_cc).1.1
    · exact hasDerivAt_indicator_Icc_of_mem_Ioo ht (hderiv t ht_cc).1.2.1
    · rw [show b' t = b₀' t from Set.indicator_of_mem ht_cc b₀']
      exact hasDerivAt_indicator_Icc_of_mem_Ioo ht (hderiv t ht_cc).2.1
    · exact hasDerivAt_indicator_Icc_of_mem_Ioo ht (hderiv t ht_cc).2.2.1
  refine ⟨hΔ0_pos, hMfar_pos, hbox_sub,
    measurable_indicator_Icc_of_continuousOn hcont_φ₀,
    measurable_indicator_Icc_of_continuousOn hcont_φ₀',
    measurable_indicator_Icc_of_continuousOn hcont_b₀,
    measurable_indicator_Icc_of_continuousOn hcont_b₀',
    hderiv_ind, ?_, ?_, ?_, ?_⟩
  · -- Continuity on each rigidity interval `⊆ Ioo s_L s_R`.
    intro k
    refine ⟨fun t ht ↦ ((hderiv_ind t (hbox_sub k ht)).1.continuousAt).continuousWithinAt,
      fun t ht ↦ ((hderiv_ind t (hbox_sub k ht)).2.1.continuousAt).continuousWithinAt,
      fun t ht ↦ ((hderiv_ind t (hbox_sub k ht)).2.2.1.continuousAt).continuousWithinAt,
      fun t ht ↦ ((hderiv_ind t (hbox_sub k ht)).2.2.2.continuousAt).continuousWithinAt⟩
  · -- Uniform pointwise bounds on `Ioo s_L s_R`.
    intro t ht
    have ht_cc : t ∈ Icc s_L s_R := ⟨ht.1.le, ht.2.le⟩
    dsimp only [φ, b, b']
    rw [Set.indicator_of_mem ht_cc, Set.indicator_of_mem ht_cc, Set.indicator_of_mem ht_cc]
    refine ⟨?_, (hb_bds t ht_cc).1, (hb_bds t ht_cc).2.1⟩
    calc |φ₀ t| ≤ tricomiDivK0 κ' * M_far := (hφ_bds t ht_cc).1
      _ = C_phi0 * Δ₀ := by rw [hMfar_eq]; dsimp only [C_phi0]; ring
  · -- Sharp interior decay bounds `O(N^(-1/25))`.
    intro t ht hsep
    have ht_cc : t ∈ Icc s_L s_R := ⟨ht.1.le, ht.2.le⟩
    dsimp only [φ', b]
    rw [Set.indicator_of_mem ht_cc, Set.indicator_of_mem ht_cc]
    have hd_pos : 0 < (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    constructor
    · have hw_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ min (t - w_L) (w_R - t) :=
        hsep.trans (min_le_min (by dsimp only [w_L]; linarith only [hL0_pos])
          (by dsimp only [w_R]; linarith only [hL0_pos]))
      have hpow_le : (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) ≤ (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hτ_le])
      calc |φ₀' t| ≤ tricomiDivK1 κ' 2 * M_far / min (t - w_L) (w_R - t) := (hφ_bds t ht_cc).2
        _ ≤ tricomiDivK1 κ' 2 * M_far / ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hd_pos hw_ge
        _ = C_phi1 * ((N : ℝ) ^ (-(1 : ℝ) + 4 * τ) / (N : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [hMfar_eq, hΔ0_eq]; dsimp only [C_phi1]; ring
        _ = C_phi1 * (N : ℝ) ^ (-(1 / 4 : ℝ) + 4 * τ) := by
            rw [← Real.rpow_sub hN_pos]; congr 2; ring
        _ ≤ C_phi1 * (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    · have htL_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ t - yL' :=
        (hsep.trans (min_le_left _ _)).trans (by dsimp only [yL']; linarith only [hL0_pos])
      have htR_ge : (1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) ≤ yR' - t :=
        (hsep.trans (min_le_right _ _)).trans (by dsimp only [yR']; linarith only [hL0_pos])
      have h4_14 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        have h1 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h1, h2]
      have hinv4 : ((1 / 4 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ))) ^ (-(1 / 4 : ℝ)) ≤
          2 * (N : ℝ) ^ (3 / 16 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hN_pos.le _),
          ← Real.rpow_mul hN_pos.le]
        have hq : (1 / 4 : ℝ) ^ (-(1 / 4 : ℝ)) = (4 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv]
        rw [hq, show (-(3 / 4 : ℝ)) * (-(1 / 4 : ℝ)) = (3 / 16 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_right h4_14 (Real.rpow_nonneg hN_pos.le _)
      have hsum_le : (t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)) ≤
          4 * (N : ℝ) ^ (3 / 16 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos hd_pos htL_ge (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
        have h2 := Real.rpow_le_rpow_of_nonpos hd_pos htR_ge (by norm_num : (-(1 / 4 : ℝ)) ≤ 0)
        linarith only [h1, h2, hinv4]
      have hcb_nn : 0 ≤ c_b := by dsimp only [c_b]; positivity
      have hNM : (N : ℝ) * M_far = 10 * C_env * C_B * (N : ℝ) ^ (4 * τ) := by
        rw [hMfar_eq, hΔ0_eq]
        calc (N : ℝ) * (C_env * (10 * C_B * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)))
            = 10 * C_env * C_B * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + 4 * τ)) := by
              rw [Real.rpow_one]; ring
          _ = 10 * C_env * C_B * (N : ℝ) ^ (4 * τ) := by
              rw [← Real.rpow_add hN_pos]; congr 2; ring
      have hL14 : L_0 ^ (1 / 4 : ℝ) = (N : ℝ) ^ (-(6 / 25 : ℝ)) := by
        dsimp only [L_0]; rw [← Real.rpow_mul hN_pos.le]; congr 1; norm_num
      have hpow_le : (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(6 / 25 : ℝ)) * (N : ℝ) ^ (3 / 16 : ℝ) ≤
          (N : ℝ) ^ (-(1 / 25 : ℝ)) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hN1R (by linarith only [hτ_le])
      calc (N : ℝ) * b₀ t
          ≤ (N : ℝ) * ((1 / tricomiRhoLow κ') * c_b *
              ((t - yL') ^ (-(1 / 4 : ℝ)) + (yR' - t) ^ (-(1 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hb_bds t ht_cc).2.2 hN_pos.le
        _ ≤ (N : ℝ) * ((1 / tricomiRhoLow κ') * c_b * (4 * (N : ℝ) ^ (3 / 16 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hN_pos.le
        _ = 4 * (tricomiBarrierCoeff 256 κ' / tricomiRhoLow κ') * ((N : ℝ) * M_far) *
              L_0 ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 16 : ℝ) := by dsimp only [c_b]; ring
        _ = C_bar * ((N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(6 / 25 : ℝ)) * (N : ℝ) ^ (3 / 16 : ℝ)) := by
            rw [hNM, hL14]; dsimp only [C_bar]; ring
        _ ≤ C_bar * (N : ℝ) ^ (-(1 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
  · -- Wall-augmented two-sided discrete operator inequality (transfer indicator via `u j ∈ Icc`).
    intro u hu k
    have hch := (blockChamber_def K y_L y_R ▸
      (rigidBlockDomain_def ha hN Δ₀ y_s ▸ hu).1).2
    have hu_cc : ∀ j : Fin K, u j ∈ Icc s_L s_R := fun j ↦
      ⟨by dsimp only [s_L]; linarith only [(hch j).1, hL0_pos],
       by dsimp only [s_R]; linarith only [(hch j).2, hL0_pos]⟩
    have hφ_op : blockDiscreteOp y_s φ φ' φ'' u k = blockDiscreteOp y_s φ₀ φ₀' φ'' u k :=
      blockDiscreteOp_indicator_eq y_s φ₀ φ₀' φ'' u k hu_cc
    have hb_op : blockDiscreteOp y_s b b' b'' u k = blockDiscreteOp y_s b₀ b₀' b'' u k :=
      blockDiscreteOp_indicator_eq y_s b₀ b₀' b'' u k hu_cc
    rw [hφ_op, hb_op]
    dsimp only [b, b']
    rw [Set.indicator_of_mem (hu_cc k), Set.indicator_of_mem (hu_cc k)]
    exact (hop_dom u hu k).2

end ProbabilityTheory
