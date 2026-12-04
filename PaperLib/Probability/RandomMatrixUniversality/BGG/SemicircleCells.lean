/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BlockRigidity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.SemicircleHilbert
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semicircle Quantile Cells, Higher Derivatives, and Cell Comparison

Provides the quantile-cell partition `semicircleCell N m` (`0 ≤ m ≤ N`) of the standard
semicircle law `semicircleReal 0 1`, higher derivatives `stdSemicircleDensityDeriv2` and
`stdSemicircleDensityDeriv3` on `(-2, 2)` with uniform bulk bounds, global rigidity sum
`sum_rigidityTol_le`, convexity of `extRigidEvent`, and general cell comparison lemmas.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability Topology

namespace ProbabilityTheory

/-! ### 1. Semicircle quantile cells -/

/-- Quantile cell endpoint `q_m` (`0 ≤ m ≤ N`) of `semicircleReal 0 1`, with `q_0 = -2`,
`q_N = 2`, and `cdf (semicircleReal 0 1) q_m = m / N`. -/
def semicircleCell (N m : ℕ) : ℝ :=
  if m = 0 then -2
  else if N ≤ m then 2
  else semicircleQuantile ((m : ℝ) / (N : ℝ))

/-- Definitional expansion of `ProbabilityTheory.semicircleCell`. -/
theorem semicircleCell_def (N m : ℕ) :
    semicircleCell N m =
      if m = 0 then -2
      else if N ≤ m then 2
      else semicircleQuantile ((m : ℝ) / (N : ℝ)) := (rfl)

@[simp] theorem semicircleCell_zero (N : ℕ) : semicircleCell N 0 = -2 := by
  simp [semicircleCell_def]

@[simp] theorem semicircleCell_self {N : ℕ} (hN : 1 ≤ N) : semicircleCell N N = 2 := by
  rw [semicircleCell_def]
  have hne : N ≠ 0 := by omega
  simp only [hne, ↓reduceIte, le_rfl]

/-- Every `semicircleCell N m` lies in `[-2, 2]`. -/
theorem semicircleCell_mem_Icc (N m : ℕ) : semicircleCell N m ∈ Icc (-2 : ℝ) 2 := by
  rw [semicircleCell_def]
  split_ifs with h0 hN
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · have hm : 0 < m := Nat.pos_of_ne_zero h0
    have hlt : m < N := lt_of_not_ge hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans hm hlt)
    have hu : (m : ℝ) / (N : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hm) hN_pos, (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hlt)⟩
    have hq := semicircleQuantile_mem_Ioo hu
    exact ⟨hq.1.le, hq.2.le⟩

/-- Exact semicircle CDF at `semicircleCell N m` for `m ≤ N` and `1 ≤ N`. -/
theorem cdf_semicircleCell {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    cdf (semicircleReal 0 1) (semicircleCell N m) = (m : ℝ) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [semicircleCell_def]
  split_ifs with h0 hge
  · subst h0
    rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, Nat.cast_zero, zero_div]
  · have heq : m = N := le_antisymm hm hge
    subst heq
    rw [cdf_semicircleReal_zero_one_of_two_le le_rfl, div_self hN_pos.ne']
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero h0
    have hm_lt : m < N := lt_of_not_ge hge
    exact cdf_semicircleQuantile ⟨div_pos (Nat.cast_pos.mpr hm_pos) hN_pos,
      (div_lt_one hN_pos).mpr (Nat.cast_lt.mpr hm_lt)⟩

/-- Exact semicircle CDF at `classicalIncLoc N k` (`= (k + 1/2) / N`). -/
theorem cdf_classicalIncLoc_eq (N : ℕ) (k : Fin N) :
    cdf (semicircleReal 0 1) (classicalIncLoc N k) = ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  rw [classicalIncLoc_def, semicircleClassicalLocation_def]
  have hk_lt : k.val < N := k.isLt
  have hrew : (((N : ℝ) - (k.rev.val : ℝ)) - 1 / 2) / (N : ℝ) =
      ((k.val : ℝ) + 1 / 2) / (N : ℝ) := by
    simp only [Fin.val_rev]
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hrew]
  exact cdf_semicircleQuantile ⟨div_pos (by positivity) hN_pos,
    (div_lt_one hN_pos).mpr (by
      have hk1 : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk_lt
      linarith only [hk1])⟩

/-- Difference of semicircle CDF equals the integral of `stdSemicircleDensity`. -/
theorem cdf_semicircle_sub_eq_integral (x y : ℝ) :
    cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x =
      ∫ t in x..y, stdSemicircleDensity t := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cdf_semicircleReal_zero_one t)
    (continuous_stdSemicircleDensity.intervalIntegrable x y)).symm

/-- `semicircleCell N` is strictly increasing on `0..N`. -/
theorem semicircleCell_lt_of_lt {N m n : ℕ} (hN : 1 ≤ N) (hmn : m < n) (hn : n ≤ N) :
    semicircleCell N m < semicircleCell N n := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem_m := semicircleCell_mem_Icc N m
  have hmem_n := semicircleCell_mem_Icc N n
  by_contra hle
  push Not at hle
  have hcdf_le : cdf (semicircleReal 0 1) (semicircleCell N n) ≤
      cdf (semicircleReal 0 1) (semicircleCell N m) :=
    strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn hmem_n hmem_m hle
  rw [cdf_semicircleCell hN hn, cdf_semicircleCell hN (hmn.le.trans hn)] at hcdf_le
  have hlt : (m : ℝ) / (N : ℝ) < (n : ℝ) / (N : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hmn) hN_pos
  linarith only [hcdf_le, hlt]

/-- `semicircleCell N` is monotone on `0..N`. -/
theorem semicircleCell_le_of_le {N m n : ℕ} (hN : 1 ≤ N) (hmn : m ≤ n) (hn : n ≤ N) :
    semicircleCell N m ≤ semicircleCell N n := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact le_rfl
  · exact (semicircleCell_lt_of_lt hN hlt hn).le

/-- Reflection symmetry of `semicircleCell N`: `q_{N - m} = -q_m` for `m ≤ N`. -/
theorem semicircleCell_sub_eq_neg {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    semicircleCell N (N - m) = -semicircleCell N m := by
  have hmem1 := semicircleCell_mem_Icc N (N - m)
  have hmem2 := semicircleCell_mem_Icc N m
  refine strictMonoOn_cdf_semicircleReal_zero_one.injOn hmem1
    ⟨by linarith only [hmem2.2], by linarith only [hmem2.1]⟩ ?_
  rw [cdf_semicircleCell hN (Nat.sub_le N m), cdf_semicircleReal_zero_one_neg,
    cdf_semicircleCell hN hm]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Nat.cast_sub hm]
  field_simp [hN_pos.ne']

/-- Reflection symmetry of `classicalIncLoc N`: `γ_{k.rev} = -γ_k`. -/
theorem classicalIncLoc_rev_eq_neg (N : ℕ) (k : Fin N) :
    classicalIncLoc N k.rev = -classicalIncLoc N k := by
  have hmem1 := classicalIncLoc_mem_Ioo N k.rev
  have hmem2 := classicalIncLoc_mem_Ioo N k
  refine strictMonoOn_cdf_semicircleReal_zero_one.injOn ⟨hmem1.1.le, hmem1.2.le⟩
    ⟨by linarith only [hmem2.2], by linarith only [hmem2.1]⟩ ?_
  rw [cdf_classicalIncLoc_eq, cdf_semicircleReal_zero_one_neg, cdf_classicalIncLoc_eq]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos k)
  simp only [Fin.val_rev]
  rw [Nat.cast_sub (by omega : k.val + 1 ≤ N), Nat.cast_add, Nat.cast_one]
  field_simp [hN_pos.ne']
  ring

/-- Each quantile cell `[q_m, q_{m+1}]` carries exact semicircle mass `1 / N`. -/
theorem integral_stdSemicircleDensity_cell {N : ℕ} (m : Fin N) :
    ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), stdSemicircleDensity t =
      1 / (N : ℝ) := by
  have hN : 1 ≤ N := Fin.pos m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [← cdf_semicircle_sub_eq_integral, cdf_semicircleCell hN m.isLt,
    cdf_semicircleCell hN m.isLt.le, Nat.cast_succ]
  field_simp [hN_pos.ne']
  ring

/-- `semicircleCell N m.val < classicalIncLoc N m < semicircleCell N (m.val + 1)`. -/
theorem classicalIncLoc_mem_cell_Ioo {N : ℕ} (m : Fin N) :
    classicalIncLoc N m ∈ Ioo (semicircleCell N m.val) (semicircleCell N (m.val + 1)) := by
  have hN : 1 ≤ N := Fin.pos m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hm_mem := classicalIncLoc_mem_Ioo N m
  have hqm := semicircleCell_mem_Icc N m.val
  have hqm1 := semicircleCell_mem_Icc N (m.val + 1)
  constructor
  · by_contra hle; push Not at hle
    have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
      ⟨hm_mem.1.le, hm_mem.2.le⟩ hqm hle
    rw [cdf_classicalIncLoc_eq, cdf_semicircleCell hN m.isLt.le] at hc
    have hlt : (m.val : ℝ) / (N : ℝ) < ((m.val : ℝ) + 1 / 2) / (N : ℝ) :=
      div_lt_div_of_pos_right (by linarith only) hN_pos
    linarith only [hc, hlt]
  · by_contra hle; push Not at hle
    have hc := strictMonoOn_cdf_semicircleReal_zero_one.monotoneOn
      hqm1 ⟨hm_mem.1.le, hm_mem.2.le⟩ hle
    rw [cdf_classicalIncLoc_eq, cdf_semicircleCell hN m.isLt, Nat.cast_succ] at hc
    have hlt : ((m.val : ℝ) + 1 / 2) / (N : ℝ) < ((m.val : ℝ) + 1) / (N : ℝ) :=
      div_lt_div_of_pos_right (by linarith only) hN_pos
    linarith only [hc, hlt]

/-- Global CDF Lipschitz bound: `cdf y - cdf x ≤ π⁻¹ * (y - x)` for `x ≤ y`. -/
theorem cdf_semicircle_sub_le {x y : ℝ} (hxy : x ≤ y) :
    cdf (semicircleReal 0 1) y - cdf (semicircleReal 0 1) x ≤ Real.pi⁻¹ * (y - x) := by
  rw [cdf_semicircle_sub_eq_integral]
  calc ∫ t in x..y, stdSemicircleDensity t
      ≤ ∫ _t in x..y, Real.pi⁻¹ :=
        intervalIntegral.integral_mono_on hxy
          (continuous_stdSemicircleDensity.intervalIntegrable _ _)
          intervalIntegrable_const fun t _ ↦ stdSemicircleDensity_le_inv_pi t
    _ = Real.pi⁻¹ * (y - x) := by simp [mul_comm]

/-- Counting bound: the number of indices `m : Fin N` with `classicalIncLoc N m ∈ [a, b]` is
at most `1 + (b - a) * N / π`. -/
theorem card_classicalIncLoc_mem_Icc_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) :
    ((Finset.univ.filter fun m : Fin N ↦
        a ≤ classicalIncLoc N m ∧ classicalIncLoc N m ≤ b).card : ℝ) ≤
      1 + (b - a) * (N : ℝ) / Real.pi := by
  set S := Finset.univ.filter fun m : Fin N ↦
    a ≤ classicalIncLoc N m ∧ classicalIncLoc N m ≤ b
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_cases hS : S.Nonempty
  · set m₁ := S.min' hS
    set m₂ := S.max' hS
    have hm1_mem : m₁ ∈ S := Finset.min'_mem S hS
    have hm2_mem : m₂ ∈ S := Finset.max'_mem S hS
    have hle : m₁ ≤ m₂ := Finset.min'_le S m₂ hm2_mem
    have hsub : S ⊆ Finset.Icc m₁ m₂ := fun m hm ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S m hm, Finset.le_max' S m hm⟩
    have hcard : S.card ≤ m₂.val - m₁.val + 1 := by
      have h1 : S.card ≤ (Finset.Icc m₁ m₂).card := Finset.card_le_card hsub
      have h2 : (Finset.Icc m₁ m₂).card ≤ (Finset.Icc m₁.val m₂.val).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun m hm ↦ ?_)
          (fun x _ y _ hxy ↦ Fin.ext hxy)
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢
        exact ⟨hm.1, hm.2⟩
      rw [Nat.card_Icc] at h2
      omega
    have hsp := classicalIncLoc_sub_ge hN hle
    have h1 := (Finset.mem_filter.mp hm1_mem).2.1
    have h2 := (Finset.mem_filter.mp hm2_mem).2.2
    have hgap : Real.pi * ((m₂.val - m₁.val : ℕ) : ℝ) / (N : ℝ) ≤ b - a :=
      hsp.trans (by linarith only [h1, h2])
    have hdiff : ((m₂.val - m₁.val : ℕ) : ℝ) ≤ (b - a) * (N : ℝ) / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      have := mul_le_mul_of_nonneg_right hgap hN_pos.le
      rw [div_mul_cancel₀ _ hN_pos.ne'] at this
      linarith only [this]
    have hcardR : (S.card : ℝ) ≤ ((m₂.val - m₁.val : ℕ) : ℝ) + 1 := by
      exact_mod_cast hcard
    linarith only [hcardR, hdiff]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hnn : 0 ≤ (b - a) * (N : ℝ) / Real.pi :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hab) hN_pos.le) Real.pi_pos.le
    linarith only [hnn]

/-- Any subset of quantile-cell widths sums to at most `4`. -/
theorem sum_semicircleCell_width_le {N : ℕ} (hN : 1 ≤ N) (S : Finset (Fin N)) :
    ∑ m ∈ S, (semicircleCell N (m.val + 1) - semicircleCell N m.val) ≤ 4 := by
  have hnn : ∀ m : Fin N, 0 ≤ semicircleCell N (m.val + 1) - semicircleCell N m.val := fun m ↦
    sub_nonneg.mpr (semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt)
  have h1 : ∑ m ∈ S, (semicircleCell N (m.val + 1) - semicircleCell N m.val) ≤
      ∑ m : Fin N, (semicircleCell N (m.val + 1) - semicircleCell N m.val) :=
    Finset.sum_le_univ_sum_of_nonneg hnn
  have h2 : ∑ m : Fin N, (semicircleCell N (m.val + 1) - semicircleCell N m.val) =
      ∑ m ∈ Finset.range N, (semicircleCell N (m + 1) - semicircleCell N m) :=
    (Fin.sum_univ_eq_sum_range (fun m ↦ semicircleCell N (m + 1) - semicircleCell N m) N)
  rw [h2, Finset.sum_range_sub (semicircleCell N), semicircleCell_self hN,
    semicircleCell_zero] at h1
  linarith only [h1]

/-- Lower bound on `stdSemicircleDensity` away from `±2`: if `t ∈ [-2 + c, 2 - c]` (`0 ≤ c`),
then `√(2 * c) / (2 * π) ≤ stdSemicircleDensity t`. -/
theorem stdSemicircleDensity_ge_of_margin {c t : ℝ} (hc : 0 ≤ c)
    (ht : t ∈ Icc (-2 + c) (2 - c)) :
    Real.sqrt (2 * c) / (2 * Real.pi) ≤ stdSemicircleDensity t := by
  rw [stdSemicircleDensity_def, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  have habs : |t| ≤ 2 - c := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
  have h2m : c ≤ 2 - |t| := by linarith only [habs]
  have h2p : 2 ≤ 2 + |t| := by linarith only [abs_nonneg t]
  have hsq : 4 - t ^ 2 = (2 - |t|) * (2 + |t|) := by
    rw [show t ^ 2 = |t| ^ 2 from (sq_abs t).symm]; ring
  rw [hsq]
  nlinarith only [hc, h2m, h2p]

/-- Width bound for a quantile cell contained in `[-2 + c, 2 - c]` (`0 < c`). -/
theorem semicircleCell_width_le_of_margin {N : ℕ} (m : Fin N) {c : ℝ} (hc : 0 < c)
    (hL : -2 + c ≤ semicircleCell N m.val)
    (hR : semicircleCell N (m.val + 1) ≤ 2 - c) :
    semicircleCell N (m.val + 1) - semicircleCell N m.val ≤
      (2 * Real.pi / Real.sqrt (2 * c)) / (N : ℝ) := by
  have hN : 1 ≤ N := Fin.pos m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
  set ρ₀ := Real.sqrt (2 * c) / (2 * Real.pi)
  have hρ₀ : 0 < ρ₀ := div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity)
  have hint := integral_stdSemicircleDensity_cell m
  have hlow :
      ρ₀ * (semicircleCell N (m.val + 1) - semicircleCell N m.val) ≤ 1 / (N : ℝ) := by
    rw [← hint]
    calc ρ₀ * (semicircleCell N (m.val + 1) - semicircleCell N m.val)
        = ∫ _t in semicircleCell N m.val..semicircleCell N (m.val + 1), ρ₀ := by
          simp [mul_comm]
      _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            stdSemicircleDensity t :=
          intervalIntegral.integral_mono_on hle intervalIntegrable_const
            (continuous_stdSemicircleDensity.intervalIntegrable _ _) fun t ht ↦
              stdSemicircleDensity_ge_of_margin hc.le ⟨hL.trans ht.1, ht.2.trans hR⟩
  have hdiv := (le_div_iff₀' hρ₀).mpr hlow
  have heq : (1 / (N : ℝ)) / ρ₀ = (2 * Real.pi / Real.sqrt (2 * c)) / (N : ℝ) := by
    dsimp only [ρ₀]
    have hs : Real.sqrt (2 * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [Real.pi_pos.ne', hN_pos.ne', hs]
  rwa [heq] at hdiv

/-- Margin from the edges `±2` for quantile cells `semicircleCell N m`:
if `κ * N ≤ m ≤ (1 - κ) * N`, then `semicircleCell N m ∈ [-2 + κ * π, 2 - κ * π]`. -/
theorem semicircleCell_mem_Icc_of_bulk {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) {κ : ℝ}
    (hL : κ * (N : ℝ) ≤ (m : ℝ)) (hR : (m : ℝ) ≤ (1 - κ) * (N : ℝ)) :
    semicircleCell N m ∈ Icc (-2 + κ * Real.pi) (2 - κ * Real.pi) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmem := semicircleCell_mem_Icc N m
  constructor
  · have h1 := cdf_semicircle_sub_le hmem.1
    rw [cdf_semicircleReal_zero_one_of_le_neg_two le_rfl, sub_zero,
      cdf_semicircleCell hN hm] at h1
    have h2 : κ ≤ (m : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hL
    have h3 : κ * Real.pi ≤ semicircleCell N m - (-2) := by
      have := mul_le_mul_of_nonneg_left (h2.trans h1) Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
      linarith only [this]
    linarith only [h3]
  · have h1 := cdf_semicircle_sub_le hmem.2
    rw [cdf_semicircleReal_zero_one_of_two_le le_rfl, cdf_semicircleCell hN hm] at h1
    have h2 : κ ≤ 1 - (m : ℝ) / (N : ℝ) := by
      have hdiv : (m : ℝ) / (N : ℝ) ≤ 1 - κ := (div_le_iff₀ hN_pos).mpr hR
      linarith only [hdiv]
    have h3 : κ * Real.pi ≤ 2 - semicircleCell N m := by
      have := mul_le_mul_of_nonneg_left (h2.trans h1) Real.pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.pi_pos.ne', one_mul] at this
      linarith only [this]
    linarith only [h3]

/-! ### 2. Higher derivatives of `stdSemicircleDensity` -/

/-- Second derivative of `stdSemicircleDensity` on `(-2, 2)`. -/
def stdSemicircleDensityDeriv2 (x : ℝ) : ℝ :=
  -2 / (Real.pi * (4 - x ^ 2) * Real.sqrt (4 - x ^ 2))

/-- Definitional expansion of `ProbabilityTheory.stdSemicircleDensityDeriv2`. -/
theorem stdSemicircleDensityDeriv2_def (x : ℝ) :
    stdSemicircleDensityDeriv2 x =
      -2 / (Real.pi * (4 - x ^ 2) * Real.sqrt (4 - x ^ 2)) := (rfl)

/-- Third derivative of `stdSemicircleDensity` on `(-2, 2)`. -/
def stdSemicircleDensityDeriv3 (x : ℝ) : ℝ :=
  -6 * x / (Real.pi * (4 - x ^ 2) ^ 2 * Real.sqrt (4 - x ^ 2))

/-- Definitional expansion of `ProbabilityTheory.stdSemicircleDensityDeriv3`. -/
theorem stdSemicircleDensityDeriv3_def (x : ℝ) :
    stdSemicircleDensityDeriv3 x =
      -6 * x / (Real.pi * (4 - x ^ 2) ^ 2 * Real.sqrt (4 - x ^ 2)) := (rfl)

@[simp] theorem stdSemicircleDensityDeriv2_neg (x : ℝ) :
    stdSemicircleDensityDeriv2 (-x) = stdSemicircleDensityDeriv2 x := by
  simp [stdSemicircleDensityDeriv2_def]

@[simp] theorem stdSemicircleDensityDeriv3_zero : stdSemicircleDensityDeriv3 0 = 0 := by
  simp [stdSemicircleDensityDeriv3_def]

@[simp] theorem stdSemicircleDensityDeriv3_neg (x : ℝ) :
    stdSemicircleDensityDeriv3 (-x) = -stdSemicircleDensityDeriv3 x := by
  simp [stdSemicircleDensityDeriv3_def, neg_div]

/-- `stdSemicircleDensityDeriv2` is the derivative of `stdSemicircleDensityDeriv` on `(-2, 2)`. -/
theorem hasDerivAt_stdSemicircleDensityDeriv_eq {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt stdSemicircleDensityDeriv (stdSemicircleDensityDeriv2 x) x :=
  hasDerivAt_stdSemicircleDensityDeriv hx

/-- `stdSemicircleDensityDeriv3` is the derivative of `stdSemicircleDensityDeriv2` on `(-2, 2)`.
-/
theorem hasDerivAt_stdSemicircleDensityDeriv2 {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt stdSemicircleDensityDeriv2 (stdSemicircleDensityDeriv3 x) x := by
  have hpos : 0 < 4 - x ^ 2 := by nlinarith only [hx.1, hx.2]
  have hsq : 0 < Real.sqrt (4 - x ^ 2) := Real.sqrt_pos.mpr hpos
  have heq : stdSemicircleDensityDeriv2 =
      fun t ↦ -2 / (Real.pi * (4 - t ^ 2) * Real.sqrt (4 - t ^ 2)) :=
    funext stdSemicircleDensityDeriv2_def
  rw [heq, stdSemicircleDensityDeriv3_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub (4 : ℝ)).congr_deriv (by ring)
  have hsq_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (4 - t ^ 2))
      ((-2 * x) / (2 * Real.sqrt (4 - x ^ 2))) x := h1.sqrt hpos.ne'
  have hden := (h1.const_mul Real.pi).mul hsq_d
  have hne : Real.pi * (4 - x ^ 2) * Real.sqrt (4 - x ^ 2) ≠ 0 := by positivity
  refine ((hasDerivAt_const x (-2 : ℝ)).div hden hne).congr_deriv ?_
  have hsq2 : Real.sqrt (4 - x ^ 2) ^ 2 = 4 - x ^ 2 := Real.sq_sqrt hpos.le
  dsimp only [Pi.mul_apply]
  field_simp [Real.pi_pos.ne', hpos.ne', hsq.ne']
  rw [hsq2]; ring

/-- Continuity of `stdSemicircleDensityDeriv3` on `(-2, 2)`. -/
theorem continuousOn_stdSemicircleDensityDeriv3 :
    ContinuousOn stdSemicircleDensityDeriv3 (Ioo (-2 : ℝ) 2) := by
  have heq : stdSemicircleDensityDeriv3 =
      fun t ↦ -6 * t / (Real.pi * (4 - t ^ 2) ^ 2 * Real.sqrt (4 - t ^ 2)) :=
    funext stdSemicircleDensityDeriv3_def
  rw [heq]
  have hnum : Continuous fun t : ℝ ↦ -6 * t := by fun_prop
  have hden : Continuous fun t : ℝ ↦
      Real.pi * (4 - t ^ 2) ^ 2 * Real.sqrt (4 - t ^ 2) := by fun_prop
  refine hnum.continuousOn.div hden.continuousOn fun t ht ↦ ?_
  have hpos : 0 < 4 - t ^ 2 := by nlinarith only [ht.1, ht.2]
  have hsq : 0 < Real.sqrt (4 - t ^ 2) := Real.sqrt_pos.mpr hpos
  positivity

/-- Uniform bounds on `ρ, ρ', ρ'', ρ'''` on `Icc (-2 + c) (2 - c)` (`0 < c`). -/
theorem stdSemicircleDensity_deriv_bounds_of_margin {c : ℝ} (hc : 0 < c) :
    ∀ t ∈ Icc (-2 + c) (2 - c),
      Real.sqrt (2 * c) / (2 * Real.pi) ≤ stdSemicircleDensity t ∧
      stdSemicircleDensity t ≤ Real.pi⁻¹ ∧
      |stdSemicircleDensityDeriv t| ≤ 1 / (Real.pi * Real.sqrt (2 * c)) ∧
      |stdSemicircleDensityDeriv2 t| ≤ 1 / (Real.pi * c * Real.sqrt (2 * c)) ∧
      |stdSemicircleDensityDeriv3 t| ≤ 3 / (Real.pi * c ^ 2 * Real.sqrt (2 * c)) := by
  intro t ht
  have habs : |t| ≤ 2 - c := abs_le.mpr ⟨by linarith only [ht.1], ht.2⟩
  have ht2 : |t| ≤ 2 := by linarith only [habs, hc]
  have h4 : 2 * c ≤ 4 - t ^ 2 := by
    have h2m : c ≤ 2 - |t| := by linarith only [habs]
    have h2p : 2 ≤ 2 + |t| := by linarith only [abs_nonneg t]
    have hsq : 4 - t ^ 2 = (2 - |t|) * (2 + |t|) := by
      rw [show t ^ 2 = |t| ^ 2 from (sq_abs t).symm]; ring
    rw [hsq]; nlinarith only [hc, h2m, h2p]
  have hsq_pos : 0 < Real.sqrt (2 * c) := Real.sqrt_pos.mpr (by positivity)
  have hsq_ge : Real.sqrt (2 * c) ≤ Real.sqrt (4 - t ^ 2) := Real.sqrt_le_sqrt h4
  have hpos : 0 < 4 - t ^ 2 := lt_of_lt_of_le (by positivity) h4
  refine ⟨stdSemicircleDensity_ge_of_margin hc.le ht,
    stdSemicircleDensity_le_inv_pi t, ?_, ?_, ?_⟩
  · rw [stdSemicircleDensityDeriv_def, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * Real.pi * Real.sqrt (4 - t ^ 2))]
    calc |t| / (2 * Real.pi * Real.sqrt (4 - t ^ 2))
        ≤ 2 / (2 * Real.pi * Real.sqrt (4 - t ^ 2)) :=
          div_le_div_of_nonneg_right ht2 (by positivity)
      _ = 1 / (Real.pi * Real.sqrt (4 - t ^ 2)) := by field_simp [Real.pi_pos.ne']
      _ ≤ 1 / (Real.pi * Real.sqrt (2 * c)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hsq_ge Real.pi_pos.le)
  · rw [stdSemicircleDensityDeriv2_def, abs_div, abs_neg, abs_of_pos two_pos,
      abs_of_pos (by positivity : 0 < Real.pi * (4 - t ^ 2) * Real.sqrt (4 - t ^ 2))]
    have hden : Real.pi * (2 * c) * Real.sqrt (2 * c) ≤
        Real.pi * (4 - t ^ 2) * Real.sqrt (4 - t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h4 Real.pi_pos.le) hsq_ge hsq_pos.le (by positivity)
    calc 2 / (Real.pi * (4 - t ^ 2) * Real.sqrt (4 - t ^ 2))
        ≤ 2 / (Real.pi * (2 * c) * Real.sqrt (2 * c)) :=
          div_le_div_of_nonneg_left zero_le_two (by positivity) hden
      _ = 1 / (Real.pi * c * Real.sqrt (2 * c)) := by
          field_simp [Real.pi_pos.ne', hc.ne', hsq_pos.ne']
  · rw [stdSemicircleDensityDeriv3_def, abs_div, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_pos (by positivity : 0 < Real.pi * (4 - t ^ 2) ^ 2 * Real.sqrt (4 - t ^ 2))]
    have h4sq : (2 * c) ^ 2 ≤ (4 - t ^ 2) ^ 2 := by nlinarith only [h4, hc]
    have hden : Real.pi * (2 * c) ^ 2 * Real.sqrt (2 * c) ≤
        Real.pi * (4 - t ^ 2) ^ 2 * Real.sqrt (4 - t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h4sq Real.pi_pos.le) hsq_ge hsq_pos.le (by positivity)
    calc 6 * |t| / (Real.pi * (4 - t ^ 2) ^ 2 * Real.sqrt (4 - t ^ 2))
        ≤ 12 / (Real.pi * (4 - t ^ 2) ^ 2 * Real.sqrt (4 - t ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith only [ht2]) (by positivity)
      _ ≤ 12 / (Real.pi * (2 * c) ^ 2 * Real.sqrt (2 * c)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 3 / (Real.pi * c ^ 2 * Real.sqrt (2 * c)) := by
          field_simp [Real.pi_pos.ne', hc.ne', hsq_pos.ne']; ring

/-! ### 3. Global rigidity sum bound and convexity of `extRigidEvent` -/

private lemma sum_rpow_neg_third_le (N : ℕ) :
    ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      (3 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) -
          (3 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 3 : ℝ))) volume (n : ℝ)
          ((n + 1 : ℕ) : ℝ) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have hint : ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(1 / 3 : ℝ)) =
          (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) -
            (3 / 2 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 3 : ℝ)))]
        rw [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]; ring
      rw [← hint]
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      calc ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
          = ∫ _t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
              ((n + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
            simp [Nat.cast_add, Nat.cast_one]
        _ ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-(1 / 3 : ℝ)) := by
            refine intervalIntegral.integral_mono_ae_restrict hle
              intervalIntegrable_const hi1 ?_
            have hnz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
              rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ)
            filter_upwards [ae_restrict_mem measurableSet_Icc,
              ae_restrict_of_ae hnz] with t ht hne
            have ht_pos : 0 < t := lt_of_le_of_ne
              (le_trans (Nat.cast_nonneg n) ht.1) (Ne.symm hne)
            exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by norm_num)
    have heq : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by exact_mod_cast rfl
    linarith only [ih, hstep]

/-- Sum bound on `rigidityTol`: `∑ m : Fin N, rigidityTol N τ m ≤ 120 * N ^ (4 * τ)`. -/
theorem sum_rigidityTol_le {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    ∑ m : Fin N, rigidityTol N τ m ≤ 120 * (N : ℝ) ^ (4 * τ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm : ∀ m : Fin N,
      ((min (m.val + 1) (N - m.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        ((m.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) +
          ((m.rev.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
    intro m
    have hrev : m.rev.val + 1 = N - m.val := by simp [Fin.val_rev]; omega
    rw [hrev]
    rcases le_total (m.val + 1) (N - m.val) with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (by positivity)
  have hsum : ∑ m : Fin N, ((min (m.val + 1) (N - m.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) ≤
      3 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    calc ∑ m : Fin N, ((min (m.val + 1) (N - m.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
        ≤ ∑ m : Fin N, (((m.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) +
            ((m.rev.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) :=
          Finset.sum_le_sum fun m _ ↦ hterm m
      _ = (∑ m : Fin N, ((m.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) +
          (∑ m : Fin N, ((m.rev.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) :=
          Finset.sum_add_distrib
      _ = 2 * ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
          have h1 : ∑ m : Fin N, ((m.rev.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) =
              ∑ m : Fin N, ((m.val + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) :=
            Finset.sum_bij (fun m _ ↦ m.rev) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.rev_injective h)
              (fun m _ ↦ ⟨m.rev, Finset.mem_univ _, Fin.rev_rev m⟩)
              (fun _ _ ↦ rfl)
          have h2 := Fin.sum_univ_eq_sum_range
            (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))) N
          rw [h1, h2]; ring
      _ ≤ 2 * ((3 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_neg_third_le N) zero_le_two
      _ = 3 * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
  have hfact : ∑ m : Fin N, rigidityTol N τ m =
      40 * (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) *
        ∑ m : Fin N, ((min (m.val + 1) (N - m.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [rigidityTol_def]; ring
  rw [hfact]
  calc 40 * (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) *
        ∑ m : Fin N, ((min (m.val + 1) (N - m.val) : ℕ) : ℝ) ^ (-(1 / 3 : ℝ))
      ≤ 40 * (N : ℝ) ^ (4 * τ) * (N : ℝ) ^ (-(2 / 3 : ℝ)) *
          (3 * (N : ℝ) ^ (2 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 120 * (N : ℝ) ^ (4 * τ) *
          ((N : ℝ) ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
    _ = 120 * (N : ℝ) ^ (4 * τ) := by
        rw [← Real.rpow_add hN_pos]; norm_num

/-- Convex combinations in `extRigidEvent N a K τ` remain in `extRigidEvent N a K τ`, and
satisfy `|y' r - y r| ≤ 2 * rigidityTol N τ r.1`. -/
theorem extRigidEvent_convex_comb {N a K : ℕ} {τ s : ℝ} {y y' : BlockExt N a K → ℝ}
    (hy : y ∈ extRigidEvent N a K τ) (hy' : y' ∈ extRigidEvent N a K τ)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (fun r ↦ (1 - s) * y r + s * y' r) ∈ extRigidEvent N a K τ ∧
      ∀ r : BlockExt N a K, |y' r - y r| ≤ 2 * rigidityTol N τ r.1 := by
  rw [extRigidEvent_def] at hy hy' ⊢
  refine ⟨⟨?_, fun r ↦ ?_⟩, fun r ↦ ?_⟩
  · rw [extWeylChamber_def] at hy hy' ⊢
    intro p q hpq
    have h1 : y p < y q := hy.1 p q hpq
    have h2 : y' p < y' q := hy'.1 p q hpq
    rcases eq_or_lt_of_le hs.1 with rfl | hsp
    · linarith only [h1]
    · have ha : (1 - s) * y p ≤ (1 - s) * y q :=
        mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hs.2)
      have hb : s * y' p < s * y' q := mul_lt_mul_of_pos_left h2 hsp
      linarith only [ha, hb]
  · set γ := classicalIncLoc N r.1
    have h1 : |y r - γ| ≤ rigidityTol N τ r.1 := hy.2 r
    have h2 : |y' r - γ| ≤ rigidityTol N τ r.1 := hy'.2 r
    have heq : (1 - s) * y r + s * y' r - γ = (1 - s) * (y r - γ) + s * (y' r - γ) := by ring
    rw [heq]
    calc |(1 - s) * (y r - γ) + s * (y' r - γ)|
        ≤ |(1 - s) * (y r - γ)| + |s * (y' r - γ)| := abs_add_le _ _
      _ = (1 - s) * |y r - γ| + s * |y' r - γ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
      _ ≤ (1 - s) * rigidityTol N τ r.1 + s * rigidityTol N τ r.1 :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hs.2))
            (mul_le_mul_of_nonneg_left h2 hs.1)
      _ = rigidityTol N τ r.1 := by ring
  · have h1 : |y r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1 := hy.2 r
    have h2 : |y' r - classicalIncLoc N r.1| ≤ rigidityTol N τ r.1 := hy'.2 r
    calc |y' r - y r| = |(y' r - classicalIncLoc N r.1) - (y r - classicalIncLoc N r.1)| := by
          congr 1; ring
      _ ≤ |y' r - classicalIncLoc N r.1| + |y r - classicalIncLoc N r.1| := abs_sub _ _
      _ ≤ rigidityTol N τ r.1 + rigidityTol N τ r.1 := add_le_add h2 h1
      _ = 2 * rigidityTol N τ r.1 := by ring

/-! ### 4. General quantile-cell Riemann comparison lemmas -/

/-- Cell-wise comparison against a uniform bound `M`:
`|f z - N * ∫_{q_m}^{q_{m+1}} f(t) ρ(t) dt| ≤ M`. -/
theorem abs_sub_N_mul_integral_cell_le {N : ℕ} (m : Fin N)
    {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f t * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)))
    {z M : ℝ}
    (hM : ∀ t ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)),
      |f z - f t| ≤ M) :
    |f z - (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      f t * stdSemicircleDensity t| ≤ M := by
  have hN : 1 ≤ N := Fin.pos m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
  have hmass := integral_stdSemicircleDensity_cell m
  have hfz : f z = (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      f z * stdSemicircleDensity t := by
    rw [intervalIntegral.integral_const_mul, hmass]; field_simp [hN_pos.ne']
  have h1 : IntervalIntegrable (fun t ↦ f z * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)) :=
    (continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul (f z)
  have hdiff : f z - (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      f t * stdSemicircleDensity t =
      (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
        (f z - f t) * stdSemicircleDensity t := by
    conv_lhs => rw [hfz]
    rw [← mul_sub, ← intervalIntegral.integral_sub h1 hf]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_pos hN_pos]
  have hI : |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      (f z - f t) * stdSemicircleDensity t| ≤
      ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
        M * stdSemicircleDensity t := by
    calc |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            (f z - f t) * stdSemicircleDensity t|
        ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            |(f z - f t) * stdSemicircleDensity t| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
            M * stdSemicircleDensity t := by
          refine intervalIntegral.integral_mono_on hle ?_ ?_ fun t ht ↦ ?_
          · have hsub : (fun t ↦ (f z - f t) * stdSemicircleDensity t) =
                fun t ↦ f z * stdSemicircleDensity t - f t * stdSemicircleDensity t :=
              funext fun t ↦ by ring
            rw [show (fun t ↦ |(f z - f t) * stdSemicircleDensity t|) =
              fun t ↦ |f z * stdSemicircleDensity t - f t * stdSemicircleDensity t| by
              funext t; rw [sub_mul]]
            exact (h1.sub hf).abs
          · exact (continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul M
          · rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
            exact mul_le_mul_of_nonneg_right (hM t ht) (stdSemicircleDensity_nonneg t)
  calc (N : ℝ) * |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (f z - f t) * stdSemicircleDensity t|
      ≤ (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          M * stdSemicircleDensity t := mul_le_mul_of_nonneg_left hI hN_pos.le
    _ = M := by rw [intervalIntegral.integral_const_mul, hmass]; field_simp [hN_pos.ne']

/-- Cell-wise comparison against a dominating function `g`:
`|f z - N * ∫_{q_m}^{q_{m+1}} f(t) ρ(t) dt| ≤ N * ∫_{q_m}^{q_{m+1}} g(t) ρ(t) dt`. -/
theorem abs_sub_N_mul_integral_cell_le_integral {N : ℕ} (m : Fin N)
    {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun t ↦ f t * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)))
    (hg : IntervalIntegrable (fun t ↦ g t * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)))
    {z : ℝ}
    (hbound : ∀ t ∈ Icc (semicircleCell N m.val) (semicircleCell N (m.val + 1)),
      |f z - f t| ≤ g t) :
    |f z - (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      f t * stdSemicircleDensity t| ≤
      (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
        g t * stdSemicircleDensity t := by
  have hN : 1 ≤ N := Fin.pos m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hle := semicircleCell_le_of_le hN (Nat.le_succ _) m.isLt
  have hmass := integral_stdSemicircleDensity_cell m
  have hfz : f z = (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      f z * stdSemicircleDensity t := by
    rw [intervalIntegral.integral_const_mul, hmass]; field_simp [hN_pos.ne']
  have h1 : IntervalIntegrable (fun t ↦ f z * stdSemicircleDensity t) volume
      (semicircleCell N m.val) (semicircleCell N (m.val + 1)) :=
    (continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul (f z)
  have hdiff : f z - (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
      f t * stdSemicircleDensity t =
      (N : ℝ) * ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
        (f z - f t) * stdSemicircleDensity t := by
    conv_lhs => rw [hfz]
    rw [← mul_sub, ← intervalIntegral.integral_sub h1 hf]
    congr 1; refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_pos hN_pos]
  refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
  calc |∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          (f z - f t) * stdSemicircleDensity t|
      ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          |(f z - f t) * stdSemicircleDensity t| :=
        intervalIntegral.abs_integral_le_integral_abs hle
    _ ≤ ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1),
          g t * stdSemicircleDensity t := by
        refine intervalIntegral.integral_mono_on hle ?_ hg fun t ht ↦ ?_
        · rw [show (fun t ↦ |(f z - f t) * stdSemicircleDensity t|) =
            fun t ↦ |f z * stdSemicircleDensity t - f t * stdSemicircleDensity t| by
            funext t; rw [sub_mul]]
          exact (h1.sub hf).abs
        · rw [abs_mul, abs_of_nonneg (stdSemicircleDensity_nonneg t)]
          exact mul_le_mul_of_nonneg_right (hbound t ht) (stdSemicircleDensity_nonneg t)

/-- Sum of nonnegative integrals over disjoint quantile cells inside `[a, b]` is at most
`∫ t in a..b, h t`. -/
theorem sum_integral_cell_le_integral {N : ℕ} (hN : 1 ≤ N) (S : Finset (Fin N))
    {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume a b)
    (hh_nn : ∀ t ∈ Icc a b, 0 ≤ h t)
    (hS : ∀ m ∈ S, a ≤ semicircleCell N m.val ∧ semicircleCell N (m.val + 1) ≤ b) :
    ∑ m ∈ S, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), h t ≤
      ∫ t in a..b, h t := by
  by_cases hne : S.Nonempty
  · set m₁ := S.min' hne
    set m₂ := S.max' hne
    have hm1 := hS m₁ (Finset.min'_mem S hne)
    have hm2 := hS m₂ (Finset.max'_mem S hne)
    have hle12 : m₁.val ≤ m₂.val := Finset.min'_le S m₂ (Finset.max'_mem S hne)
    have hcell_int : ∀ m ∈ Set.Ico m₁.val (m₂.val + 1),
        IntervalIntegrable h volume (semicircleCell N m) (semicircleCell N (m + 1)) := by
      intro m hm
      have hmn : m + 1 ≤ N := by have hlt1 := hm.2; have hlt2 := m₂.isLt; omega
      have ha1 : a ≤ semicircleCell N m :=
        hm1.1.trans (semicircleCell_le_of_le hN hm.1 (by omega))
      have hb1 : semicircleCell N (m + 1) ≤ b :=
        (semicircleCell_le_of_le hN hm.2 m₂.isLt).trans hm2.2
      exact hh_int.mono_set (by
        rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ m) hmn), uIcc_of_le hab]
        exact Icc_subset_Icc ha1 hb1)
    have hsub : S.image Fin.val ⊆ Finset.Ico m₁.val (m₂.val + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      rw [Finset.mem_Ico]
      have h1 : m₁ ≤ m := Finset.min'_le S m hm
      have h2 : m ≤ m₂ := Finset.le_max' S m hm
      exact ⟨h1, Nat.lt_succ_of_le h2⟩
    have hsum_eq : ∑ m ∈ S, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), h t =
        ∑ k ∈ S.image Fin.val, ∫ t in semicircleCell N k..semicircleCell N (k + 1), h t := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ Fin.ext hxy)]
    rw [hsum_eq]
    have hnonneg : ∀ k ∈ Finset.Ico m₁.val (m₂.val + 1),
        0 ≤ ∫ t in semicircleCell N k..semicircleCell N (k + 1), h t := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hmn : k + 1 ≤ N := by have := m₂.isLt; omega
      have ha1 : a ≤ semicircleCell N k :=
        hm1.1.trans (semicircleCell_le_of_le hN hk.1 (by omega))
      have hb1 : semicircleCell N (k + 1) ≤ b :=
        (semicircleCell_le_of_le hN hk.2 m₂.isLt).trans hm2.2
      exact intervalIntegral.integral_nonneg (semicircleCell_le_of_le hN (Nat.le_succ k) hmn)
        fun t ht ↦ hh_nn t ⟨ha1.trans ht.1, ht.2.trans hb1⟩
    calc ∑ k ∈ S.image Fin.val, ∫ t in semicircleCell N k..semicircleCell N (k + 1), h t
        ≤ ∑ k ∈ Finset.Ico m₁.val (m₂.val + 1),
            ∫ t in semicircleCell N k..semicircleCell N (k + 1), h t :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ hnonneg k hk
      _ = ∫ t in semicircleCell N m₁.val..semicircleCell N (m₂.val + 1), h t := by
          exact intervalIntegral.sum_integral_adjacent_intervals_Ico
            (by omega : m₁.val ≤ m₂.val + 1) hcell_int
      _ ≤ ∫ t in a..b, h t := by
          have ha1 := hm1.1
          have hb1 := hm2.2
          have h12 : semicircleCell N m₁.val ≤ semicircleCell N (m₂.val + 1) :=
            semicircleCell_le_of_le hN (by omega) m₂.isLt
          have hL := hh_int.mono_set (by
            rw [uIcc_of_le ha1, uIcc_of_le hab]
            exact Icc_subset_Icc le_rfl (h12.trans hb1))
          have hM := hh_int.mono_set (by
            rw [uIcc_of_le h12, uIcc_of_le hab]
            exact Icc_subset_Icc ha1 hb1)
          have hR := hh_int.mono_set (by
            rw [uIcc_of_le hb1, uIcc_of_le hab]
            exact Icc_subset_Icc (ha1.trans h12) le_rfl)
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals hL hM
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals (hL.trans hM) hR
          have hnnL : 0 ≤ ∫ t in a..semicircleCell N m₁.val, h t :=
            intervalIntegral.integral_nonneg ha1 fun t ht ↦
              hh_nn t ⟨ht.1, ht.2.trans (h12.trans hb1)⟩
          have hnnR : 0 ≤ ∫ t in semicircleCell N (m₂.val + 1)..b, h t :=
            intervalIntegral.integral_nonneg hb1 fun t ht ↦
              hh_nn t ⟨(ha1.trans h12).trans ht.1, ht.2⟩
          linarith only [hadd1, hadd2, hnnL, hnnR]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg hab hh_nn


/-- Splits `∫_{-2}^{s_L} h` into the sum over full quantile cells `[q_m, q_{m+1}] ⊆ [-2, s_L]`
plus a remainder bounded by `M / N` whenever `0 ≤ h ≤ M * stdSemicircleDensity`. -/
theorem integral_split_cells_left {N : ℕ} (hN : 1 ≤ N) {s_L : ℝ}
    (hsL : s_L ∈ Ioo (-2 : ℝ) 2) {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume (-2 : ℝ) s_L)
    (hh_nn : ∀ t ∈ Icc (-2 : ℝ) s_L, 0 ≤ h t)
    {M : ℝ} (hM : ∀ t ∈ Icc (-2 : ℝ) s_L, h t ≤ M * stdSemicircleDensity t) :
    let I_L := Finset.univ.filter fun m : Fin N ↦ semicircleCell N (m.val + 1) ≤ s_L
    0 ≤ (∫ t in (-2 : ℝ)..s_L, h t) -
        ∑ m ∈ I_L, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), h t ∧
      (∫ t in (-2 : ℝ)..s_L, h t) -
        ∑ m ∈ I_L, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), h t ≤
        M / (N : ℝ) := by
  intro I_L
  set k := I_L.card with hk_def
  have hI_eq : ∀ m : Fin N, m ∈ I_L ↔ m.val < k := by
    have hmono : ∀ a b : Fin N, a ≤ b → b ∈ I_L → a ∈ I_L := by
      intro a b hab hb
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ _, (semicircleCell_le_of_le hN (Nat.add_le_add_right hab 1)
        b.isLt).trans hb.2⟩
    intro m
    constructor
    · intro hm
      have hsub : (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val) ⊆ I_L := fun j hj ↦
        hmono j m (Finset.mem_filter.mp hj).2 hm
      have hc : (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val).card = m.val + 1 := by
        have : (Finset.univ.filter fun j : Fin N ↦ j.val ≤ m.val).image Fin.val =
            Finset.range (m.val + 1) := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; omega
          · intro hn; exact ⟨⟨n, by have := m.isLt; omega⟩, by dsimp; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
    · intro hm
      by_contra hm_not
      have hsub : I_L ⊆ Finset.univ.filter fun j : Fin N ↦ j.val < m.val := by
        intro j hj
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        exact hm_not (hmono m j hge hj)
      have hc : (Finset.univ.filter fun j : Fin N ↦ j.val < m.val).card = m.val := by
        have : (Finset.univ.filter fun j : Fin N ↦ j.val < m.val).image Fin.val =
            Finset.range m.val := by
          ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hn; exact ⟨⟨n, by have := m.isLt; omega⟩, hn, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
  have hk_lt : k < N := by
    by_contra hge; push Not at hge
    have hkN : k = N := le_antisymm (by simpa [hk_def] using Finset.card_le_univ I_L) hge
    have hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ I_L := (hI_eq _).mpr (by dsimp; omega)
    have h2 := (Finset.mem_filter.mp hlast).2
    have hN1 : (N - 1) + 1 = N := by omega
    rw [hN1, semicircleCell_self hN] at h2
    linarith only [h2, hsL.2]
  have hqk_le : semicircleCell N k ≤ s_L := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, semicircleCell_zero]; exact hsL.1.le
    · have hm : (⟨k - 1, by omega⟩ : Fin N) ∈ I_L := (hI_eq _).mpr (by dsimp; omega)
      have h1 := (Finset.mem_filter.mp hm).2
      have heq : (k - 1) + 1 = k := by omega
      rwa [heq] at h1
  have hsL_lt : s_L < semicircleCell N (k + 1) := by
    by_contra hle; push Not at hle
    have hm : (⟨k, hk_lt⟩ : Fin N) ∈ I_L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have := (hI_eq ⟨k, hk_lt⟩).mp hm
    dsimp at this; omega
  have hsum_eq : ∑ m ∈ I_L, ∫ t in semicircleCell N m.val..semicircleCell N (m.val + 1), h t =
      ∫ t in (-2 : ℝ)..semicircleCell N k, h t := by
    have himg : I_L.image Fin.val = Finset.range k := by
      ext n; simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact (hI_eq m).mp hm
      · intro hn; exact ⟨⟨n, lt_trans hn hk_lt⟩, (hI_eq _).mpr hn, rfl⟩
    rw [← Finset.sum_image
        (f := fun n ↦ ∫ t in semicircleCell N n..semicircleCell N (n + 1), h t)
        (g := Fin.val) (fun x _ y _ hxy ↦ Fin.ext hxy), himg]
    have hcell : ∀ i < k,
        IntervalIntegrable h volume (semicircleCell N i) (semicircleCell N (i + 1)) := by
      intro i hi
      refine hh_int.mono_set ?_
      rw [uIcc_of_le (semicircleCell_le_of_le hN (Nat.le_succ i) (by omega)),
        uIcc_of_le hsL.1.le]
      exact Icc_subset_Icc (semicircleCell_mem_Icc N i).1
        ((semicircleCell_le_of_le hN (Nat.succ_le_of_lt hi) hk_lt.le).trans hqk_le)
    have hadj := intervalIntegral.sum_integral_adjacent_intervals hcell
    rwa [semicircleCell_zero] at hadj
  rw [hsum_eq]
  have hmem_k := semicircleCell_mem_Icc N k
  have hi1 : IntervalIntegrable h volume (-2 : ℝ) (semicircleCell N k) :=
    hh_int.mono_set (by
      rw [uIcc_of_le hmem_k.1, uIcc_of_le hsL.1.le]; exact Icc_subset_Icc le_rfl hqk_le)
  have hi2 : IntervalIntegrable h volume (semicircleCell N k) s_L :=
    hh_int.mono_set (by
      rw [uIcc_of_le hqk_le, uIcc_of_le hsL.1.le]; exact Icc_subset_Icc hmem_k.1 le_rfl)
  have hsub_eq : (∫ t in (-2 : ℝ)..s_L, h t) - (∫ t in (-2 : ℝ)..semicircleCell N k, h t) =
      ∫ t in semicircleCell N k..s_L, h t := by
    have := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    linarith only [this]
  rw [hsub_eq]
  refine ⟨intervalIntegral.integral_nonneg hqk_le fun t ht ↦
      hh_nn t ⟨hmem_k.1.trans ht.1, ht.2⟩, ?_⟩
  have hM_nn : 0 ≤ M := by
    have hmid : (-2 + s_L) / 2 ∈ Icc (-2 : ℝ) s_L :=
      ⟨by linarith only [hsL.1], by linarith only [hsL.1]⟩
    have hρ_pos : 0 < stdSemicircleDensity ((-2 + s_L) / 2) :=
      stdSemicircleDensity_pos_iff.mpr ⟨by linarith only [hsL.1], by linarith only [hsL.2]⟩
    have h1 := hh_nn _ hmid
    have h2 := hM _ hmid
    nlinarith only [h1, h2, hρ_pos]
  calc ∫ t in semicircleCell N k..s_L, h t
      ≤ ∫ t in semicircleCell N k..s_L, M * stdSemicircleDensity t :=
        intervalIntegral.integral_mono_on hqk_le hi2
          ((continuous_stdSemicircleDensity.intervalIntegrable _ _).const_mul M) fun t ht ↦
            hM t ⟨hmem_k.1.trans ht.1, ht.2⟩
    _ = M * ∫ t in semicircleCell N k..s_L, stdSemicircleDensity t :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ M * ∫ t in semicircleCell N k..semicircleCell N (k + 1), stdSemicircleDensity t := by
        refine mul_le_mul_of_nonneg_left ?_ hM_nn
        have hi_a := continuous_stdSemicircleDensity.intervalIntegrable (μ := volume)
          (semicircleCell N k) s_L
        have hi_b := continuous_stdSemicircleDensity.intervalIntegrable (μ := volume)
          s_L (semicircleCell N (k + 1))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi_a hi_b
        have hnn_b : 0 ≤ ∫ t in s_L..semicircleCell N (k + 1), stdSemicircleDensity t :=
          intervalIntegral.integral_nonneg hsL_lt.le fun t _ ↦ stdSemicircleDensity_nonneg t
        linarith only [hadd, hnn_b]
    _ = M * (1 / (N : ℝ)) := by rw [integral_stdSemicircleDensity_cell ⟨k, hk_lt⟩]
    _ = M / (N : ℝ) := by ring

end ProbabilityTheory
