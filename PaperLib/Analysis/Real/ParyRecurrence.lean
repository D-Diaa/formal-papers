/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.RadixExpansion
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Weighted `p`-ary Divide-and-Conquer Recurrences and Periodic Oscillations

Real-analysis resolution of `f n = ∑ j : Fin p, γ j * f ((n + j) / p)` (`n ≥ p`) for any radix
`p > 1` and positive weights `γ : Fin p → ℝ` with total weight `A = ∑ j, γ j`.

## Main declarations

* `Real.paryWeightSum`, `Real.paryLowerSum`, `Real.paryUpperSum`: total and partial weight sums.
* `Real.paryApprox`, `Real.continuousOn_paryApprox`, `Real.strictMonoOn_paryApprox`,
  `Real.abs_paryApprox_succ_sub_le`, `Real.paryApprox_padic_sum`: piecewise affine iterates `φ_k`.
* `Real.paryPhi`, `Real.continuousOn_paryPhi`, `Real.strictMonoOn_paryPhi`, `Real.paryPhi_piece`,
  `Real.paryPhi_eq_of_functional_eq`, `Real.paryPhi_eq_paryApprox_of_padic`,
  `Real.paryPhi_ofDigits`: unique continuous strictly increasing solution `φ` and radix series.
* `Real.IsParyRecurrence`, `Real.HasParyInitialValues`, `Real.paryRealExt`,
  `Real.paryRealExt_eq_mul_div`: recurrence predicates, `φ`-interpolated extension, and scaling.
* `Real.paryPeriodic`, `Real.continuous_paryPeriodic`, `Real.periodic_paryPeriodic`,
  `Real.eq_rpow_mul_paryPeriodic`, `Real.paryPeriodic_eq_rpow_mul_paryPhi`,
  `Real.paryPeriodic_eq_rpow_mul_paryPhi_iff`: `1`-periodic profile `𝒫(t)` and canonical formula.
* `Real.isGreatest_paryPeriodic_Icc`, `Real.isLeast_paryPeriodic_Icc`,
  `Real.sSup_div_rpow_eq_sSup_paryPeriodic`, `Real.limsup_div_rpow_eq_sSup_paryPeriodic`,
  `Real.sInf_div_rpow_eq_sInf_paryPeriodic`, `Real.liminf_div_rpow_eq_sInf_paryPeriodic`,
  `Real.sSup_div_rpow_eq_limsup`, `Real.sInf_div_rpow_eq_liminf`: extrema and limit laws.
* `Real.paryRecurrence_from_two_iff`, `Real.paryPhi_const_one`, `Real.isParyRecurrence_natCast`,
  `Real.not_paryPeriodic_eq_rpow_mul_paryPhi_witness`: `n ≥ 2` extension and witnesses.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

section WeightsAndIterates

variable {p : ℕ}

/-- Total sum `A = ∑ j : Fin p, γ j` of a `p`-ary weight tuple `γ : Fin p → ℝ`. -/
def paryWeightSum (γ : Fin p → ℝ) : ℝ := ∑ j : Fin p, γ j

/-- Definitional expansion of `Real.paryWeightSum`. -/
theorem paryWeightSum_def (γ : Fin p → ℝ) : paryWeightSum γ = ∑ j : Fin p, γ j := rfl

/-- Lower partial sum `A_k^- = ∑_{0 ≤ j < p, j < k} γ j` of a `p`-ary weight tuple. -/
def paryLowerSum (γ : Fin p → ℝ) (k : ℕ) : ℝ := ∑ j : Fin p, if (j : ℕ) < k then γ j else 0

/-- Definitional expansion of `Real.paryLowerSum`. -/
theorem paryLowerSum_def (γ : Fin p → ℝ) (k : ℕ) :
    paryLowerSum γ k = ∑ j : Fin p, if (j : ℕ) < k then γ j else 0 := rfl

/-- Upper partial sum `A_k^+ = ∑_{0 ≤ j < p, k ≤ j} γ j` of a `p`-ary weight tuple. -/
def paryUpperSum (γ : Fin p → ℝ) (k : ℕ) : ℝ := ∑ j : Fin p, if k ≤ (j : ℕ) then γ j else 0

/-- Definitional expansion of `Real.paryUpperSum`. -/
theorem paryUpperSum_def (γ : Fin p → ℝ) (k : ℕ) :
    paryUpperSum γ k = ∑ j : Fin p, if k ≤ (j : ℕ) then γ j else 0 := rfl

/-- Zero-threshold lower sum `A_0^- = 0`. -/
@[simp, grind =] theorem paryLowerSum_zero (γ : Fin p → ℝ) : paryLowerSum γ 0 = 0 := by
  simp [paryLowerSum_def]

/-- Zero-threshold upper sum `A_0^+ = A`. -/
@[simp, grind =] theorem paryUpperSum_zero (γ : Fin p → ℝ) :
    paryUpperSum γ 0 = paryWeightSum γ := by simp [paryUpperSum_def, paryWeightSum_def]

/-- Saturation `A_k^- = A` for `p ≤ k`. -/
@[simp, grind =] theorem paryLowerSum_of_le (γ : Fin p → ℝ) {k : ℕ} (hk : p ≤ k) :
    paryLowerSum γ k = paryWeightSum γ :=
  Finset.sum_congr rfl fun j _ ↦ by simp [lt_of_lt_of_le j.isLt hk]

/-- Vanishing `A_k^+ = 0` for `p ≤ k`. -/
@[simp, grind =] theorem paryUpperSum_of_le (γ : Fin p → ℝ) {k : ℕ} (hk : p ≤ k) :
    paryUpperSum γ k = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by simp [not_le_of_gt (lt_of_lt_of_le j.isLt hk)]

/-- Complementary partition `A_k^- + A_k^+ = A` for any threshold `k : ℕ`. -/
@[simp, grind =] theorem paryLowerSum_add_paryUpperSum (γ : Fin p → ℝ) (k : ℕ) :
    paryLowerSum γ k + paryUpperSum γ k = paryWeightSum γ := by
  simp only [paryLowerSum_def, paryUpperSum_def, paryWeightSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : (j : ℕ) < k <;> simp [h, not_le_of_gt, le_of_not_gt]

/-- Single-index step `A_{k+1}^- = A_k^- + γ k` for `k < p`. -/
theorem paryLowerSum_succ_eq_add (γ : Fin p → ℝ) {k : ℕ} (hk : k < p) :
    paryLowerSum γ (k + 1) = paryLowerSum γ k + γ ⟨k, hk⟩ := by
  simp only [paryLowerSum_def]
  have hsplit : ∀ j : Fin p, (if (j : ℕ) < k + 1 then γ j else 0) =
      (if (j : ℕ) < k then γ j else 0) + (if j = ⟨k, hk⟩ then γ j else 0) := fun j ↦ by
    by_cases hj : (j : ℕ) < k
    · simp [hj, show (j : ℕ) < k + 1 by omega, show j ≠ ⟨k, hk⟩ from fun h ↦ by simp [h] at hj]
    · by_cases heq : j = ⟨k, hk⟩
      · subst heq; simp
      · have hne : (j : ℕ) ≠ k := fun hv ↦ heq (Fin.ext hv)
        simp [hj, heq, show ¬ (j : ℕ) < k + 1 by omega]
  simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- Single-index step `A_k^+ = γ k + A_{k+1}^+` for `k < p`. -/
theorem paryUpperSum_eq_add_succ (γ : Fin p → ℝ) {k : ℕ} (hk : k < p) :
    paryUpperSum γ k = γ ⟨k, hk⟩ + paryUpperSum γ (k + 1) := by
  linarith [paryLowerSum_add_paryUpperSum γ k, paryLowerSum_add_paryUpperSum γ (k + 1),
    paryLowerSum_succ_eq_add γ hk]

/-- Evaluation `A_{p - 1}^+ = γ (p - 1)` when `0 < p`. -/
theorem paryUpperSum_sub_one (hp0 : 0 < p) (γ : Fin p → ℝ) :
    paryUpperSum γ (p - 1) = γ ⟨p - 1, Nat.sub_one_lt_of_lt hp0⟩ := by
  have h := paryUpperSum_eq_add_succ γ (Nat.sub_one_lt_of_lt hp0)
  rwa [Nat.sub_add_cancel hp0, paryUpperSum_of_le γ le_rfl, add_zero] at h

/-- Positivity of `paryWeightSum γ` for `p > 0` and positive weights `γ`. -/
theorem paryWeightSum_pos (hp0 : 0 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 < paryWeightSum γ := Finset.sum_pos (fun j _ ↦ hγ j) ⟨⟨0, hp0⟩, Finset.mem_univ _⟩

/-- Nonnegativity of `paryUpperSum γ k` for nonnegative weights `γ`. -/
theorem paryUpperSum_nonneg {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) : 0 ≤ paryUpperSum γ k :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hγ j; exact le_rfl]

/-- Upper bound `paryUpperSum γ k ≤ paryWeightSum γ` for nonnegative weights `γ`. -/
theorem paryUpperSum_le_paryWeightSum {γ : Fin p → ℝ} (hγ : ∀ j, 0 ≤ γ j) (k : ℕ) :
    paryUpperSum γ k ≤ paryWeightSum γ := by
  linarith [paryLowerSum_add_paryUpperSum γ k,
    show 0 ≤ paryLowerSum γ k from Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hγ j; rfl]]

/-- For `p > 1` and positive weights `γ`, every individual weight is strictly smaller than `A`. -/
theorem lt_paryWeightSum (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (j : Fin p) :
    γ j < paryWeightSum γ := by
  rw [paryWeightSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  obtain ⟨i, hij⟩ : ∃ i : Fin p, i ≠ j := by
    by_cases hj : (j : ℕ) = 0
    · exact ⟨⟨1, hp⟩, fun h ↦ by have hv : (1 : ℕ) = (j : ℕ) := congrArg Fin.val h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv : (0 : ℕ) = (j : ℕ) := congrArg Fin.val h; omega⟩
  linarith [Finset.sum_pos (fun x _ ↦ hγ x) ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩]

private lemma exists_piece_of_mem_Icc (hp : 1 < p) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃ j : Fin p, t ∈ Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  rcases eq_or_lt_of_le ht.2 with rfl | hlt1
  · refine ⟨⟨p - 1, by omega⟩, (div_le_one hp_pos).mpr (by exact_mod_cast (by omega : p - 1 ≤ p)),
      ?_⟩
    rw [show ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) by exact_mod_cast Nat.sub_add_cancel hp.le,
      div_self hp_pos.ne']
  · have hpt0 : 0 ≤ (p : ℝ) * t := mul_nonneg hp_pos.le ht.1
    have hpt1 : (p : ℝ) * t < (p : ℝ) := by simpa using mul_lt_mul_of_pos_left hlt1 hp_pos
    exact ⟨⟨⌊(p : ℝ) * t⌋₊, (Nat.floor_lt hpt0).mpr hpt1⟩, (div_le_iff₀' hp_pos).mpr
      (Nat.floor_le hpt0), (le_div_iff₀' hp_pos).mpr (Nat.lt_floor_add_one _).le⟩

private lemma paste_continuousOn_Icc {a : ℕ → ℝ} {f : ℝ → ℝ} (ha0 : ∀ m, a 0 ≤ a m)
    (hmono : ∀ m, a m ≤ a (m + 1)) (hstep : ∀ m, ContinuousOn f (Set.Icc (a m) (a (m + 1)))) :
    ∀ n, ContinuousOn f (Set.Icc (a 0) (a n))
  | 0 => by rw [Set.Icc_self]; exact continuousOn_singleton _ _
  | m + 1 => by
      rw [← Set.Icc_union_Icc_eq_Icc (ha0 m) (hmono m)]
      exact (paste_continuousOn_Icc ha0 hmono hstep m).union_of_isClosed (hstep m)
        isClosed_Icc isClosed_Icc

private lemma paste_pary_Icc (hp : 1 < p) {f : ℝ → ℝ}
    (hc : ∀ j : Fin p, ContinuousOn f (Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ))))
    (hm : ∀ j : Fin p, StrictMonoOn f (Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ)))) :
    ContinuousOn f (Set.Icc 0 1) ∧ StrictMonoOn f (Set.Icc 0 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  let a : ℕ → ℝ := fun m ↦ ((min m p : ℕ) : ℝ) / (p : ℝ)
  have ha0 : ∀ m, a 0 ≤ a m := fun m ↦ by
    dsimp [a]; rw [min_eq_left (Nat.zero_le p), Nat.cast_zero, zero_div]; positivity
  have hmono : ∀ m, a m ≤ a (m + 1) := fun m ↦ (div_le_div_iff_of_pos_right hp_pos).mpr
    (by exact_mod_cast min_le_min_right p (Nat.le_succ m))
  have h_step : ∀ m, ContinuousOn f (Set.Icc (a m) (a (m + 1))) ∧
      StrictMonoOn f (Set.Icc (a m) (a (m + 1))) := fun m ↦ by
    by_cases hlt : m < p
    · rw [show a m = ((⟨m, hlt⟩ : Fin p) : ℝ) / (p : ℝ) by dsimp [a]; rw [min_eq_left hlt.le],
        show a (m + 1) = (((⟨m, hlt⟩ : Fin p) : ℝ) + 1) / (p : ℝ) by
          dsimp [a]; rw [min_eq_left (Nat.succ_le_of_lt hlt)]; push_cast; rfl]
      exact ⟨hc ⟨m, hlt⟩, hm ⟨m, hlt⟩⟩
    · rw [show a m = 1 by dsimp [a]; rw [min_eq_right (le_of_not_gt hlt), div_self hp_pos.ne'],
        show a (m + 1) = 1 by dsimp [a]; rw [min_eq_right (by omega), div_self hp_pos.ne'],
        Set.Icc_self]
      exact ⟨continuousOn_singleton _ _, fun x hx y hy hxy ↦ by linarith [hx.symm, hy.symm]⟩
  have hsm : ∀ n, StrictMonoOn f (Set.Icc (a 0) (a n)) := by
    intro n; induction n with
    | zero => intro x hx y hy hxy; rw [Set.Icc_self] at hx hy; linarith [hx.symm, hy.symm]
    | succ m ih =>
      intro x hx y hy hxy
      by_cases hxm : x ≤ a m
      · by_cases hym : y ≤ a m
        · exact ih ⟨hx.1, hxm⟩ ⟨hy.1, hym⟩ hxy
        · exact lt_of_le_of_lt (ih.monotoneOn ⟨hx.1, hxm⟩ ⟨ha0 m, le_rfl⟩ hxm)
            ((h_step m).2 ⟨le_rfl, hmono m⟩ ⟨le_of_not_ge hym, hy.2⟩ (lt_of_not_ge hym))
      · exact (h_step m).2 ⟨le_of_not_ge hxm, (lt_of_lt_of_le hxy hy.2).le⟩
          ⟨((lt_of_not_ge hxm).trans hxy).le, hy.2⟩ hxy
  have hc_all := paste_continuousOn_Icc ha0 hmono (fun m ↦ (h_step m).1) p
  exact ⟨by simpa [a, div_self hp_pos.ne'] using hc_all,
    by simpa [a, div_self hp_pos.ne'] using hsm p⟩

/-- Piecewise affine `p`-ary iterates `φ_k : ℝ → ℝ` (clamped to `0` on `(-∞, 0]` and `1` on
`[1, ∞)`). -/
noncomputable def paryApprox (hp : 1 < p) (γ : Fin p → ℝ) : ℕ → ℝ → ℝ
  | 0, t => max 0 (min 1 t)
  | k + 1, t => if t ≤ 0 then 0 else if 1 ≤ t then 1 else
      let j' : Fin p := ⟨min ⌊(p : ℝ) * t⌋₊ (p - 1), by omega⟩
      (γ ⟨p - 1 - (j' : ℕ), by omega⟩ * paryApprox hp γ k ((p : ℝ) * t - (j' : ℝ)) +
          paryUpperSum γ (p - (j' : ℕ))) / paryWeightSum γ

/-- Base iterate `paryApprox hp γ 0 t = t` on `[0, 1]`. -/
theorem paryApprox_zero_of_mem_Icc (hp : 1 < p) (γ : Fin p → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    paryApprox hp γ 0 t = t := by simp [paryApprox, min_eq_right ht.2, max_eq_right ht.1]

/-- Endpoint evaluation `paryApprox hp γ k 0 = 0`. -/
@[simp, grind =] theorem paryApprox_zero_arg (hp : 1 < p) (γ : Fin p → ℝ) (k : ℕ) :
    paryApprox hp γ k 0 = 0 := by cases k <;> simp [paryApprox]

/-- Endpoint evaluation `paryApprox hp γ k 1 = 1`. -/
@[simp, grind =] theorem paryApprox_one_arg (hp : 1 < p) (γ : Fin p → ℝ) (k : ℕ) :
    paryApprox hp γ k 1 = 1 := by cases k <;> simp [paryApprox]

/-- Branch formula for `paryApprox hp γ (k + 1) t` on `[j / p, (j + 1) / p]`. -/
theorem paryApprox_succ_piece (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (k : ℕ) (j : Fin p)
    {t : ℝ} (ht : t ∈ Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ))) :
    paryApprox hp γ (k + 1) t =
      (γ ⟨p - 1 - (j : ℕ), by omega⟩ * paryApprox hp γ k ((p : ℝ) * t - (j : ℝ)) +
          paryUpperSum γ (p - (j : ℕ))) / paryWeightSum γ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hA_ne : paryWeightSum γ ≠ 0 := (paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ).ne'
  have hj_lt : (j : ℕ) < p := j.isLt
  by_cases ht0 : t = 0
  · subst ht0
    have hj0 : (j : ℕ) = 0 := by
      by_contra hne
      linarith [ht.1, div_pos (by exact_mod_cast Nat.pos_of_ne_zero hne : (0 : ℝ) < (j : ℝ)) hp_pos]
    simp [hj0]
  · have ht_pos : 0 < t := lt_of_le_of_ne (le_trans (by positivity) ht.1) (Ne.symm ht0)
    rcases eq_or_lt_of_le ht.2 with rfl | hlt_right
    · by_cases hjp : (j : ℕ) + 1 = p
      · have hstep := paryUpperSum_eq_add_succ γ (k := 0) (by omega)
        rw [paryUpperSum_zero] at hstep
        rw [show ((j : ℝ) + 1) / (p : ℝ) = 1 by
            rw [show (j : ℝ) + 1 = (p : ℝ) by exact_mod_cast hjp, div_self hp_ne],
          paryApprox_one_arg, show (p : ℝ) * 1 - (j : ℝ) = 1 by
            linarith [show (p : ℝ) = (j : ℝ) + 1 by exact_mod_cast hjp.symm],
          paryApprox_one_arg, mul_one, show p - (j : ℕ) = 1 by omega, eq_comm,
          div_eq_one_iff_eq hA_ne]
        simpa [show p - 1 - (j : ℕ) = 0 by omega] using hstep.symm
      · have ht_lt1 : ((j : ℝ) + 1) / (p : ℝ) < 1 :=
          (div_lt_one hp_pos).mpr (by exact_mod_cast (by omega : (j : ℕ) + 1 < p))
        have hfl : ⌊(p : ℝ) * (((j : ℝ) + 1) / (p : ℝ))⌋₊ = (j : ℕ) + 1 := by
          rw [mul_div_cancel₀ _ hp_ne, show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
            Nat.floor_natCast]
        simp only [paryApprox, not_le.mpr ht_pos, not_le.mpr ht_lt1, ↓reduceIte, hfl,
          min_eq_left (show (j : ℕ) + 1 ≤ p - 1 by omega)]
        rw [show (p : ℝ) * (((j : ℝ) + 1) / (p : ℝ)) - (((j : ℕ) + 1 : ℕ) : ℝ) = 0 by
            rw [mul_div_cancel₀ _ hp_ne]; push_cast; ring,
          show (p : ℝ) * (((j : ℝ) + 1) / (p : ℝ)) - (j : ℝ) = 1 by
            rw [mul_div_cancel₀ _ hp_ne]; ring,
          paryApprox_zero_arg, paryApprox_one_arg, mul_zero, zero_add, mul_one,
          show p - ((j : ℕ) + 1) = p - 1 - (j : ℕ) by omega]
        have hstep := paryUpperSum_eq_add_succ γ (k := p - 1 - (j : ℕ)) (by omega)
        rw [show p - 1 - (j : ℕ) + 1 = p - (j : ℕ) by omega] at hstep; rw [hstep]
    · have hfl : ⌊(p : ℝ) * t⌋₊ = (j : ℕ) := Nat.floor_eq_on_Ico (j : ℕ) ((p : ℝ) * t)
        ⟨(div_le_iff₀' hp_pos).mp ht.1, by simpa using (lt_div_iff₀' hp_pos).mp hlt_right⟩
      simp only [paryApprox, not_le.mpr ht_pos,
        not_le.mpr (lt_of_lt_of_le hlt_right ((div_le_one hp_pos).mpr (by exact_mod_cast hj_lt))),
        ↓reduceIte, hfl, min_eq_left (show (j : ℕ) ≤ p - 1 by omega)]

/-- Every iterate `paryApprox hp γ k` maps `[0, 1]` into `[0, 1]`. -/
theorem paryApprox_mem_Icc (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : paryApprox hp γ k t ∈ Set.Icc 0 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ
  induction k generalizing t with
  | zero => rwa [paryApprox_zero_of_mem_Icc hp γ ht]
  | succ k ih =>
    obtain ⟨j, ht_piece⟩ := exists_piece_of_mem_Icc hp ht
    have hih := ih (t := (p : ℝ) * t - (j : ℝ)) ⟨by linarith [(div_le_iff₀' hp_pos).mp ht_piece.1],
      by linarith [(le_div_iff₀' hp_pos).mp ht_piece.2]⟩
    rw [paryApprox_succ_piece hp hγ k j ht_piece]
    have hγ_pos : 0 < γ ⟨p - 1 - (j : ℕ), by omega⟩ := hγ _
    have hup_nonneg := paryUpperSum_nonneg (fun i ↦ (hγ i).le) (p - (j : ℕ))
    have hstep := paryUpperSum_eq_add_succ γ (k := p - 1 - (j : ℕ)) (by omega)
    rw [show p - 1 - (j : ℕ) + 1 = p - (j : ℕ) by omega] at hstep
    have hsum_le := hstep ▸ paryUpperSum_le_paryWeightSum (fun i ↦ (hγ i).le) (p - 1 - (j : ℕ))
    exact ⟨div_nonneg (by nlinarith [hih.1]) hA_pos.le,
      (div_le_one hA_pos).mpr (by nlinarith [hih.2])⟩

private lemma cont_and_mono_paryApprox (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (k : ℕ) :
    ContinuousOn (paryApprox hp γ k) (Set.Icc 0 1) ∧
      StrictMonoOn (paryApprox hp γ k) (Set.Icc 0 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ
  induction k with
  | zero =>
    exact ⟨continuousOn_id.congr fun t ht ↦ paryApprox_zero_of_mem_Icc hp γ ht, fun x hx y hy hxy ↦
      by rwa [paryApprox_zero_of_mem_Icc hp γ hx, paryApprox_zero_of_mem_Icc hp γ hy]⟩
  | succ k ih =>
    refine paste_pary_Icc hp (fun j ↦ ?_) (fun j x hx y hy hxy ↦ ?_)
    · have hmaps : Set.MapsTo (fun t : ℝ ↦ (p : ℝ) * t - (j : ℝ))
          (Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ))) (Set.Icc 0 1) :=
        fun _ ht ↦ ⟨by linarith [(div_le_iff₀' hp_pos).mp ht.1],
          by linarith [(le_div_iff₀' hp_pos).mp ht.2]⟩
      exact (((continuousOn_const.mul (ih.1.comp
        ((continuous_const.mul continuous_id).sub continuous_const).continuousOn hmaps)).add
          continuousOn_const).div_const _).congr fun t ht ↦ paryApprox_succ_piece hp hγ k j ht
    · rw [paryApprox_succ_piece hp hγ k j hx, paryApprox_succ_piece hp hγ k j hy]
      have hx' : (p : ℝ) * x - (j : ℝ) ∈ Set.Icc 0 1 :=
        ⟨by linarith [(div_le_iff₀' hp_pos).mp hx.1], by linarith [(le_div_iff₀' hp_pos).mp hx.2]⟩
      have hy' : (p : ℝ) * y - (j : ℝ) ∈ Set.Icc 0 1 :=
        ⟨by linarith [(div_le_iff₀' hp_pos).mp hy.1], by linarith [(le_div_iff₀' hp_pos).mp hy.2]⟩
      have hih := ih.2 hx' hy' (by nlinarith); have hγ_pos := hγ ⟨p - 1 - (j : ℕ), by omega⟩
      exact (div_lt_div_iff_of_pos_right hA_pos).mpr (by nlinarith)

/-- Continuity of `paryApprox hp γ k` on `[0, 1]`. -/
theorem continuousOn_paryApprox (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (k : ℕ) :
    ContinuousOn (paryApprox hp γ k) (Set.Icc 0 1) := (cont_and_mono_paryApprox hp hγ k).1

/-- Strict monotonicity of `paryApprox hp γ k` on `[0, 1]`. -/
theorem strictMonoOn_paryApprox (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (k : ℕ) :
    StrictMonoOn (paryApprox hp γ k) (Set.Icc 0 1) := (cont_and_mono_paryApprox hp hγ k).2

/-- Uniform contraction bound `|φ_{k+1}(t) - φ_k(t)| ≤ (max_j γ_j / A) ^ k` on `[0, 1]`. -/
theorem abs_paryApprox_succ_sub_le (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : |paryApprox hp γ (k + 1) t - paryApprox hp γ k t| ≤
      ((Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ γ) / paryWeightSum γ) ^ k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ
  induction k generalizing t with
  | zero =>
    rw [pow_zero]
    have h1 := paryApprox_mem_Icc hp hγ 1 ht
    have h0 := paryApprox_mem_Icc hp hγ 0 ht
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h0.1], by linarith [h0.2, h1.1]⟩
  | succ k ih =>
    obtain ⟨j, ht_piece⟩ := exists_piece_of_mem_Icc hp ht
    have hs : (p : ℝ) * t - (j : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by linarith [(div_le_iff₀' hp_pos).mp ht_piece.1],
        by linarith [(le_div_iff₀' hp_pos).mp ht_piece.2]⟩
    rw [paryApprox_succ_piece hp hγ (k + 1) j ht_piece, paryApprox_succ_piece hp hγ k j ht_piece]
    let i : Fin p := ⟨p - 1 - (j : ℕ), by omega⟩
    rw [show (γ i * paryApprox hp γ (k + 1) ((p : ℝ) * t - (j : ℝ)) +
          paryUpperSum γ (p - (j : ℕ))) / paryWeightSum γ -
        (γ i * paryApprox hp γ k ((p : ℝ) * t - (j : ℝ)) +
          paryUpperSum γ (p - (j : ℕ))) / paryWeightSum γ =
        (γ i / paryWeightSum γ) * (paryApprox hp γ (k + 1) ((p : ℝ) * t - (j : ℝ)) -
          paryApprox hp γ k ((p : ℝ) * t - (j : ℝ))) by ring,
      abs_mul, abs_of_pos (div_pos (hγ i) hA_pos), pow_succ']
    exact mul_le_mul
      ((div_le_div_iff_of_pos_right hA_pos).mpr (Finset.le_sup' γ (Finset.mem_univ i)))
      (ih hs) (abs_nonneg _)
      (div_nonneg (lt_of_lt_of_le (hγ i) (Finset.le_sup' γ (Finset.mem_univ i))).le hA_pos.le)

private lemma padic_shift_piece (hp : 1 < p) (N : ℕ) (b : ℕ → Fin p) :
    let s := ∑ j ∈ Finset.range N, (b (j + 1) : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)
    (∑ j ∈ Finset.range (N + 1), (b j : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) = ((b 0 : ℝ) + s) / (p : ℝ) ∧
      ((b 0 : ℝ) + s) / (p : ℝ) ∈ Set.Icc ((b 0 : ℝ) / (p : ℝ)) (((b 0 : ℝ) + 1) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  intro s
  have hs_eq : s = ∑ j ∈ Finset.range N, ofDigitsTerm (fun j ↦ b (j + 1)) j :=
    Finset.sum_congr rfl fun j _ ↦ by simp [ofDigitsTerm, inv_pow]
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hs_le1 : s ≤ 1 := hs_eq ▸
    (sum_ofDigitsTerm_le_ofDigits (fun j ↦ b (j + 1)) N).trans (ofDigits_le_one _)
  refine ⟨?_, (div_le_div_iff_of_pos_right hp_pos).mpr (by linarith),
    (div_le_div_iff_of_pos_right hp_pos).mpr (by linarith)⟩
  rw [Finset.sum_range_succ', zero_add, pow_one, div_eq_mul_inv, add_mul, mul_comm s]
  dsimp [s]; rw [Finset.mul_sum, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring

/-- Finite-digit closed formula for `paryApprox hp γ N` at `∑_{j < N} b j * p⁻¹ ^ (j + 1)`. -/
theorem paryApprox_padic_sum (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (N : ℕ)
    (b : ℕ → Fin p) : paryApprox hp γ N (∑ j ∈ Finset.range N, (b j : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) =
      ∑ j ∈ Finset.range N, (paryWeightSum γ)⁻¹ ^ (j + 1) * paryUpperSum γ (p - (b j : ℕ)) *
        ∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩ := by
  have hp_ne : (p : ℝ) ≠ 0 := (by exact_mod_cast Nat.zero_lt_of_lt hp : (0 : ℝ) < (p : ℝ)).ne'
  induction N generalizing b with
  | zero => simp
  | succ N ih =>
    obtain ⟨ht_eq, ht_piece⟩ := padic_shift_piece hp N b
    rw [ht_eq, paryApprox_succ_piece hp hγ N (b 0) ht_piece,
      show (p : ℝ) * (((b 0 : ℝ) + ∑ j ∈ Finset.range N, (b (j + 1) : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) /
        (p : ℝ)) - (b 0 : ℝ) = ∑ j ∈ Finset.range N, (b (j + 1) : ℝ) * (p : ℝ)⁻¹ ^ (j + 1) by
        rw [mul_div_cancel₀ _ hp_ne]; ring,
      ih (fun j ↦ b (j + 1)), Finset.sum_range_succ', zero_add, pow_one]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    rw [add_div, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ by rw [Finset.prod_range_succ', pow_succ']; ring)
      (by rw [div_eq_mul_inv, mul_comm])

/-- Limit scaling function `φ : ℝ → ℝ` on `[0, 1]` defined via its telescoping uniform series. -/
noncomputable def paryPhi (hp : 1 < p) (γ : Fin p → ℝ) (t : ℝ) : ℝ :=
  paryApprox hp γ 0 t + ∑' k : ℕ, (paryApprox hp γ (k + 1) t - paryApprox hp γ k t)

/-- Definitional expansion of `Real.paryPhi`. -/
theorem paryPhi_def (hp : 1 < p) (γ : Fin p → ℝ) (t : ℝ) : paryPhi hp γ t =
    paryApprox hp γ 0 t + ∑' k : ℕ, (paryApprox hp γ (k + 1) t - paryApprox hp γ k t) := rfl

private lemma max_div_paryWeightSum_bounds (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) :
    0 < (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ γ) / paryWeightSum γ ∧
      (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ γ) / paryWeightSum γ < 1 :=
  ⟨div_pos (lt_of_lt_of_le (hγ ⟨0, by omega⟩) (Finset.le_sup' γ (Finset.mem_univ ⟨0, by omega⟩)))
      (paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ),
   (div_lt_one (paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ)).mpr
      ((Finset.sup'_lt_iff _).mpr fun j _ ↦ lt_paryWeightSum hp hγ j)⟩

/-- Uniform convergence of `paryApprox hp γ k` to `paryPhi hp γ` on `[0, 1]`. -/
theorem tendstoUniformlyOn_paryApprox (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) :
    TendstoUniformlyOn (paryApprox hp γ) (paryPhi hp γ) atTop (Set.Icc 0 1) := by
  obtain ⟨hr0, hr1⟩ := max_div_paryWeightSum_bounds hp hγ
  have htsum := tendstoUniformlyOn_tsum_nat (summable_geometric_of_lt_one hr0.le hr1)
    (s := Set.Icc (0 : ℝ) 1) (f := fun k t ↦ paryApprox hp γ (k + 1) t - paryApprox hp γ k t)
    fun k t ht ↦ (Real.norm_eq_abs _).trans_le (abs_paryApprox_succ_sub_le hp hγ k ht)
  have htel : ∀ N t, paryApprox hp γ 0 t +
      ∑ k ∈ Finset.range N, (paryApprox hp γ (k + 1) t - paryApprox hp γ k t) =
        paryApprox hp γ N t := fun N t ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; ring
  rw [Metric.tendstoUniformlyOn_iff] at htsum ⊢
  intro ε hε; filter_upwards [htsum ε hε] with N hN t ht
  simpa [paryPhi_def, ← htel N t, dist_eq_norm] using hN t ht

/-- Pointwise convergence `paryApprox hp γ k t → paryPhi hp γ t` for every `t ∈ [0, 1]`. -/
theorem tendsto_paryApprox (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : Tendsto (fun k ↦ paryApprox hp γ k t) atTop (𝓝 (paryPhi hp γ t)) :=
  (tendstoUniformlyOn_paryApprox hp hγ).tendsto_at ht

/-- Endpoint evaluation `paryPhi hp γ 0 = 0`. -/
@[simp, grind =] theorem paryPhi_zero (hp : 1 < p) (γ : Fin p → ℝ) : paryPhi hp γ 0 = 0 := by
  simp [paryPhi_def]

/-- Endpoint evaluation `paryPhi hp γ 1 = 1`. -/
@[simp, grind =] theorem paryPhi_one (hp : 1 < p) (γ : Fin p → ℝ) : paryPhi hp γ 1 = 1 := by
  simp [paryPhi_def]

/-- `paryPhi hp γ` maps `[0, 1]` into `[0, 1]`. -/
theorem paryPhi_mem_Icc (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : paryPhi hp γ t ∈ Set.Icc 0 1 :=
  ⟨ge_of_tendsto' (tendsto_paryApprox hp hγ ht) fun k ↦ (paryApprox_mem_Icc hp hγ k ht).1,
   le_of_tendsto' (tendsto_paryApprox hp hγ ht) fun k ↦ (paryApprox_mem_Icc hp hγ k ht).2⟩

/-- Continuity of `paryPhi hp γ` on `[0, 1]`. -/
theorem continuousOn_paryPhi (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) :
    ContinuousOn (paryPhi hp γ) (Set.Icc 0 1) :=
  (tendstoUniformlyOn_paryApprox hp hγ).continuousOn
    (Frequently.of_forall fun k ↦ continuousOn_paryApprox hp hγ k)

/-- Weak monotonicity of `paryPhi hp γ` on `[0, 1]`. -/
theorem monotoneOn_paryPhi (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) :
    MonotoneOn (paryPhi hp γ) (Set.Icc 0 1) :=
  fun _ hx _ hy hxy ↦ le_of_tendsto_of_tendsto (tendsto_paryApprox hp hγ hx)
    (tendsto_paryApprox hp hγ hy)
    (Eventually.of_forall fun k ↦ (strictMonoOn_paryApprox hp hγ k).monotoneOn hx hy hxy)

/-- The `p`-branch affine functional equation satisfied by `paryPhi hp γ` on
`[j / p, (j + 1) / p]`. -/
theorem paryPhi_piece (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (j : Fin p) {t : ℝ}
    (ht : t ∈ Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ))) :
    paryPhi hp γ t =
      (γ ⟨p - 1 - (j : ℕ), by omega⟩ * paryPhi hp γ ((p : ℝ) * t - (j : ℝ)) +
          paryUpperSum γ (p - (j : ℕ))) / paryWeightSum γ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have ht_Icc : t ∈ Set.Icc 0 1 :=
    ⟨le_trans (by positivity) ht.1, ht.2.trans ((div_le_one hp_pos).mpr (by exact_mod_cast j.isLt))⟩
  have hs_Icc : (p : ℝ) * t - (j : ℝ) ∈ Set.Icc 0 1 :=
    ⟨by linarith [(div_le_iff₀' hp_pos).mp ht.1], by linarith [(le_div_iff₀' hp_pos).mp ht.2]⟩
  have h_lhs : Tendsto (fun k ↦ paryApprox hp γ (k + 1) t) atTop (𝓝 (paryPhi hp γ t)) :=
    (tendsto_paryApprox hp hγ ht_Icc).comp (tendsto_add_atTop_nat 1)
  have h_rhs := (((tendsto_paryApprox hp hγ hs_Icc).const_mul (γ ⟨p - 1 - (j : ℕ), by omega⟩)
    ).add_const (paryUpperSum γ (p - (j : ℕ)))).div_const (paryWeightSum γ)
  rw [show (fun k ↦ paryApprox hp γ (k + 1) t) = _ from
    funext fun k ↦ paryApprox_succ_piece hp hγ k j ht] at h_lhs
  exact tendsto_nhds_unique h_lhs h_rhs

/-- Uniqueness of `paryPhi hp γ` among bounded solutions of the `p`-branch functional equation. -/
theorem paryPhi_eq_of_functional_eq (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) {ψ : ℝ → ℝ}
    (hbdd : BddAbove ((fun t ↦ |ψ t - paryPhi hp γ t|) '' Set.Icc 0 1))
    (hfe : ∀ (j : Fin p) {t : ℝ},
      t ∈ Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ)) →
      ψ t = (γ ⟨p - 1 - (j : ℕ), by omega⟩ * ψ ((p : ℝ) * t - (j : ℝ)) +
          paryUpperSum γ (p - (j : ℕ))) / paryWeightSum γ) :
    Set.EqOn ψ (paryPhi hp γ) (Set.Icc 0 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ
  obtain ⟨hr0, hr1⟩ := max_div_paryWeightSum_bounds hp hγ
  let S : Set ℝ := (fun t ↦ |ψ t - paryPhi hp γ t|) '' Set.Icc 0 1
  let M : ℝ := sSup S
  have hne : S.Nonempty := ⟨|ψ 0 - paryPhi hp γ 0|, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  let r : ℝ := (Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ γ) / paryWeightSum γ
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ψ t - paryPhi hp γ t| ≤ r * M := fun t ht ↦ by
    obtain ⟨j, ht_piece⟩ := exists_piece_of_mem_Icc hp ht
    have hs : (p : ℝ) * t - (j : ℝ) ∈ Set.Icc 0 1 :=
      ⟨by linarith [(div_le_iff₀' hp_pos).mp ht_piece.1],
        by linarith [(le_div_iff₀' hp_pos).mp ht_piece.2]⟩
    rw [hfe j ht_piece, paryPhi_piece hp hγ j ht_piece]
    let i : Fin p := ⟨p - 1 - (j : ℕ), by omega⟩
    rw [show (γ i * ψ ((p : ℝ) * t - (j : ℝ)) + paryUpperSum γ (p - (j : ℕ))) / paryWeightSum γ -
          (γ i * paryPhi hp γ ((p : ℝ) * t - (j : ℝ)) + paryUpperSum γ (p - (j : ℕ))) /
            paryWeightSum γ = (γ i / paryWeightSum γ) *
            (ψ ((p : ℝ) * t - (j : ℝ)) - paryPhi hp γ ((p : ℝ) * t - (j : ℝ))) by ring,
      abs_mul, abs_of_pos (div_pos (hγ i) hA_pos)]
    exact mul_le_mul
      ((div_le_div_iff_of_pos_right hA_pos).mpr (Finset.le_sup' γ (Finset.mem_univ i)))
      (le_csSup hbdd ⟨_, hs, rfl⟩) (abs_nonneg _) hr0.le
  have hM_zero : M = 0 := by nlinarith [hr1, csSup_le hne (forall_mem_image.mpr hbound)]
  exact fun t ht ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hM_zero ▸ le_csSup hbdd ⟨t, ht, rfl⟩))

/-- For any finite `p`-adic sum of length `M` and `N ≥ M`, `paryPhi` agrees with `paryApprox N`. -/
theorem paryPhi_eq_paryApprox_of_padic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {M N : ℕ} (hMN : M ≤ N) (b : ℕ → Fin p) :
    paryPhi hp γ (∑ j ∈ Finset.range M, (b j : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) =
      paryApprox hp γ N (∑ j ∈ Finset.range M, (b j : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) := by
  have hp_ne : (p : ℝ) ≠ 0 := (by exact_mod_cast Nat.zero_lt_of_lt hp : (0 : ℝ) < (p : ℝ)).ne'
  induction M generalizing N b with
  | zero => simp
  | succ M ih =>
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨ht_eq, ht_piece⟩ := padic_shift_piece hp M b
    have hih := ih (N := N') (by omega) (fun j ↦ b (j + 1))
    rw [ht_eq, paryPhi_piece hp hγ (b 0) ht_piece, paryApprox_succ_piece hp hγ N' (b 0) ht_piece,
      show (p : ℝ) * (((b 0 : ℝ) + ∑ j ∈ Finset.range M, (b (j + 1) : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)) /
        (p : ℝ)) - (b 0 : ℝ) = ∑ j ∈ Finset.range M, (b (j + 1) : ℝ) * (p : ℝ)⁻¹ ^ (j + 1) by
        rw [mul_div_cancel₀ _ hp_ne]; ring, hih]

/-- Summability of the explicit radix series for `paryPhi hp γ (Real.ofDigits b)`. -/
theorem summable_paryPhi_series (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (b : ℕ → Fin p) :
    Summable (fun j : ℕ ↦ (paryWeightSum γ)⁻¹ ^ (j + 1) * paryUpperSum γ (p - (b j : ℕ)) *
      ∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩) := by
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos (Nat.zero_lt_of_lt hp) hγ
  obtain ⟨hr0, hr1⟩ := max_div_paryWeightSum_bounds hp hγ
  let M : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ γ
  refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
    (summable_geometric_of_lt_one hr0.le hr1)
  · have := paryUpperSum_nonneg (fun i ↦ (hγ i).le) (p - (b j : ℕ))
    have : 0 ≤ ∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩ :=
      Finset.prod_nonneg fun _ _ ↦ (hγ _).le
    positivity
  · have hup_le := paryUpperSum_le_paryWeightSum (fun i ↦ (hγ i).le) (p - (b j : ℕ))
    have hpr_le : (∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩) ≤
        M ^ j := by
      calc (∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩)
        _ ≤ ∏ _i ∈ Finset.range j, M :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (hγ _).le)
            fun _ _ ↦ Finset.le_sup' γ (Finset.mem_univ _)
        _ = M ^ j := by simp
    calc (paryWeightSum γ)⁻¹ ^ (j + 1) * paryUpperSum γ (p - (b j : ℕ)) *
          ∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩
      _ ≤ (paryWeightSum γ)⁻¹ ^ (j + 1) * paryWeightSum γ * M ^ j :=
          mul_le_mul (mul_le_mul_of_nonneg_left hup_le (by positivity)) hpr_le
            (Finset.prod_nonneg fun _ _ ↦ (hγ _).le) (by positivity)
      _ = (M / paryWeightSum γ) ^ j := by
          rw [pow_succ, mul_assoc ((paryWeightSum γ)⁻¹ ^ j), inv_mul_cancel₀ hA_pos.ne', mul_one,
            div_pow, inv_pow, div_eq_inv_mul]

/-- Explicit radix series representation of `paryPhi hp γ (Real.ofDigits b)` for an **arbitrary**
digit stream `b : ℕ → Fin p` (including both proper and improper expansions). -/
theorem paryPhi_ofDigits (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (b : ℕ → Fin p) :
    paryPhi hp γ (ofDigits b) =
      ∑' j : ℕ, (paryWeightSum γ)⁻¹ ^ (j + 1) * paryUpperSum γ (p - (b j : ℕ)) *
        ∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩ := by
  let x : ℕ → ℝ := fun N ↦ ∑ j ∈ Finset.range N, (b j : ℝ) * (p : ℝ)⁻¹ ^ (j + 1)
  have hx_eq : ∀ N, x N = ∑ j ∈ Finset.range N, ofDigitsTerm b j := fun N ↦
    Finset.sum_congr rfl fun j _ ↦ by rw [ofDigitsTerm, inv_pow]
  have hx_Icc : ∀ N, x N ∈ Set.Icc 0 1 := fun N ↦ ⟨Finset.sum_nonneg fun _ _ ↦ by positivity,
    (hx_eq N) ▸ (sum_ofDigitsTerm_le_ofDigits b N).trans (ofDigits_le_one b)⟩
  have hx_tendsto : Tendsto x atTop (𝓝 (ofDigits b)) :=
    (funext hx_eq) ▸ summable_ofDigitsTerm.hasSum.tendsto_sum_nat
  have hphi_tendsto : Tendsto (fun N ↦ paryPhi hp γ (x N)) atTop (𝓝 (paryPhi hp γ (ofDigits b))) :=
    ((continuousOn_paryPhi hp hγ).continuousWithinAt ⟨ofDigits_nonneg b, ofDigits_le_one b⟩
      ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
        (Eventually.of_forall hx_Icc))
  have hval : ∀ N, paryPhi hp γ (x N) = ∑ j ∈ Finset.range N,
      (paryWeightSum γ)⁻¹ ^ (j + 1) * paryUpperSum γ (p - (b j : ℕ)) *
        ∏ i ∈ Finset.range j, γ ⟨p - 1 - (b i : ℕ), by have := (b i).isLt; omega⟩ := fun N ↦ by
    rw [paryPhi_eq_paryApprox_of_padic hp hγ le_rfl b, paryApprox_padic_sum hp hγ N b]
  simp_rw [hval] at hphi_tendsto
  exact tendsto_nhds_unique hphi_tendsto (summable_paryPhi_series hp hγ b).hasSum.tendsto_sum_nat

private lemma exists_padic_sum_of_lt (hp : 1 < p) (N m : ℕ) (hm : m < p ^ N) :
    ∃ b : ℕ → Fin p,
      (m : ℝ) / (p : ℝ) ^ N = ∑ j ∈ Finset.range N, (b j : ℝ) * (p : ℝ)⁻¹ ^ (j + 1) := by
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  let x : ℝ := (m : ℝ) / (p : ℝ) ^ N
  have hx_eq := ofDigits_digits hp (x := x)
    ⟨by positivity, (div_lt_one (pow_pos hp_pos N)).mpr (by exact_mod_cast hm)⟩
  rw [ofDigits_eq_sum_add_ofDigits (digits x p) N] at hx_eq
  have htail : ofDigits (fun i ↦ digits x p (i + N)) = 0 := by
    rw [ofDigits_eq_zero_iff]; intro n
    have hmul : x * (p : ℝ) ^ (n + N + 1) = ((m * p ^ (n + 1) : ℕ) : ℝ) := by
      dsimp [x]; rw [show n + N + 1 = N + (n + 1) by omega, pow_add, div_mul_eq_mul_div,
        mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero N hp_pos.ne')]; push_cast; ring
    dsimp [digits]; rw [hmul, Nat.floor_natCast]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)
  refine ⟨digits x p, ?_⟩
  rw [htail, mul_zero, add_zero] at hx_eq; dsimp [x] at hx_eq; rw [← hx_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [ofDigitsTerm]; rw [inv_pow]

/-- Strict monotonicity of `paryPhi hp γ` on `[0, 1]`. -/
theorem strictMonoOn_paryPhi (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) :
    StrictMonoOn (paryPhi hp γ) (Set.Icc 0 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  intro s₁ hs₁ s₂ hs₂ hlt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (s₂ - s₁) / 2 by linarith)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp : (1 : ℝ) < (p : ℝ)))
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos hp_pos N
  have hgap : (2 : ℝ) < (p : ℝ) ^ N * (s₂ - s₁) := by
    rw [inv_pow] at hN; have hne : (p : ℝ) ^ N ≠ 0 := hpow_pos.ne'
    have hmul := mul_lt_mul_of_pos_left hN (mul_pos two_pos hpow_pos)
    linarith [show 2 * (p : ℝ) ^ N * ((p : ℝ) ^ N)⁻¹ = 2 by field_simp,
      show 2 * (p : ℝ) ^ N * ((s₂ - s₁) / 2) = (p : ℝ) ^ N * (s₂ - s₁) by ring]
  let m : ℕ := ⌊(p : ℝ) ^ N * s₁⌋₊ + 1
  have hm_gt : (p : ℝ) ^ N * s₁ < (m : ℝ) := by dsimp [m]; push_cast; exact Nat.lt_floor_add_one _
  have hm1_lt : (m : ℝ) + 1 < (p : ℝ) ^ N * s₂ := by
    have : (m : ℝ) - 1 ≤ (p : ℝ) ^ N * s₁ := by
      dsimp [m]; push_cast; simp [Nat.floor_le (mul_nonneg hpow_pos.le hs₁.1)]
    linarith
  have hm1_le_pow : m + 1 ≤ p ^ N := by
    have hreal : ((m + 1 : ℕ) : ℝ) < ((p ^ N + 1 : ℕ) : ℝ) := by
      push_cast; linarith [mul_le_mul_of_nonneg_left hs₂.2 hpow_pos.le]
    have := Nat.cast_lt.mp hreal; omega
  let t₁ : ℝ := (m : ℝ) / (p : ℝ) ^ N; let t₂ : ℝ := ((m + 1 : ℕ) : ℝ) / (p : ℝ) ^ N
  have hs₁_lt : s₁ < t₁ := (lt_div_iff₀' hpow_pos).mpr hm_gt
  have ht₂_lt : t₂ < s₂ := (div_lt_iff₀' hpow_pos).mpr (by push_cast; exact hm1_lt)
  have ht₁_lt_t₂ : t₁ < t₂ :=
    (div_lt_div_iff_of_pos_right hpow_pos).mpr (by exact_mod_cast lt_add_one m)
  have ht₁_Icc : t₁ ∈ Set.Icc 0 1 :=
    ⟨hs₁.1.trans hs₁_lt.le, (ht₁_lt_t₂.trans ht₂_lt).le.trans hs₂.2⟩
  have ht₂_Icc : t₂ ∈ Set.Icc 0 1 := ⟨ht₁_Icc.1.trans ht₁_lt_t₂.le, ht₂_lt.le.trans hs₂.2⟩
  obtain ⟨b₁, hb₁⟩ := exists_padic_sum_of_lt hp N m (by omega)
  have hφ_t₁ : paryPhi hp γ t₁ = paryApprox hp γ N t₁ := by
    dsimp [t₁]; rw [hb₁, paryPhi_eq_paryApprox_of_padic hp hγ le_rfl b₁]
  have hφ_t₂ : paryPhi hp γ t₂ = paryApprox hp γ N t₂ := by
    rcases lt_or_eq_of_le hm1_le_pow with hlt_pow | heq_pow
    · obtain ⟨b₂, hb₂⟩ := exists_padic_sum_of_lt hp N (m + 1) hlt_pow
      dsimp [t₂]; rw [hb₂, paryPhi_eq_paryApprox_of_padic hp hγ le_rfl b₂]
    · rw [show t₂ = 1 by dsimp [t₂]; rw [show ((m + 1 : ℕ) : ℝ) = (p : ℝ) ^ N by
        exact_mod_cast heq_pow, div_self hpow_pos.ne'], paryPhi_one, paryApprox_one_arg]
  exact (monotoneOn_paryPhi hp hγ hs₁ ht₁_Icc hs₁_lt.le).trans_lt
    ((hφ_t₁.trans_lt (strictMonoOn_paryApprox hp hγ N ht₁_Icc ht₂_Icc ht₁_lt_t₂)).trans_le
      (hφ_t₂.symm.trans_le (monotoneOn_paryPhi hp hγ ht₂_Icc hs₂ ht₂_lt.le)))

end WeightsAndIterates

section RecurrenceAndPeriodic

variable {p : ℕ}

/-- Predicate stating that `f n = ∑ j : Fin p, γ j * f ((n + j) / p)` for all `n ≥ p`. -/
def IsParyRecurrence (p : ℕ) (γ : Fin p → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ n ≥ p, f n = ∑ j : Fin p, γ j * f ((n + (j : ℕ)) / p)

/-- Definitional expansion of `Real.IsParyRecurrence`. -/
theorem isParyRecurrence_def (p : ℕ) (γ : Fin p → ℝ) (f : ℕ → ℝ) :
    IsParyRecurrence p γ f = ∀ n ≥ p, f n = ∑ j : Fin p, γ j * f ((n + (j : ℕ)) / p) := rfl

/-- Equivalence form of `Real.IsParyRecurrence`. -/
@[simp, grind =] theorem isParyRecurrence_iff {γ : Fin p → ℝ} {f : ℕ → ℝ} :
    IsParyRecurrence p γ f ↔ ∀ n ≥ p, f n = ∑ j : Fin p, γ j * f ((n + (j : ℕ)) / p) := Iff.rfl

/-- Predicate stating that `f j = paryUpperSum γ (p - j)` for `1 ≤ j < p`. -/
def HasParyInitialValues (p : ℕ) (γ : Fin p → ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j < p → f j = paryUpperSum γ (p - j)

/-- Definitional expansion of `Real.HasParyInitialValues`. -/
theorem hasParyInitialValues_def (p : ℕ) (γ : Fin p → ℝ) (f : ℕ → ℝ) :
    HasParyInitialValues p γ f = ∀ j : ℕ, 1 ≤ j → j < p → f j = paryUpperSum γ (p - j) := rfl

/-- Equivalence form of `Real.HasParyInitialValues`. -/
@[simp, grind =] theorem hasParyInitialValues_iff {γ : Fin p → ℝ} {f : ℕ → ℝ} :
    HasParyInitialValues p γ f ↔ ∀ j : ℕ, 1 ≤ j → j < p → f j = paryUpperSum γ (p - j) := Iff.rfl

/-- Continuous `φ`-interpolated real extension
`F(x) = (1 - φ({x})) * f ⌊x⌋₊ + φ({x}) * f (⌊x⌋₊ + 1)` of `f : ℕ → ℝ`. -/
noncomputable def paryRealExt (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 - paryPhi hp γ (Int.fract x)) * f ⌊x⌋₊ + paryPhi hp γ (Int.fract x) * f (⌊x⌋₊ + 1)

/-- Definitional expansion of `Real.paryRealExt`. -/
theorem paryRealExt_def (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (x : ℝ) : paryRealExt hp γ f x =
    (1 - paryPhi hp γ (Int.fract x)) * f ⌊x⌋₊ + paryPhi hp γ (Int.fract x) * f (⌊x⌋₊ + 1) := rfl

private lemma natFloor_add_fract {x : ℝ} (hx : 0 ≤ x) : (⌊x⌋₊ : ℝ) + Int.fract x = x := by
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hx,
    by exact_mod_cast Nat.lt_floor_add_one x⟩, Int.cast_natCast, add_sub_cancel]

/-- Exact agreement `paryRealExt hp γ f (n : ℝ) = f n` at natural numbers. -/
@[simp, grind =] theorem paryRealExt_natCast (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (n : ℕ) :
    paryRealExt hp γ f (n : ℝ) = f n := by
  have hfr : Int.fract (n : ℝ) = 0 := by rw [← Int.cast_natCast n]; exact Int.fract_intCast (n : ℤ)
  simp [paryRealExt_def, hfr]

/-- Interpolation formula `paryRealExt hp γ f (n + t) = (1 - φ t) * f n + φ t * f (n + 1)` for
`n : ℕ` and `t ∈ [0, 1]`. -/
theorem paryRealExt_natCast_add (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) :
    paryRealExt hp γ f ((n : ℝ) + t) = (1 - paryPhi hp γ t) * f n + paryPhi hp γ t * f (n + 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt1
  · rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, paryRealExt_natCast, paryPhi_one]
    ring
  · have hfr : Int.fract ((n : ℝ) + t) = t := by
      rw [add_comm, ← Int.cast_natCast n, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨ht.1, hlt1⟩]
    simp [paryRealExt_def, hfr,
      Nat.floor_eq_on_Ico n ((n : ℝ) + t) ⟨by linarith [ht.1], by linarith⟩]

/-- Continuity of `paryRealExt hp γ f` on `[1, ∞)`. -/
theorem continuousOn_paryRealExt (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) (f : ℕ → ℝ) :
    ContinuousOn (paryRealExt hp γ f) (Set.Ici 1) := by
  have hunit : ∀ n : ℕ, ContinuousOn (paryRealExt hp γ f) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro n; push_cast
    have hmaps : Set.MapsTo (fun x : ℝ ↦ x - (n : ℝ))
        (Set.Icc (n : ℝ) ((n : ℝ) + 1)) (Set.Icc 0 1) :=
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hphi := (continuousOn_paryPhi hp hγ).comp
      (continuous_id.sub continuous_const).continuousOn hmaps
    exact (((continuousOn_const.sub hphi).mul continuousOn_const).add
      (hphi.mul continuousOn_const)).congr fun x hx ↦ by
        simpa [add_sub_cancel] using paryRealExt_natCast_add hp γ f n (hmaps hx)
  have hcover := paste_continuousOn_Icc (a := fun n : ℕ ↦ (n : ℝ)) (fun m ↦ by simp)
    (fun m ↦ by exact_mod_cast Nat.le_succ m) hunit
  intro x hx; let N : ℕ := ⌊x⌋₊ + 1
  have hx0 : 0 ≤ x := le_trans zero_le_one hx
  have hx_lt : x < (N : ℝ) := by dsimp [N]; push_cast; exact Nat.lt_floor_add_one x
  have hcN : ContinuousOn (paryRealExt hp γ f) (Set.Icc 0 (N : ℝ)) := by simpa using hcover N
  exact (hcN.continuousWithinAt ⟨hx0, hx_lt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio (N : ℝ), isOpen_Iio, hx_lt, fun _ ⟨hy_lt, hy1⟩ ↦ ⟨le_trans zero_le_one hy1, hy_lt.le⟩⟩)

/-- Discrete two-term reduction `f (p * n + j) = A_{p - j}^- * f n + A_{p - j}^+ * f (n + 1)` for
`1 ≤ n` and `j ≤ p` when `p > 0` and `IsParyRecurrence p γ f` holds. -/
theorem IsParyRecurrence.apply_mul_add (hp0 : 0 < p) {γ : Fin p → ℝ} {f : ℕ → ℝ}
    (hf : IsParyRecurrence p γ f) {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ p) :
    f (p * n + j) = paryLowerSum γ (p - j) * f n + paryUpperSum γ (p - j) * f (n + 1) := by
  rcases lt_or_eq_of_le hj with hlt | heq
  · rw [hf (p * n + j) (by have := Nat.mul_le_mul_left p hn; omega), paryLowerSum_def,
      paryUpperSum_def, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < p := i.isLt
    by_cases hij : (i : ℕ) < p - j
    · simp [hij, not_le_of_gt hij, show (p * n + j + (i : ℕ)) / p = n by
        rw [Nat.add_assoc, Nat.mul_add_div hp0,
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]]
    · simp [hij, le_of_not_gt hij, show (p * n + j + (i : ℕ)) / p = n + 1 by
        rw [show p * n + j + (i : ℕ) = p * (n + 1) + (j + (i : ℕ) - p) by
          calc p * n + j + (i : ℕ) = p * n + (p + (j + (i : ℕ) - p)) := by omega
            _ = p * (n + 1) + (j + (i : ℕ) - p) := by ring,
          Nat.mul_add_div hp0, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]]
  · subst j
    rw [show p * n + p = p * (n + 1) by ring, Nat.sub_self, paryLowerSum_zero, zero_mul, zero_add,
      paryUpperSum_zero, hf (p * (n + 1)) (le_mul_of_one_le_right (Nat.zero_le p) (by omega)),
      paryWeightSum_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.mul_add_div hp0, Nat.div_eq_zero_iff.mpr (Or.inr i.isLt), add_zero]

/-- Exact multiplicative homogeneity `paryRealExt hp γ f x = A * paryRealExt hp γ f (x / p)` for
all real `x ≥ p` under `IsParyRecurrence p γ f`. -/
theorem paryRealExt_eq_mul_div (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) {f : ℕ → ℝ}
    (hf : IsParyRecurrence p γ f) {x : ℝ} (hx : (p : ℝ) ≤ x) :
    paryRealExt hp γ f x = paryWeightSum γ * paryRealExt hp γ f (x / (p : ℝ)) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hA_ne : paryWeightSum γ ≠ 0 := (paryWeightSum_pos hp0 hγ).ne'
  have hx0 : 0 ≤ x := le_trans hp_pos.le hx
  let m : ℕ := ⌊x⌋₊; have hm_ge : p ≤ m := (Nat.le_floor_iff hx0).mpr hx
  let n : ℕ := m / p; let j_nat : ℕ := m % p
  have hn1 : 1 ≤ n := (Nat.le_div_iff_mul_le hp0).mpr (by omega)
  have hj_lt : j_nat < p := Nat.mod_lt m hp0
  let j : Fin p := ⟨j_nat, hj_lt⟩; let u : ℝ := Int.fract x
  have hm_eq : m = p * n + j_nat := (Nat.div_add_mod m p).symm
  have hx_eq : x = (m : ℝ) + u := (natFloor_add_fract hx0).symm
  let s : ℝ := ((j : ℝ) + u) / (p : ℝ)
  have hs_piece : s ∈ Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ)) :=
    ⟨(div_le_div_iff_of_pos_right hp_pos).mpr (by linarith [Int.fract_nonneg x]),
     (div_le_div_iff_of_pos_right hp_pos).mpr (by linarith [(Int.fract_lt_one x).le])⟩
  have hs_Icc : s ∈ Set.Icc 0 1 := ⟨le_trans (by positivity) hs_piece.1,
    hs_piece.2.trans ((div_le_one hp_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hj_lt))⟩
  have hx_div : x / (p : ℝ) = (n : ℝ) + s := by
    rw [hx_eq, hm_eq]; dsimp [s, j]; push_cast
    rw [eq_comm, add_div_eq_mul_add_div _ _ hp_ne, mul_comm (n : ℝ) (p : ℝ), add_assoc]
  have hfe := paryPhi_piece hp hγ j hs_piece
  rw [show (p : ℝ) * s - (j : ℝ) = u by dsimp [s]; rw [mul_div_cancel₀ _ hp_ne]; ring,
    eq_div_iff hA_ne] at hfe
  have hf0 := hf.apply_mul_add hp0 hn1 hj_lt.le
  have hf1 := hf.apply_mul_add hp0 hn1 (Nat.succ_le_of_lt hj_lt)
  have hstep_up := paryUpperSum_eq_add_succ γ (k := p - 1 - j_nat) (by omega)
  rw [show p - 1 - j_nat + 1 = p - j_nat by omega] at hstep_up
  rw [show p - (j_nat + 1) = p - 1 - j_nat by omega] at hf1
  rw [show paryRealExt hp γ f x =
      (1 - paryPhi hp γ u) * f (p * n + j_nat) + paryPhi hp γ u * f (p * n + (j_nat + 1)) by
        rw [paryRealExt_def, show ⌊x⌋₊ = p * n + j_nat from hm_eq,
          show p * n + j_nat + 1 = p * n + (j_nat + 1) by omega],
    hx_div, paryRealExt_natCast_add hp γ f n hs_Icc, hf0, hf1]
  dsimp [j] at hfe
  linear_combination (f (n + 1) - f n) * hfe.symm +
    f n * paryLowerSum_add_paryUpperSum γ (p - j_nat)
    + (paryPhi hp γ u * f n) * ((paryLowerSum_add_paryUpperSum γ (p - 1 - j_nat)).trans
      (paryLowerSum_add_paryUpperSum γ (p - j_nat)).symm)
    + (paryPhi hp γ u * (f (n + 1) - f n)) * hstep_up

/-- Periodic oscillation profile `𝒫(t) = A ^ (-{t}) * F(p ^ {t})` of a `p`-ary recurrence. -/
noncomputable def paryPeriodic (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  (paryWeightSum γ) ^ (-Int.fract t) * paryRealExt hp γ f ((p : ℝ) ^ Int.fract t)

/-- Definitional expansion of `Real.paryPeriodic`. -/
theorem paryPeriodic_def (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (t : ℝ) : paryPeriodic hp γ f t =
    (paryWeightSum γ) ^ (-Int.fract t) * paryRealExt hp γ f ((p : ℝ) ^ Int.fract t) := rfl

/-- Integer evaluation `paryPeriodic hp γ f (m : ℝ) = f 1`. -/
@[simp, grind =] theorem paryPeriodic_intCast (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (m : ℤ) :
    paryPeriodic hp γ f (m : ℝ) = f 1 := by
  rw [paryPeriodic_def, Int.fract_intCast, neg_zero, rpow_zero, one_mul, rpow_zero]
  simpa using paryRealExt_natCast hp γ f 1

/-- Zero evaluation `paryPeriodic hp γ f 0 = f 1`. -/
@[simp, grind =] theorem paryPeriodic_zero (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) :
    paryPeriodic hp γ f 0 = f 1 := by simpa using paryPeriodic_intCast hp γ f 0

/-- `paryPeriodic hp γ f` is `1`-periodic on `ℝ`. -/
theorem periodic_paryPeriodic (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) :
    Function.Periodic (paryPeriodic hp γ f) 1 := fun t ↦ by
  simp [paryPeriodic_def, Int.fract_add_one]

/-- Continuity of `paryPeriodic hp γ f` on all of `ℝ` under `IsParyRecurrence p γ f`. -/
theorem continuous_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) {f : ℕ → ℝ}
    (hf : IsParyRecurrence p γ f) : Continuous (paryPeriodic hp γ f) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos hp0 hγ
  let g : ℝ → ℝ := fun u ↦ (paryWeightSum γ) ^ (-u) * paryRealExt hp γ f ((p : ℝ) ^ u)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (((continuous_const_rpow hA_pos.ne').comp continuous_neg).continuousOn).mul
      ((continuousOn_paryRealExt hp hγ f).comp (continuous_const_rpow hp_pos.ne').continuousOn
        fun _ hu ↦ one_le_rpow hp_gt1.le hu.1)
  have hg_end : g 1 = g 0 := by
    dsimp [g]; rw [neg_zero, rpow_zero, one_mul, rpow_zero, rpow_one, rpow_neg hA_pos.le, rpow_one,
      paryRealExt_eq_mul_div hp hγ hf le_rfl, div_self hp_pos.ne', inv_mul_cancel_left₀ hA_pos.ne']
  have hunit : ∀ m : ℤ, ContinuousOn (paryPeriodic hp γ f) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m
    have hmaps : Set.MapsTo (fun t : ℝ ↦ t - (m : ℝ))
        (Set.Icc (m : ℝ) ((m : ℝ) + 1)) (Set.Icc 0 1) :=
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (hg_cont.comp (continuous_id.sub continuous_const).continuousOn hmaps).congr
      fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · simp only [Function.comp_apply, Pi.sub_apply, id_eq, add_sub_cancel_left]
      rw [hg_end, show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, paryPeriodic_intCast]
      dsimp [g]; rw [neg_zero, rpow_zero, one_mul, rpow_zero]
      simpa using (paryRealExt_natCast hp γ f 1).symm
    · have hfr : Int.fract t = t - (m : ℝ) := by
        rw [show t = (t - (m : ℝ)) + (m : ℝ) by ring, Int.fract_add_intCast, add_sub_cancel_right,
          Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith⟩]
      simp [paryPeriodic_def, g, hfr]
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let m : ℤ := ⌊t⌋
  have hleft : ContinuousOn (paryPeriodic hp γ f) (Set.Icc ((m : ℝ) - 1) (m : ℝ)) := by
    simpa [Int.cast_sub, Int.cast_one, sub_add_cancel] using hunit (m - 1)
  have hglue : ContinuousOn (paryPeriodic hp γ f) (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) := by
    rw [← Set.Icc_union_Icc_eq_Icc (show (m : ℝ) - 1 ≤ (m : ℝ) by linarith) (by linarith)]
    exact hleft.union_of_isClosed (hunit m) isClosed_Icc isClosed_Icc
  exact hglue.continuousAt (Icc_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t))

/-- Continuous power-periodic representation
`paryRealExt hp γ f x = x ^ (logb p A) * paryPeriodic hp γ f (logb p x)` for all real `x ≥ 1`. -/
theorem paryRealExt_eq_rpow_mul_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) {x : ℝ} (hx : 1 ≤ x) :
    paryRealExt hp γ f x =
      x ^ logb (p : ℝ) (paryWeightSum γ) * paryPeriodic hp γ f (logb (p : ℝ) x) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ne1 : (p : ℝ) ≠ 1 := hp_gt1.ne'
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos hp0 hγ
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx
  have hiter : ∀ (k : ℕ) {z : ℝ}, (p : ℝ) ^ k ≤ z →
      paryRealExt hp γ f z = (paryWeightSum γ) ^ k * paryRealExt hp γ f (z / (p : ℝ) ^ k) := by
    intro k; induction k with
    | zero => intro z _; simp
    | succ k ih =>
      intro z hz
      have h1 : (p : ℝ) ≤ (p : ℝ) ^ (k + 1) := by
        simpa [pow_succ'] using mul_le_mul_of_nonneg_left (one_le_pow₀ hp_gt1.le (n := k)) hp_pos.le
      rw [paryRealExt_eq_mul_div hp hγ hf (h1.trans hz),
        ih ((le_div_iff₀' hp_pos).mpr (by rwa [← pow_succ'])), div_div,
        mul_comm (p : ℝ) ((p : ℝ) ^ k), ← pow_succ, ← mul_assoc, ← pow_succ']
  let k : ℕ := ⌊logb (p : ℝ) x⌋₊
  have hlog_nn : 0 ≤ logb (p : ℝ) x := (logb_nonneg_iff hp_gt1 hx_pos).mpr hx
  have hpk_le : (p : ℝ) ^ k ≤ x := by
    rw [← rpow_natCast]; exact (le_logb_iff_rpow_le hp_gt1 hx_pos).mp (Nat.floor_le hlog_nn)
  let y : ℝ := x / (p : ℝ) ^ k
  have hy_pos : 0 < y := div_pos hx_pos (pow_pos hp_pos k)
  have hfr_log : Int.fract (logb (p : ℝ) x) = logb (p : ℝ) y := by
    dsimp [y]; rw [logb_div hx_pos.ne' (pow_ne_zero k hp_pos.ne'), logb_pow,
      logb_self_eq_one hp_gt1, mul_one]; linarith [natFloor_add_fract hlog_nn]
  have hcomm_rpow : (paryWeightSum γ) ^ logb (p : ℝ) x = x ^ logb (p : ℝ) (paryWeightSum γ) := by
    rw [rpow_def_of_pos hA_pos, rpow_def_of_pos hx_pos, logb, logb]
    have := Real.log_ne_zero_of_pos_of_ne_one hp_pos hp_ne1; congr 1; field_simp
  have hk_pow : (paryWeightSum γ) ^ k = (paryWeightSum γ) ^ logb (p : ℝ) x *
      (paryWeightSum γ) ^ (-Int.fract (logb (p : ℝ) x)) := by
    rw [← rpow_add hA_pos, show logb (p : ℝ) x + -Int.fract (logb (p : ℝ) x) = (k : ℝ) by
      linarith [natFloor_add_fract hlog_nn], rpow_natCast]
  rw [hiter k hpk_le, paryPeriodic_def, show (p : ℝ) ^ Int.fract (logb (p : ℝ) x) = y by
      rw [hfr_log, rpow_logb hp_pos hp_ne1 hy_pos], ← hcomm_rpow, hk_pow]; ring

/-- Exact periodic-power representation `f n = n ^ (logb p A) * 𝒫(logb p n)` for `n ≥ 1`. -/
theorem eq_rpow_mul_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j) {f : ℕ → ℝ}
    (hf : IsParyRecurrence p γ f) {n : ℕ} (hn : 1 ≤ n) :
    f n = (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ) *
      paryPeriodic hp γ f (logb (p : ℝ) (n : ℝ)) := by
  simpa using paryRealExt_eq_rpow_mul_paryPeriodic hp hγ hf (x := (n : ℝ)) (by exact_mod_cast hn)

private lemma paryRealExt_eq_mul_paryPhi_div (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) (hinit : HasParyInitialValues p γ f)
    (hγ_last : γ ⟨p - 1, by omega⟩ = 1) {x : ℝ} (hx : x ∈ Set.Icc 1 (p : ℝ)) :
    paryRealExt hp γ f x = paryWeightSum γ * paryPhi hp γ (x / (p : ℝ)) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hA_ne : paryWeightSum γ ≠ 0 := (paryWeightSum_pos hp0 hγ).ne'
  have hfp : f p = paryWeightSum γ := by
    have h := hf.apply_mul_add hp0 le_rfl (Nat.zero_le p)
    rwa [mul_one, add_zero, Nat.sub_zero, paryLowerSum_of_le γ le_rfl, paryUpperSum_of_le γ le_rfl,
      zero_mul, add_zero, hinit 1 le_rfl hp, paryUpperSum_sub_one hp0, hγ_last, mul_one] at h
  have hval : ∀ j ≤ p, 1 ≤ j → f j = paryUpperSum γ (p - j) := fun j hj1 hj0 ↦ by
    rcases lt_or_eq_of_le hj1 with hlt | rfl
    · exact hinit j hj0 hlt
    · rw [Nat.sub_self, paryUpperSum_zero, hfp]
  rcases eq_or_lt_of_le hx.2 with rfl | hlt_p
  · rw [paryRealExt_natCast, div_self hp_ne, paryPhi_one, mul_one, hfp]
  · have hx0 : 0 ≤ x := le_trans zero_le_one hx.1
    let j_nat : ℕ := ⌊x⌋₊
    have hj_ge1 : 1 ≤ j_nat := (Nat.le_floor_iff hx0).mpr (by simpa using hx.1)
    have hj_lt : j_nat < p := (Nat.floor_lt hx0).mpr hlt_p
    let j : Fin p := ⟨j_nat, hj_lt⟩; let u : ℝ := Int.fract x
    have hx_eq : x = (j : ℝ) + u := (natFloor_add_fract hx0).symm
    have hs_piece : x / (p : ℝ) ∈ Set.Icc ((j : ℝ) / (p : ℝ)) (((j : ℝ) + 1) / (p : ℝ)) := by
      rw [hx_eq]
      exact ⟨(div_le_div_iff_of_pos_right hp_pos).mpr (by linarith [Int.fract_nonneg x]),
        (div_le_div_iff_of_pos_right hp_pos).mpr (by linarith [(Int.fract_lt_one x).le])⟩
    have hfe := paryPhi_piece hp hγ j hs_piece
    rw [show (p : ℝ) * (x / (p : ℝ)) - (j : ℝ) = u by
      rw [mul_div_cancel₀ _ hp_ne, hx_eq]; ring, eq_div_iff hA_ne] at hfe
    have hstep := paryUpperSum_eq_add_succ γ (k := p - 1 - j_nat) (by omega)
    rw [show p - 1 - j_nat + 1 = p - j_nat by omega] at hstep
    rw [paryRealExt_def, show ⌊x⌋₊ = j_nat from rfl, show Int.fract x = u from rfl,
      hval j_nat hj_lt.le hj_ge1, hval (j_nat + 1) (by omega) (by omega),
      show p - (j_nat + 1) = p - 1 - j_nat by omega]
    dsimp [j] at hfe; linear_combination hfe.symm + paryPhi hp γ u * hstep

/-- Under `IsParyRecurrence`, `HasParyInitialValues`, and `γ (p - 1) = 1`,
`𝒫(t) = A ^ (1 - {t}) * φ(p ^ ({t} - 1))`. -/
theorem paryPeriodic_eq_rpow_mul_paryPhi (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) (hinit : HasParyInitialValues p γ f)
    (hγ_last : γ ⟨p - 1, by omega⟩ = 1) (t : ℝ) : paryPeriodic hp γ f t =
      (paryWeightSum γ) ^ (1 - Int.fract t) * paryPhi hp γ ((p : ℝ) ^ (Int.fract t - 1)) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos hp0 hγ
  have hpow_Icc : (p : ℝ) ^ Int.fract t ∈ Set.Icc 1 (p : ℝ) :=
    ⟨one_le_rpow hp_gt1.le (Int.fract_nonneg t),
     by simpa using rpow_le_rpow_of_exponent_le hp_gt1.le (Int.fract_lt_one t).le⟩
  have hmulA : (paryWeightSum γ) ^ (-Int.fract t) * paryWeightSum γ =
      (paryWeightSum γ) ^ (1 - Int.fract t) := by
    rw [← rpow_add_one hA_pos.ne', show -Int.fract t + 1 = 1 - Int.fract t by ring]
  rw [paryPeriodic_def, paryRealExt_eq_mul_paryPhi_div hp hγ hf hinit hγ_last hpow_Icc,
    ← mul_assoc, hmulA, show (p : ℝ) ^ Int.fract t / (p : ℝ) = (p : ℝ) ^ (Int.fract t - 1) by
      rw [rpow_sub hp_pos, rpow_one]]

/-- Sharpness characterization: under `IsParyRecurrence` and `HasParyInitialValues`,
`𝒫(t) = A ^ (1 - {t}) * φ(p ^ ({t} - 1))` holds for all `t` iff `γ (p - 1) = 1`. -/
theorem paryPeriodic_eq_rpow_mul_paryPhi_iff (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) (hinit : HasParyInitialValues p γ f) :
    (∀ t : ℝ, paryPeriodic hp γ f t =
      (paryWeightSum γ) ^ (1 - Int.fract t) * paryPhi hp γ ((p : ℝ) ^ (Int.fract t - 1))) ↔
      γ ⟨p - 1, by omega⟩ = 1 := by
  refine ⟨fun hall ↦ ?_, fun hγ_last t ↦ paryPeriodic_eq_rpow_mul_paryPhi hp hγ hf hinit hγ_last t⟩
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hA_pos : 0 < paryWeightSum γ := paryWeightSum_pos hp0 hγ
  let s : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hs_tendsto : Tendsto s atTop (𝓝 1) := by
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
  have hs_Ico : ∀ n, s n ∈ Set.Ico 0 1 := fun n ↦ by
    dsimp [s]; have hge2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith [inv_anti₀ two_pos hge2],
      by linarith [inv_pos.mpr (by linarith : 0 < (n : ℝ) + 2)]⟩
  have hp1 : paryPeriodic hp γ f 1 = γ ⟨p - 1, by omega⟩ := by
    rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, paryPeriodic_intCast, hinit 1 le_rfl hp,
      paryUpperSum_sub_one hp0]
  have h_lhs : Tendsto (fun n ↦ paryPeriodic hp γ f (s n)) atTop (𝓝 (γ ⟨p - 1, by omega⟩)) := by
    simpa [Function.comp_def, hp1] using
      (continuous_paryPeriodic hp hγ hf).continuousAt.tendsto.comp hs_tendsto
  have hsub1 : Tendsto (fun n ↦ s n - 1) atTop (𝓝 0) := by simpa using hs_tendsto.sub_const (1 : ℝ)
  have hrpow_s : Tendsto (fun n ↦ (p : ℝ) ^ (s n - 1)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((continuous_const_rpow hp_pos.ne').continuousAt (x := 0)).tendsto.comp hsub1
  have hphi_s : Tendsto (fun n ↦ paryPhi hp γ ((p : ℝ) ^ (s n - 1))) atTop (𝓝 1) := by
    simpa [Function.comp_def, paryPhi_one] using
      ((continuousOn_paryPhi hp hγ).continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrpow_s (Eventually.of_forall
          fun n ↦ ⟨rpow_nonneg hp_pos.le _,
            rpow_le_one_of_one_le_of_nonpos hp_gt1.le (by linarith [(hs_Ico n).2])⟩))
  have h1sub : Tendsto (fun n ↦ 1 - s n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hs_tendsto
  have hA_s : Tendsto (fun n ↦ (paryWeightSum γ) ^ (1 - s n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((continuous_const_rpow hA_pos.ne').continuousAt (x := 0)).tendsto.comp h1sub
  have h_rhs : Tendsto (fun n ↦ paryPeriodic hp γ f (s n)) atTop (𝓝 1) := by
    rw [show (fun n ↦ paryPeriodic hp γ f (s n)) =
      fun n ↦ (paryWeightSum γ) ^ (1 - s n) * paryPhi hp γ ((p : ℝ) ^ (s n - 1)) from
        funext fun n ↦ by rw [hall (s n), Int.fract_eq_self.mpr (hs_Ico n)]]
    simpa using hA_s.mul hphi_s
  exact tendsto_nhds_unique h_lhs h_rhs

/-- `paryPeriodic hp γ f` attains its maximum `sSup (paryPeriodic hp γ f '' Set.Icc 0 1)`. -/
theorem isGreatest_paryPeriodic_Icc (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    IsGreatest (paryPeriodic hp γ f '' Set.Icc 0 1) (sSup (paryPeriodic hp γ f '' Set.Icc 0 1)) :=
  (isCompact_Icc.image (continuous_paryPeriodic hp hγ hf)).isGreatest_sSup
    (nonempty_Icc.mpr zero_le_one |>.image _)

/-- `paryPeriodic hp γ f` attains its minimum `sInf (paryPeriodic hp γ f '' Set.Icc 0 1)`. -/
theorem isLeast_paryPeriodic_Icc (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    IsLeast (paryPeriodic hp γ f '' Set.Icc 0 1) (sInf (paryPeriodic hp γ f '' Set.Icc 0 1)) :=
  (isCompact_Icc.image (continuous_paryPeriodic hp hγ hf)).isLeast_sInf
    (nonempty_Icc.mpr zero_le_one |>.image _)

private lemma paryPeriodic_mem_image_Icc (hp : 1 < p) (γ : Fin p → ℝ) (f : ℕ → ℝ) (t : ℝ) :
    paryPeriodic hp γ f t ∈ paryPeriodic hp γ f '' Set.Icc 0 1 :=
  ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    by simp [paryPeriodic_def, Int.fract_fract]⟩

private lemma exists_nat_ge_abs_paryPeriodic_logb_sub_lt (hp : 1 < p) {γ : Fin p → ℝ}
    (hγ : ∀ j, 0 < γ j) {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) {s : ℝ} (hs : s ∈ Set.Icc 0 1)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ max 1 N, |paryPeriodic hp γ f (logb (p : ℝ) (n : ℝ)) - paryPeriodic hp γ f s| < ε := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let s' : ℝ := if s = 1 then 0 else s
  have hs'_Ico : s' ∈ Set.Ico 0 1 := by
    dsimp [s']
    split_ifs with h <;> [exact ⟨le_rfl, zero_lt_one⟩; exact ⟨hs.1, lt_of_le_of_ne hs.2 h⟩]
  rw [← show paryPeriodic hp γ f s' = paryPeriodic hp γ f s by
    dsimp [s']; split_ifs with h; · subst h; simpa using (periodic_paryPeriodic hp γ f 0).symm
    · rfl]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_paryPeriodic hp hγ hf).continuousAt (x := s')) ε hε
  have h1 : Tendsto (fun k : ℕ ↦ 1 + ((p : ℝ)⁻¹) ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp_gt1))
  have hlog_tendsto : Tendsto (fun k : ℕ ↦ logb (p : ℝ) (1 + ((p : ℝ)⁻¹) ^ k)) atTop (𝓝 0) := by
    have hlog_cont : ContinuousAt (logb (p : ℝ)) 1 :=
      (Real.continuousAt_log one_ne_zero).div_const _
    simpa [Function.comp_def, logb_one] using hlog_cont.tendsto.comp h1
  obtain ⟨k, hk_pow, hk_δ⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hp).eventually_ge_atTop
    (max 1 N)).and ((tendsto_order.mp hlog_tendsto).2 δ hδ_pos)).exists
  let x : ℝ := (p : ℝ) ^ ((k : ℝ) + s')
  have hx_ge_pk : ((p ^ k : ℕ) : ℝ) ≤ x := by
    dsimp [x]; rw [Nat.cast_pow, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hp_gt1.le (by linarith [hs'_Ico.1])
  let n : ℕ := ⌊x⌋₊
  have hn_ge_pk : p ^ k ≤ n := (Nat.le_floor_iff (by positivity)).mpr hx_ge_pk
  have hn_ge : max 1 N ≤ n := le_trans hk_pow hn_ge_pk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left 1 N) hn_ge)
  have hn_le_x : (n : ℝ) ≤ x := Nat.floor_le (by positivity)
  have hn1_le : (n : ℝ) + 1 ≤ (n : ℝ) * (1 + ((p : ℝ)⁻¹) ^ k) := by
    have hpk_le_n : (p : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hn_ge_pk
    have : 1 ≤ (n : ℝ) * ((p : ℝ)⁻¹) ^ k := by
      rw [inv_pow]; exact (le_mul_inv_iff₀ (pow_pos hp_pos k)).mpr (by simpa using hpk_le_n)
    linarith
  have hlog_x : logb (p : ℝ) x = (k : ℝ) + s' := logb_rpow hp_pos hp_gt1.ne'
  have hlog_le : logb (p : ℝ) (n : ℝ) ≤ (k : ℝ) + s' :=
    hlog_x ▸ logb_le_logb_of_le hp_gt1 hn_pos hn_le_x
  have hlog_gt : (k : ℝ) + s' < logb (p : ℝ) (n : ℝ) + δ := by
    have hlt1 := logb_lt_logb hp_gt1 (lt_of_lt_of_le hn_pos hn_le_x)
      (lt_of_lt_of_le (Nat.lt_floor_add_one x) hn1_le)
    rw [hlog_x, logb_mul hn_pos.ne' (by positivity)] at hlt1; linarith
  refine ⟨n, hn_ge, ?_⟩
  rw [← show paryPeriodic hp γ f (logb (p : ℝ) (n : ℝ) - (k : ℝ)) =
      paryPeriodic hp γ f (logb (p : ℝ) (n : ℝ)) by
        simpa [sub_eq_add_neg] using
          (periodic_paryPeriodic hp γ f).int_mul (- (k : ℤ)) (logb (p : ℝ) (n : ℝ)), ← Real.dist_eq]
  exact hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

private lemma div_rpow_eq_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) {n : ℕ} (hn : 1 ≤ n) :
    f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ) =
      paryPeriodic hp γ f (logb (p : ℝ) (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [eq_rpow_mul_paryPeriodic hp hγ hf hn, mul_div_cancel_left₀ _ (rpow_pos_of_pos hn_pos _).ne']

private lemma sSup_and_limsup_div_rpow (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    sSup ((fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) '' Set.Ici 1) =
      sSup (paryPeriodic hp γ f '' Set.Icc 0 1) ∧
    limsup (fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) atTop =
      sSup (paryPeriodic hp γ f '' Set.Icc 0 1) := by
  let u : ℕ → ℝ := fun n ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)
  have hM := isGreatest_paryPeriodic_Icc hp hγ hf; have hm := isLeast_paryPeriodic_Icc hp hγ hf
  have hub : ∀ x ∈ u '' Set.Ici 1, x ≤ sSup (paryPeriodic hp γ f '' Set.Icc 0 1) := by
    rintro _ ⟨n, hn, rfl⟩; dsimp [u]; rw [div_rpow_eq_paryPeriodic hp hγ hf hn]
    exact hM.2 (paryPeriodic_mem_image_Icc hp γ f _)
  have hev_le : ∀ᶠ n : ℕ in atTop, u n ≤ sSup (paryPeriodic hp γ f '' Set.Icc 0 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn; exact hub _ ⟨n, hn, rfl⟩
  have hev_ge : ∀ᶠ n : ℕ in atTop, sInf (paryPeriodic hp γ f '' Set.Icc 0 1) ≤ u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [u]; rw [div_rpow_eq_paryPeriodic hp hγ hf hn]
    exact hm.2 (paryPeriodic_mem_image_Icc hp γ f _)
  obtain ⟨sM, hsM, hPsM⟩ := hM.1
  have hlim_ge : sSup (paryPeriodic hp γ f '' Set.Icc 0 1) ≤ limsup u atTop :=
    le_of_forall_pos_lt_add fun ε hε ↦ by
      have hfreq : ∃ᶠ n : ℕ in atTop, sSup (paryPeriodic hp γ f '' Set.Icc 0 1) - ε / 2 ≤ u n := by
        rw [frequently_atTop]; intro N
        obtain ⟨n, hn_ge, hn_lt⟩ := exists_nat_ge_abs_paryPeriodic_logb_sub_lt hp hγ hf hsM
          (half_pos hε) N
        refine ⟨n, le_trans (le_max_right 1 N) hn_ge, ?_⟩
        dsimp [u]; rw [div_rpow_eq_paryPeriodic hp hγ hf (le_trans (le_max_left 1 N) hn_ge)]
        rw [hPsM] at hn_lt; linarith [(abs_lt.mp hn_lt).1]
      linarith [le_limsup_of_frequently_le hfreq ⟨_, hev_le⟩]
  have hlim_le : limsup u atTop ≤ sSup (u '' Set.Ici 1) :=
    limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hev_ge)
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact le_csSup ⟨_, hub⟩ ⟨n, hn, rfl⟩)
  have hsup_le : sSup (u '' Set.Ici 1) ≤ sSup (paryPeriodic hp γ f '' Set.Icc 0 1) :=
    csSup_le ⟨u 1, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ hub
  exact ⟨le_antisymm hsup_le (hlim_ge.trans hlim_le), le_antisymm (hlim_le.trans hsup_le) hlim_ge⟩

open scoped Pointwise in
private lemma sInf_and_liminf_div_rpow (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    sInf ((fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) '' Set.Ici 1) =
      sInf (paryPeriodic hp γ f '' Set.Icc 0 1) ∧
    liminf (fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) atTop =
      sInf (paryPeriodic hp γ f '' Set.Icc 0 1) := by
  have hf_neg : IsParyRecurrence p γ (-f) := fun n hn ↦ by
    simp only [Pi.neg_apply, hf n hn, ← Finset.sum_neg_distrib, mul_neg]
  have hP_neg : paryPeriodic hp γ (-f) = -paryPeriodic hp γ f := by
    ext t; simp only [paryPeriodic_def, paryRealExt_def, Pi.neg_apply]; ring
  have himg_neg : ∀ {α : Type} (g : α → ℝ) (s : Set α), (-g) '' s = -(g '' s) := fun g s ↦ by
    ext y; simp [Set.mem_neg, neg_eq_iff_eq_neg]
  let u : ℕ → ℝ := fun n ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)
  have hu_neg : (fun n : ℕ ↦ (-f) n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) = -u := by
    ext n; simp [u, neg_div]
  obtain ⟨hsup, hlimsup⟩ := sSup_and_limsup_div_rpow hp hγ hf_neg
  rw [hu_neg, himg_neg u, hP_neg, himg_neg (paryPeriodic hp γ f), Real.sSup_neg, Real.sSup_neg,
    neg_inj] at hsup
  have hM := isGreatest_paryPeriodic_Icc hp hγ hf; have hm := isLeast_paryPeriodic_Icc hp hγ hf
  have hev_le : ∀ᶠ n : ℕ in atTop, u n ≤ sSup (paryPeriodic hp γ f '' Set.Icc 0 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [u]; rw [div_rpow_eq_paryPeriodic hp hγ hf hn]
    exact hM.2 (paryPeriodic_mem_image_Icc hp γ f _)
  have hev_ge : ∀ᶠ n : ℕ in atTop, sInf (paryPeriodic hp γ f '' Set.Icc 0 1) ≤ u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    dsimp [u]; rw [div_rpow_eq_paryPeriodic hp hγ hf hn]
    exact hm.2 (paryPeriodic_mem_image_Icc hp γ f _)
  have hmap := Antitone.map_liminf_of_continuousAt (F := atTop) (f := Neg.neg)
    (fun _ _ h ↦ neg_le_neg h) u continuous_neg.continuousAt
    (isCoboundedUnder_ge_of_eventually_le atTop hev_le) ⟨_, hev_ge⟩
  rw [hu_neg, hP_neg, himg_neg (paryPeriodic hp γ f), Real.sSup_neg,
    ← show Neg.neg ∘ u = -u from rfl, ← hmap, neg_inj] at hlimsup
  exact ⟨hsup, hlimsup⟩

/-- Asymptotic `limsup` of `f n / n ^ (logb p A)` equals `sSup (paryPeriodic '' Icc 0 1)`. -/
theorem limsup_div_rpow_eq_sSup_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    limsup (fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) atTop =
      sSup (paryPeriodic hp γ f '' Set.Icc 0 1) := (sSup_and_limsup_div_rpow hp hγ hf).2

/-- Global `sSup` of `f n / n ^ (logb p A)` over `n ≥ 1` equals `sSup (paryPeriodic '' Icc 0 1)`. -/
theorem sSup_div_rpow_eq_sSup_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    sSup ((fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) '' Set.Ici 1) =
      sSup (paryPeriodic hp γ f '' Set.Icc 0 1) := (sSup_and_limsup_div_rpow hp hγ hf).1

/-- Equality of global `sSup` over `n ≥ 1` and asymptotic `limsup` of `f n / n ^ (logb p A)`. -/
theorem sSup_div_rpow_eq_limsup (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    sSup ((fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) '' Set.Ici 1) =
      limsup (fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) atTop :=
  (sSup_div_rpow_eq_sSup_paryPeriodic hp hγ hf).trans
    (limsup_div_rpow_eq_sSup_paryPeriodic hp hγ hf).symm

/-- Asymptotic `liminf` of `f n / n ^ (logb p A)` equals `sInf (paryPeriodic '' Icc 0 1)`. -/
theorem liminf_div_rpow_eq_sInf_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    liminf (fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) atTop =
      sInf (paryPeriodic hp γ f '' Set.Icc 0 1) := (sInf_and_liminf_div_rpow hp hγ hf).2

/-- Global `sInf` of `f n / n ^ (logb p A)` over `n ≥ 1` equals `sInf (paryPeriodic '' Icc 0 1)`. -/
theorem sInf_div_rpow_eq_sInf_paryPeriodic (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    sInf ((fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) '' Set.Ici 1) =
      sInf (paryPeriodic hp γ f '' Set.Icc 0 1) := (sInf_and_liminf_div_rpow hp hγ hf).1

/-- Equality of global `sInf` over `n ≥ 1` and asymptotic `liminf` of `f n / n ^ (logb p A)`. -/
theorem sInf_div_rpow_eq_liminf (hp : 1 < p) {γ : Fin p → ℝ} (hγ : ∀ j, 0 < γ j)
    {f : ℕ → ℝ} (hf : IsParyRecurrence p γ f) :
    sInf ((fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) '' Set.Ici 1) =
      liminf (fun n : ℕ ↦ f n / (n : ℝ) ^ logb (p : ℝ) (paryWeightSum γ)) atTop :=
  (sInf_div_rpow_eq_sInf_paryPeriodic hp hγ hf).trans
    (liminf_div_rpow_eq_sInf_paryPeriodic hp hγ hf).symm

/-- Extension of the recurrence to `n ≥ 2` when `γ (p - 1) = 1`. -/
theorem paryRecurrence_from_two_iff (hp : 1 < p) {γ : Fin p → ℝ}
    (hγ_last : γ ⟨p - 1, by omega⟩ = 1) (f : ℕ → ℝ) :
    (f 0 = 0 ∧ f 1 = 1 ∧ ∀ n ≥ 2, f n = ∑ j : Fin p, γ j * f ((n + (j : ℕ)) / p)) ↔
      (f 0 = 0 ∧ IsParyRecurrence p γ f ∧ HasParyInitialValues p γ f) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hsum_small : ∀ n < p, f 0 = 0 → f 1 = 1 →
      (∑ j : Fin p, γ j * f ((n + (j : ℕ)) / p)) = paryUpperSum γ (p - n) := by
    intro n hn hf0 hf1; rw [paryUpperSum_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < p := j.isLt
    by_cases hge : p - n ≤ (j : ℕ)
    · simp [hge, hf1, show (n + (j : ℕ)) / p = 1 by
        rw [show n + (j : ℕ) = p * 1 + (n + (j : ℕ) - p) by omega, Nat.mul_add_div hp0,
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]]
    · simp [hge, hf0, Nat.div_eq_zero_iff.mpr (Or.inr (by omega : n + (j : ℕ) < p))]
  constructor
  · rintro ⟨hf0, hf1, hrec⟩
    refine ⟨hf0, fun n hn ↦ hrec n (by omega), fun j hj1 hj_lt ↦ ?_⟩
    rcases eq_or_lt_of_le hj1 with rfl | hgt1
    · rw [hf1, paryUpperSum_sub_one hp0, hγ_last]
    · rw [hrec j (by omega), hsum_small j hj_lt hf0 hf1]
  · rintro ⟨hf0, hf, hinit⟩
    have hf1 : f 1 = 1 := by rw [hinit 1 le_rfl hp, paryUpperSum_sub_one hp0, hγ_last]
    refine ⟨hf0, hf1, fun n hn2 ↦ ?_⟩
    by_cases hnp : p ≤ n
    · exact hf n hnp
    · rw [hsum_small n (not_le.mp hnp) hf0 hf1, hinit n (by omega) (not_le.mp hnp)]

private lemma paryUpperSum_const_one (r : ℕ) (hr : r ≤ p) :
    paryUpperSum (fun _ : Fin p ↦ (1 : ℝ)) (p - r) = (r : ℝ) := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hstep := paryUpperSum_eq_add_succ (fun _ : Fin p ↦ (1 : ℝ)) (k := p - (m + 1)) (by omega)
    rw [show p - (m + 1) + 1 = p - m by omega, ih (by omega)] at hstep; push_cast; linarith

/-- Witness: for uniform unit weights `γ = fun _ ↦ 1`, `paryPhi` is the identity on `[0, 1]`. -/
theorem paryPhi_const_one (hp : 1 < p) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    paryPhi hp (fun _ : Fin p ↦ (1 : ℝ)) t = t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hp
  have hγ : ∀ _ : Fin p, 0 < (1 : ℝ) := fun _ ↦ one_pos
  have hA : paryWeightSum (fun _ : Fin p ↦ (1 : ℝ)) = (p : ℝ) := by simp [paryWeightSum_def]
  have hcont : ContinuousOn (fun s ↦ |s - paryPhi hp (fun _ ↦ 1) s|) (Set.Icc 0 1) :=
    (continuousOn_id.sub (continuousOn_paryPhi hp hγ)).abs
  exact (paryPhi_eq_of_functional_eq hp hγ (ψ := id)
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove (fun j s _ ↦ by
      rw [hA, paryUpperSum_const_one (j : ℕ) j.isLt.le]; dsimp; field_simp; ring) ht).symm

/-- Witness: `f n = n` satisfies `IsParyRecurrence` and `HasParyInitialValues` for `γ = 1`. -/
theorem isParyRecurrence_natCast (hp : 1 < p) :
    IsParyRecurrence p (fun _ : Fin p ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) ∧
      HasParyInitialValues p (fun _ : Fin p ↦ (1 : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  refine ⟨fun n _ ↦ ?_, fun j _ hj_lt ↦ (paryUpperSum_const_one j hj_lt.le).symm⟩
  let q : ℕ := n / p; let r : ℕ := n % p
  have hr : r < p := Nat.mod_lt n hp0; have hn_eq : n = p * q + r := (Nat.div_add_mod n p).symm
  have hterm : ∀ j : Fin p, (n + (j : ℕ)) / p = if (j : ℕ) < p - r then q else q + 1 := by
    intro j; have hj := j.isLt; split_ifs with hlt
    · rw [hn_eq, Nat.add_assoc, Nat.mul_add_div hp0, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),
        add_zero]
    · rw [show n + (j : ℕ) = p * (q + 1) + (r + (j : ℕ) - p) by
        calc n + (j : ℕ) = p * q + (p + (r + (j : ℕ) - p)) := by omega
          _ = p * (q + 1) + (r + (j : ℕ) - p) := by ring,
        Nat.mul_add_div hp0, Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), add_zero]
  have hval : ∀ j : Fin p, (1 : ℝ) * (((n + (j : ℕ)) / p : ℕ) : ℝ) =
      (q : ℝ) + if p - r ≤ (j : ℕ) then 1 else 0 := fun j ↦ by
    rw [one_mul, hterm j]; by_cases hlt : (j : ℕ) < p - r <;> simp [hlt, not_le_of_gt, le_of_not_gt]
  simp_rw [hval, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← paryUpperSum_def, paryUpperSum_const_one r hr.le]
  rw [hn_eq]; push_cast; ring

/-- Non-triviality witness: not every sequence satisfies `IsParyRecurrence` or
`HasParyInitialValues`. -/
theorem exists_not_isParyRecurrence_and_not_hasParyInitialValues (hp : 1 < p) {γ : Fin p → ℝ}
    (hγ : ∀ j, 0 < γ j) : ∃ f : ℕ → ℝ, ¬ IsParyRecurrence p γ f ∧ ¬ HasParyInitialValues p γ f := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  refine ⟨fun n ↦ if n = p then 1 else 0, fun hf ↦ ?_, fun hinit ↦ ?_⟩
  · have h := hf p le_rfl
    have hdiv : ∀ j : Fin p, (p + (j : ℕ)) / p ≠ p := fun j ↦ by
      have : (p + (j : ℕ)) / p = 1 := by
        rw [show p + (j : ℕ) = p * 1 + (j : ℕ) by ring, Nat.mul_add_div hp0,
          Nat.div_eq_zero_iff.mpr (Or.inr j.isLt), add_zero]
      omega
    simp only [↓reduceIte, hdiv, mul_zero, Finset.sum_const_zero] at h; norm_num at h
  · have h := hinit 1 le_rfl hp
    simp only [show 1 ≠ p by omega, ↓reduceIte, paryUpperSum_sub_one hp0] at h
    linarith [hγ ⟨p - 1, by omega⟩]

private def counterexampleSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    have : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
    have : (n + 3) / 2 < n + 2 := by omega
    counterexampleSeq ((n + 2) / 2) + 2 * counterexampleSeq ((n + 3) / 2)

/-- Sharpness witness for `p = 2` and `γ = ![1, 2]` (`γ 1 = 2 ≠ 1`): `IsParyRecurrence` and
`HasParyInitialValues` hold while `𝒫(t) ≠ A ^ (1 - {t}) * φ(p ^ ({t} - 1))`. -/
theorem not_paryPeriodic_eq_rpow_mul_paryPhi_witness :
    let hp : 1 < 2 := by decide
    let γ : Fin 2 → ℝ := ![1, 2]
    ∃ f : ℕ → ℝ, (∀ j : Fin 2, 0 < γ j) ∧ IsParyRecurrence 2 γ f ∧ HasParyInitialValues 2 γ f ∧
      ¬ ∀ t : ℝ, paryPeriodic hp γ f t =
        (paryWeightSum γ) ^ (1 - Int.fract t) *
          paryPhi hp γ (((2 : ℕ) : ℝ) ^ (Int.fract t - 1)) := by
  intro hp γ
  have hγ : ∀ j : Fin 2, 0 < γ j := fun j ↦ by fin_cases j <;> norm_num [γ]
  have hf : IsParyRecurrence 2 γ counterexampleSeq := fun n hn ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [counterexampleSeq, Fin.sum_univ_two]; simp [γ, Nat.add_assoc]
  have hinit : HasParyInitialValues 2 γ counterexampleSeq := fun j hj1 hj2 ↦ by
    have hj : j = 1 := by omega
    subst hj; rw [counterexampleSeq, paryUpperSum_sub_one (by decide)]; simp [γ]
  refine ⟨counterexampleSeq, hγ, hf, hinit, ?_⟩
  rw [paryPeriodic_eq_rpow_mul_paryPhi_iff hp hγ hf hinit]; simp [γ]

end RecurrenceAndPeriodic

end Real
