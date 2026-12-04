module

public import PaperLib.Geometry.Discrete.AperiodicOrder.Basic
public import PaperLib.Dynamics.SymbolicDynamics.Sturmian
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Combinatorics.Words.InfiniteWord
import PaperLib.Dynamics.SymbolicDynamics.SturmianFactor
import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Sturmian Quasicrystals, Uniform Pattern Densities, and Separation Witnesses

This module constructs the one-dimensional Sturmian quasicrystal family $\omega(\alpha, \rho)$ on
top of `PaperLib.Geometry.Discrete.AperiodicOrder.Basic` and
`PaperLib.Dynamics.SymbolicDynamics.Sturmian`, proves that for irrational slopes
$\alpha \in (0, 1)$ and $\rho > 0$ it is a quasicrystal (and aperiodic when $\rho \neq 1$), and
provides `[Nontrivial]` separation witnesses for predicates in
`PaperLib.Geometry.Discrete.AperiodicOrder.Basic`, corresponding.

## Main declarations

- **Sturmian quasicrystal family**: `PaperLib.AperiodicOrder.beattyQuasiPoint`,
  `PaperLib.AperiodicOrder.beattyStep`, `PaperLib.AperiodicOrder.omegaAlphaRho`,
  `PaperLib.AperiodicOrder.beattyQuasiPoint_sub_pred`,
  `PaperLib.AperiodicOrder.beattyStep_mem_zero_one`,
  `PaperLib.AperiodicOrder.beattyStep_eq_ite_sturmianSeq`,
  `PaperLib.AperiodicOrder.not_beattyStep_one_and_one`,
  `PaperLib.AperiodicOrder.strictMono_beattyQuasiPoint`,
  `PaperLib.AperiodicOrder.isLocallyFinite1D_omegaAlphaRho`,
  `PaperLib.AperiodicOrder.hasFiniteLocalComplexity1D_omegaAlphaRho`,
  `PaperLib.AperiodicOrder.isRepetitive1D_omegaAlphaRho`,
  `PaperLib.AperiodicOrder.isQuasiPeriodic1D_omegaAlphaRho`,
  `PaperLib.AperiodicOrder.isQuasicrystal1D_omegaAlphaRho`,
  `PaperLib.AperiodicOrder.aperiodic_omegaAlphaRho`.
- **Separation witnesses**: `PaperLib.AperiodicOrder.isLinearlyRepetitive1D_range_intCast`,
  `PaperLib.AperiodicOrder.isQuasicrystal1D_range_intCast`,
  `PaperLib.AperiodicOrder.hasFiniteLocalComplexity1D_range_natCast`,
  `PaperLib.AperiodicOrder.not_isRepetitive1D_range_natCast`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.AperiodicOrder

/-! ### 1. Sturmian Quasicrystal Family `ω(α, ρ)` and Step Bridge -/

section SturmianDefs

/-- The `k`-th point `q_k = k + (ρ - 1) ⌊k α⌋` of the 1D Sturmian quasicrystal `ω(α, ρ)`. -/
@[expose] noncomputable def beattyQuasiPoint (α ρ : ℝ) (k : ℤ) : ℝ :=
  (k : ℝ) + (ρ - 1) * (⌊(k : ℝ) * α⌋ : ℝ)

/-- Definitional unfolding of `PaperLib.AperiodicOrder.beattyQuasiPoint`. -/
theorem beattyQuasiPoint_def (α ρ : ℝ) (k : ℤ) :
    beattyQuasiPoint α ρ k = (k : ℝ) + (ρ - 1) * (⌊(k : ℝ) * α⌋ : ℝ) :=
  rfl

/-- Pointwise evaluation of `PaperLib.AperiodicOrder.beattyQuasiPoint`. -/
@[grind =]
theorem beattyQuasiPoint_apply (α ρ : ℝ) (k : ℤ) :
    beattyQuasiPoint α ρ k = (k : ℝ) + (ρ - 1) * (⌊(k : ℝ) * α⌋ : ℝ) :=
  rfl

/-- At `k = 0`, `beattyQuasiPoint α ρ 0 = 0`. -/
@[simp]
theorem beattyQuasiPoint_zero (α ρ : ℝ) : beattyQuasiPoint α ρ 0 = 0 := by
  simp [beattyQuasiPoint_apply]

/-- At `ρ = 1`, `beattyQuasiPoint α 1 k = (k : ℝ)`. -/
@[simp]
theorem beattyQuasiPoint_one_right (α : ℝ) (k : ℤ) : beattyQuasiPoint α 1 k = (k : ℝ) := by
  simp [beattyQuasiPoint_apply]

/-- The step indicator `a_k = ⌊k α⌋ - ⌊(k - 1) α⌋`. -/
@[expose] noncomputable def beattyStep (α : ℝ) (k : ℤ) : ℤ :=
  ⌊(k : ℝ) * α⌋ - ⌊((k - 1 : ℤ) : ℝ) * α⌋

/-- Definitional unfolding of `PaperLib.AperiodicOrder.beattyStep`. -/
theorem beattyStep_def (α : ℝ) (k : ℤ) :
    beattyStep α k = ⌊(k : ℝ) * α⌋ - ⌊((k - 1 : ℤ) : ℝ) * α⌋ :=
  rfl

/-- Pointwise evaluation of `PaperLib.AperiodicOrder.beattyStep`. -/
@[grind =]
theorem beattyStep_apply (α : ℝ) (k : ℤ) :
    beattyStep α k = ⌊(k : ℝ) * α⌋ - ⌊((k - 1 : ℤ) : ℝ) * α⌋ :=
  rfl

/-- Consecutive gap formula `q_k - q_{k-1} = 1 + (ρ - 1) a_k`. -/
theorem beattyQuasiPoint_sub_pred (α ρ : ℝ) (k : ℤ) :
    beattyQuasiPoint α ρ k - beattyQuasiPoint α ρ (k - 1) =
      1 + (ρ - 1) * (beattyStep α k : ℝ) := by
  simp only [beattyQuasiPoint_apply, beattyStep_apply]
  push_cast
  ring

/-- For `0 ≤ α < 1`, every step `beattyStep α k` belongs to `{0, 1}`. -/
theorem beattyStep_mem_zero_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℤ) :
    beattyStep α k = 0 ∨ beattyStep α k = 1 := by
  set x : ℝ := ((k - 1 : ℤ) : ℝ) * α
  have h1 : x ≤ (k : ℝ) * α := by dsimp [x]; push_cast; linarith
  have h2 : (k : ℝ) * α < x + 1 := by dsimp [x]; push_cast; linarith
  have hf1 : ⌊x⌋ ≤ ⌊(k : ℝ) * α⌋ := Int.floor_mono h1
  have hlt_real : (k : ℝ) * α < ((⌊x⌋ + 2 : ℤ) : ℝ) := by
    have hfl := Int.lt_floor_add_one x
    push_cast
    linarith
  have hf2 : ⌊(k : ℝ) * α⌋ < ⌊x⌋ + 2 :=
    Int.cast_lt.mp ((Int.floor_le _).trans_lt hlt_real)
  rw [beattyStep_apply]
  change ⌊(k : ℝ) * α⌋ - ⌊x⌋ = 0 ∨ ⌊(k : ℝ) * α⌋ - ⌊x⌋ = 1
  omega

/-- Direct bridge to `Dynamics.sturmianSeq`: for `0 < α < 1` and every `k : ℤ`,
`beattyStep α k = if Dynamics.sturmianSeq α 0 k then 1 else 0`. -/
theorem beattyStep_eq_ite_sturmianSeq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℤ) :
    beattyStep α k = if Dynamics.sturmianSeq α 0 k then 1 else 0 := by
  rw [beattyStep_apply, Dynamics.sturmianSeq_apply, zero_add]
  set f : ℝ := Int.fract ((k : ℝ) * α)
  set n : ℤ := ⌊(k : ℝ) * α⌋
  have hkf : (k : ℝ) * α = (n : ℝ) + f := (Int.floor_add_fract _).symm
  have hk1 : ((k - 1 : ℤ) : ℝ) * α = (n : ℝ) + (f - α) := by push_cast; linarith
  have hf0 : 0 ≤ f := Int.fract_nonneg _
  have hf1 : f < 1 := Int.fract_lt_one _
  by_cases hfa : f < α
  · have hfl : ⌊((k - 1 : ℤ) : ℝ) * α⌋ = n - 1 := by
      rw [hk1, Int.floor_eq_iff]
      push_cast
      exact ⟨by linarith, by linarith⟩
    rw [hfl, decide_eq_true hfa]
    simp
  · push Not at hfa
    have hfl : ⌊((k - 1 : ℤ) : ℝ) * α⌋ = n := by
      rw [hk1, Int.floor_eq_iff]
      exact ⟨by linarith, by linarith⟩
    rw [hfl, decide_eq_false (not_lt.mpr hfa)]
    simp

/-- For `α < 1/2`, the pattern `11` is forbidden in `beattyStep α`. -/
theorem not_beattyStep_one_and_one {α : ℝ} (hα1 : α < 1 / 2) (k : ℤ) :
    ¬ (beattyStep α k = 1 ∧ beattyStep α (k + 1) = 1) := by
  rintro ⟨hk, hk1⟩
  simp only [beattyStep_apply, add_sub_cancel_right] at hk hk1
  have hdiff : ⌊((k + 1 : ℤ) : ℝ) * α⌋ - ⌊((k - 1 : ℤ) : ℝ) * α⌋ = 2 := by omega
  have hle : (⌊((k + 1 : ℤ) : ℝ) * α⌋ : ℝ) ≤ ((k + 1 : ℤ) : ℝ) * α := Int.floor_le _
  have hlt : ((k - 1 : ℤ) : ℝ) * α < (⌊((k - 1 : ℤ) : ℝ) * α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiffR : (⌊((k + 1 : ℤ) : ℝ) * α⌋ : ℝ) - (⌊((k - 1 : ℤ) : ℝ) * α⌋ : ℝ) = 2 := by
    exact_mod_cast hdiff
  have hspan : ((k + 1 : ℤ) : ℝ) * α - ((k - 1 : ℤ) : ℝ) * α = 2 * α := by push_cast; ring
  linarith

/-- Consecutive gap bounds for `beattyQuasiPoint α ρ` when `0 ≤ α < 1`. -/
theorem beattyQuasiPoint_succ_sub_bounds {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℤ) :
    min 1 ρ ≤ beattyQuasiPoint α ρ (k + 1) - beattyQuasiPoint α ρ k ∧
      beattyQuasiPoint α ρ (k + 1) - beattyQuasiPoint α ρ k ≤ max 1 ρ := by
  have hgap := beattyQuasiPoint_sub_pred α ρ (k + 1)
  rw [add_sub_cancel_right] at hgap
  rw [hgap]
  rcases beattyStep_mem_zero_one hα0 hα1 (k + 1) with h0 | h1
  · rw [h0, Int.cast_zero, mul_zero, add_zero]
    exact ⟨min_le_left 1 ρ, le_max_left 1 ρ⟩
  · rw [h1, Int.cast_one, mul_one, add_sub_cancel]
    exact ⟨min_le_right 1 ρ, le_max_right 1 ρ⟩

/-- For `0 ≤ α < 1` and `0 < ρ`, `beattyQuasiPoint α ρ : ℤ → ℝ` is strictly increasing. -/
theorem strictMono_beattyQuasiPoint {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 < ρ) :
    StrictMono (beattyQuasiPoint α ρ) := by
  refine strictMono_int_of_lt_succ fun k ↦ ?_
  have hmin : 0 < min 1 ρ := lt_min one_pos hρ
  linarith [(beattyQuasiPoint_succ_sub_bounds hα0 hα1 (ρ := ρ) k).1]

/-- Global affine growth estimate `|(q_k - k * (1 + (ρ - 1) * α))| ≤ |ρ - 1|`. -/
theorem abs_beattyQuasiPoint_sub_mul_le (α ρ : ℝ) (k : ℤ) :
    |beattyQuasiPoint α ρ k - (k : ℝ) * (1 + (ρ - 1) * α)| ≤ |ρ - 1| := by
  have hfl : (⌊(k : ℝ) * α⌋ : ℝ) = (k : ℝ) * α - Int.fract ((k : ℝ) * α) := by
    linarith [Int.floor_add_fract ((k : ℝ) * α)]
  have hsub : beattyQuasiPoint α ρ k - (k : ℝ) * (1 + (ρ - 1) * α) =
      -(ρ - 1) * Int.fract ((k : ℝ) * α) := by
    rw [beattyQuasiPoint_apply, hfl]
    ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg (Int.fract_nonneg ((k : ℝ) * α))]
  exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le

/-- The Sturmian quasi-periodic set `ω(α, ρ) = {q_k | k ∈ ℤ}`. -/
@[expose] noncomputable def omegaAlphaRho (α ρ : ℝ) : Set ℝ :=
  Set.range (beattyQuasiPoint α ρ)

/-- Definitional unfolding of `PaperLib.AperiodicOrder.omegaAlphaRho`. -/
theorem omegaAlphaRho_def (α ρ : ℝ) :
    omegaAlphaRho α ρ = Set.range (beattyQuasiPoint α ρ) :=
  rfl

/-- Membership characterization for `PaperLib.AperiodicOrder.omegaAlphaRho`. -/
@[grind =]
theorem mem_omegaAlphaRho_iff {α ρ x : ℝ} :
    x ∈ omegaAlphaRho α ρ ↔ ∃ k : ℤ, beattyQuasiPoint α ρ k = x :=
  Iff.rfl

end SturmianDefs

/-! ### 2. Contiguous Index Blocks and Pattern Equivalence -/

section SequenceBlocks

private lemma gap_add_nat_bounds {q : ℤ → ℝ} {δ Δ : ℝ}
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ) (k : ℤ) (m : ℕ) :
    (m : ℝ) * δ ≤ q (k + (m : ℤ)) - q k ∧ q (k + (m : ℤ)) - q k ≤ (m : ℝ) * Δ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := hgap (k + (m : ℤ))
    rw [show k + ((m + 1 : ℕ) : ℤ) = (k + (m : ℤ)) + 1 by push_cast; ring]
    push_cast
    exact ⟨by linarith [ih.1, hstep.1], by linarith [ih.2, hstep.2]⟩

private lemma gap_sub_nat_bounds {q : ℤ → ℝ} {δ Δ : ℝ}
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ) (k : ℤ) (m : ℕ) :
    (m : ℝ) * δ ≤ q k - q (k - (m : ℤ)) ∧ q k - q (k - (m : ℤ)) ≤ (m : ℝ) * Δ := by
  have h := gap_add_nat_bounds hgap (k - (m : ℤ)) m
  rwa [sub_add_cancel] at h

private lemma exists_interval_indices {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ) (a b : ℝ) :
    ∃ n₀ n₁ : ℤ, (∀ k : ℤ, a < q k ∧ q k < b ↔ n₀ ≤ k ∧ k < n₁) ∧
      q (n₀ - 1) ≤ a ∧ a < q n₀ ∧ q (n₁ - 1) < b ∧ b ≤ q n₁ := by
  have hmono : StrictMono q := strictMono_int_of_lt_succ fun k ↦ by linarith [(hgap k).1]
  have hstep_gt : ∀ x : ℝ, ∃ k : ℤ, x < q k := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((max (x - q 0) 0) / δ)
    refine ⟨(n : ℤ), ?_⟩
    have hadd := (gap_add_nat_bounds hgap 0 n).1
    rw [zero_add] at hadd
    have hmul : max (x - q 0) 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    linarith [le_max_left (x - q 0) 0]
  have hstep_le : ∀ x : ℝ, ∃ k : ℤ, q k ≤ x := fun x ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((max (q 0 - x) 0) / δ)
    refine ⟨-(n : ℤ), ?_⟩
    have hsub := (gap_sub_nat_bounds hgap 0 n).1
    rw [zero_sub] at hsub
    have hmul : max (q 0 - x) 0 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    linarith [le_max_left (q 0 - x) 0]
  have hleast : ∀ x : ℝ, ∃ n : ℤ, q (n - 1) ≤ x ∧ x < q n := fun x ↦ by
    obtain ⟨k_lo, hk_lo⟩ := hstep_le x
    obtain ⟨k_hi, hk_hi⟩ := hstep_gt x
    have hk_lt : k_lo < k_hi := by
      by_contra hle
      linarith [hmono.monotone (not_lt.mp hle)]
    classical
    let P_fn : ℕ → Prop := fun m ↦ x < q (k_lo + (m : ℤ))
    have hex : ∃ m : ℕ, P_fn m := by
      refine ⟨(k_hi - k_lo).toNat, ?_⟩
      dsimp [P_fn]
      rwa [show k_lo + ((k_hi - k_lo).toNat : ℤ) = k_hi by omega]
    let m₀ : ℕ := Nat.find hex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have h0' : m₀ = 0 := Nat.eq_zero_of_not_pos h0
      have hs : P_fn m₀ := Nat.find_spec hex
      rw [h0'] at hs
      dsimp [P_fn] at hs
      simp only [add_zero] at hs
      linarith
    have hprev : q (k_lo + ((m₀ - 1 : ℕ) : ℤ)) ≤ x :=
      not_lt.mp (Nat.find_min hex (Nat.sub_lt hm₀_pos one_pos))
    refine ⟨k_lo + (m₀ : ℤ), ?_, Nat.find_spec hex⟩
    rwa [show k_lo + (m₀ : ℤ) - 1 = k_lo + ((m₀ - 1 : ℕ) : ℤ) by omega]
  obtain ⟨n₀, hn₀_le, hn₀_gt⟩ := hleast a
  have hleast_lt : ∀ x : ℝ, ∃ n : ℤ, q (n - 1) < x ∧ x ≤ q n := fun x ↦ by
    obtain ⟨k_lo, hk_lo⟩ := hstep_le (x - 1)
    obtain ⟨k_hi, hk_hi⟩ := hstep_gt x
    have hk_lt : k_lo < k_hi := by
      by_contra hle
      linarith [hmono.monotone (not_lt.mp hle)]
    classical
    let P_fn : ℕ → Prop := fun m ↦ x ≤ q (k_lo + (m : ℤ))
    have hex : ∃ m : ℕ, P_fn m := by
      refine ⟨(k_hi - k_lo).toNat, ?_⟩
      dsimp [P_fn]
      rw [show k_lo + ((k_hi - k_lo).toNat : ℤ) = k_hi by omega]
      exact hk_hi.le
    let m₀ : ℕ := Nat.find hex
    have hm₀_pos : 0 < m₀ := by
      by_contra h0
      have h0' : m₀ = 0 := Nat.eq_zero_of_not_pos h0
      have hs : P_fn m₀ := Nat.find_spec hex
      rw [h0'] at hs
      dsimp [P_fn] at hs
      simp only [add_zero] at hs
      linarith
    have hprev : q (k_lo + ((m₀ - 1 : ℕ) : ℤ)) < x :=
      not_le.mp (Nat.find_min hex (Nat.sub_lt hm₀_pos one_pos))
    refine ⟨k_lo + (m₀ : ℤ), ?_, Nat.find_spec hex⟩
    rwa [show k_lo + (m₀ : ℤ) - 1 = k_lo + ((m₀ - 1 : ℕ) : ℤ) by omega]
  obtain ⟨n₁, hn₁_lt, hn₁_ge⟩ := hleast_lt b
  refine ⟨n₀, n₁, fun k ↦ ⟨fun ⟨_, _⟩ ↦ ⟨?_, ?_⟩, fun ⟨hk0, _⟩ ↦ ⟨?_, ?_⟩⟩,
    hn₀_le, hn₀_gt, hn₁_lt, hn₁_ge⟩
  · by_contra hlt
    linarith [hmono.monotone (show k ≤ n₀ - 1 by omega)]
  · by_contra hge
    linarith [hmono.monotone (not_lt.mp hge)]
  · exact hn₀_gt.trans_le (hmono.monotone hk0)
  · exact (hmono.monotone (show k ≤ n₁ - 1 by omega)).trans_lt hn₁_lt

private lemma isLocallyFinite1D_of_gap {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ) :
    IsLocallyFinite1D (Set.range q) := by
  intro a b
  obtain ⟨n₀, n₁, hiff, _⟩ := exists_interval_indices hδ hgap a b
  have himg : Set.range q ∩ Set.Ioo a b = q '' (Set.Ico n₀ n₁ : Set ℤ) := by
    ext x
    simp only [mem_inter_iff, mem_range, mem_Ioo, mem_image, mem_Ico]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, (hiff k).mp hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, (hiff k).mpr hk⟩
  rw [himg]
  exact (Set.finite_Ico n₀ n₁).image q

private def blockImage (q : ℤ → ℝ) (k : ℤ) (m : ℕ) : Set ℝ :=
  (fun i : ℕ ↦ q (k + (i : ℤ))) '' Set.Iic m

private lemma blockImage_ncard {q : ℤ → ℝ} (hq : StrictMono q) (k : ℤ) (m : ℕ) :
    (blockImage q k m).ncard = m + 1 := by
  rw [blockImage, Set.ncard_image_of_injective _ (fun i j h ↦ by
    have := hq.injective h; omega)]
  have heq : (Set.Iic m : Set ℕ) = (Finset.range (m + 1) : Set ℕ) := by
    ext x
    simp
  rw [heq, Set.ncard_coe_finset, Finset.card_range]

private lemma blockImage_eq_inter_Ioo {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ) (k : ℤ) (m : ℕ) :
    blockImage q k m = Set.range q ∩ Set.Ioo (q k - δ / 2) (q (k + (m : ℤ)) + δ / 2) := by
  have hmono : StrictMono q := strictMono_int_of_lt_succ fun j ↦ by linarith [(hgap j).1]
  ext x
  simp only [blockImage, mem_image, mem_Iic, mem_inter_iff, mem_range, mem_Ioo]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨k + (i : ℤ), rfl⟩, ?_, ?_⟩
    · have := hmono.monotone (show k ≤ k + (i : ℤ) by omega); linarith
    · have := hmono.monotone (show k + (i : ℤ) ≤ k + (m : ℤ) by omega); linarith
  · rintro ⟨⟨j, rfl⟩, hj1, hj2⟩
    have hjk : k ≤ j := by
      by_contra hlt
      have hle : q j ≤ q (k - 1) := hmono.monotone (by omega)
      have hg := (hgap (k - 1)).1
      rw [sub_add_cancel] at hg
      linarith
    have hjm : j ≤ k + (m : ℤ) := by
      by_contra hgt
      have hle : q (k + (m : ℤ) + 1) ≤ q j := hmono.monotone (by omega)
      have hg := (hgap (k + (m : ℤ))).1
      linarith
    exact ⟨(j - k).toNat, by omega, by congr 1; omega⟩

private lemma blockImage_eq_inter_Ioo_clamped {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ)
    {a b : ℝ} {k : ℤ} {m : ℕ} (ha : a < q k) (hb : q (k + (m : ℤ)) < b) :
    blockImage q k m =
      Set.range q ∩ Set.Ioo (max a (q k - δ / 2)) (min b (q (k + (m : ℤ)) + δ / 2)) := by
  have hmono : StrictMono q := strictMono_int_of_lt_succ fun j ↦ by linarith [(hgap j).1]
  have hblk := blockImage_eq_inter_Ioo hδ hgap k m
  ext x
  simp only [mem_inter_iff, mem_Ioo, max_lt_iff, lt_min_iff]
  constructor
  · intro hx
    have hx' : x ∈ Set.range q ∩ Set.Ioo (q k - δ / 2) (q (k + (m : ℤ)) + δ / 2) := hblk ▸ hx
    rcases hx with ⟨i, hi, rfl⟩
    have hi' : i ≤ m := mem_Iic.mp hi
    exact ⟨hx'.1, ⟨ha.trans_le (hmono.monotone (by omega)), hx'.2.1⟩,
      ⟨(hmono.monotone (by omega)).trans_lt hb, hx'.2.2⟩⟩
  · rintro ⟨hxq, ⟨_, hx1⟩, ⟨_, hx2⟩⟩
    rw [hblk]
    exact ⟨hxq, hx1, hx2⟩

private lemma pattern_eq_blockImage {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ)
    {P : Set ℝ} (hP : ∃ a b : ℝ, P = Set.range q ∩ Set.Ioo a b) (hPne : P.Nonempty) :
    ∃ (k : ℤ) (m : ℕ), P = blockImage q k m := by
  rcases hP with ⟨a, b, rfl⟩
  obtain ⟨n₀, n₁, hiff, _⟩ := exists_interval_indices hδ hgap a b
  have hn_lt : n₀ < n₁ := by
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hPne
    have := (hiff k).mp hk
    omega
  refine ⟨n₀, (n₁ - n₀ - 1).toNat, ?_⟩
  ext x
  simp only [mem_inter_iff, mem_range, mem_Ioo, blockImage, mem_image, mem_Iic]
  constructor
  · rintro ⟨⟨k, rfl⟩, hk⟩
    have hk_int := (hiff k).mp hk
    exact ⟨(k - n₀).toNat, by omega, by congr 1; omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨n₀ + (i : ℤ), rfl⟩, (hiff (n₀ + (i : ℤ))).mpr ⟨by omega, by omega⟩⟩

private lemma blockImage_diam_bounds {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ) (k : ℤ) (m : ℕ) :
    (m : ℝ) * δ ≤ Metric.diam (blockImage q k m) ∧
      Metric.diam (blockImage q k m) ≤ (m : ℝ) * Δ := by
  have hmono : StrictMono q := strictMono_int_of_lt_succ fun j ↦ by linarith [(hgap j).1]
  have hsub : blockImage q k m ⊆ Set.Icc (q k) (q (k + (m : ℤ))) := by
    rintro _ ⟨i, hi, rfl⟩
    have hi' : i ≤ m := mem_Iic.mp hi
    exact ⟨hmono.monotone (by omega), hmono.monotone (by omega)⟩
  have hbdd : Bornology.IsBounded (blockImage q k m) := (Metric.isBounded_Icc _ _).subset hsub
  have hq0 : q k ∈ blockImage q k m := ⟨0, mem_Iic.mpr (Nat.zero_le m), by simp⟩
  have hqm : q (k + (m : ℤ)) ∈ blockImage q k m := ⟨m, mem_Iic.mpr le_rfl, rfl⟩
  have hdist : q (k + (m : ℤ)) - q k ≤ Metric.diam (blockImage q k m) := by
    have h := Metric.dist_le_diam_of_mem hbdd hqm hq0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono.monotone (by omega)))] at h
    exact h
  have hle : Metric.diam (blockImage q k m) ≤ q (k + (m : ℤ)) - q k := by
    refine Metric.diam_le_of_forall_dist_le (sub_nonneg.mpr (hmono.monotone (by omega))) ?_
    intro x hx y hy
    have hx' := hsub hx
    have hy' := hsub hy
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hx'.1, hy'.2], by linarith [hx'.2, hy'.1]⟩
  have hgb := gap_add_nat_bounds hgap k m
  exact ⟨hgb.1.trans hdist, hle.trans hgb.2⟩

private lemma blockImage_eq_blockImage_iff {q : ℤ → ℝ} (hq : StrictMono q)
    {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} :
    blockImage q k₁ m₁ = blockImage q k₂ m₂ ↔ k₁ = k₂ ∧ m₁ = m₂ := by
  constructor
  · intro heq
    have hm : m₁ = m₂ := by
      have hc := congrArg Set.ncard heq
      rw [blockImage_ncard hq, blockImage_ncard hq] at hc
      omega
    subst hm
    have hk_ge : ∀ {a b : ℤ}, blockImage q a m₁ = blockImage q b m₁ → b ≤ a := by
      intro a b hab
      have ha : q a ∈ blockImage q b m₁ := hab ▸ ⟨0, mem_Iic.mpr (Nat.zero_le m₁), by simp⟩
      rcases ha with ⟨i, _, hi⟩
      have hi_eq : b + (i : ℤ) = a := hq.injective hi
      exact (Int.le_add_of_nonneg_right (Int.natCast_nonneg i)).trans_eq hi_eq
    exact ⟨le_antisymm (hk_ge heq.symm) (hk_ge heq), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma patternEquiv_blockImage_iff {q : ℤ → ℝ} (hq : StrictMono q)
    {k₁ k₂ : ℤ} {m₁ m₂ : ℕ} :
    PatternEquiv (blockImage q k₁ m₁) (blockImage q k₂ m₂) ↔
      m₁ = m₂ ∧ ∀ i : ℕ, i ≤ m₁ → q (k₁ + (i : ℤ)) - q k₁ = q (k₂ + (i : ℤ)) - q k₂ := by
  constructor
  · rintro ⟨t, ht⟩
    have hm : m₁ = m₂ := by
      have hc := (PatternEquiv.translate (blockImage q k₁ m₁) t).ncard_eq
      rw [ht, blockImage_ncard hq, blockImage_ncard hq] at hc
      omega
    subst hm
    let g₁ : Fin (m₁ + 1) → ℝ := fun i ↦ q (k₁ + (i.1 : ℤ)) + t
    let g₂ : Fin (m₁ + 1) → ℝ := fun i ↦ q (k₂ + (i.1 : ℤ))
    have hg₁ : StrictMono g₁ := fun i j hij ↦ by
      have := hq (Int.add_lt_add_left (Int.ofNat_lt.mpr hij) k₁)
      dsimp [g₁]; linarith
    have hg₂ : StrictMono g₂ := fun i j hij ↦
      hq (Int.add_lt_add_left (Int.ofNat_lt.mpr hij) k₂)
    have hrange : Set.range g₁ = Set.range g₂ := by
      have hr1 : Set.range g₁ = (· + t) '' blockImage q k₁ m₁ := by
        ext x
        simp only [mem_range, g₁, blockImage, mem_image, mem_Iic]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨q (k₁ + (i.1 : ℤ)), ⟨i.1, Nat.le_of_lt_succ i.2, rfl⟩, hi⟩,
          fun ⟨_, ⟨a, ha, rfl⟩, hx⟩ ↦ ⟨⟨a, Nat.lt_succ_of_le ha⟩, hx⟩⟩
      have hr2 : Set.range g₂ = blockImage q k₂ m₁ := by
        ext x
        simp only [mem_range, g₂, blockImage, mem_image, mem_Iic]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, Nat.le_of_lt_succ i.2, hi⟩,
          fun ⟨a, ha, hx⟩ ↦ ⟨⟨a, Nat.lt_succ_of_le ha⟩, hx⟩⟩
      rw [hr1, hr2, ht]
    have hgeq : g₁ = g₂ := (hg₁.range_inj_of_wellFoundedLT hg₂).mp hrange
    have hiso : ∀ i : ℕ, (hi : i < m₁ + 1) → q (k₁ + (i : ℤ)) + t = q (k₂ + (i : ℤ)) :=
      fun i hi ↦ congrFun hgeq ⟨i, hi⟩
    have h0 := hiso 0 (Nat.zero_lt_succ m₁)
    simp only [Nat.cast_zero, add_zero] at h0
    exact ⟨rfl, fun i hi ↦ by linarith [hiso i (Nat.lt_succ_of_le hi), h0]⟩
  · rintro ⟨rfl, hdiff⟩
    refine ⟨q k₂ - q k₁, ?_⟩
    ext x
    simp only [blockImage, mem_image, mem_Iic]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by linarith [hdiff i hi]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨q (k₁ + (i : ℤ)), ⟨i, hi, rfl⟩, by linarith [hdiff i hi]⟩

private lemma patternSet_eq_image_filter {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ)
    {k₀ : ℤ} {m : ℕ} {a b : ℝ} {n₀ n₁ : ℤ}
    (hiff : ∀ k : ℤ, a < q k ∧ q k < b ↔ n₀ ≤ k ∧ k < n₁) :
    {Q : Set ℝ |
        Q ⊆ Set.Ioo a b ∧ PatternEquiv (blockImage q k₀ m) Q ∧
          ∃ a' b' : ℝ, Q = Set.range q ∩ Set.Ioo a' b'} =
      (fun j : ℤ ↦ blockImage q j m) ''
        {j : ℤ | n₀ ≤ j ∧ j + (m : ℤ) < n₁ ∧
          PatternEquiv (blockImage q k₀ m) (blockImage q j m)} := by
  have hmono : StrictMono q := strictMono_int_of_lt_succ fun j ↦ by linarith [(hgap j).1]
  ext Q
  simp only [Set.mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hQ_sub, hQ_equiv, a', b', hQ_eq⟩
    have hQ_ne : Q.Nonempty :=
      hQ_equiv.nonempty_iff.mp ⟨q k₀, 0, mem_Iic.mpr (Nat.zero_le m), by simp⟩
    obtain ⟨j, m', hQ_blk⟩ := pattern_eq_blockImage hδ hgap ⟨a', b', hQ_eq⟩ hQ_ne
    have hm_eq : m = m' := ((patternEquiv_blockImage_iff hmono).mp (hQ_blk ▸ hQ_equiv)).1
    subst hm_eq
    have hj0_mem : q j ∈ Set.Ioo a b :=
      hQ_sub (hQ_blk.symm ▸ ⟨0, mem_Iic.mpr (Nat.zero_le m), by simp⟩)
    have hjm_mem : q (j + (m : ℤ)) ∈ Set.Ioo a b :=
      hQ_sub (hQ_blk.symm ▸ ⟨m, mem_Iic.mpr le_rfl, rfl⟩)
    exact ⟨j, ⟨((hiff j).mp hj0_mem).1, ((hiff (j + (m : ℤ))).mp hjm_mem).2,
      hQ_blk ▸ hQ_equiv⟩, hQ_blk.symm⟩
  · rintro ⟨j, ⟨hj0, hjm, hpeq⟩, rfl⟩
    have hsub : blockImage q j m ⊆ Set.Ioo a b := by
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i ≤ m := mem_Iic.mp hi
      exact (hiff (j + (i : ℤ))).mpr ⟨by omega, by omega⟩
    exact ⟨hsub, hpeq, q j - δ / 2, q (j + (m : ℤ)) + δ / 2, blockImage_eq_inter_Ioo hδ hgap j m⟩

private lemma patternCount_blockImage_eq {q : ℤ → ℝ} {δ Δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ)
    {k₀ : ℤ} {m : ℕ} {a b : ℝ} {n₀ n₁ : ℤ}
    (hiff : ∀ k : ℤ, a < q k ∧ q k < b ↔ n₀ ≤ k ∧ k < n₁) :
    patternCount (Set.range q) (blockImage q k₀ m) a b =
      {j : ℤ | n₀ ≤ j ∧ j + (m : ℤ) < n₁ ∧
        PatternEquiv (blockImage q k₀ m) (blockImage q j m)}.ncard := by
  have hmono : StrictMono q := strictMono_int_of_lt_succ fun j ↦ by linarith [(hgap j).1]
  rw [patternCount_def, patternSet_eq_image_filter hδ hgap hiff,
    Set.ncard_image_of_injective _ (fun j₁ j₂ h ↦ ((blockImage_eq_blockImage_iff hmono).mp h).1)]

end SequenceBlocks

/-! ### 3. Sturmian Quasicrystals and Aperiodicity -/

section SturmianQuasicrystal

/-- `omegaAlphaRho α ρ` is locally finite for `0 ≤ α < 1` and `0 < ρ`. -/
theorem isLocallyFinite1D_omegaAlphaRho {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 < ρ) :
    IsLocallyFinite1D (omegaAlphaRho α ρ) :=
  isLocallyFinite1D_of_gap (lt_min one_pos hρ) (beattyQuasiPoint_succ_sub_bounds hα0 hα1)

/-- `omegaAlphaRho α ρ` has finite local complexity for `0 ≤ α < 1` and `0 < ρ`. -/
theorem hasFiniteLocalComplexity1D_omegaAlphaRho {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ : 0 < ρ) :
    HasFiniteLocalComplexity1D (omegaAlphaRho α ρ) := by
  refine ⟨isLocallyFinite1D_omegaAlphaRho hα0 hα1 hρ, ?_⟩
  let C : Set (Quotient patternEquivSetoid) :=
    {Quotient.mk patternEquivSetoid ({0, 1} : Set ℝ),
     Quotient.mk patternEquivSetoid ({0, ρ} : Set ℝ)}
  have hC_fin : C.Finite :=
    (Set.finite_singleton (Quotient.mk patternEquivSetoid ({0, ρ} : Set ℝ))).insert
      (Quotient.mk patternEquivSetoid ({0, 1} : Set ℝ))
  refine hC_fin.subset ?_
  rintro _ ⟨P, ⟨a, b, rfl, hcard⟩, rfl⟩
  have hPne : (omegaAlphaRho α ρ ∩ Set.Ioo a b).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hcard
    omega
  obtain ⟨k, m, heq⟩ := pattern_eq_blockImage (lt_min one_pos hρ)
    (beattyQuasiPoint_succ_sub_bounds hα0 hα1) ⟨a, b, rfl⟩ hPne
  have hm : m = 1 := by
    have hc := congrArg Set.ncard heq
    rw [← omegaAlphaRho_def, hcard, blockImage_ncard (strictMono_beattyQuasiPoint hα0 hα1 hρ)] at hc
    omega
  subst hm
  have hP_pair : omegaAlphaRho α ρ ∩ Set.Ioo a b =
      {beattyQuasiPoint α ρ k, beattyQuasiPoint α ρ (k + 1)} := by
    rw [omegaAlphaRho_def, heq]
    ext x
    simp only [blockImage, mem_image, mem_Iic, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · left; simp
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨0, zero_le_one, by simp⟩
      · exact ⟨1, le_rfl, by simp⟩
  have hgap := beattyQuasiPoint_sub_pred α ρ (k + 1)
  rw [add_sub_cancel_right] at hgap
  rcases beattyStep_mem_zero_one hα0 hα1 (k + 1) with h0 | h1
  · rw [h0, Int.cast_zero, mul_zero, add_zero] at hgap
    left
    apply Quotient.sound
    change PatternEquiv (omegaAlphaRho α ρ ∩ Set.Ioo a b) {0, 1}
    rw [hP_pair]
    refine ⟨-beattyQuasiPoint α ρ k, ?_⟩
    ext z
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; ring
      · right; linarith
    · intro hz
      rcases hz with hz | hz <;> rw [hz]
      · exact ⟨beattyQuasiPoint α ρ k, Or.inl rfl, by ring⟩
      · exact ⟨beattyQuasiPoint α ρ (k + 1), Or.inr rfl, by linarith⟩
  · rw [h1, Int.cast_one, mul_one, add_sub_cancel] at hgap
    right
    apply Quotient.sound
    change PatternEquiv (omegaAlphaRho α ρ ∩ Set.Ioo a b) {0, ρ}
    rw [hP_pair]
    refine ⟨-beattyQuasiPoint α ρ k, ?_⟩
    ext z
    simp only [mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · left; ring
      · right; linarith
    · intro hz
      rcases hz with hz | hz <;> rw [hz]
      · exact ⟨beattyQuasiPoint α ρ k, Or.inl rfl, by ring⟩
      · exact ⟨beattyQuasiPoint α ρ (k + 1), Or.inr rfl, by linarith⟩

private lemma beattyQuasiPoint_sub_of_biSlice_eq {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k₁ k₂ : ℤ} {m : ℕ}
    (hslice : InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₁ + 1) m =
      InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₂ + 1) m) :
    ∀ i : ℕ, i ≤ m →
      beattyQuasiPoint α ρ (k₁ + (i : ℤ)) - beattyQuasiPoint α ρ k₁ =
        beattyQuasiPoint α ρ (k₂ + (i : ℤ)) - beattyQuasiPoint α ρ k₂ := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hlen1 : i < (InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₁ + 1) m).length := by
      simpa using hi
    have hlen2 : i < (InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₂ + 1) m).length := by
      simpa using hi
    have hget : Dynamics.sturmianSeq α 0 (k₁ + 1 + (i : ℤ)) =
        Dynamics.sturmianSeq α 0 (k₂ + 1 + (i : ℤ)) := by
      have h := congrArg (fun l : List Bool ↦ l[i]?) hslice
      simp only [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
        Option.some.injEq, InfiniteWord.getElem_biSlice] at h
      exact h
    have hst : beattyStep α (k₁ + 1 + (i : ℤ)) = beattyStep α (k₂ + 1 + (i : ℤ)) := by
      rw [beattyStep_eq_ite_sturmianSeq hα0 hα1, beattyStep_eq_ite_sturmianSeq hα0 hα1, hget]
    have hg1 := beattyQuasiPoint_sub_pred α ρ (k₁ + 1 + (i : ℤ))
    have hg2 := beattyQuasiPoint_sub_pred α ρ (k₂ + 1 + (i : ℤ))
    rw [show k₁ + 1 + (i : ℤ) - 1 = k₁ + (i : ℤ) by ring] at hg1
    rw [show k₂ + 1 + (i : ℤ) - 1 = k₂ + (i : ℤ) by ring] at hg2
    have hk1' : k₁ + ((i + 1 : ℕ) : ℤ) = k₁ + 1 + (i : ℤ) := by push_cast; ring
    have hk2' : k₂ + ((i + 1 : ℕ) : ℤ) = k₂ + 1 + (i : ℤ) := by push_cast; ring
    rw [hk1', hk2']
    rw [hst] at hg1
    linarith [ih (Nat.le_of_succ_le hi)]

private lemma biSlice_eq_of_beattyQuasiPoint_sub {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : ρ ≠ 1) {k₁ k₂ : ℤ} {m : ℕ}
    (hdiff : ∀ i : ℕ, i ≤ m →
      beattyQuasiPoint α ρ (k₁ + (i : ℤ)) - beattyQuasiPoint α ρ k₁ =
        beattyQuasiPoint α ρ (k₂ + (i : ℤ)) - beattyQuasiPoint α ρ k₂) :
    InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₁ + 1) m =
      InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₂ + 1) m := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [InfiniteWord.length_biSlice] at hi
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  have hd1 := hdiff i hi.le
  have hd2 := hdiff (i + 1) hi
  rw [show k₁ + ((i + 1 : ℕ) : ℤ) = k₁ + 1 + (i : ℤ) by push_cast; ring,
    show k₂ + ((i + 1 : ℕ) : ℤ) = k₂ + 1 + (i : ℤ) by push_cast; ring] at hd2
  have hg1 := beattyQuasiPoint_sub_pred α ρ (k₁ + 1 + (i : ℤ))
  have hg2 := beattyQuasiPoint_sub_pred α ρ (k₂ + 1 + (i : ℤ))
  rw [show k₁ + 1 + (i : ℤ) - 1 = k₁ + (i : ℤ) by ring] at hg1
  rw [show k₂ + 1 + (i : ℤ) - 1 = k₂ + (i : ℤ) by ring] at hg2
  have hmul : (ρ - 1) * (beattyStep α (k₁ + 1 + (i : ℤ)) : ℝ) =
      (ρ - 1) * (beattyStep α (k₂ + 1 + (i : ℤ)) : ℝ) := by linarith
  have hst : beattyStep α (k₁ + 1 + (i : ℤ)) = beattyStep α (k₂ + 1 + (i : ℤ)) := by
    exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr hρ) hmul
  rw [beattyStep_eq_ite_sturmianSeq hα0 hα1, beattyStep_eq_ite_sturmianSeq hα0 hα1] at hst
  cases h1 : Dynamics.sturmianSeq α 0 (k₁ + 1 + (i : ℤ)) <;>
    cases h2 : Dynamics.sturmianSeq α 0 (k₂ + 1 + (i : ℤ)) <;>
    simp_all

private lemma infix_biSlice_exists {β : Type*} {w : ℤ → β} {u : List β} {j : ℤ} {R : ℕ}
    (h : u <:+: InfiniteWord.biSlice w j R) :
    ∃ i : ℤ, j ≤ i ∧ i + (u.length : ℤ) ≤ j + (R : ℤ) ∧
      InfiniteWord.biSlice w i u.length = u := by
  rcases h with ⟨s, t, hst⟩
  have hlen : s.length + u.length + t.length = R := by
    have hl := congrArg List.length hst
    simp only [List.length_append, InfiniteWord.length_biSlice] at hl
    omega
  refine ⟨j + (s.length : ℤ), by omega, by omega, ?_⟩
  have hdrop := congrArg (List.drop s.length) hst
  rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
    InfiniteWord.biSlice_drop] at hdrop
  have htake := congrArg (List.take u.length) hdrop
  rw [List.take_append_of_le_length le_rfl, List.take_length, InfiniteWord.biSlice_take,
    Nat.min_eq_left (by omega)] at htake
  exact htake.symm

/-- For irrational `α ∈ (0, 1)` and `ρ > 0`, `omegaAlphaRho α ρ` is repetitive. -/
theorem isRepetitive1D_omegaAlphaRho {α ρ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (hρ : 0 < ρ) :
    IsRepetitive1D (omegaAlphaRho α ρ) := by
  classical
  let q := beattyQuasiPoint α ρ
  let δ : ℝ := min 1 ρ
  let Δ : ℝ := max 1 ρ
  have hδ : 0 < δ := lt_min one_pos hρ
  have hΔ : 0 < Δ := lt_of_lt_of_le hδ min_le_max
  have hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ :=
    beattyQuasiPoint_succ_sub_bounds hα.1.le hα.2
  have hq : StrictMono q := strictMono_beattyQuasiPoint hα.1.le hα.2 hρ
  refine ⟨⟨q 0, 0, rfl⟩, fun R _ ↦ ?_⟩
  let m_max : ℕ := Nat.floor (R / δ)
  let X := Dynamics.sturmianSubshift α
  have hmin :=
    (SymbolicDynamics.FullShift.Subshift.isMinimalSubset_restrictShift_iff_forall_exists_infix X).mp
      (Dynamics.isMinimalSubset_sturmianSubshift hα hα_irr)
  let W : Finset (List Bool) :=
    (Finset.range (m_max + 1)).biUnion fun m ↦ (X.biLanguageOfLength_finite m).toFinset
  have hW_sub : ∀ u ∈ W, u ∈ X.biLanguage := fun u hu ↦ by
    rcases Finset.mem_biUnion.mp hu with ⟨m, _, hm⟩
    have hm' := (X.biLanguageOfLength_finite m).mem_toFinset.mp hm
    rw [SymbolicDynamics.FullShift.Subshift.mem_biLanguage_iff_mem_biLanguageOfLength]
    rwa [X.length_eq_of_mem_biLanguageOfLength hm']
  choose L_fun hL_fun using fun u (hu : u ∈ X.biLanguage) ↦ hmin.2 u hu
  let f_L : List Bool → ℕ := fun v ↦ if hv : v ∈ X.biLanguage then L_fun v hv else 0
  let L : ℕ := W.sup f_L
  let M : ℝ := ((L : ℝ) + 3) * Δ
  refine ⟨M, by positivity, fun a b hab c d hdiam ↦ ?_⟩
  rcases (omegaAlphaRho α ρ ∩ Set.Ioo c d).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨a', b', ha', _, hb'b, hdisj⟩ :=
      (isLocallyFinite1D_omegaAlphaRho hα.1.le hα.2 hρ).exists_Ioo_disjoint
        (by linarith [show 0 < M by positivity] : a < b)
    exact ⟨0, a', b', ha', hb'b, by rw [hemp, image_empty, hdisj]⟩
  · obtain ⟨k₀, m, heq⟩ := pattern_eq_blockImage hδ hgap ⟨c, d, rfl⟩ hne
    have hmbd := (blockImage_diam_bounds hδ hgap k₀ m).1
    rw [← heq] at hmbd
    have hm_le : m ≤ m_max := Nat.le_floor ((le_div_iff₀ hδ).mpr (hmbd.trans hdiam))
    let u : List Bool := InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₀ + 1) m
    have hu_mem : u ∈ X.biLanguageOfLength m := by
      dsimp [X]
      rw [Dynamics.sturmianSubshift_def,
        SymbolicDynamics.FullShift.Subshift.biLanguageOfLength_hull_singleton]
      exact ⟨k₀ + 1, rfl⟩
    have huW : u ∈ W := Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le),
        (X.biLanguageOfLength_finite m).mem_toFinset.mpr hu_mem⟩
    have hu_lang : u ∈ X.biLanguage := hW_sub u huW
    have hL_le : L_fun u hu_lang ≤ L := by
      have hsup : f_L u ≤ W.sup f_L := Finset.le_sup (f := f_L) huW
      have hfu : f_L u = L_fun u hu_lang := by
        dsimp only [f_L]
        split_ifs
        exact rfl
      exact hfu ▸ hsup
    obtain ⟨n₀, n₁, hiff, hq_n0_le, _ha_lt, _hb_lt, hq_n1_ge⟩ :=
      exists_interval_indices hδ hgap a b
    have hL_fit : n₀ + (L : ℤ) + 1 < n₁ := by
      by_contra hle
      have hn_diff : (n₁ - 1) - n₀ ≤ (L : ℤ) := by omega
      have hstep_n0 := (hgap (n₀ - 1)).2
      rw [sub_add_cancel] at hstep_n0
      have hstep_n1 := (hgap (n₁ - 1)).2
      rw [sub_add_cancel] at hstep_n1
      rcases le_or_gt 0 ((n₁ - 1) - n₀) with hnn | hneg
      · obtain ⟨d_nat, hd_nat⟩ := Int.eq_ofNat_of_zero_le hnn
        have h1 := (gap_add_nat_bounds hgap n₀ d_nat).2
        have hqn : n₀ + (d_nat : ℤ) = n₁ - 1 := by omega
        rw [hqn] at h1
        have hd_leL : (d_nat : ℝ) ≤ (L : ℝ) := by exact_mod_cast (hd_nat ▸ hn_diff)
        have hmul_le : (d_nat : ℝ) * Δ ≤ (L : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right hd_leL hΔ.le
        have _hba : b - a ≤ q n₁ - q (n₀ - 1) := by linarith
        have _htel : q n₁ - q (n₀ - 1) =
            (q n₁ - q (n₁ - 1)) + (q (n₁ - 1) - q n₀) + (q n₀ - q (n₀ - 1)) := by ring
        dsimp [M] at hab
        linarith
      · have hle_n : q (n₁ - 1) ≤ q n₀ := hq.monotone (by omega)
        have _hba : b - a ≤ q n₁ - q (n₀ - 1) := by linarith
        have hnn_L : 0 ≤ (L : ℝ) * Δ := by positivity
        dsimp [M] at hab
        linarith
    let v : List Bool :=
      InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (n₀ + 1) (L_fun u hu_lang)
    have hv_mem : v ∈ X.biLanguageOfLength (L_fun u hu_lang) := by
      dsimp [X]
      rw [Dynamics.sturmianSubshift_def,
        SymbolicDynamics.FullShift.Subshift.biLanguageOfLength_hull_singleton]
      exact ⟨n₀ + 1, rfl⟩
    obtain ⟨i_pos, hi_lo, hi_hi, hi_eq⟩ := infix_biSlice_exists (hL_fun u hu_lang v hv_mem)
    let j : ℤ := i_pos - 1
    have hj_lo : n₀ ≤ j := by omega
    have hj_hi : j + (m : ℤ) < n₁ := by
      have hulen : u.length = m := InfiniteWord.length_biSlice _ _ _
      omega
    have hslice_eq : InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (j + 1) m = u := by
      rw [show j + 1 = i_pos by omega]
      simpa [u, InfiniteWord.length_biSlice] using hi_eq
    have hdiff := beattyQuasiPoint_sub_of_biSlice_eq hα.1 hα.2 (ρ := ρ) hslice_eq.symm
    rcases (patternEquiv_blockImage_iff hq).mpr ⟨rfl, hdiff⟩ with ⟨t, ht⟩
    have hja : a < q j := ((hiff j).mpr ⟨hj_lo, by omega⟩).1
    have hjb : q (j + (m : ℤ)) < b := ((hiff (j + (m : ℤ))).mpr ⟨by omega, hj_hi⟩).2
    refine ⟨t, max a (q j - δ / 2), min b (q (j + (m : ℤ)) + δ / 2),
      le_max_left _ _, min_le_left _ _, ?_⟩
    rw [omegaAlphaRho_def, heq, ht]
    exact blockImage_eq_inter_Ioo_clamped hδ hgap hja hjb

/-- For irrational `α ∈ (0, 1)` and `ρ > 0`, `omegaAlphaRho α ρ` is quasi-periodic. -/
theorem isQuasiPeriodic1D_omegaAlphaRho {α ρ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (hρ : 0 < ρ) :
    IsQuasiPeriodic1D (omegaAlphaRho α ρ) :=
  ⟨hasFiniteLocalComplexity1D_omegaAlphaRho hα.1.le hα.2 hρ,
    isRepetitive1D_omegaAlphaRho hα hα_irr hρ⟩

/-- If `a_k < b_k` is a nested sequence of bounded open intervals with unbounded lengths, then
`Tendsto (fun k ↦ b k - a k) atTop atTop`. -/
private lemma tendsto_sub_atTop_of_nested_unbounded {a b : ℕ → ℝ}
    (hab : ∀ k : ℕ, a k < b k)
    (hnest : ∀ k : ℕ, Set.Ioo (a k) (b k) ⊆ Set.Ioo (a (k + 1)) (b (k + 1)))
    (hunbdd : ¬ BddAbove (Set.range fun k : ℕ ↦ b k - a k)) :
    Tendsto (fun k : ℕ ↦ b k - a k) atTop atTop := by
  have hmono : Monotone fun k : ℕ ↦ b k - a k := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hsub := (Set.Ioo_subset_Ioo_iff (hab k)).mp (hnest k)
    linarith [hsub.1, hsub.2]
  exact tendsto_atTop_atTop.mpr fun M ↦ by
    have hnot : ¬ (∀ k : ℕ, b k - a k ≤ M) := fun hall ↦
      hunbdd ⟨M, by rintro _ ⟨k, rfl⟩; exact hall k⟩
    push Not at hnot
    rcases hnot with ⟨k₀, hk₀⟩
    exact ⟨k₀, fun k hk ↦ hk₀.le.trans (hmono hk)⟩

/-- Index-count ratio asymptotic `(n₁(k) - n₀(k)) / (b_k - a_k) → 1 / (1 + (ρ - 1) α)` for general
bounded-error affine sequences `|q k - k * slope| ≤ M`. -/
private lemma tendsto_index_diff_div_length_of_affine_bound {q : ℤ → ℝ} {slope M Δ : ℝ}
    (hslope_pos : 0 < slope) (hM : 0 ≤ M) (hΔ : 0 < Δ)
    (hgap_hi : ∀ k : ℤ, q (k + 1) - q k ≤ Δ)
    (happrox : ∀ k : ℤ, |q k - (k : ℝ) * slope| ≤ M)
    {a b : ℕ → ℝ} (h_len : Tendsto (fun k : ℕ ↦ b k - a k) atTop atTop)
    {n₀ n₁ : ℕ → ℤ}
    (hn₀_le : ∀ k : ℕ, q (n₀ k - 1) ≤ a k)
    (ha_lt : ∀ k : ℕ, a k < q (n₀ k))
    (hb_lt : ∀ k : ℕ, q (n₁ k - 1) < b k)
    (hn₁_ge : ∀ k : ℕ, b k ≤ q (n₁ k)) :
    Tendsto (fun k : ℕ ↦ (((n₁ k - n₀ k : ℤ) : ℝ)) / (b k - a k))
      atTop (𝓝 (1 / slope)) := by
  let C : ℝ := 2 * Δ + 2 * M
  have _hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ k : ℕ,
      |((n₁ k - n₀ k : ℤ) : ℝ) * slope - (b k - a k)| ≤ C := fun k ↦ by
    have hgap0 := hgap_hi (n₀ k - 1)
    rw [sub_add_cancel] at hgap0
    have hgap1 := hgap_hi (n₁ k - 1)
    rw [sub_add_cancel] at hgap1
    have hq_approx0 := abs_le.mp (happrox (n₀ k))
    have hq_approx1 := abs_le.mp (happrox (n₁ k))
    have hcast : ((n₁ k - n₀ k : ℤ) : ℝ) * slope =
        (n₁ k : ℝ) * slope - (n₀ k : ℝ) * slope := by push_cast; ring
    rw [hcast, abs_le]
    have hba_lo : q (n₁ k) - Δ - q (n₀ k) ≤ b k - a k := by linarith [hb_lt k, ha_lt k]
    have hba_hi : b k - a k ≤ q (n₁ k) - q (n₀ k) + Δ := by linarith [hn₁_ge k, hn₀_le k]
    dsimp [C]
    exact ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp h_len ((C + 1) / (ε * slope)))
  refine ⟨K, fun k hk ↦ ?_⟩
  have hlen_gt : (C + 1) / (ε * slope) ≤ b k - a k := hK k hk
  have hlen_pos : 0 < b k - a k := lt_of_lt_of_le (by positivity) hlen_gt
  rw [Real.dist_eq]
  have hdiff_eq : (((n₁ k - n₀ k : ℤ) : ℝ) / (b k - a k)) - 1 / slope =
      (((n₁ k - n₀ k : ℤ) : ℝ) * slope - (b k - a k)) / ((b k - a k) * slope) := by
    field_simp
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hlen_pos hslope_pos)]
  have h1 : |((n₁ k - n₀ k : ℤ) : ℝ) * slope - (b k - a k)| / ((b k - a k) * slope) ≤
      C / ((b k - a k) * slope) :=
    div_le_div_of_nonneg_right (hbound k) (mul_pos hlen_pos hslope_pos).le
  have h2 : C < (b k - a k) * (ε * slope) := by
    have := (div_le_iff₀ (mul_pos hε hslope_pos)).mp hlen_gt
    linarith
  have h3 : C / ((b k - a k) * slope) < ε := by
    rw [div_lt_iff₀ (mul_pos hlen_pos hslope_pos)]
    linarith
  exact lt_of_le_of_lt h1 h3

/-- Combinatorial bridge between `InfiniteWord.wordOccurrenceCount` on `biSlice` and the set of
block starting indices. -/
private lemma wordOccurrenceCount_biSlice_eq_ncard (α : ℝ) (i₀ : ℤ) (m N : ℕ)
    (k₀ : ℤ) :
    InfiniteWord.wordOccurrenceCount
      (InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₀ + 1) m)
      (InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (i₀ + 1) N) =
      {j : ℤ | i₀ ≤ j ∧ j < i₀ + (N : ℤ) ∧ j + (m : ℤ) ≤ i₀ + (N : ℤ) ∧
        InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (k₀ + 1) m =
          InfiniteWord.biSlice (Dynamics.sturmianSeq α 0) (j + 1) m}.ncard := by
  let w := Dynamics.sturmianSeq α 0
  let u := InfiniteWord.biSlice w (k₀ + 1) m
  let v := InfiniteWord.biSlice w (i₀ + 1) N
  have hulen : u.length = m := InfiniteWord.length_biSlice _ _ _
  have hvlen : v.length = N := InfiniteWord.length_biSlice _ _ _
  rw [InfiniteWord.wordOccurrenceCount_def, hvlen, hulen]
  let F : Finset ℕ := (Finset.range N).filter
    fun p : ℕ ↦ p + m ≤ N ∧ (v.drop p).take m = u
  change F.card = _
  have himg : {j : ℤ | i₀ ≤ j ∧ j < i₀ + (N : ℤ) ∧ j + (m : ℤ) ≤ i₀ + (N : ℤ) ∧
      u = InfiniteWord.biSlice w (j + 1) m} =
      (fun p : ℕ ↦ i₀ + (p : ℤ)) '' (F : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, mem_image, Finset.mem_coe, F, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hj0, hjlt, hjN, hju⟩
      refine ⟨(j - i₀).toNat, ⟨by omega, by omega, ?_⟩, by omega⟩
      dsimp [v]
      rw [InfiniteWord.biSlice_drop, InfiniteWord.biSlice_take, Nat.min_eq_left (by omega)]
      rw [show i₀ + 1 + (((j - i₀).toNat : ℕ) : ℤ) = j + 1 by omega]
      exact hju.symm
    · rintro ⟨p, ⟨hp_lt, hp_le, hp_eq⟩, rfl⟩
      refine ⟨by omega, by omega, by omega, ?_⟩
      dsimp [v] at hp_eq
      rw [InfiniteWord.biSlice_drop, InfiniteWord.biSlice_take, Nat.min_eq_left (by omega)] at hp_eq
      rw [show i₀ + (p : ℤ) + 1 = i₀ + 1 + (p : ℤ) by ring]
      exact hp_eq.symm
  rw [himg, Set.ncard_image_of_injective _ (fun a b h ↦ by omega), Set.ncard_coe_finset]

/-- Uniform pattern distribution for trivial/equidistant sequences (`q k = k * slope` or `m = 0`).
-/
private lemma uniform_pattern_density_of_all_equiv {q : ℤ → ℝ} {δ Δ slope M : ℝ}
    (hδ : 0 < δ) (hΔ : 0 < Δ) (hslope_pos : 0 < slope) (hM : 0 ≤ M)
    (hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ)
    (happrox : ∀ k : ℤ, |q k - (k : ℝ) * slope| ≤ M)
    {k₀ : ℤ} {m : ℕ}
    (hpeq_all : ∀ j : ℤ, PatternEquiv (blockImage q k₀ m) (blockImage q j m)) :
    ∀ a b : ℕ → ℝ,
      (∀ k : ℕ, a k < b k) →
      (∀ k : ℕ, Set.Ioo (a k) (b k) ⊆ Set.Ioo (a (k + 1)) (b (k + 1))) →
      (¬ BddAbove (Set.range fun k : ℕ ↦ b k - a k)) →
      Tendsto (fun k : ℕ ↦ (patternCount (Set.range q) (blockImage q k₀ m) (a k) (b k) : ℝ) /
        (b k - a k)) atTop (𝓝 (1 / slope)) := by
  have hq : StrictMono q := strictMono_int_of_lt_succ fun j ↦ by linarith [(hgap j).1]
  intro a b hab hnest hunbdd
  have h_len := tendsto_sub_atTop_of_nested_unbounded hab hnest hunbdd
  choose n₀ n₁ hiff hn₀_le ha_lt hb_lt hn₁_ge using
    fun k : ℕ ↦ exists_interval_indices hδ hgap (a k) (b k)
  have hcount_diff : ∀ k : ℕ,
      |(patternCount (Set.range q) (blockImage q k₀ m) (a k) (b k) : ℝ) -
        ((n₁ k - n₀ k : ℤ) : ℝ)| ≤ (m : ℝ) + 1 := fun k ↦ by
    rw [patternCount_blockImage_eq hδ hgap (hiff k)]
    have hset : {j : ℤ | n₀ k ≤ j ∧ j + (m : ℤ) < n₁ k ∧
        PatternEquiv (blockImage q k₀ m) (blockImage q j m)} =
        Set.Ico (n₀ k) (n₁ k - (m : ℤ)) := by
      ext j
      simp only [Set.mem_ofPred_eq, mem_Ico, hpeq_all j, and_true]
      omega
    rw [hset]
    have hcard : (Set.Ico (n₀ k) (n₁ k - (m : ℤ))).ncard =
        (n₁ k - (m : ℤ) - n₀ k).toNat := by
      have heq_fin : (Set.Ico (n₀ k) (n₁ k - (m : ℤ)) : Set ℤ) =
          (Finset.Ico (n₀ k) (n₁ k - (m : ℤ)) : Set ℤ) := by simp
      rw [heq_fin, Set.ncard_coe_finset, Int.card_Ico]
    rw [hcard, abs_le]
    rcases le_or_gt (n₀ k + (m : ℤ)) (n₁ k) with hge | hlt
    · have hval : (((n₁ k - (m : ℤ) - n₀ k).toNat : ℕ) : ℝ) =
          ((n₁ k - n₀ k : ℤ) : ℝ) - (m : ℝ) := by
        have hnn : 0 ≤ n₁ k - (m : ℤ) - n₀ k := by omega
        have hcast : ((n₁ k - (m : ℤ) - n₀ k).toNat : ℤ) = n₁ k - (m : ℤ) - n₀ k :=
          Int.toNat_of_nonneg hnn
        exact_mod_cast (by omega : ((n₁ k - (m : ℤ) - n₀ k).toNat : ℤ) =
          (n₁ k - n₀ k) - (m : ℤ))
      rw [hval]
      have _hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      exact ⟨by linarith, by linarith⟩
    · have h0 : (n₁ k - (m : ℤ) - n₀ k).toNat = 0 := Int.toNat_of_nonpos (by omega)
      have hn_lo : n₀ k ≤ n₁ k := by
        by_contra hc
        have := hq.monotone (show n₁ k ≤ n₀ k - 1 by omega)
        linarith [hn₀_le k, hn₁_ge k, hab k]
      rw [h0, Nat.cast_zero]
      have hhi : ((n₁ k - n₀ k : ℤ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : n₁ k - n₀ k ≤ (m : ℤ))
      have hlo : (0 : ℝ) ≤ ((n₁ k - n₀ k : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hn_lo
      exact ⟨by linarith, by linarith⟩
  have h_idx := tendsto_index_diff_div_length_of_affine_bound hslope_pos hM hΔ
    (fun j ↦ (hgap j).2) happrox h_len hn₀_le ha_lt hb_lt hn₁_ge
  have h_err : Tendsto (fun k : ℕ ↦
      ((patternCount (Set.range q) (blockImage q k₀ m) (a k) (b k) : ℝ) -
        ((n₁ k - n₀ k : ℤ) : ℝ)) / (b k - a k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ ((m : ℝ) + 1) / (b k - a k)) (fun k ↦ ?_)
      ((tendsto_const_nhds (x := (m : ℝ) + 1)).div_atTop h_len)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr (hab k))]
    exact div_le_div_of_nonneg_right (hcount_diff k) (sub_pos.mpr (hab k)).le
  have hsum := h_idx.add h_err
  rw [add_zero] at hsum
  exact hsum.congr fun k ↦ by ring

/-- For irrational `α ∈ (0, 1)` and `ρ > 0`, `omegaAlphaRho α ρ` is a 1D quasicrystal. -/
theorem isQuasicrystal1D_omegaAlphaRho {α ρ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (hρ : 0 < ρ) :
    IsQuasicrystal1D (omegaAlphaRho α ρ) := by
  refine ⟨isQuasiPeriodic1D_omegaAlphaRho hα hα_irr hρ, fun P hP hPne ↦ ?_⟩
  let q := beattyQuasiPoint α ρ
  let δ : ℝ := min 1 ρ
  let Δ : ℝ := max 1 ρ
  have hδ : 0 < δ := lt_min one_pos hρ
  have hΔ : 0 < Δ := lt_of_lt_of_le hδ min_le_max
  have hgap : ∀ k : ℤ, δ ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ Δ :=
    beattyQuasiPoint_succ_sub_bounds hα.1.le hα.2
  have hq : StrictMono q := strictMono_beattyQuasiPoint hα.1.le hα.2 hρ
  obtain ⟨k₀, m, rfl⟩ := pattern_eq_blockImage hδ hgap hP hPne
  let slope : ℝ := 1 + (ρ - 1) * α
  have hslope_pos : 0 < slope := by
    have : slope = (1 - α) + α * ρ := by dsimp [slope]; ring
    rw [this]; nlinarith [hα.1, hα.2]
  by_cases htrivial : ρ = 1 ∨ m = 0
  · refine ⟨1 / slope, by positivity, ?_⟩
    rw [omegaAlphaRho_def]
    refine uniform_pattern_density_of_all_equiv hδ hΔ hslope_pos (abs_nonneg (ρ - 1)) hgap
      (abs_beattyQuasiPoint_sub_mul_le α ρ) fun j ↦ ?_
    rw [patternEquiv_blockImage_iff hq]
    refine ⟨rfl, fun i _ ↦ ?_⟩
    rcases htrivial with rfl | rfl
    · simp [q]
    · simp only [Nat.le_zero] at *; subst i; simp
  · push Not at htrivial
    rcases htrivial with ⟨hρ_ne, hm_ne⟩
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm_ne
    let w := Dynamics.sturmianSeq α 0
    let u : List Bool := InfiniteWord.biSlice w (k₀ + 1) m
    let X := Dynamics.sturmianSubshift α
    have hue_sub := Dynamics.isUniquelyErgodic_sturmianSubshift hα hα_irr
    rw [Dynamics.sturmianSubshift_def] at hue_sub
    have hue := (SymbolicDynamics.FullShift.isUniquelyErgodic_hull_singleton_iff_forall_eps w).mp
      hue_sub
    obtain ⟨L_freq, hL_freq⟩ := hue u
    have hmin :=
      (SymbolicDynamics.FullShift.Subshift.isMinimalSubset_restrictShift_iff_forall_exists_infix
        X).mp (Dynamics.isMinimalSubset_sturmianSubshift hα hα_irr)
    have hu_lang : u ∈ X.biLanguage := by
      dsimp [X]
      rw [Dynamics.sturmianSubshift_def,
        SymbolicDynamics.FullShift.Subshift.biLanguage_hull_singleton]
      exact ⟨k₀ + 1, by rw [InfiniteWord.length_biSlice]⟩
    obtain ⟨R_win, hR_win⟩ := hmin.2 u hu_lang
    have hR_pos : 1 ≤ R_win := by
      have hv_mem : InfiniteWord.biSlice w 0 R_win ∈ X.biLanguageOfLength R_win := by
        dsimp [X]
        rw [Dynamics.sturmianSubshift_def,
          SymbolicDynamics.FullShift.Subshift.biLanguageOfLength_hull_singleton]
        exact ⟨0, rfl⟩
      have hinf := hR_win _ hv_mem
      have hle := hinf.length_le
      rw [InfiniteWord.length_biSlice, InfiniteWord.length_biSlice] at hle
      omega
    have hocc_one : ∀ a_idx : ℤ,
        1 ≤ InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice w a_idx R_win) :=
      fun a_idx ↦ by
      have hv_mem : InfiniteWord.biSlice w a_idx R_win ∈ X.biLanguageOfLength R_win := by
        dsimp [X]
        rw [Dynamics.sturmianSubshift_def,
          SymbolicDynamics.FullShift.Subshift.biLanguageOfLength_hull_singleton]
        exact ⟨a_idx, rfl⟩
      obtain ⟨i_p, hi0, hi1, hieq⟩ := infix_biSlice_exists (hR_win _ hv_mem)
      have hcnt := wordOccurrenceCount_biSlice_eq_ncard α (a_idx - 1) m R_win k₀
      rw [sub_add_cancel] at hcnt
      rw [hcnt]
      let S := {j : ℤ | a_idx - 1 ≤ j ∧ j < a_idx - 1 + (R_win : ℤ) ∧
        j + (m : ℤ) ≤ a_idx - 1 + (R_win : ℤ) ∧
        InfiniteWord.biSlice w (k₀ + 1) m = InfiniteWord.biSlice w (j + 1) m}
      have hS_fin : S.Finite :=
        (Set.finite_Ico (a_idx - 1) (a_idx - 1 + (R_win : ℤ))).subset fun j hj ↦ ⟨hj.1, hj.2.1⟩
      have hmem : i_p - 1 ∈ S := by
        have hulen : u.length = m := InfiniteWord.length_biSlice _ _ _
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [show i_p - 1 + 1 = i_p by ring]
        exact (hulen ▸ hieq).symm
      exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hmem hS_fin)
    have hlower_nat : ∀ t : ℕ,
        t ≤ InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice w 0 (t * R_win)) := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, InfiniteWord.biSlice_add]
        have hsup := InfiniteWord.wordOccurrenceCount_append_ge u
          (InfiniteWord.biSlice w 0 (t * R_win))
          (InfiniteWord.biSlice w (0 + ((t * R_win : ℕ) : ℤ)) R_win)
        have h1 := hocc_one (0 + ((t * R_win : ℕ) : ℤ))
        omega
    have hL_pos : 0 < L_freq := by
      obtain ⟨N₀, hN₀⟩ := hL_freq (1 / (2 * (R_win : ℝ))) (by positivity)
      let t : ℕ := max N₀ 1
      have _ht_pos : 1 ≤ t := le_max_right _ _
      have ht_ge : N₀ ≤ t * R_win := by
        calc N₀ ≤ t := le_max_left _ _
        _ = t * 1 := (Nat.mul_one t).symm
        _ ≤ t * R_win := Nat.mul_le_mul_left t hR_pos
      have hclose := abs_lt.mp (hN₀ (t * R_win) ht_ge 0)
      have hwf : (1 : ℝ) / (R_win : ℝ) ≤
          InfiniteWord.wordFrequency u (InfiniteWord.biSlice w 0 (t * R_win)) := by
        rw [InfiniteWord.wordFrequency_def, InfiniteWord.length_biSlice]
        have hlow : (t : ℝ) ≤
            (InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice w 0 (t * R_win)) : ℝ) := by
          exact_mod_cast hlower_nat t
        have htR_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have hRw_pos : (0 : ℝ) < (R_win : ℝ) := by positivity
        push_cast
        rw [div_le_div_iff₀ hRw_pos (mul_pos htR_pos hRw_pos)]
        nlinarith
      have _hhalf : (0 : ℝ) < 1 / (2 * (R_win : ℝ)) := by positivity
      have h1R : 1 / (R_win : ℝ) - 1 / (2 * (R_win : ℝ)) = 1 / (2 * (R_win : ℝ)) := by ring
      linarith
    refine ⟨L_freq / slope, div_pos hL_pos hslope_pos, fun a b hab hnest hunbdd ↦ ?_⟩
    have h_len := tendsto_sub_atTop_of_nested_unbounded hab hnest hunbdd
    choose n₀ n₁ hiff hn₀_le ha_lt hb_lt hn₁_ge using
      fun k : ℕ ↦ exists_interval_indices hδ hgap (a k) (b k)
    have h_idx := tendsto_index_diff_div_length_of_affine_bound hslope_pos (abs_nonneg (ρ - 1)) hΔ
      (fun j ↦ (hgap j).2) (abs_beattyQuasiPoint_sub_mul_le α ρ) h_len hn₀_le ha_lt hb_lt hn₁_ge
    let N_seq : ℕ → ℕ := fun k ↦ (n₁ k - 1 - n₀ k).toNat
    have hN_atTop : Tendsto N_seq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro B
      have hidx_pos : 0 < 1 / (2 * slope) := by positivity
      obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp h_idx (1 / (2 * slope)) hidx_pos)
      obtain ⟨K₂, hK₂⟩ := (tendsto_atTop_atTop.mp h_len ((2 * ((B : ℝ) + 2)) * slope))
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hd1 := abs_lt.mp ((Real.dist_eq _ _) ▸ hK₁ k ((le_max_left _ _).trans hk))
      have hd2 := hK₂ k ((le_max_right _ _).trans hk)
      have hlen_pos : 0 < b k - a k := sub_pos.mpr (hab k)
      have hhalf_eq : 1 / slope - 1 / (2 * slope) = 1 / (2 * slope) := by
        field_simp
        ring
      have hlt_div : 1 / (2 * slope) < ((n₁ k - n₀ k : ℤ) : ℝ) / (b k - a k) := by
        linarith [hd1.1, hhalf_eq]
      have hge1 : (b k - a k) / (2 * slope) < ((n₁ k - n₀ k : ℤ) : ℝ) := by
        have hm := (lt_div_iff₀ hlen_pos).mp hlt_div
        have heq_mul : 1 / (2 * slope) * (b k - a k) = (b k - a k) / (2 * slope) := by ring
        linarith
      have hge2 : (B : ℝ) + 2 ≤ (b k - a k) / (2 * slope) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hint : (B : ℤ) + 1 ≤ n₁ k - n₀ k := by
        have hlt_sub : (B : ℝ) + 1 < ((n₁ k - n₀ k : ℤ) : ℝ) := by linarith
        have hltR : (((B : ℤ) + 1 : ℤ) : ℝ) < ((n₁ k - n₀ k : ℤ) : ℝ) := by
          simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hlt_sub
        exact Int.le_of_lt (Int.cast_lt.mp hltR)
      dsimp [N_seq]
      omega
    have h_freq : Tendsto (fun k : ℕ ↦
        InfiniteWord.wordFrequency u (InfiniteWord.biSlice w (n₀ k + 1) (N_seq k)))
        atTop (𝓝 L_freq) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := hL_freq ε hε
      obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hN_atTop N₀)
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact hN₀ (N_seq k) (hK k hk) (n₀ k + 1)
    have h_N_div : Tendsto (fun k : ℕ ↦ (N_seq k : ℝ) / (b k - a k))
        atTop (𝓝 (1 / slope)) := by
      have herr : Tendsto (fun k : ℕ ↦
          ((N_seq k : ℝ) - ((n₁ k - n₀ k : ℤ) : ℝ)) / (b k - a k)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun k : ℕ ↦ (2 : ℝ) / (b k - a k)) (fun k ↦ ?_)
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop h_len)
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (sub_pos.mpr (hab k))]
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr (hab k)).le
        have hn_lo : n₀ k ≤ n₁ k := by
          by_contra hc
          have := hq.monotone (show n₁ k ≤ n₀ k - 1 by omega)
          linarith [hn₀_le k, hn₁_ge k, hab k]
        rcases eq_or_lt_of_le hn_lo with heq_n | hlt_n
        · simp [N_seq, heq_n]
        · have hval : (N_seq k : ℤ) = n₁ k - n₀ k - 1 := by dsimp [N_seq]; omega
          have hvalR : (N_seq k : ℝ) = ((n₁ k - n₀ k : ℤ) : ℝ) - 1 := by exact_mod_cast hval
          rw [hvalR]; norm_num
      have hsum := h_idx.add herr
      rw [add_zero] at hsum
      exact hsum.congr fun k ↦ by ring
    have h_prod := h_freq.mul h_N_div
    rw [mul_one_div] at h_prod
    refine h_prod.congr' ?_
    obtain ⟨K_pos, hK_pos⟩ := (tendsto_atTop_atTop.mp hN_atTop 1)
    filter_upwards [eventually_ge_atTop K_pos] with k hk
    have hNk_pos : 1 ≤ N_seq k := hK_pos k hk
    have hn_gt : n₀ k + 1 ≤ n₁ k := by dsimp [N_seq] at hNk_pos; omega
    have hN_eq : n₀ k + (N_seq k : ℤ) = n₁ k - 1 := by dsimp [N_seq]; omega
    have hpat_eq : patternCount (omegaAlphaRho α ρ) (blockImage q k₀ m) (a k) (b k) =
        InfiniteWord.wordOccurrenceCount u (InfiniteWord.biSlice w (n₀ k + 1) (N_seq k)) := by
      rw [omegaAlphaRho_def, patternCount_blockImage_eq hδ hgap (hiff k),
        wordOccurrenceCount_biSlice_eq_ncard α (n₀ k) m (N_seq k) k₀]
      congr 1
      ext j
      simp only [Set.mem_ofPred_eq, patternEquiv_blockImage_iff hq, true_and]
      refine ⟨fun ⟨hj0, _hj1, hdiff⟩ ↦ ⟨hj0, by omega, by omega,
          biSlice_eq_of_beattyQuasiPoint_sub hα.1 hα.2 hρ_ne hdiff⟩,
        fun ⟨hj0, _, _hj1, hslice⟩ ↦ ⟨hj0, by omega,
          beattyQuasiPoint_sub_of_biSlice_eq hα.1 hα.2 hslice⟩⟩
    rw [hpat_eq, InfiniteWord.wordFrequency_def, InfiniteWord.length_biSlice]
    have hN_ne : (N_seq k : ℝ) ≠ 0 := by positivity
    field_simp

/-- **Theorem (Aperiodicity of `ω(α, ρ)`)**: For irrational `α ∈ (0, 1)` and `ρ > 0` with `ρ ≠ 1`,
`omegaAlphaRho α ρ` has no nonzero translation period. -/
theorem aperiodic_omegaAlphaRho {α ρ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (hρ : 0 < ρ) (hρ_ne : ρ ≠ 1) {t : ℝ} (ht : t ≠ 0) :
    (· + t) '' omegaAlphaRho α ρ ≠ omegaAlphaRho α ρ := by
  intro hper
  let q := beattyQuasiPoint α ρ
  have hq : StrictMono q := strictMono_beattyQuasiPoint hα.1.le hα.2 hρ
  have hmem0 : q 0 + t ∈ omegaAlphaRho α ρ := hper ▸ mem_image_of_mem _ ⟨0, rfl⟩
  obtain ⟨s, hs0⟩ := hmem0
  have hs_ne : s ≠ 0 := by
    intro hs_zero
    subst hs_zero
    change q 0 = q 0 + t at hs0
    exact ht (by linarith)
  have hshift_all : ∀ k : ℤ, q k + t = q (k + s) := by
    have hstep_fwd : ∀ k : ℤ, ∀ r : ℤ, q k + t = q r → q (k + 1) + t = q (r + 1) := by
      intro k r hkr
      obtain ⟨r', hr'⟩ : q (k + 1) + t ∈ omegaAlphaRho α ρ :=
        hper ▸ mem_image_of_mem _ ⟨k + 1, rfl⟩
      change q r' = q (k + 1) + t at hr'
      have hgt : q r < q r' := by
        have := hq (lt_add_one k)
        linarith
      have hr_lt : r < r' := hq.lt_iff_lt.mp hgt
      have hback : q (r + 1) - t ∈ omegaAlphaRho α ρ := by
        have hm : q (r + 1) ∈ (· + t) '' omegaAlphaRho α ρ := hper.symm ▸ ⟨r + 1, rfl⟩
        rcases hm with ⟨u, hu, hut⟩
        have hu_eq : u = q (r + 1) - t := by linarith
        exact hu_eq ▸ hu
      obtain ⟨k', hk'⟩ := hback
      change q k' = q (r + 1) - t at hk'
      have hk_lt : k < k' := hq.lt_iff_lt.mp (by
        have := hq (lt_add_one r)
        linarith)
      have hr'_le : r' ≤ r + 1 := by
        have : q r' ≤ q (r + 1) := by
          have := hq.monotone (show k + 1 ≤ k' by omega)
          linarith
        exact hq.le_iff_le.mp this
      have : r' = r + 1 := by omega
      subst this
      exact hr'.symm
    have hstep_bwd : ∀ k : ℤ, ∀ r : ℤ, q (k + 1) + t = q (r + 1) → q k + t = q r := by
      intro k r hkr
      obtain ⟨r', hr'⟩ : q k + t ∈ omegaAlphaRho α ρ := hper ▸ mem_image_of_mem _ ⟨k, rfl⟩
      change q r' = q k + t at hr'
      have := hstep_fwd k r' hr'.symm
      have heq_r : r' + 1 = r + 1 := hq.injective (this.symm.trans hkr)
      have : r' = r := by omega
      subst this
      exact hr'.symm
    intro k
    induction k using Int.induction_on with
    | zero => rw [zero_add]; exact hs0.symm
    | succ m ihm =>
      rw [show (m : ℤ) + 1 + s = ((m : ℤ) + s) + 1 by ring]
      exact hstep_fwd m ((m : ℤ) + s) ihm
    | pred m ihm =>
      have := hstep_bwd (-(m : ℤ) - 1) (-(m : ℤ) - 1 + s)
      rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring,
        show -(m : ℤ) - 1 + s + 1 = -(m : ℤ) + s by ring] at this
      exact this ihm
  let p : ℕ := s.natAbs
  have hp_pos : 0 < p := Int.natAbs_pos.mpr hs_ne
  have hshift_p : ∀ k : ℤ, Dynamics.sturmianSeq α 0 (k + (p : ℤ)) = Dynamics.sturmianSeq α 0 k := by
    have hstep_s : ∀ k : ℤ, Dynamics.sturmianSeq α 0 (k + s) = Dynamics.sturmianSeq α 0 k := by
      intro k
      have h1 := hshift_all k
      have h2 := hshift_all (k - 1)
      rw [show k - 1 + s = k + s - 1 by ring] at h2
      have hg1 := beattyQuasiPoint_sub_pred α ρ k
      have hg2 := beattyQuasiPoint_sub_pred α ρ (k + s)
      have hsub_eq : q (k + s) - q (k + s - 1) = q k - q (k - 1) := by linarith
      have hmul : (ρ - 1) * (beattyStep α (k + s) : ℝ) = (ρ - 1) * (beattyStep α k : ℝ) := by
        dsimp [q] at hsub_eq
        linarith
      have hst : beattyStep α (k + s) = beattyStep α k := by
        exact_mod_cast mul_left_cancel₀ (sub_ne_zero.mpr hρ_ne) hmul
      rw [beattyStep_eq_ite_sturmianSeq hα.1 hα.2, beattyStep_eq_ite_sturmianSeq hα.1 hα.2] at hst
      cases hA : Dynamics.sturmianSeq α 0 (k + s) <;>
        cases hB : Dynamics.sturmianSeq α 0 k <;>
        simp_all
    intro k
    rcases Int.natAbs_eq s with hs_eq | hs_eq
    · rw [← hs_eq]; exact hstep_s k
    · have := hstep_s (k + (p : ℤ))
      rw [hs_eq, add_neg_cancel_right] at this
      exact this.symm
  obtain ⟨n_per, hn_per⟩ := Dynamics.aperiodic_sturmianSubshift hα hα_irr
    (z := ⟨Dynamics.sturmianSeq α 0, Dynamics.sturmianSeq_zero_mem_sturmianSubshift α⟩) hp_pos
  exact hn_per (hshift_p n_per)

end SturmianQuasicrystal

/-! ### 4. Separation Witnesses -/

section Witnesses

/-- `Set.range Int.cast` coincides with `omegaAlphaRho (1 / 2) 1`. -/
theorem omegaAlphaRho_half_one :
    omegaAlphaRho (1 / 2) 1 = Set.range (Int.cast : ℤ → ℝ) := by
  ext x
  simp [omegaAlphaRho_def]

/-- Positive witness for `IsLinearlyRepetitive1D`: the integer lattice `ℤ ⊆ ℝ` is linearly
repetitive (with constants `A = 1`, `B = 3`). -/
theorem isLinearlyRepetitive1D_range_intCast :
    IsLinearlyRepetitive1D (Set.range (Int.cast : ℤ → ℝ)) := by
  let q : ℤ → ℝ := Int.cast
  have hgap : ∀ k : ℤ, (1 : ℝ) ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ 1 := fun k ↦ by
    dsimp [q]; push_cast; exact ⟨by linarith, by linarith⟩
  have hq : StrictMono q := fun a b h ↦ Int.cast_lt.mpr h
  refine ⟨⟨0, 0, Int.cast_zero⟩, 1, 3, one_pos, by positivity, fun R _ a b hab c d hdiam ↦ ?_⟩
  rcases (Set.range q ∩ Set.Ioo c d).eq_empty_or_nonempty with hemp | hne
  · obtain ⟨a', b', ha', _, hb'b, hdisj⟩ :=
      (isLocallyFinite1D_of_gap one_pos hgap).exists_Ioo_disjoint (by linarith : a < b)
    exact ⟨0, a', b', ha', hb'b, by rw [hemp, image_empty, hdisj]⟩
  · obtain ⟨k₀, m, heq⟩ := pattern_eq_blockImage one_pos hgap ⟨c, d, rfl⟩ hne
    have hmbd := (blockImage_diam_bounds one_pos hgap k₀ m).1
    rw [mul_one, ← heq] at hmbd
    have _hmR : (m : ℝ) ≤ R := hmbd.trans hdiam
    obtain ⟨n₀, n₁, hiff, hq_n0_le, ha_lt, _hb_lt, hq_n1_ge⟩ :=
      exists_interval_indices one_pos hgap a b
    have hfit : n₀ + (m : ℤ) < n₁ := by
      have hba : b - a ≤ q n₁ - q (n₀ - 1) := by linarith
      have hqn : q n₁ - q (n₀ - 1) = (n₁ : ℝ) - (n₀ : ℝ) + 1 := by dsimp [q]; push_cast; ring
      have _hreal : (m : ℝ) + 2 ≤ (n₁ : ℝ) - (n₀ : ℝ) := by
        rw [hqn] at hba; linarith
      have hlt_sub : (m : ℝ) + 1 < ((n₁ - n₀ : ℤ) : ℝ) := by push_cast; linarith
      have hltR : (((m : ℤ) + 1 : ℤ) : ℝ) < ((n₁ - n₀ : ℤ) : ℝ) := by
        simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hlt_sub
      have hint : (m : ℤ) + 1 < n₁ - n₀ := Int.cast_lt.mp hltR
      omega
    have hpeq : PatternEquiv (blockImage q k₀ m) (blockImage q n₀ m) := by
      rw [patternEquiv_blockImage_iff hq]
      exact ⟨rfl, fun i _ ↦ by dsimp [q]; push_cast; ring⟩
    rcases hpeq with ⟨t, ht⟩
    have hja : a < q n₀ := ha_lt
    have hjb : q (n₀ + (m : ℤ)) < b := ((hiff (n₀ + (m : ℤ))).mpr ⟨by omega, hfit⟩).2
    refine ⟨t, max a (q n₀ - 1 / 2), min b (q (n₀ + (m : ℤ)) + 1 / 2),
      le_max_left _ _, min_le_left _ _, ?_⟩
    rw [heq, ht]
    exact blockImage_eq_inter_Ioo_clamped one_pos hgap hja hjb

/-- Positive witness for `IsQuasicrystal1D` (periodic lattice): `ℤ ⊆ ℝ` is a quasicrystal. -/
theorem isQuasicrystal1D_range_intCast :
    IsQuasicrystal1D (Set.range (Int.cast : ℤ → ℝ)) := by
  have hflc : HasFiniteLocalComplexity1D (Set.range (Int.cast : ℤ → ℝ)) := by
    rw [← omegaAlphaRho_half_one]
    exact hasFiniteLocalComplexity1D_omegaAlphaRho (by norm_num) (by norm_num) one_pos
  have hqp : IsQuasiPeriodic1D (Set.range (Int.cast : ℤ → ℝ)) :=
    ⟨hflc, isLinearlyRepetitive1D_range_intCast.isRepetitive1D⟩
  refine ⟨hqp, fun P hP hPne ↦ ?_⟩
  let q : ℤ → ℝ := Int.cast
  have hgap : ∀ k : ℤ, (1 : ℝ) ≤ q (k + 1) - q k ∧ q (k + 1) - q k ≤ 1 := fun k ↦ by
    dsimp [q]; push_cast; exact ⟨by linarith, by linarith⟩
  have hq : StrictMono q := fun a b h ↦ Int.cast_lt.mpr h
  obtain ⟨k₀, m, rfl⟩ := pattern_eq_blockImage one_pos hgap hP hPne
  refine ⟨1 / 1, by positivity, ?_⟩
  refine uniform_pattern_density_of_all_equiv one_pos one_pos one_pos le_rfl hgap
    (fun k ↦ by dsimp [q]; simp) fun j ↦ ?_
  rw [patternEquiv_blockImage_iff hq]
  exact ⟨rfl, fun i _ ↦ by dsimp [q]; push_cast; ring⟩

/-- Positive witness for `HasFiniteLocalComplexity1D` on `ℕ ⊆ ℝ`. -/
theorem hasFiniteLocalComplexity1D_range_natCast :
    HasFiniteLocalComplexity1D (Set.range (Nat.cast : ℕ → ℝ)) := by
  have hsub : Set.range (Nat.cast : ℕ → ℝ) ⊆ Set.range (Int.cast : ℤ → ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℤ), Int.cast_natCast n⟩
  have hlf : IsLocallyFinite1D (Set.range (Nat.cast : ℕ → ℝ)) :=
    isQuasicrystal1D_range_intCast.isQuasiPeriodic1D.isLocallyFinite1D.mono hsub
  refine ⟨hlf, ?_⟩
  refine (Set.finite_singleton (Quotient.mk patternEquivSetoid ({0, 1} : Set ℝ))).subset ?_
  rintro _ ⟨P, ⟨a, b, rfl, hcard⟩, rfl⟩
  rw [mem_singleton_iff]
  apply Quotient.sound
  change PatternEquiv (Set.range (Nat.cast : ℕ → ℝ) ∩ Set.Ioo a b) {0, 1}
  obtain ⟨u, v, huv, heq⟩ := Set.ncard_eq_two.mp hcard
  have hu_mem : u ∈ Set.range (Nat.cast : ℕ → ℝ) ∩ Set.Ioo a b := by rw [heq]; simp
  have hv_mem : v ∈ Set.range (Nat.cast : ℕ → ℝ) ∩ Set.Ioo a b := by rw [heq]; simp
  rcases hu_mem.1 with ⟨nu, rfl⟩
  rcases hv_mem.1 with ⟨nv, rfl⟩
  wlog hlt : nu < nv generalizing nu nv
  · have heq' : Set.range (Nat.cast : ℕ → ℝ) ∩ Set.Ioo a b = {(nv : ℝ), (nu : ℝ)} := by
      rw [heq, Set.pair_comm]
    have hne_n : nu ≠ nv := fun h ↦ huv (congrArg Nat.cast h)
    exact this nv hv_mem nu hu_mem huv.symm heq' (lt_of_le_of_ne (not_lt.mp hlt) hne_n.symm)
  have hnv : nv = nu + 1 := by
    by_contra hne1
    have hgt1 : nu + 1 < nv := by omega
    have hmid : ((nu + 1 : ℕ) : ℝ) ∈ Set.range (Nat.cast : ℕ → ℝ) ∩ Set.Ioo a b := by
      refine ⟨⟨nu + 1, rfl⟩, ?_, ?_⟩
      · exact hu_mem.2.1.trans (Nat.cast_lt.mpr (Nat.lt_succ_self nu))
      · exact (Nat.cast_lt.mpr hgt1).trans hv_mem.2.2
    rw [heq] at hmid
    rcases hmid with h1 | h2
    · have : nu + 1 = nu := Nat.cast_injective h1; omega
    · have : nu + 1 = nv := Nat.cast_injective (mem_singleton_iff.mp h2); omega
  subst hnv
  rw [heq]
  refine ⟨-(nu : ℝ), ?_⟩
  ext z
  simp only [mem_image, mem_insert_iff, mem_singleton_iff, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · left; ring
    · right; ring
  · intro hz
    rcases hz with hz | hz <;> rw [hz]
    · exact ⟨(nu : ℝ), Or.inl rfl, by ring⟩
    · exact ⟨(nu : ℝ) + 1, Or.inr rfl, by ring⟩

/-- Negative witness for `IsRepetitive1D` on an infinite set: `ℕ ⊆ ℝ` has finite local complexity
but is not repetitive. -/
theorem not_isRepetitive1D_range_natCast :
    ¬ IsRepetitive1D (Set.range (Nat.cast : ℕ → ℝ)) := by
  intro hrep
  obtain ⟨y, ⟨n, rfl⟩, hlt⟩ := hrep.exists_lt 0
  have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/- Concrete aperiodic quasicrystal witness: `omegaAlphaRho (√2 - 1) 2` is an aperiodic
quasicrystal. -/
example :
    IsQuasicrystal1D (omegaAlphaRho (Real.sqrt 2 - 1) 2) ∧
      ∀ t : ℝ, t ≠ 0 →
        (· + t) '' omegaAlphaRho (Real.sqrt 2 - 1) 2 ≠ omegaAlphaRho (Real.sqrt 2 - 1) 2 := by
  have hsq_gt : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsq_lt : Real.sqrt 2 < 2 := by
    have h1 : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rwa [h4] at h1
  have hα : Real.sqrt 2 - 1 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hα_irr : Irrational (Real.sqrt 2 - 1) := by
    simpa using irrational_sqrt_two.sub_intCast 1
  exact ⟨isQuasicrystal1D_omegaAlphaRho hα hα_irr zero_lt_two,
    fun t ht ↦ aperiodic_omegaAlphaRho hα hα_irr zero_lt_two (by norm_num) ht⟩

end Witnesses

end PaperLib.AperiodicOrder
