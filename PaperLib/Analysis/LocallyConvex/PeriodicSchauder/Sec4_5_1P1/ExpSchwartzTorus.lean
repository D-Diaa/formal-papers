/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.ModulatedGroup
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Exponentially Decaying Schwartz Spaces on $(\mathbb{T}^d \times Q) \times \mathbb{R}$

This module constructs the Fréchet spaces
$\mathcal{S}_E((\mathbb{T}^d \times Q) \times \mathbb{R})$ (`ExpSchwartzTorusReal d Q`),
establishes their Fréchet completeness, affine/shear pullback, translation, and scaling
operators, smooth compactly supported $T$-periodic partitions of unity on $\mathbb{R}$, and
uniform exponential-decay summation estimates.

## Main declarations

- `summable_exp_neg_mul_abs`, `exists_uniform_bound_tsum_exp_neg_mul_abs`,
  `tsum_nat_exp_neg_mul_abs_add_le`, `tsum_nat_exp_neg_mul_abs_sub_le`: exponential decay
  summation bounds.
- `periodicPartitionOfUnity`: smooth compactly supported $T$-periodic partition of unity on
  $\mathbb{R}$.
- `ExpSchwartzTorusReal`: $\mathbb{Z}^d$-periodic smooth functions on
  $(\mathbb{R}^d \times Q) \times \mathbb{R}$ with exponential decay $e^{\alpha |u|}$ in every
  derivative order.
- `ExpSchwartzTorusReal.seminorm`, `ExpSchwartzTorusReal.withSeminorms`,
  `ExpSchwartzTorusReal.instCompleteSpace`, `ExpSchwartzTorusReal.isFrechetSpace`: seminorms and
  Fréchet completeness.
- `ExpSchwartzTorusReal.pullbackShearCLM`, `ExpSchwartzTorusReal.shiftCLM`,
  `ExpSchwartzTorusReal.scaleRealCLM`, `ExpSchwartzTorusReal.ofCompactSupportReal`,
  `ExpSchwartzTorusReal.mulSmoothCompactReal`: continuous linear operators and compact-support
  constructors.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Set Topology
open scoped BoundedContinuousFunction ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

/-! ### Exponential decay summation bounds -/

/-- For `c > 0`, `T > 0`, and `u : ℝ`, the right-sided geometric tail
`∑' k : ℕ, exp (-c * |u + k * T|)` is summable. -/
theorem summable_nat_exp_neg_mul_abs_add {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (u : ℝ) :
    Summable fun k : ℕ ↦ Real.exp (-c * |u + (k : ℝ) * T|) := by
  have hr_lt : Real.exp (-c * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr_nonneg : 0 ≤ Real.exp (-c * T) := (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun k ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (Real.exp (c * |u|)))
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have htri : (k : ℝ) * T - |u| ≤ |u + (k : ℝ) * T| := by
    have h1 : |(k : ℝ) * T| - |u| ≤ |u + (k : ℝ) * T| := by
      have h2 := abs_sub_abs_le_abs_sub ((k : ℝ) * T) (-u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h2
      exact h2
    rwa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hT.le)] at h1
  nlinarith

/-- Right-sided exponential tail bound for `u ≥ 0`. -/
theorem tsum_nat_exp_neg_mul_abs_add_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {u : ℝ} (hu : 0 ≤ u) :
    ∑' k : ℕ, Real.exp (-c * |u + (k : ℝ) * T|) ≤
      Real.exp (-c * u) * (1 - Real.exp (-c * T))⁻¹ := by
  have hr_lt : Real.exp (-c * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr_nonneg : 0 ≤ Real.exp (-c * T) := (Real.exp_pos _).le
  have hsum : (∑' k : ℕ, Real.exp (-c * u) * (Real.exp (-c * T)) ^ k) =
      Real.exp (-c * u) * (1 - Real.exp (-c * T))⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt]
  rw [← hsum]
  refine (summable_nat_exp_neg_mul_abs_add hc hT u).tsum_le_tsum (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _)
  rw [← Real.exp_nat_mul, ← Real.exp_add,
    abs_of_nonneg (add_nonneg hu (mul_nonneg (Nat.cast_nonneg k) hT.le))]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Left-sided exponential tail summability for `u : ℝ`. -/
theorem summable_nat_exp_neg_mul_abs_sub {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (u : ℝ) :
    Summable fun k : ℕ ↦ Real.exp (-c * |u - ((k + 1 : ℕ) : ℝ) * T|) := by
  have h := summable_nat_exp_neg_mul_abs_add hc hT (-u + T)
  refine h.congr fun k ↦ ?_
  congr 2
  rw [← abs_neg]
  congr 1
  push_cast
  ring

/-- Left-sided exponential tail bound for `u ≤ 0`. -/
theorem tsum_nat_exp_neg_mul_abs_sub_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {u : ℝ} (hu : u ≤ 0) :
    ∑' k : ℕ, Real.exp (-c * |u - ((k + 1 : ℕ) : ℝ) * T|) ≤
      Real.exp (-c * (-u)) * (1 - Real.exp (-c * T))⁻¹ := by
  have h1 := tsum_nat_exp_neg_mul_abs_add_le hc hT (u := -u + T) (by linarith)
  have heq : (fun k : ℕ ↦ Real.exp (-c * |u - ((k + 1 : ℕ) : ℝ) * T|)) =
      fun k : ℕ ↦ Real.exp (-c * |(-u + T) + (k : ℝ) * T|) := funext fun k ↦ by
    congr 2
    rw [← abs_neg]
    congr 1
    push_cast
    ring
  rw [heq]
  refine h1.trans ?_
  have hinv_nonneg : 0 ≤ (1 - Real.exp (-c * T))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hinv_nonneg

/-- Two-sided summability of `k ↦ exp (-c * |u + k * T|)` over `k : ℤ`. -/
theorem summable_exp_neg_mul_abs {c T : ℝ} (hc : 0 < c) (hT : 0 < T) (u : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-c * |u + (k : ℝ) * T|) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_nat_exp_neg_mul_abs_add hc hT u
  · have h := summable_nat_exp_neg_mul_abs_add hc hT (-u)
    refine h.congr fun k ↦ ?_
    congr 2
    rw [← abs_neg]
    congr 1
    simp [Int.cast_neg, neg_mul]
    ring

/-- Uniform upper bound (independent of `u : ℝ`) for `∑' k : ℤ, exp (-c * |u + k * T|)`. -/
theorem exists_uniform_bound_tsum_exp_neg_mul_abs {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ∑' k : ℤ, Real.exp (-c * |u + (k : ℝ) * T|) ≤ B := by
  let B : ℝ := 2 * (1 - Real.exp (-c * T))⁻¹
  have hinv_nonneg : 0 ≤ (1 - Real.exp (-c * T))⁻¹ :=
    inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  refine ⟨B, by positivity, fun u ↦ ?_⟩
  let m : ℤ := ⌊u / T⌋
  let v : ℝ := u - (m : ℝ) * T
  have hv0 : 0 ≤ v := by
    have hfl : (m : ℝ) ≤ u / T := Int.floor_le _
    have : (m : ℝ) * T ≤ u := (le_div_iff₀ hT).mp hfl
    linarith
  have hvT : v ≤ T := by
    have hlt : u / T < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have : u < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
    linarith
  have hshift : (∑' k : ℤ, Real.exp (-c * |u + (k : ℝ) * T|)) =
      ∑' k : ℤ, Real.exp (-c * |v + (k : ℝ) * T|) := by
    rw [← (Equiv.subRight m).tsum_eq]
    congr 1 with k
    congr 3
    simp only [Equiv.subRight_apply, Int.cast_sub, v]
    ring
  rw [hshift]
  have hsplit : (∑' k : ℤ, Real.exp (-c * |v + (k : ℝ) * T|)) =
      (∑' k : ℕ, Real.exp (-c * |v + (k : ℝ) * T|)) +
        ∑' k : ℕ, Real.exp (-c * |v - ((k + 1 : ℕ) : ℝ) * T|) := by
    let f : ℤ → ℝ := fun k ↦ Real.exp (-c * |v + (k : ℝ) * T|)
    have h1 : HasSum (fun k : ℕ ↦ f (k : ℤ))
        (∑' k : ℕ, Real.exp (-c * |v + (k : ℝ) * T|)) :=
      (summable_nat_exp_neg_mul_abs_add hc hT v).hasSum
    have h2 : HasSum (fun k : ℕ ↦ f (Int.negSucc k))
        (∑' k : ℕ, Real.exp (-c * |v - ((k + 1 : ℕ) : ℝ) * T|)) := by
      have heq : (fun k : ℕ ↦ f (Int.negSucc k)) =
          fun k : ℕ ↦ Real.exp (-c * |v - ((k + 1 : ℕ) : ℝ) * T|) := funext fun k ↦ by
        simp only [f, Int.cast_negSucc]
        congr 3
        push_cast
        ring
      rw [heq]
      exact (summable_nat_exp_neg_mul_abs_sub hc hT v).hasSum
    let s : Set ℤ := {k : ℤ | 0 ≤ k}
    have hpos : HasSum (fun k : s ↦ f k)
        (∑' k : ℕ, Real.exp (-c * |v + (k : ℝ) * T|)) := by
      let e1 : ℕ ≃ s :=
        { toFun := fun n ↦ ⟨(n : ℤ), Int.natCast_nonneg n⟩
          invFun := fun k ↦ k.1.toNat
          left_inv := fun n ↦ Int.toNat_natCast n
          right_inv := fun k ↦ Subtype.ext (Int.toNat_of_nonneg k.2) }
      exact (e1.hasSum_iff).mp h1
    have hneg' : HasSum (fun k : (sᶜ : Set ℤ) ↦ f k)
        (∑' k : ℕ, Real.exp (-c * |v - ((k + 1 : ℕ) : ℝ) * T|)) := by
      let e2 : ℕ ≃ (sᶜ : Set ℤ) :=
        { toFun := fun n ↦ ⟨Int.negSucc n, by change ¬ (0 ≤ Int.negSucc n); omega⟩
          invFun := fun k ↦ match k.1 with
            | Int.ofNat _ => 0
            | Int.negSucc n => n
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨k, hk⟩ ↦ by
            cases k with
            | ofNat n => exfalso; exact hk (Int.natCast_nonneg n)
            | negSucc n => rfl }
      exact (e2.hasSum_iff).mp h2
    exact (hpos.add_compl hneg').tsum_eq
  rw [hsplit]
  have hpos := tsum_nat_exp_neg_mul_abs_add_le hc hT hv0
  have hneg : (∑' k : ℕ, Real.exp (-c * |v - ((k + 1 : ℕ) : ℝ) * T|)) ≤
      (1 - Real.exp (-c * T))⁻¹ := by
    have h2 := tsum_nat_exp_neg_mul_abs_add_le hc hT (u := T - v) (by linarith)
    have heq : (fun k : ℕ ↦ Real.exp (-c * |v - ((k + 1 : ℕ) : ℝ) * T|)) =
        fun k : ℕ ↦ Real.exp (-c * |(T - v) + (k : ℝ) * T|) := funext fun k ↦ by
      congr 2
      rw [← abs_neg]
      congr 1
      push_cast
      ring
    rw [heq]
    refine h2.trans ?_
    have hexp_le : Real.exp (-c * (T - v)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le hinv_nonneg
  have hexp_v : Real.exp (-c * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpos' : (∑' k : ℕ, Real.exp (-c * |v + (k : ℝ) * T|)) ≤ (1 - Real.exp (-c * T))⁻¹ :=
    hpos.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_v hinv_nonneg)
  linarith

/-! ### Smooth compactly supported $T$-periodic partition of unity on $\mathbb{R}$ -/

section PeriodicPartition

/-- Base smooth bump function on $\mathbb{R}$ adapted to period `T > 0`: equals `1` on
`[-2T/3, 2T/3]` and vanishes outside `(-5T/6, 5T/6)`. -/
def periodicBump {T : ℝ} (hT : 0 < T) : ContDiffBump (0 : ℝ) where
  rIn := 2 * T / 3
  rOut := 5 * T / 6
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

private theorem periodicBump_eq_zero_of_abs_ge {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : 5 * T / 6 ≤ |u|) :
    periodicBump hT u = 0 := by
  apply Function.notMem_support.mp
  rw [(periodicBump hT).support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
  change ¬ |u| < 5 * T / 6
  linarith

private theorem periodicBump_exists_finset_eventually_zero {T : ℝ} (hT : 0 < T) (u₀ : ℝ) :
    ∃ s : Finset ℤ, ∀ᶠ u in 𝓝 u₀, ∀ k ∉ s, periodicBump hT (u + (k : ℝ) * T) = 0 := by
  let R : ℝ := (|u₀| + 2 * T) / T + 1
  let N : ℕ := ⌈R⌉₊ + 1
  refine ⟨Finset.Icc (-(N : ℤ)) (N : ℤ), ?_⟩
  filter_upwards [Metric.ball_mem_nhds u₀ hT] with u hu k hk
  apply periodicBump_eq_zero_of_abs_ge hT
  have hu_dist : |u - u₀| < T := by simpa [Metric.mem_ball, Real.dist_eq] using hu
  have hu_abs : |u| < |u₀| + T := by
    have := abs_sub_abs_le_abs_sub u u₀
    linarith
  have hk_abs : (N : ℝ) < |(k : ℝ)| := by
    rw [Finset.mem_Icc] at hk
    push Not at hk
    by_cases hkn : -(N : ℤ) ≤ k
    · have hkgt : (N : ℤ) < k := hk hkn
      have hkgt' : (N : ℝ) < (k : ℝ) := by exact_mod_cast hkgt
      exact lt_of_lt_of_le hkgt' (le_abs_self _)
    · have hklt : k < -(N : ℤ) := lt_of_not_ge hkn
      have hklt' : (k : ℝ) < -(N : ℝ) := by exact_mod_cast hklt
      have : (N : ℝ) < -(k : ℝ) := by linarith
      exact lt_of_lt_of_le this (neg_le_abs _)
  have hR_le : R ≤ (N : ℝ) := by
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : (⌈R⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ ⌈R⌉₊
    exact h1.trans h2
  have hkT : |u₀| + 2 * T + T < |(k : ℝ)| * T := by
    have hRN : R * T < |(k : ℝ)| * T := mul_lt_mul_of_pos_right (hR_le.trans_lt hk_abs) hT
    have hRT : R * T = |u₀| + 2 * T + T := by
      dsimp only [R]
      field_simp [hT.ne']
    linarith
  have htri : |(k : ℝ)| * T - |u| ≤ |u + (k : ℝ) * T| := by
    have h1 := abs_sub_abs_le_abs_sub ((k : ℝ) * T) (-u)
    rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_of_pos hT] at h1
    exact h1
  linarith

/-- Sum of $T\mathbb{Z}$-translates of `periodicBump hT`. -/
def periodicBumpSum {T : ℝ} (hT : 0 < T) (u : ℝ) : ℝ :=
  ∑' k : ℤ, periodicBump hT (u + (k : ℝ) * T)

private theorem periodicBumpSum_ge_one {T : ℝ} (hT : 0 < T) (u : ℝ) :
    1 ≤ periodicBumpSum hT u := by
  obtain ⟨s, hs⟩ := periodicBump_exists_finset_eventually_zero hT u
  have hsum : Summable fun k : ℤ ↦ periodicBump hT (u + (k : ℝ) * T) :=
    summable_of_ne_finset_zero hs.self_of_nhds
  let k₀ : ℤ := -round (u / T)
  have hk₀_le : |u + (k₀ : ℝ) * T| ≤ T / 2 := by
    have hr := abs_sub_round (u / T)
    have heq : u + (k₀ : ℝ) * T = (u / T - (round (u / T) : ℝ)) * T := by
      simp only [k₀, Int.cast_neg]
      field_simp [hT.ne']
      ring
    rw [heq, abs_mul, abs_of_pos hT]
    nlinarith
  have h1 : periodicBump hT (u + (k₀ : ℝ) * T) = 1 := by
    apply (periodicBump hT).one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    change |u + (k₀ : ℝ) * T| ≤ 2 * T / 3
    linarith
  have hle : periodicBump hT (u + (k₀ : ℝ) * T) ≤ periodicBumpSum hT u :=
    hsum.le_tsum k₀ fun j _ ↦ (periodicBump hT).nonneg
  linarith

private theorem periodicBumpSum_periodic {T : ℝ} (hT : 0 < T) (u : ℝ) (m : ℤ) :
    periodicBumpSum hT (u + (m : ℝ) * T) = periodicBumpSum hT u := by
  unfold periodicBumpSum
  rw [← (Equiv.subRight m).tsum_eq]
  congr 1 with k
  congr 1
  simp only [Equiv.subRight_apply, Int.cast_sub]
  ring

private theorem contDiff_periodicBumpSum {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ ∞ (periodicBumpSum hT) := by
  rw [contDiff_iff_contDiffAt]
  intro u₀
  obtain ⟨s, hs⟩ := periodicBump_exists_finset_eventually_zero hT u₀
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hs.mono fun u hu ↦ tsum_eq_sum hu)
  exact (ContDiff.sum fun k _ ↦
    (periodicBump hT).contDiff.comp (contDiff_id.add contDiff_const)).contDiffAt

/-- Smooth compactly supported $T$-periodic partition of unity on $\mathbb{R}$ for any `T > 0`,
supported in `(-T, T)` and satisfying `∑' k : ℤ, periodicPartitionOfUnity hT (u + k * T) = 1`. -/
def periodicPartitionOfUnity {T : ℝ} (hT : 0 < T) (u : ℝ) : ℝ :=
  periodicBump hT u / periodicBumpSum hT u

/-- `periodicPartitionOfUnity hT` is $C^\infty$. -/
theorem contDiff_periodicPartitionOfUnity {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ ∞ (periodicPartitionOfUnity hT) :=
  (periodicBump hT).contDiff.div (contDiff_periodicBumpSum hT) fun u ↦
    (lt_of_lt_of_le zero_lt_one (periodicBumpSum_ge_one hT u)).ne'

/-- `periodicPartitionOfUnity hT` is everywhere nonnegative. -/
theorem periodicPartitionOfUnity_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) :
    0 ≤ periodicPartitionOfUnity hT u :=
  div_nonneg (periodicBump hT).nonneg (le_trans zero_le_one (periodicBumpSum_ge_one hT u))

/-- `periodicPartitionOfUnity hT` vanishes for `|u| ≥ T`. -/
theorem periodicPartitionOfUnity_eq_zero_of_abs_ge {T : ℝ} (hT : 0 < T) {u : ℝ} (hu : T ≤ |u|) :
    periodicPartitionOfUnity hT u = 0 := by
  simp [periodicPartitionOfUnity, periodicBump_eq_zero_of_abs_ge hT (u := u) (by linarith)]

/-- `periodicPartitionOfUnity hT` has compact support. -/
theorem hasCompactSupport_periodicPartitionOfUnity {T : ℝ} (hT : 0 < T) :
    HasCompactSupport (periodicPartitionOfUnity hT) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu ↦ by
    by_contra hmem
    rw [Set.mem_Icc] at hmem
    have habs : T ≤ |u| := by
      rcases le_or_gt (-T) u with h1 | h1
      · have h2 : T < u := lt_of_not_ge fun hle ↦ hmem ⟨h1, hle⟩
        exact le_trans h2.le (le_abs_self u)
      · exact le_trans (by linarith) (neg_le_abs u)
    exact hu (periodicPartitionOfUnity_eq_zero_of_abs_ge hT habs)

/-- Near every `u₀ : ℝ`, only finitely many $T\mathbb{Z}$-translates of
`periodicPartitionOfUnity hT` are nonzero. -/
theorem exists_finset_eventually_periodicPartitionOfUnity_eq_zero {T : ℝ} (hT : 0 < T) (u₀ : ℝ) :
    ∃ s : Finset ℤ, ∀ᶠ u in 𝓝 u₀, ∀ k ∉ s, periodicPartitionOfUnity hT (u + (k : ℝ) * T) = 0 := by
  obtain ⟨s, hs⟩ := periodicBump_exists_finset_eventually_zero hT u₀
  refine ⟨s, hs.mono fun u hu k hk ↦ ?_⟩
  simp [periodicPartitionOfUnity, hu k hk]

/-- The $T\mathbb{Z}$-translates of `periodicPartitionOfUnity hT` sum identically to `1`. -/
theorem tsum_periodicPartitionOfUnity {T : ℝ} (hT : 0 < T) (u : ℝ) :
    ∑' k : ℤ, periodicPartitionOfUnity hT (u + (k : ℝ) * T) = 1 := by
  have heq : (fun k : ℤ ↦ periodicPartitionOfUnity hT (u + (k : ℝ) * T)) =
      fun k : ℤ ↦ periodicBump hT (u + (k : ℝ) * T) / periodicBumpSum hT u := funext fun k ↦ by
    simp only [periodicPartitionOfUnity, periodicBumpSum_periodic hT u k]
  rw [heq, tsum_div_const]
  exact div_self (lt_of_lt_of_le zero_lt_one (periodicBumpSum_ge_one hT u)).ne'

end PeriodicPartition

/-! ### Parameterized exponentially decaying Schwartz space `ExpSchwartzTorusReal d Q` -/

/-- The exponentially decaying Schwartz space $\mathcal{S}_E((\mathbb{T}^d \times Q) \times
\mathbb{R})$, represented via $\mathbb{Z}^d$-periodic smooth functions on
$(\mathbb{R}^d \times Q) \times \mathbb{R}$ with exponential decay $e^{\alpha |u|}$ in all
derivatives. -/
structure ExpSchwartzTorusReal (d : ℕ) (Q : Type*) [Fintype Q] where
  /-- Underlying $\mathbb{Z}^d$-periodic function on $\mathbb{R}^d \times Q \times \mathbb{R}$. -/
  toFun : (Fin d → ℝ) → Q → ℝ → ℂ
  /-- $\mathbb{Z}^d$-periodicity in the torus-lift coordinates. -/
  periodic' : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q) (u : ℝ),
    toFun (fun i ↦ z i + (k i : ℝ)) q u = toFun z q u
  /-- Joint smoothness in `(z, u)` for each discrete index `q : Q`. -/
  smooth' : ∀ q : Q, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦ toFun p.1 q p.2)
  /-- Exponential decay in `u` uniformly in `(z, q)` for every rate `α : ℕ` and derivative order
  `m : ℕ`. -/
  decay' : ∀ (α m : ℕ), ∃ C : ℝ, ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
    Real.exp ((α : ℝ) * |p.2|) *
      ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ toFun x.1 q x.2) p‖ ≤ C

namespace ExpSchwartzTorusReal

section BasicAPI

variable {d : ℕ} {Q : Type*} [Fintype Q]

/-- The smooth slice `(z, u) ↦ f.toFun z q u` for a fixed component `q : Q`. -/
abbrev slice (f : ExpSchwartzTorusReal d Q) (q : Q) : (Fin d → ℝ) × ℝ → ℂ :=
  fun p ↦ f.toFun p.1 q p.2

@[ext]
theorem ext {f g : ExpSchwartzTorusReal d Q} (h : ∀ z q u, f.toFun z q u = g.toFun z q u) :
    f = g := by
  cases f; cases g
  congr
  funext z q u
  exact h z q u

theorem smooth (f : ExpSchwartzTorusReal d Q) (q : Q) (n : ℕ∞) :
    ContDiff ℝ n (f.slice q) :=
  (f.smooth' q).of_le (WithTop.coe_le_coe.2 le_top)

theorem bounds_nonempty (α m : ℕ) (f : ExpSchwartzTorusReal d Q) :
    ∃ C : ℝ, C ∈ {C : ℝ | 0 ≤ C ∧ ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
      Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤ C} := by
  obtain ⟨C, hC⟩ := f.decay' α m
  exact ⟨max C 0, le_max_right _ _, fun q p ↦ (hC q p).trans (le_max_left _ _)⟩

theorem bounds_bddBelow (α m : ℕ) (f : ExpSchwartzTorusReal d Q) :
    BddBelow {C : ℝ | 0 ≤ C ∧ ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
      Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤ C} :=
  ⟨0, fun _ h ↦ h.1⟩

/-- Auxiliary seminorm value before packaging as a `Seminorm`. -/
def seminormAux (α m : ℕ) (f : ExpSchwartzTorusReal d Q) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
    Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤ C}

theorem seminormAux_nonneg (α m : ℕ) (f : ExpSchwartzTorusReal d Q) :
    0 ≤ f.seminormAux α m :=
  le_csInf (bounds_nonempty α m f) fun _ h ↦ h.1

theorem le_seminormAux (α m : ℕ) (f : ExpSchwartzTorusReal d Q)
    (q : Q) (p : (Fin d → ℝ) × ℝ) :
    Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤ f.seminormAux α m :=
  le_csInf (bounds_nonempty α m f) fun _ h ↦ h.2 q p

theorem seminormAux_le_bound (α m : ℕ) (f : ExpSchwartzTorusReal d Q)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
      Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤ C) :
    f.seminormAux α m ≤ C :=
  csInf_le (bounds_bddBelow α m f) ⟨hC, h⟩

/-! #### Algebraic structure -/

instance instZero : Zero (ExpSchwartzTorusReal d Q) where
  zero :=
    { toFun := fun _ _ _ ↦ 0
      periodic' := fun _ _ _ _ ↦ rfl
      smooth' := fun _ ↦ contDiff_const
      decay' := fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩ }

instance instInhabited : Inhabited (ExpSchwartzTorusReal d Q) := ⟨0⟩

@[simp] theorem zero_toFun (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (0 : ExpSchwartzTorusReal d Q).toFun z q u = 0 := rfl

instance instAdd : Add (ExpSchwartzTorusReal d Q) where
  add f g :=
    { toFun := fun z q u ↦ f.toFun z q u + g.toFun z q u
      periodic' := fun z k q u ↦ by rw [f.periodic', g.periodic']
      smooth' := fun q ↦ (f.smooth' q).add (g.smooth' q)
      decay' := fun α m ↦ ⟨f.seminormAux α m + g.seminormAux α m, fun q p ↦ by
        have hadd : iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ f.slice q x + g.slice q x) p =
            iteratedFDeriv ℝ m (f.slice q) p + iteratedFDeriv ℝ m (g.slice q) p :=
          iteratedFDeriv_add_apply ((f.smooth q m).contDiffAt) ((g.smooth q m).contDiffAt)
        rw [hadd]
        calc Real.exp ((α : ℝ) * |p.2|) *
              ‖iteratedFDeriv ℝ m (f.slice q) p + iteratedFDeriv ℝ m (g.slice q) p‖
            ≤ Real.exp ((α : ℝ) * |p.2|) *
                (‖iteratedFDeriv ℝ m (f.slice q) p‖ + ‖iteratedFDeriv ℝ m (g.slice q) p‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
          _ = Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ +
              Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (g.slice q) p‖ := mul_add _ _ _
          _ ≤ f.seminormAux α m + g.seminormAux α m :=
              add_le_add (f.le_seminormAux α m q p) (g.le_seminormAux α m q p)⟩ }

@[simp] theorem add_toFun (f g : ExpSchwartzTorusReal d Q) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (f + g).toFun z q u = f.toFun z q u + g.toFun z q u := rfl

instance instNeg : Neg (ExpSchwartzTorusReal d Q) where
  neg f :=
    { toFun := fun z q u ↦ -f.toFun z q u
      periodic' := fun z k q u ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).neg
      decay' := fun α m ↦ ⟨f.seminormAux α m, fun q p ↦ by
        have hneg : iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ -f.slice q x) p =
            -iteratedFDeriv ℝ m (f.slice q) p :=
          iteratedFDeriv_neg_apply (𝕜 := ℝ) (f := f.slice q) (x := p)
        rw [hneg, norm_neg]
        exact f.le_seminormAux α m q p⟩ }

@[simp] theorem neg_toFun (f : ExpSchwartzTorusReal d Q) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (-f).toFun z q u = -f.toFun z q u := rfl

instance instSub : Sub (ExpSchwartzTorusReal d Q) where
  sub f g :=
    { toFun := fun z q u ↦ f.toFun z q u - g.toFun z q u
      periodic' := fun z k q u ↦ by rw [f.periodic', g.periodic']
      smooth' := fun q ↦ (f.smooth' q).sub (g.smooth' q)
      decay' := fun α m ↦ ⟨f.seminormAux α m + g.seminormAux α m, fun q p ↦ by
        have hsub : iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ f.slice q x - g.slice q x) p =
            iteratedFDeriv ℝ m (f.slice q) p - iteratedFDeriv ℝ m (g.slice q) p :=
          iteratedFDeriv_sub_apply ((f.smooth q m).contDiffAt) ((g.smooth q m).contDiffAt)
        rw [hsub]
        calc Real.exp ((α : ℝ) * |p.2|) *
              ‖iteratedFDeriv ℝ m (f.slice q) p - iteratedFDeriv ℝ m (g.slice q) p‖
            ≤ Real.exp ((α : ℝ) * |p.2|) *
                (‖iteratedFDeriv ℝ m (f.slice q) p‖ + ‖iteratedFDeriv ℝ m (g.slice q) p‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
          _ = Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ +
              Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (g.slice q) p‖ := mul_add _ _ _
          _ ≤ f.seminormAux α m + g.seminormAux α m :=
              add_le_add (f.le_seminormAux α m q p) (g.le_seminormAux α m q p)⟩ }

@[simp] theorem sub_toFun (f g : ExpSchwartzTorusReal d Q) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (f - g).toFun z q u = f.toFun z q u - g.toFun z q u := rfl

section SMul

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]

instance instSMul : SMul 𝕜 (ExpSchwartzTorusReal d Q) where
  smul c f :=
    { toFun := fun z q u ↦ c • f.toFun z q u
      periodic' := fun z k q u ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).const_smul c
      decay' := fun α m ↦ ⟨‖c‖ * f.seminormAux α m, fun q p ↦ by
        have hsmul : iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ c • f.slice q x) p =
            c • iteratedFDeriv ℝ m (f.slice q) p :=
          iteratedFDeriv_const_smul_apply ((f.smooth q m).contDiffAt)
        rw [hsmul, norm_smul, ← mul_assoc, mul_comm (Real.exp _) ‖c‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (f.le_seminormAux α m q p) (norm_nonneg c)⟩ }

@[simp] theorem smul_toFun (c : 𝕜) (f : ExpSchwartzTorusReal d Q)
    (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (c • f).toFun z q u = c • f.toFun z q u := rfl

end SMul

instance instNSMul : SMul ℕ (ExpSchwartzTorusReal d Q) where
  smul n f :=
    { toFun := fun z q u ↦ n • f.toFun z q u
      periodic' := fun z k q u ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).const_smul n
      decay' := fun α m ↦ by
        obtain ⟨C, hC⟩ := ((n : ℝ) • f).decay' α m
        refine ⟨C, fun q p ↦ ?_⟩
        have heq : (fun x : (Fin d → ℝ) × ℝ ↦ n • f.toFun x.1 q x.2) =
            fun x ↦ (n : ℝ) • f.toFun x.1 q x.2 := funext fun _ ↦ by
          rw [Nat.cast_smul_eq_nsmul]
        rw [heq]
        exact hC q p }

instance instZSMul : SMul ℤ (ExpSchwartzTorusReal d Q) where
  smul n f :=
    { toFun := fun z q u ↦ n • f.toFun z q u
      periodic' := fun z k q u ↦ by rw [f.periodic']
      smooth' := fun q ↦ (f.smooth' q).const_smul n
      decay' := fun α m ↦ by
        obtain ⟨C, hC⟩ := ((n : ℝ) • f).decay' α m
        refine ⟨C, fun q p ↦ ?_⟩
        have heq : (fun x : (Fin d → ℝ) × ℝ ↦ n • f.toFun x.1 q x.2) =
            fun x ↦ (n : ℝ) • f.toFun x.1 q x.2 := funext fun _ ↦ by
          rw [Int.cast_smul_eq_zsmul]
        rw [heq]
        exact hC q p }

theorem toFun_injective : Function.Injective (toFun : ExpSchwartzTorusReal d Q → _) :=
  fun _ _ h ↦ ext fun z q u ↦ congrFun (congrFun (congrFun h z) q) u

instance instAddCommGroup : AddCommGroup (ExpSchwartzTorusReal d Q) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (ExpSchwartzTorusReal d Q) :=
  toFun_injective.module 𝕜
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] : IsScalarTower 𝕜 𝕜' (ExpSchwartzTorusReal d Q) where
  smul_assoc a b f := ext fun z q u ↦ smul_assoc a b (f.toFun z q u)

end BasicAPI

/-! #### Seminorms and Fréchet topology -/

/-- The `(α, m)`-seminorm on `ExpSchwartzTorusReal d Q`:
`sup_{q, z, u} exp (α * |u|) * ‖iteratedFDeriv ℝ m (f.slice q) (z, u)‖`. -/
def seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (d : ℕ) (Q : Type*) [Fintype Q] (α m : ℕ) : Seminorm 𝕜 (ExpSchwartzTorusReal d Q) :=
  Seminorm.ofSMulLE (seminormAux α m)
    (le_antisymm (seminormAux_le_bound α m 0 le_rfl fun q p ↦ by
      have h0 : iteratedFDeriv ℝ m ((0 : ExpSchwartzTorusReal d Q).slice q) p = 0 := by
        cases m with
        | zero => ext v; rfl
        | succ k =>
          rw [show (0 : ExpSchwartzTorusReal d Q).slice q = fun _ ↦ (0 : ℂ) from rfl,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
          rfl
      rw [h0, norm_zero, mul_zero])
      (seminormAux_nonneg α m 0))
    (fun f g ↦ seminormAux_le_bound α m (f + g)
      (add_nonneg (seminormAux_nonneg α m f) (seminormAux_nonneg α m g)) fun q p ↦ by
        have hadd : iteratedFDeriv ℝ m ((f + g).slice q) p =
            iteratedFDeriv ℝ m (f.slice q) p + iteratedFDeriv ℝ m (g.slice q) p :=
          iteratedFDeriv_add_apply ((f.smooth q m).contDiffAt) ((g.smooth q m).contDiffAt)
        rw [hadd]
        calc Real.exp ((α : ℝ) * |p.2|) *
              ‖iteratedFDeriv ℝ m (f.slice q) p + iteratedFDeriv ℝ m (g.slice q) p‖
            ≤ Real.exp ((α : ℝ) * |p.2|) *
                (‖iteratedFDeriv ℝ m (f.slice q) p‖ + ‖iteratedFDeriv ℝ m (g.slice q) p‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
          _ = Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ +
              Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (g.slice q) p‖ := mul_add _ _ _
          _ ≤ f.seminormAux α m + g.seminormAux α m :=
              add_le_add (f.le_seminormAux α m q p) (g.le_seminormAux α m q p))
    (fun c f ↦ seminormAux_le_bound α m (c • f)
      (mul_nonneg (norm_nonneg c) (seminormAux_nonneg α m f)) fun q p ↦ by
        have hsmul : iteratedFDeriv ℝ m ((c • f).slice q) p =
            c • iteratedFDeriv ℝ m (f.slice q) p :=
          iteratedFDeriv_const_smul_apply ((f.smooth q m).contDiffAt)
        rw [hsmul, norm_smul, ← mul_assoc, mul_comm (Real.exp _) ‖c‖, mul_assoc]
        exact mul_le_mul_of_nonneg_left (f.le_seminormAux α m q p) (norm_nonneg c))

/-- The countable seminorm family indexing the Fréchet topology of `ExpSchwartzTorusReal d Q`. -/
def seminormFamily (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (d : ℕ) (Q : Type*) [Fintype Q] : SeminormFamily 𝕜 (ExpSchwartzTorusReal d Q) (ℕ × ℕ) :=
  fun am ↦ seminorm 𝕜 d Q am.1 am.2

section TopologyAPI

variable {d : ℕ} {Q : Type*} [Fintype Q]

theorem le_seminorm (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (α m : ℕ) (f : ExpSchwartzTorusReal d Q) (q : Q) (p : (Fin d → ℝ) × ℝ) :
    Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤
      seminorm 𝕜 d Q α m f :=
  f.le_seminormAux α m q p

theorem seminorm_le_bound (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (α m : ℕ) (f : ExpSchwartzTorusReal d Q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
      Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice q) p‖ ≤ C) :
    seminorm 𝕜 d Q α m f ≤ C :=
  f.seminormAux_le_bound α m hC h

theorem norm_toFun_le_seminorm (f : ExpSchwartzTorusReal d Q) (α : ℕ)
    (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    Real.exp ((α : ℝ) * |u|) * ‖f.toFun z q u‖ ≤ seminorm ℂ d Q α 0 f := by
  simpa [slice, norm_iteratedFDeriv_zero] using le_seminorm ℂ α 0 f q (z, u)

@[simp] theorem seminormFamily_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ]
    [SMulCommClass ℝ 𝕜 ℂ] (am : ℕ × ℕ) (f : ExpSchwartzTorusReal d Q) :
    seminormFamily 𝕜 d Q am f = seminorm 𝕜 d Q am.1 am.2 f := rfl

instance instUniformSpace : UniformSpace (ExpSchwartzTorusReal d Q) :=
  (seminormFamily ℝ d Q).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (ExpSchwartzTorusReal d Q) :=
  (seminormFamily ℝ d Q).addGroupFilterBasis.isUniformAddGroup

theorem withSeminorms (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    WithSeminorms (seminormFamily 𝕜 d Q) := by
  have hR : WithSeminorms (seminormFamily ℝ d Q) := ⟨rfl⟩
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hR ⊢
  rw [hR]
  exact iInf_congr fun _ ↦ rfl

instance instContinuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    ContinuousSMul 𝕜 (ExpSchwartzTorusReal d Q) :=
  (withSeminorms (d := d) (Q := Q) 𝕜).continuousSMul

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ExpSchwartzTorusReal d Q) :=
  (withSeminorms ℝ).toLocallyConvexSpace

instance instFirstCountableTopology : FirstCountableTopology (ExpSchwartzTorusReal d Q) :=
  (withSeminorms ℝ).firstCountableTopology

/-- Point evaluation is continuous on `ExpSchwartzTorusReal d Q`. -/
theorem continuous_eval (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    Continuous (fun f : ExpSchwartzTorusReal d Q ↦ f.toFun z q u) := by
  let ev : ExpSchwartzTorusReal d Q →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.toFun z q u
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine WithSeminorms.continuous_of_isBounded (withSeminorms ℂ) (norm_withSeminorms ℂ ℂ) ev
    fun _ ↦ ⟨{(0, 0)}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]
  refine Seminorm.le_def.2 fun f ↦ ?_
  change ‖f.toFun z q u‖ ≤ seminorm ℂ d Q 0 0 f
  simpa using norm_toFun_le_seminorm f 0 z q u

instance instT2Space : T2Space (ExpSchwartzTorusReal d Q) := by
  refine ⟨fun f g hfg ↦ ?_⟩
  have hne : ∃ z q u, f.toFun z q u ≠ g.toFun z q u := by
    by_contra! hall
    exact hfg (ext hall)
  obtain ⟨z, q, u, hzu⟩ := hne
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hzu
  exact ⟨_, _, hU.preimage (continuous_eval z q u), hV.preimage (continuous_eval z q u),
    hfU, hgV, hdisj.preimage _⟩

/-! #### Completeness and Fréchet structure -/

private def weightedDerivBCF (α m : ℕ) (q : Q) (f : ExpSchwartzTorusReal d Q) :
    ((Fin d → ℝ) × ℝ) →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ (Fin d → ℝ) × ℝ) ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p ↦ Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q) p,
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd.abs)).smul
        ((f.smooth' q).continuous_iteratedFDeriv (mod_cast le_top))⟩
    (2 * seminorm ℝ d Q α m f) fun p₁ p₂ ↦ by
      rw [dist_eq_norm]
      have hpt : ∀ p : (Fin d → ℝ) × ℝ,
          ‖Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q) p‖ ≤
            seminorm ℝ d Q α m f := fun p ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_seminorm ℝ α m f q p
      exact (norm_sub_le _ _).trans (by
        have h1 := hpt p₁
        have h2 := hpt p₂
        change ‖Real.exp ((α : ℝ) * |p₁.2|) • iteratedFDeriv ℝ m (f.slice q) p₁‖ +
          ‖Real.exp ((α : ℝ) * |p₂.2|) • iteratedFDeriv ℝ m (f.slice q) p₂‖ ≤ _
        linarith)

private theorem norm_weightedDerivBCF_le (α m : ℕ) (q : Q) (f : ExpSchwartzTorusReal d Q) :
    ‖weightedDerivBCF α m q f‖ ≤ seminorm ℝ d Q α m f := by
  rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
  intro p
  change ‖Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q) p‖ ≤ seminorm ℝ d Q α m f
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_seminorm ℝ α m f q p

private def weightedDerivPiLM :
    ExpSchwartzTorusReal d Q →ₗ[ℝ]
      ∀ (amq : (ℕ × ℕ) × Q),
        ((Fin d → ℝ) × ℝ) →ᵇ
          ContinuousMultilinearMap ℝ (fun _ : Fin amq.1.2 ↦ (Fin d → ℝ) × ℝ) ℂ where
  toFun f amq := weightedDerivBCF amq.1.1 amq.1.2 amq.2 f
  map_add' f g := funext fun ⟨⟨α, m⟩, q⟩ ↦ by
    ext p v
    have hadd := iteratedFDeriv_add_apply ((f.smooth q m).contDiffAt) ((g.smooth q m).contDiffAt)
      (x := p) (i := m)
    change (Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q + g.slice q) p) v =
      (Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q) p) v +
        (Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (g.slice q) p) v
    rw [hadd, smul_add, add_apply]
  map_smul' c f := funext fun ⟨⟨α, m⟩, q⟩ ↦ by
    ext p v
    have hsmul := iteratedFDeriv_const_smul_apply ((f.smooth q m).contDiffAt) (a := c)
      (x := p) (i := m)
    change (Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (c • f.slice q) p) v =
      c • (Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q) p) v
    rw [hsmul, smul_comm, smul_apply]

private theorem isUniformInducing_weightedDerivPiLM :
    IsUniformInducing (weightedDerivPiLM (d := d) (Q := Q)) := by
  let E_pi := fun amq : (ℕ × ℕ) × Q ↦
    ((Fin d → ℝ) × ℝ) →ᵇ
      ContinuousMultilinearMap ℝ (fun _ : Fin amq.1.2 ↦ (Fin d → ℝ) × ℝ) ℂ
  have hpi := (withSeminorms_pi (𝕜 := ℝ) (E := E_pi)
    fun amq ↦ norm_withSeminorms ℝ (E_pi amq)).congr_equiv (Equiv.sigmaPUnit ((ℕ × ℕ) × Q)).symm
  have hind := withSeminorms (d := d) (Q := Q) ℝ
  have hnhds : 𝓝 (0 : ExpSchwartzTorusReal d Q) =
      (𝓝 (0 : ∀ amq, E_pi amq)).comap weightedDerivPiLM := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hind,
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun ⟨⟨α, m⟩, q⟩ ↦ iInf_le_of_le (α, m) ?_
      rw [Filter.comap_comap]
      intro s hs
      rw [Filter.mem_comap] at hs ⊢
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
      refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun x hx ↦ hts (hball ?_)⟩
      simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (apply_nonneg _ _)] at hx
      change dist ‖weightedDerivBCF α m q x‖ 0 < ε
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact lt_of_le_of_lt (norm_weightedDerivBCF_le α m q x) hx
    · refine le_iInf fun ⟨α, m⟩ ↦ ?_
      intro s hs
      rw [Filter.mem_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
      have hmem_pi : {x : ExpSchwartzTorusReal d Q |
          ∀ q : Q, ‖weightedDerivBCF α m q x‖ < ε / 2} ∈
          ⨅ amq : (ℕ × ℕ) × Q, Filter.comap weightedDerivPiLM
            (Filter.comap (fun f : ∀ amq, E_pi amq ↦ ‖f amq‖) (𝓝 (0 : ℝ))) := by
        have hEq : {x : ExpSchwartzTorusReal d Q |
            ∀ q : Q, ‖weightedDerivBCF α m q x‖ < ε / 2} =
            ⋂ q : Q, weightedDerivPiLM ⁻¹'
              ((fun f : ∀ amq, E_pi amq ↦ ‖f ((α, m), q)‖) ⁻¹' Metric.ball 0 (ε / 2)) := by
          ext x
          simp [Metric.mem_ball, weightedDerivPiLM]
        rw [hEq]
        exact Filter.iInter_mem.mpr fun q ↦ Filter.mem_iInf_of_mem ((α, m), q)
          (Filter.preimage_mem_comap (Filter.preimage_mem_comap
            (Metric.ball_mem_nhds 0 (half_pos hε))))
      refine Filter.mem_of_superset hmem_pi fun x hx ↦ hts (hball ?_)
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _),
        seminormFamily_apply]
      have hle : seminorm ℝ d Q α m x ≤ ε / 2 := by
        refine seminorm_le_bound ℝ α m x (half_pos hε).le fun q p ↦ ?_
        have hq : ‖weightedDerivBCF α m q x‖ < ε / 2 := hx q
        have hpt := (weightedDerivBCF α m q x).norm_coe_le_norm p
        have hval : ‖weightedDerivBCF α m q x p‖ =
            Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (x.slice q) p‖ := by
          change ‖Real.exp ((α : ℝ) * |p.2|) • iteratedFDeriv ℝ m (x.slice q) p‖ = _
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        linarith
      linarith
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map weightedDerivPiLM weightedDerivPiLM) (𝓤 _) =
    𝓤 (ExpSchwartzTorusReal d Q)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap]
  conv_rhs => rw [hnhds, Filter.comap_comap]
  congr 1
  funext ⟨f, g⟩
  exact (map_sub weightedDerivPiLM g f).symm

/-- `ExpSchwartzTorusReal d Q` is a complete uniform space. -/
instance instCompleteSpace : CompleteSpace (ExpSchwartzTorusReal d Q) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_weightedDerivPiLM (d := d) (Q := Q)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (α m : ℕ) (q : Q) :
      TendstoUniformly (fun f : ExpSchwartzTorusReal d Q ↦ ⇑(weightedDerivBCF α m q f))
        (g ((α, m), q)) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg ((α, m), q))
  have hderiv (m : ℕ) (q : Q) :
      TendstoUniformly (fun f : ExpSchwartzTorusReal d Q ↦ iteratedFDeriv ℝ m (f.slice q))
        (g ((0, m), q)) l :=
    (tendstoUniformly_congr (Eventually.of_forall fun f ↦ by
      ext p v
      change (Real.exp ((0 : ℕ) * |p.2|) • iteratedFDeriv ℝ m (f.slice q) p) v = _
      simp)).1 (hunif 0 m q)
  let h : (Fin d → ℝ) → Q → ℝ → ℂ := fun z q u ↦ (g ((0, 0), q) (z, u)).curry0
  have hlim (z : Fin d → ℝ) (q : Q) (u : ℝ) :
      Tendsto (fun f : ExpSchwartzTorusReal d Q ↦ f.toFun z q u) l (𝓝 (h z q u)) := by
    simpa [Function.comp_def, h, slice] using
      ((continuousMultilinearCurryFin0 ℝ ((Fin d → ℝ) × ℝ) ℂ).continuous.tendsto _).comp
        ((hderiv 0 q).tendsto_at (z, u))
  have hper : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q) (u : ℝ),
      h (fun i ↦ z i + (k i : ℝ)) q u = h z q u := fun z k q u ↦ by
    have h1 := hlim (fun i ↦ z i + (k i : ℝ)) q u
    have h2 := hlim z q u
    have heq : (fun f : ExpSchwartzTorusReal d Q ↦ f.toFun (fun i ↦ z i + (k i : ℝ)) q u) =
        fun f ↦ f.toFun z q u := funext fun f ↦ f.periodic' z k q u
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hp (q : Q) : HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun p : (Fin d → ℝ) × ℝ ↦ h p.1 q p.2)
      (fun p m ↦ g ((0, m), q) p) :=
    .of_tendstoLocallyUniformly (fun f ↦ (f.smooth q ⊤).ftaylorSeries)
      (fun m _ ↦ (hderiv m q).tendstoLocallyUniformly) (fun p ↦ hlim p.1 q p.2)
  have hweight (α m : ℕ) (q : Q) (p : (Fin d → ℝ) × ℝ) :
      Real.exp ((α : ℝ) * |p.2|) •
        iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ h x.1 q x.2) p = g ((α, m), q) p := by
    rw [← (hp q).eq_iteratedFDeriv (mod_cast le_top) p]
    exact tendsto_nhds_unique
      (((hderiv m q).tendsto_at p).const_smul (Real.exp ((α : ℝ) * |p.2|)))
      ((hunif α m q).tendsto_at p)
  let f₀ : ExpSchwartzTorusReal d Q :=
    { toFun := h
      periodic' := hper
      smooth' := fun q ↦ (hp q).contDiff
      decay' := fun α m ↦ ⟨∑ q : Q, ‖g ((α, m), q)‖, fun q p ↦ by
        have hle := (g ((α, m), q)).norm_coe_le_norm p
        rw [← hweight α m q p, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at hle
        exact hle.trans (Finset.single_le_sum (f := fun q' : Q ↦ ‖g ((α, m), q')‖)
          (fun q' _ ↦ norm_nonneg _) (Finset.mem_univ q))⟩ }
  have hf₀ : weightedDerivPiLM f₀ = g := funext fun ⟨⟨α, m⟩, q⟩ ↦ by
    ext p : 1
    exact hweight α m q p
  exact ⟨f₀, huni.isInducing.tendsto_nhds_iff.2 (hf₀ ▸ hg)⟩

/-- `ExpSchwartzTorusReal d Q` is a complex Fréchet space. -/
theorem isFrechetSpace : IsFrechetSpace ℂ (ExpSchwartzTorusReal d Q) :=
  IsFrechetSpace.of_withSeminorms (withSeminorms ℂ)

instance instBarrelledSpace : BarrelledSpace ℂ (ExpSchwartzTorusReal d Q) :=
  isFrechetSpace.barrelledSpace

instance instBornologicalSpace : BornologicalSpace ℂ (ExpSchwartzTorusReal d Q) :=
  let _ : IsFrechetSpace ℂ (ExpSchwartzTorusReal d Q) := isFrechetSpace
  FirstCountableTopology.instBornologicalSpace

instance instWebbedSpace : WebbedSpace ℂ (ExpSchwartzTorusReal d Q) :=
  isFrechetSpace.webbedSpace

end TopologyAPI

/-! #### Affine shear pullback, translation, scaling, and compact-support constructors -/

/-- The continuous linear map `(z, u) ↦ (A z + u • v, s * u)` on `(Fin d₁ → ℝ) × ℝ`. -/
def shearScaleLinear {d₁ d₂ : ℕ} (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ)) (v : Fin d₂ → ℝ) (s : ℝ) :
    ((Fin d₁ → ℝ) × ℝ) →L[ℝ] ((Fin d₂ → ℝ) × ℝ) :=
  (A.comp (ContinuousLinearMap.fst ℝ (Fin d₁ → ℝ) ℝ) +
    (ContinuousLinearMap.snd ℝ (Fin d₁ → ℝ) ℝ).smulRight v).prod
    (s • ContinuousLinearMap.snd ℝ (Fin d₁ → ℝ) ℝ)

@[simp] theorem shearScaleLinear_apply {d₁ d₂ : ℕ} (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (v : Fin d₂ → ℝ) (s : ℝ) (p : (Fin d₁ → ℝ) × ℝ) :
    shearScaleLinear A v s p = (A p.1 + p.2 • v, s * p.2) := rfl

/-- Pointwise exponential-derivative bound for affine shear-scale pullback. -/
theorem pullbackShearScale_pointwise_bound {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ)) (v a : Fin d₂ → ℝ) (τ : Q₁ → Q₂)
    {s : ℝ} (hs : s ≠ 0) (c : ℝ) (f : ExpSchwartzTorusReal d₂ Q₂) (α m : ℕ)
    (q : Q₁) (p : (Fin d₁ → ℝ) × ℝ) :
    let β : ℕ := ⌈(α : ℝ) / |s|⌉₊
    Real.exp ((α : ℝ) * |p.2|) *
      ‖iteratedFDeriv ℝ m
        (fun x : (Fin d₁ → ℝ) × ℝ ↦ f.toFun (A x.1 + x.2 • v + a) (τ q) (s * x.2 + c)) p‖ ≤
      Real.exp ((β : ℝ) * |c|) * ‖shearScaleLinear A v s‖ ^ m * seminorm ℂ d₂ Q₂ β m f := by
  intro β
  let L := shearScaleLinear A v s
  let g : (Fin d₂ → ℝ) × ℝ → ℂ := fun y ↦ f.slice (τ q) (y + (a, c))
  have hg : ContDiff ℝ ∞ g :=
    (f.smooth' (τ q)).comp (contDiff_id.add (contDiff_const (c := (a, c))))
  have hcomp : (fun x : (Fin d₁ → ℝ) × ℝ ↦ f.toFun (A x.1 + x.2 • v + a) (τ q) (s * x.2 + c)) =
      g ∘ L := rfl
  rw [hcomp]
  have hD := L.norm_iteratedFDeriv_comp_right_le hg p (i := m) (WithTop.coe_le_coe.2 le_top)
  have hDg : iteratedFDeriv ℝ m g (L p) = iteratedFDeriv ℝ m (f.slice (τ q)) (L p + (a, c)) :=
    iteratedFDeriv_comp_add_right m (a, c) (L p)
  rw [hDg] at hD
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  have hα_le : (α : ℝ) ≤ (β : ℝ) * |s| := (div_le_iff₀ hs_pos).mp (Nat.le_ceil ((α : ℝ) / |s|))
  have hexp : Real.exp ((α : ℝ) * |p.2|) ≤
      Real.exp ((β : ℝ) * |c|) * Real.exp ((β : ℝ) * |s * p.2 + c|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htri : |s * p.2| ≤ |s * p.2 + c| + |c| := by simpa using abs_add_le (s * p.2 + c) (-c)
    have hmul : (α : ℝ) * |p.2| ≤ (β : ℝ) * (|s| * |p.2|) := by
      have := mul_le_mul_of_nonneg_right hα_le (abs_nonneg p.2)
      linarith
    rw [← abs_mul] at hmul
    nlinarith [Nat.cast_nonneg (α := ℝ) β]
  have hfbound := le_seminorm ℂ β m f (τ q) (L p + (a, c))
  have hsnd : (L p + (a, c)).2 = s * p.2 + c := rfl
  rw [hsnd] at hfbound
  calc Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (g ∘ L) p‖
      ≤ (Real.exp ((β : ℝ) * |c|) * Real.exp ((β : ℝ) * |s * p.2 + c|)) *
          (‖iteratedFDeriv ℝ m (f.slice (τ q)) (L p + (a, c))‖ * ‖L‖ ^ m) :=
        mul_le_mul hexp hD (norm_nonneg _) (by positivity)
    _ = Real.exp ((β : ℝ) * |c|) * ‖L‖ ^ m *
          (Real.exp ((β : ℝ) * |s * p.2 + c|) *
            ‖iteratedFDeriv ℝ m (f.slice (τ q)) (L p + (a, c))‖) := by ring
    _ ≤ Real.exp ((β : ℝ) * |c|) * ‖L‖ ^ m * seminorm ℂ d₂ Q₂ β m f := by gcongr

/-- Continuous linear pullback along an affine shear-scale map
`(z, q, u) ↦ (A z + u • v + a, τ q, s * u + c)` where `A` preserves $\mathbb{Z}^{d_1} \to
\mathbb{Z}^{d_2}$ and `s ≠ 0`. -/
def pullbackShearScaleCLM {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (hA : ∀ k : Fin d₁ → ℤ, ∃ k' : Fin d₂ → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ))
    (v : Fin d₂ → ℝ) (a : Fin d₂ → ℝ) (τ : Q₁ → Q₂) {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    ExpSchwartzTorusReal d₂ Q₂ →L[ℂ] ExpSchwartzTorusReal d₁ Q₁ := by
  let L := shearScaleLinear A v s
  let mapFun : ExpSchwartzTorusReal d₂ Q₂ → ExpSchwartzTorusReal d₁ Q₁ := fun f ↦
    { toFun := fun z q u ↦ f.toFun (A z + u • v + a) (τ q) (s * u + c)
      periodic' := fun z k q u ↦ by
        obtain ⟨k', hk'⟩ := hA k
        have hadd : (fun i ↦ z i + (k i : ℝ)) = z + fun i ↦ (k i : ℝ) := rfl
        rw [hadd, map_add, hk']
        have heq : A z + (fun j ↦ (k' j : ℝ)) + u • v + a =
            fun j ↦ (A z + u • v + a) j + (k' j : ℝ) := funext fun j ↦ by
          simp only [Pi.add_apply]; ring
        rw [heq]
        exact f.periodic' (A z + u • v + a) k' (τ q) (s * u + c)
      smooth' := fun q ↦ by
        have hcomp : (fun p : (Fin d₁ → ℝ) × ℝ ↦
            f.toFun (A p.1 + p.2 • v + a) (τ q) (s * p.2 + c)) =
            (fun y : (Fin d₂ → ℝ) × ℝ ↦ f.slice (τ q) (y + (a, c))) ∘ L := rfl
        rw [hcomp]
        exact ((f.smooth' (τ q)).comp (contDiff_id.add (contDiff_const (c := (a, c))))).comp
          L.contDiff
      decay' := fun α m ↦
        let β : ℕ := ⌈(α : ℝ) / |s|⌉₊
        ⟨Real.exp ((β : ℝ) * |c|) * ‖L‖ ^ m * seminorm ℂ d₂ Q₂ β m f,
          fun q p ↦ pullbackShearScale_pointwise_bound A v a τ hs c f α m q p⟩ }
  let lm : ExpSchwartzTorusReal d₂ Q₂ →ₗ[ℂ] ExpSchwartzTorusReal d₁ Q₁ :=
    { toFun := mapFun
      map_add' := fun _ _ ↦ ext fun _ _ _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ _ _ ↦ rfl }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (withSeminorms ℂ) (withSeminorms ℂ) lm
    fun ⟨α, m⟩ ↦ ?_
  let β : ℕ := ⌈(α : ℝ) / |s|⌉₊
  let C : ℝ≥0 := ⟨Real.exp ((β : ℝ) * |c|) * ‖L‖ ^ m, by positivity⟩
  refine ⟨{(β, m)}, C, ?_⟩
  rw [Finset.sup_singleton]
  refine Seminorm.le_def.2 fun f ↦ ?_
  change seminorm ℂ d₁ Q₁ α m (mapFun f) ≤ (C : ℝ) * seminorm ℂ d₂ Q₂ β m f
  refine seminorm_le_bound ℂ α m (mapFun f) (mul_nonneg C.2 (apply_nonneg _ _)) fun q p ↦
    pullbackShearScale_pointwise_bound A v a τ hs c f α m q p

@[simp] theorem pullbackShearScaleCLM_toFun {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (hA : ∀ k : Fin d₁ → ℤ, ∃ k' : Fin d₂ → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ))
    (v : Fin d₂ → ℝ) (a : Fin d₂ → ℝ) (τ : Q₁ → Q₂) {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (f : ExpSchwartzTorusReal d₂ Q₂) (z : Fin d₁ → ℝ) (q : Q₁) (u : ℝ) :
    (pullbackShearScaleCLM A hA v a τ hs c f).toFun z q u =
      f.toFun (A z + u • v + a) (τ q) (s * u + c) :=
  rfl

/-- Continuous linear pullback along an affine shear `(z, q, u) ↦ (A z + u • v + a, τ q, u + c)`
where `A` preserves the integer lattice $\mathbb{Z}^{d_1} \to \mathbb{Z}^{d_2}$. -/
def pullbackShearCLM {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (hA : ∀ k : Fin d₁ → ℤ, ∃ k' : Fin d₂ → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ))
    (v : Fin d₂ → ℝ) (a : Fin d₂ → ℝ) (τ : Q₁ → Q₂) (c : ℝ) :
    ExpSchwartzTorusReal d₂ Q₂ →L[ℂ] ExpSchwartzTorusReal d₁ Q₁ :=
  pullbackShearScaleCLM A hA v a τ one_ne_zero c

@[simp] theorem pullbackShearCLM_toFun {d₁ d₂ : ℕ} {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (A : (Fin d₁ → ℝ) →L[ℝ] (Fin d₂ → ℝ))
    (hA : ∀ k : Fin d₁ → ℤ, ∃ k' : Fin d₂ → ℤ, A (fun i ↦ (k i : ℝ)) = fun j ↦ (k' j : ℝ))
    (v : Fin d₂ → ℝ) (a : Fin d₂ → ℝ) (τ : Q₁ → Q₂) (c : ℝ)
    (f : ExpSchwartzTorusReal d₂ Q₂) (z : Fin d₁ → ℝ) (q : Q₁) (u : ℝ) :
    (pullbackShearCLM A hA v a τ c f).toFun z q u = f.toFun (A z + u • v + a) (τ q) (u + c) := by
  simp [pullbackShearCLM]

/-- Translation operator `(shiftCLM a τ c f) (z, q, u) = f (z + a, τ q, u + c)`. -/
def shiftCLM {d : ℕ} {Q : Type*} [Fintype Q] (a : Fin d → ℝ) (τ : Q → Q) (c : ℝ) :
    ExpSchwartzTorusReal d Q →L[ℂ] ExpSchwartzTorusReal d Q :=
  pullbackShearCLM (ContinuousLinearMap.id ℝ (Fin d → ℝ)) (fun k ↦ ⟨k, rfl⟩) 0 a τ c

@[simp] theorem shiftCLM_toFun {d : ℕ} {Q : Type*} [Fintype Q] (a : Fin d → ℝ) (τ : Q → Q) (c : ℝ)
    (f : ExpSchwartzTorusReal d Q) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (shiftCLM a τ c f).toFun z q u = f.toFun (z + a) (τ q) (u + c) := by
  simp [shiftCLM]

/-- Exact exponential seminorm bound for translation `shiftCLM`. -/
theorem seminorm_shiftCLM_le {d : ℕ} {Q : Type*} [Fintype Q]
    (a : Fin d → ℝ) (τ : Q → Q) (c : ℝ) (α m : ℕ) (f : ExpSchwartzTorusReal d Q) :
    seminorm ℂ d Q α m (shiftCLM a τ c f) ≤ Real.exp ((α : ℝ) * |c|) * seminorm ℂ d Q α m f := by
  refine seminorm_le_bound ℂ α m _ (by positivity) fun q p ↦ ?_
  have hslice : (shiftCLM a τ c f).slice q = fun x ↦ f.slice (τ q) (x + (a, c)) := by
    ext x; simp [slice]
  rw [hslice, iteratedFDeriv_comp_add_right]
  have hexp : Real.exp ((α : ℝ) * |p.2|) ≤
      Real.exp ((α : ℝ) * |c|) * Real.exp ((α : ℝ) * |p.2 + c|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have htri : |p.2| ≤ |p.2 + c| + |c| := by simpa using abs_add_le (p.2 + c) (-c)
    nlinarith [Nat.cast_nonneg (α := ℝ) α]
  have hle := le_seminorm ℂ α m f (τ q) (p + (a, c))
  have hsnd : (p + (a, c)).2 = p.2 + c := rfl
  rw [hsnd] at hle
  calc Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ m (f.slice (τ q)) (p + (a, c))‖
      ≤ (Real.exp ((α : ℝ) * |c|) * Real.exp ((α : ℝ) * |p.2 + c|)) *
          ‖iteratedFDeriv ℝ m (f.slice (τ q)) (p + (a, c))‖ :=
        mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    _ = Real.exp ((α : ℝ) * |c|) *
          (Real.exp ((α : ℝ) * |p.2 + c|) *
            ‖iteratedFDeriv ℝ m (f.slice (τ q)) (p + (a, c))‖) := by ring
    _ ≤ Real.exp ((α : ℝ) * |c|) * seminorm ℂ d Q α m f := by gcongr

/-- Helper lemma: all iterated Fréchet derivatives of the zero function vanish. -/
theorem iteratedFDeriv_zero_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (x : E) : iteratedFDeriv ℝ m (fun _ : E ↦ (0 : ℂ)) x = 0 := by
  cases m with
  | zero => ext v; simp
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl

/-- Construct an element of `ExpSchwartzTorusReal d Q` from a smooth $\mathbb{Z}^d$-periodic
function vanishing for `|u| > R`. -/
def ofCompactSupportReal {d : ℕ} {Q : Type*} [Fintype Q] (F : (Fin d → ℝ) → Q → ℝ → ℂ)
    (hper : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q) (u : ℝ),
      F (fun i ↦ z i + (k i : ℝ)) q u = F z q u)
    (hsmooth : ∀ q : Q, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦ F p.1 q p.2))
    (R : ℝ) (hsupp : ∀ z q u, R < |u| → F z q u = 0) :
    ExpSchwartzTorusReal d Q where
  toFun := F
  periodic' := hper
  smooth' := hsmooth
  decay' := fun α m ↦ by
    have hvan : ∀ (q : Q) (p : (Fin d → ℝ) × ℝ), R < |p.2| →
        iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p = 0 := fun q p hp ↦ by
      have hev : (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) =ᶠ[𝓝 p] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hp] with x hx
        exact hsupp x.1 q x.2 hx
      rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, iteratedFDeriv_zero_eq_zero]
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (-R) R) :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc
    have hq_bdd : ∀ q : Q, ∃ M : ℝ, 0 ≤ M ∧ ∀ p : (Fin d → ℝ) × ℝ,
        ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p‖ ≤ M := fun q ↦ by
      have hcont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦
          ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p‖) :=
        ((hsmooth q).continuous_iteratedFDeriv (mod_cast le_top)).norm
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max M 0, le_max_right _ _, fun p ↦ ?_⟩
      by_cases hp : R < |p.2|
      · rw [hvan q p hp, norm_zero]; exact le_max_right _ _
      · have hpR : p.2 ∈ Set.Icc (-R) R := abs_le.mp (le_of_not_gt hp)
        let k : Fin d → ℤ := fun i ↦ -⌊p.1 i⌋
        let z' : Fin d → ℝ := fun i ↦ p.1 i + (k i : ℝ)
        have hz' : z' ∈ Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := fun i _ ↦ by
          simp only [z', k, Int.cast_neg, Set.mem_Icc]
          exact ⟨by linarith [Int.floor_le (p.1 i)], by linarith [Int.lt_floor_add_one (p.1 i)]⟩
        have hshift : iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) (z', p.2) =
            iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p := by
          let g : (Fin d → ℝ) × ℝ → ℂ := fun x ↦ F x.1 q x.2
          let a₀ : (Fin d → ℝ) × ℝ := (fun i ↦ (k i : ℝ), 0)
          have heq : g = fun x ↦ g (x + a₀) := funext fun x ↦ by
            have h1 : (x + a₀).1 = fun i ↦ x.1 i + (k i : ℝ) := rfl
            have h2 : (x + a₀).2 = x.2 := add_zero x.2
            change F x.1 q x.2 = F (x + a₀).1 q (x + a₀).2
            rw [h1, h2, hper]
          have hpt : p + a₀ = (z', p.2) := Prod.ext rfl (add_zero p.2)
          calc iteratedFDeriv ℝ m g (z', p.2) = iteratedFDeriv ℝ m g (p + a₀) := by rw [hpt]
            _ = iteratedFDeriv ℝ m (fun x ↦ g (x + a₀)) p :=
                (iteratedFDeriv_comp_add_right m a₀ p).symm
            _ = iteratedFDeriv ℝ m g p := by rw [← heq]
        rw [← hshift]
        have hnorm := hM (z', p.2) ⟨hz', hpR⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hnorm
        exact hnorm.trans (le_max_left _ _)
    choose M hM0 hM using hq_bdd
    refine ⟨Real.exp ((α : ℝ) * R) * ∑ q : Q, M q, fun q p ↦ ?_⟩
    by_cases hp : R < |p.2|
    · rw [hvan q p hp, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun q' _ ↦ hM0 q')
    · have hpR : |p.2| ≤ R := le_of_not_gt hp
      have hexp : Real.exp ((α : ℝ) * |p.2|) ≤ Real.exp ((α : ℝ) * R) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpR (Nat.cast_nonneg α))
      have hMq : M q ≤ ∑ q' : Q, M q' :=
        Finset.single_le_sum (fun q' _ ↦ hM0 q') (Finset.mem_univ q)
      exact mul_le_mul hexp ((hM q p).trans hMq) (norm_nonneg _) (Real.exp_pos _).le

@[simp] theorem ofCompactSupportReal_toFun {d : ℕ} {Q : Type*} [Fintype Q]
    (F : (Fin d → ℝ) → Q → ℝ → ℂ)
    (hper : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q) (u : ℝ),
      F (fun i ↦ z i + (k i : ℝ)) q u = F z q u)
    (hsmooth : ∀ q : Q, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦ F p.1 q p.2))
    (R : ℝ) (hsupp : ∀ z q u, R < |u| → F z q u = 0)
    (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (ofCompactSupportReal F hper hsmooth R hsupp).toFun z q u = F z q u := rfl

theorem seminorm_ofCompactSupportReal_le {d : ℕ} {Q : Type*} [Fintype Q]
    (F : (Fin d → ℝ) → Q → ℝ → ℂ)
    (hper : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q) (u : ℝ),
      F (fun i ↦ z i + (k i : ℝ)) q u = F z q u)
    (hsmooth : ∀ q : Q, ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × ℝ ↦ F p.1 q p.2))
    (R : ℝ) (hsupp : ∀ z q u, R < |u| → F z q u = 0)
    (α m : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
      ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p‖ ≤ M) :
    seminorm ℂ d Q α m (ofCompactSupportReal F hper hsmooth R hsupp) ≤
      Real.exp ((α : ℝ) * R) * M := by
  refine seminorm_le_bound ℂ α m _ (by positivity) fun q p ↦ ?_
  by_cases hp : R < |p.2|
  · have hev : (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) =ᶠ[𝓝 p] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hp] with x hx
      exact hsupp x.1 q x.2 hx
    have h0 : iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p = 0 := by
      rw [hev.iteratedFDeriv ℝ m |>.eq_of_nhds, iteratedFDeriv_zero_eq_zero]
    change Real.exp ((α : ℝ) * |p.2|) *
      ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ F x.1 q x.2) p‖ ≤ _
    rw [h0, norm_zero, mul_zero]
    positivity
  · have hpR : |p.2| ≤ R := le_of_not_gt hp
    have hexp : Real.exp ((α : ℝ) * |p.2|) ≤ Real.exp ((α : ℝ) * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpR (Nat.cast_nonneg α))
    exact mul_le_mul hexp (hM q p) (norm_nonneg _) (Real.exp_pos _).le

/-- Multiply a smooth compactly supported cutoff `η : ℝ → ℂ` (vanishing for `|u| > R`) with a
sheared $\mathbb{Z}^d$-periodic smooth function `(z, q, u) ↦ η u * g (z + u • v) q`. -/
def mulSmoothCompactReal {d : ℕ} {Q : Type*} [Fintype Q]
    (η : ℝ → ℂ) (hη_smooth : ContDiff ℝ ∞ η)
    (R : ℝ) (hη_supp : ∀ u : ℝ, R < |u| → η u = 0)
    (g : (Fin d → ℝ) → Q → ℂ)
    (hg_per : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q),
      g (fun i ↦ z i + (k i : ℝ)) q = g z q)
    (hg_smooth : ∀ q : Q, ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦ g z q))
    (v : Fin d → ℝ) : ExpSchwartzTorusReal d Q :=
  ofCompactSupportReal (fun z q u ↦ η u * g (z + u • v) q)
    (fun z k q u ↦ by
      have heq : (fun i ↦ z i + (k i : ℝ)) + u • v = fun i ↦ (z + u • v) i + (k i : ℝ) :=
        funext fun i ↦ by simp only [Pi.add_apply, Pi.smul_apply]; ring
      rw [heq, hg_per])
    (fun q ↦
      (hη_smooth.comp contDiff_snd).mul
        ((hg_smooth q).comp (contDiff_fst.add (contDiff_snd.smul contDiff_const))))
    R (fun _ _ u hu ↦ by rw [hη_supp u hu, zero_mul])

@[simp] theorem mulSmoothCompactReal_toFun {d : ℕ} {Q : Type*} [Fintype Q]
    (η : ℝ → ℂ) (hη_smooth : ContDiff ℝ ∞ η)
    (R : ℝ) (hη_supp : ∀ u : ℝ, R < |u| → η u = 0)
    (g : (Fin d → ℝ) → Q → ℂ)
    (hg_per : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q),
      g (fun i ↦ z i + (k i : ℝ)) q = g z q)
    (hg_smooth : ∀ q : Q, ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦ g z q))
    (v : Fin d → ℝ) (z : Fin d → ℝ) (q : Q) (u : ℝ) :
    (mulSmoothCompactReal η hη_smooth R hη_supp g hg_per hg_smooth v).toFun z q u =
      η u * g (z + u • v) q := rfl

/-- Uniform seminorm bound for `mulSmoothCompactReal` linear in the $C^m$-bounds of `g`. -/
theorem exists_const_seminorm_mulSmoothCompactReal_le {d : ℕ} {Q : Type*} [Fintype Q]
    (η : ℝ → ℂ) (hη_smooth : ContDiff ℝ ∞ η)
    (R : ℝ) (hη_supp : ∀ u : ℝ, R < |u| → η u = 0)
    (v : Fin d → ℝ) (α m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (g : (Fin d → ℝ) → Q → ℂ)
        (hg_per : ∀ (z : Fin d → ℝ) (k : Fin d → ℤ) (q : Q),
          g (fun i ↦ z i + (k i : ℝ)) q = g z q)
        (hg_smooth : ∀ q : Q, ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦ g z q))
        (M : ℝ), 0 ≤ M →
        (∀ j ≤ m, ∀ (q : Q) (z : Fin d → ℝ), ‖iteratedFDeriv ℝ j (fun x ↦ g x q) z‖ ≤ M) →
        seminorm ℂ d Q α m
          (mulSmoothCompactReal η hη_smooth R hη_supp g hg_per hg_smooth v) ≤ C * M := by
  let L : ((Fin d → ℝ) × ℝ) →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ +
      (ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ).smulRight v
  let sndCLM : ((Fin d → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin d → ℝ) ℝ
  have hη_bdd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, ‖iteratedFDeriv ℝ i η u‖ ≤ B := fun i ↦ by
    have hcont : Continuous (fun u : ℝ ↦ ‖iteratedFDeriv ℝ i η u‖) :=
      (hη_smooth.continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun u ↦ ?_⟩
    by_cases hu : R < |u|
    · have hev : η =ᶠ[𝓝 u] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with y hy
        exact hη_supp y hy
      have h0 : iteratedFDeriv ℝ i η u = 0 := by
        rw [hev.iteratedFDeriv ℝ i |>.eq_of_nhds, iteratedFDeriv_zero_eq_zero]
      rw [h0, norm_zero]; exact le_max_right _ _
    · have huR : u ∈ Set.Icc (-R) R := abs_le.mp (le_of_not_gt hu)
      have hb := hB u huR
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left _ _)
  choose B hB0 hB using hη_bdd
  have hS_nonneg : 0 ≤ ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * (B i * ‖sndCLM‖ ^ i) * ‖L‖ ^ (m - i) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB0 i) (by positivity)))
        (by positivity)
  let C : ℝ := Real.exp ((α : ℝ) * R) *
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (B i * ‖sndCLM‖ ^ i) * ‖L‖ ^ (m - i)
  refine ⟨C, mul_nonneg (Real.exp_pos _).le hS_nonneg, fun g hg_per hg_smooth M hM0 hM ↦ ?_⟩
  have hderiv_le : ∀ (q : Q) (p : (Fin d → ℝ) × ℝ),
      ‖iteratedFDeriv ℝ m (fun x : (Fin d → ℝ) × ℝ ↦ η x.2 * g (x.1 + x.2 • v) q) p‖ ≤
        (∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * (B i * ‖sndCLM‖ ^ i) * ‖L‖ ^ (m - i)) * M := fun q p ↦ by
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
      (hη_smooth.comp sndCLM.contDiff) ((hg_smooth q).comp L.contDiff) p
      (WithTop.coe_le_coe.2 le_top)
    refine hmul.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : m - i ≤ m := Nat.sub_le m i
    have h1 := sndCLM.norm_iteratedFDeriv_comp_right_le hη_smooth p (i := i)
      (WithTop.coe_le_coe.2 le_top)
    have h2 := L.norm_iteratedFDeriv_comp_right_le (hg_smooth q) p (i := m - i)
      (WithTop.coe_le_coe.2 le_top)
    have h1' : ‖iteratedFDeriv ℝ i (η ∘ sndCLM) p‖ ≤ B i * ‖sndCLM‖ ^ i :=
      h1.trans (mul_le_mul_of_nonneg_right (hB i p.2) (by positivity))
    have h2' : ‖iteratedFDeriv ℝ (m - i) ((fun z ↦ g z q) ∘ L) p‖ ≤ M * ‖L‖ ^ (m - i) :=
      h2.trans (mul_le_mul_of_nonneg_right (hM (m - i) him q (L p)) (by positivity))
    have hfac1 : 0 ≤ (m.choose i : ℝ) * (B i * ‖sndCLM‖ ^ i) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB0 i) (by positivity))
    calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (η ∘ sndCLM) p‖ *
          ‖iteratedFDeriv ℝ (m - i) ((fun z ↦ g z q) ∘ L) p‖
        ≤ (m.choose i : ℝ) * (B i * ‖sndCLM‖ ^ i) * (M * ‖L‖ ^ (m - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2' (norm_nonneg _) hfac1
      _ = (m.choose i : ℝ) * (B i * ‖sndCLM‖ ^ i) * ‖L‖ ^ (m - i) * M := by ring
  refine (seminorm_ofCompactSupportReal_le _ _ _ R _ α m (mul_nonneg hS_nonneg hM0)
    hderiv_le).trans_eq ?_
  dsimp only [C]
  ring

end ExpSchwartzTorusReal

end PeriodicSchauder
