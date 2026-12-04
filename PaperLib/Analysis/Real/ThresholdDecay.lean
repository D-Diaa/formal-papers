/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.MeanInequalities

/-!
# Continuous-Threshold Nonlinear Decay and Optimal Power Balancing

This module formalizes the continuous-threshold De Giorgi / Eyssidieux–Guedj–Zeriahi nonlinear
decay lemma together with two-term real power balancing.

Given a nonnegative antitone function `f : ℝ → ℝ` on `[0, ∞)` satisfying the nonlinear step
inequality `t * f (s + t) ≤ B * f s ^ (1 + β)` with `0 < B` and `0 < β`, inductively choosing
dyadic step sizes `s_{k+1} = s_k + 2 * B * f (s_k) ^ β` forces `f (s_k) ≤ 2⁻¹ ^ k * f 0` while
keeping the cumulative threshold bounded by `(2 * B / (1 - 2 ^ (-β))) * f 0 ^ β`, so `f` vanishes
identically beyond that finite threshold. We establish the bounded-step version on `t ∈ (0, t_max]`
with `2 * B * f 0 ^ β ≤ t_max`, deduce the unrestricted, shifted-start (`Set.Ici s₀`), and
Stampacchia general-exponent (`t ^ α * f (s + t) ≤ B * f s ^ γ`) corollaries, and prove optimal
two-term power balancing for `ε + C * ε ^ (-p) * I ^ q` with sharp weighted AM–GM lower bounds.
Finally, we record the exponential counterexample at `β = 0` (`f s = exp (-s)`) showing that the
superlinear exponent `β > 0` cannot be relaxed, and the linear cutoff witness `f s = max (1 - s) 0`
exhibiting active non-vacuity and exact constant sharpness at `β = 1`.

## Main declarations

* `Real.eq_zero_of_mul_le_rpow_step_Ioc`: bounded-step continuous-threshold nonlinear decay on
  `Set.Ici 0` for `t ∈ Set.Ioc 0 t_max` with `2 * B * f 0 ^ β ≤ t_max`.
* `Real.eq_zero_of_mul_le_rpow_step`: Eyssidieux–Guedj–Zeriahi / De Giorgi continuous-threshold
  nonlinear decay on `Set.Ici 0`.
* `Real.eq_zero_of_mul_le_rpow_step_from_Ioc`, `Real.eq_zero_of_mul_le_rpow_step_from`: shifted
  bounded-step and unrestricted threshold decay on `Set.Ici s₀`.
* `Real.eq_zero_of_rpow_mul_le_rpow_step`: Stampacchia general-exponent threshold decay under
  `t ^ α * f (s + t) ≤ B * f s ^ γ` with `0 < α` and `1 < γ`.
* `Real.rpow_balance_eq`, `Real.le_of_forall_pos_add_rpow_le`: optimal two-term power balancing
  for `ε + C * ε ^ (-p) * I ^ q` (handling `I = 0` cleanly).
* `Real.rpow_balance_lower_bound`, `Real.rpow_balance_min_eq`: sharp weighted AM–GM lower bound
  and exact attainment confirming optimality of the exponent `q / (1 + p)`.
* `Real.not_eq_zero_of_mul_le_step_exp`, `Real.thresholdDecay_linear_cutoff_sharp`: sharpness
  counterexample at `β = 0` and active non-vacuity / sharp-constant witness at `β = 1`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Continuous-threshold nonlinear decay -/

section ThresholdDecay

private lemma two_rpow_neg_lt_one {β : ℝ} (hβ : 0 < β) : (2 : ℝ) ^ (-β) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hβ)

private lemma half_pow_rpow_eq {β : ℝ} (k : ℕ) :
    ((1 / 2 : ℝ) ^ k) ^ β = ((2 : ℝ) ^ (-β)) ^ k := by
  rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mul_comm (k : ℝ) β, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast,
    one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Bounded-step continuous-threshold nonlinear decay on `[0, ∞)`: if `f` is nonnegative and
antitone on `Set.Ici 0`, satisfies `t * f (u + t) ≤ B * f u ^ (1 + β)` for all `u ≥ 0` and
`t ∈ Set.Ioc 0 t_max` with `0 < B`, `0 < β`, and `2 * B * f 0 ^ β ≤ t_max`, then `f s = 0` for
every `s ≥ (2 * B / (1 - (2 : ℝ) ^ (-β))) * f 0 ^ β`. -/
theorem eq_zero_of_mul_le_rpow_step_Ioc {f : ℝ → ℝ} {B β t_max s : ℝ}
    (hB : 0 < B) (hβ : 0 < β)
    (hf_nonneg : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hf_anti : AntitoneOn f (Set.Ici 0))
    (hstep : ∀ u ≥ 0, ∀ t ∈ Set.Ioc 0 t_max, t * f (u + t) ≤ B * f u ^ (1 + β))
    (ht_max : 2 * B * f 0 ^ β ≤ t_max)
    (hs : (2 * B / (1 - (2 : ℝ) ^ (-β))) * f 0 ^ β ≤ s) :
    f s = 0 := by
  let seq : ℕ → ℝ := Nat.rec 0 (fun _ u ↦ u + 2 * B * f u ^ β)
  have hseq_zero : seq 0 = 0 := rfl
  have hseq_succ : ∀ k, seq (k + 1) = seq k + 2 * B * f (seq k) ^ β := fun _ ↦ rfl
  have hseq_nonneg : ∀ k, 0 ≤ seq k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [hseq_succ]
      have hfk : 0 ≤ f (seq k) := hf_nonneg _ ih
      have hpow : 0 ≤ f (seq k) ^ β := Real.rpow_nonneg hfk β
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hB.le) hpow]
  have hhalf : ∀ k, f (seq (k + 1)) ≤ (1 / 2 : ℝ) * f (seq k) := by
    intro k
    have hu : 0 ≤ seq k := hseq_nonneg k
    have hfu : 0 ≤ f (seq k) := hf_nonneg _ hu
    by_cases h0 : f (seq k) = 0
    · have hpow0 : f (seq k) ^ β = 0 := by rw [h0, Real.zero_rpow hβ.ne']
      rw [hseq_succ, hpow0, mul_zero, add_zero, h0, mul_zero]
    · have hfu_pos : 0 < f (seq k) := lt_of_le_of_ne hfu (Ne.symm h0)
      set t : ℝ := 2 * B * f (seq k) ^ β
      have ht_pos : 0 < t := mul_pos (mul_pos two_pos hB) (Real.rpow_pos_of_pos hfu_pos β)
      have hfu_le : f (seq k) ≤ f 0 := hf_anti (Set.mem_Ici.mpr le_rfl) hu hu
      have ht_le : t ≤ t_max := by
        have hrpow_le : f (seq k) ^ β ≤ f 0 ^ β := Real.rpow_le_rpow hfu hfu_le hβ.le
        have hmul : 2 * B * f (seq k) ^ β ≤ 2 * B * f 0 ^ β :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        exact hmul.trans ht_max
      have hstep_k : t * f (seq k + t) ≤ B * f (seq k) ^ (1 + β) :=
        hstep (seq k) hu t ⟨ht_pos, ht_le⟩
      have hsplit : B * f (seq k) ^ (1 + β) = t * ((1 / 2 : ℝ) * f (seq k)) := by
        rw [Real.rpow_add hfu_pos, Real.rpow_one]
        dsimp [t]
        ring
      rw [hsplit] at hstep_k
      rw [hseq_succ]
      exact le_of_mul_le_mul_left hstep_k ht_pos
  have hf_decay : ∀ k, f (seq k) ≤ (1 / 2 : ℝ) ^ k * f 0 := by
    intro k
    induction k with
    | zero => rw [hseq_zero, pow_zero, one_mul]
    | succ k ih =>
      calc
        f (seq (k + 1)) ≤ (1 / 2 : ℝ) * f (seq k) := hhalf k
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * f 0) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * f 0 := by ring
  set r : ℝ := (2 : ℝ) ^ (-β)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr_lt : r < 1 := two_rpow_neg_lt_one hβ
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  have hseq_bound : ∀ k, seq k ≤ 2 * B * f 0 ^ β * ((1 - r ^ k) / (1 - r)) := by
    intro k
    induction k with
    | zero => rw [hseq_zero, pow_zero, sub_self, zero_div, mul_zero]
    | succ k ih =>
      have hfk_nonneg : 0 ≤ f (seq k) := hf_nonneg _ (hseq_nonneg k)
      have hstep_rpow : f (seq k) ^ β ≤ r ^ k * f 0 ^ β := by
        calc
          f (seq k) ^ β ≤ ((1 / 2 : ℝ) ^ k * f 0) ^ β :=
            Real.rpow_le_rpow hfk_nonneg (hf_decay k) hβ.le
          _ = ((1 / 2 : ℝ) ^ k) ^ β * f 0 ^ β :=
            Real.mul_rpow (by positivity) (hf_nonneg 0 le_rfl)
          _ = r ^ k * f 0 ^ β := by rw [half_pow_rpow_eq]
      have hinc : 2 * B * f (seq k) ^ β ≤ 2 * B * f 0 ^ β * r ^ k := by
        calc
          2 * B * f (seq k) ^ β ≤ 2 * B * (r ^ k * f 0 ^ β) :=
            mul_le_mul_of_nonneg_left hstep_rpow (by positivity)
          _ = 2 * B * f 0 ^ β * r ^ k := by ring
      have hgeom : (1 - r ^ k) / (1 - r) + r ^ k = (1 - r ^ (k + 1)) / (1 - r) := by
        have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
        field_simp [h1r_ne]
        ring
      calc
        seq (k + 1) = seq k + 2 * B * f (seq k) ^ β := hseq_succ k
        _ ≤ 2 * B * f 0 ^ β * ((1 - r ^ k) / (1 - r)) + 2 * B * f 0 ^ β * r ^ k :=
          add_le_add ih hinc
        _ = 2 * B * f 0 ^ β * ((1 - r ^ k) / (1 - r) + r ^ k) := by ring
        _ = 2 * B * f 0 ^ β * ((1 - r ^ (k + 1)) / (1 - r)) := by rw [hgeom]
  have hseq_le_s : ∀ k, seq k ≤ s := by
    intro k
    have hfrac : (1 - r ^ k) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nonneg k)) h1r_pos.le
    have hcoeff : 0 ≤ 2 * B * f 0 ^ β :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (hf_nonneg 0 le_rfl) β)
    calc
      seq k ≤ 2 * B * f 0 ^ β * ((1 - r ^ k) / (1 - r)) := hseq_bound k
      _ ≤ 2 * B * f 0 ^ β * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hfrac hcoeff
      _ = (2 * B / (1 - r)) * f 0 ^ β := by ring
      _ ≤ s := hs
  have hs_nonneg : 0 ≤ s := by
    have h0 := hseq_le_s 0
    rwa [hseq_zero] at h0
  have hfs_nonneg : 0 ≤ f s := hf_nonneg s hs_nonneg
  have hfs_le : ∀ k, f s ≤ (1 / 2 : ℝ) ^ k * f 0 := fun k ↦
    (hf_anti (hseq_nonneg k) hs_nonneg (hseq_le_s k)).trans (hf_decay k)
  have htend : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * f 0) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa [zero_mul] using hpow.mul_const (f 0)
  have hfs_nonpos : f s ≤ 0 := ge_of_tendsto' htend hfs_le
  exact le_antisymm hfs_nonpos hfs_nonneg

/-- Continuous-threshold De Giorgi / Eyssidieux–Guedj–Zeriahi nonlinear decay lemma: if `f` is
nonnegative and antitone on `Set.Ici 0` and satisfies `t * f (u + t) ≤ B * f u ^ (1 + β)` for all
`u ≥ 0` and `t > 0` with `0 < B` and `0 < β`, then `f s = 0` for every
`s ≥ (2 * B / (1 - (2 : ℝ) ^ (-β))) * f 0 ^ β`. -/
theorem eq_zero_of_mul_le_rpow_step {f : ℝ → ℝ} {B β s : ℝ}
    (hB : 0 < B) (hβ : 0 < β)
    (hf_nonneg : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hf_anti : AntitoneOn f (Set.Ici 0))
    (hstep : ∀ u ≥ 0, ∀ t > 0, t * f (u + t) ≤ B * f u ^ (1 + β))
    (hs : (2 * B / (1 - (2 : ℝ) ^ (-β))) * f 0 ^ β ≤ s) :
    f s = 0 :=
  eq_zero_of_mul_le_rpow_step_Ioc hB hβ hf_nonneg hf_anti
    (fun u hu t ht ↦ hstep u hu t ht.1) le_rfl hs

/-- Shifted bounded-step continuous-threshold nonlinear decay on `[s₀, ∞)`: if `f` is nonnegative
and antitone on `Set.Ici s₀`, satisfies `t * f (u + t) ≤ B * f u ^ (1 + β)` for all `u ≥ s₀` and
`t ∈ Set.Ioc 0 t_max` with `0 < B`, `0 < β`, and `2 * B * f s₀ ^ β ≤ t_max`, then `f s = 0` for
every `s ≥ s₀ + (2 * B / (1 - (2 : ℝ) ^ (-β))) * f s₀ ^ β`. -/
theorem eq_zero_of_mul_le_rpow_step_from_Ioc {f : ℝ → ℝ} {s₀ B β t_max s : ℝ}
    (hB : 0 < B) (hβ : 0 < β)
    (hf_nonneg : ∀ u, s₀ ≤ u → 0 ≤ f u)
    (hf_anti : AntitoneOn f (Set.Ici s₀))
    (hstep : ∀ u ≥ s₀, ∀ t ∈ Set.Ioc 0 t_max, t * f (u + t) ≤ B * f u ^ (1 + β))
    (ht_max : 2 * B * f s₀ ^ β ≤ t_max)
    (hs : s₀ + (2 * B / (1 - (2 : ℝ) ^ (-β))) * f s₀ ^ β ≤ s) :
    f s = 0 := by
  let g : ℝ → ℝ := fun u ↦ f (s₀ + u)
  have hg_nonneg : ∀ u, 0 ≤ u → 0 ≤ g u := fun u hu ↦ hf_nonneg (s₀ + u) (by linarith)
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro u₁ hu₁ u₂ hu₂ h12
    exact hf_anti (show s₀ ≤ s₀ + u₁ by linarith [Set.mem_Ici.mp hu₁])
      (show s₀ ≤ s₀ + u₂ by linarith [Set.mem_Ici.mp hu₂]) (by linarith)
  have hg_step : ∀ u ≥ 0, ∀ t ∈ Set.Ioc 0 t_max, t * g (u + t) ≤ B * g u ^ (1 + β) := by
    intro u hu t ht
    simpa [g, add_assoc] using hstep (s₀ + u) (by linarith) t ht
  have hg_tmax : 2 * B * g 0 ^ β ≤ t_max := by simpa [g] using ht_max
  have hu_ge : (2 * B / (1 - (2 : ℝ) ^ (-β))) * g 0 ^ β ≤ s - s₀ := by
    simpa [g] using sub_le_sub_right hs s₀
  have hzero : g (s - s₀) = 0 :=
    eq_zero_of_mul_le_rpow_step_Ioc hB hβ hg_nonneg hg_anti hg_step hg_tmax hu_ge
  simpa [g] using hzero

/-- Shifted-start continuous-threshold nonlinear decay on `[s₀, ∞)`: if `f` is nonnegative and
antitone on `Set.Ici s₀` and satisfies `t * f (u + t) ≤ B * f u ^ (1 + β)` for all `u ≥ s₀` and
`t > 0` with `0 < B` and `0 < β`, then `f s = 0` for every
`s ≥ s₀ + (2 * B / (1 - (2 : ℝ) ^ (-β))) * f s₀ ^ β`. -/
theorem eq_zero_of_mul_le_rpow_step_from {f : ℝ → ℝ} {s₀ B β s : ℝ}
    (hB : 0 < B) (hβ : 0 < β)
    (hf_nonneg : ∀ u, s₀ ≤ u → 0 ≤ f u)
    (hf_anti : AntitoneOn f (Set.Ici s₀))
    (hstep : ∀ u ≥ s₀, ∀ t > 0, t * f (u + t) ≤ B * f u ^ (1 + β))
    (hs : s₀ + (2 * B / (1 - (2 : ℝ) ^ (-β))) * f s₀ ^ β ≤ s) :
    f s = 0 :=
  eq_zero_of_mul_le_rpow_step_from_Ioc hB hβ hf_nonneg hf_anti
    (fun u hu t ht ↦ hstep u hu t ht.1) le_rfl hs

/-- Stampacchia general-exponent continuous-threshold decay: if `f` is nonnegative and antitone on
`Set.Ici 0` and satisfies `t ^ α * f (u + t) ≤ B * f u ^ γ` for all `u ≥ 0` and `t > 0` with
`0 < B`, `0 < α`, and `1 < γ`, then `f s = 0` for every
`s ≥ (2 * B ^ (1 / α) / (1 - (2 : ℝ) ^ (-(γ - 1)))) * f 0 ^ ((γ - 1) / α)`. -/
theorem eq_zero_of_rpow_mul_le_rpow_step {f : ℝ → ℝ} {B α γ s : ℝ}
    (hB : 0 < B) (hα : 0 < α) (hγ : 1 < γ)
    (hf_nonneg : ∀ u, 0 ≤ u → 0 ≤ f u)
    (hf_anti : AntitoneOn f (Set.Ici 0))
    (hstep : ∀ u ≥ 0, ∀ t > 0, t ^ α * f (u + t) ≤ B * f u ^ γ)
    (hs : (2 * B ^ (1 / α) / (1 - (2 : ℝ) ^ (-(γ - 1)))) * f 0 ^ ((γ - 1) / α) ≤ s) :
    f s = 0 := by
  let g : ℝ → ℝ := fun u ↦ f u ^ (1 / α)
  have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα
  have hB' : 0 < B ^ (1 / α) := Real.rpow_pos_of_pos hB _
  have hβ' : 0 < γ - 1 := sub_pos.mpr hγ
  have hg_nonneg : ∀ u, 0 ≤ u → 0 ≤ g u := fun u hu ↦
    Real.rpow_nonneg (hf_nonneg u hu) _
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro u₁ hu₁ u₂ hu₂ h12
    exact Real.rpow_le_rpow (hf_nonneg u₂ hu₂) (hf_anti hu₁ hu₂ h12) hinv_pos.le
  have hg_step : ∀ u ≥ 0, ∀ t > 0, t * g (u + t) ≤ B ^ (1 / α) * g u ^ (1 + (γ - 1)) := by
    intro u hu t ht
    have hfu : 0 ≤ f u := hf_nonneg u hu
    have hfut : 0 ≤ f (u + t) := hf_nonneg (u + t) (by linarith)
    have hbase := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg ht.le α) hfut)
      (hstep u hu t ht) hinv_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le α) hfut,
      Real.mul_rpow hB.le (Real.rpow_nonneg hfu γ),
      ← Real.rpow_mul ht.le, mul_one_div_cancel hα.ne', Real.rpow_one,
      ← Real.rpow_mul hfu, mul_comm γ (1 / α), Real.rpow_mul hfu] at hbase
    simpa [g, add_sub_cancel] using hbase
  have hg0 : g 0 ^ (γ - 1) = f 0 ^ ((γ - 1) / α) := by
    dsimp [g]
    rw [← Real.rpow_mul (hf_nonneg 0 le_rfl)]
    ring_nf
  have hs' : (2 * B ^ (1 / α) / (1 - (2 : ℝ) ^ (-(γ - 1)))) * g 0 ^ (γ - 1) ≤ s := by
    rwa [hg0]
  have hgs : g s = 0 :=
    eq_zero_of_mul_le_rpow_step hB' hβ' hg_nonneg hg_anti hg_step hs'
  have hs_nonneg : 0 ≤ s := by
    have h1r : 0 < 1 - (2 : ℝ) ^ (-(γ - 1)) := sub_pos.mpr (two_rpow_neg_lt_one hβ')
    have h0 : 0 ≤ (2 * B ^ (1 / α) / (1 - (2 : ℝ) ^ (-(γ - 1)))) * f 0 ^ ((γ - 1) / α) :=
      mul_nonneg (div_nonneg (by positivity) h1r.le) (Real.rpow_nonneg (hf_nonneg 0 le_rfl) _)
    exact h0.trans hs
  exact (Real.rpow_eq_zero (hf_nonneg s hs_nonneg) hinv_pos.ne').mp hgs

end ThresholdDecay

/-! ### Optimal two-term power balancing -/

section PowerBalancing

/-- Exact power-balancing identity: for `0 < p` and `0 < I`, substituting `ε = I ^ (q / (1 + p))`
balances the two competing terms `ε` and `C * ε ^ (-p) * I ^ q` into `(1 + C) * I ^ (q / (1 + p))`.
-/
theorem rpow_balance_eq {C p q I : ℝ} (hp : 0 < p) (hI : 0 < I) :
    I ^ (q / (1 + p)) + C * (I ^ (q / (1 + p))) ^ (-p) * I ^ q =
      (1 + C) * I ^ (q / (1 + p)) := by
  have hp1 : 1 + p ≠ 0 := by linarith
  have hexp : q / (1 + p) * (-p) + q = q / (1 + p) := by
    field_simp [hp1]
    ring
  have hterm : (I ^ (q / (1 + p))) ^ (-p) * I ^ q = I ^ (q / (1 + p)) := by
    rw [← Real.rpow_mul hI.le, ← Real.rpow_add hI, hexp]
  rw [mul_assoc, hterm]
  ring

/-- Two-term power-balancing bound: if `0 < p`, `0 < q`, `0 ≤ I`, and
`x ≤ a + ε + C * ε ^ (-p) * I ^ q` for all `ε > 0`, then
`x ≤ a + (1 + C) * I ^ (q / (1 + p))`. Handles `I = 0` cleanly by letting `ε → 0⁺`. -/
theorem le_of_forall_pos_add_rpow_le {x a C p q I : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hI : 0 ≤ I)
    (h : ∀ ε > 0, x ≤ a + ε + C * ε ^ (-p) * I ^ q) :
    x ≤ a + (1 + C) * I ^ (q / (1 + p)) := by
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · have hp1 : 0 < 1 + p := by linarith
    have hq_div : 0 < q / (1 + p) := div_pos hq hp1
    have hx_le : x ≤ a := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hε' := h ε hε
      rw [Real.zero_rpow hq.ne', mul_zero, add_zero] at hε'
      exact hε'
    rw [Real.zero_rpow hq_div.ne', mul_zero, add_zero]
    exact hx_le
  · have hε_pos : 0 < I ^ (q / (1 + p)) := Real.rpow_pos_of_pos hI_pos _
    have hbound := h (I ^ (q / (1 + p))) hε_pos
    calc
      x ≤ a + I ^ (q / (1 + p)) + C * (I ^ (q / (1 + p))) ^ (-p) * I ^ q := hbound
      _ = a + (I ^ (q / (1 + p)) + C * (I ^ (q / (1 + p))) ^ (-p) * I ^ q) := by ring
      _ = a + (1 + C) * I ^ (q / (1 + p)) := by rw [rpow_balance_eq hp hI_pos]

/-- Sharp weighted AM–GM lower bound for two-term power balancing: for `0 < C`, `0 < p`, `0 < I`,
and every `ε > 0`, the sum `ε + C * ε ^ (-p) * I ^ q` is bounded below by
`(1 + p) * p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p))`, showing that the
exponent `q / (1 + p)` is optimal. -/
theorem rpow_balance_lower_bound {C p q I ε : ℝ}
    (hC : 0 < C) (hp : 0 < p) (hI : 0 < I) (hε : 0 < ε) :
    (1 + p) * p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) ≤
      ε + C * ε ^ (-p) * I ^ q := by
  have hp1 : 0 < 1 + p := by linarith
  set w₁ : ℝ := p / (1 + p)
  set w₂ : ℝ := 1 / (1 + p)
  have hw₁ : 0 ≤ w₁ := div_nonneg hp.le hp1.le
  have hw₂ : 0 ≤ w₂ := div_nonneg zero_le_one hp1.le
  have hw_sum : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hp1.ne']
    ring
  set a : ℝ := ((1 + p) / p) * ε
  set b : ℝ := (1 + p) * C * ε ^ (-p) * I ^ q
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ ha hb hw_sum
  have hrhs : w₁ * a + w₂ * b = ε + C * ε ^ (-p) * I ^ q := by
    dsimp [w₁, w₂, a, b]
    field_simp [hp.ne', hp1.ne']
  have hε_cancel : ε ^ w₁ * (ε ^ (-p)) ^ w₂ = 1 := by
    rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]
    have hzero : w₁ + (-p) * w₂ = 0 := by
      dsimp [w₁, w₂]
      field_simp [hp1.ne']
      ring
    rw [hzero, Real.rpow_zero]
  have hlhs : a ^ w₁ * b ^ w₂ =
      (1 + p) * p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) := by
    have ha_pow : a ^ w₁ = (1 + p) ^ w₁ * p ^ (-w₁) * ε ^ w₁ := by
      dsimp [a]
      rw [Real.mul_rpow (by positivity) hε.le, Real.div_rpow hp1.le hp.le, div_eq_mul_inv,
        ← Real.rpow_neg hp.le]
    have hb_pow : b ^ w₂ = (1 + p) ^ w₂ * C ^ w₂ * (ε ^ (-p)) ^ w₂ * (I ^ q) ^ w₂ := by
      dsimp [b]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hI.le q),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hε.le (-p)),
        Real.mul_rpow hp1.le hC.le]
    have h1p : (1 + p) ^ w₁ * (1 + p) ^ w₂ = 1 + p := by
      rw [← Real.rpow_add hp1, hw_sum, Real.rpow_one]
    have hIq : (I ^ q) ^ w₂ = I ^ (q / (1 + p)) := by
      rw [← Real.rpow_mul hI.le]
      dsimp [w₂]
      rw [mul_one_div]
    have hneg_w₁ : -w₁ = -p / (1 + p) := by dsimp [w₁]; ring
    calc
      a ^ w₁ * b ^ w₂
          = ((1 + p) ^ w₁ * (1 + p) ^ w₂) * p ^ (-w₁) * C ^ w₂ *
              (ε ^ w₁ * (ε ^ (-p)) ^ w₂) * (I ^ q) ^ w₂ := by
            rw [ha_pow, hb_pow]; ring
      _ = (1 + p) * p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) := by
            rw [h1p, hneg_w₁, hε_cancel, mul_one, hIq]
  linarith

/-- Exact attainment of the weighted AM–GM minimum in `Real.rpow_balance_lower_bound` at
`ε = (p * C) ^ (1 / (1 + p)) * I ^ (q / (1 + p))`. -/
theorem rpow_balance_min_eq {C p q I : ℝ} (hC : 0 < C) (hp : 0 < p) (hI : 0 < I) :
    (p * C) ^ (1 / (1 + p)) * I ^ (q / (1 + p)) +
        C * ((p * C) ^ (1 / (1 + p)) * I ^ (q / (1 + p))) ^ (-p) * I ^ q =
      (1 + p) * p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) := by
  set ε : ℝ := (p * C) ^ (1 / (1 + p)) * I ^ (q / (1 + p))
  have hp1 : 0 < 1 + p := by linarith
  have hε_eq : ε = p ^ (1 / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) := by
    dsimp [ε]
    rw [Real.mul_rpow hp.le hC.le]
  have hterm : C * ε ^ (-p) * I ^ q =
      p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) := by
    have hε_pow : ε ^ (-p) =
        p ^ (-p / (1 + p)) * C ^ (-p / (1 + p)) * (I ^ (q / (1 + p))) ^ (-p) := by
      rw [hε_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hI.le _),
        Real.mul_rpow (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hC.le _),
        ← Real.rpow_mul hp.le, ← Real.rpow_mul hC.le]
      have hdiv : 1 / (1 + p) * (-p) = -p / (1 + p) := by ring
      rw [hdiv]
    have hC_comb : C * C ^ (-p / (1 + p)) = C ^ (1 / (1 + p)) := by
      rw [mul_comm, ← Real.rpow_add_one hC.ne']
      congr 1
      field_simp [hp1.ne']
      ring
    have hI_comb : (I ^ (q / (1 + p))) ^ (-p) * I ^ q = I ^ (q / (1 + p)) := by
      rw [← Real.rpow_mul hI.le, ← Real.rpow_add hI]
      congr 1
      field_simp [hp1.ne']
      ring
    calc
      C * ε ^ (-p) * I ^ q
          = p ^ (-p / (1 + p)) * (C * C ^ (-p / (1 + p))) *
              ((I ^ (q / (1 + p))) ^ (-p) * I ^ q) := by rw [hε_pow]; ring
      _ = p ^ (-p / (1 + p)) * C ^ (1 / (1 + p)) * I ^ (q / (1 + p)) := by
            rw [hC_comb, hI_comb]
  have hp_comb : p ^ (1 / (1 + p)) = p * p ^ (-p / (1 + p)) := by
    rw [mul_comm, ← Real.rpow_add_one hp.ne']
    congr 1
    field_simp [hp1.ne']
    ring
  rw [hterm, hε_eq, hp_comb]
  ring

end PowerBalancing

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

/-- Sharpness counterexample at `β = 0`: the decaying exponential `s ↦ Real.exp (-s)` is
nonnegative and antitone on `Set.Ici 0` and satisfies `t * f (s + t) ≤ Real.exp (-1) * f s`
for all `s ≥ 0` and `t > 0`, yet remains strictly positive everywhere. Hence the strict exponent
condition `0 < β` in `Real.eq_zero_of_mul_le_rpow_step` cannot be weakened to `β = 0`. -/
theorem not_eq_zero_of_mul_le_step_exp :
    (∀ s, 0 ≤ s → 0 ≤ Real.exp (-s)) ∧
      AntitoneOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ici 0) ∧
      (∀ s ≥ 0, ∀ t > 0, t * Real.exp (-(s + t)) ≤ Real.exp (-1) * Real.exp (-s)) ∧
      (∀ s : ℝ, 0 < Real.exp (-s)) := by
  refine ⟨fun s _ ↦ (Real.exp_pos (-s)).le, ?_, ?_, fun s ↦ Real.exp_pos (-s)⟩
  · intro s₁ _ s₂ _ h12
    exact Real.exp_le_exp.mpr (neg_le_neg h12)
  · intro s _ t _
    have hexp_t : t ≤ Real.exp (t - 1) := by
      have h := Real.add_one_le_exp (t - 1)
      linarith
    have hmul : t * Real.exp (-t) ≤ Real.exp (-1) := by
      calc
        t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hexp_t (Real.exp_pos (-t)).le
        _ = Real.exp (-1) := by
          rw [← Real.exp_add]
          congr 1
          ring
    calc
      t * Real.exp (-(s + t)) = (t * Real.exp (-t)) * Real.exp (-s) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-1) * Real.exp (-s) :=
        mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-s)).le

/-- Active non-vacuity and sharp-constant witness at `β = 1`, `B = 1 / 4`: the piecewise-linear
cutoff `f s = max (1 - s) 0` satisfies all hypotheses of `Real.eq_zero_of_mul_le_rpow_step` with
`f 0 = 1`, its predicted vanishing threshold `(2 * (1 / 4) / (1 - 2 ^ (-1))) * f 0 ^ 1` equals
`1`, and `f` vanishes on `[1, ∞)` while remaining strictly positive on `(-∞, 1)`. -/
theorem thresholdDecay_linear_cutoff_sharp :
    (∀ s : ℝ, 0 ≤ s → 0 ≤ max (1 - s) 0) ∧
      AntitoneOn (fun s : ℝ ↦ max (1 - s) 0) (Set.Ici 0) ∧
      (∀ s ≥ 0, ∀ t > 0,
        t * max (1 - (s + t)) 0 ≤ (1 / 4 : ℝ) * (max (1 - s) 0) ^ (1 + (1 : ℝ))) ∧
      (2 * (1 / 4 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) * (max (1 - (0 : ℝ)) 0) ^ (1 : ℝ) = 1 ∧
      (∀ s : ℝ, 1 ≤ s → max (1 - s) 0 = 0) ∧
      (∀ s : ℝ, s < 1 → 0 < max (1 - s) 0) := by
  let f : ℝ → ℝ := fun s ↦ max (1 - s) 0
  have hnonneg : ∀ s, 0 ≤ s → 0 ≤ f s := fun s _ ↦ le_max_right (1 - s) 0
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro s₁ _ s₂ _ h12
    exact max_le_max_right 0 (by linarith)
  have hstep : ∀ s ≥ 0, ∀ t > 0, t * f (s + t) ≤ (1 / 4 : ℝ) * f s ^ (1 + (1 : ℝ)) := by
    intro s _ t ht
    have hpow : f s ^ (1 + (1 : ℝ)) = f s ^ 2 := by
      have h11 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
      rw [h11, Real.rpow_natCast]
    rw [hpow]
    by_cases hst : 1 ≤ s + t
    · have hf0 : f (s + t) = 0 := max_eq_right (by linarith)
      rw [hf0, mul_zero]
      positivity
    · push Not at hst
      have hfst : f (s + t) = 1 - (s + t) := max_eq_left (by linarith)
      have hfs : f s = 1 - s := max_eq_left (by linarith)
      rw [hfst, hfs]
      nlinarith [sq_nonneg (1 - s - 2 * t)]
  have hthresh : (2 * (1 / 4 : ℝ) / (1 - (2 : ℝ) ^ (-(1 : ℝ)))) * f 0 ^ (1 : ℝ) = 1 := by
    have hf0 : f 0 = 1 := by dsimp [f]; norm_num
    rw [hf0, Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
    norm_num
  have hvanish : ∀ s, 1 ≤ s → f s = 0 := fun s hs ↦
    eq_zero_of_mul_le_rpow_step (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1)
      hnonneg hanti hstep (hthresh.le.trans hs)
  have hpos : ∀ s, s < 1 → 0 < f s := fun s hs ↦ lt_max_of_lt_left (by linarith)
  exact ⟨hnonneg, hanti, hstep, hthresh, hvanish, hpos⟩

end Witnesses

end Real
