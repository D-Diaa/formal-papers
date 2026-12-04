/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.ModifiedMahlerMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Iwahori Möbius Mahler Estimates and Tuple Digit-Exceedance Halo Bounds

This module proves the refined Mahler coefficient bound for Iwahori Möbius-slashed modified Mahler
functions and establishes the tuple digit-exceedance determinant inequalities and prefix digit-count
identities under standard Lean axioms:

1. **Iwahori Möbius Mahler coefficient estimate** (`PadicInt.moebiusIwahoriMap`,
   `PadicInt.IsScaledIntegralSeries`,
   `PadicInt.norm_fwdDiff_pow_mahler_mul_modifiedMahler_moebius_le`).
2. **Tuple digit-exceedance invariants, determinant halo bounds, and prefix digit stability**
   (`PadicInt.tupleDigitCountLe`, `PadicInt.tupleShiftedExceedZero`,
   `PadicInt.tupleShiftedExceedMax`, `PadicInt.tupleShiftedExceedZero_step_ge`,
   `PadicInt.sum_shiftedCarryCount_perm_ge`, `PadicInt.norm_det_submatrix_le_refinedHalo`,
   `PadicInt.residuePrefixDigitCountLe`, `PadicInt.residuePrefixDigitZeroCount_le_succ`,
   `PadicInt.residuePrefixDigitZeroCount_eq_succ`,
   `PadicInt.residuePrefixDigitCountLe_zero_eq_one`).

## Main declarations

* `PadicInt.moebiusIwahoriMap`, `PadicInt.IsScaledIntegralSeries`,
  `PadicInt.norm_fwdDiff_pow_mahler_mul_modifiedMahler_moebius_le`.
* `PadicInt.tupleDigitCountLe`, `PadicInt.tupleShiftedExceedZero`,
  `PadicInt.tupleShiftedExceedMax`, `PadicInt.tupleShiftedExceedZero_step_ge`,
  `PadicInt.sum_shiftedCarryCount_perm_ge`, `PadicInt.norm_det_submatrix_le_refinedHalo`.
* `PadicInt.residuePrefixDigitCountLe`, `PadicInt.residuePrefixDigitZeroCount_le_succ`,
  `PadicInt.residuePrefixDigitZeroCount_eq_succ`,
  `PadicInt.residuePrefixDigitCountLe_zero_eq_one`.
-/

public section

open Filter Polynomial
open scoped BigOperators fwdDiff Nat NNReal Topology

namespace PadicInt


/-! ### 1. Iwahori Möbius Mahler coefficient estimate -/

private lemma norm_moebius_denom_eq_one (p : ℕ) [Fact p.Prime] (c₀ : ℤ_[p]) (d₀ : ℤ_[p]ˣ)
    (x : ℤ_[p]) :
    ‖((p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p]))‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hd_norm : ‖((d₀ : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.norm_coe, PadicInt.norm_units]
  have hp_lt : ‖(p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p])‖ < 1 := by
    rw [norm_mul, norm_mul, Padic.norm_p]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hc_le : ‖(c₀ : ℚ_[p])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
    have hx_le : ‖(x : ℚ_[p])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
    calc
      (p : ℝ)⁻¹ * ‖(c₀ : ℚ_[p])‖ * ‖(x : ℚ_[p])‖
        ≤ (p : ℝ)⁻¹ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hc_le (by positivity)) hx_le
            (norm_nonneg _) (by positivity)
      _ = (p : ℝ)⁻¹ := by ring
      _ < 1 := hpinv
  rw [add_comm]
  have hne : ‖((d₀ : ℤ_[p]) : ℚ_[p])‖ ≠ ‖(p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p])‖ := by
    linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, max_eq_left (by linarith)]
  exact hd_norm

/-- Continuous Iwahori Möbius transformation `z ↦ (p a₀ z + b₀) / (p c₀ z + d₀)` on `ℤ_[p]`. -/
noncomputable def moebiusIwahoriMap (p : ℕ) [Fact p.Prime] (a₀ b₀ c₀ : ℤ_[p]) (d₀ : ℤ_[p]ˣ) :
    C(ℤ_[p], ℤ_[p]) where
  toFun x :=
    ⟨((p : ℚ_[p]) * (a₀ : ℚ_[p]) * (x : ℚ_[p]) + (b₀ : ℚ_[p])) /
        ((p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p])), by
      change ‖((p : ℚ_[p]) * (a₀ : ℚ_[p]) * (x : ℚ_[p]) + (b₀ : ℚ_[p])) /
          ((p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p]))‖ ≤ 1
      rw [norm_div, norm_moebius_denom_eq_one p c₀ d₀ x, div_one]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul, norm_mul, Padic.norm_p]
        have hp : p.Prime := Fact.out
        have hp_inv_le : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le)
        have ha : ‖(a₀ : ℚ_[p])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
        have hx : ‖(x : ℚ_[p])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
        calc
          (p : ℝ)⁻¹ * ‖(a₀ : ℚ_[p])‖ * ‖(x : ℚ_[p])‖ ≤ 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul hp_inv_le ha (norm_nonneg _) zero_le_one) hx
              (norm_nonneg _) (by norm_num)
          _ = 1 := by ring
      · rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div ?_ ?_ fun x ↦ ?_
    · fun_prop
    · fun_prop
    · intro h0
      have := norm_moebius_denom_eq_one p c₀ d₀ x
      rw [h0, norm_zero] at this
      norm_num at this

@[simp]
theorem coe_moebiusIwahoriMap_apply (p : ℕ) [Fact p.Prime] (a₀ b₀ c₀ : ℤ_[p]) (d₀ : ℤ_[p]ˣ)
    (x : ℤ_[p]) :
    ((moebiusIwahoriMap p a₀ b₀ c₀ d₀ x : ℤ_[p]) : ℚ_[p]) =
      ((p : ℚ_[p]) * (a₀ : ℚ_[p]) * (x : ℚ_[p]) + (b₀ : ℚ_[p])) /
        ((p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p])) := by
  rfl

/-- Predicate on `g ∈ C(ℤ_[p], ℤ_[p])` characterizing elements of `ℤ_[p]⟦p z⟧`: for every `t ≥ 0`,
`‖Δ_1^t g(0)‖ ≤ ‖p^t * t!‖`. -/
def IsScaledIntegralSeries (p : ℕ) [Fact p.Prime] (g : C(ℤ_[p], ℤ_[p])) : Prop :=
  ∀ t : ℕ, ‖Δ_[1]^[t] g 0‖ ≤ ‖((p : ℤ_[p]) ^ t * (t ! : ℤ_[p]))‖

private lemma continuous_fwdDiff_iter_eval_zero (p : ℕ) [Fact p.Prime] (t : ℕ) :
    Continuous (fun g : C(ℤ_[p], ℤ_[p]) ↦ Δ_[1]^[t] g 0) := by
  have heval_cont : ∀ y : ℤ_[p], Continuous (fun g : C(ℤ_[p], ℤ_[p]) ↦ g y) := by
    intro y
    rw [Metric.continuous_iff]
    intro g ε hε
    refine ⟨ε, hε, fun g' hg' ↦ ?_⟩
    rw [dist_eq_norm] at hg' ⊢
    exact (ContinuousMap.norm_coe_le_norm (g' - g) y).trans_lt hg'
  have hfn : (fun g : C(ℤ_[p], ℤ_[p]) ↦ Δ_[1]^[t] g 0) =
      fun g ↦ ∑ k ∈ Finset.range (t + 1),
        (((-1 : ℤ) ^ (t - k) * (t.choose k : ℤ) : ℤ) : ℤ_[p]) * g ((0 : ℤ_[p]) + k • 1) := by
    funext g
    rw [fwdDiff_iter_eq_sum_shift (1 : ℤ_[p]) g t 0]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [zsmul_eq_mul]
  rw [hfn]
  have hsum : ∀ S : Finset ℕ, Continuous (fun g : C(ℤ_[p], ℤ_[p]) ↦
      ∑ k ∈ S, (((-1 : ℤ) ^ (t - k) * (t.choose k : ℤ) : ℤ) : ℤ_[p]) *
        g ((0 : ℤ_[p]) + k • 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert k S hkS ihS =>
      have hstep : (fun g : C(ℤ_[p], ℤ_[p]) ↦
          ∑ j ∈ insert k S, (((-1 : ℤ) ^ (t - j) * (t.choose j : ℤ) : ℤ) : ℤ_[p]) *
            g ((0 : ℤ_[p]) + j • 1)) =
          fun g ↦ (((-1 : ℤ) ^ (t - k) * (t.choose k : ℤ) : ℤ) : ℤ_[p]) *
              g ((0 : ℤ_[p]) + k • 1) +
            ∑ j ∈ S, (((-1 : ℤ) ^ (t - j) * (t.choose j : ℤ) : ℤ) : ℤ_[p]) *
              g ((0 : ℤ_[p]) + j • 1) := by
        funext g; exact Finset.sum_insert hkS
      rw [hstep]
      exact (continuous_const.mul (heval_cont _)).add ihS
  exact hsum (Finset.range (t + 1))

theorem isClosed_isScaledIntegralSeries (p : ℕ) [Fact p.Prime] :
    IsClosed {g : C(ℤ_[p], ℤ_[p]) | IsScaledIntegralSeries p g} := by
  have heq : {g : C(ℤ_[p], ℤ_[p]) | IsScaledIntegralSeries p g} =
      ⋂ t : ℕ, {g : C(ℤ_[p], ℤ_[p]) | ‖Δ_[1]^[t] g 0‖ ≤ ‖((p : ℤ_[p]) ^ t * (t ! : ℤ_[p]))‖} := by
    ext g; simp [IsScaledIntegralSeries]
  rw [heq]
  exact isClosed_iInter fun t ↦
    isClosed_le (continuous_fwdDiff_iter_eval_zero p t).norm continuous_const

theorem isScaledIntegralSeries_const (p : ℕ) [Fact p.Prime] (c : ℤ_[p]) :
    IsScaledIntegralSeries p (ContinuousMap.const ℤ_[p] c) := by
  intro t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using PadicInt.norm_le_one c
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    have h0 : Δ_[1]^[k + 1] (ContinuousMap.const ℤ_[p] c) 0 = 0 := by
      rw [Function.iterate_succ_apply]
      have hc0 : Δ_[1] (ContinuousMap.const ℤ_[p] c) = 0 := by
        ext x; simp [fwdDiff]
      rw [hc0]
      simp [fwdDiff_iter_eq_sum_shift]
    rw [h0, norm_zero]
    exact norm_nonneg _

theorem isScaledIntegralSeries_add {p : ℕ} [Fact p.Prime] {g₁ g₂ : C(ℤ_[p], ℤ_[p])}
    (hg₁ : IsScaledIntegralSeries p g₁) (hg₂ : IsScaledIntegralSeries p g₂) :
    IsScaledIntegralSeries p (g₁ + g₂) := by
  intro t
  have hadd : Δ_[1]^[t] (g₁ + g₂) 0 = Δ_[1]^[t] g₁ 0 + Δ_[1]^[t] g₂ 0 := by
    change Δ_[1]^[t] ((g₁ : ℤ_[p] → ℤ_[p]) + (g₂ : ℤ_[p] → ℤ_[p])) 0 = _
    rw [fwdDiff_iter_add, Pi.add_apply]
  rw [hadd]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hg₁ t) (hg₂ t))

theorem isScaledIntegralSeries_smul {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) {g : C(ℤ_[p], ℤ_[p])}
    (hg : IsScaledIntegralSeries p g) :
    IsScaledIntegralSeries p (c • g) := by
  intro t
  have hsmul : Δ_[1]^[t] (c • g) 0 = c * Δ_[1]^[t] g 0 := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_eq_mul, zsmul_eq_mul]
    ring
  rw [hsmul, norm_mul]
  calc
    ‖c‖ * ‖Δ_[1]^[t] g 0‖ ≤ 1 * ‖Δ_[1]^[t] g 0‖ :=
      mul_le_mul_of_nonneg_right (PadicInt.norm_le_one c) (norm_nonneg _)
    _ = ‖Δ_[1]^[t] g 0‖ := one_mul _
    _ ≤ ‖((p : ℤ_[p]) ^ t * (t ! : ℤ_[p]))‖ := hg t

private lemma fwdDiff_iter_mahler_zero (p : ℕ) [Fact p.Prime] (t j : ℕ) :
    Δ_[1]^[t] (mahler j : C(ℤ_[p], ℤ_[p])) 0 = if t = j then 1 else 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  have hnat : ∑ k ∈ Finset.range (t + 1),
      ((-1 : ℤ) ^ (t - k) * (t.choose k : ℤ)) • mahler j ((0 : ℤ_[p]) + k • 1) =
      ((Δ_[1]^[t] (fun k : ℕ ↦ (k.choose j : ℤ)) 0 : ℤ) : ℤ_[p]) := by
    rw [fwdDiff_iter_eq_sum_shift]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (0 : ℤ_[p]) + k • (1 : ℤ_[p]) = (k : ℤ_[p]) := by simp
    rw [hk, mahler_natCast_eq]
    simp [zsmul_eq_mul]
  rw [hnat, fwdDiff_iter_choose_zero]
  split_ifs <;> simp

theorem isScaledIntegralSeries_mul {p : ℕ} [Fact p.Prime] {g₁ g₂ : C(ℤ_[p], ℤ_[p])}
    (hg₁ : IsScaledIntegralSeries p g₁) (hg₂ : IsScaledIntegralSeries p g₂) :
    IsScaledIntegralSeries p (g₁ * g₂) := by
  -- Single-term lemma: `d₁ • mahler a * d₂ • mahler b` lies in `IsScaledIntegralSeries p`:
  have hterm : ∀ a b : ℕ, ∀ d₁ d₂ : ℤ_[p],
      ‖d₁‖ ≤ ‖((p : ℤ_[p]) ^ a * (a ! : ℤ_[p]))‖ →
      ‖d₂‖ ≤ ‖((p : ℤ_[p]) ^ b * (b ! : ℤ_[p]))‖ →
      IsScaledIntegralSeries p
        ((d₁ • (mahler a : C(ℤ_[p], ℤ_[p]))) * (d₂ • (mahler b : C(ℤ_[p], ℤ_[p])))) := by
    intro a b d₁ d₂ hd₁ hd₂ t
    have hmul_eq :
        (d₁ • (mahler a : C(ℤ_[p], ℤ_[p]))) * (d₂ • (mahler b : C(ℤ_[p], ℤ_[p]))) =
          ∑ j ∈ Finset.Icc (max a b) (a + b),
            (d₁ * d₂ * (trinomialCoeff j a b : ℤ_[p])) • (mahler j : C(ℤ_[p], ℤ_[p])) := by
      apply ContinuousMap.ext; intro x
      simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
        ContinuousMap.coe_sum, Finset.sum_apply]
      have hm := congrFun (congrArg DFunLike.coe (mahler_mul_eq_sum p a b)) x
      simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        nsmul_eq_mul] at hm
      have hnc : ∀ c : ℕ, (c : C(ℤ_[p], ℤ_[p])) x = (c : ℤ_[p]) := fun _ ↦ rfl
      simp_rw [hnc] at hm
      calc
        d₁ * mahler a x * (d₂ * mahler b x)
          = d₁ * d₂ * (mahler a x * mahler b x) := by ring
        _ = d₁ * d₂ * ∑ j ∈ Finset.Icc (max a b) (a + b),
              (trinomialCoeff j a b : ℤ_[p]) * mahler j x := by rw [hm]
        _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_eq]
    -- Evaluate `Δ_1^t` at `0`:
    have heval :
        Δ_[1]^[t] (⇑(∑ j ∈ Finset.Icc (max a b) (a + b),
            (d₁ * d₂ * (trinomialCoeff j a b : ℤ_[p])) • (mahler j : C(ℤ_[p], ℤ_[p])))) 0 =
          if t ∈ Finset.Icc (max a b) (a + b) then
            d₁ * d₂ * (trinomialCoeff t a b : ℤ_[p])
          else 0 := by
      rw [ContinuousMap.coe_sum, fwdDiff_iter_finsetSum, Finset.sum_apply]
      have hsingle : ∀ j : ℕ,
          Δ_[1]^[t] ((d₁ * d₂ * (trinomialCoeff j a b : ℤ_[p])) •
            (mahler j : C(ℤ_[p], ℤ_[p]))) 0 =
            if t = j then d₁ * d₂ * (trinomialCoeff j a b : ℤ_[p]) else 0 := by
        intro j
        have hsm : Δ_[1]^[t] ((d₁ * d₂ * (trinomialCoeff j a b : ℤ_[p])) •
            (mahler j : C(ℤ_[p], ℤ_[p]))) 0 =
            (d₁ * d₂ * (trinomialCoeff j a b : ℤ_[p])) *
              Δ_[1]^[t] (mahler j : C(ℤ_[p], ℤ_[p])) 0 := by
          rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [smul_eq_mul, zsmul_eq_mul]
          ring
        rw [hsm, fwdDiff_iter_mahler_zero]
        split_ifs <;> ring
      simp_rw [hsingle]
      by_cases ht_mem : t ∈ Finset.Icc (max a b) (a + b)
      · rw [Finset.sum_eq_single t]
        · simp [ht_mem]
        · intro j _ hjt; simp [Ne.symm hjt]
        · intro h; exact False.elim (h ht_mem)
      · simp only [ht_mem, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : t ≠ j := fun h ↦ ht_mem (h ▸ hj)
        simp [hne]
    rw [heval]
    split_ifs with ht_mem
    · rw [Finset.mem_Icc] at ht_mem
      have hat : a ≤ t := le_trans (le_max_left a b) ht_mem.1
      have hbt : b ≤ t := le_trans (le_max_right a b) ht_mem.1
      -- `t !` divides `a ! * b ! * trinomialCoeff t a b`:
      have hdvd_fac : t ! ∣ a ! * b ! * trinomialCoeff t a b := by
        have htri := trinomialCoeff_mul_factorials hat hbt ht_mem.2
        have hca := Nat.choose_mul_factorial_mul_factorial (show t - b ≤ a by omega)
        have hsub_a : a - (t - b) = a + b - t := by omega
        rw [hsub_a] at hca
        have hcb := Nat.choose_mul_factorial_mul_factorial (show t - a ≤ b by omega)
        have hsub_b : b - (t - a) = a + b - t := by omega
        rw [hsub_b] at hcb
        refine ⟨a.choose (t - b) * b.choose (t - a) * (a + b - t)!, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right
          (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos (t - a)) (Nat.factorial_pos (t - b)))
            (Nat.factorial_pos (a + b - t)))
        calc
          a ! * b ! * trinomialCoeff t a b * ((t - a)! * (t - b)! * (a + b - t)!)
            = a ! * b ! * (trinomialCoeff t a b * (t - a)! * (t - b)! * (a + b - t)!) := by ring
          _ = a ! * b ! * t ! := by rw [htri]
          _ = t ! * (a.choose (t - b) * (t - b)! * (a + b - t)!) *
                (b.choose (t - a) * (t - a)! * (a + b - t)!) := by rw [hca, hcb]; ring
          _ = t ! * (a.choose (t - b) * b.choose (t - a) * (a + b - t)!) *
                ((t - a)! * (t - b)! * (a + b - t)!) := by ring
      rcases hdvd_fac with ⟨Q, hQ⟩
      have hpow_dvd : ∃ R : ℤ_[p],
          (p : ℤ_[p]) ^ a * (a ! : ℤ_[p]) * ((p : ℤ_[p]) ^ b * (b ! : ℤ_[p])) *
              (trinomialCoeff t a b : ℤ_[p]) =
            ((p : ℤ_[p]) ^ t * (t ! : ℤ_[p])) * R := by
        refine ⟨(p : ℤ_[p]) ^ (a + b - t) * (Q : ℤ_[p]), ?_⟩
        have hab_t : t + (a + b - t) = a + b := by omega
        have hQ_zp : (a ! : ℤ_[p]) * (b ! : ℤ_[p]) * (trinomialCoeff t a b : ℤ_[p]) =
            (t ! : ℤ_[p]) * (Q : ℤ_[p]) := by exact_mod_cast hQ
        calc
          (p : ℤ_[p]) ^ a * (a ! : ℤ_[p]) * ((p : ℤ_[p]) ^ b * (b ! : ℤ_[p])) *
              (trinomialCoeff t a b : ℤ_[p])
            = (p : ℤ_[p]) ^ (a + b) *
                ((a ! : ℤ_[p]) * (b ! : ℤ_[p]) * (trinomialCoeff t a b : ℤ_[p])) := by
              rw [pow_add]; ring
          _ = (p : ℤ_[p]) ^ (t + (a + b - t)) * ((t ! : ℤ_[p]) * (Q : ℤ_[p])) := by
              rw [hab_t, hQ_zp]
          _ = ((p : ℤ_[p]) ^ t * (t ! : ℤ_[p])) *
                ((p : ℤ_[p]) ^ (a + b - t) * (Q : ℤ_[p])) := by rw [pow_add]; ring
      rcases hpow_dvd with ⟨R, hR⟩
      calc
        ‖d₁ * d₂ * (trinomialCoeff t a b : ℤ_[p])‖
          = ‖d₁‖ * ‖d₂‖ * ‖(trinomialCoeff t a b : ℤ_[p])‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖(p : ℤ_[p]) ^ a * (a ! : ℤ_[p])‖ * ‖(p : ℤ_[p]) ^ b * (b ! : ℤ_[p])‖ *
              ‖(trinomialCoeff t a b : ℤ_[p])‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hd₁ hd₂ (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖(p : ℤ_[p]) ^ a * (a ! : ℤ_[p]) * ((p : ℤ_[p]) ^ b * (b ! : ℤ_[p])) *
              (trinomialCoeff t a b : ℤ_[p])‖ := by rw [← norm_mul, ← norm_mul]
        _ = ‖((p : ℤ_[p]) ^ t * (t ! : ℤ_[p])) * R‖ := by rw [hR]
        _ = ‖(p : ℤ_[p]) ^ t * (t ! : ℤ_[p])‖ * ‖R‖ := norm_mul _ _
        _ ≤ ‖(p : ℤ_[p]) ^ t * (t ! : ℤ_[p])‖ * 1 :=
          mul_le_mul_of_nonneg_left (PadicInt.norm_le_one R) (norm_nonneg _)
        _ = ‖(p : ℤ_[p]) ^ t * (t ! : ℤ_[p])‖ := mul_one _
    · rw [norm_zero]; exact norm_nonneg _
  -- Pass from finite Mahler partial sums to `g₁ * g₂` by closure:
  set S₁ : ℕ → C(ℤ_[p], ℤ_[p]) := fun N ↦
    ∑ a ∈ Finset.range N, mahlerTerm (Δ_[1]^[a] g₁ 0) a
  set S₂ : ℕ → C(ℤ_[p], ℤ_[p]) := fun N ↦
    ∑ b ∈ Finset.range N, mahlerTerm (Δ_[1]^[b] g₂ 0) b
  have hlim₁ : Tendsto S₁ atTop (𝓝 g₁) := (PadicInt.hasSum_mahler g₁).tendsto_sum_nat
  have hlim₂ : Tendsto S₂ atTop (𝓝 g₂) := (PadicInt.hasSum_mahler g₂).tendsto_sum_nat
  have hprod_in : ∀ N : ℕ, IsScaledIntegralSeries p (S₁ N * S₂ N) := by
    intro N
    dsimp [S₁, S₂]
    rw [Finset.sum_mul]
    have hsum_mem : ∀ A : Finset ℕ,
        (∀ a ∈ A, IsScaledIntegralSeries p
          (mahlerTerm (Δ_[1]^[a] g₁ 0) a *
            ∑ b ∈ Finset.range N, mahlerTerm (Δ_[1]^[b] g₂ 0) b)) →
        IsScaledIntegralSeries p
          (∑ a ∈ A, mahlerTerm (Δ_[1]^[a] g₁ 0) a *
            ∑ b ∈ Finset.range N, mahlerTerm (Δ_[1]^[b] g₂ 0) b) := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro _; simpa using isScaledIntegralSeries_const p 0
      | @insert a A haA ihA =>
        intro hA
        rw [Finset.sum_insert haA]
        exact isScaledIntegralSeries_add (hA a (Finset.mem_insert_self a A))
          (ihA fun x hx ↦ hA x (Finset.mem_insert_of_mem hx))
    refine hsum_mem (Finset.range N) fun a _ ↦ ?_
    rw [Finset.mul_sum]
    have hsum_mem2 : ∀ B : Finset ℕ,
        IsScaledIntegralSeries p
          (∑ b ∈ B, mahlerTerm (Δ_[1]^[a] g₁ 0) a * mahlerTerm (Δ_[1]^[b] g₂ 0) b) := by
      intro B
      induction B using Finset.induction_on with
      | empty => simpa using isScaledIntegralSeries_const p 0
      | @insert b B hbB ihB =>
        rw [Finset.sum_insert hbB]
        have hmt : ∀ (d : ℤ_[p]) (k : ℕ),
            mahlerTerm d k = d • (mahler k : C(ℤ_[p], ℤ_[p])) := by
          intro d k
          apply ContinuousMap.ext; intro x
          simp only [mahlerTerm_apply, ContinuousMap.smul_apply, smul_eq_mul]
          ring
        refine isScaledIntegralSeries_add ?_ ihB
        rw [hmt, hmt]
        exact hterm a b _ _ (hg₁ a) (hg₂ b)
    exact hsum_mem2 (Finset.range N)
  exact (isClosed_isScaledIntegralSeries p).mem_of_tendsto (hlim₁.mul hlim₂)
    (Eventually.of_forall hprod_in)

theorem isScaledIntegralSeries_moebiusIwahoriMap (p : ℕ) [Fact p.Prime] (a₀ b₀ c₀ : ℤ_[p])
    (d₀ : ℤ_[p]ˣ) :
    IsScaledIntegralSeries p (moebiusIwahoriMap p a₀ b₀ c₀ d₀) := by
  have hp : p.Prime := Fact.out
  -- First, `z ↦ p * z = p • mahler 1` is in `IsScaledIntegralSeries p`:
  set pz : C(ℤ_[p], ℤ_[p]) := (p : ℤ_[p]) • (mahler 1 : C(ℤ_[p], ℤ_[p]))
  have hpz : IsScaledIntegralSeries p pz := by
    intro t
    have hsm : Δ_[1]^[t] pz 0 = (p : ℤ_[p]) * Δ_[1]^[t] (mahler 1 : C(ℤ_[p], ℤ_[p])) 0 := by
      dsimp [pz]
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [smul_eq_mul, zsmul_eq_mul]; ring
    rw [hsm, fwdDiff_iter_mahler_zero]
    split_ifs with ht1
    · subst ht1; simp
    · rw [mul_zero, norm_zero]; exact norm_nonneg _
  -- Numerator `a₀ * pz + b₀` is in `IsScaledIntegralSeries p`:
  set numMap : C(ℤ_[p], ℤ_[p]) := a₀ • pz + ContinuousMap.const ℤ_[p] b₀
  have hnum : IsScaledIntegralSeries p numMap :=
    isScaledIntegralSeries_add (isScaledIntegralSeries_smul a₀ hpz)
      (isScaledIntegralSeries_const p b₀)
  -- Inverse denominator `invDen(z) = (p * c₀ * z + d₀)⁻¹` is uniform limit of geometric sums:
  set rMap : C(ℤ_[p], ℤ_[p]) := (- (c₀ * ((d₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) • pz
  have hr_in : IsScaledIntegralSeries p rMap := isScaledIntegralSeries_smul _ hpz
  have hr_pow : ∀ j : ℕ, IsScaledIntegralSeries p (rMap ^ j) := by
    intro j
    induction j with
    | zero =>
      have h1 : (rMap ^ 0 : C(ℤ_[p], ℤ_[p])) = ContinuousMap.const ℤ_[p] 1 := by ext x; simp
      rw [h1]; exact isScaledIntegralSeries_const p 1
    | succ j ih => rw [pow_succ]; exact isScaledIntegralSeries_mul ih hr_in
  set geomPart : ℕ → C(ℤ_[p], ℤ_[p]) := fun N ↦
    ((d₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ∑ j ∈ Finset.range N, rMap ^ j
  have hgeom_in : ∀ N : ℕ, IsScaledIntegralSeries p (numMap * geomPart N) := by
    intro N
    refine isScaledIntegralSeries_mul hnum (isScaledIntegralSeries_smul _ ?_)
    induction N with
    | zero => simpa using isScaledIntegralSeries_const p 0
    | succ N ihN =>
      rw [Finset.sum_range_succ]
      exact isScaledIntegralSeries_add ihN (hr_pow N)
  -- Show `numMap * geomPart N → moebiusIwahoriMap` in `C(ℤ_[p], ℤ_[p])`:
  have htend : Tendsto (fun N ↦ numMap * geomPart N) atTop
      (𝓝 (moebiusIwahoriMap p a₀ b₀ c₀ d₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpow_zero : Tendsto (fun N : ℕ ↦ ((p : ℝ)⁻¹) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hpinv_lt
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpow_zero) ε hε
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [dist_eq_norm]
    have hpt : ∀ x : ℤ_[p],
        ‖(numMap * geomPart N) x - moebiusIwahoriMap p a₀ b₀ c₀ d₀ x‖ ≤ ((p : ℝ)⁻¹) ^ N := by
      intro x
      rw [← PadicInt.norm_coe]
      have hpz_x : pz x = (p : ℤ_[p]) * x := by
        dsimp [pz]; simp [mahler_apply]
      have hd_ne : ((d₀ : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        intro h0
        have := PadicInt.norm_units d₀
        rw [← PadicInt.norm_coe, h0, norm_zero] at this
        norm_num at this
      have hd_inv : (((d₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((d₀ : ℤ_[p]) : ℚ_[p])⁻¹ := by
        have hmul_u : ((d₀ : ℤ_[p]) : ℚ_[p]) * (((d₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = 1 := by
          norm_cast; simp
        exact eq_inv_of_mul_eq_one_right hmul_u
      set rx : ℚ_[p] := ((rMap x : ℤ_[p]) : ℚ_[p])
      have hr_x : rMap x = - (c₀ * ((d₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * ((p : ℤ_[p]) * x) := by
        dsimp only [rMap]
        rw [ContinuousMap.smul_apply, smul_eq_mul, hpz_x]
      have hrx_eq : rx = - ((p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p])) / ((d₀ : ℤ_[p]) : ℚ_[p]) := by
        dsimp [rx]
        rw [hr_x]
        push_cast
        rw [hd_inv]
        ring
      have hden_eq : (p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p]) =
          ((d₀ : ℤ_[p]) : ℚ_[p]) * (1 - rx) := by
        rw [hrx_eq]
        field_simp
        ring
      have h1_sub_ne : (1 : ℚ_[p]) - rx ≠ 0 := by
        intro h0
        have hden0 : (p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p]) = 0 := by
          rw [hden_eq, h0, mul_zero]
        have := norm_moebius_denom_eq_one p c₀ d₀ x
        rw [hden0, norm_zero] at this
        norm_num at this
      have hgeom_id : (∑ j ∈ Finset.range N, rx ^ j) - (1 - rx)⁻¹ =
          - (rx ^ N) / (1 - rx) := by
        have h1 : (∑ j ∈ Finset.range N, rx ^ j) * (1 - rx) = 1 - rx ^ N := by
          clear * -
          induction N with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
        apply mul_right_cancel₀ h1_sub_ne
        rw [sub_mul, h1, inv_mul_cancel₀ h1_sub_ne, div_mul_cancel₀ _ h1_sub_ne]
        ring
      have hlhs_coe : (((numMap * geomPart N) x -
          moebiusIwahoriMap p a₀ b₀ c₀ d₀ x : ℤ_[p]) : ℚ_[p]) =
          ((numMap x : ℤ_[p]) : ℚ_[p]) * (- (rx ^ N)) /
            ((p : ℚ_[p]) * (c₀ : ℚ_[p]) * (x : ℚ_[p]) + ((d₀ : ℤ_[p]) : ℚ_[p])) := by
        have hnum_x : numMap x = a₀ * ((p : ℤ_[p]) * x) + b₀ := by
          dsimp only [numMap]
          simp [hpz_x, smul_eq_mul]
        have hgeom_x : geomPart N x =
            ((d₀⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ∑ j ∈ Finset.range N, (rMap ^ j) x := by
          dsimp only [geomPart]
          rw [ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_sum, Finset.sum_apply]
        have hsum_coe : (((∑ j ∈ Finset.range N, (rMap ^ j) x : ℤ_[p]) : ℚ_[p])) =
            ∑ j ∈ Finset.range N, rx ^ j := by
          clear * -
          induction N with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, PadicInt.coe_add, ih]
            simp [rx]
        rw [PadicInt.coe_sub, ContinuousMap.mul_apply, PadicInt.coe_mul,
          coe_moebiusIwahoriMap_apply, hgeom_x, PadicInt.coe_mul, hsum_coe, hd_inv, hden_eq,
          hnum_x]
        push_cast
        have hrew :
            ((a₀ : ℚ_[p]) * ((p : ℚ_[p]) * (x : ℚ_[p])) + (b₀ : ℚ_[p])) *
                (((d₀ : ℤ_[p]) : ℚ_[p])⁻¹ * ∑ j ∈ Finset.range N, rx ^ j) -
              ((p : ℚ_[p]) * (a₀ : ℚ_[p]) * (x : ℚ_[p]) + (b₀ : ℚ_[p])) /
                (((d₀ : ℤ_[p]) : ℚ_[p]) * (1 - rx)) =
              ((a₀ : ℚ_[p]) * ((p : ℚ_[p]) * (x : ℚ_[p])) + (b₀ : ℚ_[p])) *
                (((d₀ : ℤ_[p]) : ℚ_[p])⁻¹ * ((∑ j ∈ Finset.range N, rx ^ j) - (1 - rx)⁻¹)) := by
          field_simp
        rw [hrew, hgeom_id]
        field_simp
      rw [hlhs_coe, norm_div, norm_moebius_denom_eq_one p c₀ d₀ x, div_one, norm_mul, norm_neg,
        norm_pow]
      have hnum_le : ‖((numMap x : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
        rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
      have hrx_le : ‖rx‖ ≤ (p : ℝ)⁻¹ := by
        rw [hrx_eq, norm_div, norm_neg, PadicInt.norm_coe, PadicInt.norm_units, div_one,
          norm_mul, norm_mul, Padic.norm_p]
        have hc : ‖(c₀ : ℚ_[p])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
        have hx : ‖(x : ℚ_[p])‖ ≤ 1 := by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one _
        calc
          (p : ℝ)⁻¹ * ‖(c₀ : ℚ_[p])‖ * ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hx
              (norm_nonneg _) (by positivity)
          _ = (p : ℝ)⁻¹ := by ring
      calc
        ‖((numMap x : ℤ_[p]) : ℚ_[p])‖ * ‖rx‖ ^ N
          ≤ 1 * ((p : ℝ)⁻¹) ^ N :=
            mul_le_mul hnum_le (pow_le_pow_left₀ (norm_nonneg _) hrx_le N)
              (pow_nonneg (norm_nonneg _) N) zero_le_one
        _ = ((p : ℝ)⁻¹) ^ N := one_mul _
    have hnorm_le : ‖numMap * geomPart N - moebiusIwahoriMap p a₀ b₀ c₀ d₀‖ ≤ ((p : ℝ)⁻¹) ^ N :=
      (ContinuousMap.norm_le _ (by positivity)).mpr hpt
    have hN₀' := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₀'
    exact lt_of_le_of_lt hnorm_le hN₀'
  exact (isClosed_isScaledIntegralSeries p).mem_of_tendsto htend (Eventually.of_forall hgeom_in)

/-- Refined Mahler coefficient estimate (`[LWX17, Lemma 3.12]` / core of `P:finer halo estimate`):
for any `a₀ b₀ c₀ : ℤ_[p]`, `d₀ : ℤ_[p]ˣ`, and `s m n : ℕ`, the `m`-th Mahler coefficient of
`p^s • mahler s * (modifiedMahlerMap p n ∘ moebiusIwahoriMap p a₀ b₀ c₀ d₀)` has `p`-adic norm at
most `p ^ (-(m - ⌊n / p⌋ + D(m, n)))`. -/
theorem norm_fwdDiff_pow_mahler_mul_modifiedMahler_moebius_le (p : ℕ) [Fact p.Prime]
    (a₀ b₀ c₀ : ℤ_[p]) (d₀ : ℤ_[p]ˣ) (s m n : ℕ) :
    ‖Δ_[1]^[m] (((p : ℤ_[p]) ^ s • (mahler s : C(ℤ_[p], ℤ_[p]))) *
        (modifiedMahlerMap p n).comp (moebiusIwahoriMap p a₀ b₀ c₀ d₀)) 0‖ ≤
      (p : ℝ) ^ (- ((m : ℤ) - (n / p : ℤ) + (shiftedCarryCount p m n : ℤ))) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  set μ := moebiusIwahoriMap p a₀ b₀ c₀ d₀
  set F : C(ℤ_[p], ℤ_[p]) := (modifiedMahlerMap p n).comp μ
  -- Step 1: `n ! • F` lies in `IsScaledIntegralSeries p`:
  have hF_scaled : IsScaledIntegralSeries p ((n ! : ℤ_[p]) • F) := by
    -- Express `n ! • m_n(z)` as a polynomial in `ℤ_[p][X]` via `modifiedMahlerMap_eq_sum_mahler`:
    have hexpand : (n ! : ℤ_[p]) • F =
        ∑ k ∈ Finset.range (n + 1),
          (mahlerToModifiedEntry p k n * ((n ! / k ! : ℕ) : ℤ_[p])) •
            ((k ! : ℤ_[p]) • (mahler k).comp μ) := by
      apply ContinuousMap.ext; intro x
      simp only [F, ContinuousMap.smul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_sum,
        Finset.sum_apply, smul_eq_mul]
      have hm_eq := congrFun (congrArg DFunLike.coe (modifiedMahlerMap_eq_sum_mahler p n)) (μ x)
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
        smul_eq_mul] at hm_eq
      rw [hm_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hdvd : k ! ∣ n ! := Nat.factorial_dvd_factorial (by omega)
      have hdiv_mul : (n ! / k !) * k ! = n ! := Nat.div_mul_cancel hdvd
      have hcast : ((n ! / k ! : ℕ) : ℤ_[p]) * (k ! : ℤ_[p]) = (n ! : ℤ_[p]) := by
        exact_mod_cast hdiv_mul
      calc
        (n ! : ℤ_[p]) * (mahlerToModifiedEntry p k n * mahler k (μ x))
          = mahlerToModifiedEntry p k n * (((n ! / k ! : ℕ) : ℤ_[p]) * (k ! : ℤ_[p])) *
              mahler k (μ x) := by rw [hcast]; ring
        _ = _ := by ring
    rw [hexpand]
    -- Each `(k ! : ℤ_[p]) • (mahler k ∘ μ) = ∏_{i < k} (μ - i)` lies in `IsScaledIntegralSeries`:
    have hk_poch : ∀ k : ℕ,
        ((k ! : ℤ_[p]) • (mahler k).comp μ) =
          ∏ i ∈ Finset.range k, (μ - ContinuousMap.const ℤ_[p] (i : ℤ_[p])) := by
      intro k
      apply ContinuousMap.ext; intro x
      have hprod_app : ∀ m : ℕ,
          (∏ i ∈ Finset.range m, (μ - ContinuousMap.const ℤ_[p] (i : ℤ_[p]))) x =
            ∏ i ∈ Finset.range m, (μ x - (i : ℤ_[p])) := by
        intro m
        induction m with
        | zero => simp
        | succ j ih => simp [Finset.prod_range_succ, ih]
      rw [hprod_app k]
      simp only [ContinuousMap.smul_apply, ContinuousMap.comp_apply, smul_eq_mul]
      -- Check equality on dense `ℕ ⊆ ℤ_[p]` for `y = μ x`:
      have hpoch_id : ∀ y : ℤ_[p],
          (k ! : ℤ_[p]) * mahler k y = ∏ i ∈ Finset.range k, (y - (i : ℤ_[p])) := by
        have hf1 : Continuous fun y : ℤ_[p] ↦ (k ! : ℤ_[p]) * mahler k y := by fun_prop
        have hf2 : Continuous fun y : ℤ_[p] ↦ ∏ i ∈ Finset.range k, (y - (i : ℤ_[p])) := by
          fun_prop
        exact congrFun (PadicInt.denseRange_natCast.equalizer hf1 hf2 (funext fun r ↦ by
          dsimp only [Function.comp_apply]
          rw [mahler_natCast_eq]
          apply PadicInt.coe_inj.mp
          push_cast
          have hdesc := Nat.descFactorial_eq_factorial_mul_choose r k
          have hprod_nat : ((r.descFactorial k : ℕ) : ℚ_[p]) =
              ∏ i ∈ Finset.range k, ((r : ℚ_[p]) - (i : ℚ_[p])) := by
            clear * -
            induction k with
            | zero => simp
            | succ j ihj =>
              rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul]
              by_cases hrj : r < j
              · have h0 : r.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hrj
                rw [h0, Nat.cast_zero, mul_zero]
                symm
                rw [← Finset.prod_range_succ]
                exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self _)
              · push Not at hrj
                rw [ihj, Nat.cast_sub hrj, mul_comm]
          have hprod_coe : (((∏ i ∈ Finset.range k, ((r : ℤ_[p]) - (i : ℤ_[p])) : ℤ_[p]) : ℚ_[p])) =
              ∏ i ∈ Finset.range k, ((r : ℚ_[p]) - (i : ℚ_[p])) := by
            clear * -
            induction k with
            | zero => simp
            | succ j ihj =>
              rw [Finset.prod_range_succ, Finset.prod_range_succ, PadicInt.coe_mul, ihj,
                PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_natCast]
          rw [← Nat.cast_mul, ← hdesc, hprod_nat, hprod_coe]))
      exact hpoch_id (μ x)
    have hsum_mem : ∀ K : Finset ℕ,
        IsScaledIntegralSeries p
          (∑ k ∈ K, (mahlerToModifiedEntry p k n * ((n ! / k ! : ℕ) : ℤ_[p])) •
            ((k ! : ℤ_[p]) • (mahler k).comp μ)) := by
      intro K
      induction K using Finset.induction_on with
      | empty => simpa using isScaledIntegralSeries_const p 0
      | @insert k K hkK ihK =>
        rw [Finset.sum_insert hkK]
        refine isScaledIntegralSeries_add ?_ ihK
        rw [hk_poch k]
        refine isScaledIntegralSeries_smul _ ?_
        clear ihK hkK K
        induction k with
        | zero =>
          have h1 : (∏ i ∈ Finset.range 0, (μ - ContinuousMap.const ℤ_[p] (i : ℤ_[p]))) =
              ContinuousMap.const ℤ_[p] 1 := by ext x; simp
          rw [h1]; exact isScaledIntegralSeries_const p 1
        | succ k ihk =>
          rw [Finset.prod_range_succ]
          refine isScaledIntegralSeries_mul ihk ?_
          rw [sub_eq_add_neg]
          have hneg : - ContinuousMap.const ℤ_[p] (k : ℤ_[p]) =
              ContinuousMap.const ℤ_[p] (-(k : ℤ_[p])) := by ext x; simp
          rw [hneg]
          exact isScaledIntegralSeries_add (isScaledIntegralSeries_moebiusIwahoriMap p a₀ b₀ c₀ d₀)
            (isScaledIntegralSeries_const p _)
    exact hsum_mem (Finset.range (n + 1))
  -- Step 2: Bound `d_t := Δ_1^t F 0` for each `t : ℕ`:
  set d : ℕ → ℤ_[p] := fun t ↦ Δ_[1]^[t] F 0
  have hd_bound : ∀ t : ℕ,
      ‖d t‖ ≤ (p : ℝ) ^ (- max ((t : ℤ) + ((t !).factorization p : ℤ) -
        ((n !).factorization p : ℤ)) 0) := by
    intro t
    have hdt_one : ‖d t‖ ≤ 1 := PadicInt.norm_le_one (d t)
    have hsm : Δ_[1]^[t] ((n ! : ℤ_[p]) • F) 0 = (n ! : ℤ_[p]) * d t := by
      dsimp [d]
      rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [smul_eq_mul, zsmul_eq_mul]; ring
    have hscaled := hF_scaled t
    rw [hsm, norm_mul, norm_mul, norm_pow, PadicInt.norm_p] at hscaled
    have hfac_norm : ∀ k : ℕ, ‖(k ! : ℤ_[p])‖ = (p : ℝ) ^ (- ((k !).factorization p : ℤ)) := by
      intro k
      have hk_ne : ((k ! : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [← PadicInt.norm_coe, PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation hk_ne,
        Padic.valuation_natCast, ← Nat.factorization_def (k !) hp]
    have hpow_inv : ((p : ℝ)⁻¹) ^ t = (p : ℝ) ^ (- (t : ℤ)) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [hfac_norm n, hfac_norm t, hpow_inv, ← zpow_add₀ (by positivity)] at hscaled
    have hn_pos : 0 < (p : ℝ) ^ (- ((n !).factorization p : ℤ)) := zpow_pos (by positivity) _
    have hdt_two : ‖d t‖ ≤
        (p : ℝ) ^ (- ((t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ))) := by
      rw [← le_div_iff₀' hn_pos, ← zpow_sub₀ (by positivity)] at hscaled
      convert hscaled using 2
      ring
    by_cases hge0 : 0 ≤ (t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ)
    · rwa [max_eq_left hge0]
    · push Not at hge0
      rw [max_eq_right hge0.le, neg_zero, zpow_zero]
      exact hdt_one
  -- Step 3: Expand `F` in Mahler series and extract `m`-th coefficient of `p^s mahler s * F`:
  have hlimF : Tendsto (fun N ↦ ∑ t ∈ Finset.range N, mahlerTerm (d t) t) atTop (𝓝 F) :=
    (PadicInt.hasSum_mahler F).tendsto_sum_nat
  have hlim_prod : Tendsto
      (fun N ↦ Δ_[1]^[m] (((p : ℤ_[p]) ^ s • (mahler s : C(ℤ_[p], ℤ_[p]))) *
        ∑ t ∈ Finset.range N, (mahlerTerm (d t) t : C(ℤ_[p], ℤ_[p]))) 0)
      atTop
      (𝓝 (Δ_[1]^[m] (((p : ℤ_[p]) ^ s • (mahler s : C(ℤ_[p], ℤ_[p]))) * F) 0)) := by
    have hcont_eval := continuous_fwdDiff_iter_eval_zero p m
    exact hcont_eval.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlimF)
  set bound := (p : ℝ) ^ (- ((m : ℤ) - (n / p : ℤ) + (shiftedCarryCount p m n : ℤ)))
  have hbound_nonneg : 0 ≤ bound := zpow_nonneg (by positivity) _
  refine le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim_prod)
    (Eventually.of_forall fun N ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Finset.mul_sum, ContinuousMap.coe_sum, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound_nonneg fun t _ ↦ ?_
  have hmt : mahlerTerm (d t) t = d t • (mahler t : C(ℤ_[p], ℤ_[p])) := by
    apply ContinuousMap.ext; intro x
    simp only [mahlerTerm_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hmt]
  have hsingle :
      ((p : ℤ_[p]) ^ s • (mahler s : C(ℤ_[p], ℤ_[p]))) * (d t • (mahler t : C(ℤ_[p], ℤ_[p]))) =
        ∑ j ∈ Finset.Icc (max s t) (s + t),
          ((p : ℤ_[p]) ^ s * d t * (trinomialCoeff j s t : ℤ_[p])) •
            (mahler j : C(ℤ_[p], ℤ_[p])) := by
    apply ContinuousMap.ext; intro x
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.coe_sum, Finset.sum_apply]
    have hm_prod := congrFun (congrArg DFunLike.coe (mahler_mul_eq_sum p s t)) x
    simp only [ContinuousMap.mul_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      nsmul_eq_mul] at hm_prod
    have hnc : ∀ c : ℕ, (c : C(ℤ_[p], ℤ_[p])) x = (c : ℤ_[p]) := fun _ ↦ rfl
    simp_rw [hnc] at hm_prod
    calc
      (p : ℤ_[p]) ^ s * mahler s x * (d t * mahler t x)
        = (p : ℤ_[p]) ^ s * d t * (mahler s x * mahler t x) := by ring
      _ = (p : ℤ_[p]) ^ s * d t *
            ∑ j ∈ Finset.Icc (max s t) (s + t), (trinomialCoeff j s t : ℤ_[p]) * mahler j x := by
          rw [hm_prod]
      _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsingle, ContinuousMap.coe_sum, fwdDiff_iter_finsetSum, Finset.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hbound_nonneg fun j hj ↦ ?_
  have hsm_j :
      Δ_[1]^[m] (((p : ℤ_[p]) ^ s * d t * (trinomialCoeff j s t : ℤ_[p])) •
        (mahler j : C(ℤ_[p], ℤ_[p]))) 0 =
        ((p : ℤ_[p]) ^ s * d t * (trinomialCoeff j s t : ℤ_[p])) *
          Δ_[1]^[m] (mahler j : C(ℤ_[p], ℤ_[p])) 0 := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_eq_mul, zsmul_eq_mul]; ring
  rw [hsm_j, fwdDiff_iter_mahler_zero]
  split_ifs with hmj
  · subst hmj
    rw [Finset.mem_Icc] at hj
    rw [mul_one, norm_mul, norm_mul, norm_pow, PadicInt.norm_p]
    have htri_pos : 0 < trinomialCoeff m s t := by
      rw [trinomialCoeff_eq]
      exact Nat.mul_pos (Nat.choose_pos (le_of_max_le_left hj.1)) (Nat.choose_pos (by omega))
    have htri_norm : ‖(trinomialCoeff m s t : ℤ_[p])‖ =
        (p : ℝ) ^ (- ((trinomialCoeff m s t).factorization p : ℤ)) := by
      have hne_zp : ((trinomialCoeff m s t : ℕ) : ℚ_[p]) ≠ 0 :=
        Nat.cast_ne_zero.mpr htri_pos.ne'
      rw [← PadicInt.norm_coe, PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation hne_zp,
        Padic.valuation_natCast, ← Nat.factorization_def _ hp]
    have hpow_s : ((p : ℝ)⁻¹) ^ s = (p : ℝ) ^ (- (s : ℤ)) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [htri_norm, hpow_s]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hfine := fine_halo_valuation_ineq (n := n) hp hj.1 hj.2
    calc
      (p : ℝ) ^ (-(s : ℤ)) * ‖d t‖ * (p : ℝ) ^ (- ((trinomialCoeff m s t).factorization p : ℤ))
        ≤ (p : ℝ) ^ (-(s : ℤ)) *
            (p : ℝ) ^ (- max ((t : ℤ) + ((t !).factorization p : ℤ) -
              ((n !).factorization p : ℤ)) 0) *
            (p : ℝ) ^ (- ((trinomialCoeff m s t).factorization p : ℤ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hd_bound t) (zpow_nonneg hp_pos.le _))
            (zpow_nonneg hp_pos.le _)
      _ = (p : ℝ) ^ (- ((s : ℤ) +
            max ((t : ℤ) + ((t !).factorization p : ℤ) - ((n !).factorization p : ℤ)) 0 +
            ((trinomialCoeff m s t).factorization p : ℤ))) := by
          rw [← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne']
          congr 1; ring
      _ ≤ bound := by
          dsimp [bound]
          refine zpow_le_zpow_right₀ hp1 ?_
          linarith
  · rw [mul_zero, norm_zero]; exact hbound_nonneg

/-! ### 5. Tuple digit-exceedance invariants, determinant halo bounds, and prefix stability -/

/-- Number of indices `i : Fin n` whose `j`-th base-`p` digit `(degs i / p^j) % p` is `≤ α`. -/
def tupleDigitCountLe (p : ℕ) {n : ℕ} (degs : Fin n → ℕ) (α j : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (degs i / p ^ j) % p ≤ α).card

theorem tupleDigitCountLe_eq (p : ℕ) {n : ℕ} (degs : Fin n → ℕ) (α j : ℕ) :
    tupleDigitCountLe p degs α j =
      (Finset.univ.filter fun i : Fin n ↦ (degs i / p ^ j) % p ≤ α).card := by
  rfl

/-- Zero-digit tuple shifted exceedance `D(d_λ, d_η) = ∑'_{j ≥ 0} (D_{≤ 0}(d_λ, j) -
D_{≤ 0}(d_η, j + 1))`. -/
noncomputable def tupleShiftedExceedZero (p : ℕ) {n : ℕ} (lamDegs etaDegs : Fin n → ℕ) : ℕ :=
  ∑' j : ℕ, (tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs 0 (j + 1))

/-- Full tuple shifted exceedance `𝔻(d_λ, d_η) = ∑'_{j ≥ 0} sup_{α < p - 1} (D_{≤ α}(d_λ, j) -
D_{≤ α}(d_η, j + 1))`. -/
noncomputable def tupleShiftedExceedMax (p : ℕ) {n : ℕ} (lamDegs etaDegs : Fin n → ℕ) : ℕ :=
  ∑' j : ℕ, (Finset.range (p - 1)).sup
    (fun α ↦ tupleDigitCountLe p lamDegs α j - tupleDigitCountLe p etaDegs α (j + 1))

private lemma tupleDigitCountLe_eq_card_of_gt {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (degs : Fin n → ℕ)
    (α : ℕ) {j : ℕ} (hj : ∀ i : Fin n, degs i < j) :
    tupleDigitCountLe p degs α j = n := by
  unfold tupleDigitCountLe
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ (degs i / p ^ j) % p ≤ α) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [Nat.div_eq_of_lt (lt_pow_of_two_le hp (degs i) (hj i)), Nat.zero_mod]
    exact Nat.zero_le α
  rw [hfilter, Finset.card_fin]

theorem tupleShiftedExceedZero_eq_sum {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (lamDegs etaDegs : Fin n → ℕ)
    {B : ℕ} (hB : ∀ i : Fin n, lamDegs i < B ∧ etaDegs i < B) :
    tupleShiftedExceedZero p lamDegs etaDegs =
      ∑ j ∈ Finset.range B,
        (tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs 0 (j + 1)) := by
  unfold tupleShiftedExceedZero
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  rw [tupleDigitCountLe_eq_card_of_gt hp lamDegs 0 (fun i ↦ (hB i).1.trans_le hj),
    tupleDigitCountLe_eq_card_of_gt hp etaDegs 0 (fun i ↦ (hB i).2.trans_le (by omega)),
    Nat.sub_self]

theorem tupleShiftedExceedMax_eq_sum {p : ℕ} (hp : 2 ≤ p) {n : ℕ} (lamDegs etaDegs : Fin n → ℕ)
    {B : ℕ} (hB : ∀ i : Fin n, lamDegs i < B ∧ etaDegs i < B) :
    tupleShiftedExceedMax p lamDegs etaDegs =
      ∑ j ∈ Finset.range B, (Finset.range (p - 1)).sup
        (fun α ↦ tupleDigitCountLe p lamDegs α j - tupleDigitCountLe p etaDegs α (j + 1)) := by
  unfold tupleShiftedExceedMax
  refine tsum_eq_sum fun j hj ↦ ?_
  rw [Finset.mem_range, not_lt] at hj
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun α _ ↦ ?_)
  rw [tupleDigitCountLe_eq_card_of_gt hp lamDegs α (fun i ↦ (hB i).1.trans_le hj),
    tupleDigitCountLe_eq_card_of_gt hp etaDegs α (fun i ↦ (hB i).2.trans_le (by omega)),
    Nat.sub_self]

/-- Single-entry step comparison `D(d_λ, d_η) ≤ D(d_λ, d_η') + v_p(⌊d_η'(i₀)/p⌋!) -
v_p(⌊d_η(i₀)/p⌋!)` when `0 ≤ ⌊d_η'(i₀)/p⌋ - ⌊d_η(i₀)/p⌋ ≤ 1`. -/
theorem tupleShiftedExceedZero_step_ge {p : ℕ} (hp : p.Prime) {n : ℕ}
    (lamDegs etaDegs etaDegs' : Fin n → ℕ) (i₀ : Fin n)
    (hother : ∀ i : Fin n, i ≠ i₀ → etaDegs' i = etaDegs i)
    (hle : etaDegs i₀ / p ≤ etaDegs' i₀ / p)
    (hstep : etaDegs' i₀ / p ≤ etaDegs i₀ / p + 1) :
    tupleShiftedExceedZero p lamDegs etaDegs ≤
      tupleShiftedExceedZero p lamDegs etaDegs' +
        (((etaDegs' i₀ / p)!).factorization p - ((etaDegs i₀ / p)!).factorization p) := by
  set B := Finset.univ.sup lamDegs + Finset.univ.sup etaDegs + Finset.univ.sup etaDegs' + 2
  have hB1 : ∀ i : Fin n, lamDegs i < B ∧ etaDegs i < B := fun i ↦ by
    have h1 := Finset.le_sup (f := lamDegs) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := etaDegs) (Finset.mem_univ i)
    dsimp [B]; omega
  have hB2 : ∀ i : Fin n, lamDegs i < B ∧ etaDegs' i < B := fun i ↦ by
    have h1 := Finset.le_sup (f := lamDegs) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := etaDegs') (Finset.mem_univ i)
    dsimp [B]; omega
  rw [tupleShiftedExceedZero_eq_sum hp.two_le lamDegs etaDegs hB1,
    tupleShiftedExceedZero_eq_sum hp.two_le lamDegs etaDegs' hB2]
  set q₀ := etaDegs i₀ / p
  set q₁ := etaDegs' i₀ / p
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hsame : ∀ j, tupleDigitCountLe p etaDegs' 0 (j + 1) =
        tupleDigitCountLe p etaDegs 0 (j + 1) := by
      intro j
      unfold tupleDigitCountLe
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i = i₀
      · subst hi
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        change (q₁ / p ^ j) % p ≤ 0 ↔ (q₀ / p ^ j) % p ≤ 0
        rw [heq]
      · rw [hother i hi]
    simp_rw [hsame, heq, Nat.sub_self, add_zero]
    exact le_rfl
  · have hq₁ : q₁ = q₀ + 1 := by omega
    obtain ⟨s, u, hsu, hu1, hup⟩ := exists_max_pow_dvd_aux hp.two_le (q₀ + 1) (Nat.succ_pos q₀)
    have hfac_diff : (q₁ !).factorization p - (q₀ !).factorization p = s := by
      rw [hq₁, Nat.factorial_succ, hsu,
        Nat.factorization_mul (mul_ne_zero (pow_ne_zero s hp.ne_zero) (by omega))
          (Nat.factorial_ne_zero q₀),
        Nat.factorization_mul (pow_ne_zero s hp.ne_zero) (by omega),
        Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ hup (Nat.mod_eq_zero_of_dvd hd)),
        add_zero, add_tsub_cancel_right]
    rw [hfac_diff]
    have hs_lt_B : s ≤ B := by
      -- Since `p ^ s ≤ q₀ + 1 ≤ etaDegs' i₀ < B`:
      have hps_le : s < p ^ s := by
        calc
          s < 2 ^ s := Nat.lt_two_pow_self
          _ ≤ p ^ s := Nat.pow_le_pow_left hp.two_le s
      have hps_q : p ^ s ≤ q₀ + 1 := by rw [hsu]; exact Nat.le_mul_of_pos_right _ hu1
      have hq_lt : q₁ < B := (Nat.div_le_self _ p).trans_lt (hB2 i₀).2
      omega
    -- Compare term by term across `j < s`, `j = s`, and `j > s`:
    have hterm_cmp : ∀ j < B,
        tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs 0 (j + 1) ≤
          (tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs' 0 (j + 1)) +
            if j < s then 1 else 0 := by
      intro j _
      -- Compare `tupleDigitCountLe` for `etaDegs'` and `etaDegs` at `j + 1`:
      have hcard_diff :
          tupleDigitCountLe p etaDegs' 0 (j + 1) ≤
            tupleDigitCountLe p etaDegs 0 (j + 1) + if j < s then 1 else 0 := by
        unfold tupleDigitCountLe
        set F0 := Finset.univ.filter fun i : Fin n ↦ (etaDegs i / p ^ (j + 1)) % p ≤ 0
        set F1 := Finset.univ.filter fun i : Fin n ↦ (etaDegs' i / p ^ (j + 1)) % p ≤ 0
        rcases lt_trichotomy j s with hjs | rfl | hsj
        · simp only [hjs, ↓reduceIte]
          have hsub : F1 ⊆ insert i₀ F0 := by
            intro i hi
            by_cases hii : i = i₀
            · subst hii; exact Finset.mem_insert_self i F0
            · apply Finset.mem_insert_of_mem
              rw [Finset.mem_filter] at hi ⊢
              rw [← hother i hii]
              exact hi
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le i₀ F0)
        · simp only [lt_irrefl j, ↓reduceIte, add_zero]
          have hsub : F1 ⊆ F0 := by
            intro i hi
            rw [Finset.mem_filter] at hi ⊢
            by_cases hii : i = i₀
            · exfalso
              subst hii
              have hdiv_u : etaDegs' i / p ^ (j + 1) = u := by
                rw [pow_succ', ← Nat.div_div_eq_div_mul]
                change q₁ / p ^ j = u
                rw [hq₁, hsu, Nat.mul_div_cancel_left u (pow_pos hp.pos j)]
              rw [hdiv_u] at hi
              exact hup (by omega)
            · rwa [← hother i hii]
          exact Finset.card_le_card hsub
        · have hnot_lt : ¬ j < s := by omega
          simp only [hnot_lt, ↓reduceIte, add_zero]
          have heq_F : F1 = F0 := by
            ext i
            simp only [F1, F0, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hii : i = i₀
            · subst hii
              rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
              change (q₁ / p ^ j) % p ≤ 0 ↔ (q₀ / p ^ j) % p ≤ 0
              set d := j - s
              have hj_split : j = s + d := by omega
              have hdiv1 : q₁ / p ^ j = u / p ^ d := by
                have hpj : p ^ j = p ^ s * p ^ d := by rw [hj_split, pow_add]
                rw [hq₁, hsu, hpj, Nat.mul_div_mul_left _ _ (pow_pos hp.pos s)]
              have hu_not_dvd : ¬ (p ^ d ∣ u) := fun hd ↦
                hup (Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self p (by omega)) hd))
              have hu_rem_pos : 1 ≤ u % p ^ d :=
                Nat.pos_of_ne_zero fun h0 ↦ hu_not_dvd (Nat.dvd_of_mod_eq_zero h0)
              have hps_pos : 1 ≤ p ^ s := Nat.one_le_pow s p hp.pos
              have hq0_eq : q₀ = p ^ j * (u / p ^ d) +
                  (p ^ s * (u % p ^ d - 1) + (p ^ s - 1)) := by
                have hu_div := (Nat.div_add_mod u (p ^ d)).symm
                have h1 : p ^ s * u = p ^ j * (u / p ^ d) + p ^ s * (u % p ^ d) := by
                  calc
                    p ^ s * u = p ^ s * (p ^ d * (u / p ^ d) + u % p ^ d) := by rw [← hu_div]
                    _ = (p ^ s * p ^ d) * (u / p ^ d) + p ^ s * (u % p ^ d) := by ring
                    _ = p ^ j * (u / p ^ d) + p ^ s * (u % p ^ d) := by rw [hj_split, pow_add]
                zify [hu_rem_pos, hps_pos] at h1 hsu ⊢
                linarith
              have htail_lt : p ^ s * (u % p ^ d - 1) + (p ^ s - 1) < p ^ j := by
                have hmod_lt := Nat.mod_lt u (pow_pos hp.pos d)
                have hle_rem : u % p ^ d - 1 + 1 ≤ p ^ d := by omega
                calc
                  p ^ s * (u % p ^ d - 1) + (p ^ s - 1)
                    < p ^ s * (u % p ^ d - 1 + 1) := by zify [hps_pos]; linarith
                  _ ≤ p ^ s * p ^ d := Nat.mul_le_mul_left (p ^ s) hle_rem
                  _ = p ^ j := by rw [hj_split, pow_add]
              have hdiv0 : q₀ / p ^ j = u / p ^ (j - s) := by
                rw [hq0_eq, Nat.mul_add_div (pow_pos hp.pos j), Nat.div_eq_of_lt htail_lt, add_zero]
              rw [hdiv1, hdiv0]
            · rw [hother i hii]
          rw [heq_F]
      omega
    calc
      ∑ j ∈ Finset.range B,
          (tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs 0 (j + 1))
        ≤ ∑ j ∈ Finset.range B,
            ((tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs' 0 (j + 1)) +
              if j < s then 1 else 0) :=
          Finset.sum_le_sum fun j hj ↦ hterm_cmp j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range B,
            (tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs' 0 (j + 1))) +
          ∑ j ∈ Finset.range B, if j < s then 1 else 0 := Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range B,
            (tupleDigitCountLe p lamDegs 0 j - tupleDigitCountLe p etaDegs' 0 (j + 1))) + s := by
          congr 1
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range B).filter (· < s) = Finset.range s := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hfilt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- Combinatorial lower bound `D(d_λ, d_η) ≤ 𝔻(d_λ, d_η) ≤ ∑_i D(d_λ(σ(i)), d_η(i))` for every
permutation `σ : Equiv.Perm (Fin n)`. -/
theorem sum_shiftedCarryCount_perm_ge {p : ℕ} (hp : 2 ≤ p) {n : ℕ}
    (lamDegs etaDegs : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    tupleShiftedExceedZero p lamDegs etaDegs ≤ tupleShiftedExceedMax p lamDegs etaDegs ∧
      tupleShiftedExceedMax p lamDegs etaDegs ≤
        ∑ i : Fin n, shiftedCarryCount p (lamDegs (σ i)) (etaDegs i) := by
  set B := Finset.univ.sup lamDegs + Finset.univ.sup etaDegs + 2
  have hB : ∀ i : Fin n, lamDegs i < B ∧ etaDegs i < B := fun i ↦ by
    have h1 := Finset.le_sup (f := lamDegs) (Finset.mem_univ i)
    have h2 := Finset.le_sup (f := etaDegs) (Finset.mem_univ i)
    dsimp [B]; omega
  rw [tupleShiftedExceedZero_eq_sum hp lamDegs etaDegs hB,
    tupleShiftedExceedMax_eq_sum hp lamDegs etaDegs hB]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, ?_⟩
  · have h0_mem : 0 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
    exact Finset.le_sup (f := fun α ↦
      tupleDigitCountLe p lamDegs α j - tupleDigitCountLe p etaDegs α (j + 1)) h0_mem
  · -- Rewrite each `shiftedCarryCount` with uniform cutoff `B`:
    have hrew_D : ∀ i : Fin n,
        shiftedCarryCount p (lamDegs (σ i)) (etaDegs i) =
          ∑ j ∈ Finset.range B,
            if (lamDegs (σ i) / p ^ j) % p < (etaDegs i / p ^ (j + 1)) % p then 1 else 0 := by
      intro i
      rw [shiftedCarryCount_eq]
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj, hlt⟩
        have := (hB i).2
        exact ⟨by omega, hlt⟩
      · rintro ⟨_, hlt⟩
        refine ⟨?_, hlt⟩
        by_contra hge
        have hlt_pow : etaDegs i < p ^ (j + 1) :=
          lt_pow_of_two_le hp (etaDegs i) (by omega)
        rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod] at hlt
        omega
    simp_rw [hrew_D]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_boole]
    refine Finset.sup_le fun α _ ↦ ?_
    set Sα := Finset.univ.filter fun i : Fin n ↦ (lamDegs (σ i) / p ^ j) % p ≤ α
    set Tα := Finset.univ.filter fun i : Fin n ↦ (etaDegs i / p ^ (j + 1)) % p ≤ α
    set E := Finset.univ.filter fun i : Fin n ↦
      (lamDegs (σ i) / p ^ j) % p < (etaDegs i / p ^ (j + 1)) % p
    have hSα_card : Sα.card = tupleDigitCountLe p lamDegs α j := by
      unfold tupleDigitCountLe
      refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ σ.injective h)
        (fun k hk ↦ ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hk ⊢; simpa using hk.2
    have hTα_card : Tα.card = tupleDigitCountLe p etaDegs α (j + 1) := rfl
    have hsdiff_sub : Sα \ Tα ⊆ E := by
      intro i hi
      rw [Finset.mem_sdiff] at hi
      rcases hi with ⟨hiS, hiT⟩
      rw [Finset.mem_filter] at hiS hiT
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      have h1 : (lamDegs (σ i) / p ^ j) % p ≤ α := hiS.2
      have h2 : ¬ ((etaDegs i / p ^ (j + 1)) % p ≤ α) := fun h ↦ hiT ⟨Finset.mem_univ i, h⟩
      omega
    have hcard_le : Sα.card - Tα.card ≤ (Sα \ Tα).card := Finset.le_card_sdiff Tα Sα
    rw [← hSα_card, ← hTα_card]
    exact hcard_le.trans (Finset.card_le_card hsdiff_sub)

/-- Refined determinant halo norm bound (`C:halo estimate on det` & `C:refined halo estimate`):
for any `n × n` matrix `M` over an ultrametric normed commutative ring `R` satisfying
`‖M i j‖ ≤ p ^ (-(d_λ(i) - ⌊d_η(j)/p⌋ + D(d_λ(i), d_η(j))))`, `‖M.det‖` is bounded by
`p ^ (-(𝔻(d_λ, d_η) + ∑_i (d_λ(i) - ⌊d_η(i)/p⌋)))`. -/
theorem norm_det_submatrix_le_refinedHalo {p : ℕ} [Fact p.Prime] {R : Type*}
    [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {n : ℕ}
    (lamDegs etaDegs : Fin n → ℕ) (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n,
      ‖M i j‖ ≤
        (p : ℝ) ^ (- ((lamDegs i : ℤ) - (etaDegs j / p : ℤ) +
          (shiftedCarryCount p (lamDegs i) (etaDegs j) : ℤ)))) :
    ‖M.det‖ ≤
      (p : ℝ) ^ (- ((tupleShiftedExceedMax p lamDegs etaDegs : ℤ) +
        ∑ i : Fin n, ((lamDegs i : ℤ) - (etaDegs i / p : ℤ)))) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  set target := (p : ℝ) ^ (- ((tupleShiftedExceedMax p lamDegs etaDegs : ℤ) +
      ∑ i : Fin n, ((lamDegs i : ℤ) - (etaDegs i / p : ℤ))))
  have htarget_nonneg : 0 ≤ target := zpow_nonneg (by positivity) _
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg htarget_nonneg fun σ _ ↦ ?_
  have hsign : ‖Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i‖ = ‖∏ i : Fin n, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hsign]
  -- Bound product norm by product of zpow bounds:
  have hprod_le_S : ∀ S : Finset (Fin n),
      ‖∏ i ∈ S, M (σ i) i‖ ≤
        ∏ i ∈ S,
          (p : ℝ) ^ (- ((lamDegs (σ i) : ℤ) - (etaDegs i / p : ℤ) +
            (shiftedCarryCount p (lamDegs (σ i)) (etaDegs i) : ℤ))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S haS ihS =>
      rw [Finset.prod_insert haS, Finset.prod_insert haS]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hM (σ a) a) ihS (norm_nonneg _) (zpow_nonneg (by positivity) _))
  have hprod_le : ‖∏ i : Fin n, M (σ i) i‖ ≤
      ∏ i : Fin n,
        (p : ℝ) ^ (- ((lamDegs (σ i) : ℤ) - (etaDegs i / p : ℤ) +
          (shiftedCarryCount p (lamDegs (σ i)) (etaDegs i) : ℤ))) :=
    hprod_le_S Finset.univ
  have hprod_zpow : ∀ (S : Finset (Fin n)) (e : Fin n → ℤ),
      (∏ i ∈ S, (p : ℝ) ^ e i) = (p : ℝ) ^ (∑ i ∈ S, e i) := by
    intro S e
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S haS ihS =>
      rw [Finset.prod_insert haS, Finset.sum_insert haS, ihS, zpow_add₀ (by positivity)]
  rw [hprod_zpow] at hprod_le
  refine hprod_le.trans ?_
  dsimp [target]
  refine zpow_le_zpow_right₀ hp1 ?_
  have hperm_lam : ∑ i : Fin n, (lamDegs (σ i) : ℤ) = ∑ i : Fin n, (lamDegs i : ℤ) :=
    Equiv.sum_comp σ (fun i ↦ (lamDegs i : ℤ))
  have hperm_D := (sum_shiftedCarryCount_perm_ge hp.two_le lamDegs etaDegs σ).2
  have hsum_split :
      (∑ i : Fin n, - ((lamDegs (σ i) : ℤ) - (etaDegs i / p : ℤ) +
          (shiftedCarryCount p (lamDegs (σ i)) (etaDegs i) : ℤ))) =
        - ((∑ i : Fin n, (lamDegs (σ i) : ℤ) - ∑ i : Fin n, (etaDegs i / p : ℤ)) +
            ∑ i : Fin n, (shiftedCarryCount p (lamDegs (σ i)) (etaDegs i) : ℤ)) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsum_split, hperm_lam, ← Finset.sum_sub_distrib]
  zify at hperm_D
  linarith

/-- Prefix digit-threshold count `# {m ≤ D | P m ∧ (m / p^j) % p ≤ α}` for a predicate `P` on `ℕ`.
-/
def residuePrefixDigitCountLe (p : ℕ) (P : ℕ → Prop) [DecidablePred P] (D α j : ℕ) : ℕ :=
  ((Finset.range (D + 1)).filter fun m ↦ P m ∧ (m / p ^ j) % p ≤ α).card

theorem residuePrefixDigitCountLe_eq (p : ℕ) (P : ℕ → Prop) [DecidablePred P] (D α j : ℕ) :
    residuePrefixDigitCountLe p P D α j =
      ((Finset.range (D + 1)).filter fun m ↦ P m ∧ (m / p ^ j) % p ≤ α).card := by
  rfl

private lemma mod_sub_one_pow_one {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    p ^ k ≡ 1 [MOD (p - 1)] := by
  have hp1 : p ≡ 1 [MOD (p - 1)] := by
    change p % (p - 1) = 1 % (p - 1)
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
    have h1 : r + 2 - 1 = r + 1 := by omega
    have h2 : r + 2 = 1 + 1 * (r + 1) := by omega
    rw [h1, h2, Nat.add_mul_mod_self_right]
  simpa using hp1.pow k

private lemma decomp_two_digits {p : ℕ} (hp : 2 ≤ p) (m j : ℕ) :
    m = m % p ^ j + ((m / p ^ j) % p) * p ^ j +
      ((m / p ^ (j + 1)) % p) * p ^ (j + 1) + (m / p ^ (j + 2)) * p ^ (j + 2) := by
  have hp_pos : 0 < p := by omega
  have h1 := (Nat.div_add_mod m (p ^ j)).symm
  have h2 := (Nat.div_add_mod (m / p ^ j) p).symm
  have h3 := (Nat.div_add_mod (m / p ^ (j + 1)) p).symm
  have hdiv1 : (m / p ^ j) / p = m / p ^ (j + 1) := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hdiv2 : (m / p ^ (j + 1)) / p = m / p ^ (j + 2) := by
    rw [pow_succ p (j + 1), Nat.div_div_eq_div_mul]
  rw [hdiv1] at h2
  rw [hdiv2] at h3
  calc
    m = p ^ j * (m / p ^ j) + m % p ^ j := h1
    _ = p ^ j * (p * (m / p ^ (j + 1)) + (m / p ^ j) % p) + m % p ^ j := by rw [← h2]
    _ = p ^ j * (p * (p * (m / p ^ (j + 2)) + (m / p ^ (j + 1)) % p) + (m / p ^ j) % p) +
          m % p ^ j := by rw [← h3]
    _ = m % p ^ j + ((m / p ^ j) % p) * p ^ j +
          ((m / p ^ (j + 1)) % p) * p ^ (j + 1) + (m / p ^ (j + 2)) * p ^ (j + 2) := by
          rw [pow_succ, pow_succ]
          ring

private def swap_adj_digits (p m j : ℕ) : ℕ :=
  m % p ^ j + ((m / p ^ (j + 1)) % p) * p ^ j +
    ((m / p ^ j) % p) * p ^ (j + 1) + (m / p ^ (j + 2)) * p ^ (j + 2)

private lemma swap_adj_digits_digits {p : ℕ} (hp : 2 ≤ p) (m j : ℕ) :
    swap_adj_digits p m j % p ^ j = m % p ^ j ∧
      (swap_adj_digits p m j / p ^ j) % p = (m / p ^ (j + 1)) % p ∧
      (swap_adj_digits p m j / p ^ (j + 1)) % p = (m / p ^ j) % p ∧
      swap_adj_digits p m j / p ^ (j + 2) = m / p ^ (j + 2) ∧
      swap_adj_digits p (swap_adj_digits p m j) j = m ∧
      swap_adj_digits p m j ≡ m [MOD (p - 1)] := by
  have hp_pos : 0 < p := by omega
  set r_low := m % p ^ j
  set d0 := (m / p ^ j) % p
  set d1 := (m / p ^ (j + 1)) % p
  set q_high := m / p ^ (j + 2)
  have hr_lt : r_low < p ^ j := Nat.mod_lt m (pow_pos hp_pos j)
  have hd0_lt : d0 < p := Nat.mod_lt _ hp_pos
  have hd1_lt : d1 < p := Nat.mod_lt _ hp_pos
  set s := swap_adj_digits p m j
  have hs_def : s = r_low + (d1 + d0 * p + q_high * p ^ 2) * p ^ j := by
    dsimp [s, swap_adj_digits, r_low, d0, d1, q_high]
    rw [pow_succ, pow_succ]
    ring
  have h1 : s % p ^ j = r_low := by
    rw [hs_def, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  have hs_div_j : s / p ^ j = d1 + (d0 + q_high * p) * p := by
    have hrew : s = p ^ j * (d1 + (d0 + q_high * p) * p) + r_low := by
      rw [hs_def]; ring
    rw [hrew, Nat.mul_add_div (pow_pos hp_pos j), Nat.div_eq_of_lt hr_lt, add_zero]
  have h2 : (s / p ^ j) % p = d1 := by
    rw [hs_div_j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd1_lt]
  have hs_div_j1 : s / p ^ (j + 1) = d0 + q_high * p := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul, hs_div_j, add_comm, mul_comm _ p,
      Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hd1_lt, add_zero]
  have h3 : (s / p ^ (j + 1)) % p = d0 := by
    rw [hs_div_j1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd0_lt]
  have h4 : s / p ^ (j + 2) = q_high := by
    rw [pow_succ p (j + 1), ← Nat.div_div_eq_div_mul, hs_div_j1,
      add_comm, mul_comm _ p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hd0_lt, add_zero]
  have h5 : swap_adj_digits p s j = m := by
    dsimp [swap_adj_digits]
    rw [h1, h3, h2, h4]
    exact (decomp_two_digits hp m j).symm
  have h6 : s ≡ m [MOD (p - 1)] := by
    have hm_eq := decomp_two_digits hp m j
    have hs_eq : s = r_low + d1 * p ^ j + d0 * p ^ (j + 1) + q_high * p ^ (j + 2) := rfl
    rw [hs_eq, hm_eq]
    have hpj := mod_sub_one_pow_one hp j
    have hpj1 := mod_sub_one_pow_one hp (j + 1)
    have hmid : d1 * p ^ j + d0 * p ^ (j + 1) ≡ d0 * p ^ j + d1 * p ^ (j + 1) [MOD (p - 1)] := by
      calc
        d1 * p ^ j + d0 * p ^ (j + 1)
          ≡ d1 * 1 + d0 * 1 [MOD (p - 1)] :=
            ((Nat.ModEq.refl d1).mul hpj).add ((Nat.ModEq.refl d0).mul hpj1)
        _ = d0 * 1 + d1 * 1 := by ring
        _ ≡ d0 * p ^ j + d1 * p ^ (j + 1) [MOD (p - 1)] :=
            (((Nat.ModEq.refl d0).mul hpj).add ((Nat.ModEq.refl d1).mul hpj1)).symm
    have hleft : r_low + d1 * p ^ j + d0 * p ^ (j + 1) ≡
        r_low + d0 * p ^ j + d1 * p ^ (j + 1) [MOD (p - 1)] := by
      rw [add_assoc, add_assoc]
      exact (Nat.ModEq.refl r_low).add hmid
    exact hleft.add (Nat.ModEq.refl _)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Monotonicity `Ω_{≤ 0}(D, j) ≤ Ω_{≤ 0}(D, j + 1)` (`L:D independent of j(1)`). -/
theorem residuePrefixDigitZeroCount_le_succ {p : ℕ} (hp : 2 ≤ p) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≡ y [MOD (p - 1)] → (P x ↔ P y)) (D j : ℕ) :
    residuePrefixDigitCountLe p P D 0 j ≤ residuePrefixDigitCountLe p P D 0 (j + 1) := by
  unfold residuePrefixDigitCountLe
  refine Finset.card_le_card_of_injOn (fun m ↦ swap_adj_digits p m j) (fun m hm ↦ ?_)
    (fun m₁ _ m₂ _ heq ↦ ?_)
  · dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨_, _, h3, _, _, h6⟩ := swap_adj_digits_digits hp m j
    have hd0 : (m / p ^ j) % p = 0 := by omega
    have hs_le_m : swap_adj_digits p m j ≤ m := by
      conv_rhs => rw [decomp_two_digits hp m j]
      dsimp [swap_adj_digits]
      rw [hd0, zero_mul, add_zero]
      have hpow_le : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_le : ((m / p ^ (j + 1)) % p) * p ^ j ≤
          ((m / p ^ (j + 1)) % p) * p ^ (j + 1) := Nat.mul_le_mul_left _ hpow_le
      omega
    exact ⟨by omega, (hP _ _ h6).mpr hm.2.1, by rw [h3, hd0]⟩
  · dsimp only at heq
    have h1 := (swap_adj_digits_digits hp m₁ j).2.2.2.2.1
    have h2 := (swap_adj_digits_digits hp m₂ j).2.2.2.2.1
    rw [← h1, ← h2, heq]

/-- Equality criterion `Ω_{≤ 0}(D, j) = Ω_{≤ 0}(D, j + 1)` (`L:D independent of j(2)`) when
`((D / p^j) % p ≠ 0 ∧ (D / p^(j+1)) % p = p - 1) ∨ ((D / p^j) % p = 0 ∧ (D / p^(j+1)) % p = 0)`. -/
theorem residuePrefixDigitZeroCount_eq_succ {p : ℕ} (hp : 2 ≤ p) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≡ y [MOD (p - 1)] → (P x ↔ P y)) (D j : ℕ)
    (hcond : ((D / p ^ j) % p ≠ 0 ∧ (D / p ^ (j + 1)) % p = p - 1) ∨
      ((D / p ^ j) % p = 0 ∧ (D / p ^ (j + 1)) % p = 0)) :
    residuePrefixDigitCountLe p P D 0 j = residuePrefixDigitCountLe p P D 0 (j + 1) := by
  apply le_antisymm (residuePrefixDigitZeroCount_le_succ hp P hP D j)
  unfold residuePrefixDigitCountLe
  refine Finset.card_le_card_of_injOn (fun m ↦ swap_adj_digits p m j) (fun m hm ↦ ?_)
    (fun m₁ _ m₂ _ heq ↦ ?_)
  · dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    obtain ⟨_, h2, _, _, _, h6⟩ := swap_adj_digits_digits hp m j
    have hm1_zero : (m / p ^ (j + 1)) % p = 0 := by omega
    refine ⟨?_, (hP _ _ h6).mpr hm.2.1, by rw [h2, hm1_zero]⟩
    have hm_le : m ≤ D := by omega
    have hD_eq := decomp_two_digits hp D j
    have hm_eq := decomp_two_digits hp m j
    rw [hm1_zero, zero_mul, add_zero] at hm_eq
    have hhigh_le : m / p ^ (j + 2) ≤ D / p ^ (j + 2) := Nat.div_le_div_right hm_le
    rcases lt_or_eq_of_le hhigh_le with hlt_high | heq_high
    · have hp_pos : 0 < p := by omega
      have hr_lt : m % p ^ j < p ^ j := Nat.mod_lt m (pow_pos hp_pos j)
      have hd0_lt : (m / p ^ j) % p < p := Nat.mod_lt (m / p ^ j) hp_pos
      have hpj_le : p ^ j ≤ p ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul_le : ((m / p ^ j) % p + 1) * p ^ (j + 1) ≤ p ^ (j + 2) := by
        rw [pow_succ' p (j + 1)]
        exact Nat.mul_le_mul_right _ hd0_lt
      have hlow_lt : m % p ^ j + ((m / p ^ j) % p) * p ^ (j + 1) < p ^ (j + 2) := by
        calc
          m % p ^ j + ((m / p ^ j) % p) * p ^ (j + 1)
            < p ^ j + ((m / p ^ j) % p) * p ^ (j + 1) := Nat.add_lt_add_right hr_lt _
          _ ≤ p ^ (j + 1) + ((m / p ^ j) % p) * p ^ (j + 1) := Nat.add_le_add_right hpj_le _
          _ = ((m / p ^ j) % p + 1) * p ^ (j + 1) := by ring
          _ ≤ p ^ (j + 2) := hmul_le
      have hswap_eq : swap_adj_digits p m j =
          m % p ^ j + ((m / p ^ j) % p) * p ^ (j + 1) + (m / p ^ (j + 2)) * p ^ (j + 2) := by
        dsimp [swap_adj_digits]
        rw [hm1_zero, zero_mul, add_zero]
      have h1 : swap_adj_digits p m j < (m / p ^ (j + 2) + 1) * p ^ (j + 2) := by
        rw [hswap_eq, add_mul, one_mul]; omega
      have h2_le : (m / p ^ (j + 2) + 1) * p ^ (j + 2) ≤ D := by
        calc
          (m / p ^ (j + 2) + 1) * p ^ (j + 2) ≤ (D / p ^ (j + 2)) * p ^ (j + 2) :=
            Nat.mul_le_mul_right _ hlt_high
          _ ≤ (D % p ^ j + ((D / p ^ j) % p) * p ^ j + ((D / p ^ (j + 1)) % p) * p ^ (j + 1)) +
                (D / p ^ (j + 2)) * p ^ (j + 2) := Nat.le_add_left _ _
          _ = D := hD_eq.symm
      omega
    · have hswap_eq : swap_adj_digits p m j =
          m % p ^ j + ((m / p ^ j) % p) * p ^ (j + 1) + (D / p ^ (j + 2)) * p ^ (j + 2) := by
        dsimp [swap_adj_digits]
        rw [hm1_zero, zero_mul, add_zero, heq_high]
      rcases hcond with ⟨ha_ne, ha1_max⟩ | ⟨ha0, ha10⟩
      · have hp_pos : 0 < p := by omega
        have hr_lt : m % p ^ j < p ^ j := Nat.mod_lt m (pow_pos hp_pos j)
        have hd0_le : (m / p ^ j) % p ≤ p - 1 := by
          have := Nat.mod_lt (m / p ^ j) hp_pos; omega
        have ha_pos : 1 ≤ (D / p ^ j) % p := Nat.pos_of_ne_zero ha_ne
        have hmid_le : m % p ^ j + ((m / p ^ j) % p) * p ^ (j + 1) ≤
            D % p ^ j + ((D / p ^ j) % p) * p ^ j + (p - 1) * p ^ (j + 1) := by
          have h1 : ((m / p ^ j) % p) * p ^ (j + 1) ≤ (p - 1) * p ^ (j + 1) :=
            Nat.mul_le_mul_right _ hd0_le
          have h2 : p ^ j ≤ ((D / p ^ j) % p) * p ^ j := by
            simpa using Nat.mul_le_mul_right (p ^ j) ha_pos
          exact Nat.add_le_add ((hr_lt.le.trans h2).trans (Nat.le_add_left _ _)) h1
        have hle_D : swap_adj_digits p m j ≤ D := by
          conv_rhs => rw [hD_eq]
          rw [hswap_eq, ha1_max]
          exact Nat.add_le_add_right hmid_le _
        omega
      · rw [ha0, ha10, zero_mul, zero_mul, add_zero, add_zero] at hD_eq
        rw [heq_high] at hm_eq
        have hm_le' : m % p ^ j + ((m / p ^ j) % p) * p ^ j + (D / p ^ (j + 2)) * p ^ (j + 2) ≤
            D % p ^ j + (D / p ^ (j + 2)) * p ^ (j + 2) := by
          calc
            m % p ^ j + ((m / p ^ j) % p) * p ^ j + (D / p ^ (j + 2)) * p ^ (j + 2)
              = m := hm_eq.symm
            _ ≤ D := hm_le
            _ = D % p ^ j + (D / p ^ (j + 2)) * p ^ (j + 2) := hD_eq
        have hm_low_le : m % p ^ j + ((m / p ^ j) % p) * p ^ j ≤ D % p ^ j :=
          Nat.le_of_add_le_add_right hm_le'
        have hp_pos : 0 < p := by omega
        have hD_rem_lt : D % p ^ j < p ^ j := Nat.mod_lt D (pow_pos hp_pos j)
        have hm_d0_zero : (m / p ^ j) % p = 0 := by
          by_contra hne
          have hge1 : 1 ≤ (m / p ^ j) % p := Nat.pos_of_ne_zero hne
          have hge_pj : p ^ j ≤ ((m / p ^ j) % p) * p ^ j := by
            simpa using Nat.mul_le_mul_right (p ^ j) hge1
          exact not_lt_of_ge (hge_pj.trans ((Nat.le_add_left _ _).trans hm_low_le)) hD_rem_lt
        have hle_D : swap_adj_digits p m j ≤ D := by
          conv_rhs => rw [hD_eq]
          rw [hswap_eq, hm_d0_zero, zero_mul, add_zero]
          exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans hm_low_le) _
        omega
  · dsimp only at heq
    have h1 := (swap_adj_digits_digits hp m₁ j).2.2.2.2.1
    have h2 := (swap_adj_digits_digits hp m₂ j).2.2.2.2.1
    rw [← h1, ← h2, heq]

/-- First-two-digits symmetry `Ω_{≤ α}(D, 0) = Ω_{≤ α}(D, 1)` whenever `(D / p) % p = p - 1` and
`α ≤ D % p` (`L:D independent of j(3)`). -/
theorem residuePrefixDigitCountLe_zero_eq_one {p : ℕ} (hp : 2 ≤ p) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x y, x ≡ y [MOD (p - 1)] → (P x ↔ P y)) (D α : ℕ)
    (ha1 : (D / p) % p = p - 1) (hα : α ≤ D % p) :
    residuePrefixDigitCountLe p P D α 0 = residuePrefixDigitCountLe p P D α 1 := by
  unfold residuePrefixDigitCountLe
  have hpres : ∀ m ≤ D, ((m / p ^ 0) % p ≤ α ∨ (m / p ^ 1) % p ≤ α) →
      swap_adj_digits p m 0 ≤ D := by
    intro m hm hdig
    have hD_eq := decomp_two_digits hp D 0
    simp only [pow_zero, Nat.mod_one, zero_add, Nat.div_one, mul_one, pow_one, ha1] at hD_eq
    have hhigh_le : m / p ^ 2 ≤ D / p ^ 2 := Nat.div_le_div_right hm
    have hs_eq : swap_adj_digits p m 0 =
        (m / p) % p + (m % p) * p + (m / p ^ 2) * p ^ 2 := by
      dsimp [swap_adj_digits]
      simp [Nat.mod_one]
    rcases lt_or_eq_of_le hhigh_le with hlt_high | heq_high
    · have hp_pos : 0 < p := by omega
      have h0_lt : (m / p) % p < p := Nat.mod_lt (m / p) hp_pos
      have h1_lt : m % p < p := Nat.mod_lt m hp_pos
      have hlow_lt : (m / p) % p + (m % p) * p < p ^ 2 := by
        have : (m % p + 1) * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p h1_lt
        nlinarith
      have hstep : swap_adj_digits p m 0 < (m / p ^ 2 + 1) * p ^ 2 := by
        rw [hs_eq, add_mul, one_mul]; omega
      have hbound : (m / p ^ 2 + 1) * p ^ 2 ≤ D := by
        calc
          (m / p ^ 2 + 1) * p ^ 2 ≤ (D / p ^ 2) * p ^ 2 := Nat.mul_le_mul_right _ hlt_high
          _ ≤ (D % p + (p - 1) * p) + (D / p ^ 2) * p ^ 2 := Nat.le_add_left _ _
          _ = D := hD_eq.symm
      omega
    · conv_rhs => rw [hD_eq]
      rw [hs_eq, heq_high]
      refine Nat.add_le_add_right ?_ _
      simp only [pow_zero, Nat.div_one, pow_one] at hdig
      rcases hdig with hm0_le | hm1_le
      · have hd1_lt := Nat.mod_lt (m / p) (by omega : 0 < p)
        have hm0_D : m % p ≤ D % p := hm0_le.trans hα
        by_cases hm0_lt : m % p < p - 1
        · have h1 : (m / p) % p + (m % p) * p < (m % p + 1) * p := by
            rw [add_mul, one_mul]; omega
          have h2 : (m % p + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hm0_lt
          omega
        · have hm0_max : m % p = p - 1 := by
            have := Nat.mod_lt m (by omega : 0 < p); omega
          have hD0_max : D % p = p - 1 := by
            have := Nat.mod_lt D (by omega : 0 < p); omega
          rw [hm0_max, hD0_max]
          exact Nat.add_le_add_right (by omega) _
      · have hm0_le_max : m % p ≤ p - 1 := by
          have := Nat.mod_lt m (by omega : 0 < p); omega
        have hmul_le : (m % p) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hm0_le_max
        have hd1_D : (m / p) % p ≤ D % p := hm1_le.trans hα
        exact Nat.add_le_add hd1_D hmul_le
  apply le_antisymm
  · refine Finset.card_le_card_of_injOn (fun m ↦ swap_adj_digits p m 0) (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ heq ↦ ?_)
    · dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
      obtain ⟨_, _, h3, _, _, h6⟩ := swap_adj_digits_digits hp m 0
      have hle_D := hpres m (by omega) (Or.inl hm.2.2)
      exact ⟨by omega, (hP _ _ h6).mpr hm.2.1, h3.trans_le hm.2.2⟩
    · dsimp only at heq
      have h1 := (swap_adj_digits_digits hp m₁ 0).2.2.2.2.1
      have h2 := (swap_adj_digits_digits hp m₂ 0).2.2.2.2.1
      rw [← h1, ← h2, heq]
  · refine Finset.card_le_card_of_injOn (fun m ↦ swap_adj_digits p m 0) (fun m hm ↦ ?_)
      (fun m₁ _ m₂ _ heq ↦ ?_)
    · dsimp only
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
      obtain ⟨_, h2, _, _, _, h6⟩ := swap_adj_digits_digits hp m 0
      have hle_D := hpres m (by omega) (Or.inr hm.2.2)
      exact ⟨by omega, (hP _ _ h6).mpr hm.2.1, h2.trans_le hm.2.2⟩
    · dsimp only at heq
      have h1 := (swap_adj_digits_digits hp m₁ 0).2.2.2.2.1
      have h2 := (swap_adj_digits_digits hp m₂ 0).2.2.2.2.1
      rw [← h1, ← h2, heq]

end PadicInt
