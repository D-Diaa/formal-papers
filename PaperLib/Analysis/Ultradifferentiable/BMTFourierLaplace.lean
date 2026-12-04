/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Ultradifferentiable.BMTWeight
public import PaperLib.Analysis.Ultradifferentiable.CarlemanTransform
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# BMT Quadratic Endpoint Reduction and Fourier–Laplace Decay

Provides the Braun–Meise–Taylor quadratic endpoint folding (`quad_comp_bmt_properties`) and the
Fourier–Laplace decay estimate in the closed lower half-plane (`norm_flTransform_le_exp_neg_bmt`)
for `h ∈ C^∞([0, 1])` vanishing to infinite order at both endpoints.

## Main declarations

* `Ultradifferentiable.quad_comp_bmt_properties`: precomposition by `quadMap t = t * (1 - t)`
  preserves BMT bounds while making all derivatives vanish at `0` and `1`.
* `Ultradifferentiable.pow_mul_flTransform_eq`: repeated integration by parts identity for
  `flTransform h z`.
* `Ultradifferentiable.norm_flTransform_le_exp_neg_bmt`: lower half-plane exponential-BMT decay
  `‖flTransform h z‖ ≤ A₁ exp(-(2 * h₀)⁻¹ * ω ‖z‖)`.
-/

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Ultradifferentiable

section BMTQuadraticComp

private lemma bmt_linear_upper_bound {ω : ℝ → ℝ} (hω : IsBMTWeight ω) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ u : ℝ, 0 ≤ u → ω u ≤ M₀ * (u + 1) := by
  obtain ⟨A₀, hA₀_mem⟩ := Asymptotics.isBigO_iff.mp hω.isBigO_id
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp hA₀_mem
  let R₁ : ℝ := max R₀ 1
  let M₀ : ℝ := max A₀ (ω R₁) + 1
  have hM₀_ge1 : 1 ≤ M₀ := by
    have := hω.nonneg (by positivity : 0 ≤ R₁); dsimp [M₀]; linarith [le_max_right A₀ (ω R₁)]
  refine ⟨M₀, hM₀_ge1, fun u hu ↦ ?_⟩
  by_cases huR : u ≤ R₁
  · calc ω u ≤ ω R₁ := hω.monotoneOn hu (by positivity : 0 ≤ R₁) huR
      _ ≤ M₀ := by dsimp [M₀]; linarith [le_max_right A₀ (ω R₁)]
      _ ≤ M₀ * (u + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  · have hbig := hR₀ u ((le_max_left R₀ 1).trans (le_of_not_ge huR))
    rw [Real.norm_of_nonneg (hω.nonneg hu), id_eq, Real.norm_of_nonneg hu] at hbig
    have hA₀_le : A₀ ≤ M₀ := by dsimp [M₀]; linarith [le_max_left A₀ (ω R₁)]
    calc ω u ≤ A₀ * u := hbig
      _ ≤ M₀ * u := mul_le_mul_of_nonneg_right hA₀_le hu
      _ ≤ M₀ * (u + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma nat_factorial_le_pow_mul_sub_factorial (k j : ℕ) (hjk : j ≤ k) :
    (k.factorial : ℝ) ≤ (k : ℝ) ^ j * ((k - j).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjk' : j ≤ k := Nat.le_of_succ_le hjk
    have h1 : k - j = (k - (j + 1)) + 1 := by omega
    have hsub_cast : ((k - (j + 1) : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by
      exact_mod_cast h1.symm
    have hfac : ((k - j).factorial : ℝ) =
        ((k - j : ℕ) : ℝ) * ((k - (j + 1)).factorial : ℝ) := by
      rw [h1, Nat.factorial_succ]; push_cast; rw [hsub_cast]
    have hkj : ((k - j : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le k j)
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ j * ((k - j).factorial : ℝ) := ih hjk'
      _ = (k : ℝ) ^ j * (((k - j : ℕ) : ℝ) * ((k - (j + 1)).factorial : ℝ)) := by rw [hfac]
      _ ≤ (k : ℝ) ^ j * ((k : ℝ) * ((k - (j + 1)).factorial : ℝ)) := by gcongr
      _ = (k : ℝ) ^ (j + 1) * ((k - (j + 1)).factorial : ℝ) := by rw [pow_succ]; ring

private lemma rpow_mul_exp_youngConjugate_sub_le {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    {h : ℝ} (hh : 0 < h) :
    ∃ B₂ : ℝ, 1 ≤ B₂ ∧ ∀ k j : ℕ, 2 * j ≤ k →
      (k : ℝ) ^ j * Real.exp (h⁻¹ * youngConjugate ω ((k - j : ℕ) * h)) ≤
        B₂ ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := by
  obtain ⟨M₀, hM₀, hω_lin⟩ := bmt_linear_upper_bound hω
  let K₀ : ℕ := ⌈4 * M₀ / h⌉₊ + 2
  let D : ℝ := max (1 - Real.log (h / (4 * M₀))) 0 + 1
  let B₂ : ℝ := max (Real.exp D) (max K₀ 1)
  have hB₂_ge1 : 1 ≤ B₂ := le_trans (le_max_right _ 1) (le_max_right _ _)
  refine ⟨B₂, hB₂_ge1, fun k j h2j ↦ ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; simp only [pow_zero, tsub_zero, one_mul]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hB₂_ge1)
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  by_cases hk : k < K₀
  · have hk_pow : (k : ℝ) ^ j ≤ B₂ ^ k :=
      (pow_le_pow_left₀ (Nat.cast_nonneg k)
        ((by exact_mod_cast hk.le : (k : ℝ) ≤ K₀).trans
          ((le_max_left _ _).trans (le_max_right _ _))) j).trans
        (pow_le_pow_right₀ hB₂_ge1 (by omega))
    have hmon := monotone_youngConjugate hω
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k j)) hh.le)
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmon (inv_pos.mpr hh).le)
    exact mul_le_mul hk_pow hexp_le (Real.exp_pos _).le (by positivity)
  · push Not at hk
    have hK₀_le : 4 * M₀ / h ≤ k :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈4 * M₀ / h⌉₊ ≤ k))
    let x₀ : ℝ := ((k : ℝ) / 2) * h
    have hx₀_ge : 2 * M₀ ≤ x₀ := by
      dsimp [x₀]; have h1 := (div_le_iff₀ hh).mp hK₀_le; linarith
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (by positivity) hx₀_ge
    let u : ℝ := x₀ / (2 * M₀)
    have hu1 : 1 ≤ u := (one_le_div (by positivity)).mpr hx₀_ge
    have hconj_x₀ : youngConjugate ω x₀ ≥ x₀ * Real.log u - x₀ / 2 - M₀ := by
      have hl := le_youngConjugate hω (Real.log_nonneg hu1) x₀
      rw [Real.exp_log (zero_lt_one.trans_le hu1)] at hl
      have hωu := hω_lin u (zero_le_one.trans hu1)
      have hMu : M₀ * u = x₀ / 2 := by dsimp [u]; field_simp [(by positivity : M₀ ≠ 0)]
      linarith
    have hslope_le :
        (youngConjugate ω x₀ - youngConjugate ω 0) / (x₀ - 0) ≤
          (youngConjugate ω (k * h) - youngConjugate ω ((k - j : ℕ) * h)) /
            ((k : ℝ) * h - (k - j : ℕ) * h) := by
      let c₁ : ℝ := ((k - j : ℕ) : ℝ) * h
      have h0x₀ : 0 < x₀ := hx₀_pos
      have hx₀c₁ : x₀ ≤ c₁ := by
        dsimp [x₀, c₁]
        have h2j' : 2 * (j : ℝ) ≤ k := by exact_mod_cast h2j
        have hsub : (k : ℝ) / 2 ≤ ((k - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : j ≤ k)]; linarith
        exact mul_le_mul_of_nonneg_right hsub hh.le
      have hc₁k : c₁ < (k : ℝ) * h := by
        dsimp [c₁]; rw [Nat.cast_sub (by omega : j ≤ k)]
        have : (0 : ℝ) < j := by exact_mod_cast hj1
        nlinarith
      rcases eq_or_lt_of_le hx₀c₁ with heq | hlt
      · rw [heq]
        exact (convexOn_univ_youngConjugate hω).slope_mono_adjacent
          (Set.mem_univ 0) (Set.mem_univ ((k : ℝ) * h)) (heq ▸ h0x₀) hc₁k
      · exact ((convexOn_univ_youngConjugate hω).slope_mono_adjacent
          (Set.mem_univ 0) (Set.mem_univ c₁) h0x₀ hlt).trans
          ((convexOn_univ_youngConjugate hω).slope_mono_adjacent
            (Set.mem_univ x₀) (Set.mem_univ ((k : ℝ) * h)) hlt hc₁k)
    have hden_eq : (k : ℝ) * h - ((k - j : ℕ) : ℝ) * h = (j : ℝ) * h := by
      rw [Nat.cast_sub (by omega : j ≤ k)]; ring
    rw [sub_zero, hden_eq] at hslope_le
    have h0_eq : youngConjugate ω 0 = -ω 1 := youngConjugate_zero hω
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hlog_eq : Real.log u = Real.log (k : ℝ) + Real.log (h / (4 * M₀)) := by
      dsimp [u, x₀]
      rw [show ((k : ℝ) / 2) * h / (2 * M₀) = (k : ℝ) * (h / (4 * M₀)) by ring,
        Real.log_mul hk_pos.ne' (by positivity)]
    have hslope_low : Real.log (k : ℝ) - D ≤ (youngConjugate ω x₀ - youngConjugate ω 0) / x₀ := by
      have hω1 : 0 ≤ ω 1 := hω.nonneg zero_le_one
      have hMx₀ : M₀ ≤ x₀ / 2 := by linarith
      have hD : 1 - Real.log (h / (4 * M₀)) ≤ D := by
        dsimp [D]; linarith [le_max_left (1 - Real.log (h / (4 * M₀))) 0]
      have hlog_le : Real.log (k : ℝ) - D ≤ Real.log u - 1 := by rw [hlog_eq]; linarith
      have hnum : x₀ * (Real.log (k : ℝ) - D) ≤ youngConjugate ω x₀ - youngConjugate ω 0 :=
        calc x₀ * (Real.log (k : ℝ) - D) ≤ x₀ * (Real.log u - 1) :=
              mul_le_mul_of_nonneg_left hlog_le hx₀_pos.le
          _ ≤ youngConjugate ω x₀ - youngConjugate ω 0 := by rw [h0_eq]; linarith
      exact (le_div_iff₀ hx₀_pos).mpr (by rw [mul_comm]; exact hnum)
    have hmul_j : (j : ℝ) * (Real.log (k : ℝ) - D) ≤
        h⁻¹ * (youngConjugate ω (k * h) - youngConjugate ω ((k - j : ℕ) * h)) := by
      have h1 := mul_le_mul_of_nonneg_left (hslope_low.trans hslope_le)
        (by positivity : (0 : ℝ) ≤ j)
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
      calc (j : ℝ) * (Real.log (k : ℝ) - D)
          ≤ (j : ℝ) * ((youngConjugate ω (k * h) -
              youngConjugate ω ((k - j : ℕ) * h)) / ((j : ℝ) * h)) := h1
        _ = h⁻¹ * (youngConjugate ω (k * h) - youngConjugate ω ((k - j : ℕ) * h)) := by
            field_simp [hj_pos.ne', hh.ne']
    have hD_pos : 0 ≤ D := by dsimp [D]; linarith [le_max_right (1 - Real.log (h / (4 * M₀))) 0]
    have hjk_le : (j : ℝ) * D ≤ (k : ℝ) * D :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j ≤ k)) hD_pos
    have hexp_arg : (j : ℝ) * Real.log (k : ℝ) + h⁻¹ * youngConjugate ω ((k - j : ℕ) * h) ≤
        (k : ℝ) * D + h⁻¹ * youngConjugate ω (k * h) := by
      rw [mul_sub] at hmul_j; linarith
    have hpow_k : (k : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log (k : ℝ)) := by
      rw [← Real.rpow_natCast (k : ℝ) j, Real.rpow_def_of_pos hk_pos, mul_comm]
    have hpow_B : (Real.exp D) ^ k = Real.exp ((k : ℝ) * D) := by
      rw [← Real.rpow_natCast (Real.exp D) k, Real.rpow_def_of_pos (Real.exp_pos D),
        Real.log_exp, mul_comm]
    calc (k : ℝ) ^ j * Real.exp (h⁻¹ * youngConjugate ω ((k - j : ℕ) * h))
        = Real.exp ((j : ℝ) * Real.log (k : ℝ) + h⁻¹ * youngConjugate ω ((k - j : ℕ) * h)) := by
          rw [hpow_k, Real.exp_add]
      _ ≤ Real.exp ((k : ℝ) * D + h⁻¹ * youngConjugate ω (k * h)) := Real.exp_le_exp.mpr hexp_arg
      _ = (Real.exp D) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := by
          rw [Real.exp_add, ← hpow_B]
      _ ≤ B₂ ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := by
          gcongr; exact le_max_left _ _

private noncomputable def quadDerivSum (g : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    ((-1 : ℝ) ^ j * (n.factorial : ℝ) / ((j.factorial : ℝ) * ((n - 2 * j).factorial : ℝ))) *
      (1 - 2 * t) ^ (n - 2 * j) * iteratedDerivWithin (n - j) g (Set.Icc 0 1) (quadMap t)

private lemma quad_coeff_rec {n j : ℕ} (hj1 : 1 ≤ j) (h2j : 2 * j ≤ n + 1) :
    -2 * ((n - 2 * (j - 1) : ℕ) : ℝ) *
        ((-1 : ℝ) ^ (j - 1) * (n.factorial : ℝ) /
          (((j - 1).factorial : ℝ) * ((n - 2 * (j - 1)).factorial : ℝ))) +
      (if 2 * j ≤ n then
        (-1 : ℝ) ^ j * (n.factorial : ℝ) / ((j.factorial : ℝ) * ((n - 2 * j).factorial : ℝ))
      else 0) =
    (-1 : ℝ) ^ j * ((n + 1).factorial : ℝ) /
      ((j.factorial : ℝ) * ((n + 1 - 2 * j).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hterm1 : -2 * ((n - 2 * m : ℕ) : ℝ) *
      ((-1 : ℝ) ^ m * (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - 2 * m).factorial : ℝ))) =
      (-1 : ℝ) ^ (m + 1) * (n.factorial : ℝ) * (2 * (m + 1 : ℝ)) /
        (((m + 1).factorial : ℝ) * ((n + 1 - 2 * (m + 1)).factorial : ℝ)) := by
    rw [show n - 2 * m = (n + 1 - 2 * (m + 1)) + 1 by omega,
      Nat.factorial_succ (n + 1 - 2 * (m + 1)), Nat.factorial_succ m, pow_succ]
    push_cast
    have hk_ne : ((n + 1 - 2 * (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hm_ne, hk_ne, (by positivity : (m + 1 : ℝ) ≠ 0),
      (by positivity : ((n + 1 - 2 * (m + 1) : ℕ) + 1 : ℝ) ≠ 0)]
  rw [hterm1]
  by_cases hle : 2 * (m + 1) ≤ n
  · simp only [hle, ↓reduceIte]
    rw [show n + 1 - 2 * (m + 1) = (n - 2 * (m + 1)) + 1 by omega,
      Nat.factorial_succ (n - 2 * (m + 1)), Nat.factorial_succ n]
    push_cast
    have hm1_ne : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : ((n - 2 * (m + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_cast : ((n - 2 * (m + 1) : ℕ) : ℝ) = (n : ℝ) - 2 * ((m : ℝ) + 1) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    field_simp [hm1_ne, hk_ne, (by positivity : ((n - 2 * (m + 1) : ℕ) + 1 : ℝ) ≠ 0)]
    rw [hn_cast]; ring
  · simp only [hle, ↓reduceIte, add_zero]
    rw [Nat.factorial_succ n]
    have hcast : ((n : ℝ) + 1) = 2 * ((m : ℝ) + 1) := by
      exact_mod_cast (by omega : n + 1 = 2 * (m + 1))
    push_cast; rw [hcast]; ring

private lemma hasDerivWithinAt_quadDerivSum {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Set.Icc 0 1))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (quadDerivSum g n) (quadDerivSum g (n + 1) t) (Set.Icc 0 1) t := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let c : ℕ → ℕ → ℝ := fun m j ↦
    (-1 : ℝ) ^ j * (m.factorial : ℝ) / ((j.factorial : ℝ) * ((m - 2 * j).factorial : ℝ))
  have hterm : ∀ j ∈ Finset.range (n / 2 + 1),
      HasDerivWithinAt
        (fun s ↦ c n j * (1 - 2 * s) ^ (n - 2 * j) *
          iteratedDerivWithin (n - j) g (Set.Icc 0 1) (quadMap s))
        (c n j * ((if 1 ≤ n - 2 * j then
            -2 * ((n - 2 * j : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * j - 1) else 0) *
            iteratedDerivWithin (n - j) g (Set.Icc 0 1) (quadMap t) +
          (1 - 2 * t) ^ (n - 2 * j) *
            (iteratedDerivWithin (n - j + 1) g (Set.Icc 0 1) (quadMap t) * (1 - 2 * t))))
        (Set.Icc 0 1) t := fun j _ ↦ by
    have hpow : HasDerivWithinAt (fun s : ℝ ↦ (1 - 2 * s) ^ (n - 2 * j))
        (if 1 ≤ n - 2 * j then
          -2 * ((n - 2 * j : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * j - 1) else 0)
        (Set.Icc 0 1) t := by
      rcases Nat.eq_zero_or_pos (n - 2 * j) with h0 | hpos
      · rw [h0]
        exact (hasDerivWithinAt_const t (Set.Icc 0 1) (1 : ℝ)).congr
          (fun _ _ ↦ pow_zero _) (pow_zero _)
      · simp only [Nat.succ_le_of_lt hpos, ↓reduceIte]
        have hdlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t :=
          (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact ((hdlin.pow (n - 2 * j)).congr_deriv (by ring)).hasDerivWithinAt
    have hquad : HasDerivWithinAt quadMap (1 - 2 * t) (Set.Icc 0 1) t := by
      have h1 := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      have h2 := h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ quadMap_def s)
      exact (h2.congr_deriv (by
        change (1 : ℝ) * (1 - t) + t * (0 - 1) = 1 - 2 * t; ring)).hasDerivWithinAt
    have hg_diff : HasDerivWithinAt (iteratedDerivWithin (n - j) g (Set.Icc 0 1))
        (iteratedDerivWithin (n - j + 1) g (Set.Icc 0 1) (quadMap t))
        (Set.Icc 0 1) (quadMap t) := by
      rw [iteratedDerivWithin_succ]
      exact (hg.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) hud
        (quadMap t) (quadMap_mem_Icc ht)).hasDerivWithinAt
    exact ((hpow.mul (hg_diff.comp t hquad
      (fun _ hs ↦ quadMap_mem_Icc hs))).const_mul (c n j)).congr
      (fun _ _ ↦ by dsimp; ring) (by dsimp; ring)
  have hsum := HasDerivWithinAt.sum hterm
  have hfun_eq : (∑ i ∈ Finset.range (n / 2 + 1), fun s : ℝ ↦
      c n i * (1 - 2 * s) ^ (n - 2 * i) *
        iteratedDerivWithin (n - i) g (Set.Icc 0 1) (quadMap s)) = quadDerivSum g n := by
    ext s; simp [quadDerivSum, c]
  rw [hfun_eq] at hsum
  convert hsum using 1; symm
  let F : ℕ → ℝ := fun k ↦
    (1 - 2 * t) ^ (n + 1 - 2 * k) * iteratedDerivWithin (n + 1 - k) g (Set.Icc 0 1) (quadMap t)
  have hsplit :
      ∑ x ∈ Finset.range (n / 2 + 1),
        c n x * ((if 1 ≤ n - 2 * x then
            -2 * ((n - 2 * x : ℕ) : ℝ) * (1 - 2 * t) ^ (n - 2 * x - 1) else 0) *
            iteratedDerivWithin (n - x) g (Set.Icc 0 1) (quadMap t) +
          (1 - 2 * t) ^ (n - 2 * x) *
            (iteratedDerivWithin (n - x + 1) g (Set.Icc 0 1) (quadMap t) * (1 - 2 * t))) =
      (∑ x ∈ (Finset.range (n / 2 + 1)).filter (fun x ↦ 1 ≤ n - 2 * x),
        (-2 * ((n - 2 * x : ℕ) : ℝ) * c n x) * F (x + 1)) +
      (∑ x ∈ Finset.range (n / 2 + 1), c n x * F x) := by
    simp only [mul_add, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h1 : 1 ≤ n - 2 * x
      · simp only [h1, ↓reduceIte, F, show n - 2 * x - 1 = n + 1 - 2 * (x + 1) by omega,
          show n - x = n + 1 - (x + 1) by omega]; ring
      · simp [h1]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxle : 2 * x ≤ n := by have := Finset.mem_range.mp hx; omega
      have hpow_succ' :
          (1 - 2 * t) ^ (n - 2 * x) * (1 - 2 * t) = (1 - 2 * t) ^ (n + 1 - 2 * x) := by
        rw [← pow_succ, show n - 2 * x + 1 = n + 1 - 2 * x by omega]
      dsimp only [F]; rw [show n - x + 1 = n + 1 - x by omega, ← hpow_succ']; ring
  have hs1 : ∑ x ∈ (Finset.range (n / 2 + 1)).filter (fun x ↦ 1 ≤ n - 2 * x),
        (-2 * ((n - 2 * x : ℕ) : ℝ) * c n x) * F (x + 1) =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        (if 1 ≤ k then -2 * ((n - 2 * (k - 1) : ℕ) : ℝ) * c n (k - 1) else 0) * F k := by
    symm
    rw [Finset.sum_congr rfl (fun k _ ↦ by rw [ite_mul, zero_mul]), ← Finset.sum_filter]
    refine Finset.sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by simp only [Finset.mem_filter] at hk₁ hk₂; omega)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at hx
        exact ⟨x + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
      (fun k hk ↦ by simp only [Finset.mem_filter] at hk; rw [Nat.sub_add_cancel hk.2])
  have hs2 : ∑ x ∈ Finset.range (n / 2 + 1), c n x * F x =
      ∑ k ∈ Finset.range ((n + 1) / 2 + 1), (if 2 * k ≤ n then c n k else 0) * F k := by
    symm
    rw [Finset.sum_congr rfl (fun k _ ↦ by rw [ite_mul, zero_mul]), ← Finset.sum_filter,
      show (Finset.range ((n + 1) / 2 + 1)).filter (fun k ↦ 2 * k ≤ n) = Finset.range (n / 2 + 1)
        from by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
  rw [hsplit, hs1, hs2, ← Finset.sum_add_distrib]
  dsimp only [quadDerivSum, c]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← add_mul]
  by_cases hk1 : 1 ≤ k
  · simp only [hk1, ↓reduceIte]; rw [quad_coeff_rec hk1 (by have := Finset.mem_range.mp hk; omega)]
    dsimp [F]; ring
  · have hk0 : k = 0 := by omega
    subst hk0
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    simp only [Nat.not_le_of_gt Nat.zero_lt_one, ↓reduceIte, zero_add, pow_zero, one_mul,
      Nat.mul_zero, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_self hn0, div_self hn1]
    dsimp [F]; ring

private lemma iteratedDerivWithin_quad_comp {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Set.Icc 0 1)) :
    ∀ (n : ℕ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin n (g ∘ quadMap) (Set.Icc 0 1) t = quadDerivSum g n t
  | 0, _, _ => by simp [quadDerivSum]
  | n + 1, t, ht => by
    rw [iteratedDerivWithin_succ, derivWithin_congr
      (fun s hs ↦ iteratedDerivWithin_quad_comp hg n s hs)
      (iteratedDerivWithin_quad_comp hg n t ht)]
    exact (hasDerivWithinAt_quadDerivSum hg n ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- Precomposition of a smooth function `g` on `[0, 1]` satisfying Braun–Meise–Taylor (BMT)
derivative bounds and vanishing to infinite order at `0` with `quadMap t = t * (1 - t)` produces a
smooth function on `[0, 1]` vanishing to infinite order at both `0` and `1` and satisfying BMT
derivative bounds for a larger parameter `h₁ > h`. -/
public theorem quad_comp_bmt_properties {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (Set.Icc 0 1)) {C h : ℝ} (hC : 0 < C) (hh : 0 < h)
    (hbd : ∀ k : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k g (Set.Icc 0 1) s| ≤ C * Real.exp (h⁻¹ * youngConjugate ω (k * h)))
    (hzero : ∀ k : ℕ, iteratedDerivWithin k g (Set.Icc 0 1) 0 = 0) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g ∘ quadMap) (Set.Icc 0 1) ∧
      (∀ k : ℕ, iteratedDerivWithin k (g ∘ quadMap) (Set.Icc 0 1) 0 = 0) ∧
      (∀ k : ℕ, iteratedDerivWithin k (g ∘ quadMap) (Set.Icc 0 1) 1 = 0) ∧
      ∃ C₁ > (0 : ℝ), ∃ h₁ > h, ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |iteratedDerivWithin k (g ∘ quadMap) (Set.Icc 0 1) t| ≤
          C₁ * Real.exp (h₁⁻¹ * youngConjugate ω (k * h₁)) := by
  obtain ⟨B₂, hB₂, hpow_bd⟩ := rpow_mul_exp_youngConjugate_sub_le hω hh
  obtain ⟨C₂, hC₂, h₁, hh₁, hscale⟩ :=
    exists_const_mul_exp_youngConjugate_le hω (B := 4 * B₂) (h := h) (by positivity) hh
  refine ⟨hg.comp ((contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn.of_le le_top)
      (fun _ ht ↦ quadMap_mem_Icc ht),
    fun k ↦ by
      rw [iteratedDerivWithin_quad_comp hg k 0 ⟨le_rfl, zero_le_one⟩]; simp [quadDerivSum, hzero],
    fun k ↦ by
      rw [iteratedDerivWithin_quad_comp hg k 1 ⟨zero_le_one, le_rfl⟩]; simp [quadDerivSum, hzero],
    C * C₂, mul_pos hC hC₂, h₁, hh₁, fun k t ht ↦ ?_⟩
  rw [iteratedDerivWithin_quad_comp hg k t ht]
  have h12t : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hterm : ∀ j ∈ Finset.range (k / 2 + 1),
      |((-1 : ℝ) ^ j * (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) *
        (1 - 2 * t) ^ (k - 2 * j) * iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)| ≤
      C * (2 * B₂) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := fun j hj ↦ by
    have h2j : 2 * j ≤ k := by have := Finset.mem_range.mp hj; omega
    have hcoeff : (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) ≤
        (2 : ℝ) ^ k * (k : ℝ) ^ j := by
      have hch := Nat.choose_mul_factorial_mul_factorial (n := k - j) (k := j) (by omega)
      rw [show k - j - j = k - 2 * j by omega] at hch
      have hle_two : ((k - j).choose j : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.choose_le_two_pow (k - j) j).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      have hcast : ((k - j).factorial : ℝ) =
          (((k - j).choose j : ℕ) : ℝ) * (j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ) := by
        exact_mod_cast hch.symm
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hk2_ne : ((k - 2 * j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hkj_ne : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch_ne : (((k - j).choose j : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hfac_eq : (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ)) =
          ((k - j).choose j : ℝ) * ((k.factorial : ℝ) / ((k - j).factorial : ℝ)) := by
        rw [hcast]; field_simp [hj_ne, hk2_ne, hch_ne]
      rw [hfac_eq]
      exact mul_le_mul hle_two ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
        ((nat_factorial_le_pow_mul_sub_factorial k j (by omega)).trans_eq (by ring)))
        (by positivity) (by positivity)
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    have hg_bd := hbd (k - j) (quadMap t) (quadMap_mem_Icc ht)
    have hpow1 : |(1 - 2 * t) ^ (k - 2 * j)| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h12t
    calc ((k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) *
            |(1 - 2 * t) ^ (k - 2 * j)| *
            |iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)|
        ≤ ((2 : ℝ) ^ k * (k : ℝ) ^ j) * 1 *
            (C * Real.exp (h⁻¹ * youngConjugate ω ((k - j : ℕ) * h))) :=
          mul_le_mul (mul_le_mul hcoeff hpow1 (abs_nonneg _) (by positivity)) hg_bd
            (abs_nonneg _) (by positivity)
      _ = C * (2 : ℝ) ^ k *
            ((k : ℝ) ^ j * Real.exp (h⁻¹ * youngConjugate ω ((k - j : ℕ) * h))) := by ring
      _ ≤ C * (2 : ℝ) ^ k * (B₂ ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h))) := by
          have := hpow_bd k j h2j; gcongr
      _ = C * (2 * B₂) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := by rw [mul_pow]; ring
  have hcard : ((k / 2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.succ_le_of_lt ((Nat.div_le_self k 2).trans_lt Nat.lt_two_pow_self)
  calc |quadDerivSum g k t|
      ≤ ∑ j ∈ Finset.range (k / 2 + 1),
          |((-1 : ℝ) ^ j * (k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - 2 * j).factorial : ℝ))) *
            (1 - 2 * t) ^ (k - 2 * j) * iteratedDerivWithin (k - j) g (Set.Icc 0 1) (quadMap t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((k / 2 + 1 : ℕ) : ℝ) * (C * (2 * B₂) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h))) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ (2 : ℝ) ^ k * (C * (2 * B₂) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h))) := by gcongr
    _ = C * ((2 : ℝ) * (2 * B₂)) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h)) := by
        rw [mul_pow, mul_pow]; ring
    _ = C * ((4 * B₂) ^ k * Real.exp (h⁻¹ * youngConjugate ω (k * h))) := by
        rw [show (2 : ℝ) * (2 * B₂) = 4 * B₂ by ring]; ring
    _ ≤ C * (C₂ * Real.exp (h₁⁻¹ * youngConjugate ω (k * h₁))) :=
        mul_le_mul_of_nonneg_left (hscale k) hC.le
    _ = (C * C₂) * Real.exp (h₁⁻¹ * youngConjugate ω (k * h₁)) := by ring

end BMTQuadraticComp

section FourierLaplaceBMT

/-- Repeated integration by parts for the Fourier–Laplace transform `flTransform h z` of a smooth
function `h` on `[0, 1]` vanishing to infinite order at both endpoints `0` and `1`. -/
public theorem pow_mul_flTransform_eq {h : ℝ → ℝ}
    (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h (Set.Icc 0 1))
    (h0 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 0 = 0)
    (h1 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 1 = 0) (z : ℂ) :
    ∀ k : ℕ, (Complex.I * z) ^ k * flTransform h z =
      ∫ t in (0 : ℝ)..1,
        ((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ) * Complex.exp (-Complex.I * z * t)
  | 0 => by simp [flTransform]
  | k + 1 => by
    have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
    have hu_diff_real : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (iteratedDerivWithin k h (Set.Icc 0 1))
          (iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t) (Set.Icc 0 1) t := fun t ht ↦ by
      rw [iteratedDerivWithin_succ]
      exact (hh.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) hud t ht).hasDerivWithinAt
    by_cases hz : z = 0
    · subst hz
      simp only [mul_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, Complex.exp_zero, mul_one]
      have hu'_cont :
          ContinuousOn (iteratedDerivWithin (k + 1) h (Set.Icc 0 1)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hh.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hud
      have hreal : ∫ t in (0 : ℝ)..1, iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
          (hh.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hud)
          (fun t ht ↦ (hu_diff_real t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
          hu'_cont.intervalIntegrable]
        simp [h0 k, h1 k]
      symm
      rw [show (∫ t in (0 : ℝ)..1, ((iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t : ℝ) : ℂ)) =
          ((∫ t in (0 : ℝ)..1, iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t : ℝ) : ℂ) from
            Complex.ofRealCLM.intervalIntegral_comp_comm hu'_cont.intervalIntegrable, hreal,
        Complex.ofReal_zero]
    · have hIz_ne : -Complex.I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hz
      let u : ℝ → ℂ := fun t ↦ ((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ)
      let u' : ℝ → ℂ := fun t ↦ ((iteratedDerivWithin (k + 1) h (Set.Icc 0 1) t : ℝ) : ℂ)
      let v : ℝ → ℂ := fun t ↦ (-Complex.I * z)⁻¹ * Complex.exp (-Complex.I * z * t)
      let v' : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * z * t)
      have hu'_cont : ContinuousOn u' (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact Complex.continuous_ofReal.comp_continuousOn
          (hh.continuousOn_iteratedDerivWithin (by norm_cast; exact le_top) hud)
      have hv'_cont : ContinuousOn v' (Set.uIcc 0 1) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
      have hu_within : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Set.uIcc 0 1) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht ⊢
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (hu_diff_real t ht)).congr
          (fun _ _ ↦ rfl) rfl
      have hibp :=
        intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt (a := 0) (b := 1)
          hu_within
          (fun t _ ↦ by
            have hd_lin : HasDerivAt (fun x : ℝ ↦ (-Complex.I * z) * (x : ℂ)) (-Complex.I * z) t :=
              ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * z)).congr_deriv
                (mul_one _)
            have hd_exp : HasDerivAt v (v' t) t := by
              dsimp [v, v']
              exact (hd_lin.cexp.const_mul (-Complex.I * z)⁻¹).congr_deriv (by field_simp [hIz_ne])
            exact hd_exp.hasDerivWithinAt)
          hu'_cont.intervalIntegrable hv'_cont.intervalIntegrable
      change ∫ t in (0 : ℝ)..1, u t * v' t =
        (u 1 * v 1 - u 0 * v 0) - ∫ t in (0 : ℝ)..1, u' t * v t at hibp
      rw [show u 1 * v 1 - u 0 * v 0 = 0 by simp [u, h0 k, h1 k], zero_sub] at hibp
      rw [show ∫ t in (0 : ℝ)..1, u' t * v t = (-Complex.I * z)⁻¹ * ∫ t in (0 : ℝ)..1, u' t * v' t
        from by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; dsimp [v, v']; ring] at hibp
      change (Complex.I * z) ^ (k + 1) * flTransform h z = ∫ t in (0 : ℝ)..1, u' t * v' t
      rw [pow_succ', mul_assoc, pow_mul_flTransform_eq hh h0 h1 z k]
      change (Complex.I * z) * ∫ t in (0 : ℝ)..1, u t * v' t = _
      rw [hibp, show (Complex.I * z) * -((-Complex.I * z)⁻¹ * ∫ t in (0 : ℝ)..1, u' t * v' t) =
        ((Complex.I * z) * -(-Complex.I * z)⁻¹) * ∫ t in (0 : ℝ)..1, u' t * v' t by ring,
        show (Complex.I * z) * -(-Complex.I * z)⁻¹ = (1 : ℂ) from by
          rw [mul_neg, ← neg_mul, show -(Complex.I * z) = -Complex.I * z by ring,
            mul_inv_cancel₀ hIz_ne], one_mul]

/-- Exponential Braun–Meise–Taylor decay in the closed lower half-plane `{z : ℂ | z.im ≤ 0}` for
the Fourier–Laplace transform `flTransform h z` of a smooth function `h` on `[0, 1]` vanishing to
infinite order at both endpoints and satisfying BMT derivative bounds. -/
public theorem norm_flTransform_le_exp_neg_bmt {ω : ℝ → ℝ} (hω : IsBMTWeight ω)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h (Set.Icc 0 1))
    (h0 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 0 = 0)
    (h1 : ∀ k : ℕ, iteratedDerivWithin k h (Set.Icc 0 1) 1 = 0)
    {C h₀ : ℝ} (hC : 0 < C) (hh₀ : 0 < h₀)
    (hbd : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin k h (Set.Icc 0 1) t| ≤ C * Real.exp (h₀⁻¹ * youngConjugate ω (k * h₀))) :
    ∃ A₁ > (0 : ℝ), ∀ z : ℂ, z.im ≤ 0 →
      ‖flTransform h z‖ ≤ A₁ * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖) := by
  have hk_bound : ∀ z : ℂ, z.im ≤ 0 → ∀ k : ℕ,
      ‖z‖ ^ k * ‖flTransform h z‖ ≤ C * Real.exp (h₀⁻¹ * youngConjugate ω (k * h₀)) := by
    intro z hz_im k
    rw [← show ‖(Complex.I * z) ^ k * flTransform h z‖ = ‖z‖ ^ k * ‖flTransform h z‖ by
      simp [norm_pow], pow_mul_flTransform_eq hh h0 h1 z k]
    have hbd_t : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖((iteratedDerivWithin k h (Set.Icc 0 1) t : ℝ) : ℂ) * Complex.exp (-Complex.I * z * t)‖ ≤
          C * Real.exp (h₀⁻¹ * youngConjugate ω (k * h₀)) := fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-Complex.I * z * (t : ℂ)).re = z.im * t by simp [Complex.mul_re, Complex.mul_im]]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz_im htIcc.1))).trans
        (hbd k t htIcc)
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd_t
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    ((Asymptotics.isLittleO_iff.mp hω.log_isLittleO) (inv_pos.mpr (mul_pos two_pos hh₀)))
  let R₁ : ℝ := max R₀ 1
  have hR₁_ge1 : 1 ≤ R₁ := le_max_right R₀ 1
  let A₁ : ℝ := C * Real.exp (h₀⁻¹) * Real.exp ((2 * h₀)⁻¹ * ω R₁)
  refine ⟨A₁, by positivity, fun z hz_im ↦ ?_⟩
  by_cases hzR : ‖z‖ ≤ R₁
  · have h0_le := hk_bound z hz_im 0
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul] at h0_le
    have hconj0 := mul_le_mul_of_nonneg_left (youngConjugate_zero_nonpos hω) (inv_pos.mpr hh₀).le
    rw [mul_zero] at hconj0
    have hfl_le : ‖flTransform h z‖ ≤ C :=
      h0_le.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr hconj0))
    have hω_le : ω ‖z‖ ≤ ω R₁ := hω.monotoneOn (norm_nonneg z) (zero_le_one.trans hR₁_ge1) hzR
    have h1_le : 1 ≤ Real.exp ((2 * h₀)⁻¹ * ω R₁) * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have := mul_le_mul_of_nonneg_left hω_le (inv_pos.mpr (mul_pos two_pos hh₀)).le; linarith
    calc ‖flTransform h z‖ ≤ C * 1 := by linarith
      _ ≤ C * (Real.exp ((2 * h₀)⁻¹ * ω R₁) * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖)) :=
          mul_le_mul_of_nonneg_left h1_le hC.le
      _ = C * Real.exp ((2 * h₀)⁻¹ * ω R₁) * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖) := by ring
      _ ≤ A₁ * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖) := by
          dsimp [A₁]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right hC.le (Real.one_le_exp (inv_pos.mpr hh₀).le))
              (Real.exp_pos _).le)
            (Real.exp_pos _).le
  · have hz_gt : R₁ < ‖z‖ := lt_of_not_ge hzR
    have hz_ge1 : 1 ≤ ‖z‖ := hR₁_ge1.trans hz_gt.le
    have hs : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz_ge1
    have hbi := youngBiconjugate_eq hω hs
    rw [Real.exp_log (zero_lt_one.trans_le hz_ge1)] at hbi
    have hbda : BddAbove {r : ℝ | ∃ t ≥ (0 : ℝ), r = Real.log ‖z‖ * t - youngConjugate ω t} :=
      ⟨ω ‖z‖, by
        rintro _ ⟨t, _, rfl⟩
        have hly := le_youngConjugate hω hs t
        rw [Real.exp_log (zero_lt_one.trans_le hz_ge1)] at hly
        linarith⟩
    obtain ⟨_, ⟨t, ht0, rfl⟩, ht_gt⟩ :=
      (lt_csSup_iff hbda ⟨-youngConjugate ω 0, 0, le_rfl, by simp⟩).mp
        (by rw [hbi]; linarith : ω ‖z‖ - 1 < sSup _)
    let k : ℕ := ⌊t / h₀⌋₊
    have hk_le : (k : ℝ) * h₀ ≤ t := (le_div_iff₀ hh₀).mp (Nat.floor_le (div_nonneg ht0 hh₀.le))
    have ht_lt : t < (k + 1 : ℝ) * h₀ := by
      simpa [add_mul] using (div_lt_iff₀ hh₀).mp (Nat.lt_floor_add_one (t / h₀))
    have hconj_le : youngConjugate ω ((k : ℝ) * h₀) ≤ youngConjugate ω t :=
      monotone_youngConjugate hω hk_le
    have harg_le : h₀⁻¹ * youngConjugate ω (k * h₀) - (k : ℝ) * Real.log ‖z‖ ≤
        h₀⁻¹ - h₀⁻¹ * ω ‖z‖ + Real.log ‖z‖ := by
      have hmul1 : Real.log ‖z‖ * t ≤ Real.log ‖z‖ * (k * h₀) + Real.log ‖z‖ * h₀ := by
        nlinarith [hs, ht_lt]
      have h1 : h₀⁻¹ * (Real.log ‖z‖ * (k * h₀) - youngConjugate ω (k * h₀)) =
          (k : ℝ) * Real.log ‖z‖ - h₀⁻¹ * youngConjugate ω (k * h₀) := by field_simp [hh₀.ne']
      have h2 : h₀⁻¹ * (ω ‖z‖ - 1 - Real.log ‖z‖ * h₀) = h₀⁻¹ * ω ‖z‖ - h₀⁻¹ - Real.log ‖z‖ := by
        field_simp [hh₀.ne']
      nlinarith [mul_le_mul_of_nonneg_left (by linarith : ω ‖z‖ - 1 - Real.log ‖z‖ * h₀ ≤
        Real.log ‖z‖ * (k * h₀) - youngConjugate ω (k * h₀)) (inv_pos.mpr hh₀).le]
    have hk_bd := hk_bound z hz_im k
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans_le hz_ge1
    have hpow_eq : (‖z‖ ^ k)⁻¹ = Real.exp (-(k : ℝ) * Real.log ‖z‖) := by
      rw [← Real.rpow_natCast ‖z‖ k, Real.rpow_def_of_pos hz_pos, ← Real.exp_neg]; congr 1; ring
    have hlog_bd : Real.log ‖z‖ ≤ (2 * h₀)⁻¹ * ω ‖z‖ := by
      have hr := hR₀ ‖z‖ ((le_max_left R₀ 1).trans hz_gt.le)
      rwa [Real.norm_of_nonneg hs, Real.norm_of_nonneg (hω.nonneg hz_pos.le)] at hr
    have hsplit_half : (2 * h₀)⁻¹ * ω ‖z‖ = h₀⁻¹ * ω ‖z‖ - (2 * h₀)⁻¹ * ω ‖z‖ := by
      field_simp [hh₀.ne']; ring
    have hfl_lt : ‖flTransform h z‖ ≤ C * Real.exp (h₀⁻¹) * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖) := by
      calc ‖flTransform h z‖
          = (‖z‖ ^ k)⁻¹ * (‖z‖ ^ k * ‖flTransform h z‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hz_pos k).ne', one_mul]
        _ ≤ (‖z‖ ^ k)⁻¹ * (C * Real.exp (h₀⁻¹ * youngConjugate ω (k * h₀))) := by gcongr
        _ = C * Real.exp (h₀⁻¹ * youngConjugate ω (k * h₀) - (k : ℝ) * Real.log ‖z‖) := by
            rw [hpow_eq, mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ C * Real.exp (h₀⁻¹ - h₀⁻¹ * ω ‖z‖ + Real.log ‖z‖) := by gcongr
        _ ≤ C * Real.exp (h₀⁻¹ - (2 * h₀)⁻¹ * ω ‖z‖) := by gcongr; linarith
        _ = C * Real.exp (h₀⁻¹) * Real.exp (-(2 * h₀)⁻¹ * ω ‖z‖) := by
            rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring
    exact hfl_lt.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg (inv_pos.mpr (mul_pos two_pos hh₀)).le
        (hω.nonneg (by positivity)))))
      (Real.exp_pos _).le)

end FourierLaplaceBMT

end Ultradifferentiable
