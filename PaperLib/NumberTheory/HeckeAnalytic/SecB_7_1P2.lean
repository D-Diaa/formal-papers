/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.Defs

import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.HeckeZeroFree
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.PerronOneLine
import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_1P2.ZetaZeroFree
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dirichlet Polynomials of `L'_f(s, χ) / L_f(s, χ)` on the `1`-Line

This module assembles the main analytic theorems for an arbitrary number field `K` and unitary
Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`), analyzing the boundary behavior on
`Re(s) = 1` of the truncated twisted von Mangoldt Dirichlet polynomials
`∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I) ^ s` (`twistedVonMangoldtDirichletPoly χ hχ x s`) as `x → ∞`
through endpoint-avoiding cutoffs `endpointAvoidingSet b = ℤ ∪ {x | b ≤ dist(x, ℤ)}`:

1. **Shifted Dedekind zeta case (`χ = ‖·‖^{-i t₀}`):** for any `t₀ : ℝ`, `b > 0`, and compact
   `K_im ⊆ ℝ \ {t₀}`, the remainder
   `f_x(s) = ∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I) ^ s -`
   `(-ζ'_K(s - i t₀) / ζ_K(s - i t₀) + x^{1 + i t₀ - s} / (1 + i t₀ - s))`
   is analytic on a neighborhood of `{1 + i t | t ≠ t₀}` and converges uniformly to `0` on
   `{1 + i t | t ∈ K_im}` as `x → ∞` along `atTop ⊓ 𝓟 (endpointAvoidingSet b)`.
2. **Removable-singularity extension and Mertens-type limit at `s = 1 + i t₀`:** decomposing
   `ζ'_K(s - i t₀) / ζ_K(s - i t₀) - x^{1 + i t₀ - s} / (1 + i t₀ - s)` via the regularized
   logarithmic derivative `H(s - i t₀)` and the entire polar kernel `polarKernelExt x (1 + i t₀) s`
   extends `f_x(s)` analytically across `s = 1 + i t₀`, yielding both the exact limit
   `∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I)^{1 + i t₀} - log x → -H(1)` as `x → ∞` (for all real `x → ∞`)
   and the `O(1)` asymptotic `∑_{N(I) ≤ x} Λ_K(I) / N(I) = log x + O(1)`.
3. **Non-norm-power unitary Hecke character case (`∀ t : ℝ, χ ≠ ‖·‖^{i t}`):** for any `b > 0`
   and compact `K_im ⊆ ℝ`, the remainder
   `f_x(s) = ∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I) ^ s + L'_f(s, χ) / L_f(s, χ)`
   is analytic on a zero-free neighborhood of `1 + i ℝ` and converges uniformly to `0` on
   `{1 + i t | t ∈ K_im}` as `x → ∞` along `atTop ⊓ 𝓟 (endpointAvoidingSet b)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom
axioms or megatheorems.

## Main declarations

* `LFunctions.normPow_neg_shift`
* `LFunctions.tendstoUniformlyOn_twistedVonMangoldtDirichletPoly_normPow_neg`
* `LFunctions.tendsto_twistedVonMangoldtDirichletPoly_normPow_neg_sub_log`
* `LFunctions.isBigO_twistedVonMangoldtDirichletPoly_one_sub_log`
* `LFunctions.tendstoUniformlyOn_twistedVonMangoldtDirichletPoly_of_not_normPow`
* `LFunctions.secB71_nonvacuity_rat`
-/

public noncomputable section

open Asymptotics Complex Filter IsDedekindDomain Metric NumberField Set Topology
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.LFunctions
open scoped BigOperators ComplexConjugate NumberField Real nonZeroDivisors

namespace LFunctions

attribute [local instance] Classical.propDecidable

section SecB71Main

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Perron + Contour Error Asymptotic Helpers -/

private lemma exists_perron_error_endpointAvoiding (b : ℝ) (hb : 0 < b) :
    ∃ C_p > (0 : ℝ), ∀ (f : IdealArithmeticFunction K),
      (∀ I, ‖f I‖ ≤ ‖(IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction K) I‖) →
      ∀ {s : ℂ}, s.re = 1 → ∀ {x c T : ℝ}, 2 ≤ x → 0 < c → c ≤ 1 → 1 ≤ T →
        x ∈ endpointAvoidingSet b →
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ u in -T..T, LSeries (TauCeti.normCoeff K f) (s + (c : ℂ) + u * Complex.I) *
              TauCeti.perronIntegrand x c u) -
          ∑ I ∈ TauCeti.idealsLE K x, f I / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℂ) ^ s‖ ≤
          C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
            Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) := by
  obtain ⟨C₁, hC₁_pos, hnonint⟩ := exists_perron_oneLine_error_nonint (K := K)
  obtain ⟨C₂, hC₂_pos, hnat⟩ := exists_perron_oneLine_error_natCast (K := K)
  set C_p : ℝ := max C₁ C₂
  refine ⟨C_p, lt_of_lt_of_le hC₁_pos (le_max_left _ _),
    fun f hf s hs x c T hx hc0 hc1 hT hx_mem ↦ ?_⟩
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hterm1 : 0 ≤ x ^ c / (T * c) := by positivity
  have hterm2 : 0 ≤ (Real.log x) ^ 2 / T := by positivity
  have hterm3 : 0 ≤ Real.log x / (T * b) := by positivity
  have hterm4 : 0 ≤ Real.log x / x := by positivity
  have hterm5 : 0 ≤ c * Real.log x / (T * x) := by positivity
  rcases mem_endpointAvoidingSet.mp hx_mem with ⟨m, rfl⟩ | hdist
  · have hm_nonneg : (0 : ℤ) ≤ m := by
      have : (0 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    lift m to ℕ using hm_nonneg
    have hm2 : 2 ≤ m := by exact_mod_cast hx
    have hbd := hnat f hf hs hm2 hc0 hc1 hT
    simp only [Int.cast_natCast] at hbd ⊢
    refine hbd.trans ?_
    calc C₂ * ((m : ℝ) ^ c / (T * c) + (Real.log m) ^ 2 / T +
          Real.log m / m + c * Real.log m / (T * m))
        ≤ C_p * ((m : ℝ) ^ c / (T * c) + (Real.log m) ^ 2 / T +
            Real.log m / m + c * Real.log m / (T * m)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ C_p * ((m : ℝ) ^ c / (T * c) + (Real.log m) ^ 2 / T +
            Real.log m / (T * b) + Real.log m / m + c * Real.log m / (T * m)) :=
          mul_le_mul_of_nonneg_left (by
            have : (0 : ℝ) ≤ Real.log (m : ℝ) / (T * b) := by positivity
            linarith) (lt_of_lt_of_le hC₁_pos (le_max_left _ _)).le
  · have hdist_pos : 0 < Real.distInt x := lt_of_lt_of_le hb hdist
    have hbd := hnonint f hf hs hx hc0 hc1 hT hdist_pos
    have hdiv_le : Real.log x / (T * Real.distInt x) ≤ Real.log x / (T * b) :=
      div_le_div_of_nonneg_left hlogx_nn (by positivity)
        (mul_le_mul_of_nonneg_left hdist hT_pos.le)
    refine hbd.trans ?_
    calc C₁ * (x ^ c / (T * c) + (Real.log x) ^ 2 / T + Real.log x / (T * Real.distInt x))
        ≤ C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T + Real.log x / (T * Real.distInt x)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
            Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (lt_of_lt_of_le hC₁_pos (le_max_left _ _)).le

/-- Decay limit combining the Perron error, horizontal side errors, and left-vertical
contour error for `c = 1 / log x`, `T = (log x) ^ 3`, and `δ = A_δ / log (T + B_0)`. -/
private lemma tendsto_secB71_error_zero {C_p b M_l M_h A_δ B_0 : ℝ}
    (hb : 0 < b) (hMl : 0 ≤ M_l) (hMh : 0 ≤ M_h) (hA : 0 < A_δ) (hB : 4 ≤ B_0) :
    Tendsto (fun x : ℝ ↦
      let c := (Real.log x)⁻¹
      let T := (Real.log x) ^ 3
      let δ := A_δ / Real.log (T + B_0)
      C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
        Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) +
      (M_l * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi +
      2 * ((M_h * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x)))
      atTop (𝓝 0) := by
  have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hlog_div_x : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [pow_one, one_mul, add_zero] using h
  -- Term 1: Perron error = O(1 / log x)
  have hperron_lim : Tendsto (fun x : ℝ ↦
      let c := (Real.log x)⁻¹
      let T := (Real.log x) ^ 3
      C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
        Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (Real.log x)⁻¹ / ((Real.log x) ^ 3 * (Real.log x)⁻¹))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun x : ℝ ↦ Real.exp 1 * ((Real.log x)⁻¹) ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_pow two_ne_zero] using (hlog_inv.pow 2).const_mul (Real.exp 1)
      refine hsq.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos hx
      have hxc : x ^ (Real.log x)⁻¹ = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (zero_lt_one.trans hx), mul_inv_cancel₀ hlog_pos.ne']
      rw [hxc]; field_simp [hlog_pos.ne']
    have h2 : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / (Real.log x) ^ 3) atTop (𝓝 0) := by
      refine hlog_inv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos hx
      field_simp [hlog_pos.ne']
    have h3 : Tendsto (fun x : ℝ ↦ Real.log x / ((Real.log x) ^ 3 * b)) atTop (𝓝 0) := by
      have h := (hlog_inv.pow 2).div_const b
      rw [zero_pow two_ne_zero, zero_div] at h
      refine h.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos hx
      field_simp [hlog_pos.ne', hb.ne']
    have h5 : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹ * Real.log x / ((Real.log x) ^ 3 * x))
        atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ ((Real.log x)⁻¹) ^ 3 * x⁻¹) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 3 ≠ 0), mul_zero] using
          (hlog_inv.pow 3).mul tendsto_inv_atTop_zero
      refine h.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos hx
      field_simp [hlog_pos.ne', (zero_lt_one.trans hx).ne']
    have hsum := (((h1.add h2).add h3).add hlog_div_x).add h5
    simpa only [add_zero, mul_zero] using hsum.const_mul C_p
  -- Term 3: Horizontal side error = O((log log x)^2 / (log x)^4) → 0
  have hhoriz_lim : Tendsto (fun x : ℝ ↦
      let c := (Real.log x)⁻¹
      let T := (Real.log x) ^ 3
      2 * ((M_h * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x)))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun x : ℝ ↦
        (16 * M_h * Real.exp 1 / Real.pi) * ((Real.log x)⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero, mul_zero] using
        (hlog_inv.pow 2).const_mul (16 * M_h * Real.exp 1 / Real.pi)
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with x hx
      have hlogx : 1 < Real.log x := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
      have hT_pos : 0 < (Real.log x) ^ 3 := by positivity
      positivity
    · filter_upwards [Filter.eventually_gt_atTop (Real.exp (max B_0 4))] with x hx
      have hlogx : max B_0 4 < Real.log x := by
        rw [← Real.log_exp (max B_0 4)]; exact Real.log_lt_log (Real.exp_pos _) hx
      have hlogx4 : 4 < Real.log x := lt_of_le_of_lt (le_max_right _ _) hlogx
      have hlogxB : B_0 < Real.log x := lt_of_le_of_lt (le_max_left _ _) hlogx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
      have hxc : x ^ (Real.log x)⁻¹ = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hx_pos, mul_inv_cancel₀ (by linarith)]
      have hTB_le : (Real.log x) ^ 3 + B_0 ≤ (Real.log x) ^ 4 := by
        have hsq : 16 ≤ (Real.log x) ^ 2 := by nlinarith
        have h3 : B_0 ≤ (Real.log x) ^ 3 := by nlinarith
        have h4 : (Real.log x) ^ 4 = (Real.log x) ^ 3 * Real.log x := by ring
        nlinarith
      have hlogTB_nn : 0 ≤ Real.log ((Real.log x) ^ 3 + B_0) :=
        Real.log_nonneg (by nlinarith [pow_pos (show 0 < Real.log x by linarith) 3])
      have hlogTB_le : Real.log ((Real.log x) ^ 3 + B_0) ≤ 4 * Real.log x := by
        calc Real.log ((Real.log x) ^ 3 + B_0)
            ≤ Real.log ((Real.log x) ^ 4) := Real.log_le_log (by positivity) hTB_le
          _ = 4 * Real.log (Real.log x) := by rw [Real.log_pow]; push_cast; rfl
          _ ≤ 4 * Real.log x := by
              have h1 : Real.log (Real.log x) ≤ Real.log x :=
                (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
              linarith
      dsimp only
      rw [hxc]
      have hsq : (Real.log ((Real.log x) ^ 3 + B_0)) ^ 2 ≤ (4 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ hlogTB_nn hlogTB_le 2
      have h1 : 2 * (M_h * (Real.log ((Real.log x) ^ 3 + B_0)) ^ 2 * Real.exp 1 /
          (2 * Real.pi * (Real.log x) ^ 3 * Real.log x)) ≤
          2 * (M_h * (4 * Real.log x) ^ 2 * Real.exp 1 /
            (2 * Real.pi * (Real.log x) ^ 3 * Real.log x)) := by gcongr
      refine h1.trans_eq ?_
      field_simp [Real.pi_ne_zero, show Real.log x ≠ 0 by linarith]
      ring
  -- Term 2: Left-vertical side error via `tendsto_pow_log_log_div_rpow_div_log_log_atTop`
  have hleft_lim : Tendsto (fun x : ℝ ↦
      let T := (Real.log x) ^ 3
      let δ := A_δ / Real.log (T + B_0)
      (M_l * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi)
      atTop (𝓝 0) := by
    set K_l : ℝ := 16 * M_l * (5 + Real.log (4 / A_δ + 1)) / Real.pi
    have hK_nn : 0 ≤ K_l := by
      have hlog_nn : 0 ≤ Real.log (4 / A_δ + 1) :=
        Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hA])
      positivity
    have hdom : Tendsto (fun x : ℝ ↦
        K_l * ((Real.log (Real.log x)) ^ 3 / x ^ ((A_δ / 4) / Real.log (Real.log x))))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_log_log_div_rpow_div_log_log_atTop (A := A_δ / 4)
          (by positivity) 3).const_mul K_l
    set M_x1 : ℝ := max (max B_0 16) (A_δ + 1)
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Filter.eventually_gt_atTop (Real.exp M_x1)] with x hx
      have hlogx : M_x1 < Real.log x := by
        rw [← Real.log_exp M_x1]; exact Real.log_lt_log (Real.exp_pos _) hx
      have hlogx16 : 16 < Real.log x :=
        lt_of_le_of_lt ((le_max_right B_0 16).trans (le_max_left _ _)) hlogx
      have hlogxA : A_δ + 1 < Real.log x := lt_of_le_of_lt (le_max_right _ _) hlogx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
      have hT_ge64 : 64 ≤ (Real.log x) ^ 3 := by
        have hsq : 256 ≤ (Real.log x) ^ 2 := by nlinarith
        nlinarith
      have hlogTB_ge1 : (1 : ℝ) ≤ Real.log ((Real.log x) ^ 3 + B_0) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((Real.log x) ^ 3 + B_0) :=
              Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
      have hlogTB_pos : 0 < Real.log ((Real.log x) ^ 3 + B_0) := by linarith
      have hδ_pos : 0 < A_δ / Real.log ((Real.log x) ^ 3 + B_0) := div_pos hA hlogTB_pos
      have hT_ge_δ : A_δ / Real.log ((Real.log x) ^ 3 + B_0) ≤ (Real.log x) ^ 3 := by
        rw [div_le_iff₀ hlogTB_pos]
        have h1 : A_δ ≤ (Real.log x) ^ 3 := by
          have : Real.log x ≤ (Real.log x) ^ 3 := by
            have hsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
            nlinarith
          linarith
        exact h1.trans (le_mul_of_one_le_right (by linarith) hlogTB_ge1)
      have hlogTδ_nn :
          0 ≤ Real.log ((Real.log x) ^ 3 / (A_δ / Real.log ((Real.log x) ^ 3 + B_0))) :=
        Real.log_nonneg ((one_le_div hδ_pos).mpr hT_ge_δ)
      dsimp only; positivity
    · filter_upwards [Filter.eventually_gt_atTop (Real.exp M_x1)] with x hx
      have hlogx : M_x1 < Real.log x := by
        rw [← Real.log_exp M_x1]; exact Real.log_lt_log (Real.exp_pos _) hx
      have hlogx16 : 16 < Real.log x :=
        lt_of_le_of_lt ((le_max_right B_0 16).trans (le_max_left _ _)) hlogx
      have hlogxB : B_0 < Real.log x :=
        lt_of_le_of_lt ((le_max_left B_0 16).trans (le_max_left _ _)) hlogx
      have hlogxA : A_δ + 1 < Real.log x := lt_of_le_of_lt (le_max_right _ _) hlogx
      have hx_pos : 0 < x := lt_trans (Real.exp_pos _) hx
      have hx_gt1 : 1 < x := by
        calc (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp M_x1 :=
              Real.exp_le_exp.mpr ((by norm_num : (1 : ℝ) ≤ 16).trans
                ((le_max_right B_0 16).trans (le_max_left _ _)))
          _ < x := hx
      have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.log x) := Real.log_le_log (Real.exp_pos 1)
              (by linarith [Real.exp_one_lt_three])
      have hT_ge64 : 64 ≤ (Real.log x) ^ 3 := by
        have hsq : 256 ≤ (Real.log x) ^ 2 := by nlinarith
        nlinarith
      have hTB_le : (Real.log x) ^ 3 + B_0 ≤ (Real.log x) ^ 4 := by
        have hsq : 256 ≤ (Real.log x) ^ 2 := by nlinarith
        have h3 : B_0 ≤ (Real.log x) ^ 3 := by nlinarith
        have h4 : (Real.log x) ^ 4 = (Real.log x) ^ 3 * Real.log x := by ring
        nlinarith
      have hlogTB_ge1 : (1 : ℝ) ≤ Real.log ((Real.log x) ^ 3 + B_0) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((Real.log x) ^ 3 + B_0) :=
              Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_three])
      have hlogTB_pos : 0 < Real.log ((Real.log x) ^ 3 + B_0) := by linarith
      have hlogTB_le : Real.log ((Real.log x) ^ 3 + B_0) ≤ 4 * Real.log (Real.log x) := by
        calc Real.log ((Real.log x) ^ 3 + B_0)
            ≤ Real.log ((Real.log x) ^ 4) := Real.log_le_log (by positivity) hTB_le
          _ = 4 * Real.log (Real.log x) := by rw [Real.log_pow]; push_cast; rfl
      set T : ℝ := (Real.log x) ^ 3
      set δ : ℝ := A_δ / Real.log (T + B_0)
      have hδ_pos : 0 < δ := div_pos hA hlogTB_pos
      have hδ_ge : (A_δ / 4) / Real.log (Real.log x) ≤ δ := by
        dsimp only [δ]
        rw [div_div, div_le_div_iff₀ (by positivity) hlogTB_pos]
        have : A_δ * Real.log (T + B_0) ≤ A_δ * (4 * Real.log (Real.log x)) :=
          mul_le_mul_of_nonneg_left hlogTB_le hA.le
        linarith
      have hxpow_le : x ^ (-δ) ≤ (x ^ ((A_δ / 4) / Real.log (Real.log x)))⁻¹ := by
        rw [Real.rpow_neg hx_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
          (Real.rpow_le_rpow_of_exponent_le hx_gt1.le hδ_ge)
      have hlogTδ_le :
          1 + Real.log (T / δ) ≤ (5 + Real.log (4 / A_δ + 1)) * Real.log (Real.log x) := by
        have hTδ_eq : T / δ = (Real.log x) ^ 3 * Real.log (T + B_0) / A_δ := by
          dsimp only [T, δ]; field_simp [hA.ne', hlogTB_pos.ne']
        have hTδ_le : T / δ ≤ (4 / A_δ + 1) * (Real.log x) ^ 4 := by
          rw [hTδ_eq]
          have hlog_le_x : Real.log (T + B_0) ≤ 4 * Real.log x := by
            have : Real.log (Real.log x) ≤ Real.log x :=
              (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
            linarith
          calc (Real.log x) ^ 3 * Real.log (T + B_0) / A_δ
              ≤ (Real.log x) ^ 3 * (4 * Real.log x) / A_δ := by gcongr
            _ = (4 / A_δ) * (Real.log x) ^ 4 := by ring
            _ ≤ (4 / A_δ + 1) * (Real.log x) ^ 4 := by
                gcongr; linarith
        have hlog_prod : Real.log (T / δ) ≤ Real.log (4 / A_δ + 1) + 4 * Real.log (Real.log x) := by
          calc Real.log (T / δ)
              ≤ Real.log ((4 / A_δ + 1) * (Real.log x) ^ 4) :=
                Real.log_le_log (div_pos (by positivity) hδ_pos) hTδ_le
            _ = Real.log (4 / A_δ + 1) + 4 * Real.log (Real.log x) := by
                rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
        have hlogA_nn : 0 ≤ Real.log (4 / A_δ + 1) :=
          Real.log_nonneg (by linarith [div_pos (by norm_num : (0 : ℝ) < 4) hA])
        have h4A : Real.log (4 / A_δ + 1) ≤ Real.log (4 / A_δ + 1) * Real.log (Real.log x) :=
          le_mul_of_one_le_right hlogA_nn hll_ge1
        linarith
      have hsq_le : (Real.log (T + B_0)) ^ 2 ≤ 16 * (Real.log (Real.log x)) ^ 2 := by
        calc (Real.log (T + B_0)) ^ 2 ≤ (4 * Real.log (Real.log x)) ^ 2 :=
              pow_le_pow_left₀ hlogTB_pos.le hlogTB_le 2
          _ = 16 * (Real.log (Real.log x)) ^ 2 := by ring
      have h1_nn : 0 ≤ 1 + Real.log (T / δ) := by
        have hT_ge_δ : δ ≤ T := by
          dsimp only [δ, T]
          rw [div_le_iff₀ hlogTB_pos]
          have h1 : A_δ ≤ (Real.log x) ^ 3 := by
            have : Real.log x ≤ (Real.log x) ^ 3 := by
              have hsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
              nlinarith
            linarith
          exact h1.trans (le_mul_of_one_le_right (by linarith) hlogTB_ge1)
        linarith [Real.log_nonneg ((one_le_div hδ_pos).mpr hT_ge_δ)]
      dsimp only
      calc (M_l * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi
          ≤ (M_l * (16 * (Real.log (Real.log x)) ^ 2)) *
              (x ^ ((A_δ / 4) / Real.log (Real.log x)))⁻¹ *
              ((5 + Real.log (4 / A_δ + 1)) * Real.log (Real.log x)) / Real.pi := by
            gcongr
        _ = K_l * ((Real.log (Real.log x)) ^ 3 / x ^ ((A_δ / 4) / Real.log (Real.log x))) := by
            dsimp only [K_l]; rw [div_eq_mul_inv]; ring
  simpa only [add_zero] using (hperron_lim.add hleft_lim).add hhoriz_lim

/-! ### 2. Case (1): Shifted Dedekind Zeta (`χ = ‖·‖^{-i t₀}`) -/

/-- Shifting the trivial character by `‖·‖^{-i t₀}` preserves unitarity (`shift = 0`). -/
theorem normPow_neg_shift (t₀ : ℝ) :
    (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))).shift = 0 := by
  have h1 := shift_mul_normPow_I_mul (K := K) (χ := 1) HeckeCharacter.shift_one (-t₀)
  rw [one_mul] at h1
  have hcast : Complex.I * ((-t₀ : ℝ) : ℂ) = -(Complex.I * (t₀ : ℂ)) := by push_cast; ring
  rwa [hcast] at h1

private lemma logDeriv_unitaryHeckeL_normPow_neg (t₀ : ℝ) (z : ℂ) :
    logDeriv (unitaryHeckeL (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
      (normPow_neg_shift t₀)) z = logDeriv (dedekindZetaC K) (z - Complex.I * t₀) := by
  have hfun : unitaryHeckeL (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
      (normPow_neg_shift t₀) = fun w ↦ dedekindZetaC K (w - Complex.I * t₀) :=
    funext fun w ↦ unitaryHeckeL_normPow_neg t₀ w
  rw [hfun, logDeriv_apply, logDeriv_apply, deriv_comp_sub_const]

/-- Core uniform quantitative estimate for `χ = ‖·‖^{-i t₀}` on any bounded set of imaginary parts
`t ∈ [-R, R]` with `t ≠ t₀`, yielding a bound completely independent of `|t - t₀|`! -/
private lemma exists_uniform_bound_normPow_neg (t₀ b R : ℝ) (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ (E : ℝ → ℝ), Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ x : ℝ in atTop, x ∈ endpointAvoidingSet b →
        ∀ t : ℝ, |t| ≤ R → t ≠ t₀ →
          ‖twistedVonMangoldtDirichletPoly (HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ))))
              (normPow_neg_shift t₀) x ((1 : ℂ) + (t : ℂ) * Complex.I) -
            (-logDeriv (dedekindZetaC K) (((1 : ℂ) + (t : ℂ) * Complex.I) - Complex.I * t₀) +
              (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - ((1 : ℂ) + (t : ℂ) * Complex.I)) /
                ((1 : ℂ) + Complex.I * t₀ - ((1 : ℂ) + (t : ℂ) * Complex.I)))‖ ≤ E x := by
  set χ := HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))
  have hχ : χ.shift = 0 := normPow_neg_shift t₀
  obtain ⟨C_p, hCp_pos, hperron⟩ := exists_perron_error_endpointAvoiding (K := K) b hb
  obtain ⟨C_zf, hCzf_pos, hCzf_le, hzf, hld_big⟩ :=
    exists_zero_free_and_logDeriv_bound_dedekindZetaC (K := K)
  obtain ⟨M_ld, hMld_pos, hMld⟩ := hld_big (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨H_reg, hH_an, hH_open, hH_eq⟩ :=
    exists_analyticOnNhd_logDeriv_dedekindZetaC_sub_inv_one_sub (K := K)
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  -- Bound `H_reg` on the compact rectangle `[1 - (1/2) * (C_zf / log 4), 2] × [-1, 1]`.
  set δ_box : ℝ := (1 / 2) * (C_zf / Real.log 4)
  have hδ_box_le : δ_box ≤ 1 / 8 := by
    have hlog4 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h1 : C_zf / Real.log 4 ≤ C_zf / Real.log 3 :=
      div_le_div_of_nonneg_left hCzf_pos.le (by linarith) hlog4
    dsimp only [δ_box]; linarith
  have hbox_sub : Set.Icc (1 - δ_box) 2 ×ℂ Set.Icc (-1 : ℝ) 1 ⊆
      {z : ℂ | 0 < z.re ∧ (z = 1 ∨ dedekindZetaC K z ≠ 0)} := by
    intro z ⟨⟨hre_lo, _⟩, him⟩
    refine ⟨by linarith, ?_⟩
    by_cases hz1 : z = 1
    · exact Or.inl hz1
    · refine Or.inr (hzf z ?_ hz1)
      have him_abs : |z.im| ≤ 1 := abs_le.mpr him
      have hlog_le : Real.log (|z.im| + 3) ≤ Real.log 4 :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) (by linarith)
      have hlog_pos : 0 < Real.log (|z.im| + 3) := Real.log_pos (by linarith [abs_nonneg z.im])
      have hdiv : C_zf / Real.log 4 ≤ C_zf / Real.log (|z.im| + 3) :=
        div_le_div_of_nonneg_left hCzf_pos.le hlog_pos hlog_le
      have hdiv_pos : 0 < C_zf / Real.log 4 :=
        div_pos hCzf_pos (Real.log_pos (by norm_num))
      dsimp only [δ_box] at hre_lo; linarith
  have hbox_comp : IsCompact (Set.Icc (1 - δ_box) 2 ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M_H0, hM_H0⟩ :=
    hbox_comp.exists_bound_of_continuousOn (hH_an.continuousOn.mono hbox_sub)
  set M_H : ℝ := max M_H0 0 + 1
  set A_δ : ℝ := (1 / 2) * C_zf
  have hA_pos : 0 < A_δ := by positivity
  set B_0 : ℝ := R + |t₀| + 4
  have hB0_ge4 : 4 ≤ B_0 := by dsimp only [B_0]; linarith [abs_nonneg t₀]
  set M_l : ℝ := M_ld + M_H + 1 / A_δ
  have hMl_nn : 0 ≤ M_l := by positivity
  set E : ℝ → ℝ := fun x ↦
    let c := (Real.log x)⁻¹
    let T := (Real.log x) ^ 3
    let δ := A_δ / Real.log (T + B_0)
    C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
      Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) +
    (M_l * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi +
    2 * ((M_ld * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x))
  refine ⟨E, tendsto_secB71_error_zero hb hMl_nn hMld_pos.le hA_pos hB0_ge4, ?_⟩
  set M_x0 : ℝ := max (R + |t₀| + 4) 4
  filter_upwards [Filter.eventually_gt_atTop (Real.exp M_x0)] with x hx hx_mem t ht ht0
  have hlogx : M_x0 < Real.log x := by
    rw [← Real.log_exp M_x0]; exact Real.log_lt_log (Real.exp_pos M_x0) hx
  have hlogx4 : 4 < Real.log x := lt_of_le_of_lt (le_max_right _ _) hlogx
  have hlogxR : R + |t₀| + 4 < Real.log x := lt_of_le_of_lt (le_max_left _ _) hlogx
  have hx2 : 2 ≤ x := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : Real.exp 1 ≤ Real.exp M_x0 :=
      Real.exp_le_exp.mpr ((by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _))
    linarith
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  set c : ℝ := (Real.log x)⁻¹
  have hc0 : 0 < c := inv_pos.mpr (by linarith)
  have hc1 : c ≤ 1 := by
    dsimp only [c]; rw [inv_le_one_iff₀]; right; linarith
  set T : ℝ := (Real.log x) ^ 3
  have hT_ge : R + |t₀| + 4 ≤ T := by
    have hsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
    have h3 : Real.log x ≤ (Real.log x) ^ 3 := by nlinarith
    linarith
  have hT1 : 1 ≤ T := by linarith [abs_nonneg t₀]
  have hT_pos : 0 < T := by linarith
  set δ : ℝ := A_δ / Real.log (T + B_0)
  have hlogTB_ge1 : (1 : ℝ) ≤ Real.log (T + B_0) := by
    have h4 : (4 : ℝ) ≤ T + B_0 := by linarith
    calc (1 : ℝ) ≤ Real.log 3 := hlog3_ge1
      _ ≤ Real.log (T + B_0) := Real.log_le_log (by norm_num) (by linarith)
  have hδ_pos : 0 < δ := div_pos hA_pos (by linarith)
  have hδ_le_box : δ ≤ δ_box := by
    dsimp only [δ, δ_box, A_δ]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hCzf_pos.le (Real.log_pos (by norm_num))
        (Real.log_le_log (by norm_num) (by linarith))) (by norm_num)
  have hδ_le_T : δ ≤ T := by linarith
  set s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  set F : ℂ → ℂ := fun w ↦ -logDeriv (dedekindZetaC K) (s - Complex.I * t₀ + w)
  set w₀ : ℂ := (1 : ℂ) + Complex.I * t₀ - s
  have hw₀_re : w₀.re = 0 := by simp [w₀, s]
  have hw₀_im : w₀.im = t₀ - t := by simp [w₀, s]
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; rw [hw₀_im, Complex.zero_im] at this; exact ht0 (by linarith)
  -- Step 1: Identify the Perron vertical integral on `Re w = c`.
  have hPerron_eq :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ u in -T..T, LSeries (TauCeti.normCoeff K (twistedVonMangoldt χ hχ))
            (s + (c : ℂ) + u * Complex.I) * TauCeti.perronIntegrand x c u) =
        perronRectVerticalIntegral F x c T := by
    rw [perronRectVerticalIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hre_gt1 : 1 < (s + (c : ℂ) + u * Complex.I).re := by
      simp [s]; linarith
    rw [LSeries_normCoeff_twistedVonMangoldt_eq_neg_logDeriv_unitaryHeckeL χ hχ hre_gt1,
      logDeriv_unitaryHeckeL_normPow_neg]
    have harg : s + (c : ℂ) + (u : ℂ) * Complex.I - Complex.I * t₀ =
        s - Complex.I * t₀ + ((c : ℂ) + (u : ℂ) * Complex.I) := by ring
    dsimp only [F]; rw [harg]
  have hPerron_bd :
      ‖perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s‖ ≤
        C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
          Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) := by
    rw [← hPerron_eq, twistedVonMangoldtDirichletPoly_def]
    exact hperron (twistedVonMangoldt χ hχ) (norm_twistedVonMangoldt_le_vonMangoldt χ hχ)
      hs_re hx2 hc0 hc1 hT1 hx_mem
  -- Step 2: Shift the contour across `w = 0` and `w = w₀` via `perron_rect_shift_two_poles`.
  have hrect_info : ∀ w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T,
      let z := s - Complex.I * t₀ + w
      1 - (1 / 2) * (C_zf / Real.log (|z.im| + 3)) ≤ z.re ∧ z.re ≤ 2 ∧
      |z.im| + 3 ≤ T + B_0 ∧ 0 < z.re ∧ (z = 1 ∨ dedekindZetaC K z ≠ 0) := by
    intro w hw
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
    have hw_re : -δ ≤ w.re ∧ w.re ≤ c := hw.1
    have hw_im : -T ≤ w.im ∧ w.im ≤ T := hw.2
    set z : ℂ := s - Complex.I * t₀ + w
    have hz_re : z.re = 1 + w.re := by simp [z, s]
    have hz_im : z.im = t - t₀ + w.im := by simp [z, s]
    have hz_im_abs : |z.im| ≤ T + R + |t₀| := by
      rw [hz_im]
      have h1 : |t - t₀ + w.im| ≤ |t - t₀| + |w.im| := abs_add_le _ _
      have h2 : |t - t₀| ≤ |t| + |t₀| := abs_sub t t₀
      have h3 : |w.im| ≤ T := abs_le.mpr hw_im
      linarith
    have hz_im3 : |z.im| + 3 ≤ T + B_0 := by dsimp only [B_0]; linarith
    have hlog_le : Real.log (|z.im| + 3) ≤ Real.log (T + B_0) :=
      Real.log_le_log (by linarith [abs_nonneg z.im]) hz_im3
    have hδ_le_zf : δ ≤ (1 / 2) * (C_zf / Real.log (|z.im| + 3)) := by
      dsimp only [δ, A_δ]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hCzf_pos.le
          (Real.log_pos (by linarith [abs_nonneg z.im])) hlog_le)
        (by norm_num)
    have hzf_half_lt : (1 / 2) * (C_zf / Real.log (|z.im| + 3)) < C_zf / Real.log (|z.im| + 3) := by
      have hpos : 0 < C_zf / Real.log (|z.im| + 3) :=
        div_pos hCzf_pos (Real.log_pos (by linarith [abs_nonneg z.im]))
      linarith
    have hre_lo : 1 - (1 / 2) * (C_zf / Real.log (|z.im| + 3)) ≤ z.re := by linarith
    have hre_pos : 0 < z.re := by linarith
    refine ⟨hre_lo, by linarith, hz_im3, hre_pos, ?_⟩
    by_cases hz1 : z = 1
    · exact Or.inl hz1
    · exact Or.inr (hzf z (by linarith) hz1)
  set Hw : ℂ → ℂ := fun w ↦ -H_reg (s - Complex.I * t₀ + w)
  have hHw_diff : DifferentiableOn ℂ Hw (Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T) := fun w hw ↦ by
    obtain ⟨_, _, _, hz_pos, hz_nz⟩ := hrect_info w hw
    have han := (hH_an (s - Complex.I * t₀ + w) ⟨hz_pos, hz_nz⟩).differentiableAt
    exact ((han.comp w (differentiableAt_id.const_add (s - Complex.I * t₀))).neg)
      |>.differentiableWithinAt
  have hF_split : ∀ w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T, w ≠ w₀ →
      F w = Hw w + (w - w₀)⁻¹ := fun w hw hne ↦ by
    obtain ⟨_, _, _, hz_pos, hz_nz⟩ := hrect_info w hw
    set z : ℂ := s - Complex.I * t₀ + w
    have hz_ne1 : z ≠ 1 := fun h1 ↦ hne (by
      have : w = (1 : ℂ) + Complex.I * t₀ - s := by linear_combination h1
      exact this)
    have hζ_ne : dedekindZetaC K z ≠ 0 := hz_nz.resolve_left hz_ne1
    have hH := hH_eq z hz_pos hz_ne1 hζ_ne
    have hsub_eq : (1 : ℂ) - z = -(w - w₀) := by dsimp only [z, w₀]; ring
    dsimp only [F, Hw]
    rw [hH, hsub_eq, one_div, inv_neg]; ring
  have hw₀_im_lo : -T < w₀.im := by
    rw [hw₀_im]; have := (abs_le.mp ht).2; have := (abs_le.mp (le_refl |t₀|)).1; linarith
  have hw₀_im_hi : w₀.im < T := by
    rw [hw₀_im]; have := (abs_le.mp ht).1; have := (abs_le.mp (le_refl |t₀|)).2; linarith
  have hshift := perron_rect_shift_two_poles hδ_pos hc0 hT_pos hx_pos
    (by rw [hw₀_re]; linarith) (by rw [hw₀_re]; linarith) hw₀_im_lo hw₀_im_hi hw₀_ne
    hHw_diff hF_split
  -- Step 3: Bound the left vertical integral (`Re w = -δ`) uniformly in `t ∈ [-R, R]`.
  have hleft_bd : ‖perronRectVerticalIntegral F x (-δ) T‖ ≤
      (M_l * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi := by
    refine norm_perronRectVerticalIntegral_neg_le hδ_pos hδ_le_T (by linarith) (by positivity)
      fun u hu ↦ ?_
    set w : ℂ := ((-δ : ℝ) : ℂ) + (u : ℂ) * Complex.I
    have hw_re : w.re = -δ := by simp [w]
    have hw_im : w.im = u := by simp [w]
    have hw_mem : w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact ⟨⟨by rw [hw_re], by rw [hw_re]; linarith⟩, ⟨by rw [hw_im]; exact hu.1,
        by rw [hw_im]; exact hu.2⟩⟩
    obtain ⟨hre_lo, hre_hi, him3, hz_pos, hz_nz⟩ := hrect_info w hw_mem
    set z : ℂ := s - Complex.I * t₀ + w
    have hz_re : z.re = 1 - δ := by simp [z, hw_re, s]; ring
    have hz_ne1 : z ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.re h1; rw [hz_re, Complex.one_re] at this; linarith
    have hz_eq : s - Complex.I * t₀ + w = z := rfl
    dsimp only [F]
    rw [← Complex.ofReal_neg, show ((-δ : ℝ) : ℂ) + (u : ℂ) * Complex.I = w from rfl,
      hz_eq, norm_neg]
    rcases le_or_gt (1 : ℝ) |z.im| with hzim1 | hzim_lt1
    · have h1 := hMld z hre_lo hzim1
      have hlog_nn : 0 ≤ Real.log (|z.im| + 3) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      have hlog_le : Real.log (|z.im| + 3) ≤ Real.log (T + B_0) :=
        Real.log_le_log (by linarith [abs_nonneg z.im]) him3
      have hMl_ge : M_ld ≤ M_l := by
        dsimp only [M_l]
        have hMH_nn : 0 ≤ M_H := by dsimp only [M_H]; linarith [le_max_right M_H0 0]
        have hAinv : 0 < 1 / A_δ := div_pos zero_lt_one hA_pos
        linarith
      calc ‖logDeriv (dedekindZetaC K) z‖
          ≤ M_ld * (Real.log (|z.im| + 3)) ^ 2 := h1
        _ ≤ M_ld * (Real.log (T + B_0)) ^ 2 := by gcongr
        _ ≤ M_l * (Real.log (T + B_0)) ^ 2 := by gcongr
    · have hζ_ne : dedekindZetaC K z ≠ 0 := hz_nz.resolve_left hz_ne1
      have hH := hH_eq z hz_pos hz_ne1 hζ_ne
      have hld_eq : logDeriv (dedekindZetaC K) z = H_reg z + 1 / (1 - z) := by
        linear_combination -hH
      have hz_box : z ∈ Set.Icc (1 - δ_box) 2 ×ℂ Set.Icc (-1 : ℝ) 1 :=
        ⟨⟨by linarith, hre_hi⟩, abs_le.mp hzim_lt1.le⟩
      have hHz_le : ‖H_reg z‖ ≤ M_H := by
        have := hM_H0 z hz_box; dsimp only [M_H]; linarith [le_max_left M_H0 0]
      have hinv_le : ‖(1 : ℂ) / (1 - z)‖ ≤ (1 / A_δ) * Real.log (T + B_0) := by
        have hre_sub : δ ≤ ‖(1 : ℂ) - z‖ := by
          have h1 := Complex.abs_re_le_norm ((1 : ℂ) - z)
          have h2 : ((1 : ℂ) - z).re = δ := by simp [hz_re]
          rw [h2, abs_of_pos hδ_pos] at h1; exact h1
        rw [norm_div, norm_one]
        calc (1 : ℝ) / ‖(1 : ℂ) - z‖ ≤ 1 / δ := div_le_div_of_nonneg_left zero_le_one hδ_pos hre_sub
          _ = (1 / A_δ) * Real.log (T + B_0) := by
              have hδ_def : δ = A_δ / Real.log (T + B_0) := rfl
              rw [hδ_def]; field_simp [hA_pos.ne', show Real.log (T + B_0) ≠ 0 by linarith]
      have hlog_sq_ge : Real.log (T + B_0) ≤ (Real.log (T + B_0)) ^ 2 := by
        simpa only [sq] using le_mul_of_one_le_right (zero_le_one.trans hlogTB_ge1) hlogTB_ge1
      have hlog_sq_ge1 : (1 : ℝ) ≤ (Real.log (T + B_0)) ^ 2 :=
        one_le_pow₀ hlogTB_ge1
      have hMH_nn : 0 ≤ M_H := by
        dsimp only [M_H]
        linarith [le_max_right M_H0 0]
      have hMl_ge : M_H + 1 / A_δ ≤ M_l := by
        dsimp only [M_l]
        linarith [hMld_pos]
      rw [hld_eq]
      calc ‖H_reg z + 1 / (1 - z)‖ ≤ ‖H_reg z‖ + ‖(1 : ℂ) / (1 - z)‖ := norm_add_le _ _
        _ ≤ M_H + (1 / A_δ) * Real.log (T + B_0) := add_le_add hHz_le hinv_le
        _ ≤ M_H * (Real.log (T + B_0)) ^ 2 + (1 / A_δ) * (Real.log (T + B_0)) ^ 2 :=
            add_le_add (le_mul_of_one_le_right hMH_nn hlog_sq_ge1)
              (mul_le_mul_of_nonneg_left hlog_sq_ge (div_nonneg zero_le_one hA_pos.le))
        _ = (M_H + 1 / A_δ) * (Real.log (T + B_0)) ^ 2 := by ring
        _ ≤ M_l * (Real.log (T + B_0)) ^ 2 :=
            mul_le_mul_of_nonneg_right hMl_ge (sq_nonneg _)
  -- Step 4: Bound the top and bottom horizontal integrals (`Im w = ±T`).
  have hhoriz_bd (y : ℝ) (hy : |y| = T) :
      ‖perronRectHorizontalIntegral F x (-δ) c y‖ ≤
        (M_ld * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x) := by
    have hhy_pos : 0 < |y| := by rw [hy]; exact hT_pos
    have hbd := norm_perronRectHorizontalIntegral_le (F := F) (x := x) (δ := δ) (c := c) (y := y)
      (M := M_ld * (Real.log (T + B_0)) ^ 2) hδ_pos hc0 hhy_pos hx1 (by positivity) fun σ hσ ↦ ?_
    · rwa [hy] at hbd
    set w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hw_re : w.re = σ := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hw_mem : w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      exact ⟨⟨by rw [hw_re]; exact hσ.1, by rw [hw_re]; exact hσ.2⟩,
        by change w.im ∈ Set.Icc (-T) T; rw [hw_im]; exact abs_le.mp hy.le⟩
    obtain ⟨hre_lo, _, him3, _, _⟩ := hrect_info w hw_mem
    set z : ℂ := s - Complex.I * t₀ + w
    have hzim1 : 1 ≤ |z.im| := by
      have hz_im : z.im = y + (t - t₀) := by simp [z, hw_im, s]; ring
      rw [hz_im]
      have h1 : |y| - |t - t₀| ≤ |y + (t - t₀)| := by
        have := abs_sub_abs_le_abs_sub y (-(t - t₀))
        rwa [sub_neg_eq_add, abs_neg] at this
      have h2 : |t - t₀| ≤ R + |t₀| := (abs_sub t t₀).trans (by linarith)
      linarith
    dsimp only [F]; rw [norm_neg]
    calc ‖logDeriv (dedekindZetaC K) z‖
        ≤ M_ld * (Real.log (|z.im| + 3)) ^ 2 := hMld z hre_lo hzim1
      _ ≤ M_ld * (Real.log (T + B_0)) ^ 2 := by
          have hlog_nn : 0 ≤ Real.log (|z.im| + 3) :=
            Real.log_nonneg (by linarith [abs_nonneg z.im])
          have hlog_le : Real.log (|z.im| + 3) ≤ Real.log (T + B_0) :=
            Real.log_le_log (by linarith [abs_nonneg z.im]) him3
          gcongr
  have htop := hhoriz_bd T (abs_of_pos hT_pos)
  have hbot := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos hT_pos])
  -- Step 5: Combine Perron error + contour shift + side bounds via the triangle inequality.
  have hF0 : F 0 = -logDeriv (dedekindZetaC K) (s - Complex.I * t₀) := by simp [F]
  have hident :
      twistedVonMangoldtDirichletPoly χ hχ x s -
        (-logDeriv (dedekindZetaC K) (s - Complex.I * t₀) + (x : ℂ) ^ w₀ / w₀) =
      -(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
        perronRectVerticalIntegral F x (-δ) T +
        perronRectHorizontalIntegral F x (-δ) c T -
        perronRectHorizontalIntegral F x (-δ) c (-T) := by
    rw [← hF0]
    linear_combination hshift
  rw [hident]
  have htri1 :
      ‖-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
        perronRectVerticalIntegral F x (-δ) T +
        perronRectHorizontalIntegral F x (-δ) c T -
        perronRectHorizontalIntegral F x (-δ) c (-T)‖ ≤
      ‖perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s‖ +
        ‖perronRectVerticalIntegral F x (-δ) T‖ +
        ‖perronRectHorizontalIntegral F x (-δ) c T‖ +
        ‖perronRectHorizontalIntegral F x (-δ) c (-T)‖ := by
    have h1 := norm_sub_le
      (-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
        perronRectVerticalIntegral F x (-δ) T + perronRectHorizontalIntegral F x (-δ) c T)
      (perronRectHorizontalIntegral F x (-δ) c (-T))
    have h2 := norm_add_le
      (-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
        perronRectVerticalIntegral F x (-δ) T)
      (perronRectHorizontalIntegral F x (-δ) c T)
    have h3 := norm_add_le
      (-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s))
      (perronRectVerticalIntegral F x (-δ) T)
    rw [norm_neg] at h3
    linarith
  have hE_eq : E x =
      C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
        Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) +
      (M_l * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi +
      2 * ((M_ld * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x)) := rfl
  rw [hE_eq]
  linarith [htri1, hPerron_bd, hleft_bd, htop, hbot]

/-- **Shifted Dedekind zeta case (`χ = ‖·‖^{-i t₀}`):** for any number field `K`, any `t₀ : ℝ`,
any `b > 0`, and any compact subset `K_im ⊆ ℝ \ {t₀}`, let `χ := normPow K (-(I * t₀))` and
`f_x(s) := ∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I)^s -`
`(-ζ'_K(s - i t₀)/ζ_K(s - i t₀) + x^{1 + i t₀ - s}/(1 + i t₀ - s))`.
Then:
1. for every `x > 0`, `f_x` is complex-analytic at every point `1 + i t` with `t ≠ t₀`;
2. `f_x(1 + i t) → 0` uniformly for `t ∈ K_im` as `x → ∞` through `endpointAvoidingSet b`. -/
theorem tendstoUniformlyOn_twistedVonMangoldtDirichletPoly_normPow_neg
    (t₀ : ℝ) {b : ℝ} (hb : 0 < b) {K_im : Set ℝ} (hK : IsCompact K_im) (ht₀ : t₀ ∉ K_im) :
    let χ := HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))
    let hχ : χ.shift = 0 := normPow_neg_shift t₀
    let rem : ℝ → ℂ → ℂ := fun x s ↦
      twistedVonMangoldtDirichletPoly χ hχ x s -
        (-logDeriv (dedekindZetaC K) (s - Complex.I * t₀) +
          (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - s) / ((1 : ℂ) + Complex.I * t₀ - s))
    (∀ x : ℝ, 0 < x → AnalyticOnNhd ℂ (rem x) {s : ℂ | s.re = 1 ∧ s.im ≠ t₀}) ∧
    TendstoUniformlyOn (fun (x : ℝ) (t : ℝ) ↦ rem x ((1 : ℂ) + (t : ℂ) * Complex.I))
      (fun _ ↦ (0 : ℂ)) (atTop ⊓ 𝓟 (endpointAvoidingSet b)) K_im := by
  intro χ hχ rem
  refine ⟨fun x hx s ⟨hs_re, hs_im⟩ ↦ ?_, ?_⟩
  · have hpoly := analyticOnNhd_twistedVonMangoldtDirichletPoly χ hχ x (S := Set.univ) s
      (Set.mem_univ s)
    have hshift_re : 0 < (s - Complex.I * t₀).re := by simp [hs_re]
    have hshift_ne1 : s - Complex.I * t₀ ≠ 1 := fun h1 ↦ by
      have := congrArg Complex.im h1; simp at this; exact hs_im (by linarith)
    have hζ_an : AnalyticAt ℂ (dedekindZetaC K) (s - Complex.I * t₀) :=
      analyticAt_dedekindZetaC_of_re_pos hshift_re hshift_ne1
    have hζ_ne : dedekindZetaC K (s - Complex.I * t₀) ≠ 0 :=
      dedekindZetaC_ne_zero_of_one_le_re (by simp [hs_re]) hshift_ne1
    have hld_an : AnalyticAt ℂ (fun z : ℂ ↦ logDeriv (dedekindZetaC K) (z - Complex.I * t₀)) s := by
      have hcomp : AnalyticAt ℂ (fun z : ℂ ↦ deriv (dedekindZetaC K) (z - Complex.I * t₀) /
          dedekindZetaC K (z - Complex.I * t₀)) s :=
        (hζ_an.deriv.comp (f := fun z : ℂ ↦ z - Complex.I * t₀)
          (analyticAt_id.sub analyticAt_const)).div
          (hζ_an.comp (f := fun z : ℂ ↦ z - Complex.I * t₀)
            (analyticAt_id.sub analyticAt_const)) hζ_ne
      exact hcomp.congr (Filter.Eventually.of_forall fun z ↦ (logDeriv_apply _ _).symm)
    have hdenom_ne : (1 : ℂ) + Complex.I * t₀ - s ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp at this; exact hs_im (by linarith)
    have hcpow_an' : AnalyticAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - z)) s := by
      have hdiff : Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - z)) :=
        fun z ↦ ((differentiableAt_const _).sub differentiableAt_id).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      exact hdiff.analyticAt s
    have hpol_an : AnalyticAt ℂ (fun z : ℂ ↦
        (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - z) / ((1 : ℂ) + Complex.I * t₀ - z)) s :=
      hcpow_an'.div (analyticAt_const.sub analyticAt_id) hdenom_ne
    exact hpoly.sub (hld_an.neg.add hpol_an)
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set R₀ : ℝ := max R 0
    have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
    obtain ⟨E, hE_lim, hE_bd⟩ := exists_uniform_bound_normPow_neg (K := K) t₀ b R₀ hb hR₀_nn
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hE_lt : ∀ᶠ x in atTop, E x < ε := hE_lim.eventually (Iio_mem_nhds hε)
    rw [Filter.eventually_inf_principal]
    filter_upwards [hE_bd, hE_lt] with x hx_bd hx_lt hx_mem t ht
    have ht_le : |t| ≤ R₀ := by
      have := hR ht
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact this.trans (le_max_left R 0)
    have ht_ne : t ≠ t₀ := fun h ↦ ht₀ (h ▸ ht)
    rw [dist_eq_norm, zero_sub, norm_neg]
    exact lt_of_le_of_lt (hx_bd hx_mem t ht_le ht_ne) hx_lt

/-! ### 3. Case (1'): Removable Singularity and Limit at `s = 1 + i t₀` -/

/-- **Removable-singularity extension and limit at `s = 1 + i t₀`:** extending the remainder of
the shifted Dedekind zeta case continuously across `s = 1 + i t₀` via `polarKernelExt` and the
regularized logarithmic derivative `H` yields the exact asymptotic limit
`∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I)^{1 + i t₀} - log x → -H(1)` as `x → ∞` (for all real `x → ∞`). -/
theorem tendsto_twistedVonMangoldtDirichletPoly_normPow_neg_sub_log (t₀ : ℝ) :
    let χ := HeckeCharacter.normPow K (-(Complex.I * (t₀ : ℂ)))
    let hχ : χ.shift = 0 := normPow_neg_shift t₀
    ∃ (H : ℂ → ℂ),
      AnalyticOnNhd ℂ H {s : ℂ | 0 < s.re ∧ (s = 1 ∨ dedekindZetaC K s ≠ 0)} ∧
      (∀ s : ℂ, 0 < s.re → s ≠ 1 → dedekindZetaC K s ≠ 0 →
        H s = logDeriv (dedekindZetaC K) s - 1 / (1 - s)) ∧
      (∀ x : ℝ, 0 < x → ∀ s : ℂ, 0 < (s - Complex.I * t₀).re →
        s ≠ (1 : ℂ) + Complex.I * t₀ → dedekindZetaC K (s - Complex.I * t₀) ≠ 0 →
        -logDeriv (dedekindZetaC K) (s - Complex.I * t₀) +
            (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - s) / ((1 : ℂ) + Complex.I * t₀ - s) =
          -H (s - Complex.I * t₀) - polarKernelExt x ((1 : ℂ) + Complex.I * t₀) s) ∧
      Tendsto (fun x : ℝ ↦
        twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + Complex.I * t₀) - (Real.log x : ℂ))
        atTop (𝓝 (-H 1)) := by
  intro χ hχ
  obtain ⟨H, hH_an, -, hH_eq⟩ :=
    exists_analyticOnNhd_logDeriv_dedekindZetaC_sub_inv_one_sub (K := K)
  have hdecomp : ∀ x : ℝ, 0 < x → ∀ s : ℂ, 0 < (s - Complex.I * t₀).re →
      s ≠ (1 : ℂ) + Complex.I * t₀ → dedekindZetaC K (s - Complex.I * t₀) ≠ 0 →
      -logDeriv (dedekindZetaC K) (s - Complex.I * t₀) +
          (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - s) / ((1 : ℂ) + Complex.I * t₀ - s) =
        -H (s - Complex.I * t₀) - polarKernelExt x ((1 : ℂ) + Complex.I * t₀) s := by
    intro x _ s hre hne hζ
    have hne1 : s - Complex.I * t₀ ≠ 1 := fun h1 ↦ hne (by linear_combination h1)
    have hH := hH_eq (s - Complex.I * t₀) hre hne1 hζ
    rw [polarKernelExt_of_ne x hne, hH]
    have hsub : (1 : ℂ) - (s - Complex.I * t₀) = (1 : ℂ) + Complex.I * t₀ - s := by ring
    rw [hsub]
    have hd : (1 : ℂ) + Complex.I * t₀ - s ≠ 0 := sub_ne_zero.mpr hne.symm
    field_simp [hd]; ring
  refine ⟨H, hH_an, hH_eq, hdecomp, ?_⟩
  -- Obtain the `t`-uniform bound near `t₀` along `endpointAvoidingSet (1 / 2)`:
  set R : ℝ := |t₀| + 1
  obtain ⟨E, hE_lim, hE_bd⟩ := exists_uniform_bound_normPow_neg (K := K) t₀ (1 / 2) R
    (by norm_num) (by positivity)
  -- Bound the remainder at `s = 1 + i t₀` on `endpointAvoidingSet (1 / 2)` by taking `t → t₀`:
  -- using continuity of `twistedVonMangoldtDirichletPoly`, `H`, and `polarKernelExt`!
  have hbound_at_t0 : ∀ᶠ x : ℝ in atTop, x ∈ endpointAvoidingSet (1 / 2) →
      ‖twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + Complex.I * t₀) -
        ((Real.log x : ℂ) - H 1)‖ ≤ E x := by
    filter_upwards [hE_bd, Filter.eventually_gt_atTop (0 : ℝ)] with x hx_bd hx_pos hx_mem
    let g : ℝ → ℂ := fun t ↦
      twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + (t : ℂ) * Complex.I) -
        (-H (((1 : ℂ) + (t : ℂ) * Complex.I) - Complex.I * t₀) -
          polarKernelExt x ((1 : ℂ) + Complex.I * t₀) ((1 : ℂ) + (t : ℂ) * Complex.I))
    have hg_cont : ContinuousAt g t₀ := by
      have hline : Continuous (fun t : ℝ ↦ (1 : ℂ) + (t : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h1 : ContinuousAt (fun t : ℝ ↦
          twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + (t : ℂ) * Complex.I)) t₀ :=
        ((differentiable_twistedVonMangoldtDirichletPoly χ hχ x).continuous.comp hline).continuousAt
      have h2 : ContinuousAt (fun t : ℝ ↦
          H (((1 : ℂ) + (t : ℂ) * Complex.I) - Complex.I * t₀)) t₀ := by
        have hval : ((1 : ℂ) + (t₀ : ℂ) * Complex.I) - Complex.I * t₀ = 1 := by ring
        have hHat : ContinuousAt H (((1 : ℂ) + (t₀ : ℂ) * Complex.I) - Complex.I * t₀) := by
          rw [hval]; exact (hH_an 1 ⟨by simp, Or.inl rfl⟩).continuousAt
        exact ContinuousAt.comp (f := fun t : ℝ ↦ ((1 : ℂ) + (t : ℂ) * Complex.I) - Complex.I * t₀)
          hHat (hline.sub continuous_const).continuousAt
      have h3 : ContinuousAt (fun t : ℝ ↦
          polarKernelExt x ((1 : ℂ) + Complex.I * t₀) ((1 : ℂ) + (t : ℂ) * Complex.I)) t₀ :=
        ((differentiable_polarKernelExt hx_pos _).continuous.comp hline).continuousAt
      exact h1.sub (h2.neg.sub h3)
    have hgt0 : g t₀ =
        twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + Complex.I * t₀) -
          ((Real.log x : ℂ) - H 1) := by
      have harg1 : (1 : ℂ) + (t₀ : ℂ) * Complex.I = (1 : ℂ) + Complex.I * t₀ := by ring
      have harg2 : ((1 : ℂ) + (t₀ : ℂ) * Complex.I) - Complex.I * t₀ = 1 := by ring
      dsimp only [g]
      rw [harg2, harg1, polarKernelExt_self hx_pos]
      ring
    rw [← hgt0]
    -- Sequence `t_k = t₀ + 1 / (k + 2)` converging to `t₀` with `|t_k| ≤ R` and `t_k ≠ t₀`:
    have hseq_lim : Tendsto (fun k : ℕ ↦ t₀ + ((k : ℝ) + 2)⁻¹) atTop (𝓝 t₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using tendsto_const_nhds.add h0
    have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖g (t₀ + ((k : ℝ) + 2)⁻¹)‖) atTop (𝓝 ‖g t₀‖) :=
      (hg_cont.norm.tendsto).comp hseq_lim
    refine le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun k ↦ ?_)
    set tk : ℝ := t₀ + ((k : ℝ) + 2)⁻¹
    have htk_ne : tk ≠ t₀ := by
      dsimp only [tk]
      have : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
      linarith
    have htk_R : |tk| ≤ R := by
      dsimp only [tk, R]
      have hinv_le : ((k : ℝ) + 2)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]
      have htri := abs_add_le t₀ ((k : ℝ) + 2)⁻¹
      have hpos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ :=
        inv_pos.mpr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))])
      rw [abs_of_pos hpos] at htri
      linarith
    have hsk_ne : (1 : ℂ) + (tk : ℂ) * Complex.I ≠ (1 : ℂ) + Complex.I * t₀ := fun h ↦ by
      have him := congrArg Complex.im h
      simp only [add_im, one_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
        add_zero, zero_add, one_mul] at him
      exact htk_ne him
    have hsk_ne1 : ((1 : ℂ) + (tk : ℂ) * Complex.I) - Complex.I * t₀ ≠ 1 := fun h ↦
      hsk_ne (by linear_combination h)
    have hζ_ne : dedekindZetaC K (((1 : ℂ) + (tk : ℂ) * Complex.I) - Complex.I * t₀) ≠ 0 :=
      dedekindZetaC_ne_zero_of_one_le_re (by simp) hsk_ne1
    have hgd := hdecomp x hx_pos ((1 : ℂ) + (tk : ℂ) * Complex.I) (by simp) hsk_ne hζ_ne
    have hgk_eq : g tk =
        twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + (tk : ℂ) * Complex.I) -
          (-logDeriv (dedekindZetaC K) (((1 : ℂ) + (tk : ℂ) * Complex.I) - Complex.I * t₀) +
            (x : ℂ) ^ ((1 : ℂ) + Complex.I * t₀ - ((1 : ℂ) + (tk : ℂ) * Complex.I)) /
              ((1 : ℂ) + Complex.I * t₀ - ((1 : ℂ) + (tk : ℂ) * Complex.I))) := by
      dsimp only [g]; rw [hgd]
    rw [hgk_eq]
    exact hx_bd hx_mem tk htk_R htk_ne
  -- Upgrade from `endpointAvoidingSet (1 / 2)` (containing every `⌊x⌋₊ : ℝ`) to all real `x → ∞`.
  have hfloor_poly : ∀ x : ℝ, 0 ≤ x →
      twistedVonMangoldtDirichletPoly χ hχ x ((1 : ℂ) + Complex.I * t₀) =
        twistedVonMangoldtDirichletPoly χ hχ (⌊x⌋₊ : ℝ) ((1 : ℂ) + Complex.I * t₀) := by
    intro x hx
    rw [twistedVonMangoldtDirichletPoly_def, twistedVonMangoldtDirichletPoly_def]
    congr 1
    ext I
    rw [mem_normLE, mem_normLE_natCast]
    exact ⟨fun h ↦ Nat.le_floor h, fun h ↦ (Nat.le_floor_iff hx).mp h⟩
  have hfloor_atTop : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max M 0 + 1, fun x hx ↦ ?_⟩
    linarith [Nat.lt_floor_add_one x, le_max_left M 0]
  have hE_floor : Tendsto (fun x : ℝ ↦ E (⌊x⌋₊ : ℝ)) atTop (𝓝 0) := hE_lim.comp hfloor_atTop
  have hlog_diff_lim : Tendsto (fun x : ℝ ↦ Real.log x - Real.log (⌊x⌋₊ : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) atTop (𝓝 0) from
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
        have : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
        exact_mod_cast this
      exact sub_nonneg.mpr (Real.log_le_log hfl_pos (Nat.floor_le (by linarith)))
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      have hfl_gt : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
      rw [← Real.log_div (by linarith) hfl_pos.ne']
      calc Real.log (x / (⌊x⌋₊ : ℝ)) ≤ x / (⌊x⌋₊ : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos (by linarith) hfl_pos)
        _ = (x - (⌊x⌋₊ : ℝ)) / (⌊x⌋₊ : ℝ) := by field_simp [hfl_pos.ne']
        _ ≤ 1 / (x - 1) := by
            exact div_le_div₀ (by norm_num) (by linarith) (by linarith) hfl_gt.le
        _ = (x - 1)⁻¹ := one_div _
  -- Show `‖(poly x - log x) - (-H 1)‖ → 0` by comparing `x` with `⌊x⌋₊`:
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa only [add_zero] using hE_floor.add hlog_diff_lim)
  filter_upwards [hfloor_atTop.eventually hbound_at_t0, Filter.eventually_ge_atTop (2 : ℝ)] with
    x hx_fl hx2
  have h1 := hx_fl (natCast_mem_endpointAvoidingSet (1 / 2) ⌊x⌋₊)
  have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by
    have : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
    exact_mod_cast this
  have hlog_sub_nn : 0 ≤ Real.log x - Real.log (⌊x⌋₊ : ℝ) :=
    sub_nonneg.mpr (Real.log_le_log hfl_pos (Nat.floor_le (by linarith)))
  rw [hfloor_poly x (by linarith)]
  have hsplit :
      twistedVonMangoldtDirichletPoly χ hχ (⌊x⌋₊ : ℝ) ((1 : ℂ) + Complex.I * t₀) -
          (Real.log x : ℂ) - -H 1 =
        (twistedVonMangoldtDirichletPoly χ hχ (⌊x⌋₊ : ℝ) ((1 : ℂ) + Complex.I * t₀) -
          ((Real.log (⌊x⌋₊ : ℝ) : ℂ) - H 1)) -
        ((Real.log x - Real.log (⌊x⌋₊ : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsplit]
  calc ‖(twistedVonMangoldtDirichletPoly χ hχ (⌊x⌋₊ : ℝ) ((1 : ℂ) + Complex.I * t₀) -
            ((Real.log (⌊x⌋₊ : ℝ) : ℂ) - H 1)) -
          ((Real.log x - Real.log (⌊x⌋₊ : ℝ) : ℝ) : ℂ)‖
      ≤ ‖twistedVonMangoldtDirichletPoly χ hχ (⌊x⌋₊ : ℝ) ((1 : ℂ) + Complex.I * t₀) -
            ((Real.log (⌊x⌋₊ : ℝ) : ℂ) - H 1)‖ +
          ‖((Real.log x - Real.log (⌊x⌋₊ : ℝ) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ E (⌊x⌋₊ : ℝ) + (Real.log x - Real.log (⌊x⌋₊ : ℝ)) := by
          rw [Complex.norm_real, Real.norm_of_nonneg hlog_sub_nn]
          exact add_le_add h1 le_rfl

/-- **Mertens-type asymptotic for number fields:** for every number field `K`,
`∑_{N(I) ≤ x} Λ_K(I) / N(I) = log x + O(1)` as `x → ∞`. -/
theorem isBigO_twistedVonMangoldtDirichletPoly_one_sub_log :
    (fun x : ℝ ↦
      twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
        HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨H, _, _, _, hlim⟩ :=
    tendsto_twistedVonMangoldtDirichletPoly_normPow_neg_sub_log (K := K) 0
  have h1_eq : ∀ x : ℝ,
      twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
        HeckeCharacter.shift_one x 1 =
      twistedVonMangoldtDirichletPoly (HeckeCharacter.normPow K (-(Complex.I * ((0 : ℝ) : ℂ))))
        (normPow_neg_shift 0) x ((1 : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := fun x ↦ by
    have hchar : (1 : HeckeCharacter K) =
        HeckeCharacter.normPow K (-(Complex.I * ((0 : ℝ) : ℂ))) := by
      simp [HeckeCharacter.normPow_zero]
    have hpt : (1 : ℂ) = (1 : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by simp
    rw [← hpt]
    congr 1
  have hlim1 : Tendsto (fun x : ℝ ↦
      twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
        HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)) atTop (𝓝 (-H 1)) :=
    hlim.congr fun x ↦ by rw [← h1_eq x]
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖-H 1‖ + 1, ?_⟩
  have hball := hlim1.eventually (Metric.ball_mem_nhds (-H 1) one_pos)
  filter_upwards [hball] with x hx
  have hx' : ‖(twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
      HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)) - (-H 1)‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have htri : ‖twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
      HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)‖ ≤
      ‖(twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
        HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)) - (-H 1)‖ + ‖-H 1‖ := by
    have h1 := norm_add_le
      ((twistedVonMangoldtDirichletPoly (K := K) (1 : HeckeCharacter K)
        HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)) - (-H 1)) (-H 1)
    simpa only [sub_add_cancel] using h1
  simp only [norm_one, mul_one]
  linarith

/-! ### 4. Case (2): Non-Norm-Power Unitary Hecke Characters -/

/-- **Non-norm-power unitary Hecke character case:** for any number field `K`, any unitary Hecke
character `χ : HeckeCharacter K` (`χ.shift = 0`) that is not a pure imaginary norm power
(`∀ t : ℝ, χ ≠ normPow K (I * t)`), any `b > 0`, and any compact `K_im ⊆ ℝ`, let
`f_x(s) := ∑_{N(I) ≤ x} χ(I) Λ_K(I) / N(I)^s - (-L'_f(s, χ) / L_f(s, χ))`.
Then:
1. for every `x : ℝ`, `f_x` is complex-analytic at every point of the `1`-line `{s | s.re = 1}`;
2. `f_x(1 + i t) → 0` uniformly for `t ∈ K_im` as `x → ∞` through `endpointAvoidingSet b`. -/
theorem tendstoUniformlyOn_twistedVonMangoldtDirichletPoly_of_not_normPow
    {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (hnt : ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * t))
    {b : ℝ} (hb : 0 < b) {K_im : Set ℝ} (hK : IsCompact K_im) :
    let rem : ℝ → ℂ → ℂ := fun x s ↦
      twistedVonMangoldtDirichletPoly χ hχ x s - (-logDeriv (unitaryHeckeL χ hχ) s)
    (∀ x : ℝ, AnalyticOnNhd ℂ (rem x) {s : ℂ | s.re = 1}) ∧
    TendstoUniformlyOn (fun (x : ℝ) (t : ℝ) ↦ rem x ((1 : ℂ) + (t : ℂ) * Complex.I))
      (fun _ ↦ (0 : ℂ)) (atTop ⊓ 𝓟 (endpointAvoidingSet b)) K_im := by
  intro rem
  have hL_an := analyticOnNhd_unitaryHeckeL_of_not_normPow hχ hnt
  refine ⟨fun x s hs_re ↦ ?_, ?_⟩
  · have hpoly := analyticOnNhd_twistedVonMangoldtDirichletPoly χ hχ x (S := Set.univ) s
      (Set.mem_univ s)
    have hre1 : s.re = 1 := hs_re
    have hL_at : AnalyticAt ℂ (unitaryHeckeL χ hχ) s := hL_an s (show 0 < s.re by linarith)
    have hL_ne : unitaryHeckeL χ hχ s ≠ 0 :=
      unitaryHeckeL_ne_zero_of_one_le_re hχ hnt (by linarith)
    have hld_an : AnalyticAt ℂ (logDeriv (unitaryHeckeL χ hχ)) s := by
      have hdiv : AnalyticAt ℂ (fun z : ℂ ↦ deriv (unitaryHeckeL χ hχ) z /
          unitaryHeckeL χ hχ z) s := hL_at.deriv.div hL_at hL_ne
      exact hdiv.congr (Filter.Eventually.of_forall fun z ↦ (logDeriv_apply _ _).symm)
    exact hpoly.sub hld_an.neg
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    set R₀ : ℝ := max R 0
    have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
    obtain ⟨C_p, hCp_pos, hperron⟩ := exists_perron_error_endpointAvoiding (K := K) b hb
    obtain ⟨C_zf, hCzf_pos, hCzf_le, hzf, hld_all⟩ :=
      exists_zero_free_and_logDeriv_bound_unitaryHeckeL hχ hnt
    obtain ⟨M_ld, hMld_pos, hMld⟩ := hld_all (1 / 2) (by norm_num) (by norm_num)
    have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    set A_δ : ℝ := (1 / 2) * C_zf
    have hA_pos : 0 < A_δ := by positivity
    set B_0 : ℝ := R₀ + 4
    have hB0_ge4 : 4 ≤ B_0 := by dsimp only [B_0]; linarith
    set E : ℝ → ℝ := fun x ↦
      let c := (Real.log x)⁻¹
      let T := (Real.log x) ^ 3
      let δ := A_δ / Real.log (T + B_0)
      C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
        Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) +
      (M_ld * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi +
      2 * ((M_ld * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x))
    have hE_lim : Tendsto E atTop (𝓝 0) :=
      tendsto_secB71_error_zero hb hMld_pos.le hMld_pos.le hA_pos hB0_ge4
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Filter.eventually_inf_principal]
    set M_x0 : ℝ := max (R₀ + 4) 4
    filter_upwards [Filter.eventually_gt_atTop (Real.exp M_x0),
      hE_lim.eventually (Iio_mem_nhds hε)] with x hx hx_lt hx_mem t ht
    have ht_le : |t| ≤ R₀ := by
      have := hR ht
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      exact this.trans (le_max_left R 0)
    have hlogx : M_x0 < Real.log x := by
      rw [← Real.log_exp M_x0]; exact Real.log_lt_log (Real.exp_pos M_x0) hx
    have hlogx4 : 4 < Real.log x := lt_of_le_of_lt (le_max_right _ _) hlogx
    have hx2 : 2 ≤ x := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : Real.exp 1 ≤ Real.exp M_x0 :=
        Real.exp_le_exp.mpr ((by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _))
      linarith
    have hx_pos : 0 < x := by linarith
    have hx1 : 1 < x := by linarith
    set c : ℝ := (Real.log x)⁻¹
    have hc0 : 0 < c := inv_pos.mpr (by linarith)
    have hc1 : c ≤ 1 := by dsimp only [c]; rw [inv_le_one_iff₀]; right; linarith
    set T : ℝ := (Real.log x) ^ 3
    have hT1 : 1 ≤ T := by
      have hsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
      dsimp only [T]; nlinarith
    have hT_pos : 0 < T := by linarith
    set δ : ℝ := A_δ / Real.log (T + B_0)
    have hlogTB_ge1 : (1 : ℝ) ≤ Real.log (T + B_0) :=
      hlog3_ge1.trans (Real.log_le_log (by norm_num) (by linarith))
    have hδ_pos : 0 < δ := div_pos hA_pos (by linarith)
    have hδ_le_14 : δ ≤ 1 / 4 := by
      have h1 : C_zf / Real.log (T + B_0) ≤ C_zf / Real.log 3 :=
        div_le_div_of_nonneg_left hCzf_pos.le (by linarith)
          (Real.log_le_log (by norm_num) (by linarith))
      dsimp only [δ, A_δ]; rw [mul_div_assoc]; linarith
    have hδ_le_T : δ ≤ T := by linarith
    set s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 1 := by simp [s]
    set F : ℂ → ℂ := fun w ↦ -logDeriv (unitaryHeckeL χ hχ) (s + w)
    have hPerron_eq :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            (∫ u in -T..T, LSeries (TauCeti.normCoeff K (twistedVonMangoldt χ hχ))
              (s + (c : ℂ) + u * Complex.I) * TauCeti.perronIntegrand x c u) =
          perronRectVerticalIntegral F x c T := by
      rw [perronRectVerticalIntegral_def]
      congr 1
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hre_gt1 : 1 < (s + (c : ℂ) + u * Complex.I).re := by simp [s]; linarith
      rw [LSeries_normCoeff_twistedVonMangoldt_eq_neg_logDeriv_unitaryHeckeL χ hχ hre_gt1]
      dsimp only [F]; rw [add_assoc]
    have hPerron_bd :
        ‖perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s‖ ≤
          C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
            Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) := by
      rw [← hPerron_eq, twistedVonMangoldtDirichletPoly_def]
      exact hperron (twistedVonMangoldt χ hχ) (norm_twistedVonMangoldt_le_vonMangoldt χ hχ)
        hs_re hx2 hc0 hc1 hT1 hx_mem
    have hrect_info : ∀ w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T,
        1 - (1 / 2) * (C_zf / Real.log (|(s + w).im| + 3)) ≤ (s + w).re ∧
        |(s + w).im| + 3 ≤ T + B_0 ∧ 0 < (s + w).re ∧ unitaryHeckeL χ hχ (s + w) ≠ 0 := by
      intro w hw
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hw
      have hz_re : (s + w).re = 1 + w.re := by simp [s]
      have hz_im : (s + w).im = t + w.im := by simp [s]
      have hz_im3 : |(s + w).im| + 3 ≤ T + B_0 := by
        rw [hz_im]
        have h1 := abs_add_le t w.im
        have h2 : |w.im| ≤ T := abs_le.mpr hw.2
        dsimp only [B_0]; linarith
      have hlog_le : Real.log (|(s + w).im| + 3) ≤ Real.log (T + B_0) :=
        Real.log_le_log (by linarith [abs_nonneg (s + w).im]) hz_im3
      have hδ_le_zf : δ ≤ (1 / 2) * (C_zf / Real.log (|(s + w).im| + 3)) := by
        dsimp only [δ, A_δ]; rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left hCzf_pos.le
            (Real.log_pos (by linarith [abs_nonneg (s + w).im])) hlog_le) (by norm_num)
      have hzf_pos : 0 < C_zf / Real.log (|(s + w).im| + 3) :=
        div_pos hCzf_pos (Real.log_pos (by linarith [abs_nonneg (s + w).im]))
      have hre_lo : 1 - (1 / 2) * (C_zf / Real.log (|(s + w).im| + 3)) ≤ (s + w).re := by
        linarith [hw.1.1]
      exact ⟨hre_lo, hz_im3, by linarith [hw.1.1], hzf (s + w) (by linarith)⟩
    have hF_diff : DifferentiableOn ℂ F (Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T) := fun w hw ↦ by
      obtain ⟨_, _, hz_pos, hz_ne⟩ := hrect_info w hw
      have hLat := hL_an (s + w) hz_pos
      have hld_at : AnalyticAt ℂ (logDeriv (unitaryHeckeL χ hχ)) (s + w) :=
        (hLat.deriv.div hLat hz_ne).congr
          (Filter.Eventually.of_forall fun z ↦ (logDeriv_apply _ _).symm)
      exact ((hld_at.differentiableAt.comp w (differentiableAt_id.const_add s)).neg)
        |>.differentiableWithinAt
    have hshift := perron_rect_shift_one_pole hδ_pos hc0 hT_pos hx_pos hF_diff
    have hF_bd_rect : ∀ w ∈ Set.uIcc (-δ) c ×ℂ Set.uIcc (-T) T,
        ‖F w‖ ≤ M_ld * (Real.log (T + B_0)) ^ 2 := fun w hw ↦ by
      obtain ⟨hre_lo, him3, _, _⟩ := hrect_info w hw
      dsimp only [F]; rw [norm_neg]
      calc ‖logDeriv (unitaryHeckeL χ hχ) (s + w)‖
          ≤ M_ld * (Real.log (|(s + w).im| + 3)) ^ 2 := hMld (s + w) hre_lo
        _ ≤ M_ld * (Real.log (T + B_0)) ^ 2 := by
            have hlog_nn : 0 ≤ Real.log (|(s + w).im| + 3) :=
              Real.log_nonneg (by linarith [abs_nonneg (s + w).im])
            have hlog_le : Real.log (|(s + w).im| + 3) ≤ Real.log (T + B_0) :=
              Real.log_le_log (by linarith [abs_nonneg (s + w).im]) him3
            gcongr
    have hleft_bd : ‖perronRectVerticalIntegral F x (-δ) T‖ ≤
        (M_ld * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi :=
      norm_perronRectVerticalIntegral_neg_le hδ_pos hδ_le_T (by linarith) (by positivity)
        fun u hu ↦ hF_bd_rect _ (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          exact ⟨⟨by simp, by simp; linarith⟩, ⟨by simp [hu.1], by simp [hu.2]⟩⟩)
    have hhoriz_bd (y : ℝ) (hy : |y| = T) :
        ‖perronRectHorizontalIntegral F x (-δ) c y‖ ≤
          (M_ld * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x) := by
      have hhy_pos : 0 < |y| := by rw [hy]; exact hT_pos
      have hbd := norm_perronRectHorizontalIntegral_le (F := F) (x := x) (δ := δ) (c := c) (y := y)
        (M := M_ld * (Real.log (T + B_0)) ^ 2) hδ_pos hc0 hhy_pos hx1 (by positivity) fun σ hσ ↦
        hF_bd_rect _ (by
          rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
          have hσ_mem : (σ : ℂ) + (y : ℂ) * Complex.I ∈
              Set.Icc (-δ) c ×ℂ Set.Icc (-T) T := by
            refine ⟨?_, ?_⟩
            · simp [hσ.1, hσ.2]
            · simp only [mem_preimage, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
                mul_zero, add_zero, zero_add, mem_Icc]
              exact abs_le.mp hy.le
          exact hσ_mem)
      rwa [hy] at hbd
    have htop := hhoriz_bd T (abs_of_pos hT_pos)
    have hbot := hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos hT_pos])
    have hF0 : F 0 = -logDeriv (unitaryHeckeL χ hχ) s := by simp [F]
    have hident :
        rem x s =
          -(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
          perronRectVerticalIntegral F x (-δ) T +
          perronRectHorizontalIntegral F x (-δ) c T -
          perronRectHorizontalIntegral F x (-δ) c (-T) := by
      dsimp only [rem]; rw [← hF0]; linear_combination hshift
    rw [dist_eq_norm, zero_sub, norm_neg, hident]
    have htri :
        ‖-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
          perronRectVerticalIntegral F x (-δ) T +
          perronRectHorizontalIntegral F x (-δ) c T -
          perronRectHorizontalIntegral F x (-δ) c (-T)‖ ≤
        ‖perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s‖ +
          ‖perronRectVerticalIntegral F x (-δ) T‖ +
          ‖perronRectHorizontalIntegral F x (-δ) c T‖ +
          ‖perronRectHorizontalIntegral F x (-δ) c (-T)‖ := by
      have h1 := norm_sub_le
        (-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
          perronRectVerticalIntegral F x (-δ) T + perronRectHorizontalIntegral F x (-δ) c T)
        (perronRectHorizontalIntegral F x (-δ) c (-T))
      have h2 := norm_add_le
        (-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
          perronRectVerticalIntegral F x (-δ) T)
        (perronRectHorizontalIntegral F x (-δ) c T)
      have h3 := norm_add_le
        (-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s))
        (perronRectVerticalIntegral F x (-δ) T)
      rw [norm_neg] at h3
      linarith
    have hE_eq : E x =
        C_p * (x ^ c / (T * c) + (Real.log x) ^ 2 / T +
          Real.log x / (T * b) + Real.log x / x + c * Real.log x / (T * x)) +
        (M_ld * (Real.log (T + B_0)) ^ 2) * x ^ (-δ) * (1 + Real.log (T / δ)) / Real.pi +
        2 * ((M_ld * (Real.log (T + B_0)) ^ 2) * x ^ c / (2 * Real.pi * T * Real.log x)) := rfl
    have hle_E : ‖-(perronRectVerticalIntegral F x c T - twistedVonMangoldtDirichletPoly χ hχ x s) +
        perronRectVerticalIntegral F x (-δ) T +
        perronRectHorizontalIntegral F x (-δ) c T -
        perronRectHorizontalIntegral F x (-δ) c (-T)‖ ≤ E x := by
      rw [hE_eq]; linarith [htri, hPerron_bd, hleft_bd, htop, hbot]
    exact lt_of_le_of_lt hle_E hx_lt

/-! ### 5. Concrete Non-Vacuity Instantiation on `ℚ` -/

/-- Concrete specialization of Case (1) and the Mertens-type bound on `K = ℚ` with the trivial
Hecke character `1` (`t₀ = 0`), confirming non-vacuity of the main theorems on genuine number-field
and Hecke-character carriers. -/
theorem secB71_nonvacuity_rat :
    ((fun x : ℝ ↦
      twistedVonMangoldtDirichletPoly (K := ℚ) (1 : HeckeCharacter ℚ)
        HeckeCharacter.shift_one x 1 - (Real.log x : ℂ)) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) ∧
    TendstoUniformlyOn
      (fun (x : ℝ) (t : ℝ) ↦
        twistedVonMangoldtDirichletPoly (K := ℚ)
          (HeckeCharacter.normPow ℚ (-(Complex.I * ((0 : ℝ) : ℂ))))
          (normPow_neg_shift 0) x ((1 : ℂ) + (t : ℂ) * Complex.I) -
        (-logDeriv (dedekindZetaC ℚ)
          (((1 : ℂ) + (t : ℂ) * Complex.I) - Complex.I * ((0 : ℝ) : ℂ)) +
          (x : ℂ) ^ ((1 : ℂ) + Complex.I * ((0 : ℝ) : ℂ) - ((1 : ℂ) + (t : ℂ) * Complex.I)) /
            ((1 : ℂ) + Complex.I * ((0 : ℝ) : ℂ) - ((1 : ℂ) + (t : ℂ) * Complex.I))))
      (fun _ ↦ (0 : ℂ)) (atTop ⊓ 𝓟 (endpointAvoidingSet (1 / 4))) (Set.Icc (1 : ℝ) 2) := by
  refine ⟨isBigO_twistedVonMangoldtDirichletPoly_one_sub_log (K := ℚ),
    (tendstoUniformlyOn_twistedVonMangoldtDirichletPoly_normPow_neg (K := ℚ) (0 : ℝ)
      (b := 1 / 4) (by norm_num) isCompact_Icc (by simp)).2⟩

end SecB71Main

end LFunctions
