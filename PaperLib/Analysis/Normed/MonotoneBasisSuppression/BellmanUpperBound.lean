/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Basic
public import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Bellman

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Asymptotic Upper Bound for the Burkholder–Choi Bellman Constant

Standard Lean axioms proof of Choi's eventual $O(p^{-2})$ three-term asymptotic upper bound
`choiBellmanConstant p - choiSuppressionApprox p ≤ M / p ^ 2` as $p \to \infty$, together with
elementary Taylor remainder bounds for $\ln(1 + t)$ and $\exp(t)$ shared with the matching
asymptotic lower bound.

## Main results

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `abs_log_one_add_sub_le`: third-order Taylor remainder bound
  `|Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)| ≤ t ^ 4` for `|t| ≤ 1 / 2`.
- `abs_exp_sub_le`: second-order Taylor remainder bound
  `|Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3` for `|t| ≤ 1`.
- `eventually_choiBellmanConstant_sub_approx_le`: eventual $O(p^{-2})$ upper bound
  `choiBellmanConstant p - choiSuppressionApprox p ≤ M / p ^ 2` as $p \to \infty$.

## References

* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Section 4 (Theorem 4.1).
-/

public section

noncomputable section

open Filter Set Topology

namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression

/-! ### Section 1: Elementary Taylor bounds and `O(p⁻ᵏ)` asymptotic calculus -/

section AsymptoticCalculus

/-- Third-order Taylor remainder bound for `Real.log (1 + t)` on `|t| ≤ 1 / 2`. -/
theorem abs_log_one_add_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)| ≤ t ^ 4 := by
  have hlo : -1 / 2 ≤ t := by linarith [(abs_le.1 ht).1]
  have hhi : t ≤ 1 / 2 := (abs_le.1 ht).2
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3)
  let g : ℝ → ℝ := fun x ↦ f x + x ^ 4 / 2
  have hf_deriv : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt f (-(x ^ 3) / (1 + x)) x := by
    intro x hx
    have hx1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
      have h := (Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)
      simpa only [Function.comp_def, mul_one, one_div] using h
    have hd2 : HasDerivAt (fun y : ℝ ↦ y - y ^ 2 / 2 + y ^ 3 / 3) (1 - x + x ^ 2) x := by
      have h1 := hasDerivAt_id x
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2
        simpa [show (2 : ℝ) * x ^ (2 - 1) / 2 = x by ring] using h
      have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x := by
        have h := (hasDerivAt_pow 3 x).div_const 3
        simpa [show (3 : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 by ring] using h
      exact (h1.fun_sub h2).fun_add h3
    have hEq : 1 / (1 + x) - (1 - x + x ^ 2) = -(x ^ 3) / (1 + x) := by field_simp [hx1]; ring
    simpa only [f, hEq] using hd1.fun_sub hd2
  have hg_deriv : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (-(x ^ 3) / (1 + x) + 2 * x ^ 3) x := by
    intro x hx
    have h4 : HasDerivAt (fun y : ℝ ↦ y ^ 4 / 2) (2 * x ^ 3) x := by
      have h := (hasDerivAt_pow 4 x).div_const 2
      simpa [show (4 : ℝ) * x ^ (4 - 1) / 2 = 2 * x ^ 3 by ring] using h
    exact (hf_deriv x hx).fun_add h4
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g, f]
  have hbounds : -(t ^ 4 / 2) ≤ f t ∧ f t ≤ 0 := by
    rcases le_total 0 t with ht0 | ht0
    · have hf_anti : AntitoneOn f (Icc 0 (1 / 2)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2))
          (fun x hx ↦ (hf_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hf_deriv x ⟨by linarith [interior_subset hx |>.1],
            (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            rw [(hf_deriv x ⟨by linarith [hx'.1], hx'.2⟩).deriv]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (pow_nonneg hx'.1 3))
              (by linarith [hx'.1]))
      have hg_mono : MonotoneOn g (Icc 0 (1 / 2)) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
          (fun x hx ↦ (hg_deriv x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x ⟨by linarith [(interior_subset hx).1],
            (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            rw [(hg_deriv x ⟨by linarith [hx'.1], hx'.2⟩).deriv]
            have h1x : 0 < 1 + x := by linarith [hx'.1]
            have hEq : -(x ^ 3) / (1 + x) + 2 * x ^ 3 = x ^ 3 * (1 + 2 * x) / (1 + x) := by
              field_simp [h1x.ne']; ring
            rw [hEq]
            exact div_nonneg (mul_nonneg (pow_nonneg hx'.1 3) (by linarith [hx'.1])) h1x.le)
      have h1 := hf_anti ⟨le_rfl, by norm_num⟩ ⟨ht0, hhi⟩ ht0
      have h2 := hg_mono ⟨le_rfl, by norm_num⟩ ⟨ht0, hhi⟩ ht0
      rw [hf0] at h1; rw [hg0] at h2; dsimp only [g] at h2
      exact ⟨by linarith, h1⟩
    · have hf_mono : MonotoneOn f (Icc (-1 / 2) 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 2) 0)
          (fun x hx ↦ (hf_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hf_deriv x ⟨(interior_subset hx).1,
            by linarith [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            rw [(hf_deriv x ⟨hx'.1, by linarith [hx'.2]⟩).deriv]
            have hx3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x, hx'.2]
            exact div_nonneg (by linarith) (by linarith [hx'.1]))
      have hg_anti : AntitoneOn g (Icc (-1 / 2) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
          (fun x hx ↦ (hg_deriv x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hg_deriv x ⟨(interior_subset hx).1,
            by linarith [(interior_subset hx).2]⟩).differentiableAt.differentiableWithinAt)
          (fun x hx ↦ by
            have hx' := interior_subset hx
            rw [(hg_deriv x ⟨hx'.1, by linarith [hx'.2]⟩).deriv]
            have h1x : 0 < 1 + x := by linarith [hx'.1]
            have hEq : -(x ^ 3) / (1 + x) + 2 * x ^ 3 = x ^ 3 * (1 + 2 * x) / (1 + x) := by
              field_simp [h1x.ne']; ring
            rw [hEq]
            have hx3 : x ^ 3 ≤ 0 := by nlinarith [sq_nonneg x, hx'.2]
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg hx3 (by linarith [hx'.1])) h1x.le)
      have h1 := hf_mono ⟨hlo, ht0⟩ ⟨by norm_num, le_rfl⟩ ht0
      have h2 := hg_anti ⟨hlo, ht0⟩ ⟨by norm_num, le_rfl⟩ ht0
      rw [hf0] at h1; rw [hg0] at h2; dsimp only [g] at h2
      exact ⟨by linarith, h1⟩
  have ht4 : 0 ≤ t ^ 4 := by positivity
  dsimp only [f] at hbounds
  rw [abs_le]
  exact ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩

/-- Second-order Taylor remainder bound for `Real.exp t` on `|t| ≤ 1`. -/
theorem abs_exp_sub_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3 := by
  have h := Real.exp_bound (x := t) (n := 3) ht (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    pow_zero, pow_one, zero_add] at h
  have hpow : 0 ≤ |t| ^ 3 := by positivity
  have h1 : |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3 * (4 / (6 * 3)) := by
    simpa [Nat.factorial] using h
  calc |Real.exp t - (1 + t + t ^ 2 / 2)| ≤ |t| ^ 3 * (4 / (6 * 3)) := h1
    _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left (by norm_num) hpow
    _ = |t| ^ 3 := mul_one _

/-- Asymptotic decay `f p = O(p⁻ᵏ)` as `p → ∞`. -/
private def OInv (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in atTop, |f p| ≤ C / p ^ k

private lemma oInv_zero (k : ℕ) : OInv k (fun _ ↦ 0) :=
  ⟨1, zero_lt_one, eventually_atTop.2 ⟨1, fun p hp ↦ by
    simp only [abs_zero]; exact div_nonneg zero_le_one (pow_nonneg (by linarith) k)⟩⟩

private lemma oInv_const_div (c : ℝ) (k : ℕ) : OInv k (fun p ↦ c / p ^ k) :=
  ⟨|c| + 1, by positivity, eventually_atTop.2 ⟨1, fun p hp ↦ by
    have hp0 : 0 < p := by linarith
    rw [abs_div, abs_of_pos (pow_pos hp0 k)]
    exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg hp0.le k)⟩⟩

private lemma oInv_div (c : ℝ) : OInv 1 (fun p ↦ c / p) := by
  simpa only [pow_one] using oInv_const_div c 1

private lemma OInv.neg {k : ℕ} {f : ℝ → ℝ} (hf : OInv k f) : OInv k (fun p ↦ -f p) := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, h.mono fun p hp ↦ by simpa only [abs_neg] using hp⟩

private lemma OInv.add {k : ℕ} {f g : ℝ → ℝ} (hf : OInv k f) (hg : OInv k g) :
    OInv k (fun p ↦ f p + g p) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, by linarith, (h₁.and h₂).mono fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  calc |f p + g p| ≤ |f p| + |g p| := abs_add_le _ _
    _ ≤ C₁ / p ^ k + C₂ / p ^ k := add_le_add hp₁ hp₂
    _ = (C₁ + C₂) / p ^ k := (add_div _ _ _).symm

private lemma OInv.sub {k : ℕ} {f g : ℝ → ℝ} (hf : OInv k f) (hg : OInv k g) :
    OInv k (fun p ↦ f p - g p) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma OInv.const_mul {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : OInv k f) :
    OInv k (fun p ↦ c * f p) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨(|c| + 1) * C, by positivity,
    (h.and (eventually_ge_atTop (1 : ℝ))).mono fun p ⟨hp, hp1⟩ ↦ ?_⟩
  have hpk : 0 < p ^ k := pow_pos (by linarith) k
  rw [abs_mul, mul_div_assoc]
  exact mul_le_mul (by linarith) hp (abs_nonneg _) (by positivity)

private lemma OInv.mul {j k : ℕ} {f g : ℝ → ℝ} (hf : OInv j f) (hg : OInv k g) :
    OInv (j + k) (fun p ↦ f p * g p) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂,
    (h₁.and (h₂.and (eventually_ge_atTop (1 : ℝ)))).mono fun p ⟨hp₁, hp₂, hp1⟩ ↦ ?_⟩
  rw [abs_mul, pow_add, ← div_mul_div_comm]
  exact mul_le_mul hp₁ hp₂ (abs_nonneg _) (div_nonneg hC₁.le (pow_nonneg (by linarith) j))

private lemma OInv.mono {j k : ℕ} (hjk : j ≤ k) {f : ℝ → ℝ} (hf : OInv k f) : OInv j f := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C, hC, (h.and (eventually_ge_atTop (1 : ℝ))).mono fun p ⟨hp, hp1⟩ ↦ ?_⟩
  have hpow : p ^ j ≤ p ^ k := pow_le_pow_right₀ hp1 hjk
  exact hp.trans (div_le_div_of_nonneg_left hC.le (pow_pos (by linarith) j) hpow)

private lemma OInv.congr_eventually {k : ℕ} {f g : ℝ → ℝ} (heq : f =ᶠ[atTop] g) (hf : OInv k f) :
    OInv k g := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, (h.and heq).mono fun p ⟨hp, hfg⟩ ↦ hfg ▸ hp⟩

private lemma OInv.mul_p {k : ℕ} {f : ℝ → ℝ} (hf : OInv (k + 1) f) :
    OInv k (fun p ↦ p * f p) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C, hC, (h.and (eventually_ge_atTop (1 : ℝ))).mono fun p ⟨hp, hp1⟩ ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  rw [abs_mul, abs_of_pos hp0]
  calc p * |f p| ≤ p * (C / p ^ (k + 1)) := mul_le_mul_of_nonneg_left hp hp0.le
    _ = C / p ^ k := by rw [pow_succ]; field_simp [hp0.ne']

private lemma OInv.eventually_abs_le {f : ℝ → ℝ} (hf : OInv 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop, |f p| ≤ ε := by
  obtain ⟨C, hC, h⟩ := hf
  refine (h.and (eventually_ge_atTop (max 1 (C / ε)))).mono fun p ⟨hp, hpM⟩ ↦ ?_
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hpM
  have hpC : C / ε ≤ p := le_trans (le_max_right _ _) hpM
  have hp0 : 0 < p := by linarith
  calc |f p| ≤ C / p ^ 1 := hp
    _ = C / p := by rw [pow_one]
    _ ≤ ε := by rw [div_le_iff₀ hp0]; rw [div_le_iff₀ hε] at hpC; linarith

private lemma OInv.eventually_pos_div {k : ℕ} {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : OInv (k + 1) f) : ∀ᶠ p : ℝ in atTop, 0 < c / p ^ k + f p := by
  obtain ⟨C, hC, h⟩ := hf
  refine (h.and (eventually_ge_atTop (max 1 (2 * C / c)))).mono fun p ⟨hp, hpM⟩ ↦ ?_
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hpM
  have hpC : 2 * C / c ≤ p := le_trans (le_max_right _ _) hpM
  have hp0 : 0 < p := by linarith
  have hpk : 0 < p ^ k := pow_pos hp0 k
  have hle : C / p ^ (k + 1) ≤ (c / 2) / p ^ k := by
    rw [pow_succ, div_le_div_iff₀ (mul_pos hpk hp0) hpk]
    rw [div_le_iff₀ hc] at hpC
    nlinarith
  have habs := (abs_le.1 (hp.trans hle)).1
  have hpos : 0 < (c / 2) / p ^ k := div_pos (by linarith) hpk
  linarith [show c / p ^ k - (c / 2) / p ^ k = (c / 2) / p ^ k by ring]

private lemma oInv_log_4 {u : ℝ → ℝ} (hu : OInv 1 u) :
    OInv 4 (fun p ↦ Real.log (1 + u p) - (u p - u p ^ 2 / 2 + u p ^ 3 / 3)) := by
  have hsmall := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C ^ 4, by positivity, (h.and (hsmall.and (eventually_ge_atTop (1 : ℝ)))).mono
    fun p ⟨hp, hs, hp1⟩ ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have h1 := abs_log_one_add_sub_le hs
  have hu4 : u p ^ 4 ≤ (C / p) ^ 4 := by
    have hsq : u p ^ 2 ≤ (C / p) ^ 2 := by
      have hab : |u p| ≤ C / p := by simpa only [pow_one] using hp
      nlinarith [abs_nonneg (u p), sq_abs (u p)]
    nlinarith [sq_nonneg (u p), sq_nonneg (C / p)]
  calc |Real.log (1 + u p) - (u p - u p ^ 2 / 2 + u p ^ 3 / 3)|
      ≤ u p ^ 4 := h1
    _ ≤ (C / p) ^ 4 := hu4
    _ = C ^ 4 / p ^ 4 := by rw [div_pow]

private lemma oInv_exp_3 {u : ℝ → ℝ} (hu : OInv 1 u) :
    OInv 3 (fun p ↦ Real.exp (u p) - (1 + u p + u p ^ 2 / 2)) := by
  have hsmall := hu.eventually_abs_le zero_lt_one
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C ^ 3, by positivity, (h.and (hsmall.and (eventually_ge_atTop (1 : ℝ)))).mono
    fun p ⟨hp, hs, hp1⟩ ↦ ?_⟩
  have h1 := abs_exp_sub_le hs
  have hu3 : |u p| ^ 3 ≤ (C / p) ^ 3 := by
    have hab : |u p| ≤ C / p := by simpa only [pow_one] using hp
    exact pow_le_pow_left₀ (abs_nonneg _) hab 3
  calc |Real.exp (u p) - (1 + u p + u p ^ 2 / 2)| ≤ |u p| ^ 3 := h1
    _ ≤ (C / p) ^ 3 := hu3
    _ = C ^ 3 / p ^ 3 := by rw [div_pow]

private lemma oInv_inv_3 {u : ℝ → ℝ} (hu : OInv 1 u) :
    OInv 3 (fun p ↦ (1 + u p)⁻¹ - (1 - u p + u p ^ 2)) := by
  have hsmall := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨2 * C ^ 3, by positivity, (h.and (hsmall.and (eventually_ge_atTop (1 : ℝ)))).mono
    fun p ⟨hp, hs, hp1⟩ ↦ ?_⟩
  have h1u : 1 / 2 ≤ 1 + u p := by linarith [(abs_le.1 hs).1]
  have h1u_pos : 0 < 1 + u p := by linarith
  have hEq : (1 + u p)⁻¹ - (1 - u p + u p ^ 2) = -(u p ^ 3) / (1 + u p) := by
    field_simp [h1u_pos.ne']; ring
  dsimp only
  rw [hEq, abs_div, abs_neg, abs_pow, abs_of_pos h1u_pos]
  have hu3 : |u p| ^ 3 ≤ (C / p) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (by simpa only [pow_one] using hp) 3
  calc |u p| ^ 3 / (1 + u p) ≤ (C / p) ^ 3 / (1 / 2) :=
        div_le_div₀ (by positivity) hu3 (by norm_num) h1u
    _ = 2 * C ^ 3 / p ^ 3 := by rw [div_pow]; ring

/-- Master 3-term asymptotic expansion for `(1 + a/p + b/p² + c/p³ + O(p⁻⁴)) ^ p`:
its difference from
`exp a * (1 + (b - a²/2)/p + (c - a*b + a³/3 + (b - a²/2)²/2)/p²)` is `O(p⁻³)`. -/
private lemma oInv_rpow_poly (a b c : ℝ) {r : ℝ → ℝ} (hr : OInv 4 r) :
    let u : ℝ → ℝ := fun p ↦ a / p + b / p ^ 2 + c / p ^ 3 + r p
    let c₁ : ℝ := b - a ^ 2 / 2
    let c₂ : ℝ := c - a * b + a ^ 3 / 3 + c₁ ^ 2 / 2
    OInv 3 (fun p ↦ (1 + u p) ^ p - Real.exp a * (1 + c₁ / p + c₂ / p ^ 2)) := by
  intro u c₁ c₂
  have h1 : OInv 1 (fun p ↦ a / p) := oInv_div a
  have h2 : OInv 2 (fun p ↦ b / p ^ 2) := oInv_const_div b 2
  have h3 : OInv 3 (fun p ↦ c / p ^ 3) := oInv_const_div c 3
  have hu : OInv 1 u := ((h1.add (h2.mono (by norm_num))).add (h3.mono (by norm_num))).add
    (hr.mono (by norm_num))
  have hrest : OInv 2 (fun p ↦ b / p ^ 2 + c / p ^ 3 + r p) :=
    (h2.add (h3.mono (by norm_num))).add (hr.mono (by norm_num))
  have hrest3 : OInv 3 (fun p ↦ c / p ^ 3 + r p) := h3.add (hr.mono (by norm_num))
  have hu2 : OInv 4 (fun p ↦ u p ^ 2 - (a ^ 2 / p ^ 2 + 2 * a * b / p ^ 3)) := by
    have hA : OInv 4 (fun p ↦ 2 * (a / p) * (c / p ^ 3 + r p)) :=
      (h1.const_mul 2).mul hrest3
    have hB : OInv 4 (fun p ↦ (b / p ^ 2 + c / p ^ 3 + r p) ^ 2) := by
      simpa only [sq] using hrest.mul hrest
    refine (hA.add hB).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [u]; field_simp [hp0]; ring
  have hu3 : OInv 4 (fun p ↦ u p ^ 3 - a ^ 3 / p ^ 3) := by
    have hA : OInv 4 (fun p ↦ (b / p ^ 2 + c / p ^ 3 + r p) *
        (3 * (a / p) ^ 2 + 3 * (a / p) * (b / p ^ 2 + c / p ^ 3 + r p) +
          (b / p ^ 2 + c / p ^ 3 + r p) ^ 2)) := by
      have t1 : OInv 2 (fun p ↦ 3 * (a / p) ^ 2) := by
        simpa only [sq] using (h1.mul h1).const_mul 3
      have t2 : OInv 2 (fun p ↦ 3 * (a / p) * (b / p ^ 2 + c / p ^ 3 + r p)) :=
        ((h1.const_mul 3).mul hrest).mono (by norm_num)
      have t3 : OInv 2 (fun p ↦ (b / p ^ 2 + c / p ^ 3 + r p) ^ 2) := by
        simpa only [sq] using (hrest.mul hrest).mono (by norm_num)
      exact hrest.mul ((t1.add t2).add t3)
    refine hA.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [u]; field_simp [hp0]; ring
  have hlog : OInv 4 (fun p ↦ Real.log (1 + u p) -
      (a / p + c₁ / p ^ 2 + (c - a * b + a ^ 3 / 3) / p ^ 3)) := by
    have hcomb := (((oInv_log_4 hu).add hr).sub (hu2.const_mul (1 / 2))).add (hu3.const_mul (1 / 3))
    refine hcomb.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [u, c₁]; field_simp [hp0]; ring
  let w : ℝ → ℝ := fun p ↦ p * Real.log (1 + u p) - a
  have hw_exp : OInv 3 (fun p ↦ w p - (c₁ / p + (c - a * b + a ^ 3 / 3) / p ^ 2)) := by
    refine hlog.mul_p.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [w]; field_simp [hp0]; ring
  have hw1 : OInv 1 w := by
    have hpoly : OInv 1 (fun p ↦ c₁ / p + (c - a * b + a ^ 3 / 3) / p ^ 2) :=
      (oInv_div c₁).add ((oInv_const_div (c - a * b + a ^ 3 / 3) 2).mono (by norm_num))
    refine ((hw_exp.mono (by norm_num)).add hpoly).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hw2 : OInv 3 (fun p ↦ w p ^ 2 - c₁ ^ 2 / p ^ 2) := by
    let g : ℝ → ℝ := fun p ↦ w p - c₁ / p
    have hg : OInv 2 g := by
      have h2' : OInv 2 (fun p ↦ (c - a * b + a ^ 3 / 3) / p ^ 2) :=
        oInv_const_div (c - a * b + a ^ 3 / 3) 2
      refine ((hw_exp.mono (by norm_num)).add h2').congr_eventually
        (Eventually.of_forall fun p ↦ by dsimp only [g]; ring)
    have hprod : OInv 3 (fun p ↦ g p * (2 * (c₁ / p) + g p)) := by
      have hlin : OInv 1 (fun p ↦ 2 * (c₁ / p) + g p) :=
        ((oInv_div c₁).const_mul 2).add (hg.mono (by norm_num))
      simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hg.mul hlin
    refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [g]; field_simp [hp0]; ring
  have hexp_w : OInv 3 (fun p ↦ Real.exp (w p) - (1 + c₁ / p + c₂ / p ^ 2)) := by
    have hcomb := ((oInv_exp_3 hw1).add hw_exp).add (hw2.const_mul (1 / 2))
    refine hcomb.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [c₂]; field_simp [hp0]; ring
  have hu_small := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hexp_w.const_mul (Real.exp a)).congr_eventually (hu_small.mono fun p hp ↦ ?_)
  have h1u : 0 < 1 + u p := by linarith [(abs_le.1 hp).1]
  have hpow : (1 + u p) ^ p = Real.exp a * Real.exp (w p) := by
    rw [Real.rpow_def_of_pos h1u, ← Real.exp_add]
    congr 1; dsimp only [w]; ring
  dsimp only; rw [hpow]; ring

/-- Order-2 version of `oInv_rpow_poly`: `(1 + a/p + b/p² + O(p⁻³)) ^ p =
`exp a * (1 + (b - a²/2)/p) + O(p⁻²)`. -/
private lemma oInv_rpow_poly2 (a b : ℝ) {r : ℝ → ℝ} (hr : OInv 3 r) :
    OInv 2 (fun p ↦ (1 + (a / p + b / p ^ 2 + r p)) ^ p -
      Real.exp a * (1 + (b - a ^ 2 / 2) / p)) := by
  let u : ℝ → ℝ := fun p ↦ a / p + b / p ^ 2 + r p
  have hu : OInv 1 u := ((oInv_div a).add ((oInv_const_div b 2).mono (by norm_num))).add
    (hr.mono (by norm_num))
  have hsmall := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  have hrest : OInv 2 (fun p ↦ b / p ^ 2 + r p) :=
    (oInv_const_div b 2).add (hr.mono (by norm_num))
  have hu2 : OInv 3 (fun p ↦ u p ^ 2 - a ^ 2 / p ^ 2) := by
    have hA : OInv 3 (fun p ↦ (b / p ^ 2 + r p) * (2 * (a / p) + (b / p ^ 2 + r p))) := by
      have h1 : OInv 1 (fun p ↦ 2 * (a / p) + (b / p ^ 2 + r p)) :=
        ((oInv_div a).const_mul 2).add (hrest.mono (by norm_num))
      simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hrest.mul h1
    refine hA.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [u]; field_simp [hp0]; ring
  have hu3 : OInv 3 (fun p ↦ u p ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul, show (1 : ℕ) + 1 + 1 = 3 by norm_num] using
      (hu.mul hu).mul hu
  have hlog : OInv 3 (fun p ↦ Real.log (1 + u p) - (a / p + (b - a ^ 2 / 2) / p ^ 2)) := by
    have hcomb := ((((oInv_log_4 hu).mono (by norm_num)).add hr).sub
      (hu2.const_mul (1 / 2))).add (hu3.const_mul (1 / 3))
    refine hcomb.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [u]; field_simp [hp0]; ring
  let w : ℝ → ℝ := fun p ↦ p * Real.log (1 + u p) - a
  have hw_exp : OInv 2 (fun p ↦ w p - (b - a ^ 2 / 2) / p) := by
    refine hlog.mul_p.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [w]; field_simp [hp0]; ring
  have hw1 : OInv 1 w := by
    have h1 := (hw_exp.mono (by norm_num)).add (oInv_div (b - a ^ 2 / 2))
    exact h1.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hw2 : OInv 2 (fun p ↦ w p ^ 2) := by
    simpa only [sq] using hw1.mul hw1
  have hexp_w : OInv 2 (fun p ↦ Real.exp (w p) - (1 + (b - a ^ 2 / 2) / p)) := by
    have hcomb := (((oInv_exp_3 hw1).mono (by norm_num)).add hw_exp).add (hw2.const_mul (1 / 2))
    exact hcomb.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  refine (hexp_w.const_mul (Real.exp a)).congr_eventually (hsmall.mono fun p hp ↦ ?_)
  have h1u : 0 < 1 + u p := by linarith [(abs_le.1 hp).1]
  have hpow : (1 + u p) ^ p = Real.exp a * Real.exp (w p) := by
    rw [Real.rpow_def_of_pos h1u, ← Real.exp_add]
    congr 1; dsimp only [w]; ring
  dsimp only; rw [hpow]; ring

private lemma oInv_mul_expand3 {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : OInv 3 (fun p ↦ f p - (a₀ + a₁ / p + a₂ / p ^ 2)))
    (hg : OInv 3 (fun p ↦ g p - (b₀ + b₁ / p + b₂ / p ^ 2))) :
    OInv 3 (fun p ↦ f p * g p -
      (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) / p + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) / p ^ 2)) := by
  let ef : ℝ → ℝ := fun p ↦ f p - (a₀ + a₁ / p + a₂ / p ^ 2)
  let eg : ℝ → ℝ := fun p ↦ g p - (b₀ + b₁ / p + b₂ / p ^ 2)
  have hf_bd : OInv 0 f := by
    have ha0 : OInv 0 (fun _ ↦ a₀) := by simpa only [pow_zero, div_one] using oInv_const_div a₀ 0
    have h0 : OInv 0 (fun p ↦ a₀ + a₁ / p + a₂ / p ^ 2) :=
      (ha0.add ((oInv_div a₁).mono (by norm_num))).add ((oInv_const_div a₂ 2).mono (by norm_num))
    exact ((hf.mono (by norm_num)).add h0).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hb0 : OInv 0 (fun _ ↦ b₀) := by simpa only [pow_zero, div_one] using oInv_const_div b₀ 0
  have hgb_bd : OInv 0 (fun p ↦ b₀ + b₁ / p + b₂ / p ^ 2) :=
    (hb0.add ((oInv_div b₁).mono (by norm_num))).add ((oInv_const_div b₂ 2).mono (by norm_num))
  have h1 : OInv 3 (fun p ↦ f p * eg p) := by
    simpa only [zero_add] using hf_bd.mul hg
  have h2 : OInv 3 (fun p ↦ ef p * (b₀ + b₁ / p + b₂ / p ^ 2)) := by
    simpa only [add_zero] using hf.mul hgb_bd
  have h3 : OInv 3 (fun p ↦ (a₁ * b₂ + a₂ * b₁) / p ^ 3) := oInv_const_div _ 3
  have h4 : OInv 3 (fun p ↦ (a₂ * b₂) / p ^ 4) := (oInv_const_div _ 4).mono (by norm_num)
  refine (((h1.add h2).add h3).add h4).congr_eventually
    ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
  have hp0 : p ≠ 0 := by linarith
  dsimp only [ef, eg]; field_simp [hp0]; ring

private lemma oInv_mul_expand2 {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : OInv 2 (fun p ↦ f p - (a₀ + a₁ / p)))
    (hg : OInv 2 (fun p ↦ g p - (b₀ + b₁ / p))) :
    OInv 2 (fun p ↦ f p * g p - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) / p)) := by
  let ef : ℝ → ℝ := fun p ↦ f p - (a₀ + a₁ / p)
  let eg : ℝ → ℝ := fun p ↦ g p - (b₀ + b₁ / p)
  have hf_bd : OInv 0 f := by
    have ha0 : OInv 0 (fun _ ↦ a₀) := by simpa only [pow_zero, div_one] using oInv_const_div a₀ 0
    have h0 : OInv 0 (fun p ↦ a₀ + a₁ / p) := ha0.add ((oInv_div a₁).mono (by norm_num))
    exact ((hf.mono (by norm_num)).add h0).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hb0 : OInv 0 (fun _ ↦ b₀) := by simpa only [pow_zero, div_one] using oInv_const_div b₀ 0
  have hgb_bd : OInv 0 (fun p ↦ b₀ + b₁ / p) := hb0.add ((oInv_div b₁).mono (by norm_num))
  have h1 : OInv 2 (fun p ↦ f p * eg p) := by simpa only [zero_add] using hf_bd.mul hg
  have h2 : OInv 2 (fun p ↦ ef p * (b₀ + b₁ / p)) := by simpa only [add_zero] using hf.mul hgb_bd
  have h3 : OInv 2 (fun p ↦ (a₁ * b₁) / p ^ 2) := oInv_const_div _ 2
  refine ((h1.add h2).add h3).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
  have hp0 : p ≠ 0 := by linarith
  dsimp only [ef, eg]; field_simp [hp0]; ring

private lemma oInv_inv_expand2 {f : ℝ → ℝ} {a₀ a₁ : ℝ} (ha₀ : a₀ ≠ 0)
    (hf : OInv 2 (fun p ↦ f p - (a₀ + a₁ / p))) :
    OInv 2 (fun p ↦ (f p)⁻¹ - (a₀⁻¹ - (a₁ / a₀ ^ 2) / p)) := by
  let u : ℝ → ℝ := fun p ↦ f p / a₀ - 1
  have hu_exp : OInv 2 (fun p ↦ u p - (a₁ / a₀) / p) := by
    refine (hf.const_mul a₀⁻¹).congr_eventually (Eventually.of_forall fun p ↦ ?_)
    dsimp only [u]; field_simp [ha₀]; ring
  have hu1 : OInv 1 u := by
    exact ((hu_exp.mono (by norm_num)).add (oInv_div (a₁ / a₀))).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hu2 : OInv 2 (fun p ↦ u p ^ 2) := by simpa only [sq] using hu1.mul hu1
  have hinv : OInv 2 (fun p ↦ (1 + u p)⁻¹ - (1 - (a₁ / a₀) / p)) := by
    have hcomb := (((oInv_inv_3 hu1).mono (by norm_num)).sub hu_exp).add hu2
    exact hcomb.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  refine (hinv.const_mul a₀⁻¹).congr_eventually (Eventually.of_forall fun p ↦ ?_)
  have h1u : 1 + u p = f p / a₀ := by dsimp only [u]; ring
  dsimp only; rw [h1u, inv_div]; field_simp [ha₀]

end AsymptoticCalculus

/-! ### Section 2: Eventual $O(p^{-2})$ upper bound for `choiBellmanConstant` -/

section UpperBound

private def asymQ : ℝ := Real.exp (-2) / (1 + Real.exp (-2))

private def asymX : ℝ := 2 * (1 - 2 * asymQ)

private def asymZ : ℝ := 4 * asymQ * (5 - 10 * asymQ + 4 * asymQ ^ 2)

private def asymD : ℝ := 2 * (1 - 4 * asymQ)

private lemma exp_neg_two_bounds : (1 : ℝ) / 8 < Real.exp (-2) ∧ Real.exp (-2) < 1 / 7 := by
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
  have h7 : (7 : ℝ) < Real.exp 2 := by nlinarith
  have h8 : Real.exp 2 < 8 := by nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg]
  exact ⟨by simpa only [one_div] using inv_strictAnti₀ (Real.exp_pos 2) h8,
    by simpa only [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 7) h7⟩

private lemma asymQ_bounds : (1 : ℝ) / 9 < asymQ ∧ asymQ < 1 / 8 := by
  have ⟨hlo, hhi⟩ := exp_neg_two_bounds
  have hpos : 0 < 1 + Real.exp (-2) := by positivity
  rw [asymQ]
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hpos]; linarith,
    by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith⟩

private lemma exp_neg_two_eq_asymQ : Real.exp (-2) = asymQ / (1 - asymQ) := by
  have h1 : 1 + Real.exp (-2) ≠ 0 := by positivity
  have h2 : 1 - asymQ ≠ 0 := by linarith [asymQ_bounds.2]
  rw [asymQ]
  field_simp [h1, h2]
  ring

private lemma one_add_half_asymX_eq : 1 + asymX / 2 = 2 / (1 + Real.exp (-2)) := by
  have h1 : 1 + Real.exp (-2) ≠ 0 := by positivity
  rw [asymX, asymQ]
  field_simp [h1]
  ring

private lemma log_one_add_half_asymX : Real.log (1 + asymX / 2) = -(2 * choiAlpha1) := by
  have ha1 : choiAlpha1 = 2⁻¹ * Real.log ((1 + Real.exp (-2)) / 2) := rfl
  rw [one_add_half_asymX_eq, ha1]
  have hpos : 0 < (1 + Real.exp (-2)) / 2 := by positivity
  rw [show 2 / (1 + Real.exp (-2)) = ((1 + Real.exp (-2)) / 2)⁻¹ by field_simp, Real.log_inv]
  ring

private lemma asymZ_ratio_eq :
    (asymZ / 2 - asymX) / (1 + asymX / 2) = -(1 - 6 * asymQ + 4 * asymQ ^ 2) := by
  have hne : 1 - asymQ ≠ 0 := by linarith [asymQ_bounds.2]
  have hM : 1 + asymX / 2 = 2 * (1 - asymQ) := by rw [asymX]; ring
  rw [hM, asymZ, asymX]
  field_simp [hne]
  ring

private lemma asym_piece2_cancel (k : ℝ) :
    ((1 + k) + (-k - asymX / 2) - (1 + asymX / 2) * Real.exp (-2) = 0) ∧
    (k * asymD + (asymX - asymZ / 2 + asymX * (-k - asymX / 2)) -
      ((1 + asymX / 2) * (Real.exp (-2) * (-2 * k - 2)) +
        (asymZ / 2 - asymX) * Real.exp (-2)) = 0) := by
  have hne : 1 - asymQ ≠ 0 := by linarith [asymQ_bounds.2]
  rw [exp_neg_two_eq_asymQ, asymX, asymZ, asymD]
  constructor <;> (field_simp [hne]; ring)

private lemma asym_piece2_c2_pos {k : ℝ} (hk : k = 3 / 2 ∨ k = -3 / 2) :
    0 < (k * asymD ^ 2 / 2 - k * asymD - asymD ^ 2 / 2) +
      ((k * asymX + asymZ + 25) + asymX * (asymX - asymZ / 2) +
        (asymZ - asymX + asymX ^ 2 / 2) * (-k - asymX / 2)) -
      ((1 + asymX / 2) * (Real.exp (-2) * (-4 * k - 8 / 3 + (2 * k + 2) ^ 2 / 2)) +
        (asymZ / 2 - asymX) * (Real.exp (-2) * (-2 * k - 2)) + (-25 - asymZ) * Real.exp (-2)) := by
  have ⟨hqlo, hqhi⟩ := asymQ_bounds
  have ⟨helo, hehi⟩ := exp_neg_two_bounds
  have hx : 3 / 2 < asymX ∧ asymX < 14 / 9 := by rw [asymX]; constructor <;> linarith
  have hd : 1 < asymD ∧ asymD < 10 / 9 := by rw [asymD]; constructor <;> linarith
  have hz : 1 < asymZ ∧ asymZ < 2 := by
    rw [asymZ]
    have hsq : (1 / 9 : ℝ) ^ 2 < asymQ ^ 2 ∧ asymQ ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      constructor <;> nlinarith
    constructor <;> nlinarith
  rcases hk with rfl | rfl <;> nlinarith

private def ubLam (p : ℝ) : ℝ := 1 - asymX / p ^ 2 - asymZ / p ^ 3 + 50 / p ^ 4

private def ubMidRatio (p : ℝ) : ℝ := 1 + p * (p - 2) / 2 * (1 - ubLam p)

private def ubC (p : ℝ) : ℝ := (p / 2) * (ubMidRatio p) ^ (-(1 / p))

private lemma oInv_ubLam_neg_pow :
    OInv 3 (fun p ↦ (ubLam p) ^ (-(p - 1)) -
      (1 + asymX / p + (asymZ - asymX + asymX ^ 2 / 2) / p ^ 2)) := by
  have hlam_p := oInv_rpow_poly 0 (-asymX) (-asymZ) (r := fun p ↦ 50 / p ^ 4)
    (oInv_const_div 50 4)
  have hpow : OInv 3 (fun p ↦ (ubLam p) ^ p -
      (1 + (-asymX) / p + (-asymZ + (-asymX) ^ 2 / 2) / p ^ 2)) := by
    refine hlam_p.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [ubLam]; simp only [Real.exp_zero, one_mul, zero_div, zero_add, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, sub_zero, add_zero]
    ring_nf
  -- Invert `(ubLam p) ^ p` using `oInv_inv_3`:
  let v : ℝ → ℝ := fun p ↦ (ubLam p) ^ p - 1
  have hv_exp : OInv 3 (fun p ↦ v p - ((-asymX) / p + (-asymZ + asymX ^ 2 / 2) / p ^ 2)) := by
    refine hpow.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    dsimp only [v]; ring
  have hv1 : OInv 1 v := by
    have hpoly : OInv 1 (fun p ↦ (-asymX) / p + (-asymZ + asymX ^ 2 / 2) / p ^ 2) :=
      (oInv_div (-asymX)).add ((oInv_const_div _ 2).mono (by norm_num))
    exact ((hv_exp.mono (by norm_num)).add hpoly).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hv2 : OInv 3 (fun p ↦ v p ^ 2 - asymX ^ 2 / p ^ 2) := by
    let g : ℝ → ℝ := fun p ↦ v p - (-asymX) / p
    have hg : OInv 2 g := by
      have h2' := oInv_const_div (-asymZ + asymX ^ 2 / 2) 2
      exact ((hv_exp.mono (by norm_num)).add h2').congr_eventually
        (Eventually.of_forall fun p ↦ by dsimp only [g]; ring)
    have hprod : OInv 3 (fun p ↦ g p * (2 * ((-asymX) / p) + g p)) := by
      have hlin : OInv 1 (fun p ↦ 2 * ((-asymX) / p) + g p) :=
        ((oInv_div (-asymX)).const_mul 2).add (hg.mono (by norm_num))
      simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hg.mul hlin
    refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [g]; field_simp [hp0]; ring
  have hinv_p : OInv 3 (fun p ↦ ((ubLam p) ^ p)⁻¹ -
      (1 + asymX / p + (asymZ + asymX ^ 2 / 2) / p ^ 2)) := by
    have hcomb := ((oInv_inv_3 hv1).sub hv_exp).add hv2
    refine hcomb.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have h1v : 1 + v p = (ubLam p) ^ p := by dsimp only [v]; ring
    dsimp only; rw [h1v]; field_simp [hp0]; ring
  have hlam_exp : OInv 3 (fun p ↦ ubLam p - (1 + 0 / p + (-asymX) / p ^ 2)) := by
    have hr : OInv 3 (fun p ↦ -asymZ / p ^ 3 + 50 / p ^ 4) :=
      (oInv_const_div (-asymZ) 3).add ((oInv_const_div 50 4).mono (by norm_num))
    refine hr.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    dsimp only [ubLam]; ring
  have hmul := oInv_mul_expand3 hinv_p hlam_exp
  have hlam_pos : ∀ᶠ p : ℝ in atTop, 0 < ubLam p := by
    have h1 : OInv 1 (fun p ↦ ubLam p - 1) := by
      have h' : OInv 1 (fun p ↦ -asymX / p ^ 2 - asymZ / p ^ 3 + 50 / p ^ 4) :=
        (((oInv_const_div (-asymX) 2).mono (by norm_num)).sub
          ((oInv_const_div asymZ 3).mono (by norm_num))).add
          ((oInv_const_div 50 4).mono (by norm_num))
      exact h'.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [ubLam]; ring)
    exact (h1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ by
      linarith [(abs_le.1 hp).1]
  refine hmul.congr_eventually (hlam_pos.mono fun p hp ↦ ?_)
  have hrew : ((ubLam p) ^ p)⁻¹ * ubLam p = (ubLam p) ^ (-(p - 1)) := by
    rw [← Real.rpow_neg hp.le, ← Real.rpow_add_one hp.ne']
    congr 1; ring
  dsimp only; rw [hrew]; ring

private lemma oInv_ubC_sub_approx : OInv 2 (fun p ↦ ubC p - choiSuppressionApprox p) := by
  let M₀ : ℝ := 1 + asymX / 2
  have hM₀_pos : 0 < M₀ := by
    dsimp only [M₀]; rw [one_add_half_asymX_eq]; positivity
  let r₁ : ℝ := (asymZ / 2 - asymX) / M₀
  have hr₁ : r₁ = -(1 - 6 * asymQ + 4 * asymQ ^ 2) := asymZ_ratio_eq
  have hmid_exp : OInv 2 (fun p ↦ ubMidRatio p / M₀ - (1 + r₁ / p)) := by
    have hrest : OInv 2 (fun p ↦ (-25 - asymZ) / M₀ / p ^ 2 + (50 / M₀) / p ^ 3) :=
      (oInv_const_div _ 2).add ((oInv_const_div _ 3).mono (by norm_num))
    refine hrest.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have h2x : (2 + asymX : ℝ) ≠ 0 := by dsimp only [M₀] at hM₀_pos; linarith
    dsimp only [ubMidRatio, ubLam, M₀, r₁]; field_simp [hp0, h2x]; ring
  let u : ℝ → ℝ := fun p ↦ ubMidRatio p / M₀ - 1
  have hu_exp : OInv 2 (fun p ↦ u p - r₁ / p) := by
    refine hmid_exp.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [u]; ring)
  have hu1 : OInv 1 u :=
    ((hu_exp.mono (by norm_num)).add (oInv_div r₁)).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hu2 : OInv 2 (fun p ↦ u p ^ 2) := by simpa only [sq] using hu1.mul hu1
  have hu3 : OInv 2 (fun p ↦ u p ^ 3) := by
    simpa only [pow_succ, pow_zero, one_mul, show (1 : ℕ) + 1 + 1 = 3 by norm_num] using
      ((hu1.mul hu1).mul hu1).mono (by norm_num : 2 ≤ 3)
  have hlog_u : OInv 2 (fun p ↦ Real.log (1 + u p) - r₁ / p) := by
    have hcomb := ((((oInv_log_4 hu1).mono (by norm_num)).add hu_exp).sub
      (hu2.const_mul (1 / 2))).add (hu3.const_mul (1 / 3))
    exact hcomb.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hlog_mid : OInv 2 (fun p ↦ Real.log (ubMidRatio p) - (-(2 * choiAlpha1) + r₁ / p)) := by
    have hu_small := hu1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
    refine hlog_u.congr_eventually (hu_small.mono fun p hp ↦ ?_)
    have h1u_pos : 0 < 1 + u p := by linarith [(abs_le.1 hp).1]
    have hmid_eq : ubMidRatio p = M₀ * (1 + u p) := by
      dsimp only [u]; field_simp [hM₀_pos.ne']; ring
    dsimp only
    rw [hmid_eq, Real.log_mul hM₀_pos.ne' h1u_pos.ne', log_one_add_half_asymX]
    ring
  let w : ℝ → ℝ := fun p ↦ -(1 / p) * Real.log (ubMidRatio p)
  have hw_exp : OInv 3 (fun p ↦ w p - (2 * choiAlpha1 / p + (-r₁) / p ^ 2)) := by
    have hinv_p : OInv 1 (fun p ↦ -(1 / p)) := by
      simpa only [neg_div] using oInv_div (-1)
    refine (hinv_p.mul hlog_mid).congr_eventually
      ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [w]; field_simp [hp0]; ring
  have hw1 : OInv 1 w := by
    have hpoly : OInv 1 (fun p ↦ 2 * choiAlpha1 / p + (-r₁) / p ^ 2) :=
      (oInv_div (2 * choiAlpha1)).add ((oInv_const_div (-r₁) 2).mono (by norm_num))
    exact ((hw_exp.mono (by norm_num)).add hpoly).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hw2 : OInv 3 (fun p ↦ w p ^ 2 - (2 * choiAlpha1) ^ 2 / p ^ 2) := by
    let g : ℝ → ℝ := fun p ↦ w p - 2 * choiAlpha1 / p
    have hg : OInv 2 g :=
      ((hw_exp.mono (by norm_num)).add (oInv_const_div (-r₁) 2)).congr_eventually
        (Eventually.of_forall fun p ↦ by dsimp only [g]; ring)
    have hlin : OInv 1 (fun p ↦ 2 * (2 * choiAlpha1 / p) + g p) :=
      ((oInv_div (2 * choiAlpha1)).const_mul 2).add (hg.mono (by norm_num))
    have hprod : OInv 3 (fun p ↦ g p * (2 * (2 * choiAlpha1 / p) + g p)) := by
      simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hg.mul hlin
    refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [g]; field_simp [hp0]; ring
  have hexp_w :
      OInv 3 (fun p ↦ Real.exp (w p) - (1 + 2 * choiAlpha1 / p + 2 * choiAlpha2 / p ^ 2)) := by
    have hcomb := ((oInv_exp_3 hw1).add hw_exp).add (hw2.const_mul (1 / 2))
    refine hcomb.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have ha2_def : choiAlpha2 = choiAlpha1 ^ 2 + 2⁻¹ - 3 * asymQ + 2 * asymQ ^ 2 := rfl
    have ha2 : 2 * choiAlpha2 = -r₁ + (2 * choiAlpha1) ^ 2 / 2 := by
      rw [hr₁, ha2_def]; ring
    dsimp only; rw [ha2]; field_simp [hp0]; ring
  have hmid_pos : ∀ᶠ p : ℝ in atTop, 0 < ubMidRatio p := by
    have hu_small := hu1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
    exact hu_small.mono fun p hp ↦ by
      have h1u : 0 < 1 + u p := by linarith [(abs_le.1 hp).1]
      have heq : ubMidRatio p = M₀ * (1 + u p) := by dsimp only [u]; field_simp [hM₀_pos.ne']; ring
      rw [heq]; exact mul_pos hM₀_pos h1u
  refine ((hexp_w.mul_p).const_mul (1 / 2)).congr_eventually
    ((hmid_pos.and (eventually_ge_atTop (2 : ℝ))).mono fun p ⟨hmp, hp2⟩ ↦ ?_)
  have hp0 : p ≠ 0 := by linarith
  have hmax : max p (p / (p - 1)) = p := max_eq_left (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hrpow : (ubMidRatio p) ^ (-(1 / p)) = Real.exp (w p) := by
    rw [Real.rpow_def_of_pos hmp]; congr 1; dsimp only [w]; ring
  have happrox : choiSuppressionApprox p = p / 2 + choiAlpha1 + choiAlpha2 / p := by
    have h2 := two_mul_choiSuppressionApprox_sub_one p
    rw [hmax] at h2
    have h2a : 2 * choiAlpha2 / p = 2 * (choiAlpha2 / p) := by ring
    linarith
  dsimp only [ubC]
  rw [happrox, hrpow]
  field_simp [hp0]

private lemma ub_piece2_endpoint_pos {k : ℝ} (hk : k = 3 / 2 ∨ k = -3 / 2) :
    ∀ᶠ p : ℝ in atTop,
      let u_t : ℝ := 1 + asymD / p ^ 2
      let u : ℝ := 1 + k / p
      let s : ℝ := 1 - 2 * u / p
      0 < u_t ^ p + p * u_t ^ (p - 1) * (u - u_t) +
        (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * s - (p - 2)) -
        ubMidRatio p * s ^ p := by
  have hut_p := oInv_rpow_poly 0 asymD 0 (r := fun _ ↦ 0) (oInv_zero 4)
  have hut_p' : OInv 3 (fun p ↦ (1 + asymD / p ^ 2) ^ p -
      (1 + asymD / p + (asymD ^ 2 / 2) / p ^ 2)) := by
    refine hut_p.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    simp only [Real.exp_zero, one_mul, zero_div, zero_add, zero_pow, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_mul, sub_zero, add_zero]
  have hut_inv : OInv 3 (fun p ↦ (1 + asymD / p ^ 2)⁻¹ - (1 + 0 / p + (-asymD) / p ^ 2)) := by
    have hu : OInv 1 (fun p ↦ asymD / p ^ 2) := (oInv_const_div asymD 2).mono (by norm_num)
    have h4 : OInv 3 (fun p ↦ (asymD / p ^ 2) ^ 2) := by
      have := (oInv_const_div asymD 2).mul (oInv_const_div asymD 2)
      exact (this.mono (by norm_num : 3 ≤ 4)).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    refine ((oInv_inv_3 hu).add h4).congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hut_pm1 : OInv 3 (fun p ↦ (1 + asymD / p ^ 2) ^ (p - 1) -
      (1 + asymD / p + (asymD ^ 2 / 2 - asymD) / p ^ 2)) := by
    have hm := oInv_mul_expand3 hut_p' hut_inv
    refine hm.congr_eventually ((eventually_ge_atTop (max 2 (|asymD| + 1))).mono fun p hp ↦ ?_)
    have h1 : 0 < 1 + asymD / p ^ 2 := by
      have hp2 : 2 ≤ p := le_trans (le_max_left 2 (|asymD| + 1)) hp
      have hpd : |asymD| + 1 ≤ p := le_trans (le_max_right _ _) hp
      have hp2_pos : 0 < p ^ 2 := pow_pos (by linarith) 2
      have hdiv : |asymD / p ^ 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hp2_pos, div_le_iff₀ hp2_pos]
        nlinarith [abs_nonneg asymD]
      linarith [(abs_le.1 hdiv).1]
    have hpow :
        (1 + asymD / p ^ 2) ^ p * (1 + asymD / p ^ 2)⁻¹ = (1 + asymD / p ^ 2) ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add h1, sub_eq_add_neg]
    dsimp only; rw [hpow]; ring
  have hT : OInv 3 (fun p ↦ (1 + asymD / p ^ 2) ^ p +
      p * (1 + asymD / p ^ 2) ^ (p - 1) * (1 + k / p - (1 + asymD / p ^ 2)) -
      ((1 + k) + (k * asymD) / p + (k * asymD ^ 2 / 2 - k * asymD - asymD ^ 2 / 2) / p ^ 2)) := by
    have hfac : OInv 3 (fun p ↦
        p * (1 + k / p - (1 + asymD / p ^ 2)) - (k + (-asymD) / p + 0 / p ^ 2)) := by
      refine (oInv_zero 3).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
      have hp0 : p ≠ 0 := by linarith
      field_simp [hp0]; ring
    have hm := oInv_mul_expand3 hut_pm1 hfac
    refine (hut_p'.add hm).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only; field_simp [hp0]; ring
  -- Linear part `(p/2) * ubLam^(-(p-1)) * (p*ubLam*s - (p-2))`:
  have hlin_fac : OInv 3 (fun p ↦ (p / 2) * (p * ubLam p * (1 - 2 * (1 + k / p) / p) - (p - 2)) -
      ((-k - asymX / 2) + (asymX - asymZ / 2) / p + (k * asymX + asymZ + 25) / p ^ 2)) := by
    have hr : OInv 3 (fun p ↦ (k * asymZ - 50) / p ^ 3 + (-50 * k) / p ^ 4) :=
      (oInv_const_div _ 3).add ((oInv_const_div _ 4).mono (by norm_num))
    refine hr.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [ubLam]; field_simp [hp0]; ring
  have hL := oInv_mul_expand3 oInv_ubLam_neg_pow hlin_fac
  -- RHS `ubMidRatio p * s ^ p`:
  have hmid : OInv 3 (fun p ↦ ubMidRatio p -
      ((1 + asymX / 2) + (asymZ / 2 - asymX) / p + (-25 - asymZ) / p ^ 2)) := by
    refine (oInv_const_div 50 3).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [ubMidRatio, ubLam]; field_simp [hp0]; ring
  have hs_p : OInv 3 (fun p ↦ (1 - 2 * (1 + k / p) / p) ^ p -
      (Real.exp (-2) + (Real.exp (-2) * (-2 * k - 2)) / p +
        (Real.exp (-2) * (-4 * k - 8 / 3 + (2 * k + 2) ^ 2 / 2)) / p ^ 2)) := by
    have hsp := oInv_rpow_poly (-2) (-2 * k) 0 (r := fun _ ↦ 0) (oInv_zero 4)
    refine hsp.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have harg : 1 + (-2 / p + -2 * k / p ^ 2 + 0 / p ^ 3 + 0) = 1 - 2 * (1 + k / p) / p := by
      field_simp [hp0]; ring
    dsimp only; rw [harg]; ring
  have hR := oInv_mul_expand3 hmid hs_p
  -- Combine `hT + hL - hR`:
  have htot := (hT.add hL).sub hR
  obtain ⟨hc0, hc1⟩ := asym_piece2_cancel k
  let c₂ : ℝ := (k * asymD ^ 2 / 2 - k * asymD - asymD ^ 2 / 2) +
    ((k * asymX + asymZ + 25) + asymX * (asymX - asymZ / 2) +
      (asymZ - asymX + asymX ^ 2 / 2) * (-k - asymX / 2)) -
    ((1 + asymX / 2) * (Real.exp (-2) * (-4 * k - 8 / 3 + (2 * k + 2) ^ 2 / 2)) +
      (asymZ / 2 - asymX) * (Real.exp (-2) * (-2 * k - 2)) + (-25 - asymZ) * Real.exp (-2))
  have hc2_pos : 0 < c₂ := asym_piece2_c2_pos hk
  have htot' : OInv 3 (fun p ↦ (1 + asymD / p ^ 2) ^ p +
      p * (1 + asymD / p ^ 2) ^ (p - 1) * (1 + k / p - (1 + asymD / p ^ 2)) +
      (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * (1 - 2 * (1 + k / p) / p) - (p - 2)) -
      ubMidRatio p * (1 - 2 * (1 + k / p) / p) ^ p - c₂ / p ^ 2) := by
    refine htot.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [c₂]
    have hrew : (1 + k) + (-k - asymX / 2) - (1 + asymX / 2) * Real.exp (-2) = 0 := hc0
    have hrew1 : k * asymD + (asymX - asymZ / 2 + asymX * (-k - asymX / 2)) -
        ((1 + asymX / 2) * (Real.exp (-2) * (-2 * k - 2)) +
          (asymZ / 2 - asymX) * Real.exp (-2)) = 0 := hc1
    linear_combination -hrew - hrew1 / p
  exact (htot'.eventually_pos_div hc2_pos).mono fun p hp ↦ by
    dsimp only; linarith

private lemma ub_piece1_eventually :
    ∀ᶠ p : ℝ in atTop,
      let a : ℝ := 1 - 2 / p - 3 / p ^ 2
      (ubLam p) ^ (-(p - 2)) ≤ (1 + 3 / (2 * p)) ^ (p - 1) ∧
      ubMidRatio p * a ^ p ≤ (1 + 3 / (2 * p)) ^ p +
        (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * a - (p - 2)) := by
  -- 1. `(1 + 3/(2p))^(p-1) = exp(3/2) + O(1/p)` vs `ubLam^(-(p-2)) = 1 + O(1/p)`
  have he32 : (5 / 2 : ℝ) < Real.exp (3 / 2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h1a_p :
      OInv 2 (fun p ↦ (1 + 3 / (2 * p)) ^ p - Real.exp (3 / 2) * (1 + (-(9 / 8)) / p)) := by
    have h := oInv_rpow_poly2 (3 / 2) 0 (r := fun _ ↦ 0) (oInv_zero 3)
    refine h.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have harg : 1 + (3 / 2 / p + 0 / p ^ 2 + 0) = 1 + 3 / (2 * p) := by field_simp [hp0]; ring
    dsimp only; rw [harg]; ring
  have h1a_pm1 : OInv 1 (fun p ↦ (1 + 3 / (2 * p)) ^ (p - 1) - Real.exp (3 / 2)) := by
    have h1 : OInv 1 (fun p ↦ (1 + 3 / (2 * p)) ^ p - Real.exp (3 / 2)) := by
      have h2 := (h1a_p.mono (by norm_num)).add (oInv_div (Real.exp (3 / 2) * (-(9 / 8))))
      exact h2.congr_eventually (Eventually.of_forall fun p ↦ by ring)
    have hinv : OInv 1 (fun p ↦ (1 + 3 / (2 * p))⁻¹ - 1) := by
      have h0 : OInv 2 (fun p ↦ (1 + 3 / (2 * p)) - (1 + (3 / 2) / p)) :=
        (oInv_zero 2).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ by
          have hp0 : p ≠ 0 := by linarith
          field_simp [hp0]; ring)
      have h := oInv_inv_expand2 (a₀ := 1) (a₁ := 3 / 2) one_ne_zero h0
      exact ((h.mono (by norm_num)).add (oInv_div (-(3 / 2)))).congr_eventually
        (Eventually.of_forall fun p ↦ by norm_num; ring)
    have hprod : OInv 1 (fun p ↦ ((1 + 3 / (2 * p)) ^ p - Real.exp (3 / 2)) * (1 + 3 / (2 * p))⁻¹ +
        Real.exp (3 / 2) * ((1 + 3 / (2 * p))⁻¹ - 1)) := by
      have hinv_bd : OInv 0 (fun p ↦ (1 + 3 / (2 * p))⁻¹) :=
        ((hinv.mono (by norm_num)).add
          (by simpa only [pow_zero, div_one] using oInv_const_div 1 0)).congr_eventually
          (Eventually.of_forall fun p ↦ by ring)
      have hmul : OInv 1 (fun p ↦ ((1 + 3 / (2 * p)) ^ p - Real.exp (3 / 2)) *
          (1 + 3 / (2 * p))⁻¹) := by
        simpa only [add_zero] using h1.mul hinv_bd
      exact hmul.add (hinv.const_mul (Real.exp (3 / 2)))
    refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hpos : 0 < 1 + 3 / (2 * p) := by positivity
    have hpow : (1 + 3 / (2 * p)) ^ p * (1 + 3 / (2 * p))⁻¹ = (1 + 3 / (2 * p)) ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, sub_eq_add_neg]
    dsimp only; rw [← hpow]; ring
  have hlam_pm2 : OInv 1 (fun p ↦ (ubLam p) ^ (-(p - 2)) - 1) := by
    have h1 : OInv 1 (fun p ↦ (ubLam p) ^ (-(p - 1)) - 1) := by
      have h' := (oInv_ubLam_neg_pow.mono (by norm_num)).add
        ((oInv_div asymX).add
          ((oInv_const_div (asymZ - asymX + asymX ^ 2 / 2) 2).mono (by norm_num)))
      exact h'.congr_eventually (Eventually.of_forall fun p ↦ by ring)
    have h2 : OInv 1 (fun p ↦ ubLam p - 1) := by
      have h' := (((oInv_const_div (-asymX) 2).mono (j := 1) (by norm_num)).sub
        ((oInv_const_div asymZ 3).mono (j := 1) (by norm_num))).add
        ((oInv_const_div 50 4).mono (j := 1) (by norm_num))
      exact h'.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [ubLam]; ring)
    have hlam_bd : OInv 0 ubLam :=
      ((h2.mono (by norm_num)).add
        (by simpa only [pow_zero, div_one] using oInv_const_div 1 0)).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hmul : OInv 1 (fun p ↦ ((ubLam p) ^ (-(p - 1)) - 1) * ubLam p) := by
      simpa only [add_zero] using h1.mul hlam_bd
    have hprod : OInv 1 (fun p ↦ ((ubLam p) ^ (-(p - 1)) - 1) * ubLam p + (ubLam p - 1)) :=
      hmul.add h2
    refine hprod.congr_eventually ((h2.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono
      fun p hp ↦ ?_)
    have hpos : 0 < ubLam p := by linarith [(abs_le.1 hp).1]
    have hpow : (ubLam p) ^ (-(p - 1)) * ubLam p = (ubLam p) ^ (-(p - 2)) := by
      rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    dsimp only; rw [← hpow]; ring
  have hcond1 : ∀ᶠ p : ℝ in atTop, (ubLam p) ^ (-(p - 2)) ≤ (1 + 3 / (2 * p)) ^ (p - 1) := by
    have hdiff := h1a_pm1.sub hlam_pm2
    exact (hdiff.eventually_pos_div (k := 0) (c := Real.exp (3 / 2) - 1) (by linarith)).mono
      fun p hp ↦ by simp only [pow_zero, div_one] at hp; linarith
  -- 2. At `a = 1 - 2/p - 3/p^2`: limit of `LHS - RHS` is `exp(3/2) - 5/2 > 0`
  have ha_p : OInv 1 (fun p ↦ (1 - 2 / p - 3 / p ^ 2) ^ p - Real.exp (-2)) := by
    have h := oInv_rpow_poly2 (-2) (-3) (r := fun _ ↦ 0) (oInv_zero 3)
    have h' := (h.mono (by norm_num)).add (oInv_div (Real.exp (-2) * (-3 - (-2) ^ 2 / 2)))
    refine h'.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    have harg : 1 + (-2 / p + -3 / p ^ 2 + 0) = 1 - 2 / p - 3 / p ^ 2 := by ring
    dsimp only; rw [harg]; ring
  have hmid0 : OInv 1 (fun p ↦ ubMidRatio p - (1 + asymX / 2)) := by
    have h' := ((oInv_div (asymZ / 2 - asymX)).add
      ((oInv_const_div (-25 - asymZ) 2).mono (by norm_num))).add
      ((oInv_const_div 50 3).mono (by norm_num))
    refine h'.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [ubMidRatio, ubLam]; field_simp [hp0]; ring
  have hlin0 : OInv 1 (fun p ↦ (p / 2) * (ubLam p) ^ (-(p - 1)) *
      (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2)) - (-3 / 2 - asymX / 2)) := by
    have hfac : OInv 1 (fun p ↦ (p / 2) * (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2)) -
        (-3 / 2 - asymX / 2)) := by
      have h' := (((oInv_div (asymX - asymZ / 2)).add
        ((oInv_const_div ((3 / 2) * asymX + asymZ + 25) 2).mono (by norm_num))).add
        ((oInv_const_div ((3 / 2) * asymZ - 50) 3).mono (by norm_num))).add
        ((oInv_const_div (-75) 4).mono (by norm_num))
      refine h'.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
      have hp0 : p ≠ 0 := by linarith
      dsimp only [ubLam]; field_simp [hp0]; ring
    have hlp : OInv 1 (fun p ↦ (ubLam p) ^ (-(p - 1)) - 1) :=
      ((oInv_ubLam_neg_pow.mono (by norm_num)).add
        ((oInv_div asymX).add
          ((oInv_const_div (asymZ - asymX + asymX ^ 2 / 2) 2).mono (by norm_num)))).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hfac_bd : OInv 0 (fun p ↦ (p / 2) * (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2))) :=
      ((hfac.mono (by norm_num)).add
        (by simpa only [pow_zero, div_one] using
          oInv_const_div (-3 / 2 - asymX / 2) 0)).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hmul1 : OInv 1 (fun p ↦ ((ubLam p) ^ (-(p - 1)) - 1) *
        ((p / 2) * (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2)))) := by
      simpa only [add_zero] using hlp.mul hfac_bd
    have hm : OInv 1 (fun p ↦ ((ubLam p) ^ (-(p - 1)) - 1) *
        ((p / 2) * (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2))) +
        ((p / 2) * (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2)) - (-3 / 2 - asymX / 2))) :=
      hmul1.add hfac
    exact hm.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hrhs0 : OInv 1 (fun p ↦ ubMidRatio p * (1 - 2 / p - 3 / p ^ 2) ^ p -
      (1 + asymX / 2) * Real.exp (-2)) := by
    have hmid_bd : OInv 0 ubMidRatio :=
      ((hmid0.mono (by norm_num)).add
        (by simpa only [pow_zero, div_one] using oInv_const_div (1 + asymX / 2) 0)).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hmul2 : OInv 1 (fun p ↦ ubMidRatio p * ((1 - 2 / p - 3 / p ^ 2) ^ p - Real.exp (-2))) := by
      simpa only [zero_add] using hmid_bd.mul ha_p
    have hm : OInv 1 (fun p ↦ ubMidRatio p * ((1 - 2 / p - 3 / p ^ 2) ^ p - Real.exp (-2)) +
        (ubMidRatio p - (1 + asymX / 2)) * Real.exp (-2)) :=
      hmul2.add
        ((hmid0.const_mul (Real.exp (-2))).congr_eventually (Eventually.of_forall fun p ↦ by ring))
    exact hm.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have h1a0 : OInv 1 (fun p ↦ (1 + 3 / (2 * p)) ^ p - Real.exp (3 / 2)) :=
    ((h1a_p.mono (by norm_num)).add (oInv_div (Real.exp (3 / 2) * (-(9 / 8))))).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hcancel : (-3 / 2 - asymX / 2) - (1 + asymX / 2) * Real.exp (-2) = -(5 / 2) := by
    have h := (asym_piece2_cancel (3 / 2)).1; linarith
  have hcond2 : ∀ᶠ p : ℝ in atTop,
      ubMidRatio p * (1 - 2 / p - 3 / p ^ 2) ^ p ≤ (1 + 3 / (2 * p)) ^ p +
        (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2)) := by
    have htot := (h1a0.add hlin0).sub hrhs0
    exact (htot.eventually_pos_div (k := 0) (c := Real.exp (3 / 2) - 5 / 2) (by linarith)).mono
      fun p hp ↦ by simp only [pow_zero, div_one] at hp; linarith
  exact hcond1.and hcond2

private lemma ub_piece3_eventually :
    ∀ᶠ p : ℝ in atTop,
      let b : ℝ := 1 - 2 / p + 3 / p ^ 2
      ubMidRatio p * b ^ p ≤
        (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * b - (p - 2)) ∧
      ubMidRatio p * (1 / ubLam p) ^ p ≤ p * (ubLam p) ^ (-(p - 1)) := by
  have hb_p : OInv 1 (fun p ↦ (1 - 2 / p + 3 / p ^ 2) ^ p - Real.exp (-2)) := by
    have h := oInv_rpow_poly2 (-2) 3 (r := fun _ ↦ 0) (oInv_zero 3)
    have h' := (h.mono (by norm_num)).add (oInv_div (Real.exp (-2) * (3 - (-2) ^ 2 / 2)))
    refine h'.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    have harg : 1 + (-2 / p + 3 / p ^ 2 + 0) = 1 - 2 / p + 3 / p ^ 2 := by ring
    dsimp only; rw [harg]; ring
  have hmid0 : OInv 1 (fun p ↦ ubMidRatio p - (1 + asymX / 2)) := by
    have h' := ((oInv_div (asymZ / 2 - asymX)).add
      ((oInv_const_div (-25 - asymZ) 2).mono (by norm_num))).add
      ((oInv_const_div 50 3).mono (by norm_num))
    refine h'.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [ubMidRatio, ubLam]; field_simp [hp0]; ring
  have hlin0 : OInv 1 (fun p ↦ (p / 2) * (ubLam p) ^ (-(p - 1)) *
      (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2)) - (3 / 2 - asymX / 2)) := by
    have hfac : OInv 1 (fun p ↦ (p / 2) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2)) -
        (3 / 2 - asymX / 2)) := by
      have h' := (((oInv_div (asymX - asymZ / 2)).add
        ((oInv_const_div (-(3 / 2) * asymX + asymZ + 25) 2).mono (by norm_num))).add
        ((oInv_const_div (-(3 / 2) * asymZ - 50) 3).mono (by norm_num))).add
        ((oInv_const_div 75 4).mono (by norm_num))
      refine h'.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
      have hp0 : p ≠ 0 := by linarith
      dsimp only [ubLam]; field_simp [hp0]; ring
    have hlp : OInv 1 (fun p ↦ (ubLam p) ^ (-(p - 1)) - 1) :=
      ((oInv_ubLam_neg_pow.mono (by norm_num)).add
        ((oInv_div asymX).add
          ((oInv_const_div (asymZ - asymX + asymX ^ 2 / 2) 2).mono (by norm_num)))).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hfac_bd : OInv 0 (fun p ↦ (p / 2) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2))) :=
      ((hfac.mono (by norm_num)).add
        (by simpa only [pow_zero, div_one] using
          oInv_const_div (3 / 2 - asymX / 2) 0)).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hmul1 : OInv 1 (fun p ↦ ((ubLam p) ^ (-(p - 1)) - 1) *
        ((p / 2) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2)))) := by
      simpa only [add_zero] using hlp.mul hfac_bd
    have hm : OInv 1 (fun p ↦ ((ubLam p) ^ (-(p - 1)) - 1) *
        ((p / 2) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2))) +
        ((p / 2) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2)) - (3 / 2 - asymX / 2))) :=
      hmul1.add hfac
    exact hm.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hrhs0 : OInv 1 (fun p ↦ ubMidRatio p * (1 - 2 / p + 3 / p ^ 2) ^ p -
      (1 + asymX / 2) * Real.exp (-2)) := by
    have hmid_bd : OInv 0 ubMidRatio :=
      ((hmid0.mono (by norm_num)).add
        (by simpa only [pow_zero, div_one] using oInv_const_div (1 + asymX / 2) 0)).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hmul2 : OInv 1 (fun p ↦ ubMidRatio p * ((1 - 2 / p + 3 / p ^ 2) ^ p - Real.exp (-2))) := by
      simpa only [zero_add] using hmid_bd.mul hb_p
    have hm : OInv 1 (fun p ↦ ubMidRatio p * ((1 - 2 / p + 3 / p ^ 2) ^ p - Real.exp (-2)) +
        (ubMidRatio p - (1 + asymX / 2)) * Real.exp (-2)) :=
      hmul2.add
        ((hmid0.const_mul (Real.exp (-2))).congr_eventually (Eventually.of_forall fun p ↦ by ring))
    exact hm.congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hcancel : (3 / 2 - asymX / 2) - (1 + asymX / 2) * Real.exp (-2) = 1 / 2 := by
    have h := (asym_piece2_cancel (-3 / 2)).1; linarith
  have hcond1 : ∀ᶠ p : ℝ in atTop,
      ubMidRatio p * (1 - 2 / p + 3 / p ^ 2) ^ p ≤
        (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2)) := by
    exact ((hlin0.sub hrhs0).eventually_pos_div (k := 0) (c := 1 / 2) (by norm_num)).mono
      fun p hp ↦ by simp only [pow_zero, div_one] at hp; linarith
  have hcond2 :
      ∀ᶠ p : ℝ in atTop, ubMidRatio p * (1 / ubLam p) ^ p ≤ p * (ubLam p) ^ (-(p - 1)) := by
    have hlam_small : ∀ᶠ p : ℝ in atTop, 1 / 2 ≤ ubLam p := by
      have h' : OInv 1 (fun p ↦ ubLam p - 1) := by
        have h'' := (((oInv_const_div (-asymX) 2).mono (j := 1) (by norm_num)).sub
          ((oInv_const_div asymZ 3).mono (j := 1) (by norm_num))).add
          ((oInv_const_div 50 4).mono (j := 1) (by norm_num))
        exact h''.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [ubLam]; ring)
      exact (h'.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ by
        linarith [(abs_le.1 hp).1]
    have hmid_le : ∀ᶠ p : ℝ in atTop, ubMidRatio p ≤ 3 := by
      exact (hmid0.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ by
        have hx : asymX < 2 := by rw [asymX]; linarith [asymQ_bounds.1]
        linarith [(abs_le.1 hp).2]
    refine (hlam_small.and (hmid_le.and (eventually_ge_atTop (10 : ℝ)))).mono
      fun p ⟨hlam, hmid, hp10⟩ ↦ ?_
    have hlam_pos : 0 < ubLam p := by linarith
    have hinv_p : (1 / ubLam p) ^ p = (ubLam p)⁻¹ * (ubLam p) ^ (-(p - 1)) := by
      rw [one_div, Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le,
        ← Real.rpow_neg_one (ubLam p), ← Real.rpow_add hlam_pos]
      congr 1; ring
    rw [hinv_p]
    have hinv_le : (ubLam p)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hlam_pos zero_lt_two]; norm_num; exact hlam
    have hpow_pos : 0 < (ubLam p) ^ (-(p - 1)) := Real.rpow_pos_of_pos hlam_pos _
    calc ubMidRatio p * ((ubLam p)⁻¹ * (ubLam p) ^ (-(p - 1)))
        = (ubMidRatio p * (ubLam p)⁻¹) * (ubLam p) ^ (-(p - 1)) := by ring
      _ ≤ p * (ubLam p) ^ (-(p - 1)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [inv_pos.2 hlam_pos]) hpow_pos.le
  exact hcond1.and hcond2

private lemma ub_left_region {p s : ℝ} (hp20 : 20 ≤ p)
    (hlam_ge : 1 / 2 ≤ ubLam p) (hlam_lt : ubLam p < 1) (hmid_pos : 0 < ubMidRatio p)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / ubLam p)
    (hp1_slope : (ubLam p) ^ (-(p - 2)) ≤ (1 + 3 / (2 * p)) ^ (p - 1))
    (hp1_val : ubMidRatio p * (1 - 2 / p - 3 / p ^ 2) ^ p ≤
      (1 + 3 / (2 * p)) ^ p + (p / 2) * (ubLam p) ^ (-(p - 1)) *
        (p * ubLam p * (1 - 2 / p - 3 / p ^ 2) - (p - 2)))
    (hp2a_val : 0 < (1 + asymD / p ^ 2) ^ p +
      p * (1 + asymD / p ^ 2) ^ (p - 1) * (1 + (3 / 2 : ℝ) / p - (1 + asymD / p ^ 2)) +
      (p / 2) * (ubLam p) ^ (-(p - 1)) *
        (p * ubLam p * (1 - 2 * (1 + (3 / 2 : ℝ) / p) / p) - (p - 2)) -
      ubMidRatio p * (1 - 2 * (1 + (3 / 2 : ℝ) / p) / p) ^ p)
    (hp2b_val : 0 < (1 + asymD / p ^ 2) ^ p +
      p * (1 + asymD / p ^ 2) ^ (p - 1) * (1 + (-3 / 2 : ℝ) / p - (1 + asymD / p ^ 2)) +
      (p / 2) * (ubLam p) ^ (-(p - 1)) *
        (p * ubLam p * (1 - 2 * (1 + (-3 / 2 : ℝ) / p) / p) - (p - 2)) -
      ubMidRatio p * (1 - 2 * (1 + (-3 / 2 : ℝ) / p) / p) ^ p)
    (hp3_b : ubMidRatio p * (1 - 2 / p + 3 / p ^ 2) ^ p ≤
      (p / 2) * (ubLam p) ^ (-(p - 1)) * (p * ubLam p * (1 - 2 / p + 3 / p ^ 2) - (p - 2)))
    (hp3_end : ubMidRatio p * (1 / ubLam p) ^ p ≤ p * (ubLam p) ^ (-(p - 1))) :
    (2 / p) ^ p * ubMidRatio p * s ^ p ≤
      |1 - s| ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := by
  have hp0 : 0 < p := by linarith
  have hlam_pos : 0 < ubLam p := by linarith
  have h2p_pos : 0 < (2 / p) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hval_pos : 0 < (2 / p) ^ p * ubMidRatio p := mul_pos h2p_pos hmid_pos
  have hkap_norm :
      (2 / (p * ubLam p)) ^ (p - 1) = (2 / p) ^ p * ((p / 2) * (ubLam p) ^ (-(p - 1))) := by
    have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
      rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
    rw [show 2 / (p * ubLam p) = (2 / p) * (ubLam p)⁻¹ by field_simp [hp0.ne', hlam_pos.ne'],
      Real.mul_rpow (by positivity) (inv_nonneg.2 hlam_pos.le),
      Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, hpow2]
    field_simp [hp0.ne']
  let a : ℝ := 1 - 2 / p - 3 / p ^ 2
  let b : ℝ := 1 - 2 / p + 3 / p ^ 2
  have ha_pos : 0 < a := by
    dsimp only [a]
    rw [show 1 - 2 / p - 3 / p ^ 2 = (p ^ 2 - 2 * p - 3) / p ^ 2 by field_simp [hp0.ne'],
      div_pos_iff]
    exact Or.inl ⟨by nlinarith, by positivity⟩
  have hab_lt : a < b := by
    dsimp only [a, b]
    have h3 : (0 : ℝ) < 3 / p ^ 2 := by positivity
    linarith
  have hb_lt_lam : b < 1 / ubLam p := by
    have h1 : (1 : ℝ) < 1 / ubLam p := one_lt_one_div hlam_pos hlam_lt
    have h2 : 3 / p ^ 2 < 2 / p := by
      rw [div_lt_div_iff₀ (by positivity) hp0]; nlinarith
    dsimp only [b]; linarith
  by_cases hs_a : s ≤ a
  · -- Piece 1: `s ∈ (0, a]`
    have h1a : 1 - a = (2 / p) * (1 + 3 / (2 * p)) := by
      dsimp only [a]; field_simp [hp0.ne']; ring
    have h1a_pos : 0 < 1 - a := by rw [h1a]; positivity
    have htan := abs_rpow_ge_tangent (p := p) (a := 1 - a) (by linarith) h1a_pos (1 - s)
    have hslope : (2 / (p * ubLam p)) ^ (p - 1) * ubLam p ≤ (1 - a) ^ (p - 1) := by
      have h1 : (1 - a) ^ (p - 1) = (2 / p) ^ (p - 1) * (1 + 3 / (2 * p)) ^ (p - 1) := by
        rw [h1a, Real.mul_rpow (by positivity) (by positivity)]
      have h2 : (2 / (p * ubLam p)) ^ (p - 1) * ubLam p =
          (2 / p) ^ (p - 1) * (ubLam p) ^ (-(p - 2)) := by
        rw [show 2 / (p * ubLam p) = (2 / p) * (ubLam p)⁻¹ by field_simp [hp0.ne', hlam_pos.ne'],
          Real.mul_rpow (by positivity) (inv_nonneg.2 hlam_pos.le),
          Real.inv_rpow hlam_pos.le, ← Real.rpow_neg hlam_pos.le, mul_assoc,
          ← Real.rpow_add_one hlam_pos.ne']
        congr 2; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left hp1_slope (Real.rpow_nonneg (by positivity) _)
    have hstep : (1 - a) ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2)) ≤
        |1 - s| ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := by
      have hdiff_nn : 0 ≤ p * ((1 - a) ^ (p - 1) - (2 / (p * ubLam p)) ^ (p - 1) * ubLam p) *
          (a - s) :=
        mul_nonneg (mul_nonneg hp0.le (by linarith)) (by linarith)
      have halg : (1 - a) ^ p + p * (1 - a) ^ (p - 1) * (1 - s - (1 - a)) +
          (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) -
          ((1 - a) ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2))) =
          p * ((1 - a) ^ (p - 1) - (2 / (p * ubLam p)) ^ (p - 1) * ubLam p) * (a - s) := by ring
      linarith
    have hsp_le : s ^ p ≤ a ^ p := Real.rpow_le_rpow hs_pos.le hs_a hp0.le
    have h1a_pow : (1 - a) ^ p = (2 / p) ^ p * (1 + 3 / (2 * p)) ^ p := by
      rw [h1a, Real.mul_rpow (by positivity) (by positivity)]
    have hat_a : (2 / p) ^ p * ubMidRatio p * a ^ p ≤
        (1 - a) ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2)) := by
      rw [h1a_pow, hkap_norm]
      have := mul_le_mul_of_nonneg_left hp1_val h2p_pos.le
      linarith
    calc (2 / p) ^ p * ubMidRatio p * s ^ p
        ≤ (2 / p) ^ p * ubMidRatio p * a ^ p := mul_le_mul_of_nonneg_left hsp_le hval_pos.le
      _ ≤ (1 - a) ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2)) := hat_a
      _ ≤ |1 - s| ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := hstep
  · push Not at hs_a
    by_cases hs_b : s ≤ b
    · -- Piece 2: `s ∈ [a, b]` — affine lower bound via tangent at `s_t` and secant of `s^p`
      let u_t : ℝ := 1 + asymD / p ^ 2
      have hd_pos : 0 < asymD := by rw [asymD]; linarith [asymQ_bounds.2]
      have hut_pos : 0 < u_t := by dsimp only [u_t]; positivity
      let x_t : ℝ := (2 / p) * u_t
      have hxt_pos : 0 < x_t := mul_pos (by positivity) hut_pos
      have htan := abs_rpow_ge_tangent (p := p) (a := x_t) (by linarith) hxt_pos (1 - s)
      have hdiff_pos : 0 < b - a := by linarith
      let w₁ : ℝ := (b - s) / (b - a)
      let w₂ : ℝ := (s - a) / (b - a)
      have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hdiff_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hdiff_pos.le
      have hw12 : w₁ + w₂ = 1 := by
        dsimp only [w₁, w₂]
        rw [← add_div, show b - s + (s - a) = b - a by ring, div_self hdiff_pos.ne']
      have hs_comb : s = w₁ • a + w₂ • b := by
        simp only [smul_eq_mul, w₁, w₂]
        rw [show (b - s) / (b - a) * a + (s - a) / (b - a) * b = s * (b - a) / (b - a) by ring,
          mul_div_cancel_right₀ s hdiff_pos.ne']
      have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ p) := convexOn_rpow (by linarith : 1 ≤ p)
      have hsp_sec : s ^ p ≤ w₁ * a ^ p + w₂ * b ^ p := by
        rw [hs_comb]
        simpa [smul_eq_mul] using hconv.2 (mem_Ici.2 ha_pos.le)
          (mem_Ici.2 (by linarith)) hw₁ hw₂ hw12
      have htan_norm : ∀ x : ℝ, x_t ^ p + p * x_t ^ (p - 1) * (1 - x - x_t) =
          (2 / p) ^ p * (u_t ^ p + p * u_t ^ (p - 1) * (p * (1 - x) / 2 - u_t)) := by
        intro x
        have h1 : x_t ^ p = (2 / p) ^ p * u_t ^ p :=
          Real.mul_rpow (by positivity) hut_pos.le
        have h2 : x_t ^ (p - 1) = (2 / p) ^ (p - 1) * u_t ^ (p - 1) :=
          Real.mul_rpow (by positivity) hut_pos.le
        have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
          rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
        have h2p_eq : (2 / p) ^ (p - 1) = (p / 2) * (2 / p) ^ p := by
          rw [hpow2]; field_simp [hp0.ne']
        rw [h1, h2, h2p_eq]
        dsimp only [x_t]
        field_simp [hp0.ne']
      have hep_a : (2 / p) ^ p * ubMidRatio p * a ^ p ≤
          (x_t ^ p + p * x_t ^ (p - 1) * (1 - a - x_t)) +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2)) := by
        rw [htan_norm a, hkap_norm]
        have ha_eq : a = 1 - 2 * (1 + (3 / 2 : ℝ) / p) / p := by
          dsimp only [a]; field_simp [hp0.ne']; ring
        have hua : p * (1 - a) / 2 = 1 + (3 / 2 : ℝ) / p := by
          rw [ha_eq]; field_simp [hp0.ne']; ring
        rw [hua, ha_eq]
        have := mul_le_mul_of_nonneg_left hp2a_val.le h2p_pos.le
        linarith
      have hep_b : (2 / p) ^ p * ubMidRatio p * b ^ p ≤
          (x_t ^ p + p * x_t ^ (p - 1) * (1 - b - x_t)) +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * b - (p - 2)) := by
        rw [htan_norm b, hkap_norm]
        have hb_eq : b = 1 - 2 * (1 + (-3 / 2 : ℝ) / p) / p := by
          dsimp only [b]; field_simp [hp0.ne']; ring
        have hub : p * (1 - b) / 2 = 1 + (-3 / 2 : ℝ) / p := by
          rw [hb_eq]; field_simp [hp0.ne']; ring
        rw [hub, hb_eq]
        have := mul_le_mul_of_nonneg_left hp2b_val.le h2p_pos.le
        linarith
      have haff : w₁ * ((x_t ^ p + p * x_t ^ (p - 1) * (1 - a - x_t)) +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2))) +
          w₂ * ((x_t ^ p + p * x_t ^ (p - 1) * (1 - b - x_t)) +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * b - (p - 2))) =
          (x_t ^ p + p * x_t ^ (p - 1) * (1 - s - x_t)) +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := by
        have hs_eq' : s = w₁ * a + w₂ * b := by simpa only [smul_eq_mul] using hs_comb
        rw [hs_eq']
        linear_combination (x_t ^ p + p * x_t ^ (p - 1) * (1 - x_t) -
          (2 / (p * ubLam p)) ^ (p - 1) * (p - 2)) * hw12
      calc (2 / p) ^ p * ubMidRatio p * s ^ p
          ≤ (2 / p) ^ p * ubMidRatio p * (w₁ * a ^ p + w₂ * b ^ p) :=
            mul_le_mul_of_nonneg_left hsp_sec hval_pos.le
        _ = w₁ * ((2 / p) ^ p * ubMidRatio p * a ^ p) +
            w₂ * ((2 / p) ^ p * ubMidRatio p * b ^ p) := by ring
        _ ≤ w₁ * ((x_t ^ p + p * x_t ^ (p - 1) * (1 - a - x_t)) +
              (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * a - (p - 2))) +
            w₂ * ((x_t ^ p + p * x_t ^ (p - 1) * (1 - b - x_t)) +
              (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * b - (p - 2))) :=
            add_le_add (mul_le_mul_of_nonneg_left hep_a hw₁)
              (mul_le_mul_of_nonneg_left hep_b hw₂)
        _ = (x_t ^ p + p * x_t ^ (p - 1) * (1 - s - x_t)) +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := haff
        _ ≤ |1 - s| ^ p + (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) :=
            add_le_add htan le_rfl
    · -- Piece 3: `s ∈ [b, 1 / lam]`
      push Not at hs_b
      have hdrop : 0 ≤ |1 - s| ^ p := Real.rpow_nonneg (abs_nonneg _) p
      suffices hconc : (2 / p) ^ p * ubMidRatio p * s ^ p ≤
          (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) by linarith
      have hdiff_pos : 0 < 1 / ubLam p - b := by linarith
      let w₁ : ℝ := (1 / ubLam p - s) / (1 / ubLam p - b)
      let w₂ : ℝ := (s - b) / (1 / ubLam p - b)
      have hw₁ : 0 ≤ w₁ := div_nonneg (by linarith) hdiff_pos.le
      have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith) hdiff_pos.le
      have hw12 : w₁ + w₂ = 1 := by
        dsimp only [w₁, w₂]
        rw [← add_div, show 1 / ubLam p - s + (s - b) = 1 / ubLam p - b by ring,
          div_self hdiff_pos.ne']
      have hs_comb : s = w₁ • b + w₂ • (1 / ubLam p) := by
        simp only [smul_eq_mul, w₁, w₂]
        rw [show (1 / ubLam p - s) / (1 / ubLam p - b) * b +
          (s - b) / (1 / ubLam p - b) * (1 / ubLam p) =
          s * (1 / ubLam p - b) / (1 / ubLam p - b) by ring,
          mul_div_cancel_right₀ s hdiff_pos.ne']
      have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ p) := convexOn_rpow (by linarith : 1 ≤ p)
      have hsp_sec : s ^ p ≤ w₁ * b ^ p + w₂ * (1 / ubLam p) ^ p := by
        rw [hs_comb]
        simpa [smul_eq_mul] using hconv.2 (mem_Ici.2 (by linarith))
          (mem_Ici.2 (by positivity)) hw₁ hw₂ hw12
      have hep_b : (2 / p) ^ p * ubMidRatio p * b ^ p ≤
          (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * b - (p - 2)) := by
        rw [hkap_norm]
        have := mul_le_mul_of_nonneg_left hp3_b h2p_pos.le
        linarith
      have hep_end : (2 / p) ^ p * ubMidRatio p * (1 / ubLam p) ^ p ≤
          (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * (1 / ubLam p) - (p - 2)) := by
        rw [hkap_norm]
        have hlin : p * ubLam p * (1 / ubLam p) - (p - 2) = 2 := by
          field_simp [hlam_pos.ne']; ring
        rw [hlin]
        have := mul_le_mul_of_nonneg_left hp3_end h2p_pos.le
        linarith
      have hlin_comb : w₁ * ((2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * b - (p - 2))) +
          w₂ * ((2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * (1 / ubLam p) - (p - 2))) =
          (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := by
        have hs_eq' : s = w₁ * b + w₂ * (1 / ubLam p) := by
          simpa only [smul_eq_mul] using hs_comb
        rw [hs_eq']
        linear_combination (-(2 / (p * ubLam p)) ^ (p - 1) * (p - 2)) * hw12
      calc (2 / p) ^ p * ubMidRatio p * s ^ p
          ≤ (2 / p) ^ p * ubMidRatio p * (w₁ * b ^ p + w₂ * (1 / ubLam p) ^ p) :=
            mul_le_mul_of_nonneg_left hsp_sec hval_pos.le
        _ = w₁ * ((2 / p) ^ p * ubMidRatio p * b ^ p) +
            w₂ * ((2 / p) ^ p * ubMidRatio p * (1 / ubLam p) ^ p) := by ring
        _ ≤ w₁ * ((2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * b - (p - 2))) +
            w₂ * ((2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * (1 / ubLam p) - (p - 2))) :=
            add_le_add (mul_le_mul_of_nonneg_left hep_b hw₁)
              (mul_le_mul_of_nonneg_left hep_end hw₂)
        _ = (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2)) := hlin_comb

private lemma ub_isChoiBiconcaveMajorant_eventually :
    ∀ᶠ p : ℝ in atTop, 0 < ubC p ∧ IsChoiBiconcaveMajorant p (ubC p) := by
  have hp_ev := eventually_ge_atTop (20 : ℝ)
  have hlam_ev : ∀ᶠ p : ℝ in atTop, 1 / 2 ≤ ubLam p ∧ ubLam p < 1 := by
    have h' : OInv 1 (fun p ↦ ubLam p - 1) := by
      have h'' := (((oInv_const_div (-asymX) 2).mono (j := 1) (by norm_num)).sub
        ((oInv_const_div asymZ 3).mono (j := 1) (by norm_num))).add
        ((oInv_const_div 50 4).mono (j := 1) (by norm_num))
      exact h''.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [ubLam]; ring)
    have hlow := h'.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
    have hneg : OInv 3 (fun p ↦ (1 - ubLam p) - asymX / p ^ 2) := by
      have h'' := (oInv_const_div asymZ 3).sub ((oInv_const_div 50 4).mono (by norm_num))
      exact h''.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [ubLam]; ring)
    have hx_pos : 0 < asymX := by rw [asymX]; linarith [asymQ_bounds.2]
    have hlt := hneg.eventually_pos_div (k := 2) hx_pos
    exact (hlow.and hlt).mono fun p ⟨h1, h2⟩ ↦ ⟨by linarith [(abs_le.1 h1).1], by linarith⟩
  have hmid_pos : ∀ᶠ p : ℝ in atTop, 0 < ubMidRatio p := by
    exact (hp_ev.and hlam_ev).mono fun p ⟨hp20, _, hlt⟩ ↦ by
      dsimp only [ubMidRatio]
      have h1 : 0 < p * (p - 2) / 2 := by nlinarith
      have h2 : 0 < 1 - ubLam p := by linarith
      nlinarith
  have hkap_ev : ∀ᶠ p : ℝ in atTop,
      let kap : ℝ := (2 / (p * ubLam p)) ^ (p - 1)
      kap * (p - 2) ≤ 1 ∧ kap * ubLam p ≤ 1 := by
    refine (hp_ev.and hlam_ev).mono fun p ⟨hp20, hge, hlt⟩ ↦ ?_
    intro kap
    have hp0 : 0 < p := by linarith
    have hlam_pos : 0 < ubLam p := by linarith
    have hbase : 2 / (p * ubLam p) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (mul_pos hp0 hlam_pos) (by norm_num : (0 : ℝ) < 5)]; nlinarith
    have hkap_le : kap ≤ (1 / 5 : ℝ) ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have h5pow : (p - 2) ≤ 5 ^ (p - 1) := by
      have h1 : (p - 1) * Real.log 5 ≥ p - 1 := by
        have hlog5 : (1 : ℝ) ≤ Real.log 5 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          linarith [Real.exp_one_lt_d9]
        nlinarith
      calc p - 2 ≤ 1 + (p - 1) := by linarith
        _ ≤ Real.exp (p - 1) := by linarith [Real.add_one_le_exp (p - 1)]
        _ ≤ Real.exp ((p - 1) * Real.log 5) := Real.exp_le_exp.2 h1
        _ = 5 ^ (p - 1) := by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5), mul_comm]
    have h5inv : (1 / 5 : ℝ) ^ (p - 1) * 5 ^ (p - 1) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; norm_num
    have hkap_nn : 0 ≤ kap := Real.rpow_nonneg (by positivity) _
    have hpm2 : kap * (p - 2) ≤ 1 := calc
      kap * (p - 2) ≤ (1 / 5 : ℝ) ^ (p - 1) * 5 ^ (p - 1) :=
        mul_le_mul hkap_le h5pow (by linarith) (by positivity)
      _ = 1 := h5inv
    exact ⟨hpm2, (mul_le_mul_of_nonneg_left (by linarith : ubLam p ≤ p - 2) hkap_nn).trans hpm2⟩
  have hp1 := ub_piece1_eventually
  have hp2a := ub_piece2_endpoint_pos (k := 3 / 2) (Or.inl rfl)
  have hp2b := ub_piece2_endpoint_pos (k := -3 / 2) (Or.inr rfl)
  have hp3 := ub_piece3_eventually
  refine (hp_ev.and (hlam_ev.and (hmid_pos.and (hkap_ev.and
    (hp1.and (hp2a.and (hp2b.and hp3))))))).mono
    fun p ⟨hp20, ⟨hlam_ge, hlam_lt⟩, hmid_pos, ⟨hkap_pm2, hkap_lam⟩,
      ⟨hp1_slope, hp1_val⟩, hp2a_val, hp2b_val, ⟨hp3_b, hp3_end⟩⟩ ↦ ?_
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hlam_pos : 0 < ubLam p := by linarith
  have hc_pos : 0 < ubC p := mul_pos (by positivity) (Real.rpow_pos_of_pos hmid_pos _)
  refine ⟨hc_pos, ?_⟩
  have hkap_pos : 0 < (2 / (p * ubLam p)) ^ (p - 1) := Real.rpow_pos_of_pos (by positivity) _
  have h2p_pos : 0 < (2 / p) ^ p := Real.rpow_pos_of_pos (by positivity) _
  have hval_pos : 0 < (2 / p) ^ p * ubMidRatio p := mul_pos h2p_pos hmid_pos
  have hcp : (ubC p) ^ p = ((2 / p) ^ p * ubMidRatio p)⁻¹ := by
    dsimp only [ubC]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hmid_pos.le _),
      ← Real.rpow_mul hmid_pos.le, show -(1 / p) * p = -1 by field_simp [hp0.ne'],
      Real.rpow_neg_one, mul_inv, ← Real.inv_rpow (by positivity), inv_div]
  have hval_eq : (2 / p) ^ p * ubMidRatio p =
      (2 / p) ^ p + (2 / p) ^ (p - 1) * (p - 2) * (1 - ubLam p) := by
    dsimp only [ubMidRatio]
    have hpow2 : (2 / p) ^ p = (2 / p) ^ (p - 1) * (2 / p) := by
      rw [← Real.rpow_add_one (by positivity)]; congr 1; ring
    rw [hpow2]; field_simp [hp0.ne']
  refine isChoiBiconcaveMajorant_of_scaledBurkholder (lam := ubLam p) hp2.le hkap_pos.le hc_pos
    hkap_pm2 fun t ↦ ?_
  rw [hcp, ← div_eq_inv_mul, one_le_div hval_pos]
  by_cases ht1 : -ubLam p ≤ t
  · by_cases ht2 : t ≤ ubLam p
    · rw [hval_eq]; exact scaledBurkholder_mid_ge hp2 hlam_pos ht1 ht2
    · push Not at ht2
      have hmid_lam : (2 / p) ^ p * ubMidRatio p ≤
          |1 + ubLam p| ^ p + (2 / (p * ubLam p)) ^ (p - 1) *
            burkholderKernel p (ubLam p) (ubLam p) := by
        rw [hval_eq]; exact scaledBurkholder_mid_ge hp2 hlam_pos (by linarith) le_rfl
      exact hmid_lam.trans (scaledBurkholder_right_ge hp2 hlam_pos hkap_pm2 hkap_lam ht2.le)
  · push Not at ht1
    have ht_neg : t < 0 := by linarith
    have hnt_pos : 0 < -t := by linarith
    let s : ℝ := -1 / t
    have hs_pos : 0 < s := by dsimp only [s]; rw [div_pos_iff]; exact Or.inr ⟨by norm_num, ht_neg⟩
    have hs_le : s ≤ 1 / ubLam p := by
      dsimp only [s]; rw [show -1 / t = 1 / (-t) by ring]
      exact one_div_le_one_div_of_le hlam_pos (by linarith)
    have h1t : |1 + t| = (-t) * |1 - s| := by
      have hrew : 1 + t = (-t) * (s - 1) := by dsimp only [s]; field_simp [ht_neg.ne]; ring
      rw [hrew, abs_mul, abs_of_pos hnt_pos, abs_sub_comm]
    rw [h1t, Real.mul_rpow hnt_pos.le (abs_nonneg _), burkholderKernel_left_eq hlam_pos ht1.le]
    have hsp : (-t) ^ p * s ^ p = 1 := by
      rw [← Real.mul_rpow hnt_pos.le hs_pos.le,
        show (-t) * s = 1 by dsimp only [s]; field_simp [ht_neg.ne], Real.one_rpow]
    have hleft := ub_left_region hp20 hlam_ge hlam_lt hmid_pos hs_pos hs_le hp1_slope hp1_val
      hp2a_val hp2b_val hp3_b hp3_end
    have hmul := mul_le_mul_of_nonneg_left hleft (Real.rpow_nonneg hnt_pos.le p)
    calc (2 / p) ^ p * ubMidRatio p
        = ((-t) ^ p * s ^ p) * ((2 / p) ^ p * ubMidRatio p) := by rw [hsp, one_mul]
      _ = (-t) ^ p * ((2 / p) ^ p * ubMidRatio p * s ^ p) := by ring
      _ ≤ (-t) ^ p * (|1 - s| ^ p +
            (2 / (p * ubLam p)) ^ (p - 1) * (p * ubLam p * s - (p - 2))) := hmul
      _ = (-t) ^ p * |1 - s| ^ p +
            (2 / (p * ubLam p)) ^ (p - 1) * ((-t) ^ p * (p * ubLam p * s - (p - 2))) := by ring

/-- Eventual $O(p^{-2})$ three-term asymptotic upper bound on `choiBellmanConstant p` as
$p \to \infty$ (under standard Lean axioms). -/
theorem eventually_choiBellmanConstant_sub_approx_le :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℝ in atTop,
      choiBellmanConstant p - choiSuppressionApprox p ≤ M / p ^ 2 := by
  obtain ⟨M, hM, hdiff⟩ := oInv_ubC_sub_approx
  refine ⟨M, hM, (ub_isChoiBiconcaveMajorant_eventually.and
    (hdiff.and (eventually_ge_atTop (2 : ℝ)))).mono fun p ⟨⟨hc_pos, hmaj⟩, hd, hp2⟩ ↦ ?_⟩
  have hle := choiBellmanConstant_le_of_isChoiBiconcaveMajorant hp2 hc_pos.le hmaj
  linarith [(abs_le.1 hd).2]

end UpperBound

end PaperLib.Analysis.Normed.MonotoneBasisSuppression
