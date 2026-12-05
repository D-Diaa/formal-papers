/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Basic
public import PaperLib.Analysis.Normed.MonotoneBasisSuppression.Bellman

import Mathlib.Analysis.Complex.ExponentialBounds
import PaperLib.Analysis.Normed.MonotoneBasisSuppression.BellmanUpperBound

/-!
# Uniform $O((r^*)^{-2})$ Three-Term Asymptotics for the Burkholder–Choi Bellman Constant

Standard Lean axioms proof of Choi's uniform two-sided $O((r^*)^{-2})$ three-term asymptotic
approximation `|choiBellmanConstant r - choiSuppressionApprox r| ≤ M / (max r (r / (r - 1))) ^ 2`
for all $r > 1$, with exact coefficients
$\alpha_1 = \tfrac{1}{2}\ln\bigl(\tfrac{1 + e^{-2}}{2}\bigr)$ and
$\alpha_2 = \alpha_1^2 + \tfrac{1}{2} - 3 q + 2 q^2$ where $q = e^{-2} / (1 + e^{-2})$.

The eventual upper bound as $p \to \infty$ is proved in `BellmanUpperBound`; this module proves the
matching eventual lower bound via a closed-form two-step biconcave-majorant scaling cycle, and
combines both bounds with compact-interval boundedness and conjugate symmetry to obtain the uniform
bound on $(1, \infty)$.

## Main results

Under `namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression`:
- `exists_abs_choiBellmanConstant_sub_choiSuppressionApprox_le`: uniform two-sided $O((r^*)^{-2})$
  approximation of `choiBellmanConstant` by `choiSuppressionApprox` for all $r > 1$.

## References

* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale transforms*,
  Ann. Probab. **12** (1984), no. 3, 647–702, doi:10.1214/aop/1176993220.
* K. P. Choi, *A sharp inequality for martingale transforms and the unconditional basis constant
  of a monotone basis in $L^p(0, 1)$*, Trans. Amer. Math. Soc. **330** (1992), no. 2, 509–529,
  doi:10.1090/S0002-9947-1992-1034661-3, Section 4 (Theorem 4.1).
-/

public section

noncomputable section

open Filter Set

namespace PaperLib.Analysis.Normed.MonotoneBasisSuppression

/-! ### Section 1: Lightweight `O(p⁻ᵏ)` calculus for the lower bound -/

section LowerBoundCalculus

private def OInvL (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in atTop, |f p| ≤ C / p ^ k

private lemma oInvL_zero (k : ℕ) : OInvL k (fun _ ↦ 0) :=
  ⟨1, zero_lt_one, (eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ by
    rw [abs_zero]; positivity⟩

private lemma oInvL_const_div (c : ℝ) (k : ℕ) : OInvL k (fun p ↦ c / p ^ k) :=
  ⟨|c| + 1, by positivity, (eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ by
    have hpow : 0 < p ^ k := pow_pos (by linarith) k
    rw [abs_div, abs_of_pos hpow]
    exact div_le_div_of_nonneg_right (by linarith) hpow.le⟩

private lemma oInvL_div (c : ℝ) : OInvL 1 (fun p ↦ c / p) := by
  simpa only [pow_one] using oInvL_const_div c 1

private lemma OInvL.add {k : ℕ} {f g : ℝ → ℝ} (hf : OInvL k f) (hg : OInvL k g) :
    OInvL k (fun p ↦ f p + g p) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, by linarith, (h₁.and h₂).mono fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  calc |f p + g p| ≤ |f p| + |g p| := abs_add_le _ _
    _ ≤ C₁ / p ^ k + C₂ / p ^ k := add_le_add hp₁ hp₂
    _ = (C₁ + C₂) / p ^ k := (add_div _ _ _).symm

private lemma OInvL.sub {k : ℕ} {f g : ℝ → ℝ} (hf : OInvL k f) (hg : OInvL k g) :
    OInvL k (fun p ↦ f p - g p) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, by linarith, (h₁.and h₂).mono fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  calc |f p - g p| ≤ |f p| + |g p| := abs_sub _ _
    _ ≤ C₁ / p ^ k + C₂ / p ^ k := add_le_add hp₁ hp₂
    _ = (C₁ + C₂) / p ^ k := (add_div _ _ _).symm

private lemma OInvL.const_mul {k : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : OInvL k f) :
    OInvL k (fun p ↦ c * f p) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨(|c| + 1) * C, by positivity,
    (h.and (eventually_ge_atTop (1 : ℝ))).mono fun p ⟨hp, h1⟩ ↦ ?_⟩
  have hpow : 0 < p ^ k := pow_pos (by linarith) k
  calc |c * f p| = |c| * |f p| := abs_mul _ _
    _ ≤ (|c| + 1) * (C / p ^ k) := mul_le_mul (by linarith) hp (abs_nonneg _) (by positivity)
    _ = (|c| + 1) * C / p ^ k := (mul_div_assoc _ _ _).symm

private lemma OInvL.mul {j k : ℕ} {f g : ℝ → ℝ} (hf : OInvL j f) (hg : OInvL k g) :
    OInvL (j + k) (fun p ↦ f p * g p) := by
  obtain ⟨C₁, hC₁, h₁⟩ := hf
  obtain ⟨C₂, hC₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, (h₁.and h₂).mono fun p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  calc |f p * g p| = |f p| * |g p| := abs_mul _ _
    _ ≤ (C₁ / p ^ j) * (C₂ / p ^ k) :=
        mul_le_mul hp₁ hp₂ (abs_nonneg _) (by linarith [abs_nonneg (f p)])
    _ = (C₁ * C₂) / p ^ (j + k) := by rw [div_mul_div_comm, pow_add]

private lemma OInvL.mono {j k : ℕ} (hjk : j ≤ k) {f : ℝ → ℝ} (hf : OInvL k f) : OInvL j f := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C, hC, (h.and (eventually_ge_atTop (1 : ℝ))).mono fun p ⟨hp, h1⟩ ↦ hp.trans ?_⟩
  exact div_le_div_of_nonneg_left hC.le (pow_pos (by linarith) j)
    (pow_le_pow_right₀ h1 hjk)

private lemma OInvL.congr_eventually {k : ℕ} {f g : ℝ → ℝ} (heq : f =ᶠ[atTop] g)
    (hf : OInvL k f) : OInvL k g := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨C, hC, (h.and heq).mono fun p ⟨hp, hfg⟩ ↦ hfg ▸ hp⟩

private lemma OInvL.mul_p {k : ℕ} {f : ℝ → ℝ} (hf : OInvL (k + 1) f) :
    OInvL k (fun p ↦ p * f p) := by
  obtain ⟨C, hC, h⟩ := hf
  refine ⟨C, hC, (h.and (eventually_ge_atTop (1 : ℝ))).mono fun p ⟨hp, h1⟩ ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  calc |p * f p| = p * |f p| := by rw [abs_mul, abs_of_pos hp0]
    _ ≤ p * (C / p ^ (k + 1)) := mul_le_mul_of_nonneg_left hp hp0.le
    _ = C / p ^ k := by rw [pow_succ']; field_simp [hp0.ne']

private lemma OInvL.eventually_abs_le {f : ℝ → ℝ} (hf : OInvL 1 f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℝ in atTop, |f p| ≤ ε := by
  obtain ⟨C, hC, h⟩ := hf
  refine (h.and (eventually_ge_atTop (max 1 (C / ε)))).mono fun p ⟨hp, hmax⟩ ↦ ?_
  have hp1 : 1 ≤ p := le_trans (le_max_left _ _) hmax
  have hpc : C / ε ≤ p := le_trans (le_max_right _ _) hmax
  have hp0 : 0 < p := by linarith
  calc |f p| ≤ C / p ^ 1 := hp
    _ = C / p := by rw [pow_one]
    _ ≤ ε := by rw [div_le_iff₀ hp0]; rw [div_le_iff₀ hε] at hpc; linarith

private lemma oInvL_log_3 {u : ℝ → ℝ} (hu : OInvL 1 u) :
    OInvL 3 (fun p ↦ Real.log (1 + u p) - (u p - (u p) ^ 2 / 2)) := by
  have hsmall := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C ^ 3, by positivity,
    (h.and (hsmall.and (eventually_ge_atTop (1 : ℝ)))).mono fun p ⟨hp, hsm, h1⟩ ↦ ?_⟩
  have hlog := abs_log_one_add_sub_le hsm
  have hu3 : |(u p) ^ 3 / 3 + (u p) ^ 4| ≤ |u p| ^ 3 := by
    have hsm_nn : 0 ≤ |u p| := abs_nonneg _
    have h4 : |u p| ^ 4 ≤ (1 / 2) * |u p| ^ 3 := by
      have : |u p| ^ 4 = |u p| * |u p| ^ 3 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hsm (by positivity)
    calc |(u p) ^ 3 / 3 + (u p) ^ 4|
        ≤ |(u p) ^ 3 / 3| + |(u p) ^ 4| := abs_add_le _ _
      _ = |u p| ^ 3 / 3 + |u p| ^ 4 := by
            rw [abs_div, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ |u p| ^ 3 / 3 + (1 / 2) * |u p| ^ 3 := add_le_add le_rfl h4
      _ ≤ |u p| ^ 3 := by linarith [pow_nonneg hsm_nn 3]
  have htri : |Real.log (1 + u p) - (u p - (u p) ^ 2 / 2)| ≤ |u p| ^ 3 := by
    have hrew : Real.log (1 + u p) - (u p - (u p) ^ 2 / 2) =
        (Real.log (1 + u p) - (u p - (u p) ^ 2 / 2 + (u p) ^ 3 / 3)) + (u p) ^ 3 / 3 := by ring
    rw [hrew]
    calc |(Real.log (1 + u p) - (u p - (u p) ^ 2 / 2 + (u p) ^ 3 / 3)) + (u p) ^ 3 / 3|
        ≤ |Real.log (1 + u p) - (u p - (u p) ^ 2 / 2 + (u p) ^ 3 / 3)| + |(u p) ^ 3 / 3| :=
            abs_add_le _ _
      _ ≤ (u p) ^ 4 + |u p| ^ 3 / 3 := by
            rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            exact add_le_add hlog le_rfl
      _ = |u p| ^ 4 + |u p| ^ 3 / 3 := by
            have : (u p) ^ 4 = (|u p| ^ 2) ^ 2 := by rw [sq_abs]; ring
            rw [this]; ring
      _ ≤ (1 / 2) * |u p| ^ 3 + |u p| ^ 3 / 3 := by
            have : |u p| ^ 4 = |u p| * |u p| ^ 3 := by ring
            rw [this]; exact add_le_add (mul_le_mul_of_nonneg_right hsm (by positivity)) le_rfl
      _ ≤ |u p| ^ 3 := by linarith [pow_nonneg (abs_nonneg (u p)) 3]
  have hup : |u p| ≤ C / p := by simpa only [pow_one] using hp
  calc |Real.log (1 + u p) - (u p - (u p) ^ 2 / 2)|
      ≤ |u p| ^ 3 := htri
    _ ≤ (C / p) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hup 3
    _ = C ^ 3 / p ^ 3 := div_pow C p 3

private lemma oInvL_exp_3 {u : ℝ → ℝ} (hu : OInvL 1 u) :
    OInvL 3 (fun p ↦ Real.exp (u p) - (1 + u p + (u p) ^ 2 / 2)) := by
  have hsmall := hu.eventually_abs_le zero_lt_one
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨C ^ 3, by positivity, (h.and hsmall).mono fun p ⟨hp, hsm⟩ ↦ ?_⟩
  have hup : |u p| ≤ C / p := by simpa only [pow_one] using hp
  calc |Real.exp (u p) - (1 + u p + (u p) ^ 2 / 2)|
      ≤ |u p| ^ 3 := abs_exp_sub_le hsm
    _ ≤ (C / p) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hup 3
    _ = C ^ 3 / p ^ 3 := div_pow C p 3

private lemma oInvL_inv_3 {u : ℝ → ℝ} (hu : OInvL 1 u) :
    OInvL 3 (fun p ↦ (1 + u p)⁻¹ - (1 - u p + (u p) ^ 2)) := by
  have hsmall := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C, hC, h⟩ := hu
  refine ⟨2 * C ^ 3, by positivity, (h.and hsmall).mono fun p ⟨hp, hsm⟩ ↦ ?_⟩
  have h1u : (1 / 2 : ℝ) ≤ 1 + u p := by linarith [(abs_le.1 hsm).1]
  have h1u_pos : 0 < 1 + u p := by linarith
  have hrew : (1 + u p)⁻¹ - (1 - u p + (u p) ^ 2) = -(u p) ^ 3 / (1 + u p) := by
    field_simp [h1u_pos.ne']; ring
  have hup : |u p| ≤ C / p := by simpa only [pow_one] using hp
  dsimp only
  rw [hrew, abs_div, abs_neg, abs_pow, abs_of_pos h1u_pos]
  calc |u p| ^ 3 / (1 + u p) ≤ |u p| ^ 3 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) h1u
    _ = 2 * |u p| ^ 3 := by ring
    _ ≤ 2 * (C / p) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hup 3) (by norm_num)
    _ = 2 * C ^ 3 / p ^ 3 := by rw [div_pow]; ring

private lemma oInvL_rpow_poly2 (a b : ℝ) {r : ℝ → ℝ} (hr : OInvL 3 r) :
    OInvL 2 (fun p ↦ (1 + (a / p + b / p ^ 2 + r p)) ^ p -
      Real.exp a * (1 + (b - a ^ 2 / 2) / p)) := by
  let u : ℝ → ℝ := fun p ↦ a / p + b / p ^ 2 + r p
  have hu : OInvL 1 u :=
    ((oInvL_div a).add ((oInvL_const_div b 2).mono (by norm_num))).add (hr.mono (by norm_num))
  have hu2 : OInvL 3 (fun p ↦ (u p) ^ 2 - a ^ 2 / p ^ 2) := by
    let g : ℝ → ℝ := fun p ↦ b / p ^ 2 + r p
    have hg : OInvL 2 g := (oInvL_const_div b 2).add (hr.mono (by norm_num))
    have hlin : OInvL 1 (fun p ↦ 2 * (a / p) + g p) :=
      ((oInvL_div a).const_mul 2).add (hg.mono (by norm_num))
    have hprod : OInvL 3 (fun p ↦ g p * (2 * (a / p) + g p)) := by
      simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hg.mul hlin
    refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [u, g]; field_simp [hp0]; ring
  have hlog : OInvL 3 (fun p ↦ Real.log (1 + u p) - (a / p + (b - a ^ 2 / 2) / p ^ 2)) := by
    have h1 := ((oInvL_log_3 hu).add hr).sub (hu2.const_mul (1 / 2))
    refine h1.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    dsimp only [u]; ring
  have hplog : OInvL 2 (fun p ↦ p * Real.log (1 + u p) - (a + (b - a ^ 2 / 2) / p)) := by
    refine hlog.mul_p.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    field_simp [hp0]
  let w : ℝ → ℝ := fun p ↦ p * Real.log (1 + u p) - a
  have hw : OInvL 1 w :=
    ((hplog.mono (by norm_num)).add (oInvL_div (b - a ^ 2 / 2))).congr_eventually
      (Eventually.of_forall fun p ↦ by dsimp only [w]; ring)
  have hw2 : OInvL 2 (fun p ↦ (w p) ^ 2) := by
    simpa only [show (1 : ℕ) + 1 = 2 by norm_num, sq] using hw.mul hw
  have hexp : OInvL 2 (fun p ↦ Real.exp (w p) - (1 + (b - a ^ 2 / 2) / p)) := by
    have h1 := (((oInvL_exp_3 hw).mono (by norm_num)).add hplog).add (hw2.const_mul (1 / 2))
    exact h1.congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [w]; ring)
  have hu_small := hu.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)
  refine (hexp.const_mul (Real.exp a)).congr_eventually (hu_small.mono fun p hp ↦ ?_)
  have hpos : 0 < 1 + u p := by linarith [(abs_le.1 hp).1]
  have hpow : (1 + u p) ^ p = Real.exp a * Real.exp (w p) := by
    rw [Real.rpow_def_of_pos hpos, ← Real.exp_add]; congr 1; dsimp only [w]; ring
  dsimp only [u]; rw [hpow]; ring

private lemma oInvL_mul_expand2 {f g : ℝ → ℝ} {a₀ a₁ b₀ b₁ : ℝ}
    (hf : OInvL 2 (fun p ↦ f p - (a₀ + a₁ / p)))
    (hg : OInvL 2 (fun p ↦ g p - (b₀ + b₁ / p))) :
    OInvL 2 (fun p ↦ f p * g p - (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) / p)) := by
  let ef : ℝ → ℝ := fun p ↦ f p - (a₀ + a₁ / p)
  let eg : ℝ → ℝ := fun p ↦ g p - (b₀ + b₁ / p)
  have hf_bd : OInvL 0 f := by
    have ha0 : OInvL 0 (fun _ ↦ a₀) := by simpa only [pow_zero, div_one] using oInvL_const_div a₀ 0
    have h1 : OInvL 0 (fun p ↦ a₀ + a₁ / p) := ha0.add ((oInvL_div a₁).mono (by norm_num))
    exact ((hf.mono (by norm_num)).add h1).congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hb0 : OInvL 0 (fun _ ↦ b₀) := by simpa only [pow_zero, div_one] using oInvL_const_div b₀ 0
  have hg_bd : OInvL 0 (fun p ↦ b₀ + b₁ / p) := hb0.add ((oInvL_div b₁).mono (by norm_num))
  have ht1 : OInvL 2 (fun p ↦ f p * eg p) := by simpa only [zero_add] using hf_bd.mul hg
  have ht2 : OInvL 2 (fun p ↦ ef p * (b₀ + b₁ / p)) := by simpa only [add_zero] using hf.mul hg_bd
  have ht3 : OInvL 2 (fun p ↦ (a₁ * b₁) / p ^ 2) := oInvL_const_div _ 2
  refine ((ht1.add ht2).add ht3).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
  have hp0 : p ≠ 0 := by linarith
  dsimp only [ef, eg]; field_simp [hp0]; ring

private lemma oInvL_mul_expand3 {f g : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : OInvL 3 (fun p ↦ f p - (a₀ + a₁ / p + a₂ / p ^ 2)))
    (hg : OInvL 3 (fun p ↦ g p - (b₀ + b₁ / p + b₂ / p ^ 2))) :
    OInvL 3 (fun p ↦ f p * g p -
      (a₀ * b₀ + (a₀ * b₁ + a₁ * b₀) / p + (a₀ * b₂ + a₁ * b₁ + a₂ * b₀) / p ^ 2)) := by
  let ef : ℝ → ℝ := fun p ↦ f p - (a₀ + a₁ / p + a₂ / p ^ 2)
  let eg : ℝ → ℝ := fun p ↦ g p - (b₀ + b₁ / p + b₂ / p ^ 2)
  have hf_bd : OInvL 0 f := by
    have ha0 : OInvL 0 (fun _ ↦ a₀) := by simpa only [pow_zero, div_one] using oInvL_const_div a₀ 0
    have h1 : OInvL 0 (fun p ↦ a₀ + a₁ / p + a₂ / p ^ 2) :=
      (ha0.add ((oInvL_div a₁).mono (by norm_num))).add ((oInvL_const_div a₂ 2).mono (by norm_num))
    exact ((hf.mono (by norm_num)).add h1).congr_eventually (Eventually.of_forall fun p ↦ by ring)
  have hb0 : OInvL 0 (fun _ ↦ b₀) := by simpa only [pow_zero, div_one] using oInvL_const_div b₀ 0
  have hg_bd : OInvL 0 (fun p ↦ b₀ + b₁ / p + b₂ / p ^ 2) :=
    (hb0.add ((oInvL_div b₁).mono (by norm_num))).add ((oInvL_const_div b₂ 2).mono (by norm_num))
  have ht1 : OInvL 3 (fun p ↦ f p * eg p) := by simpa only [zero_add] using hf_bd.mul hg
  have ht2 : OInvL 3 (fun p ↦ ef p * (b₀ + b₁ / p + b₂ / p ^ 2)) := by
    simpa only [add_zero] using hf.mul hg_bd
  have ht3 : OInvL 3 (fun p ↦ (a₁ * b₂ + a₂ * b₁) / p ^ 3 + (a₂ * b₂) / p ^ 4) :=
    (oInvL_const_div _ 3).add ((oInvL_const_div _ 4).mono (by norm_num))
  refine ((ht1.add ht2).add ht3).congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
  have hp0 : p ≠ 0 := by linarith
  dsimp only [ef, eg]; field_simp [hp0]; ring

end LowerBoundCalculus

/-! ### Section 2: Exact two-step biconcave-majorant cycle lower bound -/

section LowerBound

/-- Closed-form two-step biconcave-majorant scaling cycle lower bound: for any `p > 2` and `c > 0`
admitting a Burkholder–Choi biconcave majorant at `p`, any admissible cycle parameters
`(s₁, t₁, δ)` yield an explicit closed-form lower bound on `c`. -/
private lemma isChoiBiconcaveMajorant_cycle_lower_bound {p c s₁ t₁ δ : ℝ}
    (hp : 2 < p) (hc : 0 < c) (hmaj : IsChoiBiconcaveMajorant p c)
    (hs₁0 : 0 < s₁) (hs₁1 : s₁ < 1) (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1) (hδ : 0 < δ)
    (hlam₂_pos : 0 < δ / ((t₁ + δ) * (1 - s₁ * t₁)))
    (hlam₂_lt : δ / ((t₁ + δ) * (1 - s₁ * t₁)) < 1)
    (hprod_gt : 1 < (1 - δ / ((t₁ + δ) * (1 - s₁ * t₁))) * (1 + δ / t₁) ^ p)
    (_ht₂_pos : 0 < t₁ - δ / ((1 - δ / ((t₁ + δ) * (1 - s₁ * t₁))) * (1 + δ / t₁) ^ p - 1)) :
    let α : ℝ := 1 + δ / t₁
    let lam₂ : ℝ := δ / ((t₁ + δ) * (1 - s₁ * t₁))
    let prod : ℝ := (1 - lam₂) * α ^ p
    let R : ℝ := (prod - 1) / lam₂
    let t₂ : ℝ := t₁ - δ / (prod - 1)
    (1 / (1 - s₁)) *
      ((R + ((t₁ + δ) * s₁) ^ p) / (R * ((1 - t₂) / (1 - s₁)) ^ p + (t₁ + δ) ^ p)) ^ (1 / p)
        ≤ c := by
  intro α lam₂ prod R t₂
  obtain ⟨U', hU0, hUge, hU1, hU2⟩ := hmaj
  let U : ℝ → ℝ → ℝ := fun u w ↦ U' (u, w)
  have hp0 : 0 < p := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hαp_pos : 0 < α ^ p := Real.rpow_pos_of_pos hα_pos p
  have ht₁δ_pos : 0 < t₁ + δ := by linarith
  have h1ms₁_pos : 0 < 1 - s₁ := by linarith
  have h1ms₁t₁_pos : 0 < 1 - s₁ * t₁ := by nlinarith
  have hprod_pos : 0 < prod := by linarith
  have hprod_sub_pos : 0 < prod - 1 := by linarith
  let lam₁ : ℝ := 1 - 1 / prod
  have hlam₁_pos : 0 < lam₁ := by
    dsimp only [lam₁]; rw [sub_pos, div_lt_one hprod_pos]; exact hprod_gt
  have hlam₁_lt : lam₁ < 1 := by
    dsimp only [lam₁]; have : 0 < 1 / prod := div_pos zero_lt_one hprod_pos; linarith
  have h1mlam₁ : 1 - lam₁ = 1 / prod := by dsimp only [lam₁]; ring
  have hscale : (1 - lam₁) * (1 - lam₂) * α ^ p = 1 := by
    rw [h1mlam₁]; dsimp only [prod]
    have h1mlam₂ : (1 - lam₂) ≠ 0 := by linarith [hlam₂_lt]
    field_simp [h1mlam₂, hαp_pos.ne']
  have ht₂_lt : t₂ < t₁ := by
    dsimp only [t₂]; have : 0 < δ / (prod - 1) := div_pos hδ hprod_sub_pos; linarith
  have h1mt₂_pos : 0 < 1 - t₂ := by linarith
  have h1mt₁_pos : 0 < 1 - t₁ := by linarith
  have hR_pos : 0 < R := div_pos hprod_sub_pos hlam₂_pos
  -- Step 1 + Step 2: one scaling step for every `r > 0`
  let A : ℝ := lam₁ * (1 - c ^ p * (1 - t₂) ^ p) +
    (1 - lam₁) * lam₂ * (t₁ + δ) ^ p * (s₁ ^ p - c ^ p * (1 - s₁) ^ p)
  have hstep : ∀ r : ℝ, 0 < r →
      r ^ p * A + (1 - lam₁) * (1 - lam₂) * U (α * r) (-t₁ * (α * r)) ≤ U r (-t₁ * r) := by
    intro r hr
    have hrp_nn : 0 ≤ r ^ p := Real.rpow_nonneg hr.le p
    -- Step 1: `w`-concavity at `u = r`
    have hw_comb : lam₁ • (-t₂ * r) + (1 - lam₁) • (-(t₁ + δ) * r) = -t₁ * r := by
      simp only [smul_eq_mul, lam₁, t₂]
      field_simp [hprod_pos.ne', hprod_sub_pos.ne']; ring
    have hw_ge : lam₁ * U r (-t₂ * r) + (1 - lam₁) * U r (-(t₁ + δ) * r) ≤ U r (-t₁ * r) := by
      have hc2 := (hU2 r).2 (mem_univ (-t₂ * r)) (mem_univ (-(t₁ + δ) * r))
        (show 0 ≤ lam₁ from hlam₁_pos.le) (show 0 ≤ 1 - lam₁ by linarith [hlam₁_lt]) (by ring)
      rw [hw_comb] at hc2
      simpa only [smul_eq_mul, U] using hc2
    have hmaj1 : r ^ p * (1 - c ^ p * (1 - t₂) ^ p) ≤ U r (-t₂ * r) := by
      have h := hUge r (-t₂ * r)
      have h1 : |r| ^ p = r ^ p := by rw [abs_of_pos hr]
      have h2 : |r + -t₂ * r| ^ p = r ^ p * (1 - t₂) ^ p := by
        rw [show r + -t₂ * r = r * (1 - t₂) by ring, abs_of_pos (mul_pos hr h1mt₂_pos),
          Real.mul_rpow hr.le h1mt₂_pos.le]
      rw [h1, h2] at h; dsimp only [U]; linarith
    -- Step 2: `u`-concavity at `w = -(t₁ + δ) * r`
    have hu_comb : lam₂ • (s₁ * (t₁ + δ) * r) + (1 - lam₂) • (α * r) = r := by
      simp only [smul_eq_mul, lam₂, α]
      have h1m : 1 - t₁ * s₁ ≠ 0 := by linarith [h1ms₁t₁_pos]
      field_simp [ht₁0.ne', ht₁δ_pos.ne', h1ms₁t₁_pos.ne', h1m]; ring
    have hu_ge : lam₂ * U (s₁ * (t₁ + δ) * r) (-(t₁ + δ) * r) +
        (1 - lam₂) * U (α * r) (-(t₁ + δ) * r) ≤ U r (-(t₁ + δ) * r) := by
      have hc1 := (hU1 (-(t₁ + δ) * r)).2 (mem_univ (s₁ * (t₁ + δ) * r)) (mem_univ (α * r))
        (show 0 ≤ lam₂ from hlam₂_pos.le) (show 0 ≤ 1 - lam₂ by linarith [hlam₂_lt]) (by ring)
      rw [hu_comb] at hc1
      simpa only [smul_eq_mul, U] using hc1
    have hmaj2 : r ^ p * ((t₁ + δ) ^ p * (s₁ ^ p - c ^ p * (1 - s₁) ^ p)) ≤
        U (s₁ * (t₁ + δ) * r) (-(t₁ + δ) * r) := by
      have h := hUge (s₁ * (t₁ + δ) * r) (-(t₁ + δ) * r)
      have h1 : |s₁ * (t₁ + δ) * r| ^ p = r ^ p * ((t₁ + δ) ^ p * s₁ ^ p) := by
        rw [abs_of_pos (mul_pos (mul_pos hs₁0 ht₁δ_pos) hr),
          show s₁ * (t₁ + δ) * r = r * ((t₁ + δ) * s₁) by ring,
          Real.mul_rpow hr.le (mul_pos ht₁δ_pos hs₁0).le,
          Real.mul_rpow ht₁δ_pos.le hs₁0.le]
      have h2 : |s₁ * (t₁ + δ) * r + -(t₁ + δ) * r| ^ p =
          r ^ p * ((t₁ + δ) ^ p * (1 - s₁) ^ p) := by
        rw [show s₁ * (t₁ + δ) * r + -(t₁ + δ) * r = -(r * ((t₁ + δ) * (1 - s₁))) by ring,
          abs_neg, abs_of_pos (mul_pos hr (mul_pos ht₁δ_pos h1ms₁_pos)),
          Real.mul_rpow hr.le (mul_pos ht₁δ_pos h1ms₁_pos).le,
          Real.mul_rpow ht₁δ_pos.le h1ms₁_pos.le]
      rw [h1, h2] at h; dsimp only [U]; linarith
    have htα : -(t₁ + δ) * r = -t₁ * (α * r) := by dsimp only [α]; field_simp [ht₁0.ne']
    rw [htα] at hu_ge hmaj2 hw_ge
    have h1mlam₁_nn : 0 ≤ 1 - lam₁ := by linarith [hlam₁_lt]
    have hcomb1 := mul_le_mul_of_nonneg_left hmaj1 hlam₁_pos.le
    have hcomb2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hmaj2 (show 0 ≤ lam₂ from hlam₂_pos.le)) h1mlam₁_nn
    have hcomb3 := mul_le_mul_of_nonneg_left hu_ge h1mlam₁_nn
    dsimp only [A]
    linarith
  -- Telescoping along `r = α ^ n`
  let g : ℕ → ℝ := fun n ↦ U (α ^ n) (-t₁ * α ^ n) / (α ^ p) ^ n
  have hg_step : ∀ n : ℕ, A + g (n + 1) ≤ g n := by
    intro n
    have hr_pos : 0 < α ^ n := pow_pos hα_pos n
    have hrp_eq : (α ^ n) ^ p = (α ^ p) ^ n := by
      rw [← Real.rpow_natCast α n, ← Real.rpow_mul hα_pos.le, mul_comm,
        Real.rpow_mul hα_pos.le, Real.rpow_natCast]
    have hs := hstep (α ^ n) hr_pos
    rw [hrp_eq, show α * α ^ n = α ^ (n + 1) by rw [pow_succ']] at hs
    have hden_pos : 0 < (α ^ p) ^ n := pow_pos hαp_pos n
    have hdiv := div_le_div_of_nonneg_right hs hden_pos.le
    have hlhs : ((α ^ p) ^ n * A + (1 - lam₁) * (1 - lam₂) * U (α ^ (n + 1)) (-t₁ * α ^ (n + 1))) /
        (α ^ p) ^ n = A + g (n + 1) := by
      dsimp only [g]
      have hnext : (α ^ p) ^ (n + 1) = (α ^ p) ^ n * α ^ p := pow_succ (α ^ p) n
      rw [hnext]
      have h12 : (1 - lam₁) * (1 - lam₂) = (α ^ p)⁻¹ := by
        have := hscale; field_simp [hαp_pos.ne'] at this ⊢; linarith
      rw [add_div, mul_div_cancel_left₀ A hden_pos.ne', h12]
      field_simp [hden_pos.ne', hαp_pos.ne']
    rw [hlhs] at hdiv
    exact hdiv
  have hg_ind : ∀ N : ℕ, (N : ℝ) * A + g N ≤ g 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hg_step N
      push_cast
      linarith
  have hg_lb : ∀ N : ℕ, 1 - c ^ p * (1 - t₁) ^ p ≤ g N := by
    intro N
    have hr_pos : 0 < α ^ N := pow_pos hα_pos N
    have hrp_eq : (α ^ N) ^ p = (α ^ p) ^ N := by
      rw [← Real.rpow_natCast α N, ← Real.rpow_mul hα_pos.le, mul_comm,
        Real.rpow_mul hα_pos.le, Real.rpow_natCast]
    have h := hUge (α ^ N) (-t₁ * α ^ N)
    have h1 : |α ^ N| ^ p = (α ^ p) ^ N := by rw [abs_of_pos hr_pos, hrp_eq]
    have h2 : |α ^ N + -t₁ * α ^ N| ^ p = (α ^ p) ^ N * (1 - t₁) ^ p := by
      rw [show α ^ N + -t₁ * α ^ N = α ^ N * (1 - t₁) by ring,
        abs_of_pos (mul_pos hr_pos h1mt₁_pos), Real.mul_rpow hr_pos.le h1mt₁_pos.le, hrp_eq]
    rw [h1, h2] at h
    have hden_pos : 0 < (α ^ p) ^ N := pow_pos hαp_pos N
    dsimp only [g, U]
    rw [le_div_iff₀ hden_pos]
    calc (1 - c ^ p * (1 - t₁) ^ p) * (α ^ p) ^ N
        = (α ^ p) ^ N - c ^ p * ((α ^ p) ^ N * (1 - t₁) ^ p) := by ring
      _ ≤ U' (α ^ N, -t₁ * α ^ N) := h
  have hA_nonpos : A ≤ 0 := by
    by_contra hA_pos
    push Not at hA_pos
    obtain ⟨N, hN⟩ := exists_nat_gt ((g 0 - (1 - c ^ p * (1 - t₁) ^ p)) / A)
    have h1 := hg_ind N
    have h2 := hg_lb N
    have h3 : g 0 - (1 - c ^ p * (1 - t₁) ^ p) < (N : ℝ) * A := by
      rwa [div_lt_iff₀ hA_pos] at hN
    linarith
  -- Solve `A ≤ 0` for `c`
  have h12_pos : 0 < (1 - lam₁) * lam₂ := mul_pos (by linarith) hlam₂_pos
  have hR_eq : lam₁ / ((1 - lam₁) * lam₂) = R := by
    rw [h1mlam₁]; dsimp only [lam₁, R]; field_simp [hprod_pos.ne', hlam₂_pos.ne']
  have hineq1 :
      R * (1 - c ^ p * (1 - t₂) ^ p) + (t₁ + δ) ^ p * (s₁ ^ p - c ^ p * (1 - s₁) ^ p) ≤ 0 := by
    have hdiv := div_nonpos_of_nonpos_of_nonneg hA_nonpos h12_pos.le
    dsimp only [A] at hdiv
    rw [add_div, mul_div_right_comm, hR_eq, mul_assoc ((1 - lam₁) * lam₂),
      mul_div_cancel_left₀ _ h12_pos.ne'] at hdiv
    exact hdiv
  have hnum_eq : ((t₁ + δ) * s₁) ^ p = (t₁ + δ) ^ p * s₁ ^ p :=
    Real.mul_rpow ht₁δ_pos.le hs₁0.le
  have hcs₁_eq : (c * (1 - s₁)) ^ p = c ^ p * (1 - s₁) ^ p :=
    Real.mul_rpow hc.le h1ms₁_pos.le
  have hrat_eq : ((1 - t₂) / (1 - s₁)) ^ p = (1 - t₂) ^ p / (1 - s₁) ^ p :=
    Real.div_rpow h1mt₂_pos.le h1ms₁_pos.le p
  have hden_pos : 0 < R * ((1 - t₂) / (1 - s₁)) ^ p + (t₁ + δ) ^ p := by positivity
  have hpow_le : (R + ((t₁ + δ) * s₁) ^ p) / (R * ((1 - t₂) / (1 - s₁)) ^ p + (t₁ + δ) ^ p) ≤
      (c * (1 - s₁)) ^ p := by
    rw [div_le_iff₀ hden_pos, hnum_eq, hcs₁_eq, hrat_eq]
    have h1ms₁p_ne : (1 - s₁) ^ p ≠ 0 := (Real.rpow_pos_of_pos h1ms₁_pos p).ne'
    have hmul : c ^ p * (1 - s₁) ^ p * (R * ((1 - t₂) ^ p / (1 - s₁) ^ p) + (t₁ + δ) ^ p) =
        R * c ^ p * (1 - t₂) ^ p + (t₁ + δ) ^ p * (c ^ p * (1 - s₁) ^ p) := by
      field_simp [h1ms₁p_ne]
    rw [hmul]; linarith
  have hroot := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← Real.rpow_mul (mul_pos hc h1ms₁_pos).le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hroot
  calc (1 / (1 - s₁)) * ((R + ((t₁ + δ) * s₁) ^ p) /
          (R * ((1 - t₂) / (1 - s₁)) ^ p + (t₁ + δ) ^ p)) ^ (1 / p)
      ≤ (1 / (1 - s₁)) * (c * (1 - s₁)) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = c := by field_simp [h1ms₁_pos.ne']

private def lbQ : ℝ := Real.exp (-2) / (1 + Real.exp (-2))

private def lbX : ℝ := 2 * (1 - 2 * lbQ)

private lemma lbQ_bounds : (1 : ℝ) / 9 < lbQ ∧ lbQ < 1 / 8 := by
  have he : (1 : ℝ) / 8 < Real.exp (-2) ∧ Real.exp (-2) < 1 / 7 := by
    have h1 : (7 : ℝ) < Real.exp 2 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have h2 : Real.exp 2 < 8 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [Real.exp_neg]
    exact ⟨by rw [one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)]; exact h2,
      by rw [one_div, inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)]; exact h1⟩
  have hpos : 0 < 1 + Real.exp (-2) := by positivity
  dsimp only [lbQ]
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) hpos]; linarith [he.1],
    by rw [div_lt_div_iff₀ hpos (by norm_num)]; linarith [he.2]⟩

private lemma lb_exp_neg_two_eq : Real.exp (-2) = lbQ / (1 - lbQ) := by
  have hpos : (1 + Real.exp (-2) : ℝ) ≠ 0 := by positivity
  have h1q : 1 - lbQ ≠ 0 := by linarith [lbQ_bounds.2]
  dsimp only [lbQ] at h1q ⊢
  field_simp [hpos, h1q]; ring

private noncomputable def lbS₁ (p : ℝ) : ℝ := 1 - 2 / p

private noncomputable def lbT₁ (p : ℝ) : ℝ := 1 - lbX / p ^ 2

private noncomputable def lbDelta (p : ℝ) : ℝ := 1 / p ^ 4

private noncomputable def lbAlpha (p : ℝ) : ℝ := 1 + lbDelta p / lbT₁ p

private noncomputable def lbLam₂ (p : ℝ) : ℝ :=
  lbDelta p / ((lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p))

private noncomputable def lbProd (p : ℝ) : ℝ := (1 - lbLam₂ p) * (lbAlpha p) ^ p

private noncomputable def lbR (p : ℝ) : ℝ := (lbProd p - 1) / lbLam₂ p

private noncomputable def lbT₂ (p : ℝ) : ℝ := lbT₁ p - lbDelta p / (lbProd p - 1)

private lemma lbX_pos : 0 < lbX := by dsimp only [lbX]; linarith [lbQ_bounds.2]

private lemma lbX_lt_two : lbX < 2 := by dsimp only [lbX]; linarith [lbQ_bounds.1]

private lemma lb_t₁_ev : ∀ᶠ p : ℝ in atTop, 1 / 2 ≤ lbT₁ p ∧ lbT₁ p < 1 := by
  have hx_pos := lbX_pos
  have hx_lt := lbX_lt_two
  refine (eventually_ge_atTop (4 : ℝ)).mono fun p hp ↦ ?_
  have hp0 : 0 < p := by linarith
  dsimp only [lbT₁]
  refine ⟨?_, by linarith [div_pos hx_pos (pow_pos hp0 2)]⟩
  have : lbX / p ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (pow_pos hp0 2) (by norm_num)]; nlinarith
  linarith

private lemma lb_alpha_pow_exact :
    OInvL 6 (fun p ↦ (lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) := by
  have hu : ∀ᶠ p : ℝ in atTop, 0 < lbDelta p / lbT₁ p ∧ lbDelta p / lbT₁ p ≤ 2 / p ^ 4 := by
    refine (lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ))).mono fun p ⟨⟨hge, _⟩, hp4⟩ ↦ ?_
    have hp0 : 0 < p := by linarith
    dsimp only [lbDelta]
    refine ⟨div_pos (by positivity) (by linarith), ?_⟩
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hp0 4]
  refine ⟨32, by norm_num, (hu.and (lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ)))).mono
    fun p ⟨⟨hu0, hule⟩, ⟨htge, _⟩, hp4⟩ ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp4_le : (4 : ℝ) ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ (by norm_num) hp4 4
  have hp3_le : (4 : ℝ) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by norm_num) hp4 3
  have ht0 : 0 < lbT₁ p := by linarith
  have hu_half : |lbDelta p / lbT₁ p| ≤ 1 / 2 := by
    rw [abs_of_pos hu0]
    exact hule.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hlog := abs_log_one_add_sub_le hu_half
  have hlog1 : |Real.log (lbAlpha p) - lbDelta p / lbT₁ p| ≤ (lbDelta p / lbT₁ p) ^ 2 := by
    set u := lbDelta p / lbT₁ p
    have hu_le1 : u ≤ 1 / 2 := by rwa [abs_of_pos hu0] at hu_half
    have hrew : Real.log (1 + u) - u =
        (Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)) + (-(u ^ 2 / 2) + u ^ 3 / 3) := by ring
    dsimp only [lbAlpha]; rw [hrew]
    have h1 : |-(u ^ 2 / 2) + u ^ 3 / 3| ≤ u ^ 2 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [pow_nonneg hu0.le 2, pow_nonneg hu0.le 3]
    have hu4 : u ^ 4 ≤ u ^ 2 / 2 := by
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [pow_nonneg hu0.le 2]
    calc |(Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)) + (-(u ^ 2 / 2) + u ^ 3 / 3)|
        ≤ |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)| + |-(u ^ 2 / 2) + u ^ 3 / 3| :=
          abs_add_le _ _
      _ ≤ u ^ 4 + u ^ 2 / 2 := add_le_add hlog h1
      _ ≤ u ^ 2 := by linarith
  have hplog_err : |p * Real.log (lbAlpha p) - 1 / (p ^ 3 * lbT₁ p)| ≤ 4 / p ^ 7 := by
    have hrew : p * Real.log (lbAlpha p) - 1 / (p ^ 3 * lbT₁ p) =
        p * (Real.log (lbAlpha p) - lbDelta p / lbT₁ p) := by
      dsimp only [lbDelta]; field_simp [hp0.ne', ht0.ne']
    rw [hrew, abs_mul, abs_of_pos hp0]
    calc p * |Real.log (lbAlpha p) - lbDelta p / lbT₁ p| ≤ p * (lbDelta p / lbT₁ p) ^ 2 :=
          mul_le_mul_of_nonneg_left hlog1 hp0.le
      _ ≤ p * (2 / p ^ 4) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hule 2) hp0.le
      _ = 4 / p ^ 7 := by field_simp [hp0.ne']; ring
  have hplog_bd : |p * Real.log (lbAlpha p)| ≤ 4 / p ^ 3 := by
    have hmain : |1 / (p ^ 3 * lbT₁ p)| ≤ 2 / p ^ 3 := by
      rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hp0 3]
    have h47 : 4 / p ^ 7 ≤ 2 / p ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (4 : ℝ) ≤ 2 * p ^ 4 := by linarith
      nlinarith [pow_pos hp0 3]
    calc |p * Real.log (lbAlpha p)|
        = |(p * Real.log (lbAlpha p) - 1 / (p ^ 3 * lbT₁ p)) + 1 / (p ^ 3 * lbT₁ p)| := by ring_nf
      _ ≤ |p * Real.log (lbAlpha p) - 1 / (p ^ 3 * lbT₁ p)| + |1 / (p ^ 3 * lbT₁ p)| :=
          abs_add_le _ _
      _ ≤ 4 / p ^ 7 + 2 / p ^ 3 := add_le_add hplog_err hmain
      _ ≤ 4 / p ^ 3 := by
          linarith [h47, show (2 : ℝ) / p ^ 3 + 2 / p ^ 3 = 4 / p ^ 3 by ring]
  have hplog_le1 : |p * Real.log (lbAlpha p)| ≤ 1 := hplog_bd.trans (by
    rw [div_le_one (by positivity)]; linarith)
  have hexp := abs_exp_sub_le hplog_le1
  have hα_pos : 0 < lbAlpha p := by dsimp only [lbAlpha]; linarith
  have hpow : (lbAlpha p) ^ p = Real.exp (p * Real.log (lbAlpha p)) := by
    rw [Real.rpow_def_of_pos hα_pos, mul_comm]
  dsimp only
  rw [hpow]
  set z := p * Real.log (lbAlpha p)
  have hz_sq : |z| ^ 2 ≤ 16 / p ^ 6 := by
    calc |z| ^ 2 ≤ (4 / p ^ 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hplog_bd 2
      _ = 16 / p ^ 6 := by rw [div_pow]; ring
  have hz_cu : |z| ^ 3 ≤ 16 / p ^ 6 := by
    calc |z| ^ 3 = |z| * |z| ^ 2 := by ring
      _ ≤ 1 * (16 / p ^ 6) := mul_le_mul hplog_le1 hz_sq (by positivity) zero_le_one
      _ = 16 / p ^ 6 := one_mul _
  have h47 : 4 / p ^ 7 ≤ 4 / p ^ 6 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : p ^ 6 ≤ p ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hrew : Real.exp z - (1 + 1 / (p ^ 3 * lbT₁ p)) =
      (Real.exp z - (1 + z + z ^ 2 / 2)) + (z - 1 / (p ^ 3 * lbT₁ p)) + z ^ 2 / 2 := by ring
  rw [hrew]
  calc |(Real.exp z - (1 + z + z ^ 2 / 2)) + (z - 1 / (p ^ 3 * lbT₁ p)) + z ^ 2 / 2|
      ≤ |(Real.exp z - (1 + z + z ^ 2 / 2)) + (z - 1 / (p ^ 3 * lbT₁ p))| + |z ^ 2 / 2| :=
        abs_add_le _ _
    _ ≤ |Real.exp z - (1 + z + z ^ 2 / 2)| + |z - 1 / (p ^ 3 * lbT₁ p)| + |z| ^ 2 / 2 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |z| ^ 3 + 4 / p ^ 7 + (16 / p ^ 6) / 2 :=
        add_le_add (add_le_add hexp hplog_err) (by linarith)
    _ ≤ 16 / p ^ 6 + 4 / p ^ 6 + 8 / p ^ 6 := by
        linarith [hz_cu, h47, show (16 / p ^ 6) / 2 = 8 / p ^ 6 by ring]
    _ ≤ 32 / p ^ 6 := by
        have hpos : 0 ≤ 4 / p ^ 6 := by positivity
        linarith [show 16 / p ^ 6 + 4 / p ^ 6 + 8 / p ^ 6 + 4 / p ^ 6 = 32 / p ^ 6 by ring]

private lemma lb_R_exp : OInvL 3 (fun p ↦ lbR p - (1 + lbX / p + (-2 * lbX) / p ^ 2)) := by
  have hx_pos := lbX_pos
  have hx_lt := lbX_lt_two
  have hαp_1 : OInvL 3 (fun p ↦ (lbAlpha p) ^ p - 1) := by
    have hterm : OInvL 3 (fun p ↦ 1 / (p ^ 3 * lbT₁ p)) :=
      ⟨2, by norm_num, (lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ))).mono fun p ⟨⟨hge, _⟩, hp4⟩ ↦ by
        have hp0 : 0 < p := by linarith
        rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hp0 3]⟩
    exact ((lb_alpha_pow_exact.mono (by norm_num)).add hterm).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hinv_bd : OInvL 0 (fun p ↦ (lbLam₂ p)⁻¹ / p ^ 3) :=
    ⟨8, by norm_num, (lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ))).mono fun p ⟨⟨hge, hlt⟩, hp4⟩ ↦ by
      have hp0 : 0 < p := by linarith
      have hp4_le : (4 : ℝ) ^ 4 ≤ p ^ 4 := pow_le_pow_left₀ (by norm_num) hp4 4
      have h1st : 1 - lbS₁ p * lbT₁ p = 2 / p + lbX / p ^ 2 - 2 * lbX / p ^ 3 := by
        dsimp only [lbS₁, lbT₁]; field_simp [hp0.ne']; ring
      have h1st_pos : 0 < 1 - lbS₁ p * lbT₁ p := by
        rw [h1st, show 2 / p + lbX / p ^ 2 - 2 * lbX / p ^ 3 =
          (2 * p ^ 2 + lbX * p - 2 * lbX) / p ^ 3 by field_simp [hp0.ne']]
        exact div_pos (by nlinarith) (pow_pos hp0 3)
      have h1st_le : 1 - lbS₁ p * lbT₁ p ≤ 3 / p := by
        have hsub : 3 / p - (1 - lbS₁ p * lbT₁ p) = (p ^ 2 - lbX * p + 2 * lbX) / p ^ 3 := by
          rw [h1st]; field_simp [hp0.ne']; ring
        have hpos : 0 < (p ^ 2 - lbX * p + 2 * lbX) / p ^ 3 :=
          div_pos (by nlinarith) (pow_pos hp0 3)
        linarith
      have htδ_le : lbT₁ p + lbDelta p ≤ 2 := by
        dsimp only [lbDelta]
        have : 1 / p ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hinv_eq : (lbLam₂ p)⁻¹ / p ^ 3 = p * ((lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p)) := by
        dsimp only [lbLam₂, lbDelta]; field_simp [hp0.ne']
      dsimp only
      have hprod_pos : 0 < p * ((lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p)) :=
        mul_pos hp0 (mul_pos (by dsimp only [lbDelta]; positivity) h1st_pos)
      rw [hinv_eq, abs_of_pos hprod_pos, pow_zero, div_one]
      have hmul : (lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p) ≤ 2 * (3 / p) :=
        mul_le_mul htδ_le h1st_le h1st_pos.le (by norm_num)
      have h6 : p * ((lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p)) ≤ 6 := by
        calc p * ((lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p)) ≤ p * (2 * (3 / p)) :=
              mul_le_mul_of_nonneg_left hmul hp0.le
          _ = 6 := by field_simp [hp0.ne']; ring
      linarith⟩
  have herr1 : OInvL 3 (fun p ↦ ((lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) * (lbLam₂ p)⁻¹) := by
    have hm := lb_alpha_pow_exact.mul hinv_bd
    obtain ⟨C, hC, h⟩ := hm
    refine ⟨C, hC, (h.and (eventually_ge_atTop (4 : ℝ))).mono fun p ⟨hp, hp4⟩ ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have hrew : ((lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) * (lbLam₂ p)⁻¹ =
        p ^ 3 * (((lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) * ((lbLam₂ p)⁻¹ / p ^ 3)) := by
      field_simp [hp0.ne']
    dsimp only
    rw [hrew, abs_mul, abs_of_pos (pow_pos hp0 3)]
    have hle :
        |((lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) * ((lbLam₂ p)⁻¹ / p ^ 3)| ≤ C / p ^ 6 := by
      simpa only [add_zero] using hp
    calc p ^ 3 * |((lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) * ((lbLam₂ p)⁻¹ / p ^ 3)|
        ≤ p ^ 3 * (C / p ^ 6) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = C / p ^ 3 := by field_simp [hp0.ne']
  have herr2 : OInvL 3 (fun p ↦ (lbDelta p / lbT₁ p) * (p * (1 - lbS₁ p * lbT₁ p))) := by
    refine ⟨8, by norm_num,
      (lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ))).mono fun p ⟨⟨hge, _⟩, hp4⟩ ↦ ?_⟩
    have hp0 : 0 < p := by linarith
    have h1st : 1 - lbS₁ p * lbT₁ p = 2 / p + lbX / p ^ 2 - 2 * lbX / p ^ 3 := by
      dsimp only [lbS₁, lbT₁]; field_simp [hp0.ne']; ring
    have h1st_pos : 0 < 1 - lbS₁ p * lbT₁ p := by
      rw [h1st, show 2 / p + lbX / p ^ 2 - 2 * lbX / p ^ 3 =
        (2 * p ^ 2 + lbX * p - 2 * lbX) / p ^ 3 by field_simp [hp0.ne']]
      exact div_pos (by nlinarith) (pow_pos hp0 3)
    have h1st_le : p * (1 - lbS₁ p * lbT₁ p) ≤ 3 := by
      have hdiff : 3 - p * (2 / p + lbX / p ^ 2 - 2 * lbX / p ^ 3) =
          (p ^ 2 - lbX * p + 2 * lbX) / p ^ 2 := by field_simp [hp0.ne']; ring
      have hpos : 0 < (p ^ 2 - lbX * p + 2 * lbX) / p ^ 2 :=
        div_pos (by nlinarith) (pow_pos hp0 2)
      rw [h1st]; linarith
    have hdt_le : lbDelta p / lbT₁ p ≤ 2 / p ^ 4 := by
      dsimp only [lbDelta]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hp0 4]
    rw [abs_of_pos (mul_pos (div_pos (by dsimp only [lbDelta]; positivity) (by linarith))
      (mul_pos hp0 h1st_pos))]
    calc (lbDelta p / lbT₁ p) * (p * (1 - lbS₁ p * lbT₁ p)) ≤ (2 / p ^ 4) * 3 :=
          mul_le_mul hdt_le h1st_le (mul_pos hp0 h1st_pos).le (by positivity)
      _ = 6 / p ^ 4 := by ring
      _ ≤ 8 / p ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : p ^ 3 ≤ p ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
          nlinarith [pow_pos hp0 3]
  refine ((herr1.add herr2).sub hαp_1).congr_eventually
    ((lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ))).mono fun p ⟨⟨hge, _⟩, hp4⟩ ↦ ?_)
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < lbT₁ p := by linarith
  have h1st_pos : 0 < 1 - lbS₁ p * lbT₁ p := by
    have h1st : 1 - lbS₁ p * lbT₁ p = (2 * p ^ 2 + lbX * p - 2 * lbX) / p ^ 3 := by
      dsimp only [lbS₁, lbT₁]; field_simp [hp0.ne']; ring
    rw [h1st]; exact div_pos (by nlinarith) (pow_pos hp0 3)
  have hlam₂_ne : lbLam₂ p ≠ 0 := by dsimp only [lbLam₂, lbDelta]; positivity
  have hR_rew : lbR p = ((lbAlpha p) ^ p - 1) * (lbLam₂ p)⁻¹ - (lbAlpha p) ^ p := by
    dsimp only [lbR, lbProd]; field_simp [hlam₂_ne]; ring
  have hmain : (1 / (p ^ 3 * lbT₁ p)) * (lbLam₂ p)⁻¹ =
      (1 + lbDelta p / lbT₁ p) * (p * (1 - lbS₁ p * lbT₁ p)) := by
    dsimp only [lbLam₂, lbDelta]; field_simp [hp0.ne', ht0.ne']
  have hpoly : p * (1 - lbS₁ p * lbT₁ p) = 2 + lbX / p + (-2 * lbX) / p ^ 2 := by
    dsimp only [lbS₁, lbT₁]; field_simp [hp0.ne']; ring
  dsimp only; rw [hR_rew]
  have hsplit : ((lbAlpha p) ^ p - 1) * (lbLam₂ p)⁻¹ =
      ((lbAlpha p) ^ p - (1 + 1 / (p ^ 3 * lbT₁ p))) * (lbLam₂ p)⁻¹ +
      (1 / (p ^ 3 * lbT₁ p)) * (lbLam₂ p)⁻¹ := by ring
  rw [hsplit, hmain]
  have hexpand : (1 + lbDelta p / lbT₁ p) * (p * (1 - lbS₁ p * lbT₁ p)) =
      p * (1 - lbS₁ p * lbT₁ p) + (lbDelta p / lbT₁ p) * (p * (1 - lbS₁ p * lbT₁ p)) := by ring
  rw [hexpand, hpoly]; ring

private lemma lb_1mt₂_rat :
    OInvL 3 (fun p ↦ (1 - lbT₂ p) / (2 / p) - (1 + 0 / p + (lbX ^ 2 / 2) / p ^ 2)) := by
  have hx_pos := lbX_pos
  have hx_lt := lbX_lt_two
  have hR_inv : OInvL 3 (fun p ↦ (lbR p)⁻¹ - (1 + (-lbX) / p + (2 * lbX + lbX ^ 2) / p ^ 2)) := by
    let u : ℝ → ℝ := fun p ↦ lbR p - 1
    have hu : OInvL 1 u :=
      ((lb_R_exp.mono (by norm_num)).add
        ((oInvL_div lbX).add
          ((oInvL_const_div (-2 * lbX) 2).mono (by norm_num)))).congr_eventually
        (Eventually.of_forall fun p ↦ by dsimp only [u]; ring)
    have hu2 : OInvL 3 (fun p ↦ (u p) ^ 2 - lbX ^ 2 / p ^ 2) := by
      let g : ℝ → ℝ := fun p ↦ u p - lbX / p
      have hg : OInvL 2 g :=
        ((lb_R_exp.mono (by norm_num)).add (oInvL_const_div (-2 * lbX) 2)).congr_eventually
          (Eventually.of_forall fun p ↦ by dsimp only [g, u]; ring)
      have hlin : OInvL 1 (fun p ↦ 2 * (lbX / p) + g p) :=
        ((oInvL_div lbX).const_mul 2).add (hg.mono (by norm_num))
      have hprod : OInvL 3 (fun p ↦ g p * (2 * (lbX / p) + g p)) := by
        simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hg.mul hlin
      refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
      have hp0 : p ≠ 0 := by linarith
      dsimp only [g]; field_simp [hp0]; ring
    refine (((oInvL_inv_3 hu).sub lb_R_exp).add hu2).congr_eventually
      (Eventually.of_forall fun p ↦ by dsimp only [u]; ring)
  have hN : OInvL 3 (fun p ↦ (p / 2) * (lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p) -
      (1 + (lbX / 2) / p + (-2 * lbX) / p ^ 2)) := by
    have hrem : OInvL 3 (fun p ↦ (-(lbX ^ 2 / 2)) / p ^ 3 + (1 + lbX ^ 2) / p ^ 4 +
        (lbX / 2) / p ^ 5 + (-lbX) / p ^ 6) :=
      (((oInvL_const_div _ 3).add ((oInvL_const_div _ 4).mono (by norm_num))).add
        ((oInvL_const_div _ 5).mono (by norm_num))).add
        ((oInvL_const_div _ 6).mono (by norm_num))
    refine hrem.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [lbS₁, lbT₁, lbDelta]; field_simp [hp0]; ring
  have hprod_ev := oInvL_mul_expand3 hN hR_inv
  have hR_pos_ev : ∀ᶠ p : ℝ in atTop, 1 / 2 ≤ lbR p := by
    have h1 : OInvL 1 (fun p ↦ lbR p - 1) :=
      ((lb_R_exp.mono (by norm_num)).add
        ((oInvL_div lbX).add
          ((oInvL_const_div (-2 * lbX) 2).mono (by norm_num)))).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    exact (h1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ by
      linarith [(abs_le.1 hp).1]
  refine hprod_ev.congr_eventually
    ((hR_pos_ev.and (lb_t₁_ev.and (eventually_ge_atTop (4 : ℝ)))).mono
      fun p ⟨hRge, ⟨htge, _⟩, hp4⟩ ↦ ?_)
  have hp0 : 0 < p := by linarith
  have hR0 : lbR p ≠ 0 := by linarith
  have h1st_pos : 0 < 1 - lbS₁ p * lbT₁ p := by
    have h1st : 1 - lbS₁ p * lbT₁ p = (2 * p ^ 2 + lbX * p - 2 * lbX) / p ^ 3 := by
      dsimp only [lbS₁, lbT₁]; field_simp [hp0.ne']; ring
    rw [h1st]; exact div_pos (by nlinarith) (pow_pos hp0 3)
  have h1st' : 1 - lbT₁ p * lbS₁ p ≠ 0 := by rw [mul_comm]; exact h1st_pos.ne'
  have hprod_sub_ne : lbProd p - 1 ≠ 0 := by
    intro h; apply hR0; dsimp only [lbR]; rw [h, zero_div]
  have h1mt₂_eq : (1 - lbT₂ p) / (2 / p) =
      lbX / (2 * p) + (p / 2) * (lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p) * (lbR p)⁻¹ := by
    have hδ_div : lbDelta p / (lbProd p - 1) =
        (lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p) * (lbR p)⁻¹ := by
      dsimp only [lbR, lbLam₂]
      have htδ0 : lbT₁ p + lbDelta p ≠ 0 := by dsimp only [lbDelta]; positivity
      have hδ0 : lbDelta p ≠ 0 := by dsimp only [lbDelta]; positivity
      field_simp [hprod_sub_ne, h1st_pos.ne', h1st', htδ0, hδ0]
    dsimp only [lbT₂]
    rw [show 1 - (lbT₁ p - lbDelta p / (lbProd p - 1)) = (1 - lbT₁ p) + lbDelta p / (lbProd p - 1)
      by ring, hδ_div]
    dsimp only [lbT₁]; field_simp [hp0.ne']; ring
  dsimp only; rw [h1mt₂_eq]; field_simp [hp0.ne']; ring

private lemma eventually_approx_sub_choiBellmanConstant_le :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℝ in atTop,
      choiSuppressionApprox p - choiBellmanConstant p ≤ M / p ^ 2 := by
  have hx_pos := lbX_pos
  have hx_lt := lbX_lt_two
  -- Step 4: Powers `((1 - lbT₂)/(2/p))^p`, `((lbT₁+lbDelta)*lbS₁)^p`, `(lbT₁+lbDelta)^p`
  have hpow_t₂ : OInvL 2 (fun p ↦ ((1 - lbT₂ p) / (2 / p)) ^ p - (1 + (lbX ^ 2 / 2) / p)) := by
    have h := oInvL_rpow_poly2 0 (lbX ^ 2 / 2) lb_1mt₂_rat
    refine h.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    have harg : 1 + (0 / p + (lbX ^ 2 / 2) / p ^ 2 +
        ((1 - lbT₂ p) / (2 / p) - (1 + 0 / p + (lbX ^ 2 / 2) / p ^ 2))) =
        (1 - lbT₂ p) / (2 / p) := by ring
    dsimp only; rw [harg, Real.exp_zero]; ring
  have hpow_s₁ : OInvL 2 (fun p ↦ ((lbT₁ p + lbDelta p) * lbS₁ p) ^ p -
      Real.exp (-2) * (1 + (-lbX - 2) / p)) := by
    have hr : OInvL 3 (fun p ↦ (2 * lbX) / p ^ 3 + 1 / p ^ 4 + (-2) / p ^ 5) :=
      ((oInvL_const_div _ 3).add ((oInvL_const_div _ 4).mono (by norm_num))).add
        ((oInvL_const_div _ 5).mono (by norm_num))
    have h := oInvL_rpow_poly2 (-2) (-lbX) hr
    refine h.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have harg : 1 + (-2 / p + -lbX / p ^ 2 + ((2 * lbX) / p ^ 3 + 1 / p ^ 4 + (-2) / p ^ 5)) =
        (lbT₁ p + lbDelta p) * lbS₁ p := by dsimp only [lbS₁, lbT₁, lbDelta]; field_simp [hp0]; ring
    dsimp only; rw [harg]; ring
  have hpow_tδ : OInvL 2 (fun p ↦ (lbT₁ p + lbDelta p) ^ p - (1 + (-lbX) / p)) := by
    have h := oInvL_rpow_poly2 0 (-lbX) ((oInvL_const_div 1 4).mono (by norm_num : 3 ≤ 4))
    refine h.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    have harg : 1 + (0 / p + -lbX / p ^ 2 + 1 / p ^ 4) = lbT₁ p + lbDelta p := by
      dsimp only [lbT₁, lbDelta]; ring
    dsimp only; rw [harg, Real.exp_zero]; ring
  -- Step 5: Ratio `num / den` and its log/exp
  let num : ℝ → ℝ := fun p ↦ lbR p + ((lbT₁ p + lbDelta p) * lbS₁ p) ^ p
  let den : ℝ → ℝ := fun p ↦ lbR p * ((1 - lbT₂ p) / (2 / p)) ^ p + (lbT₁ p + lbDelta p) ^ p
  let lbC : ℝ → ℝ := fun p ↦ (p / 2) * (num p / den p) ^ (1 / p)
  have hR2 : OInvL 2 (fun p ↦ lbR p - (1 + lbX / p)) :=
    ((lb_R_exp.mono (by norm_num)).add (oInvL_const_div (-2 * lbX) 2)).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hnum : OInvL 2 (fun p ↦ num p -
      ((1 + Real.exp (-2)) + (lbX + Real.exp (-2) * (-lbX - 2)) / p)) :=
    (hR2.add hpow_s₁).congr_eventually (Eventually.of_forall fun p ↦ by dsimp only [num]; ring)
  have hden : OInvL 2 (fun p ↦ den p - (2 + (lbX ^ 2 / 2) / p)) :=
    ((oInvL_mul_expand2 hR2 hpow_t₂).add hpow_tδ).congr_eventually
      (Eventually.of_forall fun p ↦ by dsimp only [den]; ring)
  have hden_inv : OInvL 2 (fun p ↦ (den p)⁻¹ - (1 / 2 + (-(lbX ^ 2 / 8)) / p)) := by
    let u : ℝ → ℝ := fun p ↦ (den p - 2) / 2
    have hu_exp : OInvL 2 (fun p ↦ u p - (lbX ^ 2 / 4) / p) :=
      (hden.const_mul (1 / 2)).congr_eventually
        (Eventually.of_forall fun p ↦ by dsimp only [u]; ring)
    have hu : OInvL 1 u :=
      ((hu_exp.mono (by norm_num)).add (oInvL_div (lbX ^ 2 / 4))).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    have hu2 : OInvL 2 (fun p ↦ (u p) ^ 2) := by
      simpa only [show (1 : ℕ) + 1 = 2 by norm_num, sq] using hu.mul hu
    have hinv := ((((oInvL_inv_3 hu).mono (by norm_num)).add hu2).sub hu_exp).const_mul (1 / 2)
    refine hinv.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    have hrew : (1 + u p)⁻¹ * (1 / 2) = (den p)⁻¹ := by
      dsimp only [u]; rw [show 1 + (den p - 2) / 2 = den p / 2 by ring, inv_div]; ring
    dsimp only; linear_combination hrew
  let M₀ : ℝ := (1 + Real.exp (-2)) / 2
  have hM₀_pos : 0 < M₀ := by dsimp only [M₀]; positivity
  let r₁ : ℝ := 1 - 6 * lbQ + 4 * lbQ ^ 2
  have hrat : OInvL 2 (fun p ↦ num p / den p - (M₀ + (M₀ * r₁) / p)) := by
    have hm := oInvL_mul_expand2 hnum hden_inv
    refine hm.congr_eventually (Eventually.of_forall fun p ↦ ?_)
    have hcoef : (1 + Real.exp (-2)) * (-(lbX ^ 2 / 8)) +
        (lbX + Real.exp (-2) * (-lbX - 2)) * (1 / 2) = M₀ * r₁ := by
      dsimp only [M₀, r₁, lbX]
      rw [lb_exp_neg_two_eq]
      have h1q : 1 - lbQ ≠ 0 := by linarith [lbQ_bounds.2]
      field_simp [h1q]; ring
    dsimp only [div_eq_mul_inv]
    rw [hcoef]; dsimp only [M₀]; ring
  let u_rat : ℝ → ℝ := fun p ↦ (num p / den p - M₀) / M₀
  have hu_rat_exp : OInvL 2 (fun p ↦ u_rat p - r₁ / p) :=
    (hrat.const_mul M₀⁻¹).congr_eventually (Eventually.of_forall fun p ↦ by
      dsimp only [u_rat]; field_simp [hM₀_pos.ne']; ring)
  have hu_rat1 : OInvL 1 u_rat :=
    ((hu_rat_exp.mono (by norm_num)).add (oInvL_div r₁)).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hu_rat2 : OInvL 2 (fun p ↦ (u_rat p) ^ 2) := by
    simpa only [show (1 : ℕ) + 1 = 2 by norm_num, sq] using hu_rat1.mul hu_rat1
  have hlog_rat : OInvL 2 (fun p ↦ Real.log (num p / den p) - (2 * choiAlpha1 + r₁ / p)) := by
    have h1 := (((oInvL_log_3 hu_rat1).mono (by norm_num)).add hu_rat_exp).sub
      (hu_rat2.const_mul (1 / 2))
    refine h1.congr_eventually
      ((hu_rat1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ ?_)
    have h1u_pos : 0 < 1 + u_rat p := by linarith [(abs_le.1 hp).1]
    have heq : num p / den p = M₀ * (1 + u_rat p) := by
      dsimp only [u_rat]; field_simp [hM₀_pos.ne']; ring
    have ha1 : choiAlpha1 = 2⁻¹ * Real.log ((1 + Real.exp (-2)) / 2) := rfl
    have hlogM₀ : Real.log M₀ = 2 * choiAlpha1 := by rw [ha1]; dsimp only [M₀]; ring
    dsimp only; rw [heq, Real.log_mul hM₀_pos.ne' h1u_pos.ne', hlogM₀]; ring
  let w : ℝ → ℝ := fun p ↦ (1 / p) * Real.log (num p / den p)
  have hw_exp : OInvL 3 (fun p ↦ w p - (2 * choiAlpha1 / p + r₁ / p ^ 2)) := by
    refine ((oInvL_div 1).mul hlog_rat).congr_eventually
      ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [w]; field_simp [hp0]
  have hw1 : OInvL 1 w :=
    ((hw_exp.mono (by norm_num)).add
      ((oInvL_div (2 * choiAlpha1)).add
        ((oInvL_const_div r₁ 2).mono (by norm_num)))).congr_eventually
      (Eventually.of_forall fun p ↦ by ring)
  have hw2 : OInvL 3 (fun p ↦ (w p) ^ 2 - (2 * choiAlpha1) ^ 2 / p ^ 2) := by
    let g : ℝ → ℝ := fun p ↦ w p - 2 * choiAlpha1 / p
    have hg : OInvL 2 g :=
      ((hw_exp.mono (by norm_num)).add (oInvL_const_div r₁ 2)).congr_eventually
        (Eventually.of_forall fun p ↦ by dsimp only [g]; ring)
    have hlin : OInvL 1 (fun p ↦ 2 * (2 * choiAlpha1 / p) + g p) :=
      ((oInvL_div (2 * choiAlpha1)).const_mul 2).add (hg.mono (by norm_num))
    have hprod : OInvL 3 (fun p ↦ g p * (2 * (2 * choiAlpha1 / p) + g p)) := by
      simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hg.mul hlin
    refine hprod.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    dsimp only [g]; field_simp [hp0]; ring
  have hexp_w :
      OInvL 3 (fun p ↦ Real.exp (w p) - (1 + 2 * choiAlpha1 / p + 2 * choiAlpha2 / p ^ 2)) := by
    have hcomb := ((oInvL_exp_3 hw1).add hw_exp).add (hw2.const_mul (1 / 2))
    refine hcomb.congr_eventually ((eventually_ge_atTop (1 : ℝ)).mono fun p hp ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have ha2_def : choiAlpha2 = choiAlpha1 ^ 2 + 2⁻¹ - 3 * lbQ + 2 * lbQ ^ 2 := rfl
    have ha2 : 2 * choiAlpha2 = r₁ + (2 * choiAlpha1) ^ 2 / 2 := by
      rw [ha2_def]; dsimp only [r₁]; ring
    dsimp only; rw [ha2]; field_simp [hp0]; ring
  have hrat_pos : ∀ᶠ p : ℝ in atTop, 0 < num p / den p :=
    (hu_rat1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ by
      have h1u : 0 < 1 + u_rat p := by linarith [(abs_le.1 hp).1]
      have heq : num p / den p = M₀ * (1 + u_rat p) := by
        dsimp only [u_rat]; field_simp [hM₀_pos.ne']; ring
      rw [heq]; exact mul_pos hM₀_pos h1u
  have hlbC_approx : OInvL 2 (fun p ↦ lbC p - choiSuppressionApprox p) := by
    refine ((hexp_w.mul_p).const_mul (1 / 2)).congr_eventually
      ((hrat_pos.and (eventually_ge_atTop (2 : ℝ))).mono fun p ⟨hrp, hp2⟩ ↦ ?_)
    have hp0 : p ≠ 0 := by linarith
    have hmax : max p (p / (p - 1)) = p :=
      max_eq_left (by rw [div_le_iff₀ (by linarith)]; nlinarith)
    have hrpow : (num p / den p) ^ (1 / p) = Real.exp (w p) := by
      rw [Real.rpow_def_of_pos hrp]; congr 1; dsimp only [w]; ring
    have happrox : choiSuppressionApprox p = p / 2 + choiAlpha1 + choiAlpha2 / p := by
      have h2 := two_mul_choiSuppressionApprox_sub_one p
      rw [hmax] at h2
      have h2a : 2 * choiAlpha2 / p = 2 * (choiAlpha2 / p) := by ring
      linarith
    dsimp only [lbC]
    rw [happrox, hrpow]; field_simp [hp0]
  -- Step 6: Verify cycle admissibility eventually and apply the cycle lower bound
  have hR_pos_ev : ∀ᶠ p : ℝ in atTop, 1 / 2 ≤ lbR p := by
    have h1 : OInvL 1 (fun p ↦ lbR p - 1) :=
      ((lb_R_exp.mono (by norm_num)).add
        ((oInvL_div lbX).add
          ((oInvL_const_div (-2 * lbX) 2).mono (by norm_num)))).congr_eventually
        (Eventually.of_forall fun p ↦ by ring)
    exact (h1.eventually_abs_le (by norm_num : (0 : ℝ) < 1 / 2)).mono fun p hp ↦ by
      linarith [(abs_le.1 hp).1]
  have ht₂_pos_ev : ∀ᶠ p : ℝ in atTop, 0 < lbT₂ p := by
    have h1mt₂_bd := (lb_1mt₂_rat.mono (by norm_num : 1 ≤ 3)).eventually_abs_le
      (by norm_num : (0 : ℝ) < 1 / 2)
    refine (h1mt₂_bd.and (eventually_ge_atTop (8 : ℝ))).mono fun p ⟨hbd, hp8⟩ ↦ ?_
    have hp0 : 0 < p := by linarith
    simp only [zero_div, add_zero] at hbd
    have hle : (1 - lbT₂ p) / (2 / p) ≤ 2 := by
      have hterm : (lbX ^ 2 / 2) / p ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [(abs_le.1 hbd).2]
    have h1m : 1 - lbT₂ p ≤ 4 / p := by
      have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 / p)).1 hle
      have h4 : 2 * (2 / p) = 4 / p := by ring
      linarith
    have h4p : 4 / p ≤ 1 / 2 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
    linarith
  obtain ⟨M, hM, hdiff⟩ := hlbC_approx
  refine ⟨M, hM, (hdiff.and (hR_pos_ev.and (ht₂_pos_ev.and
    (lb_t₁_ev.and (eventually_ge_atTop (8 : ℝ)))))).mono
    fun p ⟨hd, hRge, ht₂p, ⟨ht₁ge, ht₁lt⟩, hp8⟩ ↦ ?_⟩
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hs₁0 : 0 < lbS₁ p := by
    dsimp only [lbS₁]; rw [sub_pos, div_lt_one hp0]; linarith
  have hs₁1 : lbS₁ p < 1 := by dsimp only [lbS₁]; linarith [div_pos zero_lt_two hp0]
  have ht₁0 : 0 < lbT₁ p := by linarith
  have hδ0 : 0 < lbDelta p := by dsimp only [lbDelta]; positivity
  have h1st : 1 - lbS₁ p * lbT₁ p = (2 * p ^ 2 + lbX * p - 2 * lbX) / p ^ 3 := by
    dsimp only [lbS₁, lbT₁]; field_simp [hp0.ne']; ring
  have h1st_pos : 0 < 1 - lbS₁ p * lbT₁ p := by
    rw [h1st]; exact div_pos (by nlinarith) (pow_pos hp0 3)
  have hlam₂_pos : 0 < lbLam₂ p := by dsimp only [lbLam₂]; positivity
  have hlam₂_lt : lbLam₂ p < 1 := by
    dsimp only [lbLam₂]
    rw [div_lt_one (mul_pos (by linarith) h1st_pos)]
    have h1st_ge : 1 / p ≤ 1 - lbS₁ p * lbT₁ p := by
      rw [h1st, div_le_div_iff₀ hp0 (pow_pos hp0 3)]; nlinarith
    have hlow : (1 / 2) * (1 / p) ≤ (lbT₁ p + lbDelta p) * (1 - lbS₁ p * lbT₁ p) :=
      mul_le_mul (by linarith) h1st_ge (by positivity) (by linarith)
    have hδ_small : lbDelta p < (1 / 2) * (1 / p) := by
      dsimp only [lbDelta]; rw [show (1 / 2) * (1 / p) = 1 / (2 * p) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hp3 : (8 : ℝ) ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (by norm_num) hp8 3
      have hmul : 2 * p < p ^ 4 := by nlinarith
      linarith
    linarith
  have hprod_gt : 1 < lbProd p := by
    have : 0 < lbR p * lbLam₂ p := mul_pos (by linarith) hlam₂_pos
    have hrew : lbR p * lbLam₂ p = lbProd p - 1 := by
      dsimp only [lbR]; exact div_mul_cancel₀ _ hlam₂_pos.ne'
    linarith
  -- Every `c ≥ 0` with `IsChoiBiconcaveMajorant p c` satisfies `lbC p ≤ c`
  have hlb_le : lbC p ≤ choiBellmanConstant p := by
    refine le_choiBellmanConstant_of_forall_le hp2 fun c hc0 hmaj ↦ ?_
    have hc_pos : 0 < c :=
      lt_of_lt_of_le zero_lt_one (one_le_of_isChoiBiconcaveMajorant hp0 hc0 hmaj)
    have hcyc := isChoiBiconcaveMajorant_cycle_lower_bound hp2 hc_pos hmaj hs₁0 hs₁1 ht₁0 ht₁lt
      hδ0 hlam₂_pos hlam₂_lt hprod_gt ht₂p
    have h1ms₁ : 1 - lbS₁ p = 2 / p := by dsimp only [lbS₁]; ring
    have hlb_eq : (1 / (1 - lbS₁ p)) *
        ((lbR p + ((lbT₁ p + lbDelta p) * lbS₁ p) ^ p) /
          (lbR p * ((1 - lbT₂ p) / (1 - lbS₁ p)) ^ p + (lbT₁ p + lbDelta p) ^ p)) ^ (1 / p) =
        lbC p := by
      dsimp only [lbC, num, den]; rw [h1ms₁, one_div_div]
    dsimp only at hcyc
    dsimp only [lbAlpha, lbLam₂, lbProd, lbR, lbT₂] at hlb_eq
    rw [hlb_eq] at hcyc
    exact hcyc
  linarith [(abs_le.1 hd).1]

end LowerBound

/-! ### Section 3: Uniform two-sided $O((r^*)^{-2})$ asymptotics for all $r > 1$ -/

section UniformAsymptotics

/-- **Uniform two-sided $O((r^*)^{-2})$ three-term asymptotics for `choiBellmanConstant`** (under
standard Lean axioms): there exists an absolute constant `M > 0` such that
`|choiBellmanConstant r - choiSuppressionApprox r| ≤ M / (max r (r / (r - 1))) ^ 2` for every
`r > 1`. -/
theorem exists_abs_choiBellmanConstant_sub_choiSuppressionApprox_le :
    ∃ M : ℝ, 0 < M ∧ ∀ ⦃r : ℝ⦄, 1 < r →
      |choiBellmanConstant r - choiSuppressionApprox r| ≤ M / (max r (r / (r - 1))) ^ 2 := by
  obtain ⟨M₁, hM₁, hup⟩ := eventually_choiBellmanConstant_sub_approx_le
  obtain ⟨M₂, hM₂, hlo⟩ := eventually_approx_sub_choiBellmanConstant_le
  rw [Filter.eventually_atTop] at hup hlo
  obtain ⟨p₁, hp₁⟩ := hup
  obtain ⟨p₂, hp₂⟩ := hlo
  let p₀ : ℝ := max 2 (max p₁ p₂)
  have hp₀_ge2 : 2 ≤ p₀ := le_max_left _ _
  have hp₀_ge1 : p₁ ≤ p₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hp₀_ge2' : p₂ ≤ p₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hp₀_pos : 0 < p₀ := by linarith
  let K_cpt : ℝ := (p₀ / 2 + (p₀ / 2 + |choiAlpha1| + |choiAlpha2|)) * p₀ ^ 2
  let M : ℝ := max (max M₁ M₂) (K_cpt + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le hM₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨M, hM_pos, fun r hr ↦ ?_⟩
  -- Reduce to `p := max r (r / (r - 1)) ≥ 2` via conjugate symmetry
  suffices hge2 : ∀ p : ℝ, 2 ≤ p →
      |choiBellmanConstant p - choiSuppressionApprox p| ≤ M / p ^ 2 by
    by_cases hr2 : 2 ≤ r
    · have hmax : max r (r / (r - 1)) = r :=
        max_eq_left (by rw [div_le_iff₀ (by linarith)]; nlinarith)
      rw [hmax]; exact hge2 r hr2
    · push Not at hr2
      set q : ℝ := r / (r - 1)
      have hq2 : 2 ≤ q := by rw [le_div_iff₀ (by linarith)]; linarith
      have hmax : max r q = q := max_eq_right (by linarith)
      rw [hmax, ← choiBellmanConstant_conj hr, ← choiSuppressionApprox_conj hr]
      exact hge2 q hq2
  intro p hp2
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  by_cases hbig : p₀ ≤ p
  · have h1 := hp₁ p (hp₀_ge1.trans hbig)
    have h2 := hp₂ p (hp₀_ge2'.trans hbig)
    have hM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : M₂ ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    rw [abs_le]
    exact ⟨by linarith [div_le_div_of_nonneg_right hM2 (pow_nonneg hp0.le 2)],
      by linarith [div_le_div_of_nonneg_right hM1 (pow_nonneg hp0.le 2)]⟩
  · push Not at hbig
    have hmax : max p (p / (p - 1)) = p :=
      max_eq_left (by rw [div_le_iff₀ (by linarith)]; nlinarith)
    have hB_nn : 0 ≤ choiBellmanConstant p := choiBellmanConstant_nonneg p
    have hB_le : choiBellmanConstant p ≤ p₀ / 2 := by
      have h := choiBellmanConstant_le_half_max hp1
      rw [hmax] at h; linarith
    have hA_abs : |choiSuppressionApprox p| ≤ p₀ / 2 + |choiAlpha1| + |choiAlpha2| := by
      have happrox : choiSuppressionApprox p = p / 2 + choiAlpha1 + choiAlpha2 / p := by
        have h2 := two_mul_choiSuppressionApprox_sub_one p
        rw [hmax] at h2
        have h2a : 2 * choiAlpha2 / p = 2 * (choiAlpha2 / p) := by ring
        linarith
      rw [happrox]
      have hdiv : |choiAlpha2 / p| ≤ |choiAlpha2| := by
        rw [abs_div, abs_of_pos hp0]
        exact div_le_self (abs_nonneg _) (by linarith)
      calc |p / 2 + choiAlpha1 + choiAlpha2 / p|
          ≤ |p / 2 + choiAlpha1| + |choiAlpha2 / p| := abs_add_le _ _
        _ ≤ (|p / 2| + |choiAlpha1|) + |choiAlpha2| :=
            add_le_add (abs_add_le _ _) hdiv
        _ = p / 2 + |choiAlpha1| + |choiAlpha2| := by rw [abs_of_pos (by positivity)]
        _ ≤ p₀ / 2 + |choiAlpha1| + |choiAlpha2| := by linarith
    have hdiff_le : |choiBellmanConstant p - choiSuppressionApprox p| ≤
        p₀ / 2 + (p₀ / 2 + |choiAlpha1| + |choiAlpha2|) := by
      calc |choiBellmanConstant p - choiSuppressionApprox p|
          ≤ |choiBellmanConstant p| + |choiSuppressionApprox p| := abs_sub _ _
        _ = choiBellmanConstant p + |choiSuppressionApprox p| := by rw [abs_of_nonneg hB_nn]
        _ ≤ p₀ / 2 + (p₀ / 2 + |choiAlpha1| + |choiAlpha2|) := add_le_add hB_le hA_abs
    have hp_sq : p ^ 2 ≤ p₀ ^ 2 := pow_le_pow_left₀ hp0.le hbig.le 2
    have hM_ge : K_cpt ≤ M := by
      have : K_cpt + 1 ≤ M := le_max_right _ _
      linarith
    rw [le_div_iff₀ (pow_pos hp0 2)]
    calc |choiBellmanConstant p - choiSuppressionApprox p| * p ^ 2
        ≤ (p₀ / 2 + (p₀ / 2 + |choiAlpha1| + |choiAlpha2|)) * p₀ ^ 2 :=
          mul_le_mul hdiff_le hp_sq (by positivity) (by positivity)
      _ = K_cpt := rfl
      _ ≤ M := hM_ge

end UniformAsymptotics

end PaperLib.Analysis.Normed.MonotoneBasisSuppression
