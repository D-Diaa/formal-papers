module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.Characteristics

import TauCeti.Analysis.Complex.UpperHalfPlane.Exp
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta

/-!
# Duplication, 2-Isogeny, and Modular Transformations of Jacobi Theta Characteristics

This module develops the duplication, 2-isogeny, and modular $T$ and $S$ transformation laws
for the four complex Jacobi/Mumford theta functions `ModularForm.jacobiTheta00`,
`ModularForm.jacobiTheta01`, `ModularForm.jacobiTheta10`, and `ModularForm.jacobiTheta11`.

## Main declarations

- Duplication and 2-isogeny identities: `jacobiTheta00_mul_jacobiTheta01`,
  `jacobiTheta10_mul_jacobiTheta11`, `jacobiTheta00_two_mul_jacobiTheta10_two`,
  `jacobiTheta01_two_mul_jacobiTheta11_two`, `eta_cube_mul_jacobiTheta11_two_mul`,
  and the Wakimoto half-tau shifted variants
  `jacobiTheta00_two_add_half_mul_jacobiTheta10`,
  `jacobiTheta01_two_add_half_mul_jacobiTheta11`,
  `jacobiTheta00_two_sub_half_mul_jacobiTheta10`,
  `jacobiTheta01_two_sub_half_mul_jacobiTheta11`.
- Modular $T$ and $S$ transformations: `jacobiTheta00_add_one`, `jacobiTheta01_add_one`,
  `jacobiTheta10_add_one`, `jacobiTheta11_add_one`, `jacobiTheta00_neg_one_div`,
  `jacobiTheta01_neg_one_div`, `jacobiTheta10_neg_one_div`, `jacobiTheta11_neg_one_div`,
  squared branch-free $S$-laws (`*_sq_neg_one_div`), and
  `eta_cube_mul_jacobiTheta11_neg_one_div`.
-/

@[expose] public section

noncomputable section

open Complex
open scoped Real ModularForm

namespace ModularForm

private lemma im_ofReal_mul_pos {c : ℝ} (hc : 0 < c) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((c : ℂ) * τ).im := by
  rw [im_ofReal_mul]
  exact mul_pos hc hτ

private lemma cexp_neg_pi_mul_I_div_two : cexp (-π * I / 2) = -I := by
  rw [show (-π * I / 2 : ℂ) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  simp

private lemma multipliable_one_sub_pow_one {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) := by
  simpa using TauCeti.multipliable_one_sub_pow_mul hq 1

private lemma multipliable_one_add_pow_mul {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    Multipliable fun n : ℕ ↦ 1 + q ^ (n + 1) * w := by
  simpa using TauCeti.multipliable_one_sub_pow_mul hq (-w)

private lemma multipliable_one_add_odd_sq {q s : ℂ} (hq : ‖q‖ < 1) (hq_sq : q = s ^ 2)
    (hs0 : s ≠ 0) (w : ℂ) : Multipliable fun n : ℕ ↦ 1 + s ^ (2 * n + 1) * w := by
  refine (TauCeti.multipliable_one_sub_pow_mul hq (-s⁻¹ * w)).congr fun n ↦ ?_
  rw [hq_sq, ← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, pow_succ]
  field_simp [hs0]; ring

private lemma multipliable_one_sub_odd_sq {q s : ℂ} (hq : ‖q‖ < 1) (hq_sq : q = s ^ 2)
    (hs0 : s ≠ 0) (w : ℂ) : Multipliable fun n : ℕ ↦ 1 - s ^ (2 * n + 1) * w := by
  simpa [sub_eq_add_neg, mul_neg] using multipliable_one_add_odd_sq hq hq_sq hs0 (-w)

private lemma jacobiTheta00_eq_tprod_split {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z))) *
        (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹)) := by
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ
  have hs0 : cexp (π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hm0 := multipliable_one_sub_pow_one hq_norm
  have hm1 := multipliable_one_add_odd_sq hq_norm hq hs0 (cexp (2 * π * I * z))
  have hm2 := multipliable_one_add_odd_sq hq_norm hq hs0 (cexp (2 * π * I * z))⁻¹
  rw [jacobiTheta00_eq_tprod hτ, (hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1]

private lemma jacobiTheta01_eq_tprod_split {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 τ z =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1) * cexp (2 * π * I * z))) *
        (∏' n : ℕ, (1 - cexp (π * I * τ) ^ (2 * n + 1) * (cexp (2 * π * I * z))⁻¹)) := by
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ
  have hs0 : cexp (π * I * τ) ≠ 0 := Complex.exp_ne_zero _
  have hm0 := multipliable_one_sub_pow_one hq_norm
  have hm1 := multipliable_one_sub_odd_sq hq_norm hq hs0 (cexp (2 * π * I * z))
  have hm2 := multipliable_one_sub_odd_sq hq_norm hq hs0 (cexp (2 * π * I * z))⁻¹
  rw [jacobiTheta01_eq_tprod hτ, (hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1]

private lemma jacobiTheta10_eq_tprod_split {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z =
      cexp (π * I * τ / 4 - π * I * z) * (1 + cexp (2 * π * I * z)) *
        (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1) * cexp (2 * π * I * z))) *
        (∏' n : ℕ, (1 + cexp (2 * π * I * τ) ^ (n + 1) * (cexp (2 * π * I * z))⁻¹)) := by
  have hq_norm : ‖cexp (2 * π * I * τ)‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hm0 := multipliable_one_sub_pow_one hq_norm
  have hm1 := multipliable_one_add_pow_mul hq_norm (cexp (2 * π * I * z))
  have hm2 := multipliable_one_add_pow_mul hq_norm (cexp (2 * π * I * z))⁻¹
  rw [jacobiTheta10_eq_tprod hτ, (hm0.mul hm1).tprod_mul hm2, hm0.tprod_mul hm1]
  ring

private lemma tprod_one_sub_sq_eq_eta_ratio (τ : ℂ) :
    (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2 /
        (∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1))) =
      η τ ^ 2 / η (2 * τ) := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    mul_pow, ← Complex.exp_nat_mul]
  have hexp :
      cexp (((2 : ℕ) : ℂ) * (2 * π * I * τ / 24)) = cexp (2 * π * I * (2 * τ) / 24) := by
    congr 1; push_cast; ring
  rw [hexp, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-! ### 1. Duplication and 2-Isogeny Identities -/

/-- 2-isogeny product identity:
$\vartheta_{00}(\tau, z)\,\vartheta_{01}(\tau, z) =
\frac{\eta(\tau)^2}{\eta(2\tau)} \vartheta_{01}(2\tau, 2z)$. -/
theorem jacobiTheta00_mul_jacobiTheta01 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 τ z * jacobiTheta01 τ z =
      (η τ ^ 2 / η (2 * τ)) * jacobiTheta01 (2 * τ) (2 * z) := by
  have h2τ : 0 < (2 * τ).im := im_ofReal_mul_pos two_pos hτ
  set s : ℂ := cexp (π * I * τ)
  set q : ℂ := cexp (2 * π * I * τ)
  set w : ℂ := cexp (2 * π * I * z)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hq : q = s ^ 2 := TauCeti.UpperHalfPlane.exp_two_pi_I_eq_exp_pi_I_sq τ
  have hq_norm : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq2_norm : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq_norm two_ne_zero
  have hpair (u : ℂ) :
      (∏' n : ℕ, (1 + s ^ (2 * n + 1) * u)) * (∏' n : ℕ, (1 - s ^ (2 * n + 1) * u)) =
        ∏' n : ℕ, (1 - q ^ (2 * n + 1) * u ^ 2) := by
    rw [← (multipliable_one_add_odd_sq hq_norm hq hs0 u).tprod_mul
      (multipliable_one_sub_odd_sq hq_norm hq hs0 u)]
    refine tprod_congr fun n ↦ ?_
    rw [show q ^ (2 * n + 1) = s ^ (2 * (2 * n + 1)) by rw [hq]; ring]; ring
  have h2q : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2s : cexp (π * I * (2 * τ)) = q := by congr 1; ring
  have h2w : cexp (2 * π * I * (2 * z)) = w ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hp2_ne : ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero hq2_norm
  set A : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  set B : ℂ := ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))
  set C : ℂ := ∏' n : ℕ, (1 - q ^ (2 * n + 1) * w ^ 2)
  set D : ℂ := ∏' n : ℕ, (1 - q ^ (2 * n + 1) * (w ^ 2)⁻¹)
  rw [jacobiTheta00_eq_tprod_split hτ, jacobiTheta01_eq_tprod_split hτ,
    jacobiTheta01_eq_tprod_split h2τ]
  have hrhs :
      (∏' n : ℕ, (1 - cexp (2 * π * I * (2 * τ)) ^ (n + 1))) *
          (∏' n : ℕ, (1 - cexp (π * I * (2 * τ)) ^ (2 * n + 1) * cexp (2 * π * I * (2 * z)))) *
          (∏' n : ℕ,
            (1 - cexp (π * I * (2 * τ)) ^ (2 * n + 1) * (cexp (2 * π * I * (2 * z)))⁻¹)) =
        B * C * D := by
    simp_rw [h2q, h2s, h2w]; rfl
  rw [hrhs, ← tprod_one_sub_sq_eq_eta_ratio τ, h2q]
  calc
    (A * (∏' n : ℕ, (1 + s ^ (2 * n + 1) * w)) * (∏' n : ℕ, (1 + s ^ (2 * n + 1) * w⁻¹))) *
        (A * (∏' n : ℕ, (1 - s ^ (2 * n + 1) * w)) * (∏' n : ℕ, (1 - s ^ (2 * n + 1) * w⁻¹)))
      = A ^ 2 * ((∏' n : ℕ, (1 + s ^ (2 * n + 1) * w)) * (∏' n : ℕ, (1 - s ^ (2 * n + 1) * w))) *
          ((∏' n : ℕ, (1 + s ^ (2 * n + 1) * w⁻¹)) * (∏' n : ℕ, (1 - s ^ (2 * n + 1) * w⁻¹))) := by
          ring
    _ = A ^ 2 * C * D := by rw [hpair w, hpair w⁻¹, inv_pow]
    _ = (A ^ 2 / B) * (B * C * D) := by field_simp [hp2_ne]

/-- 2-isogeny product identity:
$\vartheta_{10}(\tau, z)\,\vartheta_{11}(\tau, z) =
\frac{\eta(\tau)^2}{\eta(2\tau)} \vartheta_{11}(2\tau, 2z)$. -/
theorem jacobiTheta10_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 τ z * jacobiTheta11 τ z =
      (η τ ^ 2 / η (2 * τ)) * jacobiTheta11 (2 * τ) (2 * z) := by
  have h := jacobiTheta00_mul_jacobiTheta01 hτ (z + τ / 2)
  rw [jacobiTheta00_add_half_tau, jacobiTheta01_add_half_tau,
    show 2 * (z + τ / 2) = 2 * z + (2 * τ) / 2 by ring, jacobiTheta01_add_half_tau] at h
  have hne : -I * cexp (-π * I * τ / 4 - π * I * z) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (pow_ne_zero 2 (Complex.exp_ne_zero _))
  have hexp :
      cexp (-π * I * (2 * τ) / 4 - π * I * (2 * z)) =
        cexp (-π * I * τ / 4 - π * I * z) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp] at h
  exact mul_left_cancel₀ hne (by linear_combination h)

private lemma tprod_even_mul_odd_one_add_pow {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (w : ℂ) :
    (∏' n : ℕ, (1 + q ^ (2 * n + 1) * w)) * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1) * w)) =
      ∏' n : ℕ, (1 + q ^ (n + 1) * w) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hm_odd : Multipliable fun k : ℕ ↦ 1 + q ^ (2 * k) * (q * w) :=
    (multipliable_one_add_odd_sq hq2 rfl hq0 w).congr fun k ↦ by
      rw [pow_add, pow_one]; ring
  have hm_even : Multipliable fun k : ℕ ↦ 1 + q ^ (2 * k + 1) * (q * w) :=
    (multipliable_one_add_pow_mul hq2 w).congr fun k ↦ by
      rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]; ring
  have he := tprod_even_mul_odd (f := fun n : ℕ ↦ 1 + q ^ n * (q * w)) hm_odd hm_even
  have hodd_eq :
      (∏' n : ℕ, (1 + q ^ (2 * n + 1) * w)) = ∏' k : ℕ, (1 + q ^ (2 * k) * (q * w)) :=
    tprod_congr fun k ↦ by rw [pow_add, pow_one]; ring
  have heven_eq :
      (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1) * w)) = ∏' k : ℕ, (1 + q ^ (2 * k + 1) * (q * w)) :=
    tprod_congr fun k ↦ by
      rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]; ring
  have hrhs_eq : (∏' n : ℕ, (1 + q ^ n * (q * w))) = ∏' n : ℕ, (1 + q ^ (n + 1) * w) :=
    tprod_congr fun n ↦ by rw [pow_succ]; ring
  rw [hodd_eq, heven_eq, he, hrhs_eq]

/-- Dual 2-isogeny product identity:
$\vartheta_{00}(2\tau, z)\,\vartheta_{10}(2\tau, z) =
\frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta00_two_mul_jacobiTheta10_two {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (2 * τ) z * jacobiTheta10 (2 * τ) z =
      (η (2 * τ) ^ 2 / η τ) * jacobiTheta10 τ z := by
  have h2τ : 0 < (2 * τ).im := im_ofReal_mul_pos two_pos hτ
  set q : ℂ := cexp (2 * π * I * τ)
  set w : ℂ := cexp (2 * π * I * z)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq_norm : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have h2q : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2s : cexp (π * I * (2 * τ)) = q := by congr 1; ring
  have heta_ratio :
      cexp (π * I * (2 * τ) / 4 - π * I * z) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 =
        (η (2 * τ) ^ 2 / η τ) *
          (cexp (π * I * τ / 4 - π * I * z) * ∏' n : ℕ, (1 - q ^ (n + 1))) := by
    have hp1 : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := TauCeti.tprod_one_sub_pow_ne_zero hq_norm
    have hexp2 :
        cexp (2 * π * I * (2 * τ) / 24) ^ 2 =
          cexp (((2 : ℕ) : ℂ) * (2 * π * I * (2 * τ) / 24)) :=
      (Complex.exp_nat_mul _ 2).symm
    have hexp :
        cexp (π * I * (2 * τ) / 4 - π * I * z) * cexp (2 * π * I * τ / 24) =
          cexp (((2 : ℕ) : ℂ) * (2 * π * I * (2 * τ) / 24)) *
            cexp (π * I * τ / 4 - π * I * z) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
      h2q, mul_pow, hexp2]
    set P₁ := ∏' n : ℕ, (1 - q ^ (n + 1))
    set P₂ := ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))
    have hP1 : P₁ ≠ 0 := hp1
    have hdiv :
        (cexp (((2 : ℕ) : ℂ) * (2 * π * I * (2 * τ) / 24)) * P₂ ^ 2 /
            (cexp (2 * π * I * τ / 24) * P₁)) *
            (cexp (π * I * τ / 4 - π * I * z) * P₁) =
          cexp (((2 : ℕ) : ℂ) * (2 * π * I * (2 * τ) / 24)) * P₂ ^ 2 *
            cexp (π * I * τ / 4 - π * I * z) / cexp (2 * π * I * τ / 24) := by
      field_simp [hP1]
    rw [hdiv, eq_div_iff (Complex.exp_ne_zero _)]
    calc
      cexp (π * I * (2 * τ) / 4 - π * I * z) * P₂ ^ 2 * cexp (2 * π * I * τ / 24)
        = (cexp (π * I * (2 * τ) / 4 - π * I * z) * cexp (2 * π * I * τ / 24)) * P₂ ^ 2 := by
          ring
      _ = _ := by rw [hexp]; ring
  rw [jacobiTheta00_eq_tprod_split h2τ, jacobiTheta10_eq_tprod_split h2τ,
    jacobiTheta10_eq_tprod_split hτ]
  simp_rw [h2q, h2s]
  calc
    ((∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) * (∏' n : ℕ, (1 + q ^ (2 * n + 1) * w)) *
          (∏' n : ℕ, (1 + q ^ (2 * n + 1) * w⁻¹))) *
        (cexp (π * I * (2 * τ) / 4 - π * I * z) * (1 + w) *
          (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) *
          (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1) * w)) *
          (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1) * w⁻¹)))
      = (cexp (π * I * (2 * τ) / 4 - π * I * z) * (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2) *
          (1 + w) *
          ((∏' n : ℕ, (1 + q ^ (2 * n + 1) * w)) * (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1) * w))) *
          ((∏' n : ℕ, (1 + q ^ (2 * n + 1) * w⁻¹)) *
            (∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1) * w⁻¹))) := by ring
    _ = _ := by
        rw [heta_ratio, tprod_even_mul_odd_one_add_pow hq_norm hq0 w,
          tprod_even_mul_odd_one_add_pow hq_norm hq0 w⁻¹]
        ring

/-- Dual 2-isogeny product identity:
$\vartheta_{01}(2\tau, z)\,\vartheta_{11}(2\tau, z) =
\frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta01_two_mul_jacobiTheta11_two {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (2 * τ) z * jacobiTheta11 (2 * τ) z =
      (η (2 * τ) ^ 2 / η τ) * jacobiTheta11 τ z := by
  simpa only [jacobiTheta00_add_half, jacobiTheta10_add_half] using
    jacobiTheta00_two_mul_jacobiTheta10_two hτ (z + 1 / 2)

/-- Quartic duplication identity:
$\eta(\tau)^3\,\vartheta_{11}(\tau, 2z) =
\vartheta_{00}(\tau, z)\,\vartheta_{01}(\tau, z)\,\vartheta_{10}(\tau, z)\,\vartheta_{11}(\tau, z)$.
-/
theorem eta_cube_mul_jacobiTheta11_two_mul {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    η τ ^ 3 * jacobiTheta11 τ (2 * z) =
      jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z := by
  have h2τ : 0 < (2 * τ).im := im_ofReal_mul_pos two_pos hτ
  have heta1 : η τ ≠ 0 := ModularForm.eta_ne_zero hτ
  have heta2 : η (2 * τ) ≠ 0 := ModularForm.eta_ne_zero h2τ
  calc
    η τ ^ 3 * jacobiTheta11 τ (2 * z)
      = (η τ ^ 2 / η (2 * τ)) ^ 2 * ((η (2 * τ) ^ 2 / η τ) * jacobiTheta11 τ (2 * z)) := by
        field_simp [heta1, heta2]
    _ = (η τ ^ 2 / η (2 * τ)) ^ 2 *
          (jacobiTheta01 (2 * τ) (2 * z) * jacobiTheta11 (2 * τ) (2 * z)) := by
        rw [jacobiTheta01_two_mul_jacobiTheta11_two hτ (2 * z)]
    _ = ((η τ ^ 2 / η (2 * τ)) * jacobiTheta01 (2 * τ) (2 * z)) *
          ((η τ ^ 2 / η (2 * τ)) * jacobiTheta11 (2 * τ) (2 * z)) := by ring
    _ = jacobiTheta00 τ z * jacobiTheta01 τ z * jacobiTheta10 τ z * jacobiTheta11 τ z := by
        rw [← jacobiTheta00_mul_jacobiTheta01 hτ, ← jacobiTheta10_mul_jacobiTheta11 hτ]; ring

/-- Wakimoto half-tau shifted 2-isogeny identity:
$\vartheta_{00}(2\tau, z + \tau/2)\,\vartheta_{10}(2\tau, z + \tau/2) =
e^{-\pi i \tau / 4 - \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_two_add_half_mul_jacobiTheta10 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (2 * τ) (z + τ / 2) * jacobiTheta10 (2 * τ) (z + τ / 2) =
      cexp (-π * I * τ / 4 - π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_two_mul_jacobiTheta10_two hτ (z + τ / 2), jacobiTheta10_add_half_tau]; ring

/-- Wakimoto half-tau shifted 2-isogeny identity:
$\vartheta_{01}(2\tau, z + \tau/2)\,\vartheta_{11}(2\tau, z + \tau/2) =
-i e^{-\pi i \tau / 4 - \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_two_add_half_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (2 * τ) (z + τ / 2) * jacobiTheta11 (2 * τ) (z + τ / 2) =
      -I * cexp (-π * I * τ / 4 - π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta01 τ z := by
  rw [jacobiTheta01_two_mul_jacobiTheta11_two hτ (z + τ / 2), jacobiTheta11_add_half_tau]; ring

/-- Wakimoto negative half-tau shifted 2-isogeny identity:
$\vartheta_{00}(2\tau, z - \tau/2)\,\vartheta_{10}(2\tau, z - \tau/2) =
e^{-\pi i \tau / 4 + \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_two_sub_half_mul_jacobiTheta10 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (2 * τ) (z - τ / 2) * jacobiTheta10 (2 * τ) (z - τ / 2) =
      cexp (-π * I * τ / 4 + π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_two_mul_jacobiTheta10_two hτ (z - τ / 2), jacobiTheta10_sub_half_tau]; ring

/-- Wakimoto negative half-tau shifted 2-isogeny identity:
$\vartheta_{01}(2\tau, z - \tau/2)\,\vartheta_{11}(2\tau, z - \tau/2) =
i e^{-\pi i \tau / 4 + \pi i z} \frac{\eta(2\tau)^2}{\eta(\tau)} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta01_two_sub_half_mul_jacobiTheta11 {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (2 * τ) (z - τ / 2) * jacobiTheta11 (2 * τ) (z - τ / 2) =
      I * cexp (-π * I * τ / 4 + π * I * z) * (η (2 * τ) ^ 2 / η τ) * jacobiTheta01 τ z := by
  rw [jacobiTheta01_two_mul_jacobiTheta11_two hτ (z - τ / 2), jacobiTheta11_sub_half_tau]; ring

/-! ### 2. Modular `T` and `S` Transformations -/

private lemma jacobiTheta₂_add_one_right (z τ : ℂ) :
    jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · have hτ1 : (τ + 1).im ≤ 0 := by simpa using hτ
    rw [jacobiTheta₂_undef z hτ1, jacobiTheta₂_undef (z + 1 / 2) hτ]
  · have hτ1 : 0 < (τ + 1).im := by simpa using hτ
    rw [← (hasSum_jacobiTheta₂_term z hτ1).tsum_eq,
      ← (hasSum_jacobiTheta₂_term (z + 1 / 2) hτ).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
    have hm' : (n : ℂ) * ((n : ℂ) - 1) = (m : ℂ) + (m : ℂ) := by exact_mod_cast hm
    have hexp :
        2 * π * I * n * z + π * I * n ^ 2 * (τ + 1) =
          (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + m * (2 * π * I) := by
      linear_combination π * I * hm'
    rw [jacobiTheta₂_term, jacobiTheta₂_term, hexp, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Modular $T$-transformation: $\vartheta_{00}(\tau + 1, z) = \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta00_add_one (τ z : ℂ) : jacobiTheta00 (τ + 1) z = jacobiTheta01 τ z := by
  rw [jacobiTheta00_def, jacobiTheta01_def, jacobiTheta₂_add_one_right]

/-- Modular $T$-transformation: $\vartheta_{01}(\tau + 1, z) = \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta01_add_one (τ z : ℂ) : jacobiTheta01 (τ + 1) z = jacobiTheta00 τ z := by
  rw [jacobiTheta01_def, jacobiTheta00_def, jacobiTheta₂_add_one_right,
    show z + 1 / 2 + 1 / 2 = z + 1 by ring, jacobiTheta₂_add_left]

/-- Modular $T$-transformation:
$\vartheta_{10}(\tau + 1, z) = e^{\pi i / 4} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta10_add_one (τ z : ℂ) :
    jacobiTheta10 (τ + 1) z = cexp (π * I / 4) * jacobiTheta10 τ z := by
  rw [jacobiTheta10_def, jacobiTheta10_def, jacobiTheta₂_add_one_right,
    show z + (τ + 1) / 2 + 1 / 2 = (z + τ / 2) + 1 by ring, jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 + π * I * z = π * I / 4 + (π * I * τ / 4 + π * I * z) by ring,
    Complex.exp_add, mul_assoc]

/-- Modular $T$-transformation:
$\vartheta_{11}(\tau + 1, z) = e^{\pi i / 4} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_add_one (τ z : ℂ) :
    jacobiTheta11 (τ + 1) z = cexp (π * I / 4) * jacobiTheta11 τ z := by
  rw [jacobiTheta11_def, jacobiTheta11_def, jacobiTheta₂_add_one_right,
    show z + (τ + 1) / 2 + 1 / 2 + 1 / 2 = (z + τ / 2 + 1 / 2) + 1 by ring,
    jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 + π * I * (z + 1 / 2) =
      π * I / 4 + (π * I * τ / 4 + π * I * (z + 1 / 2)) by ring,
    Complex.exp_add, mul_assoc]

private lemma jacobiTheta₂_div_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    jacobiTheta₂ (w / τ) (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) *
      jacobiTheta₂ w τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hsqrt0 : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0)
  have hfe := jacobiTheta₂_functional_equation w τ
  have hinv : cexp (-π * I * w ^ 2 / τ) * cexp (π * I * w ^ 2 / τ) = 1 := by
    rw [← Complex.exp_add, show -π * I * w ^ 2 / τ + π * I * w ^ 2 / τ = 0 by ring,
      Complex.exp_zero]
  symm
  rw [hfe]
  calc
    (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / τ) *
        (1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (-π * I * w ^ 2 / τ) * jacobiTheta₂ (w / τ) (-1 / τ))
      = ((-I * τ) ^ (1 / 2 : ℂ) / (-I * τ) ^ (1 / 2 : ℂ)) *
          (cexp (-π * I * w ^ 2 / τ) * cexp (π * I * w ^ 2 / τ)) *
          jacobiTheta₂ (w / τ) (-1 / τ) := by ring
    _ = jacobiTheta₂ (w / τ) (-1 / τ) := by rw [div_self hsqrt0, hinv, one_mul, one_mul]

/-- Modular $S$-transformation:
$\vartheta_{00}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{00}(\tau, z)$. -/
theorem jacobiTheta00_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta00 τ z := by
  rw [jacobiTheta00_def, jacobiTheta00_def, jacobiTheta₂_div_neg_one_div hτ]

/-- Modular $S$-transformation:
$\vartheta_{01}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{10}(\tau, z)$. -/
theorem jacobiTheta01_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta10 τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [jacobiTheta01_def, jacobiTheta10_def,
    show z / τ + 1 / 2 = (z + τ / 2) / τ by field_simp [hτ0], jacobiTheta₂_div_neg_one_div hτ]
  have hexp :
      cexp (π * I * (z + τ / 2) ^ 2 / τ) =
        cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * z) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
  rw [hexp]; ring

/-- Modular $S$-transformation:
$\vartheta_{10}(-1/\tau, z/\tau) = (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{01}(\tau, z)$. -/
theorem jacobiTheta10_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta01 τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hper : jacobiTheta₂ (z - 1 / 2) τ = jacobiTheta₂ (z + 1 / 2) τ := by
    rw [show z - 1 / 2 = (z + 1 / 2) - 1 by ring, ← jacobiTheta₂_add_left ((z + 1 / 2) - 1) τ,
      sub_add_cancel]
  have hexp :
      cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ)) * cexp (π * I * (z - 1 / 2) ^ 2 / τ) =
        cexp (π * I * z ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
  rw [jacobiTheta10_def, jacobiTheta01_def,
    show z / τ + -1 / τ / 2 = (z - 1 / 2) / τ by field_simp [hτ0]; ring,
    jacobiTheta₂_div_neg_one_div hτ, hper]
  calc
    _ = (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ)) * cexp (π * I * (z - 1 / 2) ^ 2 / τ)) *
          jacobiTheta₂ (z + 1 / 2) τ := by ring
    _ = _ := by rw [hexp]

/-- Modular $S$-transformation:
$\vartheta_{11}(-1/\tau, z/\tau) =
-i (-i\tau)^{1/2} e^{\pi i z^2 / \tau} \vartheta_{11}(\tau, z)$. -/
theorem jacobiTheta11_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 (-1 / τ) (z / τ) =
      -I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta11 τ z := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hper : jacobiTheta₂ (z + τ / 2 - 1 / 2) τ = jacobiTheta₂ (z + τ / 2 + 1 / 2) τ := by
    rw [show z + τ / 2 - 1 / 2 = (z + τ / 2 + 1 / 2) - 1 by ring,
      ← jacobiTheta₂_add_left ((z + τ / 2 + 1 / 2) - 1) τ, sub_add_cancel]
  have hexp :
      cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) *
          cexp (π * I * (z + τ / 2 - 1 / 2) ^ 2 / τ) =
        -I * cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 4 + π * I * (z + 1 / 2)) := by
    rw [← Complex.exp_add, ← cexp_neg_pi_mul_I_div_two, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; field_simp [hτ0]; ring
  rw [jacobiTheta11_def, jacobiTheta11_def,
    show z / τ + -1 / τ / 2 + 1 / 2 = (z + τ / 2 - 1 / 2) / τ by field_simp [hτ0]; ring,
    jacobiTheta₂_div_neg_one_div hτ, hper]
  calc
    _ = (-I * τ) ^ (1 / 2 : ℂ) *
          (cexp (π * I * (-1 / τ) / 4 + π * I * (z / τ + 1 / 2)) *
            cexp (π * I * (z + τ / 2 - 1 / 2) ^ 2 / τ)) *
          jacobiTheta₂ (z + τ / 2 + 1 / 2) τ := by ring
    _ = _ := by rw [hexp]; ring

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]; exact Complex.cpow_ofNat_inv_pow w 2

private lemma sq_neg_one_div_factor (τ z a : ℂ) :
    ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * a) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * a ^ 2 := by
  rw [mul_pow, mul_pow, cpow_half_sq, ← Complex.exp_nat_mul]
  congr 2; congr 1; push_cast; ring

/-- Squared branch-free modular $S$-transformation for $\vartheta_{00}$. -/
theorem jacobiTheta00_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta00 (-1 / τ) (z / τ) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta00 τ z ^ 2 := by
  rw [jacobiTheta00_neg_one_div hτ, sq_neg_one_div_factor]

/-- Squared branch-free modular $S$-transformation for $\vartheta_{01}$. -/
theorem jacobiTheta01_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta01 (-1 / τ) (z / τ) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta10 τ z ^ 2 := by
  rw [jacobiTheta01_neg_one_div hτ, sq_neg_one_div_factor]

/-- Squared branch-free modular $S$-transformation for $\vartheta_{10}$. -/
theorem jacobiTheta10_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta10 (-1 / τ) (z / τ) ^ 2 =
      -I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta01 τ z ^ 2 := by
  rw [jacobiTheta10_neg_one_div hτ, sq_neg_one_div_factor]

/-- Squared branch-free modular $S$-transformation for $\vartheta_{11}$. -/
theorem jacobiTheta11_sq_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta11 (-1 / τ) (z / τ) ^ 2 =
      I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta11 τ z ^ 2 := by
  rw [jacobiTheta11_neg_one_div hτ]
  calc
    (-I * (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta11 τ z) ^ 2
      = (-I) ^ 2 * ((-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) * jacobiTheta11 τ z) ^ 2 := by
        ring
    _ = (-I) ^ 2 * (-I * τ * cexp (2 * π * I * z ^ 2 / τ) * jacobiTheta11 τ z ^ 2) := by
        rw [sq_neg_one_div_factor]
    _ = _ := by rw [neg_sq, I_sq]; ring

/-- Branch-free weight-$2$ modular $S$-transformation of $\eta(\tau)^3\,\vartheta_{11}(\tau, z)$
(note $-i (-i\tau)^2 = i \tau^2$). -/
theorem eta_cube_mul_jacobiTheta11_neg_one_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    η (-1 / τ) ^ 3 * jacobiTheta11 (-1 / τ) (z / τ) =
      I * τ ^ 2 * cexp (π * I * z ^ 2 / τ) * (η τ ^ 3 * jacobiTheta11 τ z) := by
  have hτ' : 0 < (-1 / τ).im := by
    simpa [neg_div, inv_neg] using UpperHalfPlane.im_inv_neg_coe_pos ⟨τ, hτ⟩
  rw [jacobiTheta11_eq_exp_mul_eta_mul_qTheta hτ', jacobiTheta11_eq_exp_mul_eta_mul_qTheta hτ,
    TauCeti.qTheta_exp_neg_one_div hτ z]
  have heta4 : η (-1 / τ) ^ 4 = (-I * τ) ^ 2 * η τ ^ 4 := by
    calc
      η (-1 / τ) ^ 4 = (η (-1 / τ) ^ 2) ^ 2 := by ring
      _ = (-I * τ * η τ ^ 2) ^ 2 := by rw [TauCeti.ModularForm.eta_neg_one_div_sq hτ]
      _ = (-I * τ) ^ 2 * η τ ^ 4 := by ring
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hexp :
      cexp (π * I * (-1 / τ) / 6 - π * I * (z / τ)) *
          cexp (π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z)) =
        cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 6 - π * I * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp [hτ0]; ring
  have hI : (-I) * (-I) * (-I * τ) ^ 2 = (I * τ ^ 2) * (-I) := by
    calc
      (-I) * (-I) * (-I * τ) ^ 2 = (I ^ 2) ^ 2 * τ ^ 2 := by ring
      _ = τ ^ 2 := by rw [I_sq]; ring
      _ = -(I ^ 2) * τ ^ 2 := by rw [I_sq]; ring
      _ = (I * τ ^ 2) * (-I) := by ring
  calc
    _ = ((-I) * (-I) * η (-1 / τ) ^ 4) *
          (cexp (π * I * (-1 / τ) / 6 - π * I * (z / τ)) *
            cexp (π * I * ((z ^ 2 + z + 1 / 6) / τ + τ / 6 - z))) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by ring
    _ = ((-I) * (-I) * (-I * τ) ^ 2) *
          (cexp (π * I * z ^ 2 / τ) * cexp (π * I * τ / 6 - π * I * z)) * η τ ^ 4 *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
        rw [heta4, hexp]; ring
    _ = _ := by rw [hI]; ring

end ModularForm

end
