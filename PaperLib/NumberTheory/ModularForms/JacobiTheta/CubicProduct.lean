/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta

/-!
# Liu's Cubic Product Identity for the Trigonometric Odd Jacobi Theta Function

This module develops the exact evaluation and nonvanishing of `jacobiTheta₁` at $2\pi / 3$,
together with Liu's (2005) cubic product identity for
$\theta_1(\pi/3 - z \mid \tau)\,\theta_1(\pi/3 + z \mid \tau)$.

## Main results

- `jacobiTheta₁_two_pi_div_three`: exact evaluation
  $\theta_1(2\pi / 3 \mid \tau) = \sqrt{3}\,e^{\pi i \tau / 4} (q^3; q^3)_\infty$.
- `jacobiTheta₁_two_pi_div_three_ne_zero`: nonvanishing
  $\theta_1(2\pi / 3 \mid \tau) \neq 0$ for $\mathrm{Im}\,\tau > 0$.
- `jacobiTheta₁_pi_div_three_sub_mul_add`: Liu's (2005) cubic product identity
  $\theta_1(\pi / 3 - z \mid \tau)\,\theta_1(\pi / 3 + z \mid \tau) =
  \frac{(q; q)_\infty^3}{(q^3; q^3)_\infty}\,\frac{\theta_1(3z \mid 3\tau)}{\theta_1(z \mid \tau)}$.

## References

- H. H. Chan, Z.-G. Liu, and S. T. Ng, *Circular summation of theta functions in Ramanujan's Lost
  Notebook*, J. Math. Anal. Appl. **316** (2006), 628–637, doi:10.1016/j.jmaa.2005.05.015.
- E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, Cambridge University Press, 1996,
  doi:10.1017/9781009004091.

## Tags

Jacobi theta function, cubic product identity, q-Pochhammer, elliptic functions
-/

public section

noncomputable section

open Complex Filter Topology
open scoped Real UpperHalfPlane

/-! ### Liu's (2005) Cubic Product Identity -/

private lemma norm_exp_two_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma sin_pi_div_three_eq :
    Complex.sin (π / 3) = Real.sqrt 3 / 2 := by
  rw [show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
    Real.sin_pi_div_three]
  push_cast; ring

private lemma cos_pi_div_three_eq :
    Complex.cos (π / 3) = 1 / 2 := by
  rw [show (π / 3 : ℂ) = ((π / 3 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cos,
    Real.cos_pi_div_three]
  push_cast; ring

private lemma sin_two_pi_div_three_eq :
    Complex.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
  rw [show (2 * π / 3 : ℂ) = π - π / 3 by ring, Complex.sin_pi_sub, sin_pi_div_three_eq]

private lemma cos_two_pi_div_three_eq :
    Complex.cos (2 * π / 3) = -1 / 2 := by
  rw [show (2 * π / 3 : ℂ) = π - π / 3 by ring, Complex.cos_pi_sub, cos_pi_div_three_eq]
  ring

private lemma exp_two_pi_I_div_three_sq_add_add_one :
    cexp (2 * π * I / 3) ^ 2 + cexp (2 * π * I / 3) + 1 = 0 := by
  have h3 : cexp (2 * π * I / 3) ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul, show (3 : ℕ) * (2 * π * I / 3) = 2 * π * I by ring,
      Complex.exp_two_pi_mul_I]
  have hne : cexp (2 * π * I / 3) - 1 ≠ 0 := by
    intro h0
    have h1 := sub_eq_zero.mp h0
    have him : cexp (2 * π * I / 3) = -1 / 2 + Real.sqrt 3 / 2 * I := by
      rw [show (2 * π * I / 3 : ℂ) = (2 * π / 3 : ℂ) * I by ring, Complex.exp_mul_I,
        cos_two_pi_div_three_eq, sin_two_pi_div_three_eq]
    rw [him] at h1
    have hre := congrArg Complex.re h1
    simp only [add_re, div_re, neg_re, one_re, ofReal_re, mul_re, I_re, mul_zero, I_im,
      ofReal_im] at hre
    norm_num at hre
  have hfac : (cexp (2 * π * I / 3) - 1) *
      (cexp (2 * π * I / 3) ^ 2 + cexp (2 * π * I / 3) + 1) = 0 := by
    linear_combination h3
  exact (mul_eq_zero.mp hfac).resolve_left hne

private lemma qPochhammer_mul_cubic_omega {a q ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (m : ℕ) :
    TauCeti.qPochhammer a q m * TauCeti.qPochhammer (a * ω) q m *
        TauCeti.qPochhammer (a * ω⁻¹) q m =
      TauCeti.qPochhammer (a ^ 3) (q ^ 3) m := by
  have hinv : ω⁻¹ = -1 - ω := inv_eq_of_mul_eq_one_right (by linear_combination -hω)
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, TauCeti.qPochhammer_def,
    TauCeti.qPochhammer_def, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [hinv, show (a ^ 3) * (q ^ 3) ^ k = (a * q ^ k) ^ 3 by ring]
  linear_combination -(a * q ^ k) ^ 2 * (1 - a * q ^ k) * hω

private lemma qPochhammerInf_mul_cubic_omega {a q ω : ℂ} (hq : ‖q‖ < 1)
    (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (a * ω) q *
        TauCeti.qPochhammerInf (a * ω⁻¹) q =
      TauCeti.qPochhammerInf (a ^ 3) (q ^ 3) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hlim1 :=
    ((TauCeti.tendsto_qPochhammer hq a).mul (TauCeti.tendsto_qPochhammer hq (a * ω))).mul
      (TauCeti.tendsto_qPochhammer hq (a * ω⁻¹))
  have hlim2 := TauCeti.tendsto_qPochhammer hq3 (a ^ 3)
  exact tendsto_nhds_unique hlim1
    (hlim2.congr fun m ↦ (qPochhammer_mul_cubic_omega hω m).symm)

private lemma qPochhammerInf_mul_cubic_omega_mul_factor {c q ω : ℂ} (hq : ‖q‖ < 1)
    (hω : ω ^ 2 + ω + 1 = 0) :
    TauCeti.qPochhammerInf (q * c) q * TauCeti.qPochhammerInf (q * (ω * c)) q *
        TauCeti.qPochhammerInf (q * (ω⁻¹ * c)) q =
      TauCeti.qPochhammerInf (q ^ 3 * c ^ 3) (q ^ 3) := by
  have h1 : q * (ω * c) = q * c * ω := by ring
  have h2 : q * (ω⁻¹ * c) = q * c * ω⁻¹ := by ring
  have h3 : (q * c) ^ 3 = q ^ 3 * c ^ 3 := by ring
  rw [h1, h2, ← h3]
  exact qPochhammerInf_mul_cubic_omega hq hω

/-- Exact evaluation of $\theta_1(z \mid \tau)$ at $z = 2\pi / 3$ for $\mathrm{Im}\,\tau > 0$:
$\theta_1(2\pi / 3 \mid \tau) = \sqrt{3}\,e^{\pi i \tau / 4} (q^3; q^3)_\infty$ where
$q = e^{2\pi i \tau}$. -/
theorem jacobiTheta₁_two_pi_div_three {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ (2 * π / 3) τ =
      Real.sqrt 3 * cexp (2 * π * I * τ / 8) *
        TauCeti.qPochhammerInf (cexp (2 * π * I * (3 * τ))) (cexp (2 * π * I * (3 * τ))) := by
  -- Step 1: Rewrite triple-product arguments at `z = 2 * π / 3` using `ω = exp (2 * π * I / 3)`.
  set q : ℂ := cexp (2 * π * I * τ)
  set ω : ℂ := cexp (2 * π * I / 3)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  have hω : ω ^ 2 + ω + 1 = 0 := exp_two_pi_I_div_three_sq_add_add_one
  have ha : cexp (2 * I * (2 * π / 3)) = ω⁻¹ := by
    have h2 : cexp (2 * I * (2 * π / 3)) = ω ^ 2 := by
      dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
    have h2inv : ω ^ 2 = ω⁻¹ :=
      (inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h3)).symm
    rw [h2, h2inv]
  have hb : cexp (-2 * I * (2 * π / 3)) = ω := by
    rw [show -2 * I * (2 * π / 3) = -(2 * I * (2 * π / 3)) by ring, Complex.exp_neg, ha, inv_inv]
  have hq3 : cexp (2 * π * I * (3 * τ)) = q ^ 3 := by
    dsimp [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- Step 2: Collapse `(q; q)∞ * (q * ω; q)∞ * (q * ω⁻¹; q)∞ = (q^3; q^3)∞`.
  have hcube := qPochhammerInf_mul_cubic_omega (a := q) hq hω
  rw [jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ (2 * π / 3), sin_two_pi_div_three_eq,
    ha, hb, hq3]
  calc 2 * cexp (2 * π * I * τ / 8) * (Real.sqrt 3 / 2) * TauCeti.qPochhammerInf q q *
          TauCeti.qPochhammerInf (q * ω⁻¹) q * TauCeti.qPochhammerInf (q * ω) q
      = Real.sqrt 3 * cexp (2 * π * I * τ / 8) *
          (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q * ω) q *
            TauCeti.qPochhammerInf (q * ω⁻¹) q) := by ring
    _ = Real.sqrt 3 * cexp (2 * π * I * τ / 8) *
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by rw [hcube]

private lemma sin_pi_div_three_sub_mul_add (z : ℂ) :
    4 * Complex.sin (π / 3 - z) * Complex.sin (π / 3 + z) * Complex.sin z =
      Complex.sin (3 * z) := by
  have hsin : Complex.sin (π / 3 : ℂ) ^ 2 = 3 / 4 := by
    rw [sin_pi_div_three_eq, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hcos_sq : Complex.cos z ^ 2 = 1 - Complex.sin z ^ 2 := by
    linear_combination Complex.sin_sq_add_cos_sq z
  rw [Complex.sin_sub, Complex.sin_add, cos_pi_div_three_eq]
  calc 4 * (Complex.sin (π / 3) * Complex.cos z - (1 / 2) * Complex.sin z) *
          (Complex.sin (π / 3) * Complex.cos z + (1 / 2) * Complex.sin z) * Complex.sin z
      = (4 * Complex.sin (π / 3) ^ 2 * Complex.cos z ^ 2 - Complex.sin z ^ 2) * Complex.sin z := by
          ring
    _ = (4 * (3 / 4) * (1 - Complex.sin z ^ 2) - Complex.sin z ^ 2) * Complex.sin z := by
          rw [hsin, hcos_sq]
    _ = 3 * Complex.sin z - 4 * Complex.sin z ^ 3 := by ring
    _ = Complex.sin (3 * z) := (Complex.sin_three_mul z).symm

/-- **Liu's (2005) cubic product identity** for $\theta_1(z \mid \tau)$ ($\mathrm{Im}\,\tau > 0$,
$\theta_1(z \mid \tau) \neq 0$):
$\theta_1(\pi / 3 - z \mid \tau)\,\theta_1(\pi / 3 + z \mid \tau) =
  \frac{(q; q)_\infty^3}{(q^3; q^3)_\infty}\,\frac{\theta_1(3z \mid 3\tau)}{\theta_1(z \mid \tau)}$,
where $q = e^{2\pi i \tau}$. -/
theorem jacobiTheta₁_pi_div_three_sub_mul_add {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiTheta₁ z τ ≠ 0) :
    jacobiTheta₁ (π / 3 - z) τ * jacobiTheta₁ (π / 3 + z) τ =
      TauCeti.qPochhammerInf (cexp (2 * π * I * τ)) (cexp (2 * π * I * τ)) ^ 3 *
        jacobiTheta₁ (3 * z) (3 * τ) /
      (TauCeti.qPochhammerInf (cexp (2 * π * I * (3 * τ))) (cexp (2 * π * I * (3 * τ))) *
        jacobiTheta₁ z τ) := by
  -- Step 1: Express the phase shifts at `π / 3 ± z` via `ω = exp (2 * π * I / 3)` and `wp`, `wm`.
  set q : ℂ := cexp (2 * π * I * τ)
  set wp : ℂ := cexp (2 * I * z)
  set wm : ℂ := cexp (-2 * I * z)
  set ω : ℂ := cexp (2 * π * I / 3)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_mul_lt_one hτ
  have hω : ω ^ 2 + ω + 1 = 0 := exp_two_pi_I_div_three_sq_add_add_one
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have hq3 : cexp (2 * π * I * (3 * τ)) = q ^ 3 := by
    dsimp [q]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq3_lt : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3_ne : TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3_lt hq3_lt
  have hω_pos : cexp (2 * I * (π / 3)) = ω := by
    dsimp [ω]; congr 1; ring
  have hω_inv : cexp (-2 * I * (π / 3)) = ω⁻¹ := by
    rw [show -2 * I * (π / 3) = -(2 * I * (π / 3)) by ring, Complex.exp_neg, hω_pos]
  have hexp_1p : cexp (2 * I * (π / 3 - z)) = ω * wm := by
    rw [show 2 * I * (π / 3 - z) = 2 * I * (π / 3) + (-2 * I * z) by ring, Complex.exp_add,
      hω_pos]
  have hexp_1m : cexp (-2 * I * (π / 3 - z)) = ω⁻¹ * wp := by
    rw [show -2 * I * (π / 3 - z) = -2 * I * (π / 3) + 2 * I * z by ring, Complex.exp_add,
      hω_inv]
  have hexp_2p : cexp (2 * I * (π / 3 + z)) = ω * wp := by
    rw [show 2 * I * (π / 3 + z) = 2 * I * (π / 3) + 2 * I * z by ring, Complex.exp_add, hω_pos]
  have hexp_2m : cexp (-2 * I * (π / 3 + z)) = ω⁻¹ * wm := by
    rw [show -2 * I * (π / 3 + z) = -2 * I * (π / 3) + -2 * I * z by ring, Complex.exp_add,
      hω_inv]
  have hwp3 : wp ^ 3 = cexp (2 * I * (3 * z)) := by
    dsimp [wp]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hwm3 : wm ^ 3 = cexp (-2 * I * (3 * z)) := by
    dsimp [wm]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he8 : cexp (2 * π * I * (3 * τ) / 8) = cexp (2 * π * I * τ / 8) ^ 3 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  -- Step 2: Expand all four `jacobiTheta₁` factors into triple products and group the cubic
  -- `q`-Pochhammer triples in `wp` and `wm`.
  have hcube_plus := qPochhammerInf_mul_cubic_omega_mul_factor (c := wp) hq hω
  have hcube_minus := qPochhammerInf_mul_cubic_omega_mul_factor (c := wm) hq hω
  rw [hwp3] at hcube_plus
  rw [hwm3] at hcube_minus
  have hprod :
      jacobiTheta₁ (π / 3 - z) τ * jacobiTheta₁ (π / 3 + z) τ * jacobiTheta₁ z τ =
        TauCeti.qPochhammerInf q q ^ 3 * jacobiTheta₁ (3 * z) (3 * τ) /
          TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) := by
    rw [jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ (π / 3 - z),
      jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ (π / 3 + z),
      jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ z,
      jacobiTheta₁_eq_two_sin_mul_qPochhammerInf h3τ (3 * z),
      hexp_1p, hexp_1m, hexp_2p, hexp_2m, hq3, he8, ← sin_pi_div_three_sub_mul_add z]
    refine eq_div_of_mul_eq hq3_ne ?_
    calc (2 * cexp (2 * π * I * τ / 8) * Complex.sin (π / 3 - z) * TauCeti.qPochhammerInf q q *
              TauCeti.qPochhammerInf (q * (ω * wm)) q *
              TauCeti.qPochhammerInf (q * (ω⁻¹ * wp)) q) *
            (2 * cexp (2 * π * I * τ / 8) * Complex.sin (π / 3 + z) * TauCeti.qPochhammerInf q q *
              TauCeti.qPochhammerInf (q * (ω * wp)) q *
              TauCeti.qPochhammerInf (q * (ω⁻¹ * wm)) q) *
            (2 * cexp (2 * π * I * τ / 8) * Complex.sin z * TauCeti.qPochhammerInf q q *
              TauCeti.qPochhammerInf (q * wp) q *
              TauCeti.qPochhammerInf (q * wm) q) *
            TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
          = TauCeti.qPochhammerInf q q ^ 3 *
              (2 * cexp (2 * π * I * τ / 8) ^ 3 *
                (4 * Complex.sin (π / 3 - z) * Complex.sin (π / 3 + z) * Complex.sin z) *
                TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) *
                (TauCeti.qPochhammerInf (q * wp) q * TauCeti.qPochhammerInf (q * (ω * wp)) q *
                  TauCeti.qPochhammerInf (q * (ω⁻¹ * wp)) q) *
                (TauCeti.qPochhammerInf (q * wm) q * TauCeti.qPochhammerInf (q * (ω * wm)) q *
                  TauCeti.qPochhammerInf (q * (ω⁻¹ * wm)) q)) := by ring
        _ = _ := by rw [hcube_plus, hcube_minus]
  -- Step 3: Divide by the nonzero factor `jacobiTheta₁ z τ`.
  rw [hq3, ← div_div, ← hprod, mul_div_cancel_right₀ _ hz]

/-- Nonvanishing of $\theta_1(2\pi / 3 \mid \tau)$ for $\mathrm{Im}\,\tau > 0$. -/
theorem jacobiTheta₁_two_pi_div_three_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ (2 * π / 3) τ ≠ 0 := by
  rw [jacobiTheta₁_two_pi_div_three hτ]
  have h3τ : 0 < (3 * τ).im := by simp [hτ]
  have hq3 : ‖cexp (2 * π * I * (3 * τ))‖ < 1 := norm_exp_two_pi_I_mul_lt_one h3τ
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.exp_ne_zero _)) (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3)

end

