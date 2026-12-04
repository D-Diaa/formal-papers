module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.QTheta
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant

/-!
# The Jacobi Triple Product

This module evaluates the exact Euler-product constant relating Mathlib's two-variable Jacobi theta
function $\theta(z, \tau)$ (`jacobiTheta₂`) to `TauCeti.qTheta`, deduces the infinite product
expansions of `jacobiTheta₂` and `jacobiTheta`, and proves the general complex Jacobi triple product
for $|x| < 1$ and $y \neq 0$.

## Main declarations

- `Complex.jacobiTheta₂_add_right_one`, `Complex.jacobiTheta₂_eq_mul_qTheta`,
  `Complex.jacobiTheta₂_eq_tprod`, `Complex.jacobiTheta_eq_tprod`: shift relation, exact
  `TauCeti.qTheta` evaluation, and infinite product expansions of `jacobiTheta₂` and `jacobiTheta`.
- `Complex.summable_jacobi_triple_product`, `Complex.multipliable_jacobi_triple_product`,
  `Complex.jacobi_triple_product`, `Complex.jacobi_triple_product_half_one`: convergence, general
  complex Jacobi triple product, and concrete witness.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open UpperHalfPlane hiding I
open scoped Real ModularForm MatrixGroups Manifold

/-! ### Part 1: Exact Constant in `jacobiTheta₂` and Complex Jacobi Triple Product -/

/-- Shifting $\tau$ by $1$ in `jacobiTheta₂` shifts the elliptic argument $z$ by $1 / 2$:
$\theta(z, \tau + 1) = \theta(z + 1 / 2, \tau)$. -/
theorem Complex.jacobiTheta₂_add_right_one (z τ : ℂ) :
    jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  rw [jacobiTheta₂, jacobiTheta₂]
  refine tsum_congr fun n ↦ ?_
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * ((n : ℂ) - 1) = 2 * (m : ℂ) := by
    have hcast : ((n * (n - 1) : ℤ) : ℂ) = ((m + m : ℤ) : ℂ) := congrArg Int.cast hm
    push_cast at hcast; linear_combination hcast
  rw [jacobiTheta₂_term, jacobiTheta₂_term,
    show 2 * (π : ℂ) * I * n * z + π * I * n ^ 2 * (τ + 1) =
      (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + (m : ℂ) * (2 * π * I) by
      linear_combination (π * I) * hm',
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private noncomputable def thetaDenomProd (τ : ℂ) : ℂ :=
  (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
    TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ))

private lemma norm_exp_pi_I_mul_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖cexp (π * I * τ)‖ < 1 := by
  rw [Complex.norm_exp, show (π * I * τ).re = -Real.pi * τ.im by simp [mul_assoc, Complex.mul_re],
    Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hτ

private lemma norm_exp_two_pi_I_lt_one' {τ : ℂ} (hτ : 0 < τ.im) :
    ‖cexp (2 * π * I * τ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩

private lemma qTheta_neg_exp_pi_I_eq {τ : ℂ} (hτ : 0 < τ.im) :
    TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)) =
      (∏' n : ℕ, (1 + cexp (π * I * τ) ^ (2 * n + 1))) ^ 2 := by
  have hs : ‖-cexp (π * I * τ)‖ < 1 := by rw [norm_neg]; exact norm_exp_pi_I_mul_lt_one hτ
  have hsq : cexp (2 * π * I * τ) = (-cexp (π * I * τ)) ^ 2 := by
    rw [neg_sq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, TauCeti.qTheta_sq_self hs]
  congr 1
  exact tprod_congr fun n ↦ TauCeti.one_sub_neg_pow_odd (cexp (π * I * τ)) n

private lemma qTheta_exp_pi_I_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {ε : ℂ} (hε : ε ^ 2 = 1) :
    TauCeti.qTheta (cexp (2 * π * I * τ)) (ε * cexp (π * I * τ)) ≠ 0 := by
  have hε_norm : ‖ε‖ = 1 := by
    rcases sq_eq_one_iff.mp (by rw [← norm_pow, hε, norm_one] : ‖ε‖ ^ 2 = 1) with hp | hm
    · exact hp
    · linarith [norm_nonneg ε]
  have hs : ‖ε * cexp (π * I * τ)‖ < 1 := by
    rw [norm_mul, hε_norm, one_mul]; exact norm_exp_pi_I_mul_lt_one hτ
  have hsq : cexp (2 * π * I * τ) = (ε * cexp (π * I * τ)) ^ 2 := by
    rw [mul_pow, hε, one_mul, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsq, TauCeti.qTheta_sq_self hs]
  exact pow_ne_zero 2 (TauCeti.tprod_one_sub_pow_odd_ne_zero hs)

private lemma thetaDenomProd_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : thetaDenomProd τ ≠ 0 := by
  refine mul_ne_zero (TauCeti.tprod_one_sub_pow_ne_zero (norm_exp_two_pi_I_lt_one' hτ)) ?_
  simpa using qTheta_exp_pi_I_ne_zero hτ (ε := -1) (by norm_num)

private lemma jacobiTheta₂_eq_div_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z - (1 + τ) / 2) τ =
      (jacobiTheta τ / TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ))) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  obtain ⟨c, _, hprop⟩ := exists_jacobiTheta₂_eq_mul_qTheta hτ
  have heval := hprop ((1 + τ) / 2)
  have hexp : cexp (2 * π * I * ((1 + τ) / 2)) = -cexp (π * I * τ) := by
    rw [show 2 * (π : ℂ) * I * ((1 + τ) / 2) = π * I + π * I * τ by ring,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  rw [sub_self, ← jacobiTheta_eq_jacobiTheta₂, hexp] at heval
  have hqne : TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)) ≠ 0 := by
    simpa using qTheta_exp_pi_I_ne_zero hτ (ε := -1) (by norm_num)
  rw [← eq_div_of_mul_eq hqne heval.symm]
  exact hprop z

private noncomputable def thetaRatio (τ : ℍ) : ℂ := jacobiTheta τ / thetaDenomProd τ

private lemma differentiableOn_thetaDenomProd :
    DifferentiableOn ℂ thetaDenomProd {τ : ℂ | 0 < τ.im} := by
  have hopen : IsOpen {τ : ℂ | 0 < τ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hq : DifferentiableOn ℂ (fun τ : ℂ ↦ cexp (2 * π * I * τ)) {τ : ℂ | 0 < τ.im} := by fun_prop
  have hq₁ : ∀ τ ∈ {τ : ℂ | 0 < τ.im}, ‖cexp (2 * π * I * τ)‖ < 1 :=
    fun _ hτ ↦ norm_exp_two_pi_I_lt_one' hτ
  have hp₀ : DifferentiableOn ℂ
      (fun τ : ℂ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) {τ : ℂ | 0 < τ.im} :=
    (TauCeti.differentiableOn_tprod_one_sub_pow_mul hopen hq hq₁
      (differentiableOn_const 1)).congr fun _ _ ↦ tprod_congr fun _ ↦ by rw [mul_one]
  have hw₁ : DifferentiableOn ℂ (fun τ : ℂ ↦ -cexp (π * I * τ)) {τ : ℂ | 0 < τ.im} := by fun_prop
  have hw₂ : DifferentiableOn ℂ (fun τ : ℂ ↦ (-cexp (π * I * τ))⁻¹) {τ : ℂ | 0 < τ.im} := by
    have hinv : ∀ τ : ℂ, (-cexp (π * I * τ))⁻¹ = -cexp (-(π * I * τ)) := fun τ ↦ by
      rw [Complex.exp_neg, neg_inv]
    simp_rw [hinv]; fun_prop
  have hqt : DifferentiableOn ℂ
      (fun τ : ℂ ↦ TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)))
      {τ : ℂ | 0 < τ.im} :=
    (((differentiableOn_const (1 : ℂ)).sub hw₁).mul
      ((TauCeti.differentiableOn_tprod_one_sub_pow_mul hopen hq hq₁ hw₁).mul
        (TauCeti.differentiableOn_tprod_one_sub_pow_mul hopen hq hq₁ hw₂))).congr fun τ hτ ↦
      TauCeti.qTheta_eq_mul_tprod_mul_tprod (hq₁ τ hτ) (-cexp (π * I * τ))
  exact hp₀.mul hqt

private lemma mdifferentiable_thetaRatio : MDiff thetaRatio := by
  have hd : MDiff (fun τ : ℍ ↦ thetaDenomProd τ) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_thetaDenomProd.congr fun z hz ↦ by
      simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  convert mdifferentiable_jacobiTheta.mul (hd.inv fun τ ↦ thetaDenomProd_ne_zero τ.im_pos) using 1
  ext τ; simp [thetaRatio, div_eq_mul_inv]

private lemma thetaRatio_T_smul (τ : ℍ) : thetaRatio (ModularGroup.T • τ) = thetaRatio τ := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  have h1 := jacobiTheta₂_eq_div_mul_qTheta hτ (1 + (τ : ℂ) / 2)
  rw [show (1 + (τ : ℂ) / 2) - (1 + (τ : ℂ)) / 2 = 1 / 2 by ring,
    show cexp (2 * π * I * (1 + (τ : ℂ) / 2)) = cexp (π * I * τ) by
      rw [show 2 * (π : ℂ) * I * (1 + (τ : ℂ) / 2) = 2 * π * I + π * I * τ by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]] at h1
  have hshift : jacobiTheta ((τ : ℂ) + 1) = jacobiTheta₂ (1 / 2) τ := by
    rw [jacobiTheta_eq_jacobiTheta₂, Complex.jacobiTheta₂_add_right_one, zero_add]
  have hq1 : cexp (2 * π * I * ((τ : ℂ) + 1)) = cexp (2 * π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hs1 : -cexp (π * I * ((τ : ℂ) + 1)) = cexp (π * I * τ) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_neg]
  have hqs_ne : TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (π * I * τ)) ≠ 0 := by
    simpa using qTheta_exp_pi_I_ne_zero hτ (ε := 1) (by norm_num)
  have hc_eq : jacobiTheta ((τ : ℂ) + 1) /
      TauCeti.qTheta (cexp (2 * π * I * ((τ : ℂ) + 1))) (-cexp (π * I * ((τ : ℂ) + 1))) =
      jacobiTheta τ / TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)) := by
    rw [hq1, hs1, hshift, h1, mul_div_cancel_right₀ _ hqs_ne]
  simp only [thetaRatio, thetaDenomProd, ModularGroup.coe_T_smul]
  rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap, hc_eq, hq1]

private lemma thetaDenomProd_neg_one_div_sq {τ : ℂ} (hτ : 0 < τ.im) :
    thetaDenomProd (-1 / τ) ^ 2 = (-I * τ) * thetaDenomProd τ ^ 2 := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  set z₀ : ℂ := (τ - 1) / 2
  have hz_div : cexp (2 * π * I * (z₀ / τ)) = -cexp (π * I * (-1 / τ)) := by
    rw [show 2 * (π : ℂ) * I * (z₀ / τ) = π * I + π * I * (-1 / τ) by
      simp only [z₀]; field_simp; ring, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  have hz_arg : cexp (2 * π * I * z₀) = -cexp (π * I * τ) := by
    rw [show 2 * (π : ℂ) * I * z₀ = π * I * τ - π * I by simp only [z₀]; ring,
      sub_eq_add_neg, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  have hinv := TauCeti.qTheta_exp_neg_one_div hτ z₀
  rw [hz_div, hz_arg] at hinv
  have htprod : ∀ w : ℂ, ∏' n : ℕ, (1 - cexp (2 * π * I * w) ^ (n + 1)) =
      cexp (-(2 * π * I * w / 24)) * η w := fun w ↦ by
    rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, ← mul_assoc, ← Complex.exp_add,
      neg_add_cancel, Complex.exp_zero, one_mul]
  have hexp_quad : π * I * ((z₀ ^ 2 + z₀ + 1 / 6) / τ + τ / 6 - z₀) +
      -(2 * π * I * (-1 / τ) / 24) = π * I / 2 + -(2 * π * I * τ / 24) := by
    simp only [z₀]; field_simp; ring
  have hprod_inv : thetaDenomProd (-1 / τ) = (-I * cexp (π * I / 2)) * η (-1 / τ) *
      cexp (-(2 * π * I * τ / 24)) * TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)) := by
    rw [thetaDenomProd, htprod (-1 / τ), hinv]
    rw [show (cexp (-(2 * π * I * (-1 / τ) / 24)) * η (-1 / τ)) *
        (-I * cexp (π * I * ((z₀ ^ 2 + z₀ + 1 / 6) / τ + τ / 6 - z₀)) *
          TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ))) =
      -I * (cexp (π * I * ((z₀ ^ 2 + z₀ + 1 / 6) / τ + τ / 6 - z₀)) *
        cexp (-(2 * π * I * (-1 / τ) / 24))) * η (-1 / τ) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)) by ring,
      ← Complex.exp_add, hexp_quad, Complex.exp_add]; ring
  have hi_sq : (-I * cexp (π * I / 2)) ^ 2 = 1 := by
    rw [mul_pow, neg_sq, I_sq, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (π * I / 2) = π * I by push_cast; ring, Complex.exp_pi_mul_I]; ring
  rw [hprod_inv, thetaDenomProd, htprod τ,
    show ((-I * cexp (π * I / 2)) * η (-1 / τ) * cexp (-(2 * π * I * τ / 24)) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ))) ^ 2 =
      (-I * cexp (π * I / 2)) ^ 2 * η (-1 / τ) ^ 2 * (cexp (-(2 * π * I * τ / 24)) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ))) ^ 2 by ring,
    hi_sq, one_mul, TauCeti.ModularForm.eta_neg_one_div_sq hτ]; ring

private lemma thetaRatio_S_smul_sq (τ : ℍ) :
    thetaRatio (ModularGroup.S • τ) ^ 2 = thetaRatio τ ^ 2 := by
  have hne : -I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero
  have hcpow : ((-I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [sq, ← Complex.cpow_add _ _ hne]; norm_num
  have hnum : jacobiTheta ↑(ModularGroup.S • τ) ^ 2 = (-I * τ) * jacobiTheta τ ^ 2 := by
    rw [jacobiTheta_S_smul, mul_pow, hcpow]
  have hden : thetaDenomProd ↑(ModularGroup.S • τ) ^ 2 = (-I * τ) * thetaDenomProd τ ^ 2 := by
    rw [ModularGroup.coe_S_smul]; exact thetaDenomProd_neg_one_div_sq τ.im_pos
  simp only [thetaRatio, div_pow, hnum, hden, mul_div_mul_left _ _ hne]

private lemma tendsto_thetaRatio_atImInfty : Tendsto thetaRatio atImInfty (𝓝 1) := by
  have him : Tendsto (fun τ : ℍ ↦ (τ : ℂ).im) atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]
    exact tendsto_comap.congr fun τ ↦ (UpperHalfPlane.coe_im τ).symm
  have hθ : Tendsto (fun τ : ℍ ↦ jacobiTheta τ) atImInfty (𝓝 1) :=
    TauCeti.tendsto_jacobiTheta_comap_im_atTop.comp (tendsto_comap_iff.mpr him)
  have hs0 : Tendsto (fun τ : ℍ ↦ cexp (π * I * (τ : ℂ))) atImInfty (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, show (fun τ : ℍ ↦ ‖cexp (π * I * (τ : ℂ))‖) =
      fun τ : ℍ ↦ Real.exp (-Real.pi * (τ : ℂ).im) by
        ext τ; rw [Complex.norm_exp]; congr 1; simp [mul_assoc, Complex.mul_re]]
    exact Real.tendsto_exp_atBot.comp (him.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have hq0 : Tendsto (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ))) atImInfty (𝓝 0) := by
    rw [show (fun τ : ℍ ↦ cexp (2 * π * I * (τ : ℂ))) = fun τ : ℍ ↦ cexp (π * I * (τ : ℂ)) ^ 2 by
      ext τ; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring]
    simpa using hs0.pow 2
  have hp1 : Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 - cexp (2 * π * I * (τ : ℂ)) ^ (n + 1)))
      atImInfty (𝓝 1) := by
    simpa using TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ ↦ (1 : ℂ)) hq0
      (by simpa using hq0)
  have hp2 : Tendsto
      (fun τ : ℍ ↦ TauCeti.qTheta (cexp (2 * π * I * (τ : ℂ))) (-cexp (π * I * (τ : ℂ))))
      atImInfty (𝓝 1) := by
    refine (?_ : Tendsto (fun τ : ℍ ↦ (∏' n : ℕ, (1 - (-cexp (π * I * (τ : ℂ))) ^ (2 * n + 1))) ^ 2)
        atImInfty (𝓝 1)).congr fun τ ↦ ?_
    · simpa using (((TauCeti.hasDerivAt_tprod_one_sub_pow_odd (𝕜 := ℂ)).continuousAt.tendsto).comp
        (by simpa using hs0.neg)).pow 2
    · rw [qTheta_neg_exp_pi_I_eq τ.im_pos]
      congr 1; exact tprod_congr fun n ↦ TauCeti.one_sub_neg_pow_odd (cexp (π * I * τ)) n
  have hden0 := hp1.mul hp2; rw [mul_one] at hden0
  have hdiv := hθ.div (hden0.congr fun _ ↦ rfl : Tendsto (thetaDenomProd ∘ (↑)) atImInfty (𝓝 1))
    one_ne_zero
  rw [div_one] at hdiv; exact hdiv.congr fun _ ↦ rfl

private lemma thetaRatio_eq_one (τ : ℍ) : thetaRatio τ = 1 := by
  have hinv := TauCeti.Matrix.SpecialLinearGroup.apply_smul_eq_of_S_smul_of_T_smul
    (f := fun z : ℍ ↦ thetaRatio z ^ 2) thetaRatio_S_smul_sq (fun z ↦ by rw [thetaRatio_T_smul])
  have hsq_lim := tendsto_thetaRatio_atImInfty.pow 2; rw [one_pow] at hsq_lim
  have hsq : ∀ z : ℍ, thetaRatio z ^ 2 = 1 :=
    TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty (mdifferentiable_thetaRatio.pow 2)
      hinv (hsq_lim.congr fun _ ↦ rfl)
  have hcont : Continuous thetaRatio := mdifferentiable_thetaRatio.continuous
  let U : Set ℍ := {z : ℍ | thetaRatio z = 1}
  have hclosed : IsClosed U := isClosed_eq hcont continuous_const
  have hcompl : U = {z : ℍ | thetaRatio z ≠ -1} := by
    ext z; change thetaRatio z = 1 ↔ thetaRatio z ≠ -1
    rcases sq_eq_one_iff.mp (hsq z) with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hopen : IsOpen U := hcompl ▸ (isClosed_eq hcont continuous_const).isOpen_compl
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with hemp | huniv
  · obtain ⟨z₀, hz₀⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp
      tendsto_thetaRatio_atImInfty).eventually (gt_mem_nhds zero_lt_one)).exists
    have hz₀_mem : z₀ ∈ U := by
      rcases sq_eq_one_iff.mp (hsq z₀) with h1 | hm1
      · exact h1
      · rw [hm1, show (-1 : ℂ) - 1 = -2 by norm_num, norm_neg, Complex.norm_ofNat] at hz₀; linarith
    rw [hemp] at hz₀_mem; exact False.elim hz₀_mem
  · have hmem : τ ∈ U := by rw [huniv]; trivial
    exact hmem

/-- Exact proportionality of shifted `jacobiTheta₂` to `TauCeti.qTheta`: for $\mathrm{Im}\,\tau > 0$
and $z \in \mathbb{C}$, $\theta(z - (1 + \tau)/2, \tau) = \bigl(\prod_{n = 1}^{\infty}
(1 - q^n)\bigr)\theta_q(e^{2\pi i z})$ where $q = e^{2\pi i \tau}$. -/
theorem Complex.jacobiTheta₂_eq_mul_qTheta {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ (z - (1 + τ) / 2) τ =
      (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) *
        TauCeti.qTheta (cexp (2 * π * I * τ)) (cexp (2 * π * I * z)) := by
  have hθ : jacobiTheta τ = thetaDenomProd τ :=
    (div_eq_one_iff_eq (thetaDenomProd_ne_zero hτ)).mp (thetaRatio_eq_one ⟨τ, hτ⟩)
  have hqs_ne : TauCeti.qTheta (cexp (2 * π * I * τ)) (-cexp (π * I * τ)) ≠ 0 := by
    simpa using qTheta_exp_pi_I_ne_zero hτ (ε := -1) (by norm_num)
  rw [jacobiTheta₂_eq_div_mul_qTheta hτ z, hθ, thetaDenomProd, mul_div_cancel_right₀ _ hqs_ne]

/-- Infinite product expansion of `jacobiTheta₂` on the upper half-plane: for
$\mathrm{Im}\,\tau > 0$ and $z \in \mathbb{C}$, $\theta(z, \tau) = \prod_{m = 0}^{\infty}
(1 - q^{m + 1})(1 + s^{2m + 1} w)(1 + s^{2m + 1} w^{-1})$ with $q = e^{2\pi i \tau}$,
$s = e^{\pi i \tau}$, and $w = e^{2\pi i z}$. -/
theorem Complex.jacobiTheta₂_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₂ z τ =
      ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) *
        (1 + cexp (π * I * τ) ^ (2 * m + 1) * cexp (2 * π * I * z)) *
        (1 + cexp (π * I * τ) ^ (2 * m + 1) * (cexp (2 * π * I * z))⁻¹) := by
  set q : ℂ := cexp (2 * π * I * τ); set s : ℂ := cexp (π * I * τ)
  set w : ℂ := cexp (2 * π * I * z)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one' hτ
  have hs₀ : s ≠ 0 := Complex.exp_ne_zero _
  have hsq : q = s ^ 2 := by simp only [q, s, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hshift := Complex.jacobiTheta₂_eq_mul_qTheta hτ (z + (1 + τ) / 2)
  rw [add_sub_cancel_right] at hshift
  have hexp : cexp (2 * π * I * (z + (1 + τ) / 2)) = -s * w := by
    simp only [s, w]
    rw [show 2 * (π : ℂ) * I * (z + (1 + τ) / 2) = π * I + π * I * τ + 2 * π * I * z by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  rw [hshift, hexp, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq (-s * w)]
  have hm₀ : Multipliable fun m : ℕ ↦ 1 - q ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hm_odd : ∀ c : ℂ, Multipliable fun m : ℕ ↦ 1 + s ^ (2 * m + 1) * c := fun c ↦
    multipliable_one_add_of_summable (((summable_geometric_of_lt_one (norm_nonneg (s ^ 2))
      (hsq ▸ hq)).mul_right (‖s‖ * ‖c‖)).congr fun _ ↦ by rw [norm_mul, norm_pow, norm_pow]; ring)
  have htail : Multipliable fun m : ℕ ↦ 1 + s ^ (2 * (m + 1) + 1) * w :=
    (TauCeti.multipliable_one_sub_pow_mul hq (-s * w)).congr fun _ ↦ by rw [hsq]; ring
  have hp₁ : (1 - (-s * w)) * ∏' m : ℕ, (1 - q ^ (m + 1) * (-s * w)) =
      ∏' m : ℕ, (1 + s ^ (2 * m + 1) * w) := by
    rw [tprod_eq_zero_mul' (f := fun m : ℕ ↦ 1 + s ^ (2 * m + 1) * w) htail]
    congr 1; · ring
    · exact tprod_congr fun _ ↦ by rw [hsq]; ring
  have hp₂ : ∏' m : ℕ, (1 - q ^ (m + 1) * (-s * w)⁻¹) = ∏' m : ℕ, (1 + s ^ (2 * m + 1) * w⁻¹) :=
    tprod_congr fun _ ↦ by rw [hsq, mul_inv]; field_simp [hs₀]; ring
  calc
    (∏' n : ℕ, (1 - q ^ (n + 1))) * ((1 - (-s * w)) *
        ((∏' n : ℕ, (1 - q ^ (n + 1) * (-s * w))) * ∏' n : ℕ, (1 - q ^ (n + 1) * (-s * w)⁻¹)))
      = (∏' m : ℕ, (1 - q ^ (m + 1))) * (∏' m : ℕ, (1 + s ^ (2 * m + 1) * w)) *
          ∏' m : ℕ, (1 + s ^ (2 * m + 1) * w⁻¹) := by rw [← hp₁, ← hp₂]; ring
    _ = ∏' m : ℕ, (1 - q ^ (m + 1)) * (1 + s ^ (2 * m + 1) * w) *
          (1 + s ^ (2 * m + 1) * w⁻¹) := by
        rw [← hm₀.tprod_mul (hm_odd w), ← (hm₀.mul (hm_odd w)).tprod_mul (hm_odd w⁻¹)]

/-- Infinite product expansion of the one-variable Jacobi theta function: for
$\mathrm{Im}\,\tau > 0$, $\theta(\tau) = \prod_{m = 0}^{\infty} (1 - e^{2\pi i (m + 1) \tau})
(1 + e^{(2m + 1)\pi i \tau})^2$. -/
theorem Complex.jacobiTheta_eq_tprod {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      ∏' m : ℕ, (1 - cexp (2 * π * I * τ) ^ (m + 1)) *
        (1 + cexp (π * I * τ) ^ (2 * m + 1)) ^ 2 := by
  rw [jacobiTheta_eq_jacobiTheta₂, Complex.jacobiTheta₂_eq_tprod hτ 0]
  exact tprod_congr fun m ↦ by simp [sq, mul_assoc]

namespace Complex

private lemma log_div_pi_I_im_pos {x : ℂ} (hx₀ : x ≠ 0) (hx : ‖x‖ < 1) :
    0 < (Complex.log x / (π * I)).im := by
  have hdiv : Complex.log x / (π * I) = -I * Complex.log x / π := by
    field_simp [Real.pi_ne_zero]; linear_combination Complex.log x * I_sq
  rw [hdiv, Complex.div_ofReal_im, neg_mul, Complex.neg_im, Complex.I_mul_im, Complex.log_re]
  exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hx₀) hx)) Real.pi_pos

private lemma jacobiTheta₂_term_log_eq {x y : ℂ} (hx₀ : x ≠ 0) (hy : y ≠ 0) (n : ℤ) :
    jacobiTheta₂_term n (Complex.log y / (π * I)) (Complex.log x / (π * I)) =
      x ^ (n.natAbs ^ 2) * y ^ (2 * n) := by
  have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hnsq : ((n.natAbs ^ 2 : ℕ) : ℂ) = (n : ℂ) ^ 2 := by
    rw [Nat.cast_pow, ← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have harg : 2 * π * I * (n : ℂ) * (Complex.log y / (π * I)) +
      π * I * (n : ℂ) ^ 2 * (Complex.log x / (π * I)) =
      ((n.natAbs ^ 2 : ℕ) : ℂ) * Complex.log x + ((2 * n : ℤ) : ℂ) * Complex.log y := by
    rw [hnsq]; field_simp [hpiI]; push_cast; ring
  rw [jacobiTheta₂_term, harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_int_mul,
    Complex.exp_log hx₀, Complex.exp_log hy]

/-- For $\|x\| < 1$ and $y \neq 0$, the bilateral Jacobi triple product series
$\sum_{n \in \mathbb{Z}} x^{n^2} y^{2n}$ converges absolutely. -/
theorem summable_jacobi_triple_product {x y : ℂ} (hx : ‖x‖ < 1) (hy : y ≠ 0) :
    Summable fun n : ℤ ↦ x ^ (n.natAbs ^ 2) * y ^ (2 * n) := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    rw [zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)), zero_mul]
  · exact ((summable_jacobiTheta₂_term_iff _ _).mpr (log_div_pi_I_im_pos hx₀ hx)).congr
      (jacobiTheta₂_term_log_eq hx₀ hy)

/-- For $\|x\| < 1$ and $y \in \mathbb{C}$, the infinite product
$\prod_{m = 0}^{\infty} (1 - x^{2(m + 1)})(1 + x^{2m + 1} y^2)(1 + x^{2m + 1} / y^2)$ is
multipliable. -/
theorem multipliable_jacobi_triple_product {x : ℂ} (hx : ‖x‖ < 1) (y : ℂ) :
    Multipliable fun m : ℕ ↦
      (1 - x ^ (2 * (m + 1))) * (1 + x ^ (2 * m + 1) * y ^ 2) *
        (1 + x ^ (2 * m + 1) / y ^ 2) := by
  have hx2 : ‖x ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg x) hx two_ne_zero
  have hm₀ : Multipliable fun m : ℕ ↦ 1 - x ^ (2 * (m + 1)) :=
    (TauCeti.multipliable_one_sub_pow_mul hx2 1).congr fun _ ↦ by rw [mul_one, ← pow_mul]
  have hgeom : ∀ c : ℂ, Multipliable fun m : ℕ ↦ 1 + x ^ (2 * m + 1) * c := fun c ↦
    multipliable_one_add_of_summable (((summable_geometric_of_lt_one (norm_nonneg (x ^ 2))
      hx2).mul_right (‖x‖ * ‖c‖)).congr fun _ ↦ by rw [norm_mul, norm_pow, norm_pow]; ring)
  exact (hm₀.mul (hgeom (y ^ 2))).mul (by simpa only [div_eq_mul_inv] using hgeom (y ^ 2)⁻¹)

/-- **Jacobi's triple product identity**: for all $x, y \in \mathbb{C}$ with $\|x\| < 1$ and
$y \neq 0$,
$\prod_{m = 0}^{\infty} (1 - x^{2(m + 1)})(1 + x^{2m + 1} y^2)(1 + x^{2m + 1} / y^2) =
\sum_{n \in \mathbb{Z}} x^{n^2} y^{2n}$. -/
theorem jacobi_triple_product {x y : ℂ} (hx : ‖x‖ < 1) (hy : y ≠ 0) :
    (∏' m : ℕ, (1 - x ^ (2 * (m + 1))) * (1 + x ^ (2 * m + 1) * y ^ 2) *
        (1 + x ^ (2 * m + 1) / y ^ 2)) =
      ∑' n : ℤ, x ^ (n.natAbs ^ 2) * y ^ (2 * n) := by
  rcases eq_or_ne x 0 with rfl | hx₀
  · have hlhs : (∏' m : ℕ, (1 - (0 : ℂ) ^ (2 * (m + 1))) *
        (1 + (0 : ℂ) ^ (2 * m + 1) * y ^ 2) * (1 + (0 : ℂ) ^ (2 * m + 1) / y ^ 2)) = 1 := by
      have h1 : ∀ m : ℕ, (1 - (0 : ℂ) ^ (2 * (m + 1))) *
          (1 + (0 : ℂ) ^ (2 * m + 1) * y ^ 2) * (1 + (0 : ℂ) ^ (2 * m + 1) / y ^ 2) = 1 :=
        fun _ ↦ by rw [zero_pow (by omega), zero_pow (by omega)]; ring
      simp_rw [h1, tprod_one]
    have hrhs : (∑' n : ℤ, (0 : ℂ) ^ (n.natAbs ^ 2) * y ^ (2 * n)) = 1 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp
      · intro n hn; rw [zero_pow (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr hn)), zero_mul]
    rw [hlhs, hrhs]
  · set τ : ℂ := Complex.log x / (π * I)
    set z : ℂ := Complex.log y / (π * I)
    have hpiI : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
    have hs : cexp (π * I * τ) = x := by
      rw [show π * I * τ = Complex.log x by simp only [τ]; field_simp [hpiI], Complex.exp_log hx₀]
    have hq : cexp (2 * π * I * τ) = x ^ 2 := by
      rw [show 2 * π * I * τ = ((2 : ℕ) : ℂ) * (π * I * τ) by push_cast; ring,
        Complex.exp_nat_mul, hs]
    have hw : cexp (2 * π * I * z) = y ^ 2 := by
      rw [show 2 * π * I * z = ((2 : ℕ) : ℂ) * Complex.log y by
        simp only [z]; field_simp [hpiI]; push_cast; ring, Complex.exp_nat_mul, Complex.exp_log hy]
    have hprod := (jacobiTheta₂_eq_tprod (log_div_pi_I_im_pos hx₀ hx) z).symm
    rw [hs, hq, hw] at hprod
    refine (tprod_congr fun _ ↦ by rw [pow_mul, div_eq_mul_inv]).trans (hprod.trans ?_)
    rw [jacobiTheta₂]
    exact tsum_congr (jacobiTheta₂_term_log_eq hx₀ hy)

end Complex


/-- Concrete non-vacuity witness for `Complex.jacobi_triple_product` at $x = 1 / 2$ and $y = 1$. -/
theorem Complex.jacobi_triple_product_half_one :
    (∏' m : ℕ, (1 - (1 / 2 : ℂ) ^ (2 * (m + 1))) * (1 + (1 / 2 : ℂ) ^ (2 * m + 1)) *
        (1 + (1 / 2 : ℂ) ^ (2 * m + 1))) =
      ∑' n : ℤ, (1 / 2 : ℂ) ^ (n.natAbs ^ 2) := by
  simpa using Complex.jacobi_triple_product (x := (1 / 2 : ℂ)) (y := 1) (by norm_num) one_ne_zero

end
