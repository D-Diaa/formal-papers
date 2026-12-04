/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.RogersRamanujan.ThetaIdentities
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.NumberTheory.ModularForms.LevelOne.Invariant

/-!
# Klein's Icosahedral Equation and Classical Rogers–Ramanujan Evaluations

This module establishes the Klein–Duke icosahedral equation expressing the elliptic modular
invariant $j(\tau)$ as a degree-$60$ rational function of the Rogers–Ramanujan continued fraction
$r(\tau)$ on the upper half-plane, analyzes the monotonicity and antitonicity branches of the
icosahedral rational function $H(w) = (w^2 + 228 w + 496)^3 / (w - 11)^5$ and of $R(q)$ on
$(0, 1)$ to deduce singular-modulus radical formulas for $R(e^{-\pi \sqrt{r}})^5$, and proves
Ramanujan's second-letter evaluation of $R(e^{-2\pi \sqrt{5}})$, all unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Real.icosahedralRat`: the Klein–Duke icosahedral rational function
  $H(w) = (w^2 + 228 w + 496)^3 / (w - 11)^5$ on $\mathbb{R}$.
* `ModularForm.icosahedralRatC`: the complex Klein–Duke icosahedral rational function $H(w)$ on
  $\mathbb{C}$.

## Main results

* `Real.icosahedralRat_def`, `Real.icosahedralRat_eleven`, `ModularForm.icosahedralRatC_def`,
  `ModularForm.icosahedralRatC_eleven`, `ModularForm.icosahedralRatC_ofReal`: defining formulas,
  pole-convention evaluation at $w = 11$, and real-to-complex compatibility for $H$.
* `ModularForm.rogersRamanujan_pow_five_mul_ne_zero`,
  `ModularForm.inv_rogersRamanujan_pow_five_sub_ne_eleven`: nonvanishing of
  $r(\tau)^5 (r(\tau)^{10} + 11 r(\tau)^5 - 1)$ and $r(\tau)^{-5} - r(\tau)^5 \ne 11$ on
  $\mathbb{H}$.
* `ModularForm.j_eq_icosahedralRatC`, `ModularForm.j_eq_icosahedral_rogersRamanujan`: Klein–Duke
  icosahedral equation $j(\tau) = H(r(\tau)^{-5} - r(\tau)^5)$ and its degree-$60$ rational form
  in $r(\tau)$, proved via $\mathrm{SL}_2(\mathbb{Z})$-invariance and cusp asymptotics
  $H(w(\tau)) - q^{-1} \to 744$ as $\mathrm{Im}(\tau) \to \infty$.
* `Real.icosahedralRat_at_threshold`, `Real.strictMonoOn_icosahedralRat`,
  `Real.strictAntiOn_icosahedralRat`: evaluation $H(261 + 125\sqrt{5}) = 1728$ together with
  strict monotonicity on $[261 + 125\sqrt{5}, \infty)$ and strict antitonicity on
  $(11, 261 + 125\sqrt{5}]$.
* `Real.strictAntiOn_inv_rogersRamanujanCF_pow_five_sub`, `Real.strictMonoOn_rogersRamanujanCF`,
  `Real.inv_rogersRamanujanCF_pow_five_sub_exp_neg_two_pi`: strict antitonicity of
  $q \mapsto R(q)^{-5} - R(q)^5$ and strict monotonicity of $R$ on $(0, 1)$, and the threshold
  value $R(e^{-2\pi})^{-5} - R(e^{-2\pi})^5 = 261 + 125\sqrt{5}$.
* `Real.rogersRamanujanCF_pow_five_eq_of_j_of_four_lt`,
  `Real.rogersRamanujanCF_pow_five_eq_of_j_of_lt_four`: singular-modulus radical inversion
  formulas for $R(e^{-\pi\sqrt{r}})^5$ when $r > 4$ and when $0 < r < 4$.
* `Real.rogersRamanujanCF_exp_neg_two_pi_sqrt_five`: Ramanujan's evaluation of
  $R(e^{-2\pi\sqrt{5}})$ in closed radical form.

## References

* William Duke, *Continued fractions and modular functions*, Bulletin of the American Mathematical
  Society 42 (2005), 137–162, `doi:10.1090/S0273-0979-05-01047-5`.
* Jinhee Yi, *Evaluations of the Rogers–Ramanujan continued fraction $R(q)$ by modular equations*,
  Acta Arithmetica 97 (2001), 103–127, `doi:10.4064/aa97-2-2`.
* George E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/CBO9780511608650`.

## Tags

Rogers-Ramanujan continued fraction, Klein icosahedral equation, modular j-invariant,
singular moduli
-/

public section

private lemma inv_pow_five_sub_eq_poly {F : Type*} [Field F] {r : F} (hr : r ≠ 0) :
    (r ^ 5)⁻¹ - r ^ 5 = (r⁻¹ - r) ^ 5 + 5 * (r⁻¹ - r) ^ 3 + 5 * (r⁻¹ - r) := by
  field_simp [hr]; ring

/-! ### Part 1: Klein–Duke Icosahedral Equation on `UpperHalfPlane` -/

namespace Real

/-- The Klein–Duke icosahedral rational function
$H(w) = (w^2 + 228 w + 496)^3 / (w - 11)^5$ on $\mathbb{R}$. -/
@[expose] noncomputable def icosahedralRat (w : ℝ) : ℝ :=
  (w ^ 2 + 228 * w + 496) ^ 3 / (w - 11) ^ 5

/-- Defining rational expression of `Real.icosahedralRat`. -/
theorem icosahedralRat_def (w : ℝ) :
    icosahedralRat w = (w ^ 2 + 228 * w + 496) ^ 3 / (w - 11) ^ 5 := rfl

@[simp, grind =] theorem icosahedralRat_eleven : icosahedralRat 11 = 0 := by
  simp [icosahedralRat_def]

end Real

namespace ModularForm

open Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups Manifold

/-- The Klein–Duke icosahedral rational function
$H(w) = (w^2 + 228 w + 496)^3 / (w - 11)^5$ on $\mathbb{C}$. -/
@[expose] noncomputable def icosahedralRatC (w : ℂ) : ℂ :=
  (w ^ 2 + 228 * w + 496) ^ 3 / (w - 11) ^ 5

/-- Defining rational expression of `ModularForm.icosahedralRatC`. -/
theorem icosahedralRatC_def (w : ℂ) :
    icosahedralRatC w = (w ^ 2 + 228 * w + 496) ^ 3 / (w - 11) ^ 5 := rfl

@[simp, grind =] theorem icosahedralRatC_eleven : icosahedralRatC 11 = 0 := by
  simp [icosahedralRatC_def]

@[simp, grind =] theorem icosahedralRatC_ofReal (w : ℝ) :
    icosahedralRatC (w : ℂ) = (Real.icosahedralRat w : ℂ) := by
  rw [icosahedralRatC_def, Real.icosahedralRat_def]; push_cast; rfl

/-- Nonvanishing of $r(\tau)^5 (r(\tau)^{10} + 11 r(\tau)^5 - 1)$ across `UpperHalfPlane`. -/
theorem rogersRamanujan_pow_five_mul_ne_zero (τ : UpperHalfPlane) :
    rogersRamanujan τ ^ 5 * (rogersRamanujan τ ^ 10 + 11 * rogersRamanujan τ ^ 5 - 1) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 5 (rogersRamanujan_ne_zero τ))
    (rogersRamanujan_pow_ten_add_eleven_ne_zero τ)

/-- Nonvanishing $(r(\tau)^5)^{-1} - r(\tau)^5 \ne 11$ of the icosahedral parameter across
`UpperHalfPlane`. -/
theorem inv_rogersRamanujan_pow_five_sub_ne_eleven (τ : UpperHalfPlane) :
    (rogersRamanujan τ ^ 5)⁻¹ - rogersRamanujan τ ^ 5 ≠ 11 := by
  intro h
  have hr5 : rogersRamanujan τ ^ 5 ≠ 0 := pow_ne_zero 5 (rogersRamanujan_ne_zero τ)
  have hmul := congrArg (· * rogersRamanujan τ ^ 5) (sub_eq_zero.mpr h)
  simp only [sub_mul, inv_mul_cancel₀ hr5, zero_mul] at hmul
  exact rogersRamanujan_pow_ten_add_eleven_ne_zero τ (by linear_combination -hmul)

private lemma icosahedralRatC_eq_deg60 {r : ℂ} (hr : r ≠ 0) :
    icosahedralRatC ((r ^ 5)⁻¹ - r ^ 5) =
      -(r ^ 20 - 228 * r ^ 15 + 494 * r ^ 10 + 228 * r ^ 5 + 1) ^ 3 /
        (r ^ 5 * (r ^ 10 + 11 * r ^ 5 - 1) ^ 5) := by
  have hr5 : r ^ 5 ≠ 0 := pow_ne_zero 5 hr
  have hr10 : r ^ 10 ≠ 0 := pow_ne_zero 10 hr
  have hden : (r ^ 5)⁻¹ - r ^ 5 - 11 = -(r ^ 10 + 11 * r ^ 5 - 1) / r ^ 5 := by
    field_simp [hr5]; ring
  have hnum : ((r ^ 5)⁻¹ - r ^ 5) ^ 2 + 228 * ((r ^ 5)⁻¹ - r ^ 5) + 496 =
      (r ^ 20 - 228 * r ^ 15 + 494 * r ^ 10 + 228 * r ^ 5 + 1) / r ^ 10 := by
    field_simp [hr5, hr10]; ring
  rw [icosahedralRatC_def, hnum, hden, div_pow, div_pow]
  field_simp [hr, hr5, hr10]

private noncomputable def wParam (τ : UpperHalfPlane) : ℂ :=
  (rogersRamanujan τ ^ 5)⁻¹ - rogersRamanujan τ ^ 5

private noncomputable def icoFun (τ : UpperHalfPlane) : ℂ := icosahedralRatC (wParam τ)

private lemma mdifferentiable_icoFun : MDiff icoFun := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hr : DifferentiableOn ℂ (rogersRamanujan ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_rogersRamanujan
  have hr5 : DifferentiableOn ℂ (fun z : ℂ ↦ rogersRamanujan (ofComplex z) ^ 5)
      upperHalfPlaneSet := hr.pow 5
  have hr5_ne : ∀ z ∈ upperHalfPlaneSet, rogersRamanujan (ofComplex z) ^ 5 ≠ 0 := fun z hz ↦ by
    rw [ofComplex_apply_of_im_pos hz]; exact pow_ne_zero 5 (rogersRamanujan_ne_zero ⟨z, hz⟩)
  have hw : DifferentiableOn ℂ (wParam ∘ ofComplex) upperHalfPlaneSet :=
    (hr5.inv hr5_ne).sub hr5
  have hnum : DifferentiableOn ℂ
      (fun z : ℂ ↦ (wParam (ofComplex z) ^ 2 + 228 * wParam (ofComplex z) + 496) ^ 3)
      upperHalfPlaneSet :=
    (((hw.pow 2).add (hw.const_mul 228)).add (differentiableOn_const 496)).pow 3
  have hden : DifferentiableOn ℂ (fun z : ℂ ↦ (wParam (ofComplex z) - 11) ^ 5)
      upperHalfPlaneSet := (hw.sub (differentiableOn_const 11)).pow 5
  refine (hnum.div hden fun z hz ↦ ?_).congr fun z _ ↦ rfl
  rw [ofComplex_apply_of_im_pos hz]
  exact pow_ne_zero 5 (sub_ne_zero.mpr (inv_rogersRamanujan_pow_five_sub_ne_eleven ⟨z, hz⟩))

private lemma icoFun_T_smul (τ : UpperHalfPlane) :
    icoFun (ModularGroup.T • τ) = icoFun τ := by
  have hζ5 : cexp (2 * π * I / 5) ^ 5 = 1 := by
    rw [← Complex.exp_nat_mul, show ((5 : ℕ) : ℂ) * (2 * π * I / 5) = 2 * π * I by push_cast; ring,
      Complex.exp_two_pi_mul_I]
  have hr5 : rogersRamanujan (ModularGroup.T • τ) ^ 5 = rogersRamanujan τ ^ 5 := by
    rw [rogersRamanujan_T_smul, mul_pow, hζ5, one_mul]
  simp only [icoFun, wParam, hr5]

private lemma inv_rogersRamanujan_sub_one_sub_S_smul (τ : UpperHalfPlane) :
    let t := (rogersRamanujan τ)⁻¹ - 1 - rogersRamanujan τ
    t ≠ 0 ∧ (rogersRamanujan (ModularGroup.S • τ))⁻¹ - 1 - rogersRamanujan (ModularGroup.S • τ) =
      5 / t := by
  intro t
  set r : ℂ := rogersRamanujan τ
  set φ : ℂ := (1 + Real.sqrt 5) / 2
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; linear_combination (1 / 4 : ℂ) * h5
  have hφ0 : φ ≠ 0 := by
    have hpos : (0 : ℝ) < (1 + Real.sqrt 5) / 2 := by positivity
    rw [show φ = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) by dsimp only [φ]; push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hr0 : r ≠ 0 := rogersRamanujan_ne_zero τ
  have hden0 : φ + r ≠ 0 := goldenRatio_add_rogersRamanujan_ne_zero τ
  have hS := rogersRamanujan_S_smul τ
  have hrS0 : rogersRamanujan (ModularGroup.S • τ) ≠ 0 := rogersRamanujan_ne_zero _
  have hnum0 : 1 - φ * r ≠ 0 := fun h0 ↦ hrS0 (by rw [hS, show (1 - φ * r) = 0 from h0, zero_div])
  have hprod : (1 - φ * r) * (φ + r) = φ * r * t := by
    dsimp only [t]
    have ht : r * ((r)⁻¹ - 1 - r) = 1 - r - r ^ 2 := by field_simp [hr0]
    calc (1 - φ * r) * (φ + r)
        = φ * (1 - r - r ^ 2) - r * (φ ^ 2 - φ - 1) := by ring
      _ = φ * (r * ((r)⁻¹ - 1 - r)) - r * 0 := by
          rw [ht, show φ ^ 2 - φ - 1 = 0 by linear_combination hφ_sq]
      _ = φ * r * ((r)⁻¹ - 1 - r) := by ring
  have ht0 : t ≠ 0 := fun ht_eq ↦ mul_ne_zero hnum0 hden0 (by rw [hprod, ht_eq, mul_zero])
  refine ⟨ht0, ?_⟩
  rw [hS]
  have hrew : (((1 - φ * r) / (φ + r))⁻¹ - 1 - (1 - φ * r) / (φ + r)) =
      ((φ + r) ^ 2 - (1 - φ * r) * (φ + r) - (1 - φ * r) ^ 2) / ((1 - φ * r) * (φ + r)) := by
    field_simp [hnum0, hden0]
  have htop : (φ + r) ^ 2 - (1 - φ * r) * (φ + r) - (1 - φ * r) ^ 2 = 5 * φ * r := by
    linear_combination (1 + r - r ^ 2) * hφ_sq
  rw [hrew, htop, hprod]; field_simp [hφ0, hr0, ht0]

private lemma icosahedralRatC_poly_five_div {t : ℂ} (ht : t ≠ 0) :
    let W : ℂ → ℂ := fun z ↦ (z + 1) ^ 5 + 5 * (z + 1) ^ 3 + 5 * (z + 1)
    icosahedralRatC (W (5 / t)) = icosahedralRatC (W t) := by
  intro W
  have hd : W (5 / t) - 11 = (125 / t ^ 6) * (W t - 11) := by
    dsimp only [W]; field_simp [ht]; ring
  have hn : W (5 / t) ^ 2 + 228 * W (5 / t) + 496 =
      (3125 / t ^ 10) * (W t ^ 2 + 228 * W t + 496) := by
    dsimp only [W]; field_simp [ht]; ring
  have hc : (3125 / t ^ 10) ^ 3 = (125 / t ^ 6) ^ 5 := by field_simp [ht]; norm_num
  have hc0 : (125 / t ^ 6) ^ 5 ≠ 0 :=
    pow_ne_zero 5 (div_ne_zero (by norm_num) (pow_ne_zero 6 ht))
  rw [icosahedralRatC_def, icosahedralRatC_def, hn, hd, mul_pow, mul_pow, hc,
    mul_div_mul_left _ _ hc0]

private lemma icoFun_S_smul (τ : UpperHalfPlane) :
    icoFun (ModularGroup.S • τ) = icoFun τ := by
  obtain ⟨ht0, htS⟩ := inv_rogersRamanujan_sub_one_sub_S_smul τ
  set t : ℂ := (rogersRamanujan τ)⁻¹ - 1 - rogersRamanujan τ
  let W : ℂ → ℂ := fun z ↦ (z + 1) ^ 5 + 5 * (z + 1) ^ 3 + 5 * (z + 1)
  have hw1 : wParam τ = W t := by
    dsimp only [wParam, W, t]
    rw [inv_pow_five_sub_eq_poly (rogersRamanujan_ne_zero τ)]; congr 1 <;> ring
  have hw2 : wParam (ModularGroup.S • τ) = W (5 / t) := by
    dsimp only [wParam, W]
    rw [inv_pow_five_sub_eq_poly (rogersRamanujan_ne_zero _),
      show (rogersRamanujan (ModularGroup.S • τ))⁻¹ - rogersRamanujan (ModularGroup.S • τ) =
        5 / t + 1 by linear_combination htS]
  rw [icoFun, icoFun, hw2, hw1, icosahedralRatC_poly_five_div ht0]

private lemma icoFun_smul_SL2Z (γ : SL(2, ℤ)) (τ : UpperHalfPlane) :
    icoFun (γ • τ) = icoFun τ := by
  have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [_root_.SpecialLinearGroup.SL2Z_generators]
  induction hγ using Subgroup.closure_induction generalizing τ with
  | one => rw [one_smul]
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact icoFun_S_smul τ
    · exact icoFun_T_smul τ
  | mul g h _ _ hg hh => rw [mul_smul, hg, hh]
  | inv g _ hg => rw [← hg, smul_inv_smul]

private lemma hasDerivAt_qPochhammerInf_self_zero :
    HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammerInf z z) (-1) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun z : ℂ ↦ z ^ 2)
    (Asymptotics.IsBigO.of_bound 8 ?_) (Asymptotics.isLittleO_pow_id one_lt_two)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_half_pos] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz1 : ‖z‖ < 1 := hz.trans_lt one_half_lt_one
  have hprod := TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le hz1 z
  set u : ℝ := ‖z‖ * ‖z‖ / (1 - ‖z‖)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg z)) (by linarith)
  have hu_le : u ≤ 2 * ‖z‖ ^ 2 := by
    dsimp only [u]; rw [div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)]; nlinarith [norm_nonneg z]
  have hexp : Real.exp u - 1 ≤ 4 * ‖z‖ ^ 2 := by
    have habs := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hu0]; nlinarith [norm_nonneg z])
    rw [abs_of_nonneg hu0] at habs; linarith [le_abs_self (Real.exp u - 1)]
  have h1z : ‖1 - z‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
  simp only [zero_add, TauCeti.qPochhammerInf_zero_left, smul_eq_mul, mul_neg, mul_one,
    sub_neg_eq_add]
  rw [TauCeti.qPochhammerInf_def z z]
  calc ‖(1 - z) * (∏' n : ℕ, (1 - z ^ (n + 1) * z)) - 1 + z‖
      = ‖1 - z‖ * ‖(∏' n : ℕ, (1 - z ^ (n + 1) * z)) - 1‖ := by rw [← norm_mul]; congr 1; ring
    _ ≤ 2 * (4 * ‖z‖ ^ 2) := mul_le_mul h1z (hprod.trans hexp) (norm_nonneg _) (by norm_num)
    _ = 8 * ‖z ^ 2‖ := by rw [norm_pow]; ring

private lemma tendsto_icoFun_sub_inv_qParam_atImInfty :
    Tendsto (fun τ : UpperHalfPlane ↦ icoFun τ - (Function.Periodic.qParam 1 τ)⁻¹)
      atImInfty (𝓝 744) := by
  -- Step 1: Differentiate `Φ(z) = ((z; z)_∞ / (z^5; z^5)_∞)^6` at `0` to get `(Φ(z) - 1) / z → -6`
  -- and compute the rational remainder limit `R(z) → 750`, summing to `744`.
  let Φ : ℂ → ℂ := fun z ↦
    (TauCeti.qPochhammerInf z z / TauCeti.qPochhammerInf (z ^ 5) (z ^ 5)) ^ 6
  have hd1 : HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammerInf z z) (-1) 0 :=
    hasDerivAt_qPochhammerInf_self_zero
  have hd5 : HasDerivAt (fun z : ℂ ↦ TauCeti.qPochhammerInf (z ^ 5) (z ^ 5)) 0 0 := by
    have hp : HasDerivAt (fun z : ℂ ↦ z ^ 5) 0 0 := by simpa using hasDerivAt_pow 5 (0 : ℂ)
    simpa [Function.comp_def] using hd1.comp_of_eq (0 : ℂ) hp (by norm_num)
  have hd_div : HasDerivAt
      (fun z : ℂ ↦ TauCeti.qPochhammerInf z z / TauCeti.qPochhammerInf (z ^ 5) (z ^ 5)) (-1) 0 := by
    simpa [Pi.div_def] using hd1.div hd5 (by simp)
  have hd_Phi : HasDerivAt Φ (-6) 0 := by simpa [Φ] using hd_div.fun_pow 6
  have hPhi0 : Φ 0 = 1 := by simp [Φ]
  have hslope : Tendsto (fun z : ℂ ↦ (Φ z - 1) / z) (𝓝[≠] 0) (𝓝 (-6)) :=
    hd_Phi.tendsto_slope_zero.congr fun z ↦ by
      simp only [zero_add, hPhi0, smul_eq_mul, inv_mul_eq_div]
  have hPhi_lim : Tendsto Φ (𝓝[≠] 0) (𝓝 1) := by
    rw [← hPhi0]; exact hd_Phi.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let B : ℂ → ℂ := fun z ↦ 250 * Φ z + 3125 * z
  have hid0 : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hB_lim : Tendsto B (𝓝[≠] 0) (𝓝 250) := by
    have h := (hPhi_lim.const_mul 250).add (hid0.const_mul 3125)
    norm_num at h; exact h.congr fun _ ↦ rfl
  let R : ℂ → ℂ := fun z ↦
    (3 * Φ z ^ 4 * B z + 3 * Φ z ^ 2 * z * B z ^ 2 + z ^ 2 * B z ^ 3) / Φ z ^ 5
  have hR_lim : Tendsto R (𝓝[≠] 0) (𝓝 750) := by
    have hdiv := ((((hPhi_lim.pow 4).const_mul 3).mul hB_lim).add
      ((((hPhi_lim.pow 2).const_mul 3).mul hid0).mul (hB_lim.pow 2)) |>.add
      ((hid0.pow 2).mul (hB_lim.pow 3))).div (hPhi_lim.pow 5) (by norm_num)
    norm_num at hdiv; exact hdiv.congr fun _ ↦ rfl
  have htot_z : Tendsto (fun z : ℂ ↦ (Φ z - 1) / z + R z) (𝓝[≠] 0) (𝓝 744) := by
    have h := hslope.add hR_lim; norm_num at h; exact h.congr fun _ ↦ rfl
  -- Step 2: Pull back along `q = e^{2πiτ} → 0` and identify `icoFun τ - q⁻¹ = (Φ q - 1) / q + R q`.
  have hq_lim : Tendsto (fun τ : UpperHalfPlane ↦ Function.Periodic.qParam 1 (τ : ℂ))
      atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨UpperHalfPlane.qParam_tendsto_atImInfty one_pos,
      Eventually.of_forall fun _ ↦ Function.Periodic.qParam_ne_zero _⟩
  refine (htot_z.comp hq_lim).congr fun τ ↦ ?_
  dsimp only [Function.comp_apply]
  set q : ℂ := Function.Periodic.qParam 1 (τ : ℂ)
  have hq_eq : q = cexp (2 * π * I * (τ : ℂ)) := by simp [q, Function.Periodic.qParam]
  have hq5_eq : cexp (2 * π * I * (5 * (τ : ℂ))) = q ^ 5 := by
    rw [hq_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hq_ne : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hq_norm : ‖q‖ < 1 := by rw [hq_eq]; exact UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq5_norm : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq_norm (by decide)
  have hPhi_ne : Φ q ≠ 0 := pow_ne_zero 6 (div_ne_zero
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq_norm hq_norm)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq5_norm hq5_norm))
  have hw_eq : wParam τ = Φ q / q + 11 := by
    have hsub := inv_rogersRamanujan_pow_five_sub_qPochhammerInf τ
    rw [← hq_eq, hq5_eq, show TauCeti.qPochhammerInf q q ^ 6 /
      (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) = Φ q / q by
      dsimp only [Φ]; rw [div_pow]; field_simp [hq_ne]] at hsub
    dsimp only [wParam]; linear_combination hsub
  simp only [icoFun, hw_eq, icosahedralRatC_def, R, B]
  rw [show Φ q / q + 11 - 11 = Φ q / q by ring]
  field_simp [hq_ne, hPhi_ne]; ring

/-- **Klein–Duke Icosahedral Equation (rational parameter form)**: for every $\tau \in \mathbb{H}$
with $w = r(\tau)^{-5} - r(\tau)^5$,
$$j(\tau) = \frac{(w^2 + 228 w + 496)^3}{(w - 11)^5}.$$ -/
theorem j_eq_icosahedralRatC (τ : UpperHalfPlane) :
    let w := (rogersRamanujan τ ^ 5)⁻¹ - rogersRamanujan τ ^ 5
    TauCeti.ModularForm.j τ = icosahedralRatC w := by
  dsimp only
  have hdiff : (icoFun - TauCeti.ModularForm.j) τ = 0 := by
    refine TauCeti.ModularForm.levelOne_eq_of_tendsto_atImInfty
      (mdifferentiable_icoFun.sub TauCeti.ModularForm.j_mdifferentiable)
      (fun γ z ↦ by simp only [Pi.sub_apply, icoFun_smul_SL2Z, TauCeti.ModularForm.j_smul_SL2Z])
      ?_ τ
    have h := tendsto_icoFun_sub_inv_qParam_atImInfty.sub
      TauCeti.ModularForm.tendsto_j_sub_inv_qParam_atImInfty
    rw [sub_self] at h
    exact h.congr fun z ↦ by simp only [Pi.sub_apply]; ring
  exact (sub_eq_zero.mp hdiff).symm

/-- **Klein–Duke Icosahedral Equation (degree-$60$ form in $r(\tau)$)**: for every
$\tau \in \mathbb{H}$,
$$j(\tau) = -\frac{(r(\tau)^{20} - 228 r(\tau)^{15} + 494 r(\tau)^{10} + 228 r(\tau)^5 + 1)^3}
  {r(\tau)^5 (r(\tau)^{10} + 11 r(\tau)^5 - 1)^5}.$$ -/
theorem j_eq_icosahedral_rogersRamanujan (τ : UpperHalfPlane) :
    TauCeti.ModularForm.j τ =
      -(rogersRamanujan τ ^ 20 - 228 * rogersRamanujan τ ^ 15 +
          494 * rogersRamanujan τ ^ 10 + 228 * rogersRamanujan τ ^ 5 + 1) ^ 3 /
        (rogersRamanujan τ ^ 5 *
          (rogersRamanujan τ ^ 10 + 11 * rogersRamanujan τ ^ 5 - 1) ^ 5) := by
  rw [j_eq_icosahedralRatC τ, icosahedralRatC_eq_deg60 (rogersRamanujan_ne_zero τ)]

end ModularForm

/-! ### Part 2: Branch Monotonicity, Antitonicity, and Radical Identification on `(0, 1)` -/

namespace Real

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Evaluation $H(261 + 125\sqrt{5}) = 1728$ of `Real.icosahedralRat` at the elliptic threshold
corresponding to $\tau = i$. -/
theorem icosahedralRat_at_threshold :
    icosahedralRat (261 + 125 * Real.sqrt 5) = 1728 := by
  set w : ℝ := 261 + 125 * Real.sqrt 5
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : w ^ 2 - 522 * w - 10004 = 0 := by
    dsimp only [w]; linear_combination 15625 * h5
  have hpoly : (w ^ 2 + 228 * w + 496) ^ 3 - 1728 * (w - 11) ^ 5 =
      (w ^ 2 - 522 * w - 10004) ^ 2 * (w ^ 2 + 4) := by ring
  rw [hquad] at hpoly
  have hw11 : (w - 11) ^ 5 ≠ 0 := pow_ne_zero 5 (by dsimp only [w]; linarith [Real.sqrt_nonneg 5])
  rw [icosahedralRat_def, div_eq_iff hw11]; linarith

private lemma hasDerivAt_icosahedralRat {w : ℝ} (hw : 11 < w) :
    HasDerivAt icosahedralRat
      ((w ^ 2 + 228 * w + 496) ^ 2 * (w ^ 2 - 522 * w - 10004) / (w - 11) ^ 6) w := by
  have hw11 : w - 11 ≠ 0 := sub_ne_zero.mpr hw.ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ (x ^ 2 + 228 * x + 496) ^ 3)
      (3 * (w ^ 2 + 228 * w + 496) ^ 2 * (2 * w + 228)) w := by
    have hq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 228 * x + 496) (2 * w + 228) w := by
      simpa [two_mul] using ((hasDerivAt_pow 2 w).add
        ((hasDerivAt_id w).const_mul 228)).add_const 496
    simpa [mul_assoc] using hq.fun_pow 3
  have hden : HasDerivAt (fun x : ℝ ↦ (x - 11) ^ 5) (5 * (w - 11) ^ 4) w := by
    simpa using ((hasDerivAt_id w).sub_const 11).fun_pow 5
  have hdiv := hnum.div hden (pow_ne_zero 5 hw11)
  rw [Pi.div_def, ← show icosahedralRat = _ from funext icosahedralRat_def] at hdiv
  exact hdiv.congr_deriv (by field_simp [hw11]; ring)

/-- Strict monotonicity of `Real.icosahedralRat` on $[261 + 125\sqrt{5}, \infty)$. -/
theorem strictMonoOn_icosahedralRat :
    StrictMonoOn icosahedralRat (Set.Ici (261 + 125 * Real.sqrt 5)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h11_lt : 11 < 261 + 125 * Real.sqrt 5 := by linarith [Real.sqrt_nonneg 5]
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · exact (hasDerivAt_icosahedralRat (h11_lt.trans_le hw)).continuousAt.continuousWithinAt
  · rw [interior_Ici, Set.mem_Ioi] at hw
    rw [(hasDerivAt_icosahedralRat (h11_lt.trans hw)).deriv]
    have hw_pos : 0 < w := by linarith
    have hq_pos : 0 < w ^ 2 - 522 * w - 10004 := by
      rw [show w ^ 2 - 522 * w - 10004 = (w - 261) ^ 2 - (125 * Real.sqrt 5) ^ 2 by
        linear_combination 15625 * h5, sub_pos]
      exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    exact div_pos (mul_pos (sq_pos_of_pos (by positivity)) hq_pos) (pow_pos (by linarith) 6)

/-- Strict antitonicity of `Real.icosahedralRat` on $(11, 261 + 125\sqrt{5}]$. -/
theorem strictAntiOn_icosahedralRat :
    StrictAntiOn icosahedralRat (Set.Ioc 11 (261 + 125 * Real.sqrt 5)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsqrt5_gt : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · exact (hasDerivAt_icosahedralRat hw.1).continuousAt.continuousWithinAt
  · rw [interior_Ioc, Set.mem_Ioo] at hw
    rw [(hasDerivAt_icosahedralRat hw.1).deriv]
    have hq_neg : w ^ 2 - 522 * w - 10004 < 0 := by
      have habs : |w - 261| < 125 * Real.sqrt 5 := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [show w ^ 2 - 522 * w - 10004 = (w - 261) ^ 2 - (125 * Real.sqrt 5) ^ 2 by
        linear_combination 15625 * h5, sub_lt_zero, ← sq_abs]
      exact pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (sq_pos_of_pos (by nlinarith)) hq_neg) (pow_pos (by linarith) 6)

private lemma qPochhammerInf_pow_five_anti {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : q₂ < 1)
    (hle : q₁ ≤ q₂) {r : ℕ} (hr : 0 < r) :
    0 < TauCeti.qPochhammerInf (q₂ ^ r) (q₂ ^ 5) ∧
      TauCeti.qPochhammerInf (q₂ ^ r) (q₂ ^ 5) ≤
        TauCeti.qPochhammerInf (q₁ ^ r) (q₁ ^ 5) := by
  have hq₂0 : 0 < q₂ := hq₁.trans_le hle
  have hnorm₁ : ‖q₁ ^ 5‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hq₁ 5)]
    exact pow_lt_one₀ hq₁.le (hle.trans_lt hq₂) (by decide)
  have hnorm₂ : ‖q₂ ^ 5‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hq₂0 5)]
    exact pow_lt_one₀ hq₂0.le hq₂ (by decide)
  have hnorm₂r : ‖q₂ ^ r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hq₂0 r)]
    exact pow_lt_one₀ hq₂0.le hq₂ hr.ne'
  have hpos_m : ∀ m : ℕ, 0 < TauCeti.qPochhammer (q₂ ^ r) (q₂ ^ 5) m := fun m ↦
    TauCeti.qPochhammer_pos (pow_lt_one₀ hq₂0.le hq₂ hr.ne') (pow_nonneg hq₂0.le 5)
      (pow_le_one₀ hq₂0.le hq₂.le) m
  have hle_m : ∀ m : ℕ,
      TauCeti.qPochhammer (q₂ ^ r) (q₂ ^ 5) m ≤ TauCeti.qPochhammer (q₁ ^ r) (q₁ ^ 5) m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
      have hp : q₂ ^ r * (q₂ ^ 5) ^ m < 1 :=
        (mul_le_of_le_one_right (pow_nonneg hq₂0.le r)
          (pow_le_one₀ (pow_nonneg hq₂0.le 5) (pow_le_one₀ hq₂0.le hq₂.le))).trans_lt
          (pow_lt_one₀ hq₂0.le hq₂ hr.ne')
      have hfac_le : 1 - q₂ ^ r * (q₂ ^ 5) ^ m ≤ 1 - q₁ ^ r * (q₁ ^ 5) ^ m :=
        sub_le_sub_left (mul_le_mul (pow_le_pow_left₀ hq₁.le hle r)
          (pow_le_pow_left₀ (pow_nonneg hq₁.le 5) (pow_le_pow_left₀ hq₁.le hle 5) m)
          (by positivity) (by positivity)) 1
      exact mul_le_mul ih hfac_le (by linarith) ((hpos_m m).le.trans ih)
  have hlim₁ := TauCeti.tendsto_qPochhammer hnorm₁ (q₁ ^ r)
  have hlim₂ := TauCeti.tendsto_qPochhammer hnorm₂ (q₂ ^ r)
  have hnn : 0 ≤ TauCeti.qPochhammerInf (q₂ ^ r) (q₂ ^ 5) :=
    ge_of_tendsto hlim₂ (Filter.Eventually.of_forall fun m ↦ (hpos_m m).le)
  have hne : TauCeti.qPochhammerInf (q₂ ^ r) (q₂ ^ 5) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm₂ hnorm₂r
  exact ⟨lt_of_le_of_ne hnn hne.symm, le_of_tendsto_of_tendsto hlim₂ hlim₁
    (Filter.Eventually.of_forall hle_m)⟩

/-- Strict antitonicity of $q \mapsto R(q)^{-5} - R(q)^5$ on $(0, 1)$. -/
theorem strictAntiOn_inv_rogersRamanujanCF_pow_five_sub :
    StrictAntiOn (fun q : ℝ ↦ (rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5)
      (Set.Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt; dsimp only
  let P : ℝ → ℝ := fun q ↦
    TauCeti.qPochhammerInf (q ^ 1) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 5) *
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 5) * TauCeti.qPochhammerInf (q ^ 4) (q ^ 5)
  have hw_eq : ∀ {q : ℝ}, q ∈ Set.Ioo 0 1 →
      (rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5 = 11 + q⁻¹ * P q ^ 6 := by
    intro q hq
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq.1]; exact hq.2
    have hnorm5 : ‖q ^ 5‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hnorm (by decide)
    have hq5_ne : TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm5 hnorm5
    have hm5' : TauCeti.qPochhammerInf q q = P q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) := by
      dsimp only [P]
      rw [QSeries.qPochhammerInf_eq_mul_mod5 q hnorm, pow_one, ← sq, ← pow_succ' q 2,
        ← pow_succ' q 3, ← pow_succ' q 4]
    have hsub := inv_rogersRamanujanCF_pow_five_sub hq.1.ne' (by rw [abs_of_pos hq.1]; exact hq.2)
    rw [hm5', mul_pow, show P q ^ 6 * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6 /
      (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) = q⁻¹ * P q ^ 6 by
      field_simp [hq.1.ne', hq5_ne]] at hsub
    linarith
  obtain ⟨hp1_pos, hp1_le⟩ := qPochhammerInf_pow_five_anti hq₁.1 hq₂.2 hlt.le one_pos
  obtain ⟨hp2_pos, hp2_le⟩ := qPochhammerInf_pow_five_anti hq₁.1 hq₂.2 hlt.le two_pos
  obtain ⟨hp3_pos, hp3_le⟩ := qPochhammerInf_pow_five_anti hq₁.1 hq₂.2 hlt.le (by decide : 0 < 3)
  obtain ⟨hp4_pos, hp4_le⟩ := qPochhammerInf_pow_five_anti hq₁.1 hq₂.2 hlt.le (by decide : 0 < 4)
  have hP2_pos : 0 < P q₂ := mul_pos (mul_pos (mul_pos hp1_pos hp2_pos) hp3_pos) hp4_pos
  have hp1_1 : 0 ≤ TauCeti.qPochhammerInf (q₁ ^ 1) (q₁ ^ 5) := hp1_pos.le.trans hp1_le
  have hp2_1 : 0 ≤ TauCeti.qPochhammerInf (q₁ ^ 2) (q₁ ^ 5) := hp2_pos.le.trans hp2_le
  have hp3_1 : 0 ≤ TauCeti.qPochhammerInf (q₁ ^ 3) (q₁ ^ 5) := hp3_pos.le.trans hp3_le
  have hP_le : P q₂ ≤ P q₁ := by
    dsimp only [P]
    exact mul_le_mul (mul_le_mul (mul_le_mul hp1_le hp2_le hp2_pos.le hp1_1) hp3_le hp3_pos.le
      (mul_nonneg hp1_1 hp2_1)) hp4_le hp4_pos.le (mul_nonneg (mul_nonneg hp1_1 hp2_1) hp3_1)
  have hP6_le : P q₂ ^ 6 ≤ P q₁ ^ 6 := pow_le_pow_left₀ hP2_pos.le hP_le 6
  have hP1_6_pos : 0 < P q₁ ^ 6 := lt_of_lt_of_le (pow_pos hP2_pos 6) hP6_le
  rw [hw_eq hq₁, hw_eq hq₂]
  have hmul_le : q₂⁻¹ * P q₂ ^ 6 ≤ q₂⁻¹ * P q₁ ^ 6 :=
    mul_le_mul_of_nonneg_left hP6_le (inv_pos.mpr hq₂.1).le
  have hmul_lt : q₂⁻¹ * P q₁ ^ 6 < q₁⁻¹ * P q₁ ^ 6 :=
    mul_lt_mul_of_pos_right (inv_strictAnti₀ hq₁.1 hlt) hP1_6_pos
  linarith

/-- Strict monotonicity of `Real.rogersRamanujanCF` on $(0, 1)$. -/
theorem strictMonoOn_rogersRamanujanCF :
    StrictMonoOn rogersRamanujanCF (Set.Ioo 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have hw := strictAntiOn_inv_rogersRamanujanCF_pow_five_sub hq₁ hq₂ hlt
  dsimp only at hw
  have hr₂ : 0 < rogersRamanujanCF q₂ := rogersRamanujanCF_pos hq₂.1 hq₂.2
  by_contra hnot; push Not at hnot
  have hp5 : rogersRamanujanCF q₂ ^ 5 ≤ rogersRamanujanCF q₁ ^ 5 :=
    pow_le_pow_left₀ hr₂.le hnot 5
  have hinv : (rogersRamanujanCF q₁ ^ 5)⁻¹ ≤ (rogersRamanujanCF q₂ ^ 5)⁻¹ :=
    inv_anti₀ (pow_pos hr₂ 5) hp5
  linarith

/-- Evaluation $R(e^{-2\pi})^{-5} - R(e^{-2\pi})^5 = 261 + 125\sqrt{5}$ at $q = e^{-2\pi}$. -/
theorem inv_rogersRamanujanCF_pow_five_sub_exp_neg_two_pi :
    (rogersRamanujanCF (Real.exp (-2 * Real.pi)) ^ 5)⁻¹ -
        rogersRamanujanCF (Real.exp (-2 * Real.pi)) ^ 5 =
      261 + 125 * Real.sqrt 5 := by
  set R : ℝ := rogersRamanujanCF (Real.exp (-2 * Real.pi))
  have hR_pos : 0 < R := rogersRamanujanCF_pos (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hR_val : R = Real.sqrt ((5 + Real.sqrt 5) / 2) - (Real.sqrt 5 + 1) / 2 :=
    rogersRamanujanCF_exp_neg_two_pi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq : (R + (Real.sqrt 5 + 1) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 := by
    rw [show R + (Real.sqrt 5 + 1) / 2 = Real.sqrt ((5 + Real.sqrt 5) / 2) by linarith]
    exact Real.sq_sqrt (by positivity)
  have hquad : 1 - R ^ 2 = (1 + Real.sqrt 5) * R := by linear_combination -hsq + (1 / 4 : ℝ) * h5
  have hs : R⁻¹ - R = 1 + Real.sqrt 5 := by
    rw [show R⁻¹ - R = (1 - R ^ 2) / R by field_simp [hR_pos.ne'], hquad,
      mul_div_cancel_right₀ _ hR_pos.ne']
  rw [inv_pow_five_sub_eq_poly hR_pos.ne', hs]
  linear_combination (Real.sqrt 5 ^ 3 + 5 * Real.sqrt 5 ^ 2 + 20 * Real.sqrt 5 + 50) * h5

private lemma rogersRamanujanCF_pow_five_eq_sqrt_of_w {q a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (ha0 : 0 < a) (hw : (rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5 = 2 * a) :
    rogersRamanujanCF q ^ 5 = Real.sqrt (a ^ 2 + 1) - a := by
  set X : ℝ := rogersRamanujanCF q ^ 5
  have hX : 0 < X := pow_pos (rogersRamanujanCF_pos hq0 hq1) 5
  have hmul := congrArg (· * X) hw
  simp only [sub_mul, inv_mul_cancel₀ hX.ne'] at hmul
  have hsqrt : Real.sqrt (a ^ 2 + 1) = X + a := by
    rw [← show (X + a) ^ 2 = a ^ 2 + 1 by nlinarith, Real.sqrt_sq (by linarith : 0 ≤ X + a)]
  linarith

private lemma icosahedralRat_w_eq_of_j {r a : ℝ} (hr0 : 0 < r)
    (hj : ∀ h : 0 < (Complex.I * (Real.sqrt (r / 4) : ℂ)).im,
      TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt (r / 4), h⟩ =
        (icosahedralRat (2 * a) : ℂ)) :
    let q := Real.exp (-Real.pi * Real.sqrt r)
    icosahedralRat ((rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5) =
      icosahedralRat (2 * a) := by
  intro q
  set y : ℝ := Real.sqrt (r / 4)
  have hy : 0 < y := Real.sqrt_pos.mpr (by positivity)
  have him : 0 < (Complex.I * (y : ℂ)).im := by simp [hy]
  have h2y : -2 * Real.pi * y = -Real.pi * Real.sqrt r := by
    dsimp only [y]; rw [Real.sqrt_div hr0.le, sqrt_four_eq_two]; ring
  have hj_eq := ModularForm.j_eq_icosahedralRatC ⟨Complex.I * (y : ℂ), him⟩
  dsimp only at hj_eq
  rw [hj him, ModularForm.rogersRamanujan_imagAxis hy, h2y] at hj_eq
  set w : ℝ := (rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5
  rw [show ((rogersRamanujanCF q : ℂ) ^ 5)⁻¹ - (rogersRamanujanCF q : ℂ) ^ 5 = (w : ℂ) by
    dsimp only [w]; push_cast; rfl, ModularForm.icosahedralRatC_ofReal] at hj_eq
  exact Complex.ofReal_injective hj_eq.symm

/-- **Singular-modulus radical evaluation of $R(e^{-\pi\sqrt{r}})^5$ for $r > 4$**: if
$j(i\sqrt{r / 4}) = H(2 a)$ with $a \ge (261 + 125\sqrt{5}) / 2$, then
$R(e^{-\pi\sqrt{r}})^5 = \sqrt{a^2 + 1} - a$. -/
theorem rogersRamanujanCF_pow_five_eq_of_j_of_four_lt {r a : ℝ} (hr : 4 < r)
    (ha : (261 + 125 * Real.sqrt 5) / 2 ≤ a)
    (hj : ∀ h : 0 < (Complex.I * (Real.sqrt (r / 4) : ℂ)).im,
      TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt (r / 4), h⟩ =
        (icosahedralRat (2 * a) : ℂ)) :
    rogersRamanujanCF (Real.exp (-Real.pi * Real.sqrt r)) ^ 5 = Real.sqrt (a ^ 2 + 1) - a := by
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt r)
  set q₀ : ℝ := Real.exp (-2 * Real.pi)
  have hsqrt_gt : 2 < Real.sqrt r := by
    rw [← sqrt_four_eq_two]; exact Real.sqrt_lt_sqrt (by norm_num) hr
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_q0 : q < q₀ := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hq0_lt_1 : q₀ < 1 := Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hq_lt_1 : q < 1 := hq_lt_q0.trans hq0_lt_1
  set w : ℝ := (rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5
  have hw_gt : 261 + 125 * Real.sqrt 5 < w := by
    rw [← inv_rogersRamanujanCF_pow_five_sub_exp_neg_two_pi]
    exact strictAntiOn_inv_rogersRamanujanCF_pow_five_sub ⟨hq_pos, hq_lt_1⟩
      ⟨Real.exp_pos _, hq0_lt_1⟩ hq_lt_q0
  have hH := icosahedralRat_w_eq_of_j (by linarith : 0 < r) hj
  have hw_eq : w = 2 * a := strictMonoOn_icosahedralRat.injOn (Set.mem_Ici.mpr hw_gt.le)
    (Set.mem_Ici.mpr (by linarith)) hH
  exact rogersRamanujanCF_pow_five_eq_sqrt_of_w hq_pos hq_lt_1
    (lt_of_lt_of_le (by positivity) ha) hw_eq

/-- **Singular-modulus radical evaluation of $R(e^{-\pi\sqrt{r}})^5$ for $0 < r < 4$**: if
$j(i\sqrt{r / 4}) = H(2 a)$ with $11 / 2 < a \le (261 + 125\sqrt{5}) / 2$, then
$R(e^{-\pi\sqrt{r}})^5 = \sqrt{a^2 + 1} - a$. -/
theorem rogersRamanujanCF_pow_five_eq_of_j_of_lt_four {r a : ℝ} (hr0 : 0 < r) (hr4 : r < 4)
    (ha_lo : 11 / 2 < a) (ha_hi : a ≤ (261 + 125 * Real.sqrt 5) / 2)
    (hj : ∀ h : 0 < (Complex.I * (Real.sqrt (r / 4) : ℂ)).im,
      TauCeti.ModularForm.j ⟨Complex.I * Real.sqrt (r / 4), h⟩ =
        (icosahedralRat (2 * a) : ℂ)) :
    rogersRamanujanCF (Real.exp (-Real.pi * Real.sqrt r)) ^ 5 = Real.sqrt (a ^ 2 + 1) - a := by
  set q : ℝ := Real.exp (-Real.pi * Real.sqrt r)
  set q₀ : ℝ := Real.exp (-2 * Real.pi)
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hsqrt_lt : Real.sqrt r < 2 := by
    rw [← sqrt_four_eq_two]; exact Real.sqrt_lt_sqrt hr0.le hr4
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt_1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq0_lt_q : q₀ < q := Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  set w : ℝ := (rogersRamanujanCF q ^ 5)⁻¹ - rogersRamanujanCF q ^ 5
  have hw_lt : w < 261 + 125 * Real.sqrt 5 := by
    rw [← inv_rogersRamanujanCF_pow_five_sub_exp_neg_two_pi]
    exact strictAntiOn_inv_rogersRamanujanCF_pow_five_sub
      ⟨Real.exp_pos _, hq0_lt_q.trans hq_lt_1⟩ ⟨hq_pos, hq_lt_1⟩ hq0_lt_q
  have hw_gt_11 : 11 < w := by
    have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq_pos]; exact hq_lt_1
    have hnorm5 : ‖q ^ 5‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hnorm (by decide)
    have hsub := inv_rogersRamanujanCF_pow_five_sub hq_pos.ne'
      (by rw [abs_of_pos hq_pos]; exact hq_lt_1)
    have hquot_pos : 0 < TauCeti.qPochhammerInf q q ^ 6 /
        (q * TauCeti.qPochhammerInf (q ^ 5) (q ^ 5) ^ 6) :=
      div_pos (Even.pow_pos ⟨3, rfl⟩ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm hnorm))
        (mul_pos hq_pos (Even.pow_pos ⟨3, rfl⟩
          (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hnorm5 hnorm5)))
    dsimp only [w]; linarith
  have hH := icosahedralRat_w_eq_of_j hr0 hj
  have hw_eq : w = 2 * a :=
    strictAntiOn_icosahedralRat.injOn ⟨hw_gt_11, hw_lt.le⟩ ⟨by linarith, by linarith⟩ hH
  exact rogersRamanujanCF_pow_five_eq_sqrt_of_w hq_pos hq_lt_1 (by linarith) hw_eq

/-! ### Part 3: Ramanujan's Second-Letter Evaluation of $R(e^{-2\pi\sqrt{5}})$ -/

/-- **Ramanujan's Evaluation of $R(e^{-2\pi\sqrt{5}})$**:
$$R(e^{-2\pi\sqrt{5}}) =
  \frac{\sqrt{5}}{1 + \left(5^{3/4} \left(\frac{\sqrt{5} - 1}{2}\right)^{5/2} - 1\right)^{1/5}}
  - \frac{\sqrt{5} + 1}{2}.$$ -/
theorem rogersRamanujanCF_exp_neg_two_pi_sqrt_five :
    rogersRamanujanCF (Real.exp (-2 * Real.pi * Real.sqrt 5)) =
      Real.sqrt 5 /
          (1 + ((5 : ℝ) ^ ((3 : ℝ) / 4) * ((Real.sqrt 5 - 1) / 2) ^ ((5 : ℝ) / 2) - 1) ^
            ((1 : ℝ) / 5)) -
        (Real.sqrt 5 + 1) / 2 := by
  -- Step 1: Set `τ₁ = i / √5`, `τ₂ = i √5 = 5 τ₁ = S • τ₁` and evaluate `(u^5)⁻¹ - 11 - u^5`
  -- via the Dedekind-eta fifth-power identity and `η(τ₁)^2 = √5 η(τ₂)^2`.
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5c : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast h5
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by nlinarith
  have hne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt5_pos.ne'
  set y₁ : ℝ := 1 / Real.sqrt 5
  have hy₁ : 0 < y₁ := by positivity
  let τ₁ : UpperHalfPlane := ⟨Complex.I * (y₁ : ℂ), by simp [hy₁]⟩
  let τ₂ : UpperHalfPlane := ⟨Complex.I * (Real.sqrt 5 : ℂ), by simp [hsqrt5_pos]⟩
  have h5τ₁ : 5 * (τ₁ : ℂ) = (τ₂ : ℂ) := by
    change 5 * (Complex.I * ((1 / Real.sqrt 5 : ℝ) : ℂ)) = Complex.I * (Real.sqrt 5 : ℂ)
    push_cast; apply mul_right_cancel₀ hne
    calc 5 * (Complex.I * (1 / (Real.sqrt 5 : ℂ))) * (Real.sqrt 5 : ℂ)
        = 5 * Complex.I := by field_simp [hne]
      _ = Complex.I * (Real.sqrt 5 : ℂ) ^ 2 := by rw [h5c]; ring
      _ = Complex.I * (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) := by ring
  have hneg_inv : -1 / (τ₂ : ℂ) = (τ₁ : ℂ) := by
    change -1 / (Complex.I * (Real.sqrt 5 : ℂ)) = Complex.I * ((1 / Real.sqrt 5 : ℝ) : ℂ)
    push_cast; apply mul_right_cancel₀ (mul_ne_zero Complex.I_ne_zero hne)
    rw [div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero hne)]
    exact Complex.I_sq.symm.trans (by field_simp [hne])
  have hS_τ₁ : ModularGroup.S • τ₁ = τ₂ := by
    apply UpperHalfPlane.ext; rw [ModularGroup.coe_S_smul]
    change -1 / (Complex.I * ((1 / Real.sqrt 5 : ℝ) : ℂ)) = Complex.I * (Real.sqrt 5 : ℂ)
    push_cast
    rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero (one_div_ne_zero hne))]
    exact Complex.I_sq.symm.trans (by field_simp [hne])
  set u : ℝ := rogersRamanujanCF (Real.exp (-2 * Real.pi * y₁))
  set v : ℝ := rogersRamanujanCF (Real.exp (-2 * Real.pi * Real.sqrt 5))
  have hu_pos : 0 < u := rogersRamanujanCF_pos (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hu_im : ModularForm.rogersRamanujan τ₁ = (u : ℂ) :=
    ModularForm.rogersRamanujan_imagAxis hy₁
  have hv_im : ModularForm.rogersRamanujan τ₂ = (v : ℂ) :=
    ModularForm.rogersRamanujan_imagAxis hsqrt5_pos
  have heta_sq : ModularForm.eta (τ₁ : ℂ) ^ 2 =
      (Real.sqrt 5 : ℂ) * ModularForm.eta (τ₂ : ℂ) ^ 2 := by
    have hsq := TauCeti.ModularForm.eta_neg_one_div_sq τ₂.im_pos
    rw [hneg_inv, show -Complex.I * (τ₂ : ℂ) = (Real.sqrt 5 : ℂ) by
      change -Complex.I * (Complex.I * (Real.sqrt 5 : ℂ)) = (Real.sqrt 5 : ℂ)
      rw [show -Complex.I * (Complex.I * (Real.sqrt 5 : ℂ)) =
        -(Complex.I * Complex.I) * (Real.sqrt 5 : ℂ) by ring, Complex.I_mul_I]; ring] at hsq
    exact hsq
  have heta_ne : ModularForm.eta (τ₂ : ℂ) ≠ 0 := ModularForm.eta_ne_zero τ₂.im_pos
  have hu5_eta : (u ^ 5)⁻¹ - 11 - u ^ 5 = 5 * Real.sqrt 5 := by
    have hsub := ModularForm.inv_rogersRamanujan_pow_five_sub τ₁
    rw [hu_im, h5τ₁] at hsub
    have hdiv_sq : (ModularForm.eta (τ₁ : ℂ) / ModularForm.eta (τ₂ : ℂ)) ^ 2 =
        (Real.sqrt 5 : ℂ) := by
      rw [div_pow, heta_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 heta_ne)]
    rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hdiv_sq,
      show (Real.sqrt 5 : ℂ) ^ 3 = ((5 * Real.sqrt 5 : ℝ) : ℂ) by
        push_cast; linear_combination (Real.sqrt 5 : ℂ) * h5c] at hsub
    exact Complex.ofReal_injective (by simpa using hsub)
  -- Step 2: Solve `(u^5)⁻¹ - u^5 = 2 φ^5` for `u / φ = (5^(3/4) ψ^(5/2) - 1)^(1/5)`.
  set φ : ℝ := (Real.sqrt 5 + 1) / 2
  set ψ : ℝ := (Real.sqrt 5 - 1) / 2
  have hφ_pos : 0 < φ := by positivity
  have hψ_pos : 0 < ψ := by dsimp only [ψ]; linarith
  have hφψ : φ * ψ = 1 := by dsimp only [φ, ψ]; linear_combination (1 / 4 : ℝ) * h5
  have h2φ5 : 2 * φ ^ 5 = 11 + 5 * Real.sqrt 5 := by
    dsimp only [φ]
    linear_combination
      ((Real.sqrt 5 ^ 3 + 5 * Real.sqrt 5 ^ 2 + 15 * Real.sqrt 5 + 35) / 16) * h5
  have hφ10 : φ ^ 10 + 1 = 5 * Real.sqrt 5 * φ ^ 5 := by
    have hsum5 : φ ^ 5 + ψ ^ 5 = 5 * Real.sqrt 5 := by
      dsimp only [φ, ψ]; linear_combination ((Real.sqrt 5 ^ 3 + 15 * Real.sqrt 5) / 16) * h5
    calc φ ^ 10 + 1 = φ ^ 10 + (φ * ψ) ^ 5 := by rw [hφψ, one_pow]
      _ = φ ^ 5 * (φ ^ 5 + ψ ^ 5) := by ring
      _ = 5 * Real.sqrt 5 * φ ^ 5 := by rw [hsum5]; ring
  have hu_quad : (u ^ 5 + φ ^ 5) ^ 2 = 5 * Real.sqrt 5 * φ ^ 5 := by
    have hmul := congrArg (· * u ^ 5) (show (u ^ 5)⁻¹ - u ^ 5 = 2 * φ ^ 5 by linarith)
    simp only [sub_mul, inv_mul_cancel₀ (pow_ne_zero 5 hu_pos.ne')] at hmul
    nlinarith [hφ10]
  set K : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 4) * ψ ^ ((5 : ℝ) / 2)
  have h5_rpow : ((5 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = 5 * Real.sqrt 5 := by
    have hstep1 : ((5 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 = (5 : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]; congr 1; norm_num
    have hstep2 : ((5 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (5 * Real.sqrt 5) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
        show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by push_cast; norm_num, Real.rpow_natCast]
      linear_combination -25 * h5
    rw [hstep1]; exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hstep2
  have hψ_rpow : (ψ ^ ((5 : ℝ) / 2)) ^ 2 = ψ ^ 5 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hψ_pos.le,
      show ((5 : ℝ) / 2) * (2 : ℕ) = (5 : ℕ) by push_cast; norm_num, Real.rpow_natCast]
  have hK_sq : (φ ^ 5 * K) ^ 2 = 5 * Real.sqrt 5 * φ ^ 5 := by
    dsimp only [K]
    calc (φ ^ 5 * ((5 : ℝ) ^ ((3 : ℝ) / 4) * ψ ^ ((5 : ℝ) / 2))) ^ 2
        = φ ^ 10 * ((5 : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 * (ψ ^ ((5 : ℝ) / 2)) ^ 2 := by ring
      _ = φ ^ 10 * (5 * Real.sqrt 5) * ψ ^ 5 := by rw [h5_rpow, hψ_rpow]
      _ = 5 * Real.sqrt 5 * φ ^ 5 * (φ * ψ) ^ 5 := by ring
      _ = 5 * Real.sqrt 5 * φ ^ 5 := by rw [hφψ, one_pow, mul_one]
  have hu5_eq : u ^ 5 + φ ^ 5 = φ ^ 5 * K :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (hu_quad.trans hK_sq.symm)
  have hu_div_pow : (u / φ) ^ 5 = K - 1 := by
    rw [div_pow, eq_sub_iff_add_eq, div_add_one (pow_ne_zero 5 hφ_pos.ne'),
      div_eq_iff (pow_ne_zero 5 hφ_pos.ne'), mul_comm]; exact hu5_eq
  have hK1_pos : 0 < K - 1 := by rw [← hu_div_pow]; positivity
  set c : ℝ := (K - 1) ^ ((1 : ℝ) / 5)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hK1_pos _
  have hu_div : u / φ = c := by
    have hc5 : c ^ 5 = K - 1 := by
      dsimp only [c]
      rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hK1_pos.le,
        show ((1 : ℝ) / 5) * (5 : ℕ) = 1 by push_cast; norm_num, Real.rpow_one]
    exact (pow_left_inj₀ (by positivity) hc_pos.le (by decide : 5 ≠ 0)).mp
      (hu_div_pow.trans hc5.symm)
  -- Step 3: Apply the modular `S`-transformation `v = (1 - φ u) / (φ + u)` to simplify `v`.
  have hS := ModularForm.rogersRamanujan_S_smul τ₁
  rw [hS_τ₁, hv_im, hu_im] at hS
  have hv_eq : v = (1 - φ * u) / (φ + u) := by
    rw [show (((1 + Real.sqrt 5) / 2 : ℂ) + (u : ℂ)) = ((φ + u : ℝ) : ℂ) by
      dsimp only [φ]; push_cast; ring,
      show (1 - ((1 + Real.sqrt 5) / 2 : ℂ) * (u : ℂ)) = ((1 - φ * u : ℝ) : ℂ) by
      dsimp only [φ]; push_cast; ring, ← Complex.ofReal_div] at hS
    exact Complex.ofReal_injective hS
  have hφ_id : Real.sqrt 5 * φ - φ ^ 2 = 1 := by
    dsimp only [φ]; linear_combination (1 / 4 : ℝ) * h5
  change v = Real.sqrt 5 / (1 + c) - φ
  rw [hv_eq, ← hu_div]
  have h1u : 1 + u / φ ≠ 0 := by positivity
  have hφu : φ + u ≠ 0 := by positivity
  field_simp [hφ_pos.ne', h1u, hφu]
  linear_combination -hφ_id * φ + ((Real.sqrt 5 - 1) / 8) * h5

end Real
