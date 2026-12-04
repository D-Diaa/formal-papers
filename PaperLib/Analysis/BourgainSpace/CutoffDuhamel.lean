/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.SchurTest
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# One-dimensional temporal cutoff Duhamel primitive estimate

This file formalizes the fundamental one-dimensional temporal cutoff Duhamel primitive estimate of
Ginibre (1996) on Mathlib's Bessel-potential spaces `H^{s}(ℝ) = BesselPotentialSpace ℝ ℂ s 2`,
together with sharpness counterexamples showing that the operator norm cannot in general be bounded
by `1`.

Given a compactly supported smooth cutoff `θ : 𝓢(ℝ, ℂ)` and a time scale `0 < T ≤ 1`, the temporal
cutoff primitive operator sends a Schwartz function `g : 𝓢(ℝ, ℂ)` to the smooth compactly supported
function `t ↦ θ (t / T) * ∫ s in (0 : ℝ)..t, g s`. For exponents `-1 / 2 < b' ≤ 0` and
`0 ≤ b ≤ b' + 1`, this operator extends uniquely to a bounded linear map `H^{b'}(ℝ) →L[ℂ] H^{b}(ℝ)`
whose operator norm is bounded by `C * T ^ (1 - (b - b'))`, with `C > 0` independent of
`T ∈ (0, 1]`.

## Main declarations

* `MeasureTheory.cutoffPrimitiveFun`: the pointwise temporal cutoff primitive
  `t ↦ θ (t / T) * ∫ s in (0 : ℝ)..t, g s`.
* `MeasureTheory.cutoffPrimitiveSchwartz`: the cutoff primitive of a Schwartz function as a
  compactly supported Schwartz function in `𝓢(ℝ, ℂ)`.
* `MeasureTheory.exists_const_bessel_vs_angBracket`: pointwise equivalence of the Bessel weight
  `(1 + τ ^ 2) ^ (s / 2)` and the angular bracket `(1 + |2 * π * τ|) ^ s` for all `s : ℝ`.
* `MeasureTheory.cutoffPrimitiveCLM`: the bounded extension `H^{b'}(ℝ) →L[ℂ] H^{b}(ℝ)` of the
  temporal cutoff primitive operator for `-1 / 2 < b' ≤ 0`, `0 ≤ b ≤ b' + 1`, and `0 < T ≤ 1`.
* `MeasureTheory.cutoffPrimitiveCLM_toBesselPotentialSpaceCLM`: agreement of `cutoffPrimitiveCLM`
  with `cutoffPrimitiveSchwartz` on Schwartz functions.
* `MeasureTheory.exists_norm_cutoffPrimitiveCLM_le`: Ginibre's uniform-in-`T` bound
  `‖cutoffPrimitiveCLM ...‖ ≤ C * T ^ (1 - (b - b'))`.
* `MeasureTheory.exists_admissible_cutoff_not_norm_le_one`: an explicit admissible cutoff `θ` and
  `g ∈ H^{0}(ℝ)` at `b = b' = 0`, `T = 1` with `‖cutoffPrimitiveCLM ... g‖ > 1 * ‖g‖`.
* `MeasureTheory.not_norm_cutoffPrimitive_angH1_le_one`: for every compactly supported `θ` with
  `θ = 1` on `[-1, 1]` and every `T > 0`, there exists `g : 𝓢(ℝ, ℂ)` whose angular `H¹` norm of
  the cutoff primitive strictly exceeds the `L²` norm of `g`.
-/

public section

noncomputable section

open FourierTransform MeasureTheory Real Set
open scoped BesselPotentialSpace ContDiff ENNReal LineDeriv Pointwise SchwartzMap Topology

namespace MeasureTheory

/-! ### Pointwise and Schwartz cutoff primitive -/

/-- The temporal cutoff Duhamel primitive of a function `g : ℝ → ℂ` with cutoff `θ : 𝓢(ℝ, ℂ)` at
time scale `T : ℝ`, given by `t ↦ θ (t / T) * ∫ s in (0 : ℝ)..t, g s`. -/
def cutoffPrimitiveFun (θ : 𝓢(ℝ, ℂ)) (T : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  θ (t / T) * ∫ s in (0 : ℝ)..t, g s

theorem cutoffPrimitiveFun_def (θ : 𝓢(ℝ, ℂ)) (T : ℝ) (g : ℝ → ℂ) :
    cutoffPrimitiveFun θ T g = fun t ↦ θ (t / T) * ∫ s in (0 : ℝ)..t, g s := by rfl

@[simp, grind =] theorem cutoffPrimitiveFun_apply (θ : 𝓢(ℝ, ℂ)) (T : ℝ) (g : ℝ → ℂ) (t : ℝ) :
    cutoffPrimitiveFun θ T g t = θ (t / T) * ∫ s in (0 : ℝ)..t, g s := by rfl

theorem cutoffPrimitiveFun_zero (θ : 𝓢(ℝ, ℂ)) (T : ℝ) (g : ℝ → ℂ) :
    cutoffPrimitiveFun θ T g 0 = 0 := by simp [cutoffPrimitiveFun]

private theorem contDiff_intervalIntegral_schwartz (g : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 t)
      (g.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) g.continuous.continuousAt
  refine contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
  rw [show deriv (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s) = g from funext fun t ↦ (hd t).deriv]
  exact g.smooth ⊤

private theorem hasCompactSupport_div_const {θ : 𝓢(ℝ, ℂ)} (hθ : HasCompactSupport θ) {T : ℝ}
    (hT₀ : 0 < T) : HasCompactSupport (fun t : ℝ ↦ θ (t / T)) := by
  simpa only [div_eq_inv_mul, ← smul_eq_mul] using hθ.comp_smul (inv_ne_zero hT₀.ne')

/-- For a compactly supported cutoff `θ : 𝓢(ℝ, ℂ)` and `T > 0`, the temporal cutoff primitive of a
Schwartz function `g : 𝓢(ℝ, ℂ)` is smooth and compactly supported, hence a Schwartz function. -/
def cutoffPrimitiveSchwartz (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ) {T : ℝ} (hT₀ : 0 < T)
    (g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (hasCompactSupport_div_const hθ hT₀).mul_right.toSchwartzMap
    (((θ.smooth ⊤).comp (contDiff_id.div_const T)).mul (contDiff_intervalIntegral_schwartz g))

@[simp, grind =] theorem cutoffPrimitiveSchwartz_apply (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ)
    {T : ℝ} (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    cutoffPrimitiveSchwartz θ hθ hT₀ g t = cutoffPrimitiveFun θ T g t := by rfl

theorem hasCompactSupport_cutoffPrimitiveSchwartz (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ)
    {T : ℝ} (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ)) :
    HasCompactSupport (cutoffPrimitiveSchwartz θ hθ hT₀ g : ℝ → ℂ) :=
  (hasCompactSupport_div_const hθ hT₀).mul_right

@[simp] theorem cutoffPrimitiveSchwartz_add (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ) {T : ℝ}
    (hT₀ : 0 < T) (g₁ g₂ : 𝓢(ℝ, ℂ)) :
    cutoffPrimitiveSchwartz θ hθ hT₀ (g₁ + g₂) =
      cutoffPrimitiveSchwartz θ hθ hT₀ g₁ + cutoffPrimitiveSchwartz θ hθ hT₀ g₂ := by
  ext t; simp only [cutoffPrimitiveSchwartz_apply, cutoffPrimitiveFun_apply, add_apply]
  rw [intervalIntegral.integral_add (g₁.continuous.intervalIntegrable 0 t)
    (g₂.continuous.intervalIntegrable 0 t), mul_add]

@[simp] theorem cutoffPrimitiveSchwartz_smul (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ) {T : ℝ}
    (hT₀ : 0 < T) (c : ℂ) (g : 𝓢(ℝ, ℂ)) :
    cutoffPrimitiveSchwartz θ hθ hT₀ (c • g) = c • cutoffPrimitiveSchwartz θ hθ hT₀ g := by
  ext t
  simp only [cutoffPrimitiveSchwartz_apply, cutoffPrimitiveFun_apply, smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]; ring

/-! ### Weight comparison between Bessel and angular brackets -/

/-- Pointwise equivalence between Mathlib's Bessel weight `(1 + τ ^ 2) ^ (s / 2)` and the angular
bracket `(1 + |2 * π * τ|) ^ s` for every real order `s : ℝ`. -/
theorem exists_const_bessel_vs_angBracket (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ τ : ℝ,
      c₁ * (1 + τ ^ 2) ^ (s / 2) ≤ (1 + |2 * π * τ|) ^ s ∧
        (1 + |2 * π * τ|) ^ s ≤ c₂ * (1 + τ ^ 2) ^ (s / 2) := by
  set K : ℝ := 8 * π ^ 2; have hKpos : 0 < K := by positivity
  have hlow (τ : ℝ) : 1 + τ ^ 2 ≤ (1 + |2 * π * τ|) ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), ← sq_abs τ]
    have : |τ| ≤ 2 * π * |τ| := le_mul_of_one_le_left (abs_nonneg τ) (by linarith [pi_gt_three])
    nlinarith [abs_nonneg τ]
  have hhigh (τ : ℝ) : (1 + |2 * π * τ|) ^ 2 ≤ K * (1 + τ ^ 2) := by
    have h1 : (1 + |2 * π * τ|) ^ 2 ≤ 2 * (1 + (2 * π * τ) ^ 2) := by
      rw [← sq_abs (2 * π * τ)]; nlinarith [sq_nonneg (1 - |2 * π * τ|)]
    change (1 + |2 * π * τ|) ^ 2 ≤ 8 * π ^ 2 * (1 + τ ^ 2); nlinarith [pi_gt_three]
  have hpow (τ : ℝ) : (1 + |2 * π * τ|) ^ s = ((1 + |2 * π * τ|) ^ 2) ^ (s / 2) := by
    rw [← rpow_natCast (1 + |2 * π * τ|) 2, ← rpow_mul (by positivity)]; congr 1; push_cast; ring
  rcases le_or_gt 0 s with hs | hs
  · refine ⟨1, K ^ (s / 2), zero_lt_one, rpow_pos_of_pos hKpos _, fun τ ↦ ?_⟩
    rw [one_mul, hpow]
    exact ⟨rpow_le_rpow (by positivity) (hlow τ) (by linarith),
      (rpow_le_rpow (by positivity) (hhigh τ) (by linarith)).trans_eq
        (mul_rpow hKpos.le (by positivity))⟩
  · refine ⟨K ^ (s / 2), 1, rpow_pos_of_pos hKpos _, zero_lt_one, fun τ ↦ ?_⟩
    rw [one_mul, hpow]
    exact ⟨(mul_rpow hKpos.le (by positivity)).symm.trans_le
        (rpow_le_rpow_of_nonpos (by positivity) (hhigh τ) (by linarith)),
      rpow_le_rpow_of_nonpos (by positivity) (hlow τ) (by linarith)⟩

/-! ### Elementary inequalities, Plancherel, and dilation helpers -/

private abbrev bNorm (s : ℝ) (g : 𝓢(ℝ, ℂ)) : ℝ := ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 g‖
private abbrev besselEnorm (b : ℝ) (f : ℝ → ℂ) (τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + τ ^ 2) ^ (b / 2) * ‖𝓕 f τ‖)
private abbrev h1Norm (φ : 𝓢(ℝ, ℂ)) : ℝ :=
  Real.sqrt ((∫ s : ℝ, ‖φ s‖ ^ 2) + ∫ s : ℝ, ‖deriv φ s‖ ^ 2)
private abbrev fourierExp (a b : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * a * b)
private abbrev dilate (φ : 𝓢(ℝ, ℂ)) (T : ℝ) : ℝ → ℂ := fun t ↦ φ (t / T)
private abbrev lowSet (T : ℝ) : Set ℝ := {τ : ℝ | |τ| ≤ 1 / T}
private abbrev highSet (T : ℝ) : Set ℝ := {τ : ℝ | 1 / T < |τ|}

private theorem lowSet_eq_Icc (T : ℝ) : lowSet T = Set.Icc (-(1 / T)) (1 / T) := by
  ext τ; simp [lowSet, abs_le]
private theorem measurableSet_lowSet (T : ℝ) : MeasurableSet (lowSet T) :=
  lowSet_eq_Icc T ▸ measurableSet_Icc
private theorem measurableSet_highSet (T : ℝ) : MeasurableSet (highSet T) :=
  (isOpen_lt continuous_const continuous_abs).measurableSet
private theorem one_add_sq_rpow_half_sq (s τ : ℝ) :
    ((1 + τ ^ 2) ^ (s / 2)) ^ 2 = (1 + τ ^ 2) ^ s := by
  rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]; congr 1; push_cast; ring
private theorem norm_two_pi_I_mul (τ : ℝ) : ‖(2 : ℂ) * π * Complex.I * τ‖ = 2 * π * |τ| := by
  simp [abs_of_pos pi_pos]
private theorem add_rpow_le_rpow_add_of_le_one {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp₁ : p ≤ 1) : (x + y) ^ p ≤ x ^ p + y ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx'; · by_cases hp : p = 0 <;> simp [hp]
  rcases eq_or_lt_of_le hy with rfl | hy'; · by_cases hp : p = 0 <;> simp [hp]
  have hxy : 0 < x + y := add_pos hx' hy'
  have h1 : x / (x + y) ≤ (x / (x + y)) ^ p := (rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_ge (div_pos hx' hxy) ((div_le_one hxy).mpr (by linarith)) hp₁)
  have h2 : y / (x + y) ≤ (y / (x + y)) ^ p := (rpow_one _).symm.trans_le
    (rpow_le_rpow_of_exponent_ge (div_pos hy' hxy) ((div_le_one hxy).mpr (by linarith)) hp₁)
  have hsum : 1 ≤ x ^ p / (x + y) ^ p + y ^ p / (x + y) ^ p := by
    rw [← div_rpow hx'.le hxy.le, ← div_rpow hy'.le hxy.le]
    linarith [show x / (x + y) + y / (x + y) = 1 by field_simp [hxy.ne']]
  have hpos : 0 < (x + y) ^ p := rpow_pos_of_pos hxy p
  have := mul_le_mul_of_nonneg_right hsum hpos.le
  rw [one_mul, add_mul, div_mul_cancel₀ _ hpos.ne', div_mul_cancel₀ _ hpos.ne'] at this; exact this

private theorem bessel_dilate_weight_le {T p q : ℝ} (hT₀ : 0 < T) (hT₁ : T ≤ 1)
    (hp : 0 ≤ p) (hpq : p ≤ q) (x : ℝ) :
    (1 + (x / T) ^ 2) ^ p ≤ T ^ (-2 * p) * (1 + x ^ 2) ^ q := by
  have h1 : 1 + (x / T) ^ 2 ≤ T ^ (-2 : ℝ) * (1 + x ^ 2) := by
    rw [rpow_neg hT₀.le, rpow_two, div_pow, inv_mul_eq_div, add_div]
    gcongr; exact (one_le_div (sq_pos_of_pos hT₀)).mpr (by nlinarith)
  refine ((rpow_le_rpow (by positivity) h1 hp).trans_eq
    (by rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hT₀.le])).trans ?_
  gcongr; nlinarith [sq_nonneg x]
private theorem abs_rpow_neg_two_mul_one_add_sq_le {τ α : ℝ} (hτ : 1 < |τ|) (hα : 0 ≤ α) :
    |τ| ^ (-2 : ℝ) * (1 + τ ^ 2) ^ α ≤ 2 ^ α * |τ| ^ (2 * α - 2) := by
  have hτ0 : 0 < |τ| := zero_lt_one.trans hτ
  have h12 : 1 + τ ^ 2 ≤ 2 * |τ| ^ 2 := by rw [sq_abs]; nlinarith [sq_abs τ]
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h12 hα) (by positivity)).trans_eq
    ?_
  rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast |τ| 2, ← rpow_mul hτ0.le, ← mul_assoc,
    mul_comm (|τ| ^ (-2 : ℝ)), mul_assoc, ← rpow_add hτ0]; congr 2; push_cast; ring
private theorem norm_fourierExp (a b : ℝ) : ‖fourierExp a b‖ = 1 := by
  rw [fourierExp, show 2 * π * Complex.I * (a : ℂ) * b = ↑(2 * π * a * b) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private theorem continuous_one_add_sq_rpow (r : ℝ) : Continuous (fun τ : ℝ ↦ (1 + τ ^ 2) ^ r) :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun τ ↦
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg τ)).ne'
private theorem integrable_dilate (φ : 𝓢(ℝ, ℂ)) {T : ℝ} (hT₀ : 0 < T) :
    Integrable (dilate φ T) volume :=
  ((φ.integrable (μ := volume)).comp_mul_left' (inv_ne_zero hT₀.ne')).congr
    (.of_forall fun _ ↦ by dsimp only [dilate]; rw [div_eq_inv_mul])

private theorem norm_fourier_dilate (φ : 𝓢(ℝ, ℂ)) {T : ℝ} (hT₀ : 0 < T) (τ : ℝ) :
    ‖𝓕 (dilate φ T) τ‖ = T * ‖𝓕 φ (T * τ)‖ := by
  have h := TauCeti.fourier_comp_smul (E := ℝ) (F := ℂ) (φ : ℝ → ℂ) T⁻¹ τ
  simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul, abs_inv, abs_of_pos hT₀] at h
  rw [show dilate φ T = fun t : ℝ ↦ φ (T⁻¹ * t) from funext fun _ ↦ by
    dsimp only [dilate]; rw [div_eq_inv_mul], h, norm_smul, Real.norm_of_nonneg hT₀.le,
    ← SchwartzMap.fourier_coe]
private theorem measurable_norm_fourier_dilate (φ : 𝓢(ℝ, ℂ)) {T : ℝ} (hT₀ : 0 < T) :
    Measurable (fun τ : ℝ ↦ ‖𝓕 (dilate φ T) τ‖) := by
  rw [show (fun τ : ℝ ↦ ‖𝓕 (dilate φ T) τ‖) = fun τ ↦ T * ‖𝓕 φ (T * τ)‖ from
    funext (norm_fourier_dilate φ hT₀)]
  exact measurable_const.mul
    ((𝓕 φ).continuous.comp (continuous_const.mul continuous_id)).norm.measurable

private theorem lineDerivOp_one_eq_deriv (φ : 𝓢(ℝ, ℂ)) (s : ℝ) : ∂_{(1 : ℝ)} φ s = deriv φ s := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
    (φ.differentiableAt (x := s)).hasDerivAt.hasFDerivAt.fderiv]; simp
private theorem integrable_sq_norm_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume :=
  (f.integrable_norm_pow_mul_norm_sq (μ := volume) 0).congr (.of_forall fun _ ↦ by simp)
private theorem integrable_sq_norm_deriv_schwartz (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ ‖deriv f t‖ ^ 2) volume :=
  (integrable_sq_norm_schwartz (∂_{(1 : ℝ)} f)).congr
    (.of_forall fun _ ↦ by dsimp only; rw [lineDerivOp_one_eq_deriv])
private theorem measurable_besselEnorm {f : ℝ → ℂ} (hf : Integrable f volume) (b : ℝ) :
    Measurable (besselEnorm b f) :=
  ENNReal.measurable_ofReal.comp ((continuous_one_add_sq_rpow (b / 2)).measurable.mul
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).norm.measurable)

private theorem lintegral_ofReal_mul_comp_mul_left {f : ℝ → ℝ} (hf : Integrable f volume)
    (hnn : ∀ w, 0 ≤ f w) {T : ℝ} (hT₀ : 0 < T) :
    ∫⁻ ζ : ℝ, ENNReal.ofReal (T * f (T * ζ)) = ENNReal.ofReal (∫ w : ℝ, f w) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((hf.comp_mul_left' hT₀.ne').const_mul T)
      (.of_forall fun _ ↦ mul_nonneg hT₀.le (hnn _)),
    integral_const_mul, Measure.integral_comp_mul_left f T, abs_inv, abs_of_pos hT₀, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hT₀.ne', one_mul]
private theorem eLpNorm_ofReal_two_eq {f : ℝ → ℝ} (hf : AEMeasurable f volume)
    (hnn : ∀ x, 0 ≤ f x) (hint : Integrable (fun x ↦ (f x) ^ 2) volume) :
    eLpNorm (fun x ↦ ENNReal.ofReal (f x)) 2 volume =
      ENNReal.ofReal (Real.sqrt (∫ x : ℝ, (f x) ^ 2)) := by
  have hm : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    (ENNReal.measurable_ofReal.comp_aemeasurable hf).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]
  rw [show ∫⁻ x : ℝ, ENNReal.ofReal (f x) ^ 2 = ENNReal.ofReal (∫ x : ℝ, (f x) ^ 2) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ (ENNReal.ofReal_pow (hnn x) 2).symm,
    Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
private theorem norm_toLp_two_sq (f : 𝓢(ℝ, ℂ)) : ‖f.toLp 2 volume‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ ENNReal.ofReal ‖f t‖) volume :=
    (ENNReal.measurable_ofReal.comp f.continuous.norm.measurable).aestronglyMeasurable
  have h1 : eLpNorm (f : ℝ → ℂ) 2 volume = eLpNorm (fun t ↦ ENNReal.ofReal ‖f t‖) 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        f.continuous.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
    simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ofReal_norm]
  rw [SchwartzMap.norm_toLp, h1, eLpNorm_ofReal_two_eq f.continuous.norm.aemeasurable
      (fun _ ↦ norm_nonneg _) (integrable_sq_norm_schwartz f),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
private theorem integral_norm_sq_fourier_eq (f : 𝓢(ℝ, ℂ)) :
    ∫ τ : ℝ, ‖𝓕 f τ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  rw [← norm_toLp_two_sq (𝓕 f), ← norm_toLp_two_sq f, SchwartzMap.norm_fourier_toL2_eq]
private theorem integral_norm_sq_deriv_eq_fourier (u : 𝓢(ℝ, ℂ)) :
    ∫ t : ℝ, ‖deriv u t‖ ^ 2 = ∫ τ : ℝ, (2 * π * τ) ^ 2 * ‖𝓕 u τ‖ ^ 2 := by
  rw [show ∫ t : ℝ, ‖deriv u t‖ ^ 2 = ∫ τ : ℝ, ‖𝓕 (∂_{(1 : ℝ)} u) τ‖ ^ 2 by
    rw [integral_norm_sq_fourier_eq]
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [lineDerivOp_one_eq_deriv])]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  dsimp only; rw [SchwartzMap.fourier_lineDerivOp_apply]
  simp only [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
    Real.norm_eq_abs, abs_of_pos pi_pos, mul_pow, sq_abs, RCLike.inner_apply, conj_trivial, one_mul]
private theorem integrable_besselWeight_sq_fourier (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun τ : ℝ ↦ (1 + τ ^ 2) ^ s * ‖𝓕 f τ‖ ^ 2) volume := by
  refine ((SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (E := ℝ) (F := ℂ) s f
    2).norm.integrable_sq).congr (.of_forall fun τ ↦ ?_)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + τ ^ 2) ^ (s / 2)), mul_pow,
    one_add_sq_rpow_half_sq]
private theorem bNorm_eq_eLpNorm (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    bNorm s f = (eLpNorm (besselEnorm s (f : ℝ → ℂ)) 2 volume).toReal := by
  rw [bNorm, SchwartzMap.norm_toBesselPotentialSpaceCLM]; congr 1
  have hm₁ : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ) volume :=
    ((Complex.continuous_ofReal.comp ((continuous_one_add_sq_rpow (s / 2)).comp
      continuous_norm)).smul (𝓕 f).continuous).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm₁,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_besselEnorm (f.integrable (μ := volume)) s).aestronglyMeasurable]
  congr 1; refine lintegral_congr fun τ ↦ ?_
  simp only [besselEnorm, SchwartzMap.fourier_coe, ENNReal.toReal_ofNat, eNorm_eq_self,
    ← ofReal_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + τ ^ 2) ^ (s / 2))]
private theorem bNorm_eq_sqrt (s : ℝ) (f : 𝓢(ℝ, ℂ)) :
    bNorm s f = Real.sqrt (∫ τ : ℝ, (1 + τ ^ 2) ^ s * ‖𝓕 f τ‖ ^ 2) := by
  have hpt (τ : ℝ) : ((1 + τ ^ 2) ^ (s / 2) * ‖𝓕 f τ‖) ^ 2 = (1 + τ ^ 2) ^ s * ‖𝓕 f τ‖ ^ 2 := by
    rw [mul_pow, one_add_sq_rpow_half_sq]
  have hm : AEMeasurable (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (s / 2) * ‖𝓕 f τ‖) volume :=
    ((continuous_one_add_sq_rpow (s / 2)).mul (𝓕 f).continuous.norm).aemeasurable
  rw [bNorm_eq_eLpNorm]
  change (eLpNorm (fun τ : ℝ ↦ ENNReal.ofReal ((1 + τ ^ 2) ^ (s / 2) * ‖𝓕 (f : ℝ → ℂ) τ‖)) 2
    volume).toReal = _
  simp_rw [← SchwartzMap.fourier_coe]
  rw [eLpNorm_ofReal_two_eq hm (fun _ ↦ by positivity)
      ((integrable_besselWeight_sq_fourier s f).congr (.of_forall fun τ ↦ (hpt τ).symm)),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact congrArg Real.sqrt (integral_congr_ae (.of_forall hpt))

private theorem eLpNorm_tsum_le {f : ℕ → ℝ → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    eLpNorm (fun τ ↦ ∑' k, f k τ) 2 volume ≤ ∑' k, eLpNorm (f k) 2 volume := by
  have hsup {g : ℝ≥0∞ → ℝ≥0∞} (hg : Continuous g) (hm : Monotone g) {a : ℕ → ℝ≥0∞}
      (ha : Monotone a) : g (⨆ N : ℕ, a N) = ⨆ N : ℕ, g (a N) :=
    tendsto_nhds_unique ((hg.tendsto _).comp (tendsto_atTop_iSup ha))
      (tendsto_atTop_iSup (hm.comp ha))
  have hpm (N : ℕ) : Measurable (fun τ ↦ ∑ k ∈ Finset.range N, f k τ) :=
    Finset.measurable_sum _ fun k _ ↦ hf k
  have hsm : Measurable (fun τ ↦ ∑' k, f k τ) := by
    simpa only [ENNReal.tsum_eq_iSup_nat] using Measurable.iSup hpm
  have hmp (τ : ℝ) : Monotone (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k τ) :=
    fun _ _ h ↦ Finset.sum_le_sum_of_subset (Finset.range_mono h)
  have hmsq : Monotone (fun (N : ℕ) (τ : ℝ) ↦ (∑ k ∈ Finset.range N, f k τ) ^ 2) :=
    fun _ _ h τ ↦ pow_le_pow_left' (hmp τ h) 2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hsm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two]
  simp_rw [fun τ ↦ (ENNReal.tsum_eq_iSup_nat (f := fun k ↦ f k τ)).symm ▸
    hsup (ENNReal.continuous_pow 2) (fun _ _ h ↦ pow_le_pow_left' h 2) (hmp τ)]
  rw [lintegral_iSup (fun N ↦ (hpm N).pow_const 2) hmsq,
    hsup (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)))
      (fun _ _ h ↦ ENNReal.rpow_le_rpow h (by norm_num))
      (fun _ _ h ↦ lintegral_mono fun τ ↦ hmsq h τ)]
  refine iSup_le fun N ↦ ?_
  have hN : eLpNorm (∑ k ∈ Finset.range N, f k) 2 volume ≤ ∑' k, eLpNorm (f k) 2 volume :=
    (eLpNorm_sum_le one_le_two).trans (sum_le_tsum _)
  rw [show (∑ k ∈ Finset.range N, f k) = fun τ ↦ ∑ k ∈ Finset.range N, f k τ from
      funext fun _ ↦ Finset.sum_apply _ _ _,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hpm N).aestronglyMeasurable] at hN
  simpa only [ENNReal.toReal_ofNat, eNorm_eq_self, ENNReal.rpow_two] using hN

private theorem eLpNorm_besselEnorm_dilate_le (φ : 𝓢(ℝ, ℂ)) {b T : ℝ}
    (hb₁ : 0 ≤ b) (hb₂ : b ≤ 1) (hT₀ : 0 < T) (hT₁ : T ≤ 1) :
    eLpNorm (besselEnorm b (dilate φ T)) 2 volume ≤
      ENNReal.ofReal (T ^ (1 / 2 - b) * h1Norm φ) := by
  have hF_sq (τ : ℝ) : ((1 + τ ^ 2) ^ (b / 2) * ‖𝓕 (dilate φ T) τ‖) ^ 2 =
      T ^ 2 * ((1 + τ ^ 2) ^ b * ‖𝓕 φ (T * τ)‖ ^ 2) := by
    rw [norm_fourier_dilate φ hT₀, mul_pow, mul_pow, one_add_sq_rpow_half_sq]; ring
  have hpt (η : ℝ) : (1 + (η / T) ^ 2) ^ b * ‖𝓕 φ η‖ ^ 2 ≤
      T ^ (-2 * b) * ((1 + η ^ 2) * ‖𝓕 φ η‖ ^ 2) := by
    simpa only [rpow_one, mul_assoc] using mul_le_mul_of_nonneg_right
      (bessel_dilate_weight_le hT₀ hT₁ hb₁ hb₂ η) (sq_nonneg ‖𝓕 φ η‖)
  have hint_1 : Integrable (fun η : ℝ ↦ (1 + η ^ 2) * ‖𝓕 φ η‖ ^ 2) volume := by
    simpa only [rpow_one] using integrable_besselWeight_sq_fourier 1 φ
  have hint_eta : Integrable (fun η : ℝ ↦ (1 + (η / T) ^ 2) ^ b * ‖𝓕 φ η‖ ^ 2) volume :=
    (hint_1.const_mul (T ^ (-2 * b))).mono'
      (((continuous_one_add_sq_rpow b).comp (continuous_id.div_const T)).mul
        ((𝓕 φ).continuous.norm.pow 2)).aestronglyMeasurable
      (.of_forall fun η ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt η)
  have hint_tau : Integrable (fun τ : ℝ ↦
      ((1 + τ ^ 2) ^ (b / 2) * ‖𝓕 (dilate φ T) τ‖) ^ 2) volume := by
    simp_rw [hF_sq]; exact ((hint_eta.comp_mul_left' hT₀.ne').const_mul (T ^ 2)).congr
      (.of_forall fun τ ↦ by dsimp only; rw [mul_div_cancel_left₀ τ hT₀.ne'])
  have hm : AEMeasurable (fun τ : ℝ ↦ (1 + τ ^ 2) ^ (b / 2) * ‖𝓕 (dilate φ T) τ‖) volume :=
    ((continuous_one_add_sq_rpow (b / 2)).measurable.mul
      (measurable_norm_fourier_dilate φ hT₀)).aemeasurable
  change eLpNorm (fun τ : ℝ ↦ ENNReal.ofReal ((1 + τ ^ 2) ^ (b / 2) * ‖𝓕 (dilate φ T) τ‖)) 2
    volume ≤ _
  rw [eLpNorm_ofReal_two_eq hm (fun _ ↦ by positivity) hint_tau]
  refine ENNReal.ofReal_le_ofReal ?_
  have hch : ∫ τ : ℝ, ((1 + τ ^ 2) ^ (b / 2) * ‖𝓕 (dilate φ T) τ‖) ^ 2 =
      T * ∫ η : ℝ, (1 + (η / T) ^ 2) ^ b * ‖𝓕 φ η‖ ^ 2 := by
    simp_rw [hF_sq]
    rw [integral_const_mul, integral_congr_ae (.of_forall fun τ ↦
        show (1 + τ ^ 2) ^ b * ‖𝓕 φ (T * τ)‖ ^ 2 = (1 + (T * τ / T) ^ 2) ^ b * ‖𝓕 φ (T * τ)‖ ^ 2 by
          rw [mul_div_cancel_left₀ τ hT₀.ne']),
      Measure.integral_comp_mul_left (fun η : ℝ ↦ (1 + (η / T) ^ 2) ^ b * ‖𝓕 φ η‖ ^ 2) T,
      abs_inv, abs_of_pos hT₀, smul_eq_mul]; field_simp [hT₀.ne']
  have h2 : ∫ η : ℝ, (1 + η ^ 2) * ‖𝓕 φ η‖ ^ 2 ≤
      (∫ s : ℝ, ‖φ s‖ ^ 2) + ∫ s : ℝ, ‖deriv φ s‖ ^ 2 := by
    have hi1 : Integrable (fun η : ℝ ↦ η ^ 2 * ‖𝓕 φ η‖ ^ 2) volume :=
      ((𝓕 φ).integrable_norm_pow_mul_norm_sq (μ := volume) 2).congr (.of_forall fun _ ↦ by simp)
    have hder : ∫ η : ℝ, η ^ 2 * ‖𝓕 φ η‖ ^ 2 ≤ ∫ s : ℝ, ‖deriv φ s‖ ^ 2 := by
      rw [integral_norm_sq_deriv_eq_fourier]
      refine integral_mono hi1
        ((hi1.const_mul ((2 * π) ^ 2)).congr (.of_forall fun _ ↦ by dsimp only; ring)) fun η ↦ ?_
      rw [mul_pow, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (by nlinarith [pi_gt_three])
    rw [show ∫ η : ℝ, (1 + η ^ 2) * ‖𝓕 φ η‖ ^ 2 =
        (∫ η : ℝ, ‖𝓕 φ η‖ ^ 2) + ∫ η : ℝ, η ^ 2 * ‖𝓕 φ η‖ ^ 2 by
      simp_rw [add_mul, one_mul]; exact integral_add (integrable_sq_norm_schwartz (𝓕 φ)) hi1,
      integral_norm_sq_fourier_eq φ]; linarith
  have hbd : ∫ η : ℝ, (1 + (η / T) ^ 2) ^ b * ‖𝓕 φ η‖ ^ 2 ≤
      T ^ (-2 * b) * ((∫ s : ℝ, ‖φ s‖ ^ 2) + ∫ s : ℝ, ‖deriv φ s‖ ^ 2) :=
    ((integral_mono hint_eta (hint_1.const_mul _) hpt).trans_eq (integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [hch]
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbd hT₀.le)).trans_eq ?_
  rw [← mul_assoc, Real.sqrt_mul (by positivity), show T * T ^ (-2 * b) = T ^ (1 - 2 * b) by
    rw [show (1 - 2 * b : ℝ) = 1 + (-2 * b) by ring, rpow_add hT₀, rpow_one],
    Real.sqrt_eq_rpow, ← rpow_mul hT₀.le]; congr 2; ring

private def powMulSchwartz (m : ℕ) (θ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun s : ℝ ↦ (s : ℂ) ^ m) θ
private theorem powMulSchwartz_apply (m : ℕ) (θ : 𝓢(ℝ, ℂ)) (s : ℝ) :
    powMulSchwartz m θ s = (s : ℂ) ^ m * θ s := by
  have htg : (fun x : ℝ ↦ (x : ℂ) ^ m).HasTemperateGrowth := by fun_prop
  simp [powMulSchwartz, SchwartzMap.smulLeftCLM_apply_apply htg]
private theorem integral_norm_powMulSchwartz_dilate_le (θ : 𝓢(ℝ, ℂ)) {R : ℝ}
    (hsupp : tsupport (θ : ℝ → ℂ) ⊆ Set.Icc (-R) R) {T : ℝ} (hT₀ : 0 < T) (m : ℕ) :
    ∫ t : ℝ, ‖dilate (powMulSchwartz m θ) T t‖ ≤ R ^ m * ∫ t : ℝ, ‖dilate θ T t‖ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_dilate (powMulSchwartz m θ) hT₀).norm
    ((integrable_dilate θ hT₀).norm.const_mul _) fun t ↦ ?_
  dsimp only [dilate]
  rw [powMulSchwartz_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  by_cases ht : t / T ∈ tsupport (θ : ℝ → ℂ)
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hsupp ht)) _) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport ht]
private theorem h1Norm_powMulSchwartz_le {θ : 𝓢(ℝ, ℂ)} {R : ℝ} (hR : 1 ≤ R)
    (hsupp : tsupport (θ : ℝ → ℂ) ⊆ Set.Icc (-R) R) (m : ℕ) :
    h1Norm (powMulSchwartz m θ) ≤ 2 * ((m : ℝ) + 1) * R ^ m * h1Norm θ := by
  have hθ_int := integrable_sq_norm_schwartz θ; have hdθ_int := integrable_sq_norm_deriv_schwartz θ
  have hR2m : R ^ (2 * m) = (R ^ m) ^ 2 := by rw [← pow_mul, mul_comm m 2]
  have h0 : ∫ s : ℝ, ‖powMulSchwartz m θ s‖ ^ 2 ≤ R ^ (2 * m) * ∫ s : ℝ, ‖θ s‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_sq_norm_schwartz _) (hθ_int.const_mul _) fun s ↦ ?_
    rw [powMulSchwartz_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hs : s ∈ tsupport (θ : ℝ → ℂ)
    · rw [hR2m]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr (hsupp hs)) _) _) (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hs]
  have h1 : ∫ s : ℝ, ‖deriv (powMulSchwartz m θ) s‖ ^ 2 ≤
      2 * R ^ (2 * m) * ((m : ℝ) ^ 2 * (∫ s : ℝ, ‖θ s‖ ^ 2) + ∫ s : ℝ, ‖deriv θ s‖ ^ 2) := by
    rw [show 2 * R ^ (2 * m) * ((m : ℝ) ^ 2 * (∫ s : ℝ, ‖θ s‖ ^ 2) + ∫ s : ℝ, ‖deriv θ s‖ ^ 2) =
        ∫ s : ℝ, 2 * R ^ (2 * m) * ((m : ℝ) ^ 2 * ‖θ s‖ ^ 2 + ‖deriv θ s‖ ^ 2) by
        rw [integral_const_mul, integral_add (hθ_int.const_mul _) hdθ_int, integral_const_mul]]
    refine integral_mono (integrable_sq_norm_deriv_schwartz _)
      (((hθ_int.const_mul _).add hdθ_int).const_mul _) fun s ↦ ?_
    by_cases hs : s ∈ tsupport (θ : ℝ → ℂ)
    · have habs : |s| ≤ R := abs_le.mpr (hsupp hs)
      have hdv : deriv (powMulSchwartz m θ) s =
          (m : ℂ) * (s : ℂ) ^ (m - 1) * θ s + (s : ℂ) ^ m * deriv θ s := by
        rw [show (powMulSchwartz m θ : ℝ → ℂ) = fun x : ℝ ↦ (x : ℂ) ^ m * θ x from
          funext (powMulSchwartz_apply m θ)]
        exact (((hasDerivAt_pow m (s : ℂ)).comp_ofReal).mul
          (θ.differentiableAt (x := s)).hasDerivAt).deriv
      have hpm1 : |s| ^ (m - 1) ≤ R ^ m :=
        (pow_le_pow_left₀ (abs_nonneg s) habs _).trans (pow_le_pow_right₀ hR (Nat.sub_le m 1))
      have hpm : |s| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg s) habs _
      have htri : ‖deriv (powMulSchwartz m θ) s‖ ≤ R ^ m * ((m : ℝ) * ‖θ s‖ + ‖deriv θ s‖) := by
        rw [hdv]
        have hna : ‖(m : ℂ) * (s : ℂ) ^ (m - 1) * θ s + (s : ℂ) ^ m * deriv θ s‖ ≤
            (m : ℝ) * |s| ^ (m - 1) * ‖θ s‖ + |s| ^ m * ‖deriv θ s‖ := by
          simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs] using
            norm_add_le ((m : ℂ) * (s : ℂ) ^ (m - 1) * θ s) ((s : ℂ) ^ m * deriv θ s)
        exact (hna.trans (show _ ≤ (m : ℝ) * R ^ m * ‖θ s‖ + R ^ m * ‖deriv θ s‖ by
          gcongr)).trans_eq (by ring)
      have hsq1 : ‖deriv (powMulSchwartz m θ) s‖ ^ 2 ≤
          R ^ (2 * m) * ((m : ℝ) * ‖θ s‖ + ‖deriv θ s‖) ^ 2 := by
        rw [hR2m, ← mul_pow]
        exact sq_le_sq' (by linarith [norm_nonneg (deriv (powMulSchwartz m θ) s)]) htri
      have hRnn : 0 ≤ R ^ (2 * m) := pow_nonneg (by linarith) _
      nlinarith [sq_nonneg ((m : ℝ) * ‖θ s‖ - ‖deriv θ s‖)]
    · have hzero : (powMulSchwartz m θ : ℝ → ℂ) =ᶠ[𝓝 s] fun _ ↦ (0 : ℂ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hs] with x hx
        simp [powMulSchwartz_apply, hx]
      rw [hzero.deriv_eq, deriv_const, norm_zero, zero_pow two_ne_zero]; positivity
  refine (Real.sqrt_le_sqrt (y := (2 * ((m : ℝ) + 1) * R ^ m) ^ 2 *
      ((∫ s : ℝ, ‖θ s‖ ^ 2) + ∫ s : ℝ, ‖deriv θ s‖ ^ 2)) ?_).trans_eq <| by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hRnn : 0 ≤ R ^ (2 * m) := pow_nonneg (by linarith) _
  have hA : 0 ≤ R ^ (2 * m) * ∫ s : ℝ, ‖θ s‖ ^ 2 :=
    mul_nonneg hRnn (integral_nonneg fun _ ↦ sq_nonneg _)
  have hB : 0 ≤ R ^ (2 * m) * ∫ s : ℝ, ‖deriv θ s‖ ^ 2 :=
    mul_nonneg hRnn (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [mul_pow, ← hR2m]; nlinarith [add_le_add h0 h1, Nat.cast_nonneg (α := ℝ) m]

/-! ### Low-frequency and high-frequency Fourier estimates -/

private def highFreqQuot (T : ℝ) (g : 𝓢(ℝ, ℂ)) : ℝ → ℂ :=
  (highSet T).indicator (fun τ ↦ 𝓕 g τ / (2 * π * Complex.I * τ))
private def lowFreqCoeff (T : ℝ) (g : 𝓢(ℝ, ℂ)) (k : ℕ) : ℂ :=
  ((T : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) *
    ∫ τ in lowSet T, (2 * π * Complex.I * τ) ^ k * 𝓕 g τ
private theorem measurable_highFreqQuot (T : ℝ) (g : 𝓢(ℝ, ℂ)) :
    Measurable (highFreqQuot T g) :=
  ((𝓕 g).continuous.measurable.div
    ((measurable_const.mul measurable_const).mul Complex.measurable_ofReal)).indicator
    (measurableSet_highSet T)
private theorem integrable_highFreqQuot {T : ℝ} (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ)) :
    Integrable (highFreqQuot T g) volume := by
  refine (((𝓕 g).integrable (μ := volume)).norm.const_mul (T / (2 * π))).mono'
    (measurable_highFreqQuot T g).aestronglyMeasurable (.of_forall fun η ↦ ?_)
  by_cases hη : η ∈ highSet T
  · rw [highFreqQuot, Set.indicator_of_mem hη, norm_div, norm_two_pi_I_mul]
    have hη0 : 0 < |η| := lt_trans (by positivity) hη
    have hinv : |η|⁻¹ ≤ T := by rw [inv_le_iff_one_le_mul₀ hη0]; linarith [(div_lt_iff₀ hT₀).mp hη]
    rw [show ‖𝓕 g η‖ / (2 * π * |η|) = (|η|⁻¹ / (2 * π)) * ‖𝓕 g η‖ by
      field_simp [pi_ne_zero, hη0.ne']]; gcongr
  · simp only [highFreqQuot, Set.indicator_of_notMem hη, norm_zero]; positivity
private theorem integrable_high_prod (θ : 𝓢(ℝ, ℂ)) {T : ℝ} (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ θ (t / T) * ∫ η : ℝ, fourierExp t η * highFreqQuot T g η) volume := by
  have hh_cont : Continuous fun t : ℝ ↦ ∫ η : ℝ, fourierExp t η * highFreqQuot T g η :=
    continuous_of_dominated (bound := fun η ↦ ‖highFreqQuot T g η‖)
      (fun t ↦ (by fun_prop : Continuous fun η : ℝ ↦ fourierExp t η).aestronglyMeasurable.mul
        (measurable_highFreqQuot T g).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ by rw [norm_mul, norm_fourierExp, one_mul])
      (integrable_highFreqQuot hT₀ g).norm (.of_forall fun _ ↦ by fun_prop)
  refine ((integrable_dilate θ hT₀).norm.const_mul (∫ η : ℝ, ‖highFreqQuot T g η‖)).mono'
    ((θ.continuous.comp (continuous_id.div_const T)).mul hh_cont).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans_eq <| integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only; rw [norm_mul, norm_fourierExp, one_mul])
private theorem intervalIntegral_exp_mul {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Complex.exp (z * s) = (Complex.exp (z * t) - 1) / z := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ ↦ Complex.exp (z * x) / z) (Complex.exp (z * s)) s := fun s _ ↦ by
    simpa [mul_div_cancel_right₀ _ hz] using
      ((by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul z :
        HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z s).cexp).div_const z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ Complex.exp (z * s)).intervalIntegrable 0 t)]
  simp [sub_div]
private theorem intervalIntegral_fourierExp_eq_tsum (t τ : ℝ) :
    ∫ s in (0 : ℝ)..t, fourierExp s τ =
      ∑' k : ℕ, ((t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) * (2 * π * Complex.I * τ) ^ k := by
  by_cases hτ : τ = 0
  · subst hτ
    simp only [fourierExp, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]; simp
  · set z : ℂ := 2 * π * Complex.I * τ
    have hz : z ≠ 0 := by simp [z, pi_ne_zero, Complex.I_ne_zero, hτ]
    rw [show ∫ s in (0 : ℝ)..t, fourierExp s τ = ∫ s in (0 : ℝ)..t, Complex.exp (z * s) from
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [fourierExp, z]; congr 1; ring,
      intervalIntegral_exp_mul hz t, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    dsimp only; rw [(NormedSpace.expSeries_div_summable (z * t)).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
    rw [← tsum_div_const]
    exact tsum_congr fun k ↦ by rw [mul_pow, pow_succ z k]; field_simp [hz]
private theorem schwartz_eq_integral_fourierExp (g : 𝓢(ℝ, ℂ)) (s : ℝ) :
    g s = ∫ τ : ℝ, fourierExp s τ * 𝓕 g τ := by
  have hinv : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  rw [← congrArg (fun u : 𝓢(ℝ, ℂ) ↦ u s) hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  simp only [fourierExp, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply, conj_trivial,
    Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul]; congr 2; ring

private theorem setIntegral_mul_norm_fourier_le (g : 𝓢(ℝ, ℂ)) (b' : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) {w : ℝ → ℝ} (hw_meas : AEStronglyMeasurable w (volume.restrict S))
    (hw_nn : ∀ τ, 0 ≤ w τ) (hw_sq : IntegrableOn (fun τ ↦ (w τ) ^ 2) S volume) :
    ∫ τ in S, w τ * ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) ≤
      Real.sqrt (∫ τ in S, (w τ) ^ 2) * bNorm b' g := by
  have hfg_int := integrable_besselWeight_sq_fourier b' g
  have hpt (τ : ℝ) : ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) ^ 2 = (1 + τ ^ 2) ^ b' * ‖𝓕 g τ‖ ^ 2 := by
    rw [mul_pow, one_add_sq_rpow_half_sq]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    (g := fun τ : ℝ ↦ (1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖)
    (by constructor <;> norm_num) (ae_of_all _ hw_nn) (ae_of_all _ fun _ ↦ by positivity)
    (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq hw_meas).mpr hw_sq)
    (by rw [ENNReal.ofReal_ofNat]
        exact (memLp_two_iff_integrable_sq ((continuous_one_add_sq_rpow (b' / 2)).mul
          (𝓕 g).continuous.norm).aestronglyMeasurable).mpr
          ((hfg_int.integrableOn (s := S)).congr_fun (fun τ _ ↦ (hpt τ).symm) hS))
  have hg_bd : ∫ τ in S, ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) ^ (2 : ℝ) ≤
      ∫ τ : ℝ, (1 + τ ^ 2) ^ b' * ‖𝓕 g τ‖ ^ 2 :=
    (setIntegral_congr_fun hS fun τ _ ↦ by rw [rpow_two, hpt]).trans_le
      (setIntegral_le_integral hfg_int (.of_forall fun _ ↦ by positivity))
  rw [bNorm_eq_sqrt, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hcs' : ∫ τ in S, w τ * ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) ≤
      (∫ τ in S, (w τ) ^ 2) ^ (1 / 2 : ℝ) *
        (∫ τ in S, ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [← setIntegral_congr_fun hS fun τ _ ↦ rpow_two (w τ)]; simpa only [one_div] using hcs
  exact hcs'.trans (by gcongr)

private theorem setIntegral_norm_fourier_low_le (g : 𝓢(ℝ, ℂ)) {b' T : ℝ}
    (hb'₂ : b' ≤ 0) (hT₀ : 0 < T) (hT₁ : T ≤ 1) :
    ∫ τ in lowSet T, ‖𝓕 g τ‖ ≤ 2 ^ ((1 - b') / 2) * T ^ (b' - 1 / 2) * bNorm b' g := by
  set w : ℝ → ℝ := fun τ ↦ (1 + τ ^ 2) ^ (-b' / 2)
  have hw_cont : Continuous w := continuous_one_add_sq_rpow (-b' / 2)
  have hw_sq : IntegrableOn (fun τ ↦ (w τ) ^ 2) (lowSet T) volume :=
    lowSet_eq_Icc T ▸ (hw_cont.pow 2).continuousOn.integrableOn_Icc
  have hw_bd : ∫ τ in lowSet T, (w τ) ^ 2 ≤ 2 ^ (1 - b') * T ^ (2 * b' - 1) := by
    have hpt : ∀ τ ∈ lowSet T, (w τ) ^ 2 ≤ 2 ^ (-b') * T ^ (2 * b') := fun τ hτ ↦ by
      have hsq : τ ^ 2 ≤ 1 / T ^ 2 := by
        rw [← sq_abs τ, ← one_pow 2, ← div_pow]
        exact sq_le_sq' (by linarith [abs_nonneg τ, div_pos one_pos hT₀]) hτ
      have h1T2 : 1 ≤ 1 / T ^ 2 := (one_le_div (sq_pos_of_pos hT₀)).mpr (by nlinarith)
      rw [show (w τ) ^ 2 = (1 + τ ^ 2) ^ (-b') from one_add_sq_rpow_half_sq (-b') τ]
      refine (rpow_le_rpow (y := 2 / T ^ 2) (by positivity)
        (by linarith [show (2 : ℝ) / T ^ 2 = 1 / T ^ 2 + 1 / T ^ 2 by ring]) (by linarith)).trans_eq
        ?_
      rw [div_eq_mul_inv, mul_rpow (by norm_num) (by positivity), ← rpow_two,
        ← rpow_neg hT₀.le, ← rpow_mul hT₀.le]; congr 2; ring
    refine (setIntegral_mono_on hw_sq (lowSet_eq_Icc T ▸ continuousOn_const.integrableOn_Icc)
      (measurableSet_lowSet T) hpt).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, lowSet_eq_Icc,
      Real.volume_real_Icc_of_le (by linarith [div_pos one_pos hT₀]),
      show (1 - b' : ℝ) = 1 + (-b') by ring, rpow_add two_pos, rpow_one,
      show (2 * b' - 1 : ℝ) = (-1) + 2 * b' by ring, rpow_add hT₀, rpow_neg_one, div_eq_mul_inv]
    ring
  rw [setIntegral_congr_fun (measurableSet_lowSet T) fun τ _ ↦ show ‖𝓕 g τ‖ =
    w τ * ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) by
      dsimp only [w]; rw [← mul_assoc, ← rpow_add (by positivity : (0 : ℝ) < 1 + τ ^ 2)]
      simp [neg_div]]
  refine ((setIntegral_mul_norm_fourier_le g b' (measurableSet_lowSet T)
    hw_cont.aestronglyMeasurable (fun _ ↦ by positivity) hw_sq).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw_bd) (norm_nonneg _))).trans_eq ?_
  rw [Real.sqrt_eq_rpow, mul_rpow (by positivity) (by positivity), ← rpow_mul two_pos.le,
    ← rpow_mul hT₀.le, show (1 - b') * (1 / 2 : ℝ) = (1 - b') / 2 by ring,
    show (2 * b' - 1) * (1 / 2 : ℝ) = b' - 1 / 2 by ring]

private theorem setIntegral_norm_fourier_high_div_le (g : 𝓢(ℝ, ℂ)) {b' T : ℝ}
    (hb'₁ : -1 / 2 < b') (hb'₂ : b' ≤ 0) (hT₀ : 0 < T) (hT₁ : T ≤ 1) :
    ∫ τ in highSet T, ‖𝓕 g τ / (2 * π * Complex.I * τ)‖ ≤
      (2 ^ ((1 - b') / 2) / (2 * π * Real.sqrt (1 + 2 * b'))) * T ^ (1 / 2 + b') * bNorm b' g := by
  have hpow_Ioi : IntegrableOn (fun τ : ℝ ↦ |τ| ^ (-(2 + 2 * b'))) (Set.Ioi (1 / T)) volume :=
    (integrableOn_Ioi_rpow_of_lt (a := -(2 + 2 * b')) (by linarith) (by positivity)).congr_fun
      (fun τ hτ ↦ by rw [abs_of_pos (lt_trans (by positivity) hτ)]) measurableSet_Ioi
  have hpow_Iio : IntegrableOn (fun τ : ℝ ↦ |τ| ^ (-(2 + 2 * b'))) (Set.Iio (-(1 / T))) volume :=
    by simpa only [Set.neg_Ioi, abs_neg] using hpow_Ioi.comp_neg
  have hS_union : highSet T = Set.Iio (-(1 / T)) ∪ Set.Ioi (1 / T) := by
    ext τ; simp only [highSet, mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl h]
  have hpow_S_int := hS_union ▸ hpow_Iio.union hpow_Ioi
  have hpow_S_val :
      ∫ τ in highSet T, |τ| ^ (-(2 + 2 * b')) = 2 * T ^ (1 + 2 * b') / (1 + 2 * b') := by
    rw [hS_union, setIntegral_union (Set.disjoint_left.mpr fun τ h1 h2 ↦ by
        rw [mem_Iio] at h1; rw [mem_Ioi] at h2; linarith [div_pos one_pos hT₀])
      measurableSet_Ioi hpow_Iio hpow_Ioi]
    have hIio : ∫ τ in Set.Iio (-(1 / T)), |τ| ^ (-(2 + 2 * b')) =
        ∫ τ in Set.Ioi (1 / T), |τ| ^ (-(2 + 2 * b')) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_neg_eq_self,
        ← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (.of_forall fun τ ↦ by simp [Set.indicator, neg_lt_neg_iff])
    rw [hIio, setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ by
          rw [abs_of_pos (lt_trans (by positivity) hτ)],
      integral_Ioi_rpow_of_lt (by linarith) (by positivity),
      show -(2 + 2 * b') + 1 = -(1 + 2 * b') by ring, one_div, inv_rpow hT₀.le,
      rpow_neg hT₀.le, inv_inv, neg_div_neg_eq]; ring
  set w : ℝ → ℝ := fun τ ↦ |τ|⁻¹ * (1 + τ ^ 2) ^ (-b' / 2)
  have hw_pt : ∀ τ ∈ highSet T, (w τ) ^ 2 ≤ 2 ^ (-b') * |τ| ^ (-(2 + 2 * b')) := fun τ hτ ↦ by
    have hτ1 : 1 < |τ| := lt_of_le_of_lt ((one_le_div hT₀).mpr hT₁) hτ
    have hτ0 : 0 < |τ| := zero_lt_one.trans hτ1
    rw [show (w τ) ^ 2 = |τ| ^ (-2 : ℝ) * (1 + τ ^ 2) ^ (-b') by
      dsimp only [w]; rw [mul_pow, inv_pow, rpow_neg hτ0.le, rpow_two, one_add_sq_rpow_half_sq]]
    simpa only [show 2 * (-b') - 2 = -(2 + 2 * b') by ring] using
      abs_rpow_neg_two_mul_one_add_sq_le hτ1 (α := -b') (by linarith)
  have hw_meas : AEStronglyMeasurable w (volume.restrict (highSet T)) :=
    (continuous_abs.measurable.inv.mul
      (continuous_one_add_sq_rpow _).measurable).aestronglyMeasurable
  have hw_sq : IntegrableOn (fun τ : ℝ ↦ (w τ) ^ 2) (highSet T) volume :=
    (hpow_S_int.const_mul (2 ^ (-b'))).mono' (hw_meas.pow 2) <| by
      filter_upwards [ae_restrict_mem (measurableSet_highSet T)] with τ hτ
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hw_pt τ hτ
  have hdiv_eq : ∫ τ in highSet T, ‖𝓕 g τ / (2 * π * Complex.I * τ)‖ =
      (2 * π)⁻¹ * ∫ τ in highSet T, w τ * ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun (measurableSet_highSet T) fun τ hτ ↦ ?_
    have hτ0 : 0 < |τ| := lt_trans (by positivity) hτ
    have hcancel : (1 + τ ^ 2) ^ (-b' / 2) * (1 + τ ^ 2) ^ (b' / 2) = 1 := by
      rw [← rpow_add (by positivity : (0 : ℝ) < 1 + τ ^ 2)]; simp [neg_div]
    rw [norm_div, norm_two_pi_I_mul]; dsimp only [w]
    rw [show |τ|⁻¹ * (1 + τ ^ 2) ^ (-b' / 2) * ((1 + τ ^ 2) ^ (b' / 2) * ‖𝓕 g τ‖) =
      |τ|⁻¹ * ((1 + τ ^ 2) ^ (-b' / 2) * (1 + τ ^ 2) ^ (b' / 2)) * ‖𝓕 g τ‖ by ring,
      hcancel, mul_one]; field_simp [pi_ne_zero, hτ0.ne']
  have hw_int_le :
      ∫ τ in highSet T, (w τ) ^ 2 ≤ 2 ^ (1 - b') * T ^ (1 + 2 * b') / (1 + 2 * b') :=
    (setIntegral_mono_on hw_sq (hpow_S_int.const_mul _) (measurableSet_highSet T) hw_pt).trans_eq <|
      by rw [integral_const_mul, hpow_S_val, show (1 - b' : ℝ) = 1 + (-b') by ring,
        rpow_add two_pos, rpow_one]; ring
  rw [hdiv_eq]
  refine ((mul_le_mul_of_nonneg_left (setIntegral_mul_norm_fourier_le g b' (measurableSet_highSet T)
    hw_meas (fun _ ↦ by positivity) hw_sq) (by positivity)).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hw_int_le) (norm_nonneg _))
    (by positivity))).trans_eq ?_
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (2 ^ _),
    Real.sqrt_eq_rpow (T ^ _), ← rpow_mul two_pos.le, ← rpow_mul hT₀.le,
    show (1 - b') * (1 / 2 : ℝ) = (1 - b') / 2 by ring,
    show (1 + 2 * b') * (1 / 2 : ℝ) = 1 / 2 + b' by ring]; ring

private theorem eLpNorm_besselWeight_high_div_le (g : 𝓢(ℝ, ℂ)) {b' s T : ℝ}
    (hb'₂ : b' ≤ 0) (hs₁ : 0 ≤ s) (hs₂ : s ≤ b' + 1) (hT₀ : 0 < T) (hT₁ : T ≤ 1) :
    eLpNorm (fun η : ℝ ↦ ENNReal.ofReal ((1 + η ^ 2) ^ (s / 2) * ‖highFreqQuot T g η‖)) 2 volume ≤
      ENNReal.ofReal ((2 ^ ((s - b') / 2) / (2 * π)) * T ^ (1 - (s - b')) * bNorm b' g) := by
  have hpt (η : ℝ) : ((1 + η ^ 2) ^ (s / 2) * ‖highFreqQuot T g η‖) ^ 2 ≤
      (2 ^ (s - b') / (2 * π) ^ 2) * T ^ (2 * (1 - (s - b'))) *
        ((1 + η ^ 2) ^ b' * ‖𝓕 g η‖ ^ 2) := by
    by_cases hη : η ∈ highSet T
    · have hη1 : 1 < |η| := lt_of_le_of_lt ((one_le_div hT₀).mpr hT₁) hη
      have hη0 : 0 < |η| := zero_lt_one.trans hη1
      have hinv : |η|⁻¹ ≤ T := by
        rw [inv_le_iff_one_le_mul₀ hη0]; linarith [(div_lt_iff₀ hT₀).mp hη]
      have h_est : |η| ^ (-2 : ℝ) * (1 + η ^ 2) ^ (s - b') ≤
          2 ^ (s - b') * T ^ (2 * (1 - (s - b'))) :=
        (abs_rpow_neg_two_mul_one_add_sq_le hη1 (by linarith)).trans <| by
          rw [show 2 * (s - b') - 2 = -(2 * (1 - (s - b'))) by ring, rpow_neg hη0.le,
            ← inv_rpow hη0.le]; gcongr; linarith
      rw [highFreqQuot, Set.indicator_of_mem hη, norm_div, norm_two_pi_I_mul, mul_pow, div_pow,
        mul_pow, one_add_sq_rpow_half_sq, show (1 + η ^ 2) ^ s =
          (1 + η ^ 2) ^ (s - b') * (1 + η ^ 2) ^ b' by rw [← rpow_add (by positivity)]; simp]
      have heq : (1 + η ^ 2) ^ (s - b') * (1 + η ^ 2) ^ b' *
            (‖𝓕 g η‖ ^ 2 / ((2 * π) ^ 2 * |η| ^ 2)) =
          (2 * π) ^ (-2 : ℝ) * (|η| ^ (-2 : ℝ) * (1 + η ^ 2) ^ (s - b')) *
            ((1 + η ^ 2) ^ b' * ‖𝓕 g η‖ ^ 2) := by
        rw [rpow_neg (by positivity), rpow_neg hη0.le, rpow_two, rpow_two]
        field_simp [pi_ne_zero, hη0.ne']
      rw [heq]; refine (by gcongr : _ ≤ (2 * π) ^ (-2 : ℝ) * (2 ^ (s - b') *
        T ^ (2 * (1 - (s - b')))) * ((1 + η ^ 2) ^ b' * ‖𝓕 g η‖ ^ 2)).trans_eq ?_
      rw [rpow_neg (by positivity), rpow_two, div_eq_mul_inv]; ring
    · simp only [highFreqQuot, Set.indicator_of_notMem hη, norm_zero, mul_zero,
        zero_pow two_ne_zero]; positivity
  have hm : Measurable fun η : ℝ ↦ (1 + η ^ 2) ^ (s / 2) * ‖highFreqQuot T g η‖ :=
    (continuous_one_add_sq_rpow (s / 2)).measurable.mul (measurable_highFreqQuot T g).norm
  have hint :
      Integrable (fun η : ℝ ↦ ((1 + η ^ 2) ^ (s / 2) * ‖highFreqQuot T g η‖) ^ 2) volume :=
    ((integrable_besselWeight_sq_fourier b' g).const_mul _).mono'
      (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun η ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt η)
  rw [eLpNorm_ofReal_two_eq hm.aemeasurable (fun _ ↦ by positivity) hint]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt <| (integral_mono hint
    ((integrable_besselWeight_sq_fourier b' g).const_mul _) hpt).trans_eq
    (integral_const_mul _ _)).trans_eq ?_)
  rw [Real.sqrt_mul (by positivity), ← bNorm_eq_sqrt, Real.sqrt_mul (by positivity),
    Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * π),
    Real.sqrt_eq_rpow (2 ^ (s - b')), Real.sqrt_eq_rpow (T ^ _), ← rpow_mul two_pos.le,
    ← rpow_mul hT₀.le, show (s - b') * (1 / 2 : ℝ) = (s - b') / 2 by ring,
    show 2 * (1 - (s - b')) * (1 / 2 : ℝ) = 1 - (s - b') by ring]

private theorem eLpNorm_schur_conv_le (k f : ℝ → ℝ≥0∞) (hk : Measurable k) (hf : Measurable f) :
    eLpNorm (fun τ ↦ ∫⁻ η, k (τ - η) * f η) 2 volume ≤ (∫⁻ ζ, k ζ) * eLpNorm f 2 volume := by
  have h := TauCeti.eLpNorm_lintegral_mul_le (μ := volume) (ν := volume)
    (k := fun τ η ↦ k (τ - η)) (hk.comp (measurable_fst.sub measurable_snd)).aemeasurable
    (g := f) hf.aemeasurable (p := 2) one_le_two (A := ∫⁻ ζ, k ζ) (B := ∫⁻ ζ, k ζ)
    (.of_forall fun τ ↦ (lintegral_sub_left_eq_self k τ).le)
    (.of_forall fun η ↦ (lintegral_sub_right_eq_self k η).le)
  rw [ENNReal.toReal_ofNat, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)] at h
  simpa only [sub_add_cancel, ENNReal.rpow_one] using h

private theorem fourier_high_prod_eq (θ : 𝓢(ℝ, ℂ)) {T : ℝ} (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ)) (τ : ℝ) :
    𝓕 (fun t : ℝ ↦ θ (t / T) * ∫ η : ℝ, fourierExp t η * highFreqQuot T g η) τ =
      ∫ η : ℝ, 𝓕 (dilate θ T) (τ - η) * highFreqQuot T g η := by
  have hexp_eq (t x : ℝ) :
      ((Real.fourierChar (-inner ℝ t x) : Circle) : ℂ) = fourierExp (-t) x := by
    rw [Real.fourierChar_apply, fourierExp]
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; congr 1; ring
  rw [Real.fourier_eq]
  have hinner (t : ℝ) : Real.fourierChar (-inner ℝ t τ) •
        (θ (t / T) * ∫ η : ℝ, fourierExp t η * highFreqQuot T g η) =
      ∫ η : ℝ, (fourierExp (-t) (τ - η) * θ (t / T)) * highFreqQuot T g η := by
    rw [Circle.smul_def, smul_eq_mul, hexp_eq, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    have hm : fourierExp (-t) τ * fourierExp t η = fourierExp (-t) (τ - η) := by
      dsimp only [fourierExp]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination θ (t / T) * highFreqQuot T g η * hm
  simp_rw [hinner]
  have hprod_int : Integrable (Function.uncurry fun t η : ℝ ↦
      (fourierExp (-t) (τ - η) * θ (t / T)) * highFreqQuot T g η) (volume.prod volume) :=
    ((integrable_dilate θ hT₀).norm.mul_prod (integrable_highFreqQuot hT₀ g).norm).mono'
      ((((by fun_prop : Measurable fun p : ℝ × ℝ ↦ fourierExp (-p.1) (τ - p.2)).mul
        (θ.continuous.comp (continuous_fst.div_const T)).measurable).mul
        ((measurable_highFreqQuot T g).comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Function.uncurry, norm_mul, norm_mul, norm_fourierExp, one_mul])
  rw [integral_integral_swap hprod_int]; refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only; rw [integral_mul_const, Real.fourier_eq]; congr 1
  exact integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only [dilate]; rw [Circle.smul_def, smul_eq_mul, hexp_eq])

private theorem eLpNorm_besselEnorm_high_prod_le (θ : 𝓢(ℝ, ℂ)) {b' b T : ℝ}
    (hb'₂ : b' ≤ 0) (hb₁ : 0 ≤ b) (hb₂ : b ≤ b' + 1) (hT₀ : 0 < T) (hT₁ : T ≤ 1) (g : 𝓢(ℝ, ℂ)) :
    let v : ℝ → ℂ := fun t ↦ θ (t / T) * ∫ η : ℝ, fourierExp t η * highFreqQuot T g η
    eLpNorm (besselEnorm b v) 2 volume ≤
      ENNReal.ofReal ((2 ^ (b / 2) / (2 * π) *
        (2 ^ (-b' / 2) * (∫ w : ℝ, (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) +
          2 ^ ((b - b') / 2) * (∫ w : ℝ, ‖𝓕 θ w‖))) * T ^ (1 - (b - b')) * bNorm b' g) := by
  intro v; have hb_le_one : b ≤ 1 := by linarith
  set FθT : ℝ → ℝ := fun ζ ↦ ‖𝓕 (dilate θ T) ζ‖
  have hFθT_m : Measurable FθT := measurable_norm_fourier_dilate θ hT₀
  set k₁ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal ((1 + ζ ^ 2) ^ (b / 2) * FθT ζ)
  set f₁ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + η ^ 2) ^ ((0 : ℝ) / 2) * ‖highFreqQuot T g η‖)
  set k₂ : ℝ → ℝ≥0∞ := fun ζ ↦ ENNReal.ofReal (FθT ζ)
  set f₂ : ℝ → ℝ≥0∞ := fun η ↦ ENNReal.ofReal ((1 + η ^ 2) ^ (b / 2) * ‖highFreqQuot T g η‖)
  set I₁ : ℝ → ℝ≥0∞ := fun τ ↦ ∫⁻ η, k₁ (τ - η) * f₁ η
  set I₂ : ℝ → ℝ≥0∞ := fun τ ↦ ∫⁻ η, k₂ (τ - η) * f₂ η
  have hk₁_m : Measurable k₁ :=
    ENNReal.measurable_ofReal.comp ((continuous_one_add_sq_rpow (b / 2)).measurable.mul hFθT_m)
  have hf_m (s : ℝ) : Measurable fun η ↦
      ENNReal.ofReal ((1 + η ^ 2) ^ (s / 2) * ‖highFreqQuot T g η‖) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_one_add_sq_rpow _).measurable.mul (measurable_highFreqQuot T g).norm)
  have hpt (τ : ℝ) : besselEnorm b v τ ≤ ENNReal.ofReal (2 ^ (b / 2)) * (I₁ τ + I₂ τ) := by
    rw [besselEnorm, fourier_high_prod_eq θ hT₀ g τ, ENNReal.ofReal_mul (by positivity),
      ofReal_norm]
    have h1 := mul_le_mul_right (eNorm_integral_le_lintegral_eNorm (μ := volume)
      fun η ↦ 𝓕 (dilate θ T) (τ - η) * highFreqQuot T g η) (ENNReal.ofReal ((1 + τ ^ 2) ^ (b / 2)))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    refine h1.trans ((lintegral_mono (g := fun η ↦ ENNReal.ofReal (2 ^ (b / 2)) *
        (k₁ (τ - η) * f₁ η) + ENNReal.ofReal (2 ^ (b / 2)) * (k₂ (τ - η) * f₂ η))
      fun η ↦ ?_).trans_eq ?_)
    · rw [← ofReal_norm, norm_mul, ← ENNReal.ofReal_mul (by positivity)]
      have hwt : (1 + τ ^ 2) ^ (b / 2) ≤
          2 ^ (b / 2) * ((1 + (τ - η) ^ 2) ^ (b / 2) + (1 + η ^ 2) ^ (b / 2)) :=
        ((rpow_le_rpow (by positivity) (show 1 + τ ^ 2 ≤ 2 * ((1 + (τ - η) ^ 2) + (1 + η ^ 2)) by
              nlinarith [sq_nonneg ((τ - η) - η)]) (by linarith)).trans
          (show (2 * ((1 + (τ - η) ^ 2) + (1 + η ^ 2))) ^ (b / 2) ≤
              (2 * (1 + (τ - η) ^ 2)) ^ (b / 2) + (2 * (1 + η ^ 2)) ^ (b / 2) by
            rw [mul_add]; exact add_rpow_le_rpow_add_of_le_one (by positivity) (by positivity)
              (by linarith))).trans_eq
          (by rw [mul_rpow (by norm_num) (by positivity), mul_rpow (by norm_num) (by positivity)]
              ring)
      dsimp only [k₁, f₁, k₂, f₂]; simp only [zero_div, rpow_zero, one_mul]
      repeat rw [← ENNReal.ofReal_mul (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right hwt
        (mul_nonneg (norm_nonneg (𝓕 (dilate θ T) (τ - η))) (norm_nonneg (highFreqQuot T g η)))
      linarith
    · rw [lintegral_add_left (f := fun η ↦ ENNReal.ofReal (2 ^ (b / 2)) * (k₁ (τ - η) * f₁ η))
          (((hk₁_m.comp (measurable_const.sub measurable_id)).mul (hf_m 0)).const_mul _),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_add]
  have hk₁_int : ∫⁻ ζ, k₁ ζ ≤
      ENNReal.ofReal (T ^ (-b) * ∫ w : ℝ, (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) := by
    have hint_w : Integrable (fun w : ℝ ↦ (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) volume :=
      ((𝓕 θ).integrable_one_add_norm_sq_rpow_mul_norm (ν := volume) (1 / 2 : ℝ)).congr
        (.of_forall fun _ ↦ by simp)
    have hpt_w (w : ℝ) : (1 + (w / T) ^ 2) ^ (b / 2) * ‖𝓕 θ w‖ ≤
        T ^ (-b) * ((1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) := by
      simpa only [show -2 * (b / 2) = -b by ring, mul_assoc] using mul_le_mul_of_nonneg_right
        (bessel_dilate_weight_le (p := b / 2) (q := 1 / 2) hT₀ hT₁ (by linarith) (by linarith) w)
        (norm_nonneg (𝓕 θ w))
    have hint_wT : Integrable (fun w : ℝ ↦ (1 + (w / T) ^ 2) ^ (b / 2) * ‖𝓕 θ w‖) volume :=
      (hint_w.const_mul (T ^ (-b))).mono'
        (((continuous_one_add_sq_rpow (b / 2)).comp (continuous_id.div_const T)).mul
          (𝓕 θ).continuous.norm).aestronglyMeasurable
        (.of_forall fun w ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_w w)
    rw [show ∫⁻ ζ, k₁ ζ = ENNReal.ofReal (∫ w : ℝ, (1 + (w / T) ^ 2) ^ (b / 2) * ‖𝓕 θ w‖) by
        rw [← lintegral_ofReal_mul_comp_mul_left hint_wT (fun _ ↦ by positivity) hT₀]
        exact lintegral_congr fun ζ ↦ congrArg ENNReal.ofReal <| by
          dsimp only [FθT]; rw [norm_fourier_dilate θ hT₀, mul_div_cancel_left₀ ζ hT₀.ne']; ring,
      ← integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (integral_mono hint_wT (hint_w.const_mul _) hpt_w)
  have hk₂_int : ∫⁻ ζ, k₂ ζ = ENNReal.ofReal (∫ w : ℝ, ‖𝓕 θ w‖) := by
    rw [← lintegral_ofReal_mul_comp_mul_left ((𝓕 θ).integrable (μ := volume)).norm
      (fun _ ↦ norm_nonneg _) hT₀]
    exact lintegral_congr fun ζ ↦ by dsimp only [k₂, FθT]; rw [norm_fourier_dilate θ hT₀]
  have hI1 : eLpNorm I₁ 2 volume ≤ ENNReal.ofReal ((2 ^ (-b' / 2) / (2 * π)) *
      (∫ w : ℝ, (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) * T ^ (1 - (b - b')) * bNorm b' g) := by
    have hf1 := eLpNorm_besselWeight_high_div_le g hb'₂ le_rfl (by linarith) hT₀ hT₁
    simp only [zero_sub, sub_neg_eq_add] at hf1
    refine ((eLpNorm_schur_conv_le k₁ f₁ hk₁_m (hf_m 0)).trans
      (mul_le_mul' hk₁_int hf1)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hTexp : T ^ (-b) * T ^ (1 + b') = T ^ (1 - (b - b')) := by
      rw [← rpow_add hT₀]; congr 1; ring
    linear_combination (2 ^ (-b' / 2) / (2 * π)) * (∫ w : ℝ, (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) *
      bNorm b' g * hTexp
  have hI2 : eLpNorm I₂ 2 volume ≤ ENNReal.ofReal ((2 ^ ((b - b') / 2) / (2 * π)) *
      (∫ w : ℝ, ‖𝓕 θ w‖) * T ^ (1 - (b - b')) * bNorm b' g) := by
    refine ((eLpNorm_schur_conv_le k₂ f₂ (ENNReal.measurable_ofReal.comp hFθT_m) (hf_m b)).trans
      (mul_le_mul' hk₂_int.le
        (eLpNorm_besselWeight_high_div_le g hb'₂ hb₁ hb₂ hT₀ hT₁))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ norm_nonneg _)]; congr 1; ring
  refine (eLpNorm_mono_eNorm (g := fun τ ↦ ENNReal.ofReal (2 ^ (b / 2)) * (I₁ + I₂) τ)
    (measurable_besselEnorm (integrable_high_prod θ hT₀ g) b).aestronglyMeasurable
    fun τ ↦ by simpa only [eNorm_eq_self, Pi.add_apply] using hpt τ).trans ?_
  rw [eLpNorm_const_mul_ennreal_of_pos (by norm_num)]
  refine (mul_le_mul_right ((eLpNorm_add_le one_le_two).trans (add_le_add hI1 hI2)) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private theorem cutoffPrimitiveSchwartz_split (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ) {T : ℝ}
    (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    cutoffPrimitiveSchwartz θ hθ hT₀ g t =
      (∑' k : ℕ, lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t) +
        θ (t / T) * (∫ η : ℝ, fourierExp t η * highFreqQuot T g η) -
        (∫ η : ℝ, highFreqQuot T g η) * θ (t / T) := by
  have hShigh_eq : highSet T = (lowSet T)ᶜ := by ext τ; simp [lowSet, highSet]
  rw [cutoffPrimitiveSchwartz_apply, cutoffPrimitiveFun_apply]
  set g_low : ℝ → ℂ := fun s ↦ ∫ τ in lowSet T, fourierExp s τ * 𝓕 g τ
  set g_high : ℝ → ℂ := fun s ↦ ∫ τ in highSet T, fourierExp s τ * 𝓕 g τ
  have hg_eq (s : ℝ) : g s = g_low s + g_high s := by
    rw [schwartz_eq_integral_fourierExp g s]
    have hint : Integrable (fun τ : ℝ ↦ fourierExp s τ * 𝓕 g τ) volume :=
      ((𝓕 g).integrable (μ := volume)).norm.mono' (by fun_prop)
        (.of_forall fun _ ↦ by rw [norm_mul, norm_fourierExp, one_mul])
    dsimp only [g_low, g_high]; rw [hShigh_eq]
    exact (integral_add_compl (measurableSet_lowSet T) hint).symm
  have hg_cont (S' : Set ℝ) : Continuous fun s : ℝ ↦ ∫ τ in S', fourierExp s τ * 𝓕 g τ :=
    continuous_of_dominated (bound := fun τ ↦ ‖𝓕 g τ‖)
      (fun s ↦ (by fun_prop : Continuous fun τ : ℝ ↦ fourierExp s τ * 𝓕 g τ).aestronglyMeasurable)
      (fun _ ↦ .of_forall fun _ ↦ by rw [norm_mul, norm_fourierExp, one_mul])
      (((𝓕 g).integrable (μ := volume)).norm.integrableOn) (.of_forall fun _ ↦ by fun_prop)
  have hfub (S' : Set ℝ) : Integrable (Function.uncurry fun s τ : ℝ ↦ fourierExp s τ * 𝓕 g τ)
      ((volume.restrict (Set.uIoc 0 t)).prod (volume.restrict S')) :=
    ((integrableOn_const (by simp) : Integrable (fun _ : ℝ ↦ (1 : ℝ)) _).mul_prod
      (((𝓕 g).integrable (μ := volume)).norm.integrableOn)).mono'
      (by fun_prop : Continuous (Function.uncurry fun s τ : ℝ ↦
        fourierExp s τ * 𝓕 g τ)).aestronglyMeasurable
      (.of_forall fun _ ↦ by rw [Function.uncurry, norm_mul, norm_fourierExp, one_mul])
  have hlow_eq : θ (t / T) * ∫ s in (0 : ℝ)..t, g_low s =
      ∑' k : ℕ, lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t := by
    set c : ℕ → ℂ := fun k ↦ (t : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)
    rw [show ∫ s in (0 : ℝ)..t, g_low s =
        ∫ τ in lowSet T, (∫ s in (0 : ℝ)..t, fourierExp s τ) * 𝓕 g τ by
      rw [intervalIntegral_integral_swap (hfub (lowSet T))]
      exact setIntegral_congr_fun (measurableSet_lowSet T)
        fun _ _ ↦ intervalIntegral.integral_mul_const _ _]
    simp_rw [intervalIntegral_fourierExp_eq_tsum, ← tsum_mul_right]
    have htsum_int : ∫ τ in lowSet T, ∑' k : ℕ, (c k * (2 * π * Complex.I * τ) ^ k) * 𝓕 g τ =
        ∑' k : ℕ, ∫ τ in lowSet T, (c k * (2 * π * Complex.I * τ) ^ k) * 𝓕 g τ := by
      refine MeasureTheory.integral_tsum (fun k ↦ (by fun_prop : Continuous fun τ : ℝ ↦
          (c k * (2 * π * Complex.I * τ) ^ k) * 𝓕 g τ).aestronglyMeasurable) ?_
      have hterm (k : ℕ) : ∫⁻ τ in lowSet T, ‖(c k * (2 * π * Complex.I * τ) ^ k) * 𝓕 g τ‖ₑ ≤
          ENNReal.ofReal (|t| * ((2 * π * |t| / T) ^ k / (k.factorial : ℝ)) *
            ∫ τ : ℝ, ‖𝓕 g τ‖) := by
        refine (setLIntegral_mono_ae (g := fun τ ↦ ENNReal.ofReal
          (|t| * ((2 * π * |t| / T) ^ k / (k.factorial : ℝ)) * ‖𝓕 g τ‖)) (by fun_prop) ?_).trans
          ((lintegral_mono_set (Set.subset_univ _)).trans_eq <| by
            rw [Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
              ((((𝓕 g).integrable (μ := volume)).norm).const_mul _)
              (.of_forall fun _ ↦ by positivity), integral_const_mul])
        filter_upwards with τ hτ
        rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_; dsimp only [c]
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_two_pi_I_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
          Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
        have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
        have hpow : |t| ^ (k + 1) * (2 * π * |τ|) ^ k ≤ |t| * (2 * π * |t| / T) ^ k := by
          rw [pow_succ', mul_assoc, ← mul_pow, show 2 * π * |t| / T = |t| * (2 * π * (1 / T)) by
            ring]; gcongr
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left (by positivity) hfac_pos
          hfac).trans (div_le_div_of_nonneg_right hpow hfac_pos.le)) (norm_nonneg _)
      have hnn_int : 0 ≤ ∫ τ : ℝ, ‖𝓕 g τ‖ := integral_nonneg fun _ ↦ norm_nonneg _
      exact ((tsum_le_tsum hterm).trans_lt <| by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (((Real.summable_pow_div_factorial (2 * π * |t| / T)).mul_left |t|).mul_right _)]
        exact ENNReal.ofReal_lt_top).ne
    rw [htsum_int, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [show ∫ τ in lowSet T, (c k * (2 * π * Complex.I * τ) ^ k) * 𝓕 g τ =
          c k * ∫ τ in lowSet T, (2 * π * Complex.I * τ) ^ k * 𝓕 g τ by
        simp_rw [mul_assoc]; exact integral_const_mul _ _, dilate, powMulSchwartz_apply]
    dsimp only [lowFreqCoeff, c]
    rw [show (t : ℂ) ^ (k + 1) = (T : ℂ) ^ (k + 1) * ((t / T : ℝ) : ℂ) ^ (k + 1) by
      rw [Complex.ofReal_div, ← mul_pow, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hT₀.ne')]]
    ring
  have hhigh_eq : ∫ s in (0 : ℝ)..t, g_high s =
      (∫ η : ℝ, fourierExp t η * highFreqQuot T g η) - ∫ η : ℝ, highFreqQuot T g η := by
    rw [intervalIntegral_integral_swap (hfub (highSet T))]
    have hint_t : Integrable (fun η : ℝ ↦ fourierExp t η * highFreqQuot T g η) volume :=
      (integrable_highFreqQuot hT₀ g).norm.mono' ((by fun_prop : Continuous fun η : ℝ ↦
        fourierExp t η).aestronglyMeasurable.mul (measurable_highFreqQuot T g).aestronglyMeasurable)
        (.of_forall fun _ ↦ by rw [norm_mul, norm_fourierExp, one_mul])
    rw [← integral_sub hint_t (integrable_highFreqQuot hT₀ g),
      show (fun η : ℝ ↦ fourierExp t η * highFreqQuot T g η - highFreqQuot T g η) =
          (highSet T).indicator (fun η : ℝ ↦
            (fourierExp t η - 1) * (𝓕 g η / (2 * π * Complex.I * η))) from funext fun η ↦ by
        by_cases hη : η ∈ highSet T <;> simp [highFreqQuot, hη, sub_mul],
      integral_indicator (measurableSet_highSet T)]
    refine setIntegral_congr_fun (measurableSet_highSet T) fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_mul_const]
    have hτne : τ ≠ 0 := fun h0 ↦ by subst h0; simp [highSet] at hτ; linarith [div_pos one_pos hT₀]
    set z : ℂ := 2 * π * Complex.I * τ
    have hz : z ≠ 0 := by simp [z, pi_ne_zero, Complex.I_ne_zero, hτne]
    rw [show ∫ s in (0 : ℝ)..t, fourierExp s τ = ∫ s in (0 : ℝ)..t, Complex.exp (z * s) from
          intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [fourierExp, z]; congr 1; ring,
      intervalIntegral_exp_mul hz t,
      show z * (t : ℂ) = 2 * π * Complex.I * t * τ by dsimp only [z]; ring]
    dsimp only [fourierExp, z]; ring
  rw [show (g : ℝ → ℂ) = fun s ↦ g_low s + g_high s from funext hg_eq,
    intervalIntegral.integral_add ((hg_cont (lowSet T)).intervalIntegrable 0 t)
      ((hg_cont (highSet T)).intervalIntegrable 0 t), mul_add, hlow_eq, hhigh_eq, mul_sub]; ring

private theorem norm_lowFreqCoeff_le (g : 𝓢(ℝ, ℂ)) {b' T : ℝ}
    (hb'₂ : b' ≤ 0) (hT₀ : 0 < T) (hT₁ : T ≤ 1) (k : ℕ) :
    ‖lowFreqCoeff T g k‖ ≤ ((2 * π) ^ k / ((k + 1).factorial : ℝ)) *
      (2 ^ ((1 - b') / 2) * T ^ (1 / 2 + b') * bNorm b' g) := by
  dsimp only [lowFreqCoeff]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hT₀.le,
    Complex.norm_natCast]
  have hpt : ∀ τ ∈ lowSet T, ‖(2 * π * Complex.I * τ) ^ k * 𝓕 g τ‖ ≤ (2 * π / T) ^ k * ‖𝓕 g τ‖ :=
    fun τ hτ ↦ by
      rw [norm_mul, norm_pow, norm_two_pi_I_mul, show 2 * π / T = 2 * π * (1 / T) by ring]
      gcongr; exact hτ
  have hint_bd : ‖∫ τ in lowSet T, (2 * π * Complex.I * τ) ^ k * 𝓕 g τ‖ ≤
      (2 * π / T) ^ k * ∫ τ in lowSet T, ‖𝓕 g τ‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_; rw [← integral_const_mul]
    have hdom := (((𝓕 g).integrable (μ := volume)).norm.const_mul ((2 * π / T) ^ k)).integrableOn
      (s := lowSet T)
    refine setIntegral_mono_on (hdom.mono' (by fun_prop : Continuous fun τ : ℝ ↦
      ‖(2 * π * Complex.I * τ) ^ k * 𝓕 g τ‖).aestronglyMeasurable ?_) hdom (measurableSet_lowSet T)
      hpt
    filter_upwards [ae_restrict_mem (measurableSet_lowSet T)] with τ hτ
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt τ hτ
  refine (mul_le_mul_of_nonneg_left (hint_bd.trans (mul_le_mul_of_nonneg_left
    (setIntegral_norm_fourier_low_le g hb'₂ hT₀ hT₁) (by positivity))) (by positivity)).trans_eq ?_
  rw [div_pow, pow_succ, show (1 / 2 + b' : ℝ) = 1 + (b' - 1 / 2) by ring, rpow_add hT₀, rpow_one]
  field_simp [hT₀.ne']

private theorem fourier_lowFreqSeries_eq (θ : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : tsupport (θ : ℝ → ℂ) ⊆ Set.Icc (-R) R) {T : ℝ} (hT₀ : 0 < T) (g : 𝓢(ℝ, ℂ))
    (ha_R : Summable fun k : ℕ ↦ ‖lowFreqCoeff T g k‖ * R ^ (k + 1)) (τ : ℝ) :
    𝓕 (fun t : ℝ ↦ ∑' k : ℕ, lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t) τ =
      ∑' k : ℕ, lowFreqCoeff T g k * 𝓕 (dilate (powMulSchwartz (k + 1) θ) T) τ := by
  rw [Real.fourier_eq]
  simp_rw [Circle.smul_def, smul_eq_mul, ← tsum_mul_left]
  have hne_top : (∑' k : ℕ, ∫⁻ t : ℝ, ‖((Real.fourierChar (-inner ℝ t τ) : Circle) : ℂ) *
      (lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t)‖ₑ) ≠ ⊤ := by
    have hterm (k : ℕ) : ∫⁻ t : ℝ, ‖((Real.fourierChar (-inner ℝ t τ) : Circle) : ℂ) *
        (lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t)‖ₑ ≤
        ENNReal.ofReal (‖lowFreqCoeff T g k‖ * R ^ (k + 1) * ∫ t : ℝ, ‖dilate θ T t‖) := by
      simp_rw [← ofReal_norm, norm_mul, Circle.norm_coe, one_mul]
      rw [← ofReal_integral_eq_lintegral_ofReal
          (((integrable_dilate (powMulSchwartz (k + 1) θ) hT₀).norm).const_mul _)
          (.of_forall fun _ ↦ by positivity), integral_const_mul, mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (integral_norm_powMulSchwartz_dilate_le θ hsupp hT₀ (k + 1)) (norm_nonneg _))
    have hnn : 0 ≤ ∫ t : ℝ, ‖dilate θ T t‖ := integral_nonneg fun _ ↦ norm_nonneg _
    exact ((tsum_le_tsum hterm).trans_lt <| by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (ha_R.mul_right _)]
      exact ENNReal.ofReal_lt_top).ne
  rw [MeasureTheory.integral_tsum (fun k ↦ (by fun_prop : Continuous fun t : ℝ ↦
      ((Real.fourierChar (-inner ℝ t τ) : Circle) : ℂ) *
        (lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t)).aestronglyMeasurable) hne_top]
  refine tsum_congr fun k ↦ ?_; rw [Real.fourier_eq, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp only [Circle.smul_def, smul_eq_mul]; ring)

private theorem eLpNorm_besselEnorm_low_le (θ : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : 1 ≤ R)
    (hsupp : tsupport (θ : ℝ → ℂ) ⊆ Set.Icc (-R) R) {b' b T : ℝ}
    (hb'₂ : b' ≤ 0) (hb₁ : 0 ≤ b) (hb_le_one : b ≤ 1) (hT₀ : 0 < T) (hT₁ : T ≤ 1) (g : 𝓢(ℝ, ℂ))
    (hu_low_int : Integrable (fun t : ℝ ↦
      ∑' k : ℕ, lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t) volume) :
    let u_low : ℝ → ℂ := fun t ↦
      ∑' k : ℕ, lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t
    eLpNorm (besselEnorm b u_low) 2 volume ≤
      ENNReal.ofReal ((2 ^ ((1 - b') / 2) * (4 * R * Real.exp (2 * π * R) * h1Norm θ)) *
        T ^ (1 - (b - b')) * bNorm b' g) := by
  intro u_low
  set φ : ℕ → ℝ → ℂ := fun k ↦ dilate (powMulSchwartz (k + 1) θ) T
  have ha_R : Summable fun k : ℕ ↦ ‖lowFreqCoeff T g k‖ * R ^ (k + 1) := by
    refine ((Real.summable_pow_div_factorial (2 * π * R)).mul_right
      (R * (2 ^ ((1 - b') / 2) * T ^ (1 / 2 + b') * bNorm b' g))).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    refine (mul_le_mul_of_nonneg_right ((norm_lowFreqCoeff_le g hb'₂ hT₀ hT₁ k).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hfac_pos hfac)
        (by positivity))) (by positivity)).trans_eq (by rw [mul_pow, pow_succ]; ring)
  set fk : ℕ → ℝ → ℝ≥0∞ := fun k τ ↦ ENNReal.ofReal ‖lowFreqCoeff T g k‖ * besselEnorm b (φ k) τ
  have hpt_low (τ : ℝ) : besselEnorm b u_low τ ≤ ∑' k : ℕ, fk k τ := by
    have hsum_k : Summable fun k : ℕ ↦ ‖lowFreqCoeff T g k * 𝓕 (φ k) τ‖ := by
      refine (ha_R.mul_right (∫ t : ℝ, ‖dilate θ T t‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        fun k ↦ ?_
      rw [norm_mul, mul_assoc, Real.fourier_eq]
      exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (by
        simpa only [Circle.norm_smul] using
          integral_norm_powMulSchwartz_dilate_le θ hsupp hT₀ (k + 1))) (norm_nonneg _)
    have htri : ‖𝓕 u_low τ‖ ≤ ∑' k : ℕ, ‖lowFreqCoeff T g k‖ * ‖𝓕 (φ k) τ‖ := by
      rw [fourier_lowFreqSeries_eq θ (by linarith) hsupp hT₀ g ha_R τ]
      exact (norm_tsum_le_tsum_norm hsum_k).trans_eq (tsum_congr fun _ ↦ norm_mul _ _)
    have hreal : (1 + τ ^ 2) ^ (b / 2) * ‖𝓕 u_low τ‖ ≤
        ∑' k : ℕ, ‖lowFreqCoeff T g k‖ * ((1 + τ ^ 2) ^ (b / 2) * ‖𝓕 (φ k) τ‖) :=
      (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq <| by
        rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq <|
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (((hsum_k.congr fun _ ↦ norm_mul _ _).mul_left ((1 + τ ^ 2) ^ (b / 2))).congr
          fun _ ↦ by ring)).trans (tsum_congr fun _ ↦ ENNReal.ofReal_mul (norm_nonneg _))
  have hfk_bd (k : ℕ) : eLpNorm (fk k) 2 volume ≤
      ENNReal.ofReal (((2 * π * R) ^ k / (k.factorial : ℝ)) *
        (2 ^ ((1 - b') / 2) * (4 * R * h1Norm θ) * T ^ (1 - (b - b')) * bNorm b' g)) := by
    rw [eLpNorm_const_mul_ennreal_of_pos (by norm_num)]
    have hdil := (eLpNorm_besselEnorm_dilate_le (powMulSchwartz (k + 1) θ) hb₁ hb_le_one
      hT₀ hT₁).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (h1Norm_powMulSchwartz_le hR hsupp (k + 1)) (by positivity)))
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (norm_lowFreqCoeff_le g hb'₂ hT₀ hT₁ k))
      hdil).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hTexp : T ^ (1 / 2 + b') * T ^ (1 / 2 - b) = T ^ (1 - (b - b')) := by
      rw [← rpow_add hT₀]; congr 1; ring
    have hfrac : (((k + 1 : ℕ) : ℝ) + 1) / ((k + 1).factorial : ℝ) ≤ 2 / (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hkfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [div_le_div_iff₀ (mul_pos hk1 hkfac) hkfac]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul := mul_le_mul_of_nonneg_right hfrac
      (show (0 : ℝ) ≤ (2 * π) ^ k * R ^ k * R * (2 ^ ((1 - b') / 2) * (2 * h1Norm θ) *
        (T ^ (1 / 2 + b') * T ^ (1 / 2 - b)) * bNorm b' g) by positivity)
    rw [← hTexp, mul_pow, pow_succ R]; ring_nf at hmul ⊢; linarith
  refine ((eLpNorm_mono_eNorm (g := fun τ ↦ ∑' k, fk k τ)
    (measurable_besselEnorm hu_low_int b).aestronglyMeasurable
    fun τ ↦ by simpa only [eNorm_eq_self] using hpt_low τ).trans (eLpNorm_tsum_le fun k ↦
      measurable_const.mul (measurable_besselEnorm (integrable_dilate _ hT₀) b))).trans
    ((tsum_le_tsum hfk_bd).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((Real.summable_pow_div_factorial (2 * π * R)).mul_right _),
    tsum_mul_right, show (∑' x : ℕ, (2 * π * R) ^ x / (x.factorial : ℝ)) = Real.exp (2 * π * R) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
  congr 1; ring

private theorem exists_norm_cutoffPrimitiveSchwartz_le (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ)
    {b' b : ℝ} (hb'₁ : -1 / 2 < b') (hb'₂ : b' ≤ 0) (hb₁ : 0 ≤ b) (hb₂ : b ≤ b' + 1) :
    ∃ C > 0, ∀ {T : ℝ} (hT₀ : 0 < T), T ≤ 1 → ∀ g : 𝓢(ℝ, ℂ),
      bNorm b (cutoffPrimitiveSchwartz θ hθ hT₀ g) ≤ (C * T ^ (1 - (b - b'))) * bNorm b' g := by
  have hb_le_one : b ≤ 1 := by linarith
  obtain ⟨R₀, hR₀⟩ := hθ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max 1 R₀; have hR : 1 ≤ R := le_max_left 1 R₀
  have hsupp : tsupport (θ : ℝ → ℂ) ⊆ Set.Icc (-R) R := fun s hs ↦ by
    have hmem := hR₀ hs
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact abs_le.mp (hmem.trans (le_max_right 1 R₀))
  set C_low : ℝ := 2 ^ ((1 - b') / 2) * (4 * R * Real.exp (2 * π * R) * h1Norm θ)
  set C_bdry : ℝ := (2 ^ ((1 - b') / 2) / (2 * π * Real.sqrt (1 + 2 * b'))) * h1Norm θ
  set C_prod : ℝ := 2 ^ (b / 2) / (2 * π) *
    (2 ^ (-b' / 2) * (∫ w : ℝ, (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖) +
      2 ^ ((b - b') / 2) * (∫ w : ℝ, ‖𝓕 θ w‖))
  have hC_low : 0 ≤ C_low := by positivity
  have hC_bdry : 0 ≤ C_bdry := by have := (by linarith : 0 < 1 + 2 * b'); positivity
  have hC_prod : 0 ≤ C_prod := by
    have : 0 ≤ ∫ w : ℝ, (1 + w ^ 2) ^ (1 / 2 : ℝ) * ‖𝓕 θ w‖ := integral_nonneg fun _ ↦ by positivity
    have : 0 ≤ ∫ w : ℝ, ‖𝓕 θ w‖ := integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  refine ⟨C_low + C_bdry + C_prod + 1, by linarith, fun {T} hT₀ hT₁ g ↦ ?_⟩
  set u := cutoffPrimitiveSchwartz θ hθ hT₀ g
  set u_low : ℝ → ℂ := fun t ↦ ∑' k : ℕ, lowFreqCoeff T g k * dilate (powMulSchwartz (k + 1) θ) T t
  set v : ℝ → ℂ := fun t ↦ θ (t / T) * ∫ η : ℝ, fourierExp t η * highFreqQuot T g η
  set h0 : ℂ := ∫ η : ℝ, highFreqQuot T g η
  have hθT_int := integrable_dilate θ hT₀; have hv_int := integrable_high_prod θ hT₀ g
  have hu_low_int : Integrable u_low volume := by
    rw [show u_low = fun t ↦ u t - v t + h0 * dilate θ T t from funext fun t ↦ by
      have := cutoffPrimitiveSchwartz_split θ hθ hT₀ g t
      dsimp only [u, u_low, v, h0, dilate]; rw [this]; ring]
    exact ((u.integrable (μ := volume)).sub hv_int).add (hθT_int.const_mul h0)
  have hFu_split (τ : ℝ) : 𝓕 (u : ℝ → ℂ) τ = 𝓕 u_low τ + 𝓕 v τ - h0 * 𝓕 (dilate θ T) τ := by
    rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
    have hint_mod {f : ℝ → ℂ} (hf : Integrable f volume) :
        Integrable (fun t : ℝ ↦ Real.fourierChar (-inner ℝ t τ) • f t) volume :=
      hf.norm.mono' ((by fun_prop : Continuous fun t : ℝ ↦
        ((Real.fourierChar (-inner ℝ t τ) : Circle) : ℂ)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable) (.of_forall fun _ ↦ by rw [Circle.norm_smul])
    rw [show (fun t : ℝ ↦ Real.fourierChar (-inner ℝ t τ) • u t) =
        fun t : ℝ ↦ (Real.fourierChar (-inner ℝ t τ) • u_low t +
          Real.fourierChar (-inner ℝ t τ) • v t) -
          h0 * (Real.fourierChar (-inner ℝ t τ) • dilate θ T t) from funext fun t ↦ by
      rw [cutoffPrimitiveSchwartz_split θ hθ hT₀ g t]
      simp only [Circle.smul_def, smul_eq_mul]; dsimp only [u, u_low, v, h0, dilate]; ring]
    refine (integral_sub ((hint_mod hu_low_int).add (hint_mod hv_int))
      ((hint_mod hθT_int).const_mul h0)).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add (hint_mod hu_low_int) (hint_mod hv_int), integral_const_mul]
  have hBdry_L2 : eLpNorm (fun τ ↦ ENNReal.ofReal ‖h0‖ * besselEnorm b (dilate θ T) τ) 2 volume ≤
      ENNReal.ofReal (C_bdry * T ^ (1 - (b - b')) * bNorm b' g) := by
    have hh0 : ‖h0‖ ≤ (2 ^ ((1 - b') / 2) / (2 * π * Real.sqrt (1 + 2 * b'))) * T ^ (1 / 2 + b') *
        bNorm b' g := by
      rw [show h0 = ∫ τ in highSet T, 𝓕 g τ / (2 * π * Complex.I * τ) from
        integral_indicator (measurableSet_highSet T)]
      exact (norm_integral_le_integral_norm _).trans
        (setIntegral_norm_fourier_high_div_le g hb'₁ hb'₂ hT₀ hT₁)
    rw [eLpNorm_const_mul_ennreal_of_pos (by norm_num)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hh0)
      (eLpNorm_besselEnorm_dilate_le θ hb₁ hb_le_one hT₀ hT₁)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hTexp : T ^ (1 / 2 + b') * T ^ (1 / 2 - b) = T ^ (1 - (b - b')) := by
      rw [← rpow_add hT₀]; congr 1; ring
    dsimp only [C_bdry]
    linear_combination (2 ^ ((1 - b') / 2) / (2 * π * Real.sqrt (1 + 2 * b')) * h1Norm θ) *
      bNorm b' g * hTexp
  have hpt_all (τ : ℝ) : besselEnorm b (u : ℝ → ℂ) τ ≤
      (besselEnorm b u_low + besselEnorm b v +
        fun τ ↦ ENNReal.ofReal ‖h0‖ * besselEnorm b (dilate θ T) τ) τ := by
    dsimp only [Pi.add_apply, besselEnorm]
    rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htri : ‖𝓕 (u : ℝ → ℂ) τ‖ ≤ ‖𝓕 u_low τ‖ + ‖𝓕 v τ‖ + ‖h0‖ * ‖𝓕 (dilate θ T) τ‖ := by
      rw [hFu_split τ, ← norm_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [show (0 : ℝ) ≤ (1 + τ ^ 2) ^ (b / 2) by positivity]
  have htot : eLpNorm (besselEnorm b (u : ℝ → ℂ)) 2 volume ≤
      ENNReal.ofReal (((C_low + C_bdry + C_prod + 1) * T ^ (1 - (b - b'))) * bNorm b' g) := by
    have h2 := add_le_add (add_le_add
      (eLpNorm_besselEnorm_low_le θ hR hsupp hb'₂ hb₁ hb_le_one hT₀ hT₁ g hu_low_int)
      (eLpNorm_besselEnorm_high_prod_le θ hb'₂ hb₁ hb₂ hT₀ hT₁ g)) hBdry_L2
    refine ((eLpNorm_mono_eNorm (g := besselEnorm b u_low + besselEnorm b v +
        fun τ ↦ ENNReal.ofReal ‖h0‖ * besselEnorm b (dilate θ T) τ)
      (measurable_besselEnorm (u.integrable (μ := volume)) b).aestronglyMeasurable
      fun τ ↦ by simpa only [eNorm_eq_self] using hpt_all τ).trans
      (((eLpNorm_add_le one_le_two).trans (add_le_add_left (eLpNorm_add_le one_le_two) _)).trans
        h2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [C_low, C_prod]; nlinarith [show (0 : ℝ) ≤ T ^ (1 - (b - b')) * bNorm b' g by
        positivity])
  rw [bNorm_eq_eLpNorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### Bounded extension `cutoffPrimitiveCLM` and Ginibre's estimate -/

private def extendOfNormBound {E Eₗ F : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup Eₗ] [NormedSpace ℂ Eₗ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : E →ₗ[ℂ] F) (e : E →ₗ[ℂ] Eₗ)
    (h_norm : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖) : Eₗ →L[ℂ] F :=
  ((((LinearMap.ker e).liftQ f (by
      obtain ⟨C, h⟩ := h_norm; intro x hx; have hx' := h x
      rw [LinearMap.mem_ker.mp hx, norm_zero, mul_zero] at hx'; exact norm_le_zero_iff.mp hx')).comp
      e.quotKerEquivRange.symm.toLinearMap).mkContinuousOfExistsBound
    (let ⟨C, h⟩ := h_norm; ⟨C, fun ⟨_, y, hxy⟩ ↦ by simpa [← hxy] using h y⟩)).extend
    (LinearMap.range e).subtypeL

private theorem extendOfNormBound_eq {E Eₗ F : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup Eₗ] [NormedSpace ℂ Eₗ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : E →ₗ[ℂ] F) (e : E →ₗ[ℂ] Eₗ) (h_dense : DenseRange e)
    (h_norm : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖) (x : E) :
    extendOfNormBound f e h_norm (e x) = f x := by
  have hsub_dense : DenseRange (LinearMap.range e).subtypeL := by
    rw [DenseRange, show Set.range (LinearMap.range e).subtypeL = Set.range e by ext y; simp]
    exact h_dense
  refine (ContinuousLinearMap.extend_eq _ hsub_dense
    isUniformEmbedding_subtype_val.isUniformInducing ⟨e x, LinearMap.mem_range_self e x⟩).trans ?_
  rw [LinearMap.mkContinuousOfExistsBound_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact congrArg _ (e.quotKerEquivRange.symm_apply_apply (Submodule.Quotient.mk x))

private theorem opNorm_extendOfNormBound_le {E Eₗ F : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup Eₗ] [NormedSpace ℂ Eₗ] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : E →ₗ[ℂ] F) (e : E →ₗ[ℂ] Eₗ) (h_dense : DenseRange e)
    (h_norm : ∃ C, ∀ x, ‖f x‖ ≤ C * ‖e x‖) {M : ℝ} (hM : 0 ≤ M)
    (h_bound : ∀ x, ‖f x‖ ≤ M * ‖e x‖) : ‖extendOfNormBound f e h_norm‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦
    h_dense.induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨x, rfl⟩; rw [extendOfNormBound_eq f e h_dense h_norm x]; exact h_bound x

/-- The bounded temporal cutoff Duhamel primitive operator `H^{b'}(ℝ) →L[ℂ] H^{b}(ℝ)` for a
compactly supported smooth cutoff `θ : 𝓢(ℝ, ℂ)`, exponents `-1 / 2 < b' ≤ 0`, `0 ≤ b ≤ b' + 1`,
and time scale `0 < T ≤ 1`. On Schwartz functions it agrees with `cutoffPrimitiveSchwartz`. -/
def cutoffPrimitiveCLM (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ) {b' b T : ℝ}
    (hb'₁ : -1 / 2 < b') (hb'₂ : b' ≤ 0) (hb₁ : 0 ≤ b) (hb₂ : b ≤ b' + 1)
    (hT₀ : 0 < T) (hT₁ : T ≤ 1) : H^{b'}(ℝ) →L[ℂ] H^{b}(ℝ) :=
  extendOfNormBound
    { toFun := fun g ↦
        SchwartzMap.toBesselPotentialSpaceCLM b 2 (cutoffPrimitiveSchwartz θ hθ hT₀ g)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
    (SchwartzMap.toBesselPotentialSpaceCLM b' 2).toLinearMap
    (let ⟨C, _, hC⟩ := exists_norm_cutoffPrimitiveSchwartz_le θ hθ hb'₁ hb'₂ hb₁ hb₂
     ⟨C * T ^ (1 - (b - b')), fun g ↦ hC hT₀ hT₁ g⟩)

@[simp]
theorem cutoffPrimitiveCLM_toBesselPotentialSpaceCLM (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ)
    {b' b T : ℝ} (hb'₁ : -1 / 2 < b') (hb'₂ : b' ≤ 0) (hb₁ : 0 ≤ b) (hb₂ : b ≤ b' + 1)
    (hT₀ : 0 < T) (hT₁ : T ≤ 1) (g : 𝓢(ℝ, ℂ)) :
    cutoffPrimitiveCLM θ hθ hb'₁ hb'₂ hb₁ hb₂ hT₀ hT₁
        (SchwartzMap.toBesselPotentialSpaceCLM b' 2 g) =
      SchwartzMap.toBesselPotentialSpaceCLM b 2 (cutoffPrimitiveSchwartz θ hθ hT₀ g) :=
  extendOfNormBound_eq _ _ (SchwartzMap.denseRange_toBesselPotentialSpaceCLM b' (by norm_num)) _ g

/-- **Ginibre's temporal cutoff Duhamel primitive estimate**: for a compactly supported smooth
cutoff `θ : 𝓢(ℝ, ℂ)` and exponents `-1 / 2 < b' ≤ 0`, `0 ≤ b ≤ b' + 1`, there exists `C > 0`
independent of `T ∈ (0, 1]` such that
`‖cutoffPrimitiveCLM θ hθ hb'₁ hb'₂ hb₁ hb₂ hT₀ hT₁‖ ≤ C * T ^ (1 - (b - b'))`. -/
theorem exists_norm_cutoffPrimitiveCLM_le (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ)
    {b' b : ℝ} (hb'₁ : -1 / 2 < b') (hb'₂ : b' ≤ 0) (hb₁ : 0 ≤ b) (hb₂ : b ≤ b' + 1) :
    ∃ C > 0, ∀ {T : ℝ} (hT₀ : 0 < T) (hT₁ : T ≤ 1),
      ‖cutoffPrimitiveCLM θ hθ hb'₁ hb'₂ hb₁ hb₂ hT₀ hT₁‖ ≤ C * T ^ (1 - (b - b')) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_cutoffPrimitiveSchwartz_le θ hθ hb'₁ hb'₂ hb₁ hb₂
  exact ⟨C, hCpos, fun hT₀ hT₁ ↦ opNorm_extendOfNormBound_le _ _
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM b' (by norm_num)) _
    (by positivity) (fun g ↦ hC hT₀ hT₁ g)⟩

/-! ### Constant-1 sharpness counterexamples -/

private def bumpToSchwartz {c : ℝ} (b : ContDiffBump c) : 𝓢(ℝ, ℂ) :=
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
private theorem bumpToSchwartz_apply {c : ℝ} (b : ContDiffBump c) (t : ℝ) :
    bumpToSchwartz b t = (b t : ℂ) := rfl
private theorem bumpToSchwartz_intervalIntegral {c : ℝ} (b : ContDiffBump c) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, bumpToSchwartz b s = ((∫ s in (0 : ℝ)..t, b s : ℝ) : ℂ) := by
  simpa [bumpToSchwartz_apply] using Complex.ofRealCLM.intervalIntegral_comp_comm
    (b.continuous.intervalIntegrable (μ := volume) 0 t)

private theorem bump_intervalIntegral_ge {c : ℝ} (b : ContDiffBump c) (a d t : ℝ) (ha : 0 ≤ a)
    (had : a ≤ d) (hdt : d ≤ t) (h1 : ∀ s ∈ Set.Icc a d, b s = 1) :
    d - a ≤ ∫ s in (0 : ℝ)..t, b s := by
  have hi (x y : ℝ) := b.continuous.intervalIntegrable (μ := volume) x y
  have := intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a d)
  have := intervalIntegral.integral_add_adjacent_intervals (hi 0 d) (hi d t)
  have : 0 ≤ ∫ s in (0 : ℝ)..a, b s := intervalIntegral.integral_nonneg ha fun _ _ ↦ b.nonneg
  have : 0 ≤ ∫ s in d..t, b s := intervalIntegral.integral_nonneg hdt fun _ _ ↦ b.nonneg
  have hmid : d - a = ∫ s in a..d, b s := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦
      h1 s (Set.uIcc_of_le had ▸ hs), intervalIntegral.integral_const, smul_eq_mul, mul_one]
  linarith

/-- There exists an admissible smooth real cutoff `θ : 𝓢(ℝ, ℂ)` with `tsupport θ ⊆ [-2, 2]`,
`0 ≤ θ ≤ 1`, and `θ = 1` on `[-1, 1]`, together with `g ∈ H^{0}(ℝ)`, such that at `b = b' = 0`
and `T = 1` the cutoff primitive satisfies `‖cutoffPrimitiveCLM θ ... g‖ > 1 * ‖g‖`. -/
theorem exists_admissible_cutoff_not_norm_le_one :
    ∃ (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport (θ : ℝ → ℂ)) (g : H^{0}(ℝ)),
      tsupport (θ : ℝ → ℂ) ⊆ Set.Icc (-2) 2 ∧
      (∀ t : ℝ, (θ t).im = 0 ∧ 0 ≤ (θ t).re ∧ (θ t).re ≤ 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, θ t = 1) ∧
      1 * ‖g‖ < ‖cutoffPrimitiveCLM θ hθ (b' := 0) (b := 0) (T := 1)
        (by norm_num) le_rfl le_rfl (by norm_num) zero_lt_one le_rfl g‖ := by
  let bθ : ContDiffBump (0 : ℝ) := ⟨19 / 10, 2, by norm_num, by norm_num⟩
  let θ : 𝓢(ℝ, ℂ) := bumpToSchwartz bθ
  have hθ : HasCompactSupport (θ : ℝ → ℂ) := bθ.hasCompactSupport.comp_left Complex.ofReal_zero
  let bg : ContDiffBump (13 / 20 : ℝ) := ⟨3 / 5, 13 / 20, by norm_num, by norm_num⟩
  let g₀ : 𝓢(ℝ, ℂ) := bumpToSchwartz bg
  let g : H^{0}(ℝ) := SchwartzMap.toBesselPotentialSpaceCLM 0 2 g₀
  have hcb {c r x : ℝ} : x ∈ Metric.closedBall c r ↔ |x - c| ≤ r := by
    simp [Metric.mem_closedBall, Real.dist_eq]
  refine ⟨θ, hθ, g, ?_, fun t ↦ by simp [θ, bumpToSchwartz_apply, bθ.nonneg, bθ.le_one], ?_, ?_⟩
  · refine (tsupport_comp_subset Complex.ofReal_zero bθ).trans fun t ht ↦ ?_
    rw [bθ.tsupport_eq, hcb, sub_zero] at ht; exact abs_le.mp ht
  · intro t ht
    simp [θ, bumpToSchwartz_apply, bθ.one_of_mem_closedBall
      (hcb.mpr (by rw [sub_zero]; change |t| ≤ 19 / 10; linarith [abs_le.mpr ht]))]
  · rw [one_mul, cutoffPrimitiveCLM_toBesselPotentialSpaceCLM]
    let u₀ : 𝓢(ℝ, ℂ) := cutoffPrimitiveSchwartz θ hθ zero_lt_one g₀
    have hnorm0 (f : 𝓢(ℝ, ℂ)) : bNorm 0 f ^ 2 = ∫ s : ℝ, ‖f s‖ ^ 2 := by
      rw [bNorm, ← BesselPotentialSpace.norm_toLp_eq,
        SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero, norm_toLp_two_sq]
    have hg_upper : ∫ s : ℝ, ‖g₀ s‖ ^ 2 ≤ 13 / 10 := by
      have htsg : tsupport (g₀ : ℝ → ℂ) ⊆ Set.Icc 0 (13 / 10) :=
        (tsupport_comp_subset Complex.ofReal_zero bg).trans fun s hs ↦ by
          rw [bg.tsupport_eq, hcb] at hs; change |s - 13 / 20| ≤ 13 / 20 at hs
          have := abs_le.mp hs; exact ⟨by linarith, by linarith⟩
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (0 : ℝ) (13 / 10))
        fun s hs ↦ by simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hs (htsg h))]]
      exact (setIntegral_mono_on (g := fun _ ↦ (1 : ℝ))
        (integrable_sq_norm_schwartz g₀).integrableOn
        (continuousOn_const.integrableOn_Icc (μ := volume)) measurableSet_Icc fun s _ ↦ by
        simp only [g₀, bumpToSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg bg.nonneg]
        nlinarith [bg.nonneg (x := s), bg.le_one (x := s)]).trans_eq <| by
        rw [setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Icc_of_le (by norm_num)]; norm_num
    have hbg_one : ∀ s ∈ Set.Icc (1 / 20 : ℝ) (5 / 4), bg s = 1 := fun s hs ↦
      bg.one_of_mem_closedBall (hcb.mpr (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    have hnorm_u_eq (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (19 / 10)) :
        ‖u₀ t‖ ^ 2 = (∫ s in (0 : ℝ)..t, bg s) ^ 2 := by
      have hθt : θ t = 1 := by
        simp [θ, bumpToSchwartz_apply, bθ.one_of_mem_closedBall (hcb.mpr (by
          rw [sub_zero]; change |t| ≤ 19 / 10; exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))]
      simp only [u₀, cutoffPrimitiveSchwartz_apply, cutoffPrimitiveFun_apply, div_one, hθt,
        one_mul, g₀, bumpToSchwartz_intervalIntegral, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    set J₁ : Set ℝ := Set.Icc (1 / 20) (5 / 4); set J₂ : Set ℝ := Set.Icc (13 / 10) (19 / 10)
    have hJ₁_bd : 72 / 125 ≤ ∫ t in J₁, ‖u₀ t‖ ^ 2 := by
      rw [show (72 / 125 : ℝ) = ∫ t in J₁, (t - 1 / 20) ^ 2 by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
          (by norm_num : (1 / 20 : ℝ) ≤ 5 / 4),
          intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) (1 / 20), integral_pow]
        norm_num]
      refine setIntegral_mono_on
        ((by fun_prop : Continuous fun t : ℝ ↦ (t - 1 / 20) ^ 2).continuousOn.integrableOn_Icc
          (μ := volume)) (integrable_sq_norm_schwartz u₀).integrableOn measurableSet_Icc
        fun t ht ↦ ?_
      rw [hnorm_u_eq t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      have hge := bump_intervalIntegral_ge bg (1 / 20) t t
        (by norm_num) ht.1 le_rfl fun s hs ↦ hbg_one s ⟨hs.1, hs.2.trans ht.2⟩
      exact sq_le_sq' (by linarith [ht.1]) hge
    have hJ₂_bd : 216 / 250 ≤ ∫ t in J₂, ‖u₀ t‖ ^ 2 := by
      rw [show (216 / 250 : ℝ) = ∫ _ in J₂, (36 / 25 : ℝ) by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by norm_num)]; norm_num]
      refine setIntegral_mono_on (continuousOn_const.integrableOn_Icc (μ := volume))
        (integrable_sq_norm_schwartz u₀).integrableOn measurableSet_Icc fun t ht ↦ ?_
      rw [hnorm_u_eq t ⟨by linarith [ht.1], ht.2⟩]
      nlinarith [bump_intervalIntegral_ge bg (1 / 20) (5 / 4) t
        (by norm_num) (by norm_num) (by linarith [ht.1]) hbg_one]
    have hunion : (∫ t in J₁, ‖u₀ t‖ ^ 2) + ∫ t in J₂, ‖u₀ t‖ ^ 2 ≤ ∫ t : ℝ, ‖u₀ t‖ ^ 2 := by
      have hi := integrable_sq_norm_schwartz u₀
      rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
        measurableSet_Icc hi.integrableOn hi.integrableOn]
      exact setIntegral_le_integral hi (.of_forall fun _ ↦ sq_nonneg _)
    have hsq_lt : ‖g‖ ^ 2 < bNorm 0 u₀ ^ 2 := by
      change bNorm 0 g₀ ^ 2 < bNorm 0 u₀ ^ 2; rw [hnorm0 g₀, hnorm0 u₀]; linarith
    nlinarith [norm_nonneg g, norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀)]

/-- For every compactly supported smooth cutoff `θ : 𝓢(ℝ, ℂ)` with `θ = 1` on `[-1, 1]` and every
`T > 0`, there exists `g : 𝓢(ℝ, ℂ)` whose angular `H¹` norm of the cutoff primitive strictly
exceeds the `L²` norm of `g`. -/
theorem not_norm_cutoffPrimitive_angH1_le_one (θ : 𝓢(ℝ, ℂ)) (hθ : HasCompactSupport θ)
    (hθ1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, θ t = 1) {T : ℝ} (hT₀ : 0 < T) :
    ∃ g : 𝓢(ℝ, ℂ),
      ∫ τ : ℝ, ‖𝓕 g τ‖ ^ 2 <
        ∫ τ : ℝ, (1 + |2 * π * τ|) ^ 2 * ‖𝓕 (cutoffPrimitiveSchwartz θ hθ hT₀ g) τ‖ ^ 2 := by
  let bg : ContDiffBump (T / 2 : ℝ) := ⟨T / 4, T / 2, by positivity, by linarith⟩
  let g : 𝓢(ℝ, ℂ) := bumpToSchwartz bg; let u : 𝓢(ℝ, ℂ) := cutoffPrimitiveSchwartz θ hθ hT₀ g
  refine ⟨g, ?_⟩
  have hderiv_u : ∀ t ∈ Set.Ioo (0 : ℝ) T, deriv u t = g t := fun t ht ↦ by
    have hθ_loc : (u : ℝ → ℂ) =ᶠ[𝓝 t] fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, g s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      simp [u, cutoffPrimitiveSchwartz_apply, cutoffPrimitiveFun_apply,
        hθ1 _ ⟨le_trans (by norm_num) (div_pos hx.1 hT₀).le, (div_le_one hT₀).mpr hx.2.le⟩]
    rw [hθ_loc.deriv_eq]
    exact (intervalIntegral.integral_hasDerivAt_right (g.continuous.intervalIntegrable 0 t)
      (g.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) g.continuous.continuousAt).deriv
  have hg_le_du : ∫ t : ℝ, ‖g t‖ ^ 2 ≤ ∫ t : ℝ, ‖deriv u t‖ ^ 2 := by
    have hsupp_g : Function.support (g : ℝ → ℂ) ⊆ Set.Ioo 0 T := fun t ht ↦ by
      have hmem : t ∈ Function.support (bg : ℝ → ℝ) := fun h0 ↦
        ht (by simp [g, bumpToSchwartz_apply, h0])
      rw [bg.support_eq, Metric.mem_ball, Real.dist_eq] at hmem; change |t - T / 2| < T / 2 at hmem
      have := abs_lt.mp hmem; exact ⟨by linarith, by linarith⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo (0 : ℝ) T)
      fun t ht ↦ by simp [show g t = 0 by by_contra hne; exact ht (hsupp_g hne)],
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [← hderiv_u t ht]]
    exact setIntegral_le_integral (integrable_sq_norm_deriv_schwartz u)
      (.of_forall fun _ ↦ sq_nonneg _)
  have hu_pos : 0 < ∫ t : ℝ, ‖u t‖ ^ 2 := by
    refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
      (Ne.symm (mt SchwartzMap.integral_norm_sq_eq_zero_iff.mp fun h0 ↦ ?_))
    have hθ_at : θ ((3 * T / 4) / T) = 1 :=
      hθ1 _ ⟨by linarith [show (0 : ℝ) ≤ 3 * T / 4 / T by positivity],
        by rw [div_le_one hT₀]; linarith⟩
    have hre : (u (3 * T / 4)).re = ∫ s in (0 : ℝ)..(3 * T / 4), bg s := by
      simp [u, g, cutoffPrimitiveSchwartz_apply, cutoffPrimitiveFun_apply, hθ_at,
        bumpToSchwartz_intervalIntegral]
    have hge := bump_intervalIntegral_ge bg (T / 4) (3 * T / 4) (3 * T / 4)
      (by positivity) (by linarith) le_rfl fun s hs ↦ bg.one_of_mem_closedBall <| by
        rw [Metric.mem_closedBall, Real.dist_eq]; change |s - T / 2| ≤ T / 4
        exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [show u (3 * T / 4) = 0 by simp [h0], Complex.zero_re] at hre; linarith
  have hi0 := integrable_sq_norm_schwartz (𝓕 u)
  have hi1 : Integrable (fun τ : ℝ ↦ (2 * π * τ) ^ 2 * ‖𝓕 u τ‖ ^ 2) volume :=
    (((𝓕 u).integrable_norm_pow_mul_norm_sq (μ := volume) 2).const_mul ((2 * π) ^ 2)).congr
      (.of_forall fun τ ↦ by dsimp only; simp only [Real.norm_eq_abs, sq_abs]; ring)
  have hi_ang : Integrable (fun τ : ℝ ↦ (1 + |2 * π * τ|) ^ 2 * ‖𝓕 u τ‖ ^ 2) volume := by
    refine ((hi0.const_mul 2).add (hi1.const_mul 2)).mono' (by fun_prop) (.of_forall fun τ ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
    have hsq : (1 + |2 * π * τ|) ^ 2 ≤ 2 + 2 * (2 * π * τ) ^ 2 := by
      rw [← sq_abs (2 * π * τ)]; nlinarith [sq_nonneg (1 - |2 * π * τ|)]
    nlinarith [sq_nonneg ‖𝓕 u τ‖]
  calc ∫ τ : ℝ, ‖𝓕 g τ‖ ^ 2 = ∫ t : ℝ, ‖g t‖ ^ 2 := integral_norm_sq_fourier_eq g
    _ < (∫ t : ℝ, ‖u t‖ ^ 2) + ∫ t : ℝ, ‖deriv u t‖ ^ 2 := by linarith
    _ = ∫ τ : ℝ, (1 + (2 * π * τ) ^ 2) * ‖𝓕 u τ‖ ^ 2 := by
        rw [← integral_norm_sq_fourier_eq u, integral_norm_sq_deriv_eq_fourier u,
          ← integral_add hi0 hi1]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    _ ≤ ∫ τ : ℝ, (1 + |2 * π * τ|) ^ 2 * ‖𝓕 u τ‖ ^ 2 :=
        integral_mono ((hi0.add hi1).congr (.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring))
          hi_ang fun τ ↦ mul_le_mul_of_nonneg_right
            (by rw [← sq_abs (2 * π * τ)]; nlinarith [abs_nonneg (2 * π * τ)]) (sq_nonneg _)

end MeasureTheory
