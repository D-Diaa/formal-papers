module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Negative-Exponent Borell–Brascamp–Lieb and Cauchy Weighted Poincaré Inequalities

This file establishes the negative-exponent Borell–Brascamp–Lieb inequality on `ℝ` and on
`EuclideanSpace ℝ (Fin d)`, and deduces the Bobkov–Ledoux weighted Poincaré inequality for Cauchy
densities `(1 + ‖x‖ ^ 2) ^ (-β)` with `(d : ℝ) + 1 ≤ β`.

## Main declarations

* `PaperLib.MeasureTheory.negPowerMean`: the negative-exponent weighted power mean of two extended
  nonnegative reals, vanishing whenever either argument vanishes.
* `PaperLib.MeasureTheory.negPowerMean_lintegral_le_oneDim`: one-dimensional Borell–Brascamp–Lieb
  inequality for `-1 < p < 0`.
* `PaperLib.MeasureTheory.negPowerMean_lintegral_le_pi`: finite-product Borell–Brascamp–Lieb
  inequality on `Fin d → ℝ` for `p = -1 / b₀` with `(d : ℝ) < b₀`.
* `PaperLib.MeasureTheory.negPowerMean_lintegral_le_euclidean`: `d`-dimensional
  Borell–Brascamp–Lieb inequality on `EuclideanSpace ℝ (Fin d)` for `p = -1 / b₀` with
  `(d : ℝ) < b₀`.
* `PaperLib.MeasureTheory.cauchyWeight`: the Cauchy density `(1 + ‖x‖ ^ 2) ^ (-β)` on
  `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.MeasureTheory.integrable_cauchyWeight`,
  `PaperLib.MeasureTheory.integral_cauchyWeight_pos`: integrability and positivity of the total
  mass for `(d : ℝ) / 2 < β`.
* `PaperLib.MeasureTheory.bobkovLedoux_cauchy_poincare_mean_zero`: Bobkov–Ledoux weighted Poincaré
  inequality for smooth functions with bounded derivatives up to second order and zero Cauchy
  mean, for `(d : ℝ) + 1 ≤ β`.
* `PaperLib.MeasureTheory.bobkovLedoux_cauchy_poincare`,
  `PaperLib.MeasureTheory.bobkovLedoux_cauchy_poincare_lintegral`: uncentered infimum and `ℝ≥0∞`
  Lebesgue integral forms of the Bobkov–Ledoux weighted Poincaré inequality.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Part 1: Negative-exponent Borell–Brascamp–Lieb inequality -/

/-- The weighted power mean of exponent `p` and weight `θ` on `ℝ≥0∞`, set to `0` whenever either
argument vanishes (matching the convention `0 ^ p = +∞`, `(+∞) ^ p⁻¹ = 0` for `p < 0`). -/
noncomputable def negPowerMean (p θ : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then 0
  else (ENNReal.ofReal (1 - θ) * a ^ p + ENNReal.ofReal θ * b ^ p) ^ p⁻¹

theorem negPowerMean_def (p θ : ℝ) (a b : ℝ≥0∞) :
    negPowerMean p θ a b =
      if a = 0 ∨ b = 0 then 0
      else (ENNReal.ofReal (1 - θ) * a ^ p + ENNReal.ofReal θ * b ^ p) ^ p⁻¹ := by
  rfl

@[simp, grind =]
theorem negPowerMean_apply (p θ : ℝ) (a b : ℝ≥0∞) :
    negPowerMean p θ a b =
      if a = 0 ∨ b = 0 then 0
      else (ENNReal.ofReal (1 - θ) * a ^ p + ENNReal.ofReal θ * b ^ p) ^ p⁻¹ := by
  rfl

theorem negPowerMean_zero_left (p θ : ℝ) (b : ℝ≥0∞) : negPowerMean p θ 0 b = 0 := by simp

theorem negPowerMean_zero_right (p θ : ℝ) (a : ℝ≥0∞) : negPowerMean p θ a 0 = 0 := by simp

theorem negPowerMean_of_ne_zero {p θ : ℝ} {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    negPowerMean p θ a b =
      (ENNReal.ofReal (1 - θ) * a ^ p + ENNReal.ofReal θ * b ^ p) ^ p⁻¹ := by
  simp [ha, hb]

/-- On positive real arguments `a, b > 0`, `negPowerMean` agrees with `ENNReal.ofReal` of the real
`p`-power mean whenever `0 < θ < 1`. -/
theorem negPowerMean_ofReal {p θ a b : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (ha : 0 < a) (hb : 0 < b) :
    negPowerMean p θ (ENNReal.ofReal a) (ENNReal.ofReal b) =
      ENNReal.ofReal (((1 - θ) * a ^ p + θ * b ^ p) ^ p⁻¹) := by
  have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.2 ha).ne'
  have hb0 : ENNReal.ofReal b ≠ 0 := (ENNReal.ofReal_pos.2 hb).ne'
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  have hsum_pos : 0 < (1 - θ) * a ^ p + θ * b ^ p := by positivity
  rw [negPowerMean_of_ne_zero ha0 hb0, ENNReal.ofReal_rpow_of_pos ha,
    ENNReal.ofReal_rpow_of_pos hb, ← ENNReal.ofReal_mul h1θ.le, ← ENNReal.ofReal_mul hθ₀.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_rpow_of_pos hsum_pos]

/-- Monotonicity of `negPowerMean` in both arguments for `p < 0`. -/
theorem negPowerMean_mono {p θ : ℝ} (hp : p < 0) {a₁ a₂ b₁ b₂ : ℝ≥0∞}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    negPowerMean p θ a₁ b₁ ≤ negPowerMean p θ a₂ b₂ := by
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · simp
  rcases eq_or_ne b₁ 0 with rfl | hb₁
  · simp
  have ha₂ : a₂ ≠ 0 := ((pos_iff_ne_zero.2 ha₁).trans_le ha).ne'
  have hb₂ : b₂ ≠ 0 := ((pos_iff_ne_zero.2 hb₁).trans_le hb).ne'
  rw [negPowerMean_of_ne_zero ha₁ hb₁, negPowerMean_of_ne_zero ha₂ hb₂]
  refine ENNReal.rpow_le_rpow_of_nonpos ?_ (inv_nonpos.2 hp.le)
  exact add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow_of_nonpos ha hp.le) _)
    (mul_le_mul_right (ENNReal.rpow_le_rpow_of_nonpos hb hp.le) _)

/-- Diagonal evaluation of `negPowerMean` for `p ≠ 0` and `0 ≤ θ ≤ 1`. -/
theorem negPowerMean_self {p θ : ℝ} (hp : p ≠ 0) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (a : ℝ≥0∞) :
    negPowerMean p θ a a = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [negPowerMean_of_ne_zero ha ha, ← add_mul,
    ← ENNReal.ofReal_add (sub_nonneg.2 hθ₁) hθ₀, sub_add_cancel, ENNReal.ofReal_one, one_mul,
    ENNReal.rpow_rpow_inv hp]

/-- Positive homogeneity of `negPowerMean` for finite positive scalars and `p ≠ 0`. -/
theorem negPowerMean_mul {p θ : ℝ} (hp : p ≠ 0) {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞)
    (a b : ℝ≥0∞) :
    negPowerMean p θ (c * a) (c * b) = c * negPowerMean p θ a b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hcp0 : c ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hc₀) hc).ne'
  rw [negPowerMean_of_ne_zero (mul_ne_zero hc₀ ha) (mul_ne_zero hc₀ hb),
    negPowerMean_of_ne_zero ha hb, ENNReal.mul_rpow_of_ne_zero hc₀ ha,
    ENNReal.mul_rpow_of_ne_zero hc₀ hb,
    show ENNReal.ofReal (1 - θ) * (c ^ p * a ^ p) + ENNReal.ofReal θ * (c ^ p * b ^ p) =
      c ^ p * (ENNReal.ofReal (1 - θ) * a ^ p + ENNReal.ofReal θ * b ^ p) by ring]
  rcases eq_or_ne (ENNReal.ofReal (1 - θ) * a ^ p + ENNReal.ofReal θ * b ^ p) 0 with h0 | h0
  · rw [h0, mul_zero]
    rcases lt_or_gt_of_ne hp with hplt | hpgt
    · rw [ENNReal.zero_rpow_of_neg (inv_lt_zero.2 hplt), ENNReal.mul_top hc₀]
    · rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hpgt), mul_zero]
  · rw [ENNReal.mul_rpow_of_ne_zero hcp0 h0, ENNReal.rpow_rpow_inv hp]

/-- Continuity of `negPowerMean` along nondecreasing sequences when `p < 0`. -/
private theorem iSup_negPowerMean {p θ : ℝ} (hp : p < 0)
    {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n, negPowerMean p θ (a n) (b n)) = negPowerMean p θ (⨆ n, a n) (⨆ n, b n) := by
  apply le_antisymm (iSup_le fun n ↦ negPowerMean_mono hp (le_iSup a n) (le_iSup b n))
  rcases eq_or_ne (⨆ n, a n) 0 with hA | hA
  · simp [hA]
  rcases eq_or_ne (⨆ n, b n) 0 with hB | hB
  · simp [hB]
  obtain ⟨n₁, hn₁⟩ := lt_iSup_iff.1 (pos_iff_ne_zero.2 hA)
  obtain ⟨n₂, hn₂⟩ := lt_iSup_iff.1 (pos_iff_ne_zero.2 hB)
  set N := max n₁ n₂
  have haN (k : ℕ) : a (N + k) ≠ 0 :=
    (hn₁.trans_le (ha ((le_max_left n₁ n₂).trans (Nat.le_add_right N k)))).ne'
  have hbN (k : ℕ) : b (N + k) ≠ 0 :=
    (hn₂.trans_le (hb ((le_max_right n₁ n₂).trans (Nat.le_add_right N k)))).ne'
  have hshift {u : ℕ → ℝ≥0∞} (hu : Monotone u) :
      Tendsto (fun k ↦ u (N + k)) atTop (𝓝 (⨆ n, u n)) := by
    have hsup : (⨆ k, u (N + k)) = ⨆ n, u n :=
      le_antisymm (iSup_le fun k ↦ le_iSup u (N + k))
        (iSup_le fun n ↦ (hu (Nat.le_add_left n N)).trans (le_iSup (fun k ↦ u (N + k)) n))
    rw [← hsup]
    exact tendsto_atTop_iSup fun i j hij ↦ hu (Nat.add_le_add_left hij N)
  have hlim : Tendsto (fun k ↦ negPowerMean p θ (a (N + k)) (b (N + k))) atTop
      (𝓝 (negPowerMean p θ (⨆ n, a n) (⨆ n, b n))) := by
    have hcongr : (fun k ↦ negPowerMean p θ (a (N + k)) (b (N + k))) =
        fun k ↦ (ENNReal.ofReal (1 - θ) * a (N + k) ^ p +
          ENNReal.ofReal θ * b (N + k) ^ p) ^ p⁻¹ :=
      funext fun k ↦ negPowerMean_of_ne_zero (haN k) (hbN k)
    rw [hcongr, negPowerMean_of_ne_zero hA hB]
    refine ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (Tendsto.add ?_ ?_)
    · exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (hshift ha))
    · exact (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (hshift hb))
  exact le_of_tendsto hlim <| Eventually.of_forall fun k ↦
    le_iSup (fun n ↦ negPowerMean p θ (a n) (b n)) (N + k)

/-- Weighted AM-GM bridge (`α = 1 + p`, `β = -p`) comparing the `(p / (1 + p))`-power mean of
`A, B` normalized by the `p`-power mean of finite positive `F, G` against the weighted arithmetic
mean of `A / F` and `B / G`. -/
private theorem negPowerMean_le_weighted_lintegral_bound {p θ : ℝ}
    (hp₁ : -1 < p) (hp₀ : p < 0) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {F G : ℝ≥0∞} (hF0 : F ≠ 0) (hF : F ≠ ∞) (hG0 : G ≠ 0) (hG : G ≠ ∞) (A B : ℝ≥0∞) :
    (negPowerMean p θ F G)⁻¹ * negPowerMean (p / (1 + p)) θ A B ≤
      ENNReal.ofReal (1 - θ) * (F⁻¹ * A) + ENNReal.ofReal θ * (G⁻¹ * B) := by
  rcases eq_or_ne A 0 with rfl | hA0; · simp
  rcases eq_or_ne B 0 with rfl | hB0; · simp
  set q := p / (1 + p)
  have h1p : 0 < 1 + p := by linarith
  have hnegp : 0 < -p := by linarith
  have hq₀ : q < 0 := div_neg_of_neg_of_pos hp₀ h1p
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  rcases eq_or_ne A ∞ with rfl | hAtop
  · simp [ENNReal.mul_top (ENNReal.inv_ne_zero.2 hF),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 h1θ).ne']
  rcases eq_or_ne B ∞ with rfl | hBtop
  · simp [ENNReal.mul_top (ENNReal.inv_ne_zero.2 hG),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hθ₀).ne']
  set fR := F.toReal; set gR := G.toReal; set aR := A.toReal; set bR := B.toReal
  have hfR : 0 < fR := ENNReal.toReal_pos hF0 hF
  have hgR : 0 < gR := ENNReal.toReal_pos hG0 hG
  have haR : 0 < aR := ENNReal.toReal_pos hA0 hAtop
  have hbR : 0 < bR := ENNReal.toReal_pos hB0 hBtop
  set sR := (1 - θ) * fR ^ p + θ * gR ^ p
  set kR := sR ^ p⁻¹
  set tR := (1 - θ) * aR ^ q + θ * bR ^ q
  set mR := tR ^ q⁻¹
  have hsR_pos : 0 < sR := by positivity
  have hkR_pos : 0 < kR := by positivity
  have htR_pos : 0 < tR := by positivity
  have hmR_pos : 0 < mR := by positivity
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_toReal hG,
    ← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_toReal hBtop,
    negPowerMean_ofReal hθ₀ hθ₁ hfR hgR, negPowerMean_ofReal hθ₀ hθ₁ haR hbR,
    ← ENNReal.ofReal_inv_of_pos hkR_pos, ← ENNReal.ofReal_inv_of_pos hfR,
    ← ENNReal.ofReal_inv_of_pos hgR, ← ENNReal.ofReal_mul (inv_nonneg.2 hkR_pos.le),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hfR.le), ← ENNReal.ofReal_mul (inv_nonneg.2 hgR.le),
    inv_mul_eq_div, inv_mul_eq_div, inv_mul_eq_div, ← ENNReal.ofReal_mul h1θ.le,
    ← ENNReal.ofReal_mul hθ₀.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set U₁ := aR ^ q / tR; set U₂ := bR ^ q / tR
  set V₁ := fR ^ p / sR; set V₂ := gR ^ p / sR
  set X₁ := (aR / fR) / (mR / kR); set X₂ := (bR / gR) / (mR / kR)
  have hU_sum : (1 - θ) * U₁ + θ * U₂ = 1 := by dsimp only [U₁, U₂, tR]; field_simp [htR_pos.ne']
  have hV_sum : (1 - θ) * V₁ + θ * V₂ = 1 := by dsimp only [V₁, V₂, sR]; field_simp [hsR_pos.ne']
  have hgm_term (a f U V X : ℝ) (ha : 0 < a) (hf : 0 < f) (hU_def : U = a ^ q / tR)
      (hV_def : V = f ^ p / sR) (hX_def : X = (a / f) / (mR / kR)) :
      V ≤ (1 + p) * U + (-p) * X := by
    have hU_pos : 0 < U := by rw [hU_def]; positivity
    have hV_pos : 0 < V := by rw [hV_def]; positivity
    have hX_pos : 0 < X := by rw [hX_def]; positivity
    have ha_eq : a = mR * U ^ q⁻¹ := by
      rw [hU_def, Real.div_rpow (by positivity) htR_pos.le, Real.rpow_rpow_inv ha.le hq₀.ne]
      dsimp only [mR]; field_simp [(Real.rpow_pos_of_pos htR_pos q⁻¹).ne']
    have hf_eq : f = kR * V ^ p⁻¹ := by
      rw [hV_def, Real.div_rpow (by positivity) hsR_pos.le, Real.rpow_rpow_inv hf.le hp₀.ne]
      dsimp only [kR]; field_simp [(Real.rpow_pos_of_pos hsR_pos p⁻¹).ne']
    have hX_simp : X = U ^ q⁻¹ / V ^ p⁻¹ := by
      rw [hX_def, ha_eq, hf_eq]
      field_simp [hmR_pos.ne', hkR_pos.ne', (Real.rpow_pos_of_pos hV_pos p⁻¹).ne']
    have hV_eq : V = U ^ (1 + p) * X ^ (-p) := by
      rw [hX_simp, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hU_pos.le, ← Real.rpow_mul hV_pos.le,
        show q⁻¹ * -p = -(1 + p) by dsimp only [q]; field_simp [hp₀.ne, h1p.ne'],
        show p⁻¹ * -p = -1 by field_simp [hp₀.ne], Real.rpow_neg_one, div_inv_eq_mul,
        ← mul_assoc, ← Real.rpow_add hU_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hV_eq]
    exact Real.geom_mean_le_arith_mean2_weighted h1p.le hnegp.le hU_pos.le hX_pos.le (by ring)
  have hgm₁ := hgm_term aR fR U₁ V₁ X₁ haR hfR rfl rfl rfl
  have hgm₂ := hgm_term bR gR U₂ V₂ X₂ hbR hgR rfl rfl rfl
  have hcomb : 1 ≤ (1 + p) + (-p) * ((1 - θ) * X₁ + θ * X₂) := by
    calc 1 = (1 - θ) * V₁ + θ * V₂ := hV_sum.symm
      _ ≤ (1 - θ) * ((1 + p) * U₁ + (-p) * X₁) + θ * ((1 + p) * U₂ + (-p) * X₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hgm₁ h1θ.le)
            (mul_le_mul_of_nonneg_left hgm₂ hθ₀.le)
      _ = (1 + p) * ((1 - θ) * U₁ + θ * U₂) + (-p) * ((1 - θ) * X₁ + θ * X₂) := by ring
      _ = (1 + p) + (-p) * ((1 - θ) * X₁ + θ * X₂) := by rw [hU_sum, mul_one]
  have hmk_pos : 0 < mR / kR := div_pos hmR_pos hkR_pos
  calc mR / kR = (mR / kR) * 1 := (mul_one _).symm
    _ ≤ (mR / kR) * ((1 - θ) * X₁ + θ * X₂) := mul_le_mul_of_nonneg_left (by nlinarith) hmk_pos.le
    _ = (1 - θ) * (aR / fR) + θ * (bR / gR) := by dsimp only [X₁, X₂]; field_simp [hmk_pos.ne']

/-- One-dimensional negative-exponent Borell–Brascamp–Lieb inequality for functions with finite
suprema. -/
private theorem negPowerMean_lintegral_le_oneDim_of_iSup_ne_top {p θ : ℝ}
    (hp₁ : -1 < p) (hp₀ : p < 0) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hF : ⨆ x, f x ≠ ∞) (hG : ⨆ y, g y ≠ ∞)
    (hfgh : ∀ x y, negPowerMean p θ (f x) (g y) ≤ h ((1 - θ) * x + θ * y)) :
    negPowerMean (p / (1 + p)) θ (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  set F := ⨆ x, f x; set G := ⨆ y, g y
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ₁
  rcases eq_or_ne F 0 with hF0 | hF0; · simp [ENNReal.iSup_eq_zero.1 hF0]
  rcases eq_or_ne G 0 with hG0 | hG0; · simp [ENNReal.iSup_eq_zero.1 hG0]
  set K := negPowerMean p θ F G
  set S := ENNReal.ofReal (1 - θ) * F ^ p + ENNReal.ofReal θ * G ^ p
  have hS0 : S ≠ 0 := ne_of_gt <| lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_pos.2 h1θ).ne' (ENNReal.rpow_pos (pos_iff_ne_zero.2 hF0) hF).ne') le_self_add
  have hStop : S ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero hF0 hF),
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_ne_zero hG0 hG)⟩
  have hK_eq : K = S ^ p⁻¹ := negPowerMean_of_ne_zero hF0 hG0
  have hK0 : K ≠ 0 := hK_eq ▸ (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS0) hStop).ne'
  have hKtop : K ≠ ∞ := hK_eq ▸ ENNReal.rpow_ne_top_of_ne_zero hS0 hStop
  have hsup : ⨆ x, F⁻¹ * f x = ⨆ y, G⁻¹ * g y := by
    rw [← ENNReal.mul_iSup, ← ENNReal.mul_iSup, ENNReal.inv_mul_cancel hF0 hF,
      ENNReal.inv_mul_cancel hG0 hG]
  have hptwise (x y : ℝ) : min (F⁻¹ * f x) (G⁻¹ * g y) ≤ K⁻¹ * h ((1 - θ) * x + θ * y) := by
    rcases eq_or_ne (f x) 0 with hfx | hfx; · simp [hfx]
    rcases eq_or_ne (g y) 0 with hgy | hgy; · simp [hgy]
    set m := min (F⁻¹ * f x) (G⁻¹ * g y)
    have hm_pos : m ≠ 0 := by
      simp [m, ENNReal.inv_ne_zero.2 hF, ENNReal.inv_ne_zero.2 hG, hfx, hgy]
    have hm_top : m ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (min_le_left _ _).trans <| (mul_le_mul_right (le_iSup f x) _).trans_eq
        (ENNReal.inv_mul_cancel hF0 hF)
    have hmf : F * m ≤ f x := by
      calc F * m ≤ F * (F⁻¹ * f x) := mul_le_mul_right (min_le_left _ _) _
        _ = (F * F⁻¹) * f x := by ring
        _ = f x := by rw [ENNReal.mul_inv_cancel hF0 hF, one_mul]
    have hmg : G * m ≤ g y := by
      calc G * m ≤ G * (G⁻¹ * g y) := mul_le_mul_right (min_le_right _ _) _
        _ = (G * G⁻¹) * g y := by ring
        _ = g y := by rw [ENNReal.mul_inv_cancel hG0 hG, one_mul]
    have key_m : K * m ≤ h ((1 - θ) * x + θ * y) := by
      calc K * m = m * negPowerMean p θ F G := mul_comm _ _
        _ = negPowerMean p θ (m * F) (m * G) := (negPowerMean_mul hp₀.ne hm_pos hm_top F G).symm
        _ = negPowerMean p θ (F * m) (G * m) := by simp [mul_comm]
        _ ≤ negPowerMean p θ (f x) (g y) := negPowerMean_mono hp₀ hmf hmg
        _ ≤ h ((1 - θ) * x + θ * y) := hfgh x y
    calc m = (K⁻¹ * K) * m := by rw [ENNReal.inv_mul_cancel hK0 hKtop, one_mul]
      _ = K⁻¹ * (K * m) := by ring
      _ ≤ K⁻¹ * h ((1 - θ) * x + θ * y) := mul_le_mul_right key_m _
  have key := TauCeti.Real.mul_lintegral_add_mul_lintegral_le
    (hf.const_mul _).aemeasurable (hg.const_mul _).aemeasurable (hh.const_mul K⁻¹).aemeasurable
    hsup hptwise
  rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, lintegral_const_mul _ hh] at key
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.inv_ne_zero.2 hKtop) (ENNReal.inv_ne_top.2 hK0)]
  exact (negPowerMean_le_weighted_lintegral_bound hp₁ hp₀ hθ₀ hθ₁ hF0 hF hG0 hG _ _).trans key

/-- **One-dimensional Borell–Brascamp–Lieb inequality** for negative exponents `-1 < p < 0`:
for weight `θ ∈ (0, 1)`, conjugate exponent `q = p / (1 + p)`, and measurable functions
`f, g, h : ℝ → ℝ≥0∞` satisfying `negPowerMean p θ (f x) (g y) ≤ h ((1 - θ) * x + θ * y)` for all
`x, y : ℝ`, the Lebesgue integrals satisfy
`negPowerMean (p / (1 + p)) θ (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z`. -/
theorem negPowerMean_lintegral_le_oneDim {p θ : ℝ}
    (hp₁ : -1 < p) (hp₀ : p < 0) (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, negPowerMean p θ (f x) (g y) ≤ h ((1 - θ) * x + θ * y)) :
    negPowerMean (p / (1 + p)) θ (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  have hq₀ : p / (1 + p) < 0 := div_neg_of_neg_of_pos hp₀ (by linarith)
  have htrunc {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
      ∫⁻ x, u x = ⨆ n : ℕ, ∫⁻ x, min (u x) n := by
    rw [← lintegral_iSup (fun n ↦ hu.min measurable_const)
      fun m n hmn x ↦ min_le_min_left _ (Nat.cast_le.2 hmn)]
    simp [← inf_iSup_eq, ENNReal.iSup_natCast]
  have hbdd {u : ℝ → ℝ≥0∞} (n : ℕ) : ⨆ x, min (u x) n ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (iSup_le fun _ ↦ min_le_right _ _)
  have hmono {u : ℝ → ℝ≥0∞} : Monotone (fun n : ℕ ↦ ∫⁻ x, min (u x) n) :=
    fun m n hmn ↦ lintegral_mono fun x ↦ min_le_min_left _ (Nat.cast_le.2 hmn)
  rw [htrunc hf, htrunc hg, ← iSup_negPowerMean hq₀ hmono hmono]
  refine iSup_le fun n ↦ negPowerMean_lintegral_le_oneDim_of_iSup_ne_top hp₁ hp₀ hθ₀ hθ₁
    (hf.min measurable_const) (hg.min measurable_const) hh (hbdd n) (hbdd n) fun x y ↦
    (negPowerMean_mono hp₀ (min_le_left _ _) (min_le_left _ _)).trans (hfgh x y)

/-- **Finite-product Borell–Brascamp–Lieb inequality** on `Fin d → ℝ` for negative exponents:
for `(d : ℝ) < b₀` and `θ ∈ (0, 1)`, with `p = -1 / b₀` and `q = -1 / (b₀ - d)`, measurable
functions `f, g, h : (Fin d → ℝ) → ℝ≥0∞` satisfying the pointwise `p`-power mean bound satisfy the
integral `q`-power mean bound. -/
theorem negPowerMean_lintegral_le_pi (d : ℕ) {b₀ θ : ℝ} (hb₀ : (d : ℝ) < b₀)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {f g h : (Fin d → ℝ) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, negPowerMean (-1 / b₀) θ (f x) (g y) ≤ h ((1 - θ) • x + θ • y)) :
    negPowerMean (-1 / (b₀ - d)) θ (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  induction d generalizing b₀ with
  | zero =>
    rw [volume_pi, Measure.pi_of_empty _ isEmptyElim, lintegral_dirac' _ hf,
      lintegral_dirac' _ hg, lintegral_dirac' _ hh]
    have h0 : (fun a : Fin 0 ↦ (isEmptyElim a : ℝ)) = 0 := Subsingleton.elim _ _
    have hcomb : (1 - θ) • (0 : Fin 0 → ℝ) + θ • (0 : Fin 0 → ℝ) = 0 := by simp
    simpa only [Nat.cast_zero, sub_zero, h0, hcomb] using hfgh 0 0
  | succ d ih =>
    have hb₀_pos : 0 < b₀ := lt_of_le_of_lt (Nat.cast_nonneg _) hb₀
    have hb₁ : (d : ℝ) < b₀ - 1 := by push_cast at hb₀; linarith
    have hb₀_gt_one : 1 < b₀ := by push_cast at hb₀; linarith [Nat.cast_nonneg (α := ℝ) d]
    have hp₁ : -1 < -1 / b₀ := by
      rw [div_eq_mul_inv, neg_mul, one_mul, neg_lt_neg_iff]
      exact inv_lt_one_of_one_lt₀ hb₀_gt_one
    have hp₀ : -1 / b₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hb₀_pos
    have hq_step : (-1 / b₀) / (1 + (-1 / b₀)) = -1 / (b₀ - 1) := by
      rw [show 1 + -1 / b₀ = (b₀ - 1) / b₀ by field_simp [hb₀_pos.ne']; ring,
        div_div_div_cancel_right₀ hb₀_pos.ne']
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he : MeasurePreserving e volume volume :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ (volume : Measure ℝ)) 0
    set f' := f ∘ e.symm; set g' := g ∘ e.symm; set h' := h ∘ e.symm
    have hf' : Measurable f' := hf.comp e.symm.measurable
    have hg' : Measurable g' := hg.comp e.symm.measurable
    have hh' : Measurable h' := hh.comp e.symm.measurable
    have he_symm_aff (x y : ℝ × (Fin d → ℝ)) :
        e.symm ((1 - θ) • x + θ • y) = (1 - θ) • e.symm x + θ • e.symm y := by
      apply e.injective; rw [MeasurableEquiv.apply_symm_apply]; ext <;> rfl
    have hslice (xt yt : Fin d → ℝ) :
        negPowerMean (-1 / (b₀ - 1)) θ (∫⁻ x₀, f' (x₀, xt)) (∫⁻ y₀, g' (y₀, yt)) ≤
          ∫⁻ z₀, h' (z₀, (1 - θ) • xt + θ • yt) := by
      rw [← hq_step]
      refine negPowerMean_lintegral_le_oneDim hp₁ hp₀ hθ₀ hθ₁
        (hf'.comp (measurable_id.prodMk measurable_const))
        (hg'.comp (measurable_id.prodMk measurable_const))
        (hh'.comp (measurable_id.prodMk measurable_const)) fun x₀ y₀ ↦ ?_
      have hlin : ((1 - θ) * x₀ + θ * y₀, (1 - θ) • xt + θ • yt) =
          (1 - θ) • (x₀, xt) + θ • (y₀, yt) := by ext <;> rfl
      simpa only [Function.comp_apply, id_eq, f', g', h', hlin, he_symm_aff] using
        hfgh (e.symm (x₀, xt)) (e.symm (y₀, yt))
    have hstep := ih hb₁ hf'.lintegral_prod_left' hg'.lintegral_prod_left'
      hh'.lintegral_prod_left' hslice
    rw [show b₀ - 1 - (d : ℝ) = b₀ - ↑(d + 1) by push_cast; ring] at hstep
    have hint_eq {u : (Fin (d + 1) → ℝ) → ℝ≥0∞} (hu : Measurable u) :
        ∫⁻ x, u x = ∫⁻ xt, ∫⁻ x₀, u (e.symm (x₀, xt)) := by
      rw [← he.symm.lintegral_comp hu, Measure.volume_eq_prod]
      exact lintegral_prod_symm (u ∘ e.symm) (hu.comp e.symm.measurable).aemeasurable
    rwa [hint_eq hf, hint_eq hg, hint_eq hh]

/-- **Borell–Brascamp–Lieb inequality** on `EuclideanSpace ℝ (Fin d)` for negative exponents:
for `(d : ℝ) < b₀`, weight `θ ∈ (0, 1)`, `p = -1 / b₀`, `q = -1 / (b₀ - d)`, and measurable
`f, g, h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞` satisfying
`negPowerMean p θ (f x) (g y) ≤ h ((1 - θ) • x + θ • y)` everywhere,
`negPowerMean q θ (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z`. -/
theorem negPowerMean_lintegral_le_euclidean (d : ℕ) {b₀ θ : ℝ} (hb₀ : (d : ℝ) < b₀)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {f g h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, negPowerMean (-1 / b₀) θ (f x) (g y) ≤ h ((1 - θ) • x + θ • y)) :
    negPowerMean (-1 / (b₀ - d)) θ (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  have hbound := negPowerMean_lintegral_le_pi d hb₀ hθ₀ hθ₁
    (hf.comp e.continuous.measurable) (hg.comp e.continuous.measurable)
    (hh.comp e.continuous.measurable) fun x y ↦ by
      simpa only [Function.comp_apply, map_add, map_smul] using hfgh (e x) (e y)
  simpa only [Function.comp_def, hmp.lintegral_comp hf, hmp.lintegral_comp hg,
    hmp.lintegral_comp hh] using hbound

/-! ### Part 2: Bobkov–Ledoux weighted Poincaré inequality for Cauchy measures -/

open scoped ContDiff

/-- The Cauchy density `(1 + ‖x‖ ^ 2) ^ (-β)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def cauchyWeight (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-β)

theorem cauchyWeight_def (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyWeight d β x = (1 + ‖x‖ ^ 2) ^ (-β) := by
  rfl

@[simp, grind =]
theorem cauchyWeight_apply (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyWeight d β x = (1 + ‖x‖ ^ 2) ^ (-β) := by
  rfl

/-- Positivity of the Cauchy weight `(1 + ‖x‖ ^ 2) ^ (-β)` everywhere on `ℝᵈ`. -/
theorem cauchyWeight_pos (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < cauchyWeight d β x := by
  rw [cauchyWeight_def]; positivity

theorem cauchyWeight_nonneg (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ cauchyWeight d β x :=
  (cauchyWeight_pos d β x).le

/-- Continuity of the Cauchy weight `x ↦ (1 + ‖x‖ ^ 2) ^ (-β)`. -/
theorem continuous_cauchyWeight (d : ℕ) (β : ℝ) : Continuous (cauchyWeight d β) :=
  Continuous.rpow (continuous_const.add (continuous_norm.pow 2)) continuous_const
    fun _ ↦ Or.inl (by positivity)

/-- The Cauchy weight is bounded above by `1` whenever `0 ≤ β`. -/
theorem cauchyWeight_le_one {d : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyWeight d β x ≤ 1 := by
  rw [cauchyWeight_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (neg_nonpos.2 hβ)

/-- Shifting the exponent by `1` divides `cauchyWeight` by `1 + ‖x‖ ^ 2`. -/
theorem cauchyWeight_div_one_add_norm_sq (d : ℕ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyWeight d β x / (1 + ‖x‖ ^ 2) = cauchyWeight d (β + 1) x := by
  have hx : 0 < (1 : ℝ) + ‖x‖ ^ 2 := by positivity
  rw [cauchyWeight_def, cauchyWeight_def, div_eq_mul_inv, ← Real.rpow_neg_one,
    ← Real.rpow_add hx, show -β + -1 = -(β + 1) by ring]

/-- Integrability of `cauchyWeight d β` with respect to Lebesgue measure when `(d : ℝ) / 2 < β`. -/
theorem integrable_cauchyWeight {d : ℕ} {β : ℝ} (hβ : (d : ℝ) / 2 < β) :
    Integrable (cauchyWeight d β) volume := by
  have h2β : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * β := by
    rw [finrank_euclideanSpace_fin]; linarith
  refine (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin d)) (μ := volume) h2β
    ).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [cauchyWeight_def]; congr 1; ring

/-- Strictly positive total mass `0 < ∫ x, cauchyWeight d β x` when `(d : ℝ) / 2 < β`. -/
theorem integral_cauchyWeight_pos {d : ℕ} {β : ℝ} (hβ : (d : ℝ) / 2 < β) :
    0 < ∫ x, cauchyWeight d β x :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) (continuous_cauchyWeight d β)
    (integrable_cauchyWeight hβ) (cauchyWeight_nonneg d β) (cauchyWeight_pos d β 0).ne'

/-- Bounded continuous functions multiplied by `cauchyWeight d β` are integrable when
`(d : ℝ) / 2 < β`. -/
private theorem integrable_mul_cauchyWeight {d : ℕ} {β M : ℝ} (hβ : (d : ℝ) / 2 < β)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hM : ∀ x, |g x| ≤ M) :
    Integrable (fun x ↦ g x * cauchyWeight d β x) volume := by
  refine ((integrable_cauchyWeight hβ).const_mul (max M 0)).mono'
    (hg.aestronglyMeasurable.mul (continuous_cauchyWeight d β).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyWeight_pos d β x)]
  exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left _ _)) (cauchyWeight_nonneg d β x)

/-- Continuity and integrability of perturbed Cauchy densities `((1 + ‖x‖ ^ 2) * (1 + δ x)) ^ (-b₀)`
when `1 / 4 ≤ 1 + δ x`. -/
private theorem cauchy_perturbation_continuous_integrable {d : ℕ} {b₀ : ℝ}
    (hb₀ : (d : ℝ) / 2 < b₀) (hb₀_pos : 0 < b₀) {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hδ_cont : Continuous δ) (hδ_ge : ∀ x, 1 / 4 ≤ 1 + δ x) :
    Continuous (fun x ↦ ((1 + ‖x‖ ^ 2) * (1 + δ x)) ^ (-b₀)) ∧
      Integrable (fun x ↦ ((1 + ‖x‖ ^ 2) * (1 + δ x)) ^ (-b₀)) volume := by
  have hV_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < (1 : ℝ) + ‖x‖ ^ 2 := by positivity
  have hbase_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < (1 + ‖x‖ ^ 2) * (1 + δ x) :=
    mul_pos (hV_pos x) (by linarith [hδ_ge x])
  have hc : Continuous (fun x ↦ ((1 + ‖x‖ ^ 2) * (1 + δ x)) ^ (-b₀)) :=
    Continuous.rpow ((continuous_const.add (continuous_norm.pow 2)).mul
      (continuous_const.add hδ_cont)) continuous_const fun x ↦ Or.inl (hbase_pos x).ne'
  refine ⟨hc, ((integrable_cauchyWeight hb₀).const_mul ((1 / 4 : ℝ) ^ (-b₀))).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hbase_pos x).le _),
    Real.mul_rpow (hV_pos x).le (by linarith [hδ_ge x]),
    mul_comm ((1 / 4 : ℝ) ^ (-b₀)), ← cauchyWeight_def d b₀ x]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by norm_num) (hδ_ge x) (neg_nonpos.2 hb₀_pos.le))
    (cauchyWeight_nonneg d b₀ x)

/-- Second-order Taylor upper bound on `EuclideanSpace ℝ (Fin d)` for smooth functions with bounded
second derivative: `u y - u x ≤ fderiv ℝ u y (y - x) + (M₂ / 2) * ‖x - y‖ ^ 2`. -/
private theorem taylor_sub_le_fderiv_add_quad {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ u) {M₂ : ℝ} (hM₂ : ∀ z, ‖iteratedFDeriv ℝ 2 u z‖ ≤ M₂)
    (x y : EuclideanSpace ℝ (Fin d)) :
    u y - u x ≤ fderiv ℝ u y (y - x) + (M₂ / 2) * ‖x - y‖ ^ 2 := by
  set v := x - y
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y + s • v
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  let φ : ℝ → ℝ := u ∘ γ
  have hφ : ContDiff ℝ ∞ φ := hu.comp hγ
  have hγ_hd (s : ℝ) : HasDerivAt γ v s := by
    have h := ((hasDerivAt_id s).smul_const v).const_add y
    simpa only [id_eq, one_smul] using h
  have hderiv_γ (s : ℝ) : deriv γ s = v := (hγ_hd s).deriv
  have hiter2_γ (s : ℝ) : iteratedDeriv 2 γ s = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv γ = fun _ ↦ v from funext hderiv_γ,
      deriv_const]
  have hφ_deriv0 : deriv φ 0 = fderiv ℝ u y v := by
    have hd : HasDerivAt φ (fderiv ℝ u (γ 0) v) (0 : ℝ) :=
      (hu.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hγ_hd 0)
    simpa [γ] using hd.deriv
  have hφ_iter2 (s : ℝ) : |iteratedDeriv 2 φ s| ≤ M₂ * ‖v‖ ^ 2 := by
    have h2 := TauCeti.iteratedDeriv_two_comp (f := u) (γ := γ) (t := s)
      (hu.contDiffAt.of_le (by simp)) (hγ.contDiffAt.of_le (by simp))
    have h2' : iteratedDeriv 2 φ s = iteratedFDeriv ℝ 2 u (γ s) ![v, v] := by
      rw [h2, hderiv_γ, hiter2_γ, map_zero, add_zero, iteratedFDeriv_two_apply]
      rfl
    rw [h2']
    calc |iteratedFDeriv ℝ 2 u (γ s) ![v, v]|
        = ‖iteratedFDeriv ℝ 2 u (γ s) ![v, v]‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 2 u (γ s)‖ * ∏ i : Fin 2, ‖![v, v] i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 u (γ s)‖ * ‖v‖ ^ 2 := by simp [Fin.prod_univ_two, sq]
      _ ≤ M₂ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hM₂ (γ s)) (sq_nonneg ‖v‖)
  obtain ⟨ξ, _, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := φ) (x₀ := 0) (x := 1) (n := 1) zero_ne_one ((hφ.of_le (by simp)).contDiffOn)
  have htaylor1 : taylorWithinEval φ 1 (uIcc 0 1) 0 1 = u y + fderiv ℝ u y v := by
    rw [uIcc_of_le zero_le_one, taylorWithinEval_succ, taylor_within_zero_eval]
    have hdw : iteratedDerivWithin 1 φ (Icc 0 1) 0 = fderiv ℝ u y v := by
      rw [iteratedDerivWithin_one, (hφ.differentiable (by simp) 0).derivWithin
        (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩), hφ_deriv0]
    simp [hdw, φ, γ]
  rw [show φ 1 = u x by simp [φ, γ, v], htaylor1] at hlag
  have hlag' : u x - (u y + fderiv ℝ u y v) = iteratedDeriv 2 φ ξ / 2 := by
    simpa [Nat.factorial] using hlag
  have hneg : -(M₂ * ‖v‖ ^ 2) ≤ iteratedDeriv 2 φ ξ := (abs_le.1 (hφ_iter2 ξ)).1
  have hfv : fderiv ℝ u y (y - x) = -fderiv ℝ u y v := by
    rw [show y - x = -v by simp [v], map_neg]
  linarith

/-- Third-order Taylor remainder bound for `(1 + z) ^ r` on `|z| ≤ 3 / 4`:
`|(1 + z) ^ r - 1 - r * z - r * (r - 1) / 2 * z ^ 2| ≤ C * |z| ^ 3`. -/
private theorem rpow_one_add_cubic_approx (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |z| ≤ 3 / 4 →
      |(1 + z) ^ r - 1 - r * z - r * (r - 1) / 2 * z ^ 2| ≤ C * |z| ^ 3 := by
  let ψ : ℝ → ℝ := fun z ↦ (1 + z) ^ r
  have hψ_cd_at {z : ℝ} (hz : 0 < 1 + z) : ContDiffAt ℝ 3 ψ z :=
    (Real.contDiffAt_rpow_const_of_ne hz.ne').comp z (contDiffAt_const.add contDiffAt_id)
  have hψ_cd_on : ContDiffOn ℝ 3 ψ (Icc (-(3 / 4)) (3 / 4)) := fun z hz ↦
    (hψ_cd_at (by linarith [hz.1])).contDiffWithinAt
  have hderiv_pow (a : ℝ) {z : ℝ} (hz : 0 < 1 + z) :
      HasDerivAt (fun w : ℝ ↦ (1 + w) ^ a) (a * (1 + z) ^ (a - 1)) z := by
    have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := (hasDerivAt_id z).const_add 1
    simpa only [one_mul] using h1.rpow_const (p := a) (Or.inl hz.ne')
  have hiter1 {z : ℝ} (hz : 0 < 1 + z) : deriv ψ z = r * (1 + z) ^ (r - 1) :=
    (hderiv_pow r hz).deriv
  have hiter2 {z : ℝ} (hz : 0 < 1 + z) :
      iteratedDeriv 2 ψ z = r * (r - 1) * (1 + z) ^ (r - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv ψ =ᶠ[𝓝 z] fun w ↦ r * (1 + w) ^ (r - 1) := by
      filter_upwards [(continuous_const.add continuous_id).isOpen_preimage (Ioi 0) isOpen_Ioi
        |>.mem_nhds hz] with w hw using hiter1 hw
    rw [hev.deriv_eq, ((hderiv_pow (r - 1) hz).const_mul r).deriv,
      show r - 1 - 1 = r - 2 by ring, mul_assoc]
  have hiter3 {z : ℝ} (hz : 0 < 1 + z) :
      iteratedDeriv 3 ψ z = r * (r - 1) * (r - 2) * (1 + z) ^ (r - 3) := by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv 2 ψ =ᶠ[𝓝 z] fun w ↦ r * (r - 1) * (1 + w) ^ (r - 2) := by
      filter_upwards [(continuous_const.add continuous_id).isOpen_preimage (Ioi 0) isOpen_Ioi
        |>.mem_nhds hz] with w hw using hiter2 hw
    rw [hev.deriv_eq, ((hderiv_pow (r - 2) hz).const_mul (r * (r - 1))).deriv,
      show r - 2 - 1 = r - 3 by ring]
    ring
  set C := |r * (r - 1) * (r - 2)| * max ((1 / 4 : ℝ) ^ (r - 3)) ((7 / 4 : ℝ) ^ (r - 3)) / 6
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hsub : uIcc 0 z ⊆ Icc (-(3 / 4)) (3 / 4) :=
    uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ (abs_le.1 hz)
  obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    hz0.symm (hψ_cd_on.mono hsub)
  have hξ_mem : ξ ∈ Icc (-(3 / 4)) (3 / 4) := hsub (Ioo_subset_Icc_self hξ)
  have hξ_pos : 0 < 1 + ξ := by linarith [hξ_mem.1]
  have h01 : (0 : ℝ) < 1 + 0 := by norm_num
  have hdw (k : ℕ) (hk : k ≤ 2) : iteratedDerivWithin k ψ (uIcc 0 z) 0 = iteratedDeriv k ψ 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc hz0.symm)
        ((hψ_cd_at h01).of_le (by norm_cast; omega)) left_mem_uIcc]
  have htaylor : taylorWithinEval ψ 2 (uIcc 0 z) 0 z = 1 + r * z + r * (r - 1) / 2 * z ^ 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval,
      hdw 1 (by omega), hdw 2 (by omega), iteratedDeriv_one, hiter1 h01, hiter2 h01]
    simp [ψ, Nat.factorial]; ring
  rw [htaylor] at hlag
  have hlag' : (1 + z) ^ r - 1 - r * z - r * (r - 1) / 2 * z ^ 2 =
      iteratedDeriv 3 ψ ξ * z ^ 3 / 6 := by
    have h6 : (↑(Nat.factorial 3) : ℝ) = 6 := by norm_num [Nat.factorial]
    change (1 + z) ^ r - (1 + r * z + r * (r - 1) / 2 * z ^ 2) =
      iteratedDeriv 3 ψ ξ * (z - 0) ^ 3 / ↑(Nat.factorial 3) at hlag
    rw [h6, sub_zero] at hlag
    linarith
  have hpow_le : (1 + ξ) ^ (r - 3) ≤ max ((1 / 4 : ℝ) ^ (r - 3)) ((7 / 4 : ℝ) ^ (r - 3)) := by
    rcases le_or_gt (r - 3) 0 with hr3 | hr3
    · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hξ_mem.1]) hr3).trans
        (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by linarith [hξ_mem.1]) (by linarith [hξ_mem.2]) hr3.le).trans
        (le_max_right _ _)
  rw [hlag', hiter3 hξ_pos, abs_div, abs_mul, abs_mul, abs_pow,
    abs_of_pos (Real.rpow_pos_of_pos hξ_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hbound : |r * (r - 1) * (r - 2)| * (1 + ξ) ^ (r - 3) * |z| ^ 3 / 6 ≤ C * |z| ^ 3 := by
    dsimp only [C]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)) (by positivity)) (by norm_num)
  exact hbound

/-- Unified second-order limit for Cauchy-perturbed integrals
`I(t) = ∫ x, ((1 + ‖x‖ ^ 2) * (1 + (σ * t * u x + γ t * ‖∇u x‖ ^ 2) / (1 + ‖x‖ ^ 2))) ^ (-b₀)`
when `∫ x, u x * cauchyWeight d (b₀ + 1) x = 0`, `|σ| = 1`, `0 ≤ γ t ≤ t ^ 2`, and
`γ t / t ^ 2 → L_γ` as `t → 0⁺`. -/
private theorem tendsto_cauchy_perturbation_div_sq {d : ℕ} {b₀ σ L_γ M₀ M₁ t_max : ℝ}
    (hb₀ : (d : ℝ) / 2 < b₀) (hb₀_pos : 0 < b₀) (hσ : |σ| = 1)
    (hM₀_pos : 0 < M₀) (hM₁_pos : 0 < M₁) (ht_max_pos : 0 < t_max)
    (ht_M₀ : t_max ≤ 1 / (4 * M₀)) (ht_M₁ : t_max ≤ 1 / (2 * M₁))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hM₀ : ∀ x, |u x| ≤ M₀) (hM₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hmean : ∫ x, u x * cauchyWeight d (b₀ + 1) x = 0)
    {γ : ℝ → ℝ} (hγ_bounds : ∀ t, 0 < t → t ≤ t_max → 0 ≤ γ t ∧ γ t ≤ t ^ 2)
    (hγ_lim : Tendsto (fun t ↦ γ t / t ^ 2) (𝓝[>] 0) (𝓝 L_γ)) :
    Tendsto
      (fun t ↦ ((∫ x, ((1 + ‖x‖ ^ 2) * (1 + (σ * t * u x + γ t * ‖fderiv ℝ u x‖ ^ 2) /
          (1 + ‖x‖ ^ 2))) ^ (-b₀)) - ∫ x, cauchyWeight d b₀ x) / t ^ 2)
      (𝓝[>] 0)
      (𝓝 ((b₀ * (b₀ + 1) / 2) * (∫ x, u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2))) -
        (b₀ * L_γ) * (∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (b₀ + 1) x))) := by
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  have hV_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < V x := by dsimp only [V]; positivity
  have hV_ge_one (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ V x := by
    dsimp only [V]; linarith [sq_nonneg ‖x‖]
  let δ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (σ * t * u x + γ t * ‖fderiv ℝ u x‖ ^ 2) / V x
  let ft : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ (V x * (1 + δ t x)) ^ (-b₀)
  have hw₀_int : Integrable (cauchyWeight d b₀) volume := integrable_cauchyWeight hb₀
  have hσ_sq : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
  have hsplit (x : EuclideanSpace ℝ (Fin d)) :
      cauchyWeight d b₀ x / V x = cauchyWeight d (b₀ + 1) x :=
    cauchyWeight_div_one_add_norm_sq d b₀ x
  have hsplit2 (x : EuclideanSpace ℝ (Fin d)) :
      cauchyWeight d b₀ x / V x ^ 2 = cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2) := by
    rw [← hsplit x, sq, div_div]
  have hcont_δ (t : ℝ) : Continuous (δ t) :=
    ((continuous_const.mul hu.continuous).add (continuous_const.mul
      (((hu.continuous_fderiv (by simp)).norm).pow 2))).div
      (continuous_const.add (continuous_norm.pow 2)) fun x ↦ (hV_pos x).ne'
  set K := M₀ + M₁ ^ 2 * t_max
  have hK_pos : 0 < K := by positivity
  have hδ_abs {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ t_max) (x : EuclideanSpace ℝ (Fin d)) :
      |δ t x| ≤ K * t ∧ |δ t x| ≤ 3 / 4 := by
    have ⟨hγ₀, hγ_le⟩ := hγ_bounds t ht₀ ht
    have h1 : |δ t x| ≤ (M₀ + M₁ ^ 2 * t) * t := by
      dsimp only [δ]
      rw [abs_div, abs_of_pos (hV_pos x)]
      refine (div_le_self (abs_nonneg _) (hV_ge_one x)).trans ?_
      calc |σ * t * u x + γ t * ‖fderiv ℝ u x‖ ^ 2|
          ≤ |σ * t * u x| + |γ t * ‖fderiv ℝ u x‖ ^ 2| := abs_add_le _ _
        _ = t * |u x| + γ t * ‖fderiv ℝ u x‖ ^ 2 := by
            rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos ht₀,
              abs_of_nonneg (mul_nonneg hγ₀ (sq_nonneg _))]
        _ ≤ t * M₀ + t ^ 2 * M₁ ^ 2 := add_le_add (mul_le_mul_of_nonneg_left (hM₀ x) ht₀.le)
            (mul_le_mul hγ_le (sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ u x)]) (hM₁ x))
              (sq_nonneg _) (sq_nonneg t))
        _ = (M₀ + M₁ ^ 2 * t) * t := by ring
    refine ⟨h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [K]; gcongr) ht₀.le), ?_⟩
    have hM₀t : M₀ * t ≤ 1 / 4 := by
      calc M₀ * t ≤ M₀ * (1 / (4 * M₀)) :=
            mul_le_mul_of_nonneg_left (ht.trans ht_M₀) hM₀_pos.le
        _ = 1 / 4 := by field_simp [hM₀_pos.ne']
    have hM₁t : M₁ * t ≤ 1 / 2 := by
      calc M₁ * t ≤ M₁ * (1 / (2 * M₁)) :=
            mul_le_mul_of_nonneg_left (ht.trans ht_M₁) hM₁_pos.le
        _ = 1 / 2 := by field_simp [hM₁_pos.ne']
    have hM₁sq : M₁ ^ 2 * t ^ 2 ≤ 1 / 4 := by
      calc M₁ ^ 2 * t ^ 2 = (M₁ * t) ^ 2 := by ring
        _ ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith [mul_nonneg hM₁_pos.le ht₀.le]) hM₁t
        _ = 1 / 4 := by norm_num
    linarith [h1]
  have hint_u : Integrable (fun x ↦ u x * cauchyWeight d (b₀ + 1) x) volume :=
    integrable_mul_cauchyWeight (by linarith) hu.continuous hM₀
  have hint_grad : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (b₀ + 1) x) volume :=
    integrable_mul_cauchyWeight (M := M₁ ^ 2) (by linarith)
      (((hu.continuous_fderiv (by simp)).norm).pow 2) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ u x)]) (hM₁ x)
  have hint_u2 :
      Integrable (fun x ↦ u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2))) volume := by
    have heq : (fun x ↦ u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2))) =
        fun x ↦ (u x ^ 2 / (1 + ‖x‖ ^ 2)) * cauchyWeight d (b₀ + 1) x := by ext x; ring
    rw [heq]
    refine integrable_mul_cauchyWeight (M := M₀ ^ 2) (by linarith)
      ((hu.continuous.pow 2).div (continuous_const.add (continuous_norm.pow 2))
        fun x ↦ (hV_pos x).ne') fun x ↦ ?_
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (hV_pos x).le)]
    exact (div_le_self (sq_nonneg _) (hV_ge_one x)).trans
      (by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u x)]) (hM₀ x))
  obtain ⟨C, hC_nonneg, hcubic⟩ := rpow_one_add_cubic_approx (-b₀)
  set E_u2 := ∫ x, u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2))
  set E_grad := ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (b₀ + 1) x
  set K_rem := C * K ^ 3 + (b₀ * (b₀ + 1) / 2) * (2 * M₀ * M₁ ^ 2 + M₁ ^ 4 * t_max)
  have hmain_lim : Tendsto
      (fun t ↦ (b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * (γ t / t ^ 2)) * E_grad) (𝓝[>] 0)
      (𝓝 ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * L_γ) * E_grad)) :=
    tendsto_const_nhds.sub ((hγ_lim.const_mul b₀).mul_const E_grad)
  have herr_zero : Tendsto (fun t ↦ ((∫ x, ft t x) - ∫ x, cauchyWeight d b₀ x) / t ^ 2 -
      ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * (γ t / t ^ 2)) * E_grad)) (𝓝[>] 0) (𝓝 0) := by
    have hbound_zero :
        Tendsto (fun t : ℝ ↦ K_rem * (∫ x, cauchyWeight d b₀ x) * t) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hid.const_mul (K_rem * ∫ x, cauchyWeight d b₀ x)
    refine squeeze_zero_norm' ?_ hbound_zero
    filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
    have ht₀ : 0 < t := ht.1
    have ⟨hγ₀, hγ_le⟩ := hγ_bounds t ht₀ ht.2.le
    have h1δ_ge (x : EuclideanSpace ℝ (Fin d)) : 1 / 4 ≤ 1 + δ t x := by
      linarith [(abs_le.1 (hδ_abs ht.1 ht.2.le x).2).1]
    have ⟨_, hint_ft⟩ := cauchy_perturbation_continuous_integrable hb₀ hb₀_pos (hcont_δ t) h1δ_ge
    let linF : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ cauchyWeight d b₀ x * ((-b₀) * δ t x)
    let quadF : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      (b₀ * (b₀ + 1) / 2 * t ^ 2) * (u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2)))
    have hlin_eq : linF = fun x ↦ (-b₀ * σ * t) * (u x * cauchyWeight d (b₀ + 1) x) -
        (b₀ * γ t) * (‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (b₀ + 1) x) := by
      ext x; dsimp only [linF, δ]; rw [← hsplit x]; ring
    have hint_lin : Integrable linF volume := by
      rw [hlin_eq]; exact (hint_u.const_mul _).sub (hint_grad.const_mul _)
    have hint_quad : Integrable quadF volume := hint_u2.const_mul _
    have hlin_val : ∫ x, linF x = -(b₀ * γ t) * E_grad := by
      rw [hlin_eq, integral_sub (hint_u.const_mul _) (hint_grad.const_mul _),
        integral_const_mul, integral_const_mul, hmean, mul_zero, zero_sub, neg_mul]
    have hquad_val : ∫ x, quadF x = (b₀ * (b₀ + 1) / 2 * t ^ 2) * E_u2 :=
      integral_const_mul _ _
    let remF : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ft t x - cauchyWeight d b₀ x - linF x - quadF x
    have hrem_int_eq : (∫ x, ft t x) - (∫ x, cauchyWeight d b₀ x) -
        ((b₀ * (b₀ + 1) / 2 * t ^ 2) * E_u2 - (b₀ * γ t) * E_grad) = ∫ x, remF x := by
      have h1 : (∫ x, ft t x) - ∫ x, cauchyWeight d b₀ x = ∫ x, (ft t x - cauchyWeight d b₀ x) :=
        (integral_sub hint_ft hw₀_int).symm
      have h2 : (∫ x, (ft t x - cauchyWeight d b₀ x)) - ∫ x, linF x =
          ∫ x, (ft t x - cauchyWeight d b₀ x - linF x) :=
        (integral_sub (hint_ft.sub hw₀_int) hint_lin).symm
      have h3 : (∫ x, (ft t x - cauchyWeight d b₀ x - linF x)) - ∫ x, quadF x = ∫ x, remF x :=
        (integral_sub ((hint_ft.sub hw₀_int).sub hint_lin) hint_quad).symm
      linarith [h1, h2, h3, hlin_val, hquad_val]
    have hrem_pt (x : EuclideanSpace ℝ (Fin d)) :
        ‖remF x‖ ≤ (K_rem * t ^ 3) * cauchyWeight d b₀ x := by
      have hft_split : ft t x = cauchyWeight d b₀ x * (1 + δ t x) ^ (-b₀) := by
        dsimp only [ft]
        rw [Real.mul_rpow (hV_pos x).le (by linarith [h1δ_ge x]), ← cauchyWeight_def d b₀ x]
      have hquad_split : quadF x =
          cauchyWeight d b₀ x * ((b₀ * (b₀ + 1) / 2) * (t ^ 2 * u x ^ 2 / V x ^ 2)) := by
        dsimp only [quadF]; rw [← hsplit2 x]; ring
      have hrem_eq : remF x = cauchyWeight d b₀ x *
          (((1 + δ t x) ^ (-b₀) - 1 - (-b₀) * δ t x - (-b₀) * (-b₀ - 1) / 2 * (δ t x) ^ 2) +
          (b₀ * (b₀ + 1) / 2) * ((δ t x) ^ 2 - t ^ 2 * u x ^ 2 / V x ^ 2)) := by
        dsimp only [remF, linF]; rw [hft_split, hquad_split]; ring
      have hterm1 : |(1 + δ t x) ^ (-b₀) - 1 - (-b₀) * δ t x -
          (-b₀) * (-b₀ - 1) / 2 * (δ t x) ^ 2| ≤ C * K ^ 3 * t ^ 3 := by
        calc _ ≤ C * |δ t x| ^ 3 := hcubic (δ t x) (hδ_abs ht.1 ht.2.le x).2
          _ ≤ C * (K * t) ^ 3 := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg _) (hδ_abs ht.1 ht.2.le x).1 3) hC_nonneg
          _ = C * K ^ 3 * t ^ 3 := by ring
      have hdiff_sq : (δ t x) ^ 2 - t ^ 2 * u x ^ 2 / V x ^ 2 =
          (2 * σ * t * γ t * u x * ‖fderiv ℝ u x‖ ^ 2 +
            (γ t) ^ 2 * ‖fderiv ℝ u x‖ ^ 4) / V x ^ 2 := by
        dsimp only [δ]
        rw [div_pow, ← sub_div]
        congr 1
        calc (σ * t * u x + γ t * ‖fderiv ℝ u x‖ ^ 2) ^ 2 - t ^ 2 * u x ^ 2
            = (σ ^ 2 - 1) * t ^ 2 * u x ^ 2 + 2 * σ * t * γ t * u x * ‖fderiv ℝ u x‖ ^ 2 +
                (γ t) ^ 2 * ‖fderiv ℝ u x‖ ^ 4 := by ring
          _ = _ := by rw [hσ_sq]; ring
      have hterm2 : |(δ t x) ^ 2 - t ^ 2 * u x ^ 2 / V x ^ 2| ≤
          (2 * M₀ * M₁ ^ 2 + M₁ ^ 4 * t_max) * t ^ 3 := by
        rw [hdiff_sq, abs_div, abs_of_pos (sq_pos_of_pos (hV_pos x))]
        refine (div_le_self (abs_nonneg _) (one_le_pow₀ (hV_ge_one x))).trans ?_
        have hM1_sq : ‖fderiv ℝ u x‖ ^ 2 ≤ M₁ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ u x)]) (hM₁ x)
        have hM1_4 : ‖fderiv ℝ u x‖ ^ 4 ≤ M₁ ^ 4 := by
          calc ‖fderiv ℝ u x‖ ^ 4 = (‖fderiv ℝ u x‖ ^ 2) ^ 2 := by ring
            _ ≤ (M₁ ^ 2) ^ 2 :=
                sq_le_sq' (by linarith [sq_nonneg ‖fderiv ℝ u x‖, sq_nonneg M₁]) hM1_sq
            _ = M₁ ^ 4 := by ring
        calc |2 * σ * t * γ t * u x * ‖fderiv ℝ u x‖ ^ 2 + (γ t) ^ 2 * ‖fderiv ℝ u x‖ ^ 4|
            ≤ |2 * σ * t * γ t * u x * ‖fderiv ℝ u x‖ ^ 2| + |(γ t) ^ 2 * ‖fderiv ℝ u x‖ ^ 4| :=
              abs_add_le _ _
          _ = 2 * t * γ t * |u x| * ‖fderiv ℝ u x‖ ^ 2 + (γ t) ^ 2 * ‖fderiv ℝ u x‖ ^ 4 := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
                hσ, mul_one, abs_of_pos ht₀, abs_of_nonneg hγ₀,
                abs_of_nonneg (sq_nonneg ‖fderiv ℝ u x‖), abs_of_nonneg (sq_nonneg (γ t)),
                abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
          _ ≤ 2 * t * t ^ 2 * M₀ * M₁ ^ 2 + (t ^ 2) ^ 2 * M₁ ^ 4 := by
              refine add_le_add ?_ (mul_le_mul (sq_le_sq' (by linarith) hγ_le) hM1_4
                (by positivity) (by positivity))
              have h1 : 2 * t * γ t * |u x| ≤ 2 * t * t ^ 2 * M₀ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hγ_le (by positivity)) (hM₀ x)
                  (abs_nonneg _) (by positivity)
              exact mul_le_mul h1 hM1_sq (sq_nonneg _) (by positivity)
          _ = 2 * M₀ * M₁ ^ 2 * t ^ 3 + M₁ ^ 4 * t * t ^ 3 := by ring
          _ ≤ 2 * M₀ * M₁ ^ 2 * t ^ 3 + M₁ ^ 4 * t_max * t ^ 3 :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ht.2.le (by positivity)) (by positivity))
          _ = (2 * M₀ * M₁ ^ 2 + M₁ ^ 4 * t_max) * t ^ 3 := by ring
      rw [hrem_eq, Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyWeight_pos d b₀ x), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (cauchyWeight_nonneg d b₀ x)
      calc _ ≤ |(1 + δ t x) ^ (-b₀) - 1 - -b₀ * δ t x - -b₀ * (-b₀ - 1) / 2 * (δ t x) ^ 2| +
              |b₀ * (b₀ + 1) / 2 * ((δ t x) ^ 2 - t ^ 2 * u x ^ 2 / V x ^ 2)| := abs_add_le _ _
        _ ≤ C * K ^ 3 * t ^ 3 +
              (b₀ * (b₀ + 1) / 2) * ((2 * M₀ * M₁ ^ 2 + M₁ ^ 4 * t_max) * t ^ 3) := by
            refine add_le_add hterm1 ?_
            rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_mul_of_nonneg_left hterm2 (by positivity)
        _ = K_rem * t ^ 3 := by dsimp only [K_rem]; ring
    have hdiff_div : ((∫ x, ft t x) - ∫ x, cauchyWeight d b₀ x) / t ^ 2 -
        ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * (γ t / t ^ 2)) * E_grad) = (∫ x, remF x) / t ^ 2 := by
      rw [← hrem_int_eq]; field_simp [ht.1.ne']
    rw [hdiff_div, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht.1), ← Real.norm_eq_abs]
    calc ‖∫ x, remF x‖ / t ^ 2
        ≤ (∫ x, ‖remF x‖) / t ^ 2 :=
          div_le_div_of_nonneg_right (norm_integral_le_integral_norm _) (sq_nonneg t)
      _ ≤ (∫ x, (K_rem * t ^ 3) * cauchyWeight d b₀ x) / t ^ 2 :=
          div_le_div_of_nonneg_right (integral_mono_of_nonneg
            (Eventually.of_forall fun _ ↦ norm_nonneg _) (hw₀_int.const_mul _)
            (Eventually.of_forall hrem_pt)) (sq_nonneg t)
      _ = K_rem * (∫ x, cauchyWeight d b₀ x) * t := by
          rw [integral_const_mul]; field_simp [ht.1.ne']
  have hrew : (fun t ↦ ((∫ x, ft t x) - ∫ x, cauchyWeight d b₀ x) / t ^ 2) =
      fun t ↦ (((∫ x, ft t x) - ∫ x, cauchyWeight d b₀ x) / t ^ 2 -
        ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * (γ t / t ^ 2)) * E_grad)) +
        ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * (γ t / t ^ 2)) * E_grad) := by
    ext t; ring
  rw [hrew, show (b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * L_γ) * E_grad =
    0 + ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ * L_γ) * E_grad) by ring]
  exact herr_zero.add hmain_lim

/-- Strict-exponent case `(d : ℝ) + 1 < β` of the centered Bobkov–Ledoux weighted Poincaré
inequality, proved via `negPowerMean_lintegral_le_euclidean` and second-order small-`t`
asymptotics. -/
private theorem bobkovLedoux_cauchy_poincare_mean_zero_of_lt {d : ℕ} {β : ℝ}
    (hβ : (d : ℝ) + 1 < β) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ ∞ u)
    (hbdd₀ : ∃ M₀, ∀ x, |u x| ≤ M₀)
    (hbdd₁ : ∃ M₁, ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hbdd₂ : ∃ M₂, ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hmean : ∫ x, u x * cauchyWeight d β x = 0) :
    ∫ x, u x ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) ≤
      (1 / (2 * β)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x := by
  obtain ⟨M₀_raw, hM₀_raw⟩ := hbdd₀
  obtain ⟨M₁_raw, hM₁_raw⟩ := hbdd₁
  obtain ⟨M₂_raw, hM₂_raw⟩ := hbdd₂
  set M₀ := max M₀_raw 1; set M₁ := max M₁_raw 1; set M₂ := max M₂_raw 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₀ (x : EuclideanSpace ℝ (Fin d)) : |u x| ≤ M₀ := (hM₀_raw x).trans (le_max_left _ _)
  have hM₁ (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ u x‖ ≤ M₁ :=
    (hM₁_raw x).trans (le_max_left _ _)
  have hM₂ (x : EuclideanSpace ℝ (Fin d)) : ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂ :=
    (hM₂_raw x).trans (le_max_left _ _)
  set b₀ := β - 1
  have hb₀_add_one : b₀ + 1 = β := sub_add_cancel β 1
  have hb₀_gt_d : (d : ℝ) < b₀ := by dsimp only [b₀]; linarith
  have hb₀_pos : 0 < b₀ := lt_of_le_of_lt (Nat.cast_nonneg d) hb₀_gt_d
  have hβ_pos : 0 < β := by linarith
  have hd_half_b₀ : (d : ℝ) / 2 < b₀ := by linarith [Nat.cast_nonneg (α := ℝ) d]
  set p := -1 / b₀; set q := -1 / (b₀ - d)
  have hq_neg : q < 0 := div_neg_of_neg_of_pos (by norm_num) (sub_pos.2 hb₀_gt_d)
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
  have hV_pos (x : EuclideanSpace ℝ (Fin d)) : 0 < V x := by dsimp only [V]; positivity
  have hV_ge_one (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ V x := by
    dsimp only [V]; linarith [sq_nonneg ‖x‖]
  have hw₀_int : Integrable (cauchyWeight d b₀) volume := integrable_cauchyWeight hd_half_b₀
  set Z₀ := ∫ x, cauchyWeight d b₀ x
  have hZ₀_pos : 0 < Z₀ := integral_cauchyWeight_pos hd_half_b₀
  set t_max := min (min (1 / (2 * M₂)) (1 / (4 * M₀))) (1 / (2 * M₁))
  have ht_max_pos : 0 < t_max := by positivity
  have ht_M₂ : t_max ≤ 1 / (2 * M₂) := (min_le_left _ _).trans (min_le_left _ _)
  have ht_M₀ : t_max ≤ 1 / (4 * M₀) := (min_le_left _ _).trans (min_le_right _ _)
  have ht_M₁ : t_max ≤ 1 / (2 * M₁) := min_le_right _ _
  let γB : ℝ → ℝ := fun t ↦ t ^ 2 / (2 * (1 - t * M₂))
  let ft : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (V x * (1 + (1 * t * u x + 0 * ‖fderiv ℝ u x‖ ^ 2) / V x)) ^ (-b₀)
  let gt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t y ↦
    (V y * (1 + ((-1) * t * u y + γB t * ‖fderiv ℝ u y‖ ^ 2) / V y)) ^ (-b₀)
  have h1tM₂_ge {t : ℝ} (ht : t ≤ t_max) : 1 / 2 ≤ 1 - t * M₂ := by
    have : t * M₂ ≤ 1 / 2 := by
      calc t * M₂ ≤ (1 / (2 * M₂)) * M₂ :=
            mul_le_mul_of_nonneg_right (ht.trans ht_M₂) hM₂_pos.le
        _ = 1 / 2 := by field_simp [hM₂_pos.ne']
    linarith
  have hγB_bounds (t : ℝ) (_ : 0 < t) (ht : t ≤ t_max) : 0 ≤ γB t ∧ γB t ≤ t ^ 2 := by
    have h12 := h1tM₂_ge ht
    exact ⟨div_nonneg (sq_nonneg t) (by linarith), div_le_self (sq_nonneg t) (by linarith)⟩
  -- Step 1: Borell–Brascamp–Lieb gives `(∫ ft / Z₀) ^ q + (∫ gt / Z₀) ^ q ≥ 2`.
  have hbbl_ineq {t : ℝ} (ht₀ : 0 < t) (ht : t ≤ t_max) :
      ((∫ x, ft t x) / Z₀) ^ q + ((∫ y, gt t y) / Z₀) ^ q ≥ 2 := by
    have h1tM₂_pos : 0 < 1 - t * M₂ := by linarith [h1tM₂_ge ht]
    have hM₀t : M₀ * t ≤ 1 / 4 := by
      calc M₀ * t ≤ M₀ * (1 / (4 * M₀)) :=
            mul_le_mul_of_nonneg_left (ht.trans ht_M₀) hM₀_pos.le
        _ = 1 / 4 := by field_simp [hM₀_pos.ne']
    have htu_le (z : EuclideanSpace ℝ (Fin d)) : |t * u z / V z| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos ht₀, abs_of_pos (hV_pos z)]
      calc t * |u z| / V z ≤ t * |u z| := div_le_self (by positivity) (hV_ge_one z)
        _ ≤ t * M₀ := mul_le_mul_of_nonneg_left (hM₀ z) ht₀.le
        _ = M₀ * t := mul_comm _ _
        _ ≤ 1 / 4 := hM₀t
    have hbaseA_ge (x : EuclideanSpace ℝ (Fin d)) :
        1 / 4 ≤ 1 + (1 * t * u x + 0 * ‖fderiv ℝ u x‖ ^ 2) / V x := by
      simp only [one_mul, zero_mul, add_zero]; linarith [(abs_le.1 (htu_le x)).1]
    have hbaseB_ge (y : EuclideanSpace ℝ (Fin d)) :
        1 / 4 ≤ 1 + ((-1) * t * u y + γB t * ‖fderiv ℝ u y‖ ^ 2) / V y := by
      have hγ_nn : 0 ≤ γB t * ‖fderiv ℝ u y‖ ^ 2 :=
        mul_nonneg (hγB_bounds t ht₀ ht).1 (sq_nonneg _)
      have hdiv_ge : -(t * u y / V y) ≤ ((-1) * t * u y + γB t * ‖fderiv ℝ u y‖ ^ 2) / V y := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) (hV_pos y).le
      linarith [(abs_le.1 (htu_le y)).2]
    have hbaseA_pos (x : EuclideanSpace ℝ (Fin d)) :
        0 < V x * (1 + (1 * t * u x + 0 * ‖fderiv ℝ u x‖ ^ 2) / V x) :=
      mul_pos (hV_pos x) (by linarith [hbaseA_ge x])
    have hbaseB_pos (y : EuclideanSpace ℝ (Fin d)) :
        0 < V y * (1 + ((-1) * t * u y + γB t * ‖fderiv ℝ u y‖ ^ 2) / V y) :=
      mul_pos (hV_pos y) (by linarith [hbaseB_ge y])
    have hptwise (x y : EuclideanSpace ℝ (Fin d)) :
        negPowerMean p (1 / 2) (ENNReal.ofReal (ft t x)) (ENNReal.ofReal (gt t y)) ≤
          ENNReal.ofReal (cauchyWeight d b₀ ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y)) := by
      rw [negPowerMean_ofReal (by norm_num) (by norm_num)
        (Real.rpow_pos_of_pos (hbaseA_pos x) _) (Real.rpow_pos_of_pos (hbaseB_pos y) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hft_p : (ft t x) ^ p = V x + t * u x := by
        dsimp only [ft, p]
        rw [← Real.rpow_mul (hbaseA_pos x).le,
          show -b₀ * (-1 / b₀) = 1 by field_simp [hb₀_pos.ne'], Real.rpow_one]
        field_simp [(hV_pos x).ne']; ring
      have hgt_p : (gt t y) ^ p = V y - t * u y + γB t * ‖fderiv ℝ u y‖ ^ 2 := by
        dsimp only [gt, p]
        rw [← Real.rpow_mul (hbaseB_pos y).le,
          show -b₀ * (-1 / b₀) = 1 by field_simp [hb₀_pos.ne'], Real.rpow_one]
        field_simp [(hV_pos y).ne']; ring
      have hmid_eq : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_add]
      have hpar : (V x + V y) / 2 = V ((1 / 2 : ℝ) • (x + y)) + ‖x - y‖ ^ 2 / 4 := by
        dsimp only [V]
        have hp_law := parallelogram_law_with_norm ℝ x y
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
        linarith
      have htaylor := taylor_sub_le_fderiv_add_quad hu hM₂ x y
      have hcs : |fderiv ℝ u y (y - x)| ≤ ‖fderiv ℝ u y‖ * ‖x - y‖ := by
        rw [← Real.norm_eq_abs, norm_sub_rev x y]
        exact ContinuousLinearMap.le_opNorm (fderiv ℝ u y) (y - x)
      have hsq : 0 ≤ (1 - t * M₂) / 4 * ‖x - y‖ ^ 2 - t / 2 * ‖fderiv ℝ u y‖ * ‖x - y‖ +
          (1 / 2 : ℝ) * γB t * ‖fderiv ℝ u y‖ ^ 2 := by
        rw [show (1 - t * M₂) / 4 * ‖x - y‖ ^ 2 - t / 2 * ‖fderiv ℝ u y‖ * ‖x - y‖ +
            (1 / 2 : ℝ) * γB t * ‖fderiv ℝ u y‖ ^ 2 =
            (1 - t * M₂) / 4 * (‖x - y‖ - t / (1 - t * M₂) * ‖fderiv ℝ u y‖) ^ 2 by
          dsimp only [γB]; field_simp [h1tM₂_pos.ne']; ring]
        positivity
      have hbase_ge : V ((1 / 2 : ℝ) • (x + y)) ≤
          (1 - (1 / 2 : ℝ)) * (ft t x) ^ p + (1 / 2 : ℝ) * (gt t y) ^ p := by
        rw [hft_p, hgt_p]
        have hstep1 := mul_le_mul_of_nonneg_left htaylor ht₀.le
        have hstep2 := mul_le_mul_of_nonneg_left (abs_le.1 hcs).2 ht₀.le
        linarith
      rw [hmid_eq, cauchyWeight_def]
      change (((1 - 1 / 2) * ft t x ^ p + 1 / 2 * gt t y ^ p) ^ p⁻¹) ≤
        V ((1 / 2 : ℝ) • (x + y)) ^ (-b₀)
      rw [show p⁻¹ = -b₀ by dsimp only [p]; field_simp [hb₀_pos.ne']]
      exact Real.rpow_le_rpow_of_nonpos (hV_pos _) hbase_ge (neg_nonpos.2 hb₀_pos.le)
    have hcV : Continuous V := continuous_const.add (continuous_norm.pow 2)
    have hc_grad : Continuous (fun y ↦ ‖fderiv ℝ u y‖ ^ 2) :=
      ((hu.continuous_fderiv (by simp)).norm).pow 2
    have hcont_ft_pair : Continuous (ft t) ∧ Integrable (ft t) volume :=
      cauchy_perturbation_continuous_integrable hd_half_b₀ hb₀_pos
        (((continuous_const.mul hu.continuous).add (continuous_const.mul hc_grad)).div hcV
          fun x ↦ (hV_pos x).ne') hbaseA_ge
    obtain ⟨hcont_ft, hint_ft⟩ := hcont_ft_pair
    have hcont_gt_pair : Continuous (gt t) ∧ Integrable (gt t) volume :=
      cauchy_perturbation_continuous_integrable hd_half_b₀ hb₀_pos
        (((continuous_const.mul hu.continuous).add (continuous_const.mul hc_grad)).div hcV
          fun y ↦ (hV_pos y).ne') hbaseB_ge
    obtain ⟨hcont_gt, hint_gt⟩ := hcont_gt_pair
    have hbbl := negPowerMean_lintegral_le_euclidean d hb₀_gt_d
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (f := fun x ↦ ENNReal.ofReal (ft t x))
      (g := fun y ↦ ENNReal.ofReal (gt t y))
      (h := fun z ↦ ENNReal.ofReal (cauchyWeight d b₀ z))
      (ENNReal.measurable_ofReal.comp hcont_ft.measurable)
      (ENNReal.measurable_ofReal.comp hcont_gt.measurable)
      (ENNReal.measurable_ofReal.comp (continuous_cauchyWeight d b₀).measurable) hptwise
    have hIf_pos : 0 < ∫ x, ft t x := integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont_ft
      hint_ft (fun x ↦ (Real.rpow_pos_of_pos (hbaseA_pos x) _).le)
      (Real.rpow_pos_of_pos (hbaseA_pos 0) _).ne'
    have hIg_pos : 0 < ∫ y, gt t y := integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont_gt
      hint_gt (fun y ↦ (Real.rpow_pos_of_pos (hbaseB_pos y) _).le)
      (Real.rpow_pos_of_pos (hbaseB_pos 0) _).ne'
    have hl_ft : (∫⁻ x, ENNReal.ofReal (ft t x)) = ENNReal.ofReal (∫ x, ft t x) :=
      (ofReal_integral_eq_lintegral_ofReal hint_ft
        (Eventually.of_forall fun x ↦ (Real.rpow_pos_of_pos (hbaseA_pos x) _).le)).symm
    have hl_gt : (∫⁻ y, ENNReal.ofReal (gt t y)) = ENNReal.ofReal (∫ y, gt t y) :=
      (ofReal_integral_eq_lintegral_ofReal hint_gt
        (Eventually.of_forall fun y ↦ (Real.rpow_pos_of_pos (hbaseB_pos y) _).le)).symm
    have hl_Z₀ : (∫⁻ z, ENNReal.ofReal (cauchyWeight d b₀ z)) = ENNReal.ofReal Z₀ :=
      (ofReal_integral_eq_lintegral_ofReal hw₀_int
        (Eventually.of_forall (cauchyWeight_nonneg d b₀))).symm
    change negPowerMean q (1 / 2) _ _ ≤ _ at hbbl
    rw [hl_ft, hl_gt, hl_Z₀,
      negPowerMean_ofReal (by norm_num) (by norm_num) hIf_pos hIg_pos] at hbbl
    have hreal := (ENNReal.ofReal_le_ofReal_iff hZ₀_pos.le).1 hbbl
    have hsum_q_pos :
        0 < (1 - (1 / 2 : ℝ)) * (∫ x, ft t x) ^ q + (1 / 2 : ℝ) * (∫ y, gt t y) ^ q := by
      positivity
    have hpow_q := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hsum_q_pos q⁻¹) hreal hq_neg.le
    rw [Real.rpow_inv_rpow hsum_q_pos.le hq_neg.ne] at hpow_q
    have hZ₀q_pos : 0 < Z₀ ^ q := Real.rpow_pos_of_pos hZ₀_pos q
    have hdiv := div_le_div_of_nonneg_right hpow_q hZ₀q_pos.le
    rw [div_self hZ₀q_pos.ne', add_div, mul_div_assoc, mul_div_assoc,
      ← Real.div_rpow hIf_pos.le hZ₀_pos.le, ← Real.div_rpow hIg_pos.le hZ₀_pos.le] at hdiv
    linarith
  -- Step 2: Second-order limits of `(∫ ft / Z₀) ^ q` and `(∫ gt / Z₀) ^ q` as `t → 0⁺`.
  set E_u2 := ∫ x, u x ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))
  set E_grad := ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x
  have hmean' : ∫ x, u x * cauchyWeight d (b₀ + 1) x = 0 := by rwa [hb₀_add_one]
  have hlim_ft : Tendsto (fun t ↦ ((∫ x, ft t x) - Z₀) / t ^ 2) (𝓝[>] 0)
      (𝓝 ((b₀ * (b₀ + 1) / 2) * E_u2)) := by
    have h := tendsto_cauchy_perturbation_div_sq (L_γ := 0) hd_half_b₀ hb₀_pos
      (by norm_num : |(1 : ℝ)| = 1) hM₀_pos hM₁_pos ht_max_pos ht_M₀ ht_M₁ hu hM₀ hM₁ hmean'
      (γ := fun _ ↦ 0) (fun t _ _ ↦ ⟨le_rfl, sq_nonneg t⟩)
      (by simp only [zero_div]; exact tendsto_const_nhds)
    have hrhs : (b₀ * (b₀ + 1) / 2) *
        (∫ x, u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2))) -
        (b₀ * 0) * (∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (b₀ + 1) x) =
        (b₀ * (b₀ + 1) / 2) * E_u2 := by
      dsimp only [E_u2]; rw [hb₀_add_one]; ring
    rwa [hrhs] at h
  have hγB_lim : Tendsto (fun t ↦ γB t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have heq : (fun t ↦ γB t / t ^ 2) =ᶠ[𝓝[>] 0] fun t ↦ 1 / (2 * (1 - t * M₂)) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [γB]; field_simp [ht.ne']
    rw [tendsto_congr' heq]
    have hc : ContinuousAt (fun t : ℝ ↦ 1 / (2 * (1 - t * M₂))) 0 :=
      continuousAt_const.div
        (continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)))
        (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_gt : Tendsto (fun t ↦ ((∫ y, gt t y) - Z₀) / t ^ 2) (𝓝[>] 0)
      (𝓝 ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ / 2) * E_grad)) := by
    have h := tendsto_cauchy_perturbation_div_sq hd_half_b₀ hb₀_pos (by norm_num : |(-1 : ℝ)| = 1)
      hM₀_pos hM₁_pos ht_max_pos ht_M₀ ht_M₁ hu hM₀ hM₁ hmean' hγB_bounds hγB_lim
    have hrhs : (b₀ * (b₀ + 1) / 2) *
        (∫ x, u x ^ 2 * (cauchyWeight d (b₀ + 1) x / (1 + ‖x‖ ^ 2))) -
        (b₀ * (1 / 2)) * (∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (b₀ + 1) x) =
        (b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ / 2) * E_grad := by
      dsimp only [E_u2, E_grad]; rw [hb₀_add_one]; ring
    rwa [hrhs] at h
  obtain ⟨C_q, hC_q_nonneg, hq_cubic⟩ := rpow_one_add_cubic_approx q
  have hq_quad (z : ℝ) (hz : |z| ≤ 3 / 4) :
      |(1 + z) ^ q - 1 - q * z| ≤ (|q * (q - 1) / 2| + C_q) * z ^ 2 := by
    have h1 := hq_cubic z hz
    have hz1 : |z| ≤ 1 := hz.trans (by norm_num)
    have h3 : |z| ^ 3 ≤ z ^ 2 := by
      calc |z| ^ 3 = |z| ^ 2 * |z| := by ring
        _ ≤ |z| ^ 2 * 1 := mul_le_mul_of_nonneg_left hz1 (sq_nonneg _)
        _ = z ^ 2 := by rw [mul_one, sq_abs]
    calc |(1 + z) ^ q - 1 - q * z|
        = |((1 + z) ^ q - 1 - q * z - q * (q - 1) / 2 * z ^ 2) + q * (q - 1) / 2 * z ^ 2| := by
          ring_nf
      _ ≤ |(1 + z) ^ q - 1 - q * z - q * (q - 1) / 2 * z ^ 2| + |q * (q - 1) / 2 * z ^ 2| :=
          abs_add_le _ _
      _ ≤ C_q * |z| ^ 3 + |q * (q - 1) / 2| * z ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg z)]; exact add_le_add h1 le_rfl
      _ ≤ C_q * z ^ 2 + |q * (q - 1) / 2| * z ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left h3 hC_q_nonneg) le_rfl
      _ = (|q * (q - 1) / 2| + C_q) * z ^ 2 := by ring
  have hpow_q_asymp {a : ℝ → ℝ} {L : ℝ}
      (ha : Tendsto (fun t ↦ (a t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 L)) :
      Tendsto (fun t ↦ (a t ^ q - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (q * L)) := by
    have ht2_zero : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.pow 2).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have ha_diff_zero : Tendsto (fun t ↦ a t - 1) (𝓝[>] 0) (𝓝 0) := by
      have heq : (fun t : ℝ ↦ a t - 1) =ᶠ[𝓝[>] 0] fun t ↦ ((a t - 1) / t ^ 2) * t ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne']
      rw [tendsto_congr' heq]
      simpa only [mul_zero] using ha.mul ht2_zero
    have hrem_zero : Tendsto
        (fun t ↦ ((1 + (a t - 1)) ^ q - 1 - q * (a t - 1)) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hmaj_zero : Tendsto
          (fun t ↦ (|q * (q - 1) / 2| + C_q) * (((a t - 1) / t ^ 2) ^ 2 * t ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using ((ha.pow 2).mul ht2_zero).const_mul (|q * (q - 1) / 2| + C_q)
      refine squeeze_zero_norm' ?_ hmaj_zero
      filter_upwards [self_mem_nhdsWithin,
        ha_diff_zero.eventually (Metric.closedBall_mem_nhds 0 (by norm_num : (0 : ℝ) < 3 / 4))]
        with t (ht : 0 < t) hball
      rw [dist_zero_right, Real.norm_eq_abs] at hball
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos ht)]
      calc |(1 + (a t - 1)) ^ q - 1 - q * (a t - 1)| / t ^ 2
          ≤ (|q * (q - 1) / 2| + C_q) * (a t - 1) ^ 2 / t ^ 2 :=
            div_le_div_of_nonneg_right (hq_quad (a t - 1) hball) (sq_nonneg t)
        _ = (|q * (q - 1) / 2| + C_q) * (((a t - 1) / t ^ 2) ^ 2 * t ^ 2) := by field_simp [ht.ne']
    have hsplit : (fun t ↦ (a t ^ q - 1) / t ^ 2) = fun t ↦ q * ((a t - 1) / t ^ 2) +
        ((1 + (a t - 1)) ^ q - 1 - q * (a t - 1)) / t ^ 2 := by
      ext t; rw [add_sub_cancel]; ring
    rw [hsplit, show q * L = q * L + 0 by ring]
    exact (ha.const_mul q).add hrem_zero
  have hA_lim : Tendsto (fun t ↦ (((∫ x, ft t x) / Z₀) - 1) / t ^ 2) (𝓝[>] 0)
      (𝓝 (Z₀⁻¹ * ((b₀ * (b₀ + 1) / 2) * E_u2))) := by
    have heq : (fun t ↦ (((∫ x, ft t x) / Z₀) - 1) / t ^ 2) =
        fun t ↦ Z₀⁻¹ * (((∫ x, ft t x) - Z₀) / t ^ 2) := by ext t; field_simp [hZ₀_pos.ne']
    rw [heq]; exact hlim_ft.const_mul Z₀⁻¹
  have hB_lim : Tendsto (fun t ↦ (((∫ y, gt t y) / Z₀) - 1) / t ^ 2) (𝓝[>] 0)
      (𝓝 (Z₀⁻¹ * ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ / 2) * E_grad))) := by
    have heq : (fun t ↦ (((∫ y, gt t y) / Z₀) - 1) / t ^ 2) =
        fun t ↦ Z₀⁻¹ * (((∫ y, gt t y) - Z₀) / t ^ 2) := by ext t; field_simp [hZ₀_pos.ne']
    rw [heq]; exact hlim_gt.const_mul Z₀⁻¹
  have hsum_nonneg : 0 ≤ (q * b₀ / Z₀) * (β * E_u2 - (1 / 2) * E_grad) := by
    have hcomb_eq :
        q * (Z₀⁻¹ * ((b₀ * (b₀ + 1) / 2) * E_u2)) +
          q * (Z₀⁻¹ * ((b₀ * (b₀ + 1) / 2) * E_u2 - (b₀ / 2) * E_grad)) =
          (q * b₀ / Z₀) * (β * E_u2 - (1 / 2) * E_grad) := by
      rw [← hb₀_add_one]; field_simp [hZ₀_pos.ne']; ring
    rw [← hcomb_eq]
    refine ge_of_tendsto ((hpow_q_asymp hA_lim).add (hpow_q_asymp hB_lim)) ?_
    filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
    have hge2 := hbbl_ineq ht.1 ht.2.le
    rw [show ((((∫ x, ft t x) / Z₀) ^ q - 1) / t ^ 2) + ((((∫ y, gt t y) / Z₀) ^ q - 1) / t ^ 2) =
      ((((∫ x, ft t x) / Z₀) ^ q + ((∫ y, gt t y) / Z₀) ^ q) - 2) / t ^ 2 by ring]
    exact div_nonneg (by linarith) (sq_nonneg t)
  have hqb₀_neg : q * b₀ / Z₀ < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq_neg hb₀_pos) hZ₀_pos
  have hinner_nonpos : β * E_u2 - (1 / 2) * E_grad ≤ 0 := by
    by_contra! hpos; linarith [mul_neg_of_neg_of_pos hqb₀_neg hpos]
  have hdiv := div_nonpos_of_nonpos_of_nonneg hinner_nonpos hβ_pos.le
  have hrew : (β * E_u2 - 1 / 2 * E_grad) / β = E_u2 - 1 / (2 * β) * E_grad := by
    field_simp [hβ_pos.ne']
  linarith

/-- Centering helper: subtracting a constant `c` preserves `ContDiff ℝ ∞`, `fderiv`, and
`iteratedFDeriv ℝ 2`, and choosing `c = (∫ u * w) / (∫ w)` produces a zero Cauchy mean. -/
private theorem cauchy_sub_mean_spec {d : ℕ} {β : ℝ} (hβ : (d : ℝ) / 2 < β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u)
    {M₀ : ℝ} (hM₀ : ∀ x, |u x| ≤ M₀) :
    let c := (∫ x, u x * cauchyWeight d β x) / ∫ x, cauchyWeight d β x
    ContDiff ℝ ∞ (fun x ↦ u x - c) ∧
      (∀ x, fderiv ℝ (fun y ↦ u y - c) x = fderiv ℝ u x) ∧
      (∀ x, iteratedFDeriv ℝ 2 (fun y ↦ u y - c) x = iteratedFDeriv ℝ 2 u x) ∧
      (∫ x, (u x - c) * cauchyWeight d β x = 0) := by
  intro c
  have hw_int : Integrable (cauchyWeight d β) volume := integrable_cauchyWeight hβ
  have hZ_pos : 0 < ∫ x, cauchyWeight d β x := integral_cauchyWeight_pos hβ
  have hfderiv (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fun y ↦ u y - c) x = fderiv ℝ u x :=
    fderiv_sub_const c
  refine ⟨hu.sub contDiff_const, hfderiv, fun x ↦ ?_, ?_⟩
  · ext m; rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, funext hfderiv]
  · have hu_int := integrable_mul_cauchyWeight hβ hu.continuous hM₀
    have hsub : (fun x ↦ (u x - c) * cauchyWeight d β x) =
        fun x ↦ u x * cauchyWeight d β x - c * cauchyWeight d β x := by ext x; ring
    rw [hsub, integral_sub hu_int (hw_int.const_mul c), integral_const_mul]
    dsimp only [c]; rw [div_mul_cancel₀ _ hZ_pos.ne', sub_self]

/-- **Bobkov–Ledoux (2009) weighted Poincaré inequality for Cauchy measures (mean-zero form)**:
for `(d : ℝ) + 1 ≤ β` and any smooth function `u : EuclideanSpace ℝ (Fin d) → ℝ` with bounded
value and bounded first and second Fréchet derivatives satisfying
`∫ x, u x * cauchyWeight d β x = 0`,
`∫ x, u x ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) ≤
  (1 / (2 * β)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x`. -/
theorem bobkovLedoux_cauchy_poincare_mean_zero {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hbdd₀ : ∃ M₀, ∀ x, |u x| ≤ M₀)
    (hbdd₁ : ∃ M₁, ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hbdd₂ : ∃ M₂, ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂)
    (hmean : ∫ x, u x * cauchyWeight d β x = 0) :
    ∫ x, u x ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) ≤
      (1 / (2 * β)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x := by
  rcases hβ.eq_or_lt with rfl | hβ_lt
  · set β₀ : ℝ := (d : ℝ) + 1
    have hβ₀_pos : 0 < β₀ := by dsimp only [β₀]; linarith [Nat.cast_nonneg (α := ℝ) d]
    have hd_half : (d : ℝ) / 2 < β₀ := by dsimp only [β₀]; linarith [Nat.cast_nonneg (α := ℝ) d]
    obtain ⟨M₀, hM₀⟩ := hbdd₀; obtain ⟨M₁, hM₁⟩ := hbdd₁; obtain ⟨M₂, hM₂⟩ := hbdd₂
    set M₀' := max M₀ 0; set M₁' := max M₁ 0
    have hM₀' (x : EuclideanSpace ℝ (Fin d)) : |u x| ≤ M₀' := (hM₀ x).trans (le_max_left _ _)
    have hM₁' (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ u x‖ ≤ M₁' :=
      (hM₁ x).trans (le_max_left _ _)
    let βn : ℕ → ℝ := fun n ↦ β₀ + 1 / ((n : ℝ) + 1)
    have hβn_gt (n : ℕ) : (d : ℝ) + 1 < βn n := by
      dsimp only [βn, β₀]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hβn_ge (n : ℕ) : β₀ ≤ βn n := (hβn_gt n).le
    have hβn_lim : Tendsto βn atTop (𝓝 β₀) := by
      simpa [βn] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add β₀
    have hw_mono (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
        cauchyWeight d (βn n) x ≤ cauchyWeight d β₀ x := by
      rw [cauchyWeight_def, cauchyWeight_def]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖x‖]) (neg_le_neg (hβn_ge n))
    have hw₀_int : Integrable (cauchyWeight d β₀) volume := integrable_cauchyWeight hd_half
    have hZ₀_pos : 0 < ∫ x, cauchyWeight d β₀ x := integral_cauchyWeight_pos hd_half
    let Zn : ℕ → ℝ := fun n ↦ ∫ x, cauchyWeight d (βn n) x
    have hZn_pos (n : ℕ) : 0 < Zn n := integral_cauchyWeight_pos (hd_half.trans_le (hβn_ge n))
    let cn : ℕ → ℝ := fun n ↦ (∫ x, u x * cauchyWeight d (βn n) x) / Zn n
    have hstep (n : ℕ) :
        ∫ x, (u x - cn n) ^ 2 * (cauchyWeight d (βn n) x / (1 + ‖x‖ ^ 2)) ≤
          (1 / (2 * βn n)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (βn n) x := by
      obtain ⟨hun_cd, hun_fderiv, hun_iter2, hun_mean⟩ :=
        cauchy_sub_mean_spec (hd_half.trans_le (hβn_ge n)) hu hM₀
      have hres := bobkovLedoux_cauchy_poincare_mean_zero_of_lt (hβn_gt n) hun_cd
        ⟨M₀ + |cn n|, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₀ x) le_rfl)⟩
        ⟨M₁, fun x ↦ by rw [hun_fderiv x]; exact hM₁ x⟩
        ⟨M₂, fun x ↦ by rw [hun_iter2 x]; exact hM₂ x⟩
        hun_mean
      simpa only [hun_fderiv] using hres
    have hcn_bdd (n : ℕ) : |cn n| ≤ M₀' := by
      dsimp only [cn]
      rw [abs_div, abs_of_pos (hZn_pos n), div_le_iff₀ (hZn_pos n), ← Real.norm_eq_abs]
      calc ‖∫ x, u x * cauchyWeight d (βn n) x‖
          ≤ ∫ x, ‖u x * cauchyWeight d (βn n) x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, M₀' * cauchyWeight d (βn n) x :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              ((integrable_cauchyWeight (hd_half.trans_le (hβn_ge n))).const_mul M₀')
              (Eventually.of_forall fun x ↦ by
                dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyWeight_pos d (βn n) x)]
                exact mul_le_mul_of_nonneg_right (hM₀' x) (cauchyWeight_nonneg d (βn n) x))
        _ = M₀' * Zn n := integral_const_mul _ _
    have hw_lim (x : EuclideanSpace ℝ (Fin d)) :
        Tendsto (fun n ↦ cauchyWeight d (βn n) x) atTop (𝓝 (cauchyWeight d β₀ x)) := by
      simp only [cauchyWeight_def]
      exact Tendsto.rpow tendsto_const_nhds hβn_lim.neg (Or.inl (by positivity))
    have hZn_lim : Tendsto Zn atTop (𝓝 (∫ x, cauchyWeight d β₀ x)) :=
      tendsto_integral_of_dominated_convergence (cauchyWeight d β₀)
        (fun n ↦ (continuous_cauchyWeight d (βn n)).aestronglyMeasurable) hw₀_int
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (cauchyWeight_nonneg d (βn n) x)]; exact hw_mono n x)
        (Eventually.of_forall hw_lim)
    have hnum_lim : Tendsto (fun n ↦ ∫ x, u x * cauchyWeight d (βn n) x) atTop (𝓝 0) := by
      rw [← hmean]
      exact tendsto_integral_of_dominated_convergence (fun x ↦ M₀' * cauchyWeight d β₀ x)
        (fun n ↦ hu.continuous.aestronglyMeasurable.mul
          (continuous_cauchyWeight d (βn n)).aestronglyMeasurable)
        (hw₀_int.const_mul M₀')
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyWeight_pos d (βn n) x)]
          exact mul_le_mul (hM₀' x) (hw_mono n x) (cauchyWeight_nonneg d (βn n) x)
            (le_max_right _ _))
        (Eventually.of_forall fun x ↦ (hw_lim x).const_mul (u x))
    have hcn_lim : Tendsto cn atTop (𝓝 0) := by
      have hdiv := hnum_lim.div hZn_lim hZ₀_pos.ne'
      rwa [zero_div] at hdiv
    have hlhs_lim : Tendsto
        (fun n ↦ ∫ x, (u x - cn n) ^ 2 * (cauchyWeight d (βn n) x / (1 + ‖x‖ ^ 2))) atTop
        (𝓝 (∫ x, u x ^ 2 * (cauchyWeight d β₀ x / (1 + ‖x‖ ^ 2)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (2 * M₀') ^ 2 * cauchyWeight d β₀ x)
        (fun n ↦ (((hu.continuous.sub continuous_const).pow 2).mul
          ((continuous_cauchyWeight d (βn n)).div (continuous_const.add (continuous_norm.pow 2))
            fun x ↦ (by positivity : (1 : ℝ) + ‖x‖ ^ 2 ≠ 0))).aestronglyMeasurable)
        (hw₀_int.const_mul ((2 * M₀') ^ 2))
        (fun n ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ by
          simpa using ((tendsto_const_nhds.sub hcn_lim).pow 2).mul ((hw_lim x).div_const _))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
        (div_nonneg (cauchyWeight_nonneg d (βn n) x) (by positivity)))]
      have hub : |u x - cn n| ≤ 2 * M₀' := by
        calc |u x - cn n| ≤ |u x| + |cn n| := abs_sub _ _
          _ ≤ M₀' + M₀' := add_le_add (hM₀' x) (hcn_bdd n)
          _ = 2 * M₀' := by ring
      have hub_sq : (u x - cn n) ^ 2 ≤ (2 * M₀') ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (u x - cn n), le_max_right M₀ 0]) hub
      exact mul_le_mul hub_sq
        ((div_le_self (cauchyWeight_nonneg d (βn n) x) (by linarith [sq_nonneg ‖x‖])).trans
          (hw_mono n x))
        (div_nonneg (cauchyWeight_nonneg d (βn n) x) (by positivity)) (sq_nonneg _)
    have hrhs_lim : Tendsto
        (fun n ↦ (1 / (2 * βn n)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d (βn n) x) atTop
        (𝓝 ((1 / (2 * β₀)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β₀ x)) := by
      refine Tendsto.mul (tendsto_const_nhds.div (hβn_lim.const_mul 2) (by positivity)) ?_
      exact tendsto_integral_of_dominated_convergence (fun x ↦ M₁' ^ 2 * cauchyWeight d β₀ x)
        (fun n ↦ ((((hu.continuous_fderiv (by simp)).norm).pow 2).mul
          (continuous_cauchyWeight d (βn n))).aestronglyMeasurable)
        (hw₀_int.const_mul (M₁' ^ 2))
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cauchyWeight_nonneg d (βn n) x))]
          exact mul_le_mul (sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ u x), le_max_right M₁ 0])
            (hM₁' x)) (hw_mono n x) (cauchyWeight_nonneg d (βn n) x) (sq_nonneg _))
        (Eventually.of_forall fun x ↦ (hw_lim x).const_mul _)
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep)
  · exact bobkovLedoux_cauchy_poincare_mean_zero_of_lt hβ_lt hu hbdd₀ hbdd₁ hbdd₂ hmean

/-- Centered-at-mean version of the Bobkov–Ledoux weighted Poincaré inequality, factoring the
shared reduction for `bobkovLedoux_cauchy_poincare` and `bobkovLedoux_cauchy_poincare_lintegral`. -/
private theorem bobkovLedoux_cauchy_poincare_sub_mean {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hbdd₀ : ∃ M₀, ∀ x, |u x| ≤ M₀)
    (hbdd₁ : ∃ M₁, ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hbdd₂ : ∃ M₂, ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) :
    let c₀ := (∫ x, u x * cauchyWeight d β x) / ∫ x, cauchyWeight d β x
    ∫ x, (u x - c₀) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) ≤
      (1 / (2 * β)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x := by
  intro c₀
  have hd_half : (d : ℝ) / 2 < β := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨M₀, hM₀⟩ := hbdd₀; obtain ⟨M₁, hM₁⟩ := hbdd₁; obtain ⟨M₂, hM₂⟩ := hbdd₂
  obtain ⟨hu₀_cd, hu₀_fderiv, hu₀_iter2, hu₀_mean⟩ := cauchy_sub_mean_spec hd_half hu hM₀
  have hres := bobkovLedoux_cauchy_poincare_mean_zero hβ hu₀_cd
    ⟨M₀ + |c₀|, fun x ↦ (abs_sub _ _).trans (add_le_add (hM₀ x) le_rfl)⟩
    ⟨M₁, fun x ↦ by rw [hu₀_fderiv x]; exact hM₁ x⟩
    ⟨M₂, fun x ↦ by rw [hu₀_iter2 x]; exact hM₂ x⟩
    hu₀_mean
  simpa only [hu₀_fderiv] using hres

/-- **Bobkov–Ledoux (2009) weighted Poincaré inequality for Cauchy measures (uncentered form)**:
for `(d : ℝ) + 1 ≤ β` and any smooth function `u : EuclideanSpace ℝ (Fin d) → ℝ` with bounded
value and bounded first and second Fréchet derivatives,
`⨅ c : ℝ, ∫ x, (u x - c) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2)) ≤
  (1 / (2 * β)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x`. -/
theorem bobkovLedoux_cauchy_poincare {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hbdd₀ : ∃ M₀, ∀ x, |u x| ≤ M₀)
    (hbdd₁ : ∃ M₁, ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hbdd₂ : ∃ M₂, ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) :
    (⨅ c : ℝ, ∫ x, (u x - c) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) ≤
      (1 / (2 * β)) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x := by
  have hbdd_below : BddBelow
      (range fun c : ℝ ↦ ∫ x, (u x - c) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) :=
    ⟨0, by
      rintro _ ⟨c, rfl⟩
      exact integral_nonneg fun x ↦
        mul_nonneg (sq_nonneg _) (div_nonneg (cauchyWeight_nonneg d β x) (by positivity))⟩
  exact (ciInf_le hbdd_below _).trans
    (bobkovLedoux_cauchy_poincare_sub_mean hβ hu hbdd₀ hbdd₁ hbdd₂)

/-- Extended-nonnegative Lebesgue integral (`lintegral` / `ℝ≥0∞`) form of the Bobkov–Ledoux
weighted Poincaré inequality for Cauchy measures, directly suited for bounding
`weightedPoincareConstant`. -/
theorem bobkovLedoux_cauchy_poincare_lintegral {d : ℕ} {β : ℝ} (hβ : (d : ℝ) + 1 ≤ β)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hbdd₀ : ∃ M₀, ∀ x, |u x| ≤ M₀)
    (hbdd₁ : ∃ M₁, ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hbdd₂ : ∃ M₂, ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M₂) :
    (⨅ c : ℝ, ∫⁻ x, ENNReal.ofReal ((u x - c) ^ 2) *
        ENNReal.ofReal (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) ≤
      ENNReal.ofReal (1 / (2 * β)) *
        ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) * ENNReal.ofReal (cauchyWeight d β x) := by
  have hd_half : (d : ℝ) / 2 < β := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hβ_pos : 0 < β := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨M₀, hM₀⟩ := hbdd₀; obtain ⟨M₁, hM₁⟩ := hbdd₁
  set M₀' := max M₀ 0; set M₁' := max M₁ 0
  set c₀ := (∫ x, u x * cauchyWeight d β x) / ∫ x, cauchyWeight d β x
  have hbochner := bobkovLedoux_cauchy_poincare_sub_mean hβ hu ⟨M₀, hM₀⟩ ⟨M₁, hM₁⟩ hbdd₂
  have hint_lhs : Integrable
      (fun x ↦ (u x - c₀) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) volume := by
    have heq : (fun x ↦ (u x - c₀) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) =
        fun x ↦ ((u x - c₀) ^ 2 / (1 + ‖x‖ ^ 2)) * cauchyWeight d β x := by ext x; ring
    rw [heq]
    refine integrable_mul_cauchyWeight hd_half (((hu.continuous.sub continuous_const).pow 2).div
      (continuous_const.add (continuous_norm.pow 2)) fun _ ↦ by positivity)
      (M := (M₀' + |c₀|) ^ 2) fun x ↦ ?_
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
    refine (div_le_self (sq_nonneg _) (by linarith [sq_nonneg ‖x‖])).trans ?_
    have hub : |u x - c₀| ≤ M₀' + |c₀| :=
      (abs_sub _ _).trans (add_le_add ((hM₀ x).trans (le_max_left _ _)) le_rfl)
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (u x - c₀), le_max_right M₀ 0, abs_nonneg c₀]) hub
  have hint_rhs : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x) volume :=
    integrable_mul_cauchyWeight hd_half (((hu.continuous_fderiv (by simp)).norm).pow 2)
      (M := M₁' ^ 2) fun x ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ u x), le_max_right M₁ 0])
          ((hM₁ x).trans (le_max_left _ _))
  refine (iInf_le _ c₀).trans ?_
  have hlhs_eq : (∫⁻ x, ENNReal.ofReal ((u x - c₀) ^ 2) *
      ENNReal.ofReal (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) =
      ENNReal.ofReal (∫ x, (u x - c₀) ^ 2 * (cauchyWeight d β x / (1 + ‖x‖ ^ 2))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _)
        (div_nonneg (cauchyWeight_nonneg d β x) (by positivity)))]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
  have hrhs_eq : (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ u x‖ ^ 2) *
      ENNReal.ofReal (cauchyWeight d β x)) =
      ENNReal.ofReal (∫ x, ‖fderiv ℝ u x‖ ^ 2 * cauchyWeight d β x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_rhs
      (Eventually.of_forall fun x ↦ mul_nonneg (sq_nonneg _) (cauchyWeight_nonneg d β x))]
    exact lintegral_congr fun x ↦ (ENNReal.ofReal_mul (sq_nonneg _)).symm
  rw [hlhs_eq, hrhs_eq, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hbochner

end PaperLib.MeasureTheory
