module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import PaperLib.Probability.RandomMatrixUniversality.SilversteinResolvent
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur

import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Complex Marchenko--Pastur Stieltjes Transform and Quantitative Stability

Under standard Lean axioms, complex-analytic properties of the Marchenko--Pastur Stieltjes
transform `mpStieltjes`,
companion transform `mpCompanion`, their variance-scaled versions `mpStieltjesScaled` and
`mpCompanionScaled` (`σ ∈ (0, 1]`), and the stability denominator `mpStabilityDenom`:

* Exact quadratic equation `σ² γ w m² + (w + σ² (γ - 1)) m + 1 = 0`, discriminant identity
  `mpStabilityDenom² = (w - σ² a_-(γ)) * (w - σ² a_+(γ))`, and residual factorization.
* Uniform upper and lower bounds on `‖m‖`, `‖m⁻¹‖`, `‖w m₂‖`, `‖(w m₂)⁻¹‖`, and `Im m` on bounded
  domains away from the origin.
* Sharp outside-edge imaginary-part bound `Im m_{MP_γ}(E + i η) ≤ C η / √((E - a_+(γ)) + η)`,
  small-variance bound for `σ² a_+(γ) ≤ 1/4` at `Re w = 1`, and strict bulk lower bound inside
  `(a_-(γ), a_+(γ))`.
* Antitonicity of `η ↦ Im m(E + i η) / η` and `η ↦ ‖mpStabilityDenom(E + i η)‖`, Lipschitz
  continuity of `mpStieltjesScaled` in `w`, and the universal quadratic stability dichotomy.

## Main declarations

* `ProbabilityTheory.mpStieltjes`, `ProbabilityTheory.mpCompanion`,
  `ProbabilityTheory.mpStieltjesScaled`, `ProbabilityTheory.mpCompanionScaled`,
  `ProbabilityTheory.mpStabilityDenom`, `ProbabilityTheory.mpControl`.
* `ProbabilityTheory.mpStieltjesScaled_quad_eq`, `ProbabilityTheory.mpStabilityDenom_sq`,
  `ProbabilityTheory.mp_scaled_residual_factor`, `ProbabilityTheory.norm_mpStieltjesScaled_le`,
  `ProbabilityTheory.norm_inv_mpStieltjesScaled_le`,
  `ProbabilityTheory.norm_mul_mpCompanionScaled_le`,
  `ProbabilityTheory.norm_inv_mul_mpCompanionScaled_le`.
* `ProbabilityTheory.im_mpStieltjesScaled_ge`,
  `ProbabilityTheory.im_mpStieltjesScaled_le_mul_norm_denom`,
  `ProbabilityTheory.im_mpStieltjes_le_outside_edge`,
  `ProbabilityTheory.im_mpStieltjesScaled_le_small_sigma`,
  `ProbabilityTheory.norm_mpStabilityDenom_ge_small_sigma`,
  `ProbabilityTheory.im_mpStieltjes_ge_bulk`.
* `ProbabilityTheory.im_mpStieltjesScaled_div_im_antitone`,
  `ProbabilityTheory.norm_mpStabilityDenom_monotone_im`,
  `ProbabilityTheory.norm_mpStieltjesScaled_sub_le`,
  `ProbabilityTheory.quadratic_stability_small_branch`,
  `ProbabilityTheory.quadratic_stability_large_e`,
  `ProbabilityTheory.quadratic_stability_dichotomy`.
-/

public section
noncomputable section

open Complex MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ComplexOrder ENNReal NNReal

namespace ProbabilityTheory

section MPComplex

/-- Complex Marchenko--Pastur Stieltjes transform `m_{MP_γ}(w) = ∫ (x - w)⁻¹ d(MP_γ)(x)`. -/
def mpStieltjes (γ : ℝ) (w : ℂ) : ℂ :=
  resolventTransform (TauCeti.Probability.marchenkoPastur γ.toNNReal) w

/-- Definitional expansion of `ProbabilityTheory.mpStieltjes`. -/
theorem mpStieltjes_def (γ : ℝ) (w : ℂ) :
    mpStieltjes γ w = resolventTransform (TauCeti.Probability.marchenkoPastur γ.toNNReal) w :=
  (rfl)

/-- Companion Marchenko--Pastur Stieltjes transform `γ m_{MP_γ}(w) - (1 - γ) w⁻¹`. -/
def mpCompanion (γ : ℝ) (w : ℂ) : ℂ :=
  (γ : ℂ) * mpStieltjes γ w - (1 - (γ : ℂ)) * w⁻¹

/-- Definitional expansion of `ProbabilityTheory.mpCompanion`. -/
theorem mpCompanion_def (γ : ℝ) (w : ℂ) :
    mpCompanion γ w = (γ : ℂ) * mpStieltjes γ w - (1 - (γ : ℂ)) * w⁻¹ := (rfl)

/-- Variance-scaled Marchenko--Pastur Stieltjes transform `σ⁻² m_{MP_γ}(w / σ²)` for `σ > 0`. -/
def mpStieltjesScaled (σ γ : ℝ) (w : ℂ) : ℂ :=
  (((σ ^ 2 : ℝ) : ℂ)⁻¹) * mpStieltjes γ (w / ((σ ^ 2 : ℝ) : ℂ))

/-- Definitional expansion of `ProbabilityTheory.mpStieltjesScaled`. -/
theorem mpStieltjesScaled_def (σ γ : ℝ) (w : ℂ) :
    mpStieltjesScaled σ γ w = (((σ ^ 2 : ℝ) : ℂ)⁻¹) * mpStieltjes γ (w / ((σ ^ 2 : ℝ) : ℂ)) :=
  (rfl)

/-- At `σ = 1`, `mpStieltjesScaled 1 γ w = mpStieltjes γ w`. -/
@[simp, grind =] theorem mpStieltjesScaled_one (γ : ℝ) (w : ℂ) :
    mpStieltjesScaled 1 γ w = mpStieltjes γ w := by simp [mpStieltjesScaled_def]

/-- Variance-scaled companion Stieltjes transform `γ m_{σ,γ}(w) - (1 - γ) w⁻¹`. -/
def mpCompanionScaled (σ γ : ℝ) (w : ℂ) : ℂ :=
  (γ : ℂ) * mpStieltjesScaled σ γ w - (1 - (γ : ℂ)) * w⁻¹

/-- Definitional expansion of `ProbabilityTheory.mpCompanionScaled`. -/
theorem mpCompanionScaled_def (σ γ : ℝ) (w : ℂ) :
    mpCompanionScaled σ γ w = (γ : ℂ) * mpStieltjesScaled σ γ w - (1 - (γ : ℂ)) * w⁻¹ := (rfl)

/-- At `σ = 1`, `mpCompanionScaled 1 γ w = mpCompanion γ w`. -/
@[simp, grind =] theorem mpCompanionScaled_one (γ : ℝ) (w : ℂ) :
    mpCompanionScaled 1 γ w = mpCompanion γ w := by simp [mpCompanionScaled_def, mpCompanion_def]

/-- Stability denominator `2 σ² γ (1 + w m_{σ,γ}(w)) + (w - σ² (1 + γ))` of the scaled
Marchenko--Pastur self-consistent equation. -/
def mpStabilityDenom (σ γ : ℝ) (w : ℂ) : ℂ :=
  2 * ((σ ^ 2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ γ w) +
    (w - ((σ ^ 2 * (1 + γ) : ℝ) : ℂ))

/-- Definitional expansion of `ProbabilityTheory.mpStabilityDenom`. -/
theorem mpStabilityDenom_def (σ γ : ℝ) (w : ℂ) :
    mpStabilityDenom σ γ w =
      2 * ((σ ^ 2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ γ w) +
        (w - ((σ ^ 2 * (1 + γ) : ℝ) : ℂ)) := (rfl)

/-- Local Marchenko--Pastur entrywise control parameter
`√((Im m_{σ,γ}(w)) / (n * Im w)) + (n * Im w)⁻¹`. -/
def mpControl (σ γ : ℝ) (n : ℕ) (w : ℂ) : ℝ :=
  Real.sqrt ((mpStieltjesScaled σ γ w).im / ((n : ℝ) * w.im)) + ((n : ℝ) * w.im)⁻¹

/-- Definitional expansion of `ProbabilityTheory.mpControl`. -/
theorem mpControl_def (σ γ : ℝ) (n : ℕ) (w : ℂ) :
    mpControl σ γ n w =
      Real.sqrt ((mpStieltjesScaled σ γ w).im / ((n : ℝ) * w.im)) + ((n : ℝ) * w.im)⁻¹ := (rfl)

/-- `mpControl` is nonnegative whenever `0 ≤ w.im`. -/
theorem mpControl_nonneg (σ γ : ℝ) (n : ℕ) {w : ℂ} (hw : 0 ≤ w.im) :
    0 ≤ mpControl σ γ n w := by
  rw [mpControl_def]; exact add_nonneg (Real.sqrt_nonneg _) (by positivity)

private lemma mul_inv_sqrt_self {γ : ℝ} (hγ : 0 < γ) : γ * (Real.sqrt γ)⁻¹ = Real.sqrt γ := by
  rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hγ).ne', Real.mul_self_sqrt hγ.le]

/-- Connection to `SilversteinResolvent`: `mpCompanion (p / n) w` equals
`silversteinCompanionTransform n 1 w` on `ℂ₊`. -/
theorem mpCompanion_eq_silversteinCompanionTransform {p n : ℕ} (hn : 1 ≤ n) {w : ℂ}
    (hw : 0 < w.im) :
    mpCompanion ((p : ℝ) / n) w =
      silversteinCompanionTransform n (Matrix.PosSemidef.one (n := Fin p) (R := ℂ)) w := by
  rw [silversteinCompanionTransform_one_eq_marchenkoPastur hn hw, mpCompanion_def, mpStieltjes_def]
  have hnn : ((p : ℝ) / n).toNNReal = ⟨(p : ℝ) / n, by positivity⟩ := by
    ext; exact Real.coe_toNNReal _ (by positivity)
  rw [hnn]; push_cast; rfl

/-- Exact quadratic equation for `mpStieltjesScaled σ γ w` on `ℂ₊` (`0 < σ`, `0 ≤ γ`). -/
theorem mpStieltjesScaled_quad_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ} (hw : 0 < w.im) :
    ((σ ^ 2 * γ : ℝ) : ℂ) * w * (mpStieltjesScaled σ γ w) ^ 2 +
      (w + ((σ ^ 2 * (γ - 1) : ℝ) : ℂ)) * mpStieltjesScaled σ γ w + 1 = 0 := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have hσ2C : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ2.ne'
  set z : ℂ := w / ((σ ^ 2 : ℝ) : ℂ)
  have hz_im : 0 < z.im := by
    dsimp only [z]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hσ2) hw
  have hnot : z ∉ ((↑) : ℝ → ℂ) '' (TauCeti.Probability.marchenkoPastur γ.toNNReal).support := by
    rintro ⟨x, -, hx⟩; rw [← hx] at hz_im; simp at hz_im
  have hq := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero hnot
  have hγ_coe : ((γ.toNNReal : ℝ) : ℂ) = (γ : ℂ) := by rw [Real.coe_toNNReal γ hγ]
  rw [mpStieltjesScaled_def, mpStieltjes_def]
  set m := resolventTransform (TauCeti.Probability.marchenkoPastur γ.toNNReal) z
  change ((σ ^ 2 * γ : ℝ) : ℂ) * w * (((σ ^ 2 : ℝ) : ℂ)⁻¹ * m) ^ 2 +
    (w + ((σ ^ 2 * (γ - 1) : ℝ) : ℂ)) * (((σ ^ 2 : ℝ) : ℂ)⁻¹ * m) + 1 = 0
  rw [hγ_coe] at hq
  have hzw : w = ((σ ^ 2 : ℝ) : ℂ) * z := by dsimp only [z]; field_simp [hσ2C]
  have h1 : ((σ ^ 2 * γ : ℝ) : ℂ) * w * (((σ ^ 2 : ℝ) : ℂ)⁻¹ * m) ^ 2 = (γ : ℂ) * z * (m * m) := by
    rw [hzw, Complex.ofReal_mul]; field_simp [hσ2C]
  have h2 : (w + ((σ ^ 2 * (γ - 1) : ℝ) : ℂ)) * (((σ ^ 2 : ℝ) : ℂ)⁻¹ * m) =
      (z + (γ : ℂ) - 1) * m := by
    rw [hzw, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hσ2C]; ring
  rw [h1, h2]; exact hq

/-- Size-biased semicircle identity for `mpStieltjesScaled`:
`1 + w * mpStieltjesScaled σ γ w = resolventTransform (semicircleReal (1 + γ) γ) (w / σ²)`. -/
theorem one_add_mul_mpStieltjesScaled_eq_semicircle {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ)
    {w : ℂ} (hw : 0 < w.im) :
    1 + w * mpStieltjesScaled σ γ w =
      resolventTransform (semicircleReal (1 + γ) γ.toNNReal) (w / ((σ ^ 2 : ℝ) : ℂ)) := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have hz_im : (w / ((σ ^ 2 : ℝ) : ℂ)).im ≠ 0 := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact (mul_pos (inv_pos.mpr hσ2) hw).ne'
  have h := TauCeti.Probability.resolventTransform_semicircleReal_one_add_eq_of_im_ne_zero
    (y := γ.toNNReal) hz_im
  rw [Real.coe_toNNReal γ hγ] at h
  rw [h, mpStieltjesScaled_def, mpStieltjes_def, div_eq_mul_inv]; ring

/-- Exact discriminant square of `mpStabilityDenom`:
`(mpStabilityDenom σ γ w)^2 = (w - σ² a_-(γ)) * (w - σ² a_+(γ))`. -/
theorem mpStabilityDenom_sq {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ} (hw : 0 < w.im) :
    mpStabilityDenom σ γ w ^ 2 =
      (w - ((σ ^ 2 * marchenkoPasturLowerEdge γ : ℝ) : ℂ)) *
        (w - ((σ ^ 2 * marchenkoPasturUpperEdge γ : ℝ) : ℂ)) := by
  have hq := mpStieltjesScaled_quad_eq hσ hγ hw
  have hprod : marchenkoPasturLowerEdge γ * marchenkoPasturUpperEdge γ = (1 - γ) ^ 2 := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    calc (1 - Real.sqrt γ) ^ 2 * (1 + Real.sqrt γ) ^ 2
        = ((1 - Real.sqrt γ) * (1 + Real.sqrt γ)) ^ 2 := by ring
      _ = (1 - γ) ^ 2 := by congr 1; linear_combination -Real.sq_sqrt hγ
  have hsum : marchenkoPasturLowerEdge γ + marchenkoPasturUpperEdge γ = 2 * (1 + γ) := by
    linarith [marchenkoPasturLowerEdge_add_marchenkoPasturUpperEdge_div_two hγ]
  have hprodC : ((marchenkoPasturLowerEdge γ : ℝ) : ℂ) *
      ((marchenkoPasturUpperEdge γ : ℝ) : ℂ) = (1 - (γ : ℂ)) ^ 2 := by exact_mod_cast hprod
  have hsumC : ((marchenkoPasturLowerEdge γ : ℝ) : ℂ) +
      ((marchenkoPasturUpperEdge γ : ℝ) : ℂ) = 2 * (1 + (γ : ℂ)) := by exact_mod_cast hsum
  rw [mpStabilityDenom_def]
  push_cast at hq ⊢
  linear_combination 4 * (σ : ℂ) ^ 2 * (γ : ℂ) * w * hq +
    w * (σ : ℂ) ^ 2 * hsumC - (σ : ℂ) ^ 4 * hprodC

/-- Exact modulus `‖mpStabilityDenom σ γ w‖ = √(‖w - σ² a_-(γ)‖ * ‖w - σ² a_+(γ)‖)`. -/
theorem norm_mpStabilityDenom {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ} (hw : 0 < w.im) :
    ‖mpStabilityDenom σ γ w‖ =
      Real.sqrt (‖w - ((σ ^ 2 * marchenkoPasturLowerEdge γ : ℝ) : ℂ)‖ *
        ‖w - ((σ ^ 2 * marchenkoPasturUpperEdge γ : ℝ) : ℂ)‖) := by
  have hsq : ‖mpStabilityDenom σ γ w‖ ^ 2 =
      ‖w - ((σ ^ 2 * marchenkoPasturLowerEdge γ : ℝ) : ℂ)‖ *
        ‖w - ((σ ^ 2 * marchenkoPasturUpperEdge γ : ℝ) : ℂ)‖ := by
    rw [← norm_pow, mpStabilityDenom_sq hσ hγ hw, norm_mul]
  exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr hsq.symm).symm

/-- Exact factorization of the scaled Marchenko--Pastur quadratic residual around `m_{σ,γ}(w)`. -/
theorem mp_scaled_residual_factor {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ} (hw : 0 < w.im)
    (m : ℂ) :
    w * (((σ ^ 2 * γ : ℝ) : ℂ) * w * m ^ 2 + (w + ((σ ^ 2 * (γ - 1) : ℝ) : ℂ)) * m + 1) =
      (w * (m - mpStieltjesScaled σ γ w)) *
        (mpStabilityDenom σ γ w +
          ((σ ^ 2 * γ : ℝ) : ℂ) * (w * (m - mpStieltjesScaled σ γ w))) := by
  have hq := mpStieltjesScaled_quad_eq hσ hγ hw
  rw [mpStabilityDenom_def]; push_cast at hq ⊢
  linear_combination w * hq

/-- Positive imaginary part of `mpStieltjesScaled σ γ w` on `ℂ₊`. -/
theorem im_mpStieltjesScaled_pos {σ γ : ℝ} (hσ : 0 < σ) {w : ℂ} (hw : 0 < w.im) :
    0 < (mpStieltjesScaled σ γ w).im := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have hz_im : 0 < (w / ((σ ^ 2 : ℝ) : ℂ)).im := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hσ2) hw
  rw [mpStieltjesScaled_def, mpStieltjes_def, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
  exact mul_pos (inv_pos.mpr hσ2)
    (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_im)

/-- Positive imaginary part of `1 + w * mpStieltjesScaled σ γ w` on `ℂ₊`. -/
theorem im_one_add_mul_mpStieltjesScaled_pos {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ}
    (hw : 0 < w.im) : 0 < (1 + w * mpStieltjesScaled σ γ w).im := by
  rw [one_add_mul_mpStieltjesScaled_eq_semicircle hσ hγ hw]
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have hz_im : 0 < (w / ((σ ^ 2 : ℝ) : ℂ)).im := by
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hσ2) hw
  exact im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_im

/-- Universal upper bound `‖1 + w * mpStieltjesScaled σ γ w‖ ≤ γ⁻¹/²` on `ℂ₊` for `0 < γ`. -/
theorem norm_one_add_mul_mpStieltjesScaled_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {w : ℂ}
    (hw : 0 < w.im) : ‖1 + w * mpStieltjesScaled σ γ w‖ ≤ (Real.sqrt γ)⁻¹ := by
  set s := 1 + w * mpStieltjesScaled σ γ w
  have hs_eq := one_add_mul_mpStieltjesScaled_eq_semicircle hσ hγ.le hw
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  set z := w / ((σ ^ 2 : ℝ) : ℂ)
  have hz_im : 0 < z.im := by
    dsimp only [z]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr hσ2) hw
  have hs_im : 0 < s.im := im_one_add_mul_mpStieltjesScaled_pos hσ hγ.le hw
  have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs_im
  have hq := semicircleResidual_at_resolventTransform (a := 1 + γ) (v := γ.toNNReal) hz_im
  rw [semicircleResidual_def, ← hs_eq, Real.coe_toNNReal γ hγ.le] at hq
  have hinv : -s⁻¹ = (z - ((1 + γ : ℝ) : ℂ)) + (γ : ℂ) * s := by
    apply mul_left_cancel₀ hs_ne
    rw [mul_neg, mul_inv_cancel₀ hs_ne]
    push_cast at hq ⊢; linear_combination -hq
  have him : s.im / ‖s‖ ^ 2 = z.im + γ * s.im := by
    have h := congrArg Complex.im hinv
    rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq,
      Complex.add_im (z - ((1 + γ : ℝ) : ℂ)), Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.im_ofReal_mul, neg_div, neg_neg] at h
    exact h
  have hsq : γ * ‖s‖ ^ 2 ≤ 1 := by
    have hgt : γ * s.im ≤ s.im / ‖s‖ ^ 2 := by linarith
    have hnorm_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
    rw [le_div_iff₀ hnorm_pos] at hgt
    nlinarith
  have hle : ‖s‖ ^ 2 ≤ ((Real.sqrt γ)⁻¹) ^ 2 := by
    rw [inv_pow, Real.sq_sqrt hγ.le, le_inv_comm₀ (sq_pos_of_pos (norm_pos_iff.mpr hs_ne)) hγ]
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs_ne))).mpr (by linarith) |>.trans_eq
      (one_div _)
  exact le_of_sq_le_sq hle (by positivity)

/-- Upper bound `‖mpStieltjesScaled σ γ w‖ ≤ (1 + √γ⁻¹) / ‖w‖` for `0 < σ, γ, w.im`. -/
theorem norm_mpStieltjesScaled_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im) :
    ‖mpStieltjesScaled σ γ w‖ ≤ (1 + (Real.sqrt γ)⁻¹) / ‖w‖ := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have h1 : ‖w * mpStieltjesScaled σ γ w‖ ≤ 1 + (Real.sqrt γ)⁻¹ := by
    have h := norm_sub_le (1 + w * mpStieltjesScaled σ γ w) 1
    rw [add_sub_cancel_left, norm_one] at h
    linarith [norm_one_add_mul_mpStieltjesScaled_le hσ hγ hw]
  rw [norm_mul] at h1
  exact (le_div_iff₀ (norm_pos_iff.mpr hw0)).mpr (by linarith)

/-- Exact inverse formula `-(mpStieltjesScaled σ γ w)⁻¹ = w - σ² + σ² γ (1 + w m)`. -/
theorem neg_inv_mpStieltjesScaled_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ}
    (hw : 0 < w.im) :
    -(mpStieltjesScaled σ γ w)⁻¹ =
      w - ((σ ^ 2 : ℝ) : ℂ) + ((σ ^ 2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ γ w) := by
  have hm_ne : mpStieltjesScaled σ γ w ≠ 0 := fun h0 ↦ by
    have := im_mpStieltjesScaled_pos hσ hw (γ := γ); simp [h0] at this
  have hq := mpStieltjesScaled_quad_eq hσ hγ hw
  apply mul_left_cancel₀ hm_ne
  rw [mul_neg, mul_inv_cancel₀ hm_ne]; push_cast at hq ⊢; linear_combination -hq

/-- Upper bound `‖(mpStieltjesScaled σ γ w)⁻¹‖ ≤ ‖w‖ + σ² * (1 + √γ)`. -/
theorem norm_inv_mpStieltjesScaled_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im) :
    ‖(mpStieltjesScaled σ γ w)⁻¹‖ ≤ ‖w‖ + σ ^ 2 * (1 + Real.sqrt γ) := by
  rw [← norm_neg, neg_inv_mpStieltjesScaled_eq hσ hγ.le hw]
  have hs := norm_one_add_mul_mpStieltjesScaled_le hσ hγ hw
  have h1 : ‖((σ ^ 2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ γ w)‖ ≤
      σ ^ 2 * Real.sqrt γ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc σ ^ 2 * γ * ‖1 + w * mpStieltjesScaled σ γ w‖
        ≤ σ ^ 2 * γ * (Real.sqrt γ)⁻¹ := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = σ ^ 2 * Real.sqrt γ := by rw [mul_assoc, mul_inv_sqrt_self hγ]
  have h2 : ‖w - ((σ ^ 2 : ℝ) : ℂ)‖ ≤ ‖w‖ + σ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg σ)]
  linarith [norm_add_le (w - ((σ ^ 2 : ℝ) : ℂ))
    (((σ ^ 2 * γ : ℝ) : ℂ) * (1 + w * mpStieltjesScaled σ γ w))]

/-- Exact identity `w * mpCompanionScaled σ γ w = γ * (1 + w * mpStieltjesScaled σ γ w) - 1`. -/
theorem mul_mpCompanionScaled_eq {σ γ : ℝ} {w : ℂ} (hw : w ≠ 0) :
    w * mpCompanionScaled σ γ w = (γ : ℂ) * (1 + w * mpStieltjesScaled σ γ w) - 1 := by
  rw [mpCompanionScaled_def]; field_simp [hw]; ring

/-- Exact inverse formula `-(w * mpCompanionScaled σ γ w)⁻¹ = 1 + σ² γ m_{σ,γ}(w)`. -/
theorem neg_inv_mul_mpCompanionScaled_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ}
    (hw : 0 < w.im) :
    -(w * mpCompanionScaled σ γ w)⁻¹ = 1 + ((σ ^ 2 * γ : ℝ) : ℂ) * mpStieltjesScaled σ γ w := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hq := mpStieltjesScaled_quad_eq hσ hγ hw
  have hprod : (w * mpCompanionScaled σ γ w) *
      (1 + ((σ ^ 2 * γ : ℝ) : ℂ) * mpStieltjesScaled σ γ w) = -1 := by
    rw [mul_mpCompanionScaled_eq hw0]; push_cast at hq ⊢; linear_combination (γ : ℂ) * hq
  have hne : w * mpCompanionScaled σ γ w ≠ 0 := fun h0 ↦ by simp [h0] at hprod
  apply mul_left_cancel₀ hne
  rw [mul_neg, mul_inv_cancel₀ hne, hprod]

/-- Upper bound `‖w * mpCompanionScaled σ γ w‖ ≤ 1 + √γ`. -/
theorem norm_mul_mpCompanionScaled_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im) :
    ‖w * mpCompanionScaled σ γ w‖ ≤ 1 + Real.sqrt γ := by
  have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  rw [mul_mpCompanionScaled_eq hw0]
  have hs := norm_one_add_mul_mpStieltjesScaled_le hσ hγ hw
  have h1 : ‖(γ : ℂ) * (1 + w * mpStieltjesScaled σ γ w)‖ ≤ Real.sqrt γ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hγ.le]
    calc γ * ‖1 + w * mpStieltjesScaled σ γ w‖
        ≤ γ * (Real.sqrt γ)⁻¹ := mul_le_mul_of_nonneg_left hs hγ.le
      _ = Real.sqrt γ := mul_inv_sqrt_self hγ
  linarith [norm_sub_le ((γ : ℂ) * (1 + w * mpStieltjesScaled σ γ w)) 1, norm_one (α := ℂ)]

/-- Upper bound `‖(w * mpCompanionScaled σ γ w)⁻¹‖ ≤ 1 + σ² * (γ + √γ) / ‖w‖`. -/
theorem norm_inv_mul_mpCompanionScaled_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {w : ℂ}
    (hw : 0 < w.im) :
    ‖(w * mpCompanionScaled σ γ w)⁻¹‖ ≤ 1 + σ ^ 2 * (γ + Real.sqrt γ) / ‖w‖ := by
  rw [← norm_neg, neg_inv_mul_mpCompanionScaled_eq hσ hγ.le hw]
  have hm := norm_mpStieltjesScaled_le hσ hγ hw
  have h1 : ‖((σ ^ 2 * γ : ℝ) : ℂ) * mpStieltjesScaled σ γ w‖ ≤
      σ ^ 2 * (γ + Real.sqrt γ) / ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc σ ^ 2 * γ * ‖mpStieltjesScaled σ γ w‖
        ≤ σ ^ 2 * γ * ((1 + (Real.sqrt γ)⁻¹) / ‖w‖) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = σ ^ 2 * (γ + γ * (Real.sqrt γ)⁻¹) / ‖w‖ := by ring
      _ = σ ^ 2 * (γ + Real.sqrt γ) / ‖w‖ := by rw [mul_inv_sqrt_self hγ]
  linarith [norm_add_le (1 : ℂ) (((σ ^ 2 * γ : ℝ) : ℂ) * mpStieltjesScaled σ γ w),
    norm_one (α := ℂ)]

/-- Exact imaginary-part comparison:
`Im m_{σ,γ}(w) = ‖m_{σ,γ}(w)‖^2 * (w.im + σ² γ Im (1 + w m_{σ,γ}(w)))`. -/
theorem im_mpStieltjesScaled_eq {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ} (hw : 0 < w.im) :
    (mpStieltjesScaled σ γ w).im =
      ‖mpStieltjesScaled σ γ w‖ ^ 2 *
        (w.im + σ ^ 2 * γ * (1 + w * mpStieltjesScaled σ γ w).im) := by
  have hm_ne : mpStieltjesScaled σ γ w ≠ 0 := fun h0 ↦ by
    have := im_mpStieltjesScaled_pos hσ hw (γ := γ); simp [h0] at this
  have h := congrArg Complex.im (neg_inv_mpStieltjesScaled_eq hσ hγ hw)
  rw [Complex.neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, Complex.add_im, Complex.sub_im,
    Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul] at h
  have hnorm_pos : 0 < ‖mpStieltjesScaled σ γ w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm_ne)
  rw [show -(-(mpStieltjesScaled σ γ w).im / ‖mpStieltjesScaled σ γ w‖ ^ 2) =
      (mpStieltjesScaled σ γ w).im / ‖mpStieltjesScaled σ γ w‖ ^ 2 by ring,
    div_eq_iff hnorm_pos.ne'] at h
  linarith

/-- Lower bound `Im m_{σ,γ}(w) ≥ w.im / (‖w‖ + σ² (1 + √γ))²` on `ℂ₊`. -/
theorem im_mpStieltjesScaled_ge {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im) :
    w.im / (‖w‖ + σ ^ 2 * (1 + Real.sqrt γ)) ^ 2 ≤ (mpStieltjesScaled σ γ w).im := by
  have hm_pos : 0 < ‖mpStieltjesScaled σ γ w‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := im_mpStieltjesScaled_pos hσ hw (γ := γ); simp [h0] at this
  have hdenom_pos : 0 < ‖w‖ + σ ^ 2 * (1 + Real.sqrt γ) := by positivity
  have hinv := norm_inv_mpStieltjesScaled_le hσ hγ hw
  rw [norm_inv] at hinv
  have hge : (‖w‖ + σ ^ 2 * (1 + Real.sqrt γ))⁻¹ ≤ ‖mpStieltjesScaled σ γ w‖ :=
    (inv_le_comm₀ hdenom_pos hm_pos).mpr hinv
  rw [im_mpStieltjesScaled_eq hσ hγ.le hw]
  have hs_pos := im_one_add_mul_mpStieltjesScaled_pos hσ hγ.le hw
  have hσγ : 0 ≤ σ ^ 2 * γ := by positivity
  calc w.im / (‖w‖ + σ ^ 2 * (1 + Real.sqrt γ)) ^ 2
      = ((‖w‖ + σ ^ 2 * (1 + Real.sqrt γ))⁻¹) ^ 2 * w.im := by rw [inv_pow, div_eq_inv_mul]
    _ ≤ ‖mpStieltjesScaled σ γ w‖ ^ 2 * w.im :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hge 2) hw.le
    _ ≤ ‖mpStieltjesScaled σ γ w‖ ^ 2 *
          (w.im + σ ^ 2 * γ * (1 + w * mpStieltjesScaled σ γ w).im) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

/-- Upper bound `Im m_{σ,γ}(w) ≤ ‖m_{σ,γ}(w)‖² * ‖mpStabilityDenom σ γ w‖` on `ℂ₊`. -/
theorem im_mpStieltjesScaled_le_mul_norm_denom {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ}
    (hw : 0 < w.im) :
    (mpStieltjesScaled σ γ w).im ≤ ‖mpStieltjesScaled σ γ w‖ ^ 2 * ‖mpStabilityDenom σ γ w‖ := by
  rw [im_mpStieltjesScaled_eq hσ hγ hw]
  have hD_im : (mpStabilityDenom σ γ w).im =
      w.im + 2 * (σ ^ 2 * γ) * (1 + w * mpStieltjesScaled σ γ w).im := by
    rw [mpStabilityDenom_def, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      mul_assoc, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.im_ofReal_mul]
    ring
  have hs_pos := im_one_add_mul_mpStieltjesScaled_pos hσ hγ hw
  have hσγ : 0 ≤ σ ^ 2 * γ := mul_nonneg (sq_nonneg σ) hγ
  have hprod_nn : 0 ≤ (σ ^ 2 * γ) * (1 + w * mpStieltjesScaled σ γ w).im :=
    mul_nonneg hσγ hs_pos.le
  have hle : w.im + σ ^ 2 * γ * (1 + w * mpStieltjesScaled σ γ w).im ≤
      ‖mpStabilityDenom σ γ w‖ := by
    have := Complex.im_le_norm (mpStabilityDenom σ γ w); linarith
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- Upper bound on `σ² γ Im (1 + w m_{σ,γ}(w))` via `Im m_{σ,γ}(w)`. -/
theorem im_one_add_mul_mpStieltjesScaled_le {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) {w : ℂ}
    (hw : 0 < w.im) :
    σ ^ 2 * γ * (1 + w * mpStieltjesScaled σ γ w).im ≤
      ‖(mpStieltjesScaled σ γ w)⁻¹‖ ^ 2 * (mpStieltjesScaled σ γ w).im := by
  have hm_ne : mpStieltjesScaled σ γ w ≠ 0 := fun h0 ↦ by
    have := im_mpStieltjesScaled_pos hσ hw (γ := γ); simp [h0] at this
  have h := im_mpStieltjesScaled_eq hσ hγ hw
  rw [norm_inv, inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hm_ne))]
  nlinarith [sq_nonneg ‖mpStieltjesScaled σ γ w‖]

/-- Sharp outside-edge bound for `σ = 1`: for `0 < γ`, `a_+(γ) ≤ w.re`, and `0 < w.im`,
`(mpStieltjes γ w).im ≤ ((1 + √γ⁻¹) / ‖w‖)² * (2 w.re / √√γ + 2 √(w.re + w.im)) *
  (w.im / √((w.re - a_+(γ)) + w.im))`. -/
theorem im_mpStieltjes_le_outside_edge {γ : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im)
    (hE : marchenkoPasturUpperEdge γ ≤ w.re) :
    (mpStieltjes γ w).im ≤
      ((1 + (Real.sqrt γ)⁻¹) / ‖w‖) ^ 2 *
        (2 * w.re / Real.sqrt (Real.sqrt γ) + 2 * Real.sqrt (w.re + w.im)) *
        (w.im / Real.sqrt ((w.re - marchenkoPasturUpperEdge γ) + w.im)) := by
  set aL := marchenkoPasturLowerEdge γ
  set aU := marchenkoPasturUpperEdge γ
  set κ := w.re - aU
  have hκ : 0 ≤ κ := sub_nonneg.mpr hE
  have haU_pos : 0 < aU := marchenkoPasturUpperEdge_pos γ
  have hwre_pos : 0 < w.re := haU_pos.trans_le hE
  have hgap : aU - aL = 4 * Real.sqrt γ := by
    rw [show aU = marchenkoPasturUpperEdge γ from rfl,
      show aL = marchenkoPasturLowerEdge γ from rfl,
      marchenkoPasturUpperEdge_def, marchenkoPasturLowerEdge_def]; ring
  have hE_sub_aL : 4 * Real.sqrt γ ≤ w.re - aL := by linarith
  have hmain : w.im + γ * (1 + w * mpStieltjes γ w).im ≤
      (2 * w.re / Real.sqrt (Real.sqrt γ) + 2 * Real.sqrt (w.re + w.im)) *
        (w.im / Real.sqrt (κ + w.im)) := by
    by_cases hη_small : w.im ≤ 2 * Real.sqrt γ
    · set D := mpStabilityDenom 1 γ w
      have hD_im_eq : D.im = w.im + 2 * γ * (1 + w * mpStieltjes γ w).im := by
        dsimp only [D]; rw [mpStabilityDenom_def, mpStieltjesScaled_one]
        simp only [one_pow, one_mul, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
          mul_assoc, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
          Complex.ofReal_re]; ring
      have hs_pos : 0 < (1 + w * mpStieltjes γ w).im := by
        simpa using im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγ.le hw
      have hD_im_pos : 0 < D.im := by nlinarith
      have hD2 := mpStabilityDenom_sq zero_lt_one hγ.le hw
      simp only [one_pow, one_mul] at hD2
      have hD2_im : (D ^ 2).im = w.im * (2 * w.re - aL - aU) := by
        rw [hD2, Complex.mul_im]; simp [aL, aU]; ring
      have h2re : 2 * D.re * D.im = w.im * (2 * w.re - aL - aU) := by
        rw [← hD2_im, sq, Complex.mul_im]; ring
      have hD_re_pos : 0 < D.re := by nlinarith [mul_pos hw (by linarith : 0 < 2 * w.re - aL - aU)]
      have hD2_re : (D ^ 2).re = (w.re - aL) * κ - w.im ^ 2 := by
        rw [hD2, Complex.mul_re]; simp [aL, aU, κ]; ring
      have hre_lb : ‖D‖ / 2 ≤ D.re := by
        have hnorm2 : ‖D ^ 2‖ = ‖w - (aL : ℂ)‖ * ‖w - (aU : ℂ)‖ := by rw [hD2, norm_mul]
        have hη2 : w.im ^ 2 ≤ (1 / 2) * ‖D ^ 2‖ := by
          rw [hnorm2]
          have h1 : 2 * w.im ≤ ‖w - (aL : ℂ)‖ := by
            have := Complex.re_le_norm (w - (aL : ℂ))
            simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith
          have h2 : w.im ≤ ‖w - (aU : ℂ)‖ := by
            have := Complex.im_le_norm (w - (aU : ℂ))
            simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using this
          nlinarith [mul_le_mul h1 h2 hw.le (by positivity)]
        have hre_sq : 2 * D.re ^ 2 = ‖D ^ 2‖ + (D ^ 2).re := by
          rw [norm_pow, sq (D : ℂ), Complex.mul_re, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply]; ring
        have hge : ‖D‖ ^ 2 / 4 ≤ D.re ^ 2 := by
          have : 0 ≤ (w.re - aL) * κ := mul_nonneg (by linarith) hκ
          rw [norm_pow] at hre_sq hη2; linarith
        exact le_of_sq_le_sq (by rw [div_pow]; norm_num; exact hge) hD_re_pos.le
      have hD_lb : Real.sqrt (Real.sqrt γ) * Real.sqrt (κ + w.im) ≤ ‖D‖ := by
        dsimp only [D]; rw [norm_mpStabilityDenom zero_lt_one hγ.le hw]
        simp only [one_pow, one_mul]
        have h1 : 4 * Real.sqrt γ ≤ ‖w - (aL : ℂ)‖ := by
          have := Complex.re_le_norm (w - (aL : ℂ))
          simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith
        have h2 : (κ + w.im) / 2 ≤ ‖w - (aU : ℂ)‖ := by
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
          nlinarith [sq_nonneg (κ - w.im)]
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg γ), Real.sq_sqrt (by linarith)]
        nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
      have hD_pos : 0 < ‖D‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hD_im_pos
      have hDim_le : D.im ≤ w.im * (2 * w.re) / ‖D‖ := by
        rw [le_div_iff₀ hD_pos]
        have hnn : 0 ≤ aL + aU := add_nonneg (marchenkoPasturLowerEdge_nonneg γ) haU_pos.le
        nlinarith [mul_le_mul_of_nonneg_right hre_lb hD_im_pos.le]
      have hDim_le2 : D.im ≤ (2 * w.re / Real.sqrt (Real.sqrt γ)) *
          (w.im / Real.sqrt (κ + w.im)) := by
        calc D.im ≤ w.im * (2 * w.re) / ‖D‖ := hDim_le
          _ ≤ w.im * (2 * w.re) / (Real.sqrt (Real.sqrt γ) * Real.sqrt (κ + w.im)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hD_lb
          _ = (2 * w.re / Real.sqrt (Real.sqrt γ)) * (w.im / Real.sqrt (κ + w.im)) := by ring
      have hnn2 : 0 ≤ 2 * Real.sqrt (w.re + w.im) * (w.im / Real.sqrt (κ + w.im)) := by positivity
      have hγ_pos : 0 ≤ γ * (1 + w * mpStieltjes γ w).im := mul_nonneg hγ.le hs_pos.le
      rw [add_mul]; linarith
    · push Not at hη_small
      have hs := (Complex.im_le_norm _).trans
        (norm_one_add_mul_mpStieltjesScaled_le zero_lt_one hγ hw)
      rw [mpStieltjesScaled_one] at hs
      have hγs : γ * (1 + w * mpStieltjes γ w).im ≤ w.im / 2 := by
        have h1 : γ * (1 + w * mpStieltjes γ w).im ≤ Real.sqrt γ := by
          calc γ * (1 + w * mpStieltjes γ w).im
              ≤ γ * (Real.sqrt γ)⁻¹ := mul_le_mul_of_nonneg_left hs hγ.le
            _ = Real.sqrt γ := mul_inv_sqrt_self hγ
        linarith
      have hsqrt_le : Real.sqrt (κ + w.im) ≤ Real.sqrt (w.re + w.im) :=
        Real.sqrt_le_sqrt (by dsimp only [κ]; linarith)
      have hη_bound : w.im ≤ Real.sqrt (w.re + w.im) * (w.im / Real.sqrt (κ + w.im)) := by
        rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)), mul_comm w.im]
        exact mul_le_mul_of_nonneg_right hsqrt_le hw.le
      have hnn1 : 0 ≤ (2 * w.re / Real.sqrt (Real.sqrt γ)) * (w.im / Real.sqrt (κ + w.im)) := by
        positivity
      rw [add_mul]; linarith
  have hm_sq : ‖mpStieltjes γ w‖ ^ 2 ≤ ((1 + (Real.sqrt γ)⁻¹) / ‖w‖) ^ 2 := by
    have hm := norm_mpStieltjesScaled_le zero_lt_one hγ hw
    rw [mpStieltjesScaled_one] at hm
    exact pow_le_pow_left₀ (norm_nonneg _) hm 2
  have him_eq := im_mpStieltjesScaled_eq zero_lt_one hγ.le hw
  rw [mpStieltjesScaled_one, one_pow, one_mul] at him_eq
  rw [him_eq, mul_assoc]
  exact mul_le_mul hm_sq hmain (by
    have := im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγ.le hw
    rw [mpStieltjesScaled_one] at this; positivity) (by positivity)

/-- Small-variance denominator lower bound: if `σ² * a_+(γ) ≤ 1/4` and `w.re = 1`, then
`3 / 4 ≤ ‖mpStabilityDenom σ γ w‖`. -/
theorem norm_mpStabilityDenom_ge_small_sigma {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ)
    (hsmall : σ ^ 2 * marchenkoPasturUpperEdge γ ≤ 1 / 4) {w : ℂ} (hre : w.re = 1)
    (hw : 0 < w.im) : (3 : ℝ) / 4 ≤ ‖mpStabilityDenom σ γ w‖ := by
  rw [norm_mpStabilityDenom hσ hγ hw]
  have haL_le : marchenkoPasturLowerEdge γ ≤ marchenkoPasturUpperEdge γ := by
    rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
    nlinarith [Real.sqrt_nonneg γ]
  have h1 : (3 : ℝ) / 4 ≤ ‖w - ((σ ^ 2 * marchenkoPasturLowerEdge γ : ℝ) : ℂ)‖ := by
    have := Complex.re_le_norm (w - ((σ ^ 2 * marchenkoPasturLowerEdge γ : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, hre] at this
    nlinarith [sq_nonneg σ]
  have h2 : (3 : ℝ) / 4 ≤ ‖w - ((σ ^ 2 * marchenkoPasturUpperEdge γ : ℝ) : ℂ)‖ := by
    have := Complex.re_le_norm (w - ((σ ^ 2 * marchenkoPasturUpperEdge γ : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, hre] at this; linarith
  exact Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)])

/-- Small-variance imaginary-part bound: if `σ² * a_+(γ) ≤ 1/4`, `w.re = 1`, and `0 < w.im`,
then `(mpStieltjesScaled σ γ w).im ≤ 2 * (1 + √γ⁻¹)² * w.im`. -/
theorem im_mpStieltjesScaled_le_small_sigma {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (hsmall : σ ^ 2 * marchenkoPasturUpperEdge γ ≤ 1 / 4) {w : ℂ} (hre : w.re = 1)
    (hw : 0 < w.im) :
    (mpStieltjesScaled σ γ w).im ≤ 2 * (1 + (Real.sqrt γ)⁻¹) ^ 2 * w.im := by
  have hw_ge : 1 ≤ ‖w‖ := by have := Complex.re_le_norm w; linarith
  have hm_le : ‖mpStieltjesScaled σ γ w‖ ≤ 1 + (Real.sqrt γ)⁻¹ := by
    refine (norm_mpStieltjesScaled_le hσ hγ hw).trans ?_
    exact div_le_self (by positivity) hw_ge
  by_cases hη : w.im ≤ 1 / 2
  · set D := mpStabilityDenom σ γ w
    have hD_im_eq : D.im = w.im + 2 * (σ ^ 2 * γ) * (1 + w * mpStieltjesScaled σ γ w).im := by
      dsimp only [D]; rw [mpStabilityDenom_def]
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, mul_assoc,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
        Complex.ofReal_re]; ring
    have hs_pos := im_one_add_mul_mpStieltjesScaled_pos hσ hγ.le hw
    have hD_im_pos : 0 < D.im := by nlinarith [mul_nonneg (sq_nonneg σ) hγ.le]
    have hD2 := mpStabilityDenom_sq hσ hγ.le hw
    have haL_le : σ ^ 2 * marchenkoPasturLowerEdge γ ≤ 1 / 4 := by
      have : marchenkoPasturLowerEdge γ ≤ marchenkoPasturUpperEdge γ := by
        rw [marchenkoPasturLowerEdge_def, marchenkoPasturUpperEdge_def]
        nlinarith [Real.sqrt_nonneg γ]
      nlinarith [sq_nonneg σ]
    have hD2_re : (5 : ℝ) / 16 ≤ (D ^ 2).re := by
      rw [hD2, Complex.mul_re]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        hre]
      nlinarith
    have hD2_im : (D ^ 2).im = w.im * (2 - σ ^ 2 * marchenkoPasturLowerEdge γ -
        σ ^ 2 * marchenkoPasturUpperEdge γ) := by
      rw [hD2, Complex.mul_im]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        hre]
      ring
    have h2re : 2 * D.re * D.im = (D ^ 2).im := by rw [sq, Complex.mul_im]; ring
    have hD_re_pos : 0 < D.re := by
      have hpos : 0 < 2 - σ ^ 2 * marchenkoPasturLowerEdge γ - σ ^ 2 * marchenkoPasturUpperEdge γ :=
        by linarith
      nlinarith [mul_pos hw hpos]
    have hD_re_ge : (1 : ℝ) / 2 ≤ D.re := by
      have hre_sq : (D ^ 2).re = D.re ^ 2 - D.im ^ 2 := by rw [sq, Complex.mul_re]; ring
      exact le_of_sq_le_sq (by nlinarith [sq_nonneg D.im]) hD_re_pos.le
    have hDim_le : D.im ≤ 2 * w.im := by
      have ha_nn : 0 ≤ σ ^ 2 * marchenkoPasturLowerEdge γ + σ ^ 2 * marchenkoPasturUpperEdge γ :=
        add_nonneg (mul_nonneg (sq_nonneg σ) (marchenkoPasturLowerEdge_nonneg γ))
          (mul_nonneg (sq_nonneg σ) (marchenkoPasturUpperEdge_pos γ).le)
      nlinarith
    rw [im_mpStieltjesScaled_eq hσ hγ.le hw]
    have hinner : w.im + σ ^ 2 * γ * (1 + w * mpStieltjesScaled σ γ w).im ≤ 2 * w.im := by
      nlinarith [mul_nonneg (sq_nonneg σ) hγ.le]
    calc ‖mpStieltjesScaled σ γ w‖ ^ 2 *
          (w.im + σ ^ 2 * γ * (1 + w * mpStieltjesScaled σ γ w).im)
        ≤ (1 + (Real.sqrt γ)⁻¹) ^ 2 * (2 * w.im) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hm_le 2) hinner
            (by nlinarith [mul_nonneg (sq_nonneg σ) hγ.le]) (by positivity)
      _ = 2 * (1 + (Real.sqrt γ)⁻¹) ^ 2 * w.im := by ring
  · push Not at hη
    have h1 : (mpStieltjesScaled σ γ w).im ≤ 1 + (Real.sqrt γ)⁻¹ :=
      (Complex.im_le_norm _).trans hm_le
    have hge1 : 1 ≤ 1 + (Real.sqrt γ)⁻¹ := by linarith [inv_nonneg.mpr (Real.sqrt_nonneg γ)]
    nlinarith [mul_le_mul_of_nonneg_left hge1 (by positivity : 0 ≤ 1 + (Real.sqrt γ)⁻¹)]

/-- Bulk imaginary-part lower bound: for `0 < γ`, `a_-(γ) < w.re < a_+(γ)`, and
`0 < w.im ≤ √((w.re - a_-(γ)) * (a_+(γ) - w.re)) / 2`, we have
`Im m_{MP_γ}(w) ≥ √((w.re - a_-(γ)) * (a_+(γ) - w.re)) / (4 * (‖w‖ + 1 + √γ)²)`. -/
theorem im_mpStieltjes_ge_bulk {γ : ℝ} (hγ : 0 < γ) {w : ℂ} (hw : 0 < w.im)
    (hL : marchenkoPasturLowerEdge γ < w.re) (hU : w.re < marchenkoPasturUpperEdge γ)
    (hη : w.im ≤ Real.sqrt ((w.re - marchenkoPasturLowerEdge γ) *
      (marchenkoPasturUpperEdge γ - w.re)) / 2) :
    Real.sqrt ((w.re - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - w.re)) /
      (4 * (‖w‖ + (1 + Real.sqrt γ)) ^ 2) ≤ (mpStieltjes γ w).im := by
  set S := Real.sqrt ((w.re - marchenkoPasturLowerEdge γ) * (marchenkoPasturUpperEdge γ - w.re))
  set D := mpStabilityDenom 1 γ w
  have hD_im_eq : D.im = w.im + 2 * γ * (1 + w * mpStieltjes γ w).im := by
    dsimp only [D]; rw [mpStabilityDenom_def, mpStieltjesScaled_one]
    simp only [one_pow, one_mul, Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero,
      mul_assoc, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero,
      Complex.ofReal_re]; ring
  have hs_pos : 0 < (1 + w * mpStieltjes γ w).im := by
    simpa using im_one_add_mul_mpStieltjesScaled_pos zero_lt_one hγ.le hw
  have hD_im_pos : 0 < D.im := by nlinarith
  have hD2 := mpStabilityDenom_sq zero_lt_one hγ.le hw
  simp only [one_pow, one_mul] at hD2
  have hD2_re : (D ^ 2).re = (w.re - marchenkoPasturLowerEdge γ) *
      (w.re - marchenkoPasturUpperEdge γ) - w.im ^ 2 := by
    rw [hD2, Complex.mul_re]; simp; ring
  have hDim_sq : S ^ 2 ≤ D.im ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg (sub_pos.mpr hL).le (sub_pos.mpr hU).le)]
    have hre_sq : (D ^ 2).re = D.re ^ 2 - D.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    nlinarith [sq_nonneg D.re, sq_nonneg w.im]
  have hDim_ge : S ≤ D.im := le_of_sq_le_sq hDim_sq hD_im_pos.le
  have hinner : S / 4 ≤ w.im + γ * (1 + w * mpStieltjes γ w).im := by linarith
  have hm_pos : 0 < ‖mpStieltjes γ w‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := im_mpStieltjesScaled_pos zero_lt_one hw (γ := γ); simp [h0] at this
  have hinv := norm_inv_mpStieltjesScaled_le zero_lt_one hγ hw
  rw [mpStieltjesScaled_one, one_pow, one_mul, norm_inv] at hinv
  have hdenom_pos : 0 < ‖w‖ + (1 + Real.sqrt γ) := by positivity
  have hm_ge : (‖w‖ + (1 + Real.sqrt γ))⁻¹ ≤ ‖mpStieltjes γ w‖ :=
    (inv_le_comm₀ hdenom_pos hm_pos).mpr hinv
  have him_eq := im_mpStieltjesScaled_eq zero_lt_one hγ.le hw
  rw [mpStieltjesScaled_one, one_pow, one_mul] at him_eq
  rw [him_eq]
  calc S / (4 * (‖w‖ + (1 + Real.sqrt γ)) ^ 2)
      = ((‖w‖ + (1 + Real.sqrt γ))⁻¹) ^ 2 * (S / 4) := by rw [inv_pow]; field_simp [hdenom_pos.ne']
    _ ≤ ‖mpStieltjes γ w‖ ^ 2 * (w.im + γ * (1 + w * mpStieltjes γ w).im) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hm_ge 2) hinner (by positivity) (sq_nonneg _)

/-! ### Monotonicity, Lipschitz continuity, and universal quadratic stability dichotomy -/

/-- For fixed real part `E`, `η ↦ Im m_{σ,γ}(E + i η) / η` is antitone on `(0, ∞)`. -/
theorem im_mpStieltjesScaled_div_im_antitone {σ γ : ℝ} (hσ : 0 < σ) (E : ℝ) {η₁ η₂ : ℝ}
    (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    (mpStieltjesScaled σ γ (E + η₂ * I)).im / η₂ ≤
      (mpStieltjesScaled σ γ (E + η₁ * I)).im / η₁ := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  set μ := TauCeti.Probability.marchenkoPastur γ.toNNReal
  have him_eq (η : ℝ) (hη : 0 < η) :
      (mpStieltjesScaled σ γ (E + η * I)).im / η =
        (σ ^ 2)⁻¹ ^ 2 * ∫ x, ((x - E / σ ^ 2) ^ 2 + (η / σ ^ 2) ^ 2)⁻¹ ∂μ := by
    set z : ℂ := ((E : ℂ) + (η : ℂ) * I) / ((σ ^ 2 : ℝ) : ℂ)
    have hz_re : z.re = E / σ ^ 2 := by
      dsimp only [z]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
      simp [div_eq_inv_mul]
    have hz_im : z.im = η / σ ^ 2 := by
      dsimp only [z]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
      simp [div_eq_inv_mul]
    have hz_pos : 0 < z.im := by rw [hz_im]; positivity
    have hint := im_resolventTransform (μ := μ) (z := z)
    rw [mpStieltjesScaled_def, mpStieltjes_def, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    change (σ ^ 2)⁻¹ * (resolventTransform μ z).im / η = _
    rw [hint, hz_re, hz_im]
    have hmul : ∫ x, η / σ ^ 2 / ((x - E / σ ^ 2) ^ 2 + (η / σ ^ 2) ^ 2) ∂μ =
        (η / σ ^ 2) * ∫ x, ((x - E / σ ^ 2) ^ 2 + (η / σ ^ 2) ^ 2)⁻¹ ∂μ := by
      simp_rw [div_eq_mul_inv]; rw [integral_const_mul]
    rw [hmul]; field_simp [hη.ne', hσ2.ne']
  rw [him_eq η₁ hη₁, him_eq η₂ hη₂]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hint_fn (η : ℝ) (hη : 0 < η) :
      Integrable (fun x : ℝ ↦ ((x - E / σ ^ 2) ^ 2 + (η / σ ^ 2) ^ 2)⁻¹) μ := by
    have hbound : ∀ x : ℝ, ‖((x - E / σ ^ 2) ^ 2 + (η / σ ^ 2) ^ 2)⁻¹‖ ≤ ((η / σ ^ 2) ^ 2)⁻¹ := by
      intro x
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by linarith [sq_nonneg (x - E / σ ^ 2)])
    exact Integrable.of_bound (by fun_prop) _ (ae_of_all _ hbound)
  refine integral_mono (hint_fn η₂ hη₂) (hint_fn η₁ hη₁) fun x ↦ ?_
  have hsq : (η₁ / σ ^ 2) ^ 2 ≤ (η₂ / σ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hle hσ2.le) 2
  exact inv_anti₀ (by positivity) (by linarith)

/-- For fixed real part `E`, `η ↦ ‖mpStabilityDenom σ γ (E + i η)‖` is monotone on `(0, ∞)`. -/
theorem norm_mpStabilityDenom_monotone_im {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 ≤ γ) (E : ℝ)
    {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    ‖mpStabilityDenom σ γ (E + η₁ * I)‖ ≤ ‖mpStabilityDenom σ γ (E + η₂ * I)‖ := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hle
  have him1 : 0 < ((E : ℂ) + (η₁ : ℂ) * I).im := by simpa using hη₁
  have him2 : 0 < ((E : ℂ) + (η₂ : ℂ) * I).im := by simpa using hη₂
  rw [norm_mpStabilityDenom hσ hγ him1, norm_mpStabilityDenom hσ hγ him2]
  have hnorm_mono (a : ℝ) : ‖((E : ℂ) + (η₁ : ℂ) * I) - (a : ℂ)‖ ≤
      ‖((E : ℂ) + (η₂ : ℂ) * I) - (a : ℂ)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
    nlinarith
  exact Real.sqrt_le_sqrt (mul_le_mul (hnorm_mono _) (hnorm_mono _) (norm_nonneg _) (norm_nonneg _))

/-- Lipschitz continuity of `mpStieltjesScaled σ γ` on `ℂ₊`:
`‖m_{σ,γ}(w₁) - m_{σ,γ}(w₂)‖ ≤ ‖w₁ - w₂‖ / (w₁.im * w₂.im)`. -/
theorem norm_mpStieltjesScaled_sub_le {σ γ : ℝ} (hσ : 0 < σ) {w₁ w₂ : ℂ} (hw₁ : 0 < w₁.im)
    (hw₂ : 0 < w₂.im) :
    ‖mpStieltjesScaled σ γ w₁ - mpStieltjesScaled σ γ w₂‖ ≤ ‖w₁ - w₂‖ / (w₁.im * w₂.im) := by
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_pos hσ
  have hσ2C : ((σ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ2.ne'
  set μ := TauCeti.Probability.marchenkoPastur γ.toNNReal
  set z₁ : ℂ := w₁ / ((σ ^ 2 : ℝ) : ℂ)
  set z₂ : ℂ := w₂ / ((σ ^ 2 : ℝ) : ℂ)
  have hz₁ : z₁.im = w₁.im / σ ^ 2 := by
    dsimp only [z₁]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    ring
  have hz₂ : z₂.im = w₂.im / σ ^ 2 := by
    dsimp only [z₂]; rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.im_ofReal_mul]
    ring
  have hz₁_pos : 0 < z₁.im := by rw [hz₁]; positivity
  have hz₂_pos : 0 < z₂.im := by rw [hz₂]; positivity
  have hbound := norm_resolventTransform_sub_le (μ := μ) hz₁_pos.ne' hz₂_pos.ne'
  rw [probReal_univ, mul_one, abs_of_pos hz₁_pos, abs_of_pos hz₂_pos] at hbound
  rw [mpStieltjesScaled_def, mpStieltjesScaled_def, mpStieltjes_def, mpStieltjes_def, ← mul_sub,
    norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ2.le]
  change (σ ^ 2)⁻¹ * ‖resolventTransform μ z₁ - resolventTransform μ z₂‖ ≤ _
  have hzd : ‖z₁ - z₂‖ = ‖w₁ - w₂‖ / σ ^ 2 := by
    dsimp only [z₁, z₂]; rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hσ2.le]
  calc (σ ^ 2)⁻¹ * ‖resolventTransform μ z₁ - resolventTransform μ z₂‖
      ≤ (σ ^ 2)⁻¹ * (‖z₁ - z₂‖ / (z₁.im * z₂.im)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ‖w₁ - w₂‖ / (w₁.im * w₂.im) := by
        rw [hzd, hz₁, hz₂]; field_simp [hσ2.ne', hw₁.ne', hw₂.ne']

/-- Universal quadratic stability (small-branch): if `x * (d - a * x) ≤ e` and `a * x ≤ d / 2`
with `d > 0`, then `x ≤ 2 * e / d`. -/
theorem quadratic_stability_small_branch {a d e x : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (hquad : x * (d - a * x) ≤ e) (hsmall : a * x ≤ d / 2) : x ≤ 2 * e / d := by
  rw [le_div_iff₀ hd]; nlinarith

/-- Universal quadratic stability (large-error / edge regime): if `0 < a`, `0 ≤ d, e`,
`x * (a * x - d) ≤ e`, and `d ^ 2 < 25 * a * e`, then `x ≤ 6 * √(e / a)`. -/
theorem quadratic_stability_large_e {a d e x : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hquad : x * (a * x - d) ≤ e) (hbig : d ^ 2 < 25 * a * e) :
    x ≤ 6 * Real.sqrt (e / a) := by
  have h1 : (a * x - d / 2) ^ 2 ≤ a * e + d ^ 2 / 4 := by nlinarith
  have h2 : (a * x - d / 2) ^ 2 ≤ (3 * Real.sqrt (a * e)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le he)]; nlinarith
  have h3 : a * x - d / 2 ≤ 3 * Real.sqrt (a * e) :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq h2 (by positivity))
  have h4 : d ≤ 5 * Real.sqrt (a * e) :=
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (mul_nonneg ha.le he)]; linarith) (by positivity)
  have hax : a * x ≤ 6 * Real.sqrt (a * e) := by linarith
  have hsq_eq : Real.sqrt (a * e) = a * Real.sqrt (e / a) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_div he, ← mul_div_assoc, mul_div_right_comm,
      div_eq_mul_inv a, mul_inv_sqrt_self ha]
  rw [hsq_eq] at hax
  nlinarith

/-- Universal quadratic stability dichotomy: if `x * (d - a * x) ≤ e` with `d > 0`, `a, e, x ≥ 0`,
and `25 * a * e ≤ d ^ 2`, then either `x ≤ 2 * e / d` (hence `a * x ≤ (2 / 25) * d`) or
`d / 2 < a * x`. -/
theorem quadratic_stability_dichotomy {a d e x : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hx : 0 ≤ x)
    (hquad : x * (d - a * x) ≤ e) (hsep : 25 * a * e ≤ d ^ 2) :
    (x ≤ 2 * e / d ∧ a * x ≤ (2 / 25) * d) ∨ d / 2 < a * x := by
  by_cases h : a * x ≤ d / 2
  · left
    have hle := quadratic_stability_small_branch hd hx hquad h
    refine ⟨hle, ?_⟩
    have hax : a * x ≤ 2 * (a * e) / d := by
      have h1 := mul_le_mul_of_nonneg_left hle ha
      calc a * x ≤ a * (2 * e / d) := h1
        _ = 2 * (a * e) / d := by ring
    have h2 : 2 * (a * e) / d ≤ (2 / 25) * d := by
      rw [div_le_iff₀ hd]; nlinarith
    exact hax.trans h2
  · exact Or.inr (lt_of_not_ge h)

end MPComplex

end ProbabilityTheory
