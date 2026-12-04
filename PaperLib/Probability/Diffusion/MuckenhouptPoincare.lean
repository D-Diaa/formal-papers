module

public import PaperLib.Probability.Diffusion.ScaleSpeed
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Invariant Densities, Muckenhoupt–Poincaré Inequality, and Asymptotic Variance for 1D Diffusions
`ProbabilityTheory.IsErgodicDiffusionCoeff`, `diffusionInvariantDensity`/`diffusionInvariantMeasure`
(with `scaleDeriv`/`speedDensity` bridges and tail bounds), `variance_le_muckenhouptPoincare` /
`variance_le_diffusionPoincareConst`, `diffusionAsympVarSq_le_two_mul_poincare`, OU
`gaussianReal 0 1`, and Brownian non-example.

## Main declarations
`IsErgodicDiffusionCoeff`, `diffusionPotentialG`, `diffusionInvariantZ`,
`diffusionInvariantDensity`, `diffusionInvariantMeasure`, `diffusionFlux`, `diffusionCdf`,
`diffusionComplCdf`, `diffusionMuckenhouptPos`, `diffusionMuckenhouptPosReal`,
`diffusionMuckenhouptNeg`, `diffusionMuckenhouptNegReal`, `diffusionPoincareConst`,
`variance_le_muckenhouptPoincare`, `variance_le_diffusionPoincareConst`,
`diffusionCenteredObs`, `diffusionTailIntegral`, `diffusionTailIntegral_eq_neg_Iic`,
`diffusionAsympVarSq`, `diffusionAsympVar`, `diffusionAsympVarSq_le_two_mul_poincare`,
`isErgodicDiffusionCoeff_ou`, `diffusionInvariantMeasure_ou_eq_gaussianReal`,
`not_isErgodicDiffusionCoeff_zero_drift`.
-/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ProbabilityTheory
namespace ProbabilityTheory
section CoefficientAssumptions
/-- Uniformly elliptic, globally Lipschitz, outer-dissipative 1D diffusion coefficients `(b, σ)`. -/
def IsErgodicDiffusionCoeff (b σ : ℝ → ℝ) : Prop :=
  (∃ L_b L_σ : ℝ≥0, LipschitzWith L_b b ∧ LipschitzWith L_σ σ) ∧
    (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x, m ≤ |σ x| ∧ |σ x| ≤ M) ∧
    (∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ x : ℝ, A ≤ |x| → b x / σ x ^ 2 * Real.sign x ≤ -γ)
@[grind =] lemma isErgodicDiffusionCoeff_iff (b σ : ℝ → ℝ) :
    IsErgodicDiffusionCoeff b σ ↔
      (∃ L_b L_σ : ℝ≥0, LipschitzWith L_b b ∧ LipschitzWith L_σ σ) ∧
        (∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x, m ≤ |σ x| ∧ |σ x| ≤ M) ∧
        (∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ x, A ≤ |x| → b x / σ x ^ 2 * Real.sign x ≤ -γ) := Iff.rfl
/-- Global Lipschitz projection of `IsErgodicDiffusionCoeff`. -/
lemma IsErgodicDiffusionCoeff.lipschitz {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ L_b L_σ : ℝ≥0, LipschitzWith L_b b ∧ LipschitzWith L_σ σ := h.1
/-- Uniform ellipticity projection of `IsErgodicDiffusionCoeff`. -/
lemma IsErgodicDiffusionCoeff.vol_bounds {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ x, m ≤ |σ x| ∧ |σ x| ≤ M := h.2.1
/-- Outer dissipativity projection of `IsErgodicDiffusionCoeff`. -/
lemma IsErgodicDiffusionCoeff.drift_dissipative {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ x : ℝ, A ≤ |x| → b x / σ x ^ 2 * Real.sign x ≤ -γ := h.2.2
/-- Continuity of drift `b`. -/
lemma IsErgodicDiffusionCoeff.continuous_b {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous b := by rcases h.lipschitz with ⟨_, _, hb, _⟩; exact hb.continuous
/-- Continuity of volatility `σ`. -/
lemma IsErgodicDiffusionCoeff.continuous_σ {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous σ := by rcases h.lipschitz with ⟨_, _, _, hσ⟩; exact hσ.continuous
/-- Continuity of `x ↦ σ x ^ 2`. -/
lemma IsErgodicDiffusionCoeff.continuous_a {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous (fun x ↦ σ x ^ 2) := h.continuous_σ.pow 2
/-- Strict positivity of `σ x ^ 2`. -/
lemma IsErgodicDiffusionCoeff.a_pos {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (x : ℝ) :
    0 < σ x ^ 2 := by
  rcases h.vol_bounds with ⟨m, _, hm, _, hbd⟩
  exact sq_pos_of_ne_zero (abs_pos.mp (hm.trans_le (hbd x).1))
/-- Positive lower bound `σ_min ^ 2 ≤ σ x ^ 2`. -/
lemma IsErgodicDiffusionCoeff.σ_min_sq_le_a {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ σ_min : ℝ, 0 < σ_min ∧ ∀ x : ℝ, σ_min ^ 2 ≤ σ x ^ 2 := by
  rcases h.vol_bounds with ⟨m, _, hm, _, hbd⟩
  exact ⟨m, hm, fun x ↦ by rw [← sq_abs (σ x)]; exact pow_le_pow_left₀ hm.le (hbd x).1 2⟩
private lemma IsErgodicDiffusionCoeff.reflect {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    IsErgodicDiffusionCoeff (fun x ↦ -b (-x)) (fun x ↦ σ (-x)) := by
  rcases h with ⟨⟨L_b, L_σ, hb, hσ⟩, ⟨m, M, hm, hmM, hbd⟩, ⟨A, γ, hA, hγ, hdiss⟩⟩
  have hneg : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
  exact ⟨⟨L_b, L_σ, by simpa [Function.comp_def] using hneg.comp (hb.comp hneg),
    by simpa [Function.comp_def] using hσ.comp hneg⟩, ⟨m, M, hm, hmM, fun x ↦ hbd (-x)⟩,
    ⟨A, γ, hA, hγ, fun x hx ↦ by
      simpa [Real.sign_neg, neg_div, neg_mul_neg] using hdiss (-x) (by simpa [abs_neg] using hx)⟩⟩
end CoefficientAssumptions
section InvariantDensityAndMuckenhouptDefs
/-- Potential function $G(x) = \int_0^x \frac{2 b(y)}{a(y)}\,\mathrm{d}y$. -/
noncomputable def diffusionPotentialG (b a : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, 2 * b y / a y
lemma diffusionPotentialG_def (b a : ℝ → ℝ) :
    diffusionPotentialG b a = fun x ↦ ∫ y in (0 : ℝ)..x, 2 * b y / a y := rfl
@[grind =] lemma diffusionPotentialG_apply (b a : ℝ → ℝ) (x : ℝ) :
    diffusionPotentialG b a x = ∫ y in (0 : ℝ)..x, 2 * b y / a y := rfl
@[simp] lemma diffusionPotentialG_zero (b a : ℝ → ℝ) :
    diffusionPotentialG b a 0 = 0 := by simp [diffusionPotentialG_apply]
/-- Bridge between `scaleDeriv` at $0$ and `diffusionPotentialG`. -/
lemma scaleDeriv_zero_eq_exp_neg_diffusionPotentialG (b a : ℝ → ℝ) (x : ℝ) :
    scaleDeriv b a 0 x = Real.exp (-diffusionPotentialG b a x) := rfl
/-- Continuity of `diffusionPotentialG`. -/
lemma continuous_diffusionPotentialG {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) : Continuous (diffusionPotentialG b a) :=
  intervalIntegral.continuous_primitive (fun u v ↦
    ((continuous_const.mul hb).div ha fun x ↦ (ha_pos x).ne').intervalIntegrable u v) 0
/-- Derivative of `diffusionPotentialG`. -/
lemma hasDerivAt_diffusionPotentialG {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    (ha_pos : ∀ x, 0 < a x) (x : ℝ) : HasDerivAt (diffusionPotentialG b a) (2 * b x / a x) x :=
  (((continuous_const.mul hb).div ha fun y ↦ (ha_pos y).ne').integral_hasStrictDerivAt
    0 x).hasDerivAt
/-- Normalizing constant $\mathsf{Z} = \int_{\mathbb{R}} \frac{e^{G(x)}}{a(x)}\,\mathrm{d}x$. -/
noncomputable def diffusionInvariantZ (b a : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (diffusionPotentialG b a x) / a x
lemma diffusionInvariantZ_def (b a : ℝ → ℝ) :
    diffusionInvariantZ b a = ∫ x : ℝ, Real.exp (diffusionPotentialG b a x) / a x := rfl
/-- Bridge expressing the `diffusionInvariantZ` integrand via `speedDensity`. -/
lemma exp_diffusionPotentialG_div_eq_speedDensity_div_two (b a : ℝ → ℝ) (x : ℝ) :
    Real.exp (diffusionPotentialG b a x) / a x = speedDensity b a 0 x / 2 := by
  rw [speedDensity_apply, scaleDeriv_zero_eq_exp_neg_diffusionPotentialG, Real.exp_neg]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
/-- Canonical invariant density $\pi(x) = \frac{e^{G(x)}}{\mathsf{Z}\,a(x)}$. -/
noncomputable def diffusionInvariantDensity (b a : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (diffusionPotentialG b a x) / (diffusionInvariantZ b a * a x)
lemma diffusionInvariantDensity_def (b a : ℝ → ℝ) : diffusionInvariantDensity b a =
    fun x ↦ Real.exp (diffusionPotentialG b a x) / (diffusionInvariantZ b a * a x) := rfl
@[grind =] lemma diffusionInvariantDensity_apply (b a : ℝ → ℝ) (x : ℝ) :
    diffusionInvariantDensity b a x =
      Real.exp (diffusionPotentialG b a x) / (diffusionInvariantZ b a * a x) := rfl
/-- Bridge relating `diffusionInvariantDensity` to `speedDensity`. -/
lemma diffusionInvariantDensity_eq_speedDensity_div (b a : ℝ → ℝ) (x : ℝ) :
    diffusionInvariantDensity b a x = speedDensity b a 0 x / (2 * diffusionInvariantZ b a) := by
  rw [diffusionInvariantDensity_apply, speedDensity_apply,
    scaleDeriv_zero_eq_exp_neg_diffusionPotentialG, Real.exp_neg]
  by_cases hax : a x = 0
  · simp [hax]
  · by_cases hZ : diffusionInvariantZ b a = 0 <;> [simp [hZ]; field_simp [hax, hZ]]
/-- Invariant measure $\pi(\mathrm{d}x) = \pi(x)\,\mathrm{d}x$. -/
noncomputable def diffusionInvariantMeasure (b a : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (diffusionInvariantDensity b a x))
lemma diffusionInvariantMeasure_def (b a : ℝ → ℝ) : diffusionInvariantMeasure b a =
    volume.withDensity (fun x ↦ ENNReal.ofReal (diffusionInvariantDensity b a x)) := rfl
@[simp, grind =] lemma diffusionInvariantMeasure_apply (b a : ℝ → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) : diffusionInvariantMeasure b a s =
    ∫⁻ x in s, ENNReal.ofReal (diffusionInvariantDensity b a x) := withDensity_apply _ hs
/-- Diffusion flux density $\ell(x) = a(x)\,\pi(x)$. -/
noncomputable def diffusionFlux (b a : ℝ → ℝ) (x : ℝ) : ℝ := a x * diffusionInvariantDensity b a x
lemma diffusionFlux_def (b a : ℝ → ℝ) :
    diffusionFlux b a = fun x ↦ a x * diffusionInvariantDensity b a x := rfl
@[grind =] lemma diffusionFlux_apply (b a : ℝ → ℝ) (x : ℝ) :
    diffusionFlux b a x = a x * diffusionInvariantDensity b a x := rfl
/-- When $a(x) \neq 0$, `diffusionFlux b a x = exp (diffusionPotentialG b a x) / Z`. -/
lemma diffusionFlux_eq_exp_div {b a : ℝ → ℝ} {x : ℝ} (hax : a x ≠ 0) :
    diffusionFlux b a x = Real.exp (diffusionPotentialG b a x) / diffusionInvariantZ b a := by
  rw [diffusionFlux_apply, diffusionInvariantDensity_apply]; field_simp [hax]
/-- Cumulative distribution function $F(x) = \int_{-\infty}^x \pi(y)\,\mathrm{d}y$. -/
noncomputable def diffusionCdf (b a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Iic x, diffusionInvariantDensity b a y
lemma diffusionCdf_def (b a : ℝ → ℝ) :
    diffusionCdf b a = fun x ↦ ∫ y in Set.Iic x, diffusionInvariantDensity b a y := rfl
@[grind =] lemma diffusionCdf_apply (b a : ℝ → ℝ) (x : ℝ) :
    diffusionCdf b a x = ∫ y in Set.Iic x, diffusionInvariantDensity b a y := rfl
/-- Complementary CDF $\overline{F}(x) = \int_x^\infty \pi(y)\,\mathrm{d}y$. -/
noncomputable def diffusionComplCdf (b a : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ici x, diffusionInvariantDensity b a y
lemma diffusionComplCdf_def (b a : ℝ → ℝ) :
    diffusionComplCdf b a = fun x ↦ ∫ y in Set.Ici x, diffusionInvariantDensity b a y := rfl
@[grind =] lemma diffusionComplCdf_apply (b a : ℝ → ℝ) (x : ℝ) :
    diffusionComplCdf b a x = ∫ y in Set.Ici x, diffusionInvariantDensity b a y := rfl
/-- Positive half-line Muckenhoupt quantity $B_+$. -/
noncomputable def diffusionMuckenhouptPos (b a : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (diffusionComplCdf b a x) *
    ∫⁻ y in Set.Ioc 0 x, ENNReal.ofReal (2 / diffusionFlux b a y)
lemma diffusionMuckenhouptPos_def (b a : ℝ → ℝ) : diffusionMuckenhouptPos b a =
    ⨆ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (diffusionComplCdf b a x) *
      ∫⁻ y in Set.Ioc 0 x, ENNReal.ofReal (2 / diffusionFlux b a y) := rfl
/-- Real-valued positive half-line Muckenhoupt quantity. -/
noncomputable def diffusionMuckenhouptPosReal (b a : ℝ → ℝ) : ℝ :=
  (diffusionMuckenhouptPos b a).toReal
lemma diffusionMuckenhouptPosReal_def (b a : ℝ → ℝ) :
    diffusionMuckenhouptPosReal b a = (diffusionMuckenhouptPos b a).toReal := rfl
/-- Negative half-line Muckenhoupt quantity $B_-$. -/
noncomputable def diffusionMuckenhouptNeg (b a : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ Set.Iio (0 : ℝ), ENNReal.ofReal (diffusionCdf b a x) *
    ∫⁻ y in Set.Ioc x 0, ENNReal.ofReal (2 / diffusionFlux b a y)
lemma diffusionMuckenhouptNeg_def (b a : ℝ → ℝ) : diffusionMuckenhouptNeg b a =
    ⨆ x ∈ Set.Iio (0 : ℝ), ENNReal.ofReal (diffusionCdf b a x) *
      ∫⁻ y in Set.Ioc x 0, ENNReal.ofReal (2 / diffusionFlux b a y) := rfl
/-- Real-valued negative half-line Muckenhoupt quantity. -/
noncomputable def diffusionMuckenhouptNegReal (b a : ℝ → ℝ) : ℝ :=
  (diffusionMuckenhouptNeg b a).toReal
lemma diffusionMuckenhouptNegReal_def (b a : ℝ → ℝ) :
    diffusionMuckenhouptNegReal b a = (diffusionMuckenhouptNeg b a).toReal := rfl
/-- Explicit Muckenhoupt–Poincaré constant $C_P = 4 \max(B_+, B_-)$. -/
noncomputable def diffusionPoincareConst (b a : ℝ → ℝ) : ℝ :=
  4 * max (diffusionMuckenhouptPos b a).toReal (diffusionMuckenhouptNeg b a).toReal
lemma diffusionPoincareConst_def (b a : ℝ → ℝ) : diffusionPoincareConst b a =
    4 * max (diffusionMuckenhouptPos b a).toReal (diffusionMuckenhouptNeg b a).toReal := rfl
/-- Nonnegativity of `diffusionPoincareConst`. -/
lemma diffusionPoincareConst_nonneg (b a : ℝ → ℝ) :
    0 ≤ diffusionPoincareConst b a := by rw [diffusionPoincareConst_def]; positivity
end InvariantDensityAndMuckenhouptDefs
section ErgodicTailAndMuckenhouptBounds
private lemma setIntegral_Ici_pos_of_cont {π : ℝ → ℝ} (hπ_cont : Continuous π)
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : IntegrableOn π (Ici 0) volume) {t : ℝ} (ht : 0 ≤ t) :
    0 < ∫ z in Set.Ici t, π z := by
  have h1 : 0 < ∫ z in t..(t + 1), π z := intervalIntegral.integral_pos (by linarith)
    hπ_cont.continuousOn (fun z _ ↦ (hπ_pos z).le) ⟨t, ⟨le_rfl, by linarith⟩, hπ_pos t⟩
  rw [intervalIntegral.integral_of_le (by linarith)] at h1
  exact h1.trans_le (setIntegral_mono_set (hπ_int.mono_set (Ici_subset_Ici.mpr ht))
    (Eventually.of_forall fun z ↦ (hπ_pos z).le)
    (show Ioc t (t + 1) ⊆ Ici t from fun z hz ↦ hz.1.le).eventuallySubset)
private lemma diffusionPotentialG_reflect (b σ : ℝ → ℝ) (x : ℝ) :
    diffusionPotentialG (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) x =
      diffusionPotentialG b (fun y ↦ σ y ^ 2) (-x) := by
  simp only [diffusionPotentialG_apply, mul_neg, neg_div, intervalIntegral.integral_neg]
  rw [intervalIntegral.integral_comp_neg (fun y ↦ 2 * b y / σ y ^ 2), neg_zero,
    intervalIntegral.integral_symm 0 (-x), neg_neg]
private lemma diffusionInvariantZ_reflect (b σ : ℝ → ℝ) :
    diffusionInvariantZ (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) =
      diffusionInvariantZ b (fun y ↦ σ y ^ 2) := by
  simp only [diffusionInvariantZ_def, diffusionPotentialG_reflect]; exact integral_neg_eq_self
    (fun y : ℝ ↦ Real.exp (diffusionPotentialG b (fun z ↦ σ z ^ 2) y) / σ y ^ 2) volume
private lemma diffusionInvariantDensity_reflect (b σ : ℝ → ℝ) (x : ℝ) :
    diffusionInvariantDensity (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) x =
      diffusionInvariantDensity b (fun y ↦ σ y ^ 2) (-x) := by
  rw [diffusionInvariantDensity_apply, diffusionInvariantDensity_apply,
    diffusionPotentialG_reflect, diffusionInvariantZ_reflect]
private lemma diffusionFlux_reflect (b σ : ℝ → ℝ) (x : ℝ) :
    diffusionFlux (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) x =
      diffusionFlux b (fun y ↦ σ y ^ 2) (-x) := by
  rw [diffusionFlux_apply, diffusionFlux_apply, diffusionInvariantDensity_reflect]
private lemma diffusionComplCdf_reflect (b σ : ℝ → ℝ) (x : ℝ) :
    diffusionComplCdf (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) x =
      diffusionCdf b (fun y ↦ σ y ^ 2) (-x) := by
  simp_rw [diffusionComplCdf_apply, diffusionCdf_apply, diffusionInvariantDensity_reflect]
  have hpre : (fun y : ℝ ↦ -y) ⁻¹' Iic (-x) = Ici x := by ext y; simp
  simpa [hpre] using (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (diffusionInvariantDensity b (fun y ↦ σ y ^ 2))
    (Iic (-x))
private lemma continuous_exp_potentialG_div_a {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous (fun x ↦ Real.exp (diffusionPotentialG b (fun y ↦ σ y ^ 2) x) / σ x ^ 2) :=
  (Real.continuous_exp.comp (continuous_diffusionPotentialG h.continuous_b h.continuous_a
    h.a_pos)).div h.continuous_a fun x ↦ (h.a_pos x).ne'
private lemma potentialG_sub_le_right_of {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {A γ x y : ℝ} (hA : 0 < A) (hdiss : ∀ z : ℝ, A ≤ |z| → b z / σ z ^ 2 * Real.sign z ≤ -γ)
    (hx : A ≤ x) (hxy : x ≤ y) : diffusionPotentialG b (fun z ↦ σ z ^ 2) y -
      diffusionPotentialG b (fun z ↦ σ z ^ 2) x ≤ -2 * γ * (y - x) := by
  let a := fun z ↦ σ z ^ 2; have hq : Continuous (fun z ↦ 2 * b z / a z) :=
    (continuous_const.mul h.continuous_b).div h.continuous_a fun z ↦ (h.a_pos z).ne'
  rw [show diffusionPotentialG b a y - diffusionPotentialG b a x = ∫ z in x..y, 2 * b z / a z by
    have := intervalIntegral.integral_add_adjacent_intervals
      (hq.intervalIntegrable (μ := volume) 0 x) (hq.intervalIntegrable (μ := volume) x y)
    rw [diffusionPotentialG_apply, diffusionPotentialG_apply]; linarith]
  have hle : ∫ z in x..y, 2 * b z / a z ≤ ∫ _z in x..y, (-2 * γ) := by
    refine intervalIntegral.integral_mono_on hxy (hq.intervalIntegrable x y)
      intervalIntegrable_const fun z hz ↦ ?_
    have hz_pos : 0 < z := hA.trans_le (hx.trans hz.1)
    have h1 := hdiss z (by rw [abs_of_pos hz_pos]; exact hx.trans hz.1)
    rw [Real.sign_of_pos hz_pos, mul_one] at h1; dsimp [a]; rw [mul_div_assoc]; linarith
  exact hle.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
/-- Right-tail exponential decay of `diffusionPotentialG` for `A ≤ x ≤ y`. -/
theorem diffusionPotentialG_sub_le_right {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ ⦃x y : ℝ⦄, A ≤ x → x ≤ y →
      diffusionPotentialG b (fun z ↦ σ z ^ 2) y -
        diffusionPotentialG b (fun z ↦ σ z ^ 2) x ≤ -2 * γ * (y - x) :=
  let ⟨A, γ, hA, hγ, hd⟩ := h.drift_dissipative
  ⟨A, γ, hA, hγ, fun _ _ hx hxy ↦ potentialG_sub_le_right_of h hA hd hx hxy⟩
/-- Left-tail exponential decay of `diffusionPotentialG` for `x ≤ y ≤ -A`. -/
theorem diffusionPotentialG_sub_le_left {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ : ℝ, 0 < A ∧ 0 < γ ∧ ∀ ⦃x y : ℝ⦄, x ≤ y → y ≤ -A →
      diffusionPotentialG b (fun z ↦ σ z ^ 2) x -
        diffusionPotentialG b (fun z ↦ σ z ^ 2) y ≤ -2 * γ * (y - x) := by
  rcases diffusionPotentialG_sub_le_right h.reflect with ⟨A, γ, hA, hγ, hle⟩
  refine ⟨A, γ, hA, hγ, fun x y hxy hy ↦ ?_⟩
  have h1 := hle (by linarith : A ≤ -y) (neg_le_neg hxy)
  simp only [diffusionPotentialG_reflect, neg_neg] at h1; linarith
private lemma integrableOn_exp_potentialG_div_a_Ici {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) : ∃ A : ℝ, 0 < A ∧ IntegrableOn (fun x : ℝ ↦
      Real.exp (diffusionPotentialG b (fun y ↦ σ y ^ 2) x) / σ x ^ 2) (Ici A) volume := by
  let a := fun y ↦ σ y ^ 2; rcases h.σ_min_sq_le_a with ⟨σ_min, hmin, hmin_le⟩
  rcases h.drift_dissipative with ⟨A, γ, hA, hγ, hdiss⟩
  let C := Real.exp (diffusionPotentialG b a A + 2 * γ * A) / σ_min ^ 2
  have hdom0 : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-2 * γ * x)) (Ioi A) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -2 * γ < 0) A).const_mul C
  refine ⟨A, hA, (hdom0.congr_set_ae Ioi_ae_eq_Ici.symm).mono'
    (continuous_exp_potentialG_div_a h).aestronglyMeasurable.restrict
    ((ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ ?_)⟩
  have hG := potentialG_sub_le_right_of h hA hdiss le_rfl hx
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (h.a_pos x).le)]
  calc Real.exp (diffusionPotentialG b a x) / σ x ^ 2
      ≤ Real.exp (diffusionPotentialG b a A - 2 * γ * (x - A)) / σ_min ^ 2 :=
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
          (sq_pos_of_pos hmin) (hmin_le x)
    _ = C * Real.exp (-2 * γ * x) := by
        rw [show diffusionPotentialG b a A - 2 * γ * (x - A) =
          (diffusionPotentialG b a A + 2 * γ * A) + (-2 * γ * x) by ring, Real.exp_add]
        dsimp [C]; ring
/-- Global Lebesgue integrability of `x ↦ exp (G x) / a x`. -/
theorem integrable_exp_potentialG_div_a {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Integrable (fun x : ℝ ↦
      Real.exp (diffusionPotentialG b (fun y ↦ σ y ^ 2) x) / σ x ^ 2) volume := by
  let f := fun x ↦ Real.exp (diffusionPotentialG b (fun y ↦ σ y ^ 2) x) / σ x ^ 2
  obtain ⟨A₁, _, hIci⟩ := integrableOn_exp_potentialG_div_a_Ici h
  obtain ⟨A₂, _, hIci_neg⟩ := integrableOn_exp_potentialG_div_a_Ici h.reflect
  have hIic : IntegrableOn f (Iic (-A₂)) volume := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (-A₂) = Ici A₂ := by ext x; simp
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, hpre]
    simpa only [Function.comp_def, f, diffusionPotentialG_reflect, neg_neg] using hIci_neg
  have hIcc : IntegrableOn f (Icc (-A₂) A₁) volume :=
    (continuous_exp_potentialG_div_a h).continuousOn.integrableOn_compact isCompact_Icc
  rw [← integrableOn_univ, ← show (Iic (-A₂) ∪ Icc (-A₂) A₁) ∪ Ici A₁ = (univ : Set ℝ) by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    exact (le_total x (-A₂)).elim (fun h1 ↦ Or.inl (Or.inl h1)) fun h1 ↦
      (le_total x A₁).elim (fun h2 ↦ Or.inl (Or.inr ⟨h1, h2⟩)) Or.inr]
  exact (hIic.union hIcc).union hIci
/-- Strict positivity $0 < \mathsf{Z}$. -/
theorem diffusionInvariantZ_pos {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    0 < diffusionInvariantZ b (fun x ↦ σ x ^ 2) := by
  let f := fun x ↦ Real.exp (diffusionPotentialG b (fun y ↦ σ y ^ 2) x) / σ x ^ 2
  have hf_pos : ∀ x, 0 < f x := fun x ↦ div_pos (Real.exp_pos _) (h.a_pos x)
  have h01 : 0 < ∫ x in (0 : ℝ)..1, f x := intervalIntegral.integral_pos zero_lt_one
    (continuous_exp_potentialG_div_a h).continuousOn (fun x _ ↦ (hf_pos x).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hf_pos 0⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at h01
  exact h01.trans_le (setIntegral_le_integral (integrable_exp_potentialG_div_a h)
    (Eventually.of_forall fun x ↦ (hf_pos x).le))
/-- Strict positivity of `diffusionInvariantDensity`. -/
theorem diffusionInvariantDensity_pos {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (x : ℝ) :
    0 < diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x :=
  div_pos (Real.exp_pos _) (mul_pos (diffusionInvariantZ_pos h) (h.a_pos x))
/-- Continuity of `diffusionInvariantDensity`. -/
lemma continuous_diffusionInvariantDensity {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous (diffusionInvariantDensity b (fun y ↦ σ y ^ 2)) :=
  (Real.continuous_exp.comp (continuous_diffusionPotentialG h.continuous_b h.continuous_a
    h.a_pos)).div (continuous_const.mul h.continuous_a) fun x ↦
      mul_ne_zero (diffusionInvariantZ_pos h).ne' (h.a_pos x).ne'
/-- Lebesgue integrability of `diffusionInvariantDensity`. -/
theorem integrable_diffusionInvariantDensity {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Integrable (diffusionInvariantDensity b (fun y ↦ σ y ^ 2)) volume := by
  rw [show diffusionInvariantDensity b (fun y ↦ σ y ^ 2) = fun x ↦
    (diffusionInvariantZ b (fun y ↦ σ y ^ 2))⁻¹ * (Real.exp (diffusionPotentialG b
      (fun y ↦ σ y ^ 2) x) / σ x ^ 2) from funext fun x ↦ by
        rw [diffusionInvariantDensity_apply]; ring]
  exact (integrable_exp_potentialG_div_a h).const_mul _
/-- Total mass normalization $\int_{\mathbb{R}} \pi(x)\,\mathrm{d}x = 1$. -/
theorem integral_diffusionInvariantDensity_eq_one {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∫ x : ℝ, diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x = 1 := by
  let a := fun y ↦ σ y ^ 2
  rw [show diffusionInvariantDensity b a = fun x ↦ (diffusionInvariantZ b a)⁻¹ *
    (Real.exp (diffusionPotentialG b a x) / a x) from funext fun x ↦ by
      rw [diffusionInvariantDensity_apply]; ring, integral_const_mul, ← diffusionInvariantZ_def]
  exact inv_mul_cancel₀ (diffusionInvariantZ_pos h).ne'
private lemma isProbabilityMeasure_withDensity_ofReal {π : ℝ → ℝ} (hπ_nonneg : ∀ x, 0 ≤ π x)
    (hπ_int : Integrable π volume) (hπ_one : ∫ x, π x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (π x))) where
  measure_univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hπ_int (Eventually.of_forall hπ_nonneg),
      hπ_one, ENNReal.ofReal_one]
/-- `diffusionInvariantMeasure` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_diffusionInvariantMeasure {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) :
    IsProbabilityMeasure (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) :=
  isProbabilityMeasure_withDensity_ofReal (fun x ↦ (diffusionInvariantDensity_pos h x).le)
    (integrable_diffusionInvariantDensity h) (integral_diffusionInvariantDensity_eq_one h)
/-- Bochner integration against `diffusionInvariantMeasure`. -/
theorem integral_diffusionInvariantMeasure_eq {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    (g : ℝ → ℝ) : ∫ x, g x ∂(diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) =
      ∫ x, g x * diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x := by
  have hm : Measurable
      (fun x ↦ ENNReal.ofReal (diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x)) :=
    ENNReal.measurable_ofReal.comp (continuous_diffusionInvariantDensity h).measurable
  rw [diffusionInvariantMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (diffusionInvariantDensity_pos h x).le, smul_eq_mul, mul_comm])
/-- Continuity of `diffusionFlux`. -/
lemma continuous_diffusionFlux {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    Continuous (diffusionFlux b (fun y ↦ σ y ^ 2)) :=
  h.continuous_a.mul (continuous_diffusionInvariantDensity h)
/-- Strict positivity of `diffusionFlux`. -/
lemma diffusionFlux_pos {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (x : ℝ) :
    0 < diffusionFlux b (fun y ↦ σ y ^ 2) x :=
  mul_pos (h.a_pos x) (diffusionInvariantDensity_pos h x)
private lemma diffusionMuckenhouptPos_reflect (b σ : ℝ → ℝ) :
    diffusionMuckenhouptPos (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) =
      diffusionMuckenhouptNeg b (fun y ↦ σ y ^ 2) := by
  let b' := fun y ↦ -b (-y); let a' := fun y ↦ σ (-y) ^ 2; let a := fun y ↦ σ y ^ 2
  have hlint : ∀ x : ℝ, ∫⁻ y in Ioc 0 x, ENNReal.ofReal (2 / diffusionFlux b' a' y) =
      ∫⁻ y in Ioc (-x) 0, ENNReal.ofReal (2 / diffusionFlux b a y) := fun x ↦ by
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Ioo (-x) 0 = Ioo 0 x := by ext y; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y ↦ ENNReal.ofReal (2 / diffusionFlux b a y))
      (Ioo (-x) 0)
    rw [hpre] at hmp; rw [setLIntegral_congr (s := Ioc 0 x) Ioo_ae_eq_Ioc.symm,
      setLIntegral_congr (s := Ioc (-x) 0) Ioo_ae_eq_Ioc.symm, ← hmp]
    exact setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by
      simp only [b', a', a, diffusionFlux_reflect]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun x hx ↦ ?_)
  · rw [diffusionComplCdf_reflect, hlint]
    exact le_iSup₂ (f := fun z (_ : z ∈ Iio (0 : ℝ)) ↦ ENNReal.ofReal (diffusionCdf b a z) *
      ∫⁻ y in Ioc z 0, ENNReal.ofReal (2 / diffusionFlux b a y)) (-x)
      (neg_lt_zero.mpr (mem_Ioi.mp hx))
  · have hle := le_iSup₂ (f := fun z (_ : z ∈ Ioi (0 : ℝ)) ↦
      ENNReal.ofReal (diffusionComplCdf b' a' z) *
        ∫⁻ y in Ioc 0 z, ENNReal.ofReal (2 / diffusionFlux b' a' y)) (-x)
      (neg_pos.mpr (mem_Iio.mp hx))
    rw [diffusionComplCdf_reflect, hlint, neg_neg] at hle; exact hle
private lemma integral_exp_neg_sub_Ioi {x κ : ℝ} (hκ : 0 < κ) :
    ∫ y in Ioi x, Real.exp (-κ * (y - x)) = 1 / κ := by
  let F : ℝ → ℝ := fun y ↦ -Real.exp (-κ * (y - x)) / κ
  have hderiv : ∀ y ∈ Ioi x, HasDerivAt F (Real.exp (-κ * (y - x))) y := fun y _ ↦
    (((Real.hasDerivAt_exp _).comp y (by simpa using
      ((hasDerivAt_id y).sub_const x).const_mul (-κ))).neg.div_const κ).congr_deriv
        (by field_simp [hκ.ne'])
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ -κ * (y - x)) atTop atBot :=
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -x))).congr fun y ↦ by
        dsimp; ring).const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
    simpa [F] using (Real.tendsto_exp_atBot.comp h1).neg.div_const κ
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (by dsimp [F]; fun_prop : Continuous F).continuousWithinAt hderiv
    (fun y _ ↦ (Real.exp_pos _).le) htend]; simp [F, div_eq_mul_inv]
private lemma complCdf_le_flux_div_of {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {A γ σ_min : ℝ} (hA : 0 < A) (hγ : 0 < γ) (hmin : 0 < σ_min)
    (hmin_le : ∀ y, σ_min ^ 2 ≤ σ y ^ 2)
    (hdiss : ∀ z : ℝ, A ≤ |z| → b z / σ z ^ 2 * Real.sign z ≤ -γ) {x : ℝ} (hx : A ≤ x) :
    diffusionComplCdf b (fun y ↦ σ y ^ 2) x ≤
      diffusionFlux b (fun y ↦ σ y ^ 2) x / (2 * γ * σ_min ^ 2) := by
  let a := fun y ↦ σ y ^ 2; have hZ := diffusionInvariantZ_pos h
  have hflux := diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos x).ne'
  rw [diffusionComplCdf_apply, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hint_exp : IntegrableOn (fun y ↦ Real.exp (-2 * γ * (y - x))) (Ioi x) volume := by
    rw [show (fun y ↦ Real.exp (-2 * γ * (y - x))) = fun y ↦
      Real.exp (2 * γ * x) * Real.exp (-2 * γ * y) by ext y; rw [← Real.exp_add]; congr 1; ring]
    exact (integrableOn_exp_mul_Ioi (by linarith) x).const_mul _
  have hmono : ∫ y in Ioi x, diffusionInvariantDensity b a y ≤
      ∫ y in Ioi x, (diffusionFlux b a x / σ_min ^ 2) * Real.exp (-2 * γ * (y - x)) := by
    refine setIntegral_mono_on (integrable_diffusionInvariantDensity h).integrableOn
      (hint_exp.const_mul _) measurableSet_Ioi fun y hy ↦ ?_
    have hG := potentialG_sub_le_right_of h hA hdiss hx (mem_Ioi.mp hy).le
    have hexp_eq : Real.exp (diffusionPotentialG b a y) = Real.exp (diffusionPotentialG b a x) *
        Real.exp (diffusionPotentialG b a y - diffusionPotentialG b a x) := by
      rw [← Real.exp_add, add_sub_cancel]
    have hay : σ_min ^ 2 ≤ a y := hmin_le y; rw [diffusionInvariantDensity_apply, hexp_eq]
    calc Real.exp (diffusionPotentialG b a x) *
          Real.exp (diffusionPotentialG b a y - diffusionPotentialG b a x) /
          (diffusionInvariantZ b a * a y)
        ≤ Real.exp (diffusionPotentialG b a x) * Real.exp (-2 * γ * (y - x)) /
            (diffusionInvariantZ b a * σ_min ^ 2) := by gcongr
      _ = (diffusionFlux b a x / σ_min ^ 2) * Real.exp (-2 * γ * (y - x)) := by rw [hflux]; ring
  refine hmono.trans_eq ?_
  rw [integral_const_mul, show (fun a ↦ Real.exp (-2 * γ * (a - x))) =
    fun y ↦ Real.exp (-(2 * γ) * (y - x)) from funext fun y ↦ by rw [neg_mul],
    integral_exp_neg_sub_Ioi (by positivity)]
  ring
/-- Right-tail ratio bound: for `A ≤ x`, `complCdf x ≤ flux x / (2 * γ * σ_min ^ 2)`. -/
theorem diffusionComplCdf_le_flux_div {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ σ_min : ℝ, 0 < A ∧ 0 < γ ∧ 0 < σ_min ∧ (∀ y, σ_min ^ 2 ≤ σ y ^ 2) ∧
      ∀ ⦃x : ℝ⦄, A ≤ x → diffusionComplCdf b (fun y ↦ σ y ^ 2) x ≤
        diffusionFlux b (fun y ↦ σ y ^ 2) x / (2 * γ * σ_min ^ 2) := by
  rcases h.σ_min_sq_le_a with ⟨σ_min, hmin, hmin_le⟩
  rcases h.drift_dissipative with ⟨A, γ, hA, hγ, hdiss⟩
  exact ⟨A, γ, σ_min, hA, hγ, hmin, hmin_le, fun x hx ↦
    complCdf_le_flux_div_of h hA hγ hmin hmin_le hdiss hx⟩
/-- Right-tail exponential decay of `diffusionComplCdf`. -/
theorem diffusionComplCdf_le_exp {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ C : ℝ, 0 < A ∧ 0 < γ ∧ 0 < C ∧ ∀ ⦃x : ℝ⦄, A ≤ x →
      diffusionComplCdf b (fun y ↦ σ y ^ 2) x ≤ C * Real.exp (-2 * γ * (x - A)) := by
  rcases h.σ_min_sq_le_a with ⟨σ_min, hmin, hmin_le⟩
  rcases h.drift_dissipative with ⟨A, γ, hA, hγ, hdiss⟩
  let a := fun y ↦ σ y ^ 2; let C := diffusionFlux b a A / (2 * γ * σ_min ^ 2)
  refine ⟨A, γ, C, hA, hγ, div_pos (diffusionFlux_pos h A) (by positivity), fun x hx ↦ ?_⟩
  have h1 := complCdf_le_flux_div_of h hA hγ hmin hmin_le hdiss hx
  have hG := potentialG_sub_le_right_of h hA hdiss le_rfl hx
  have hfl : diffusionFlux b a x ≤ diffusionFlux b a A * Real.exp (-2 * γ * (x - A)) := by
    rw [diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos x).ne',
      diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos A).ne',
      show Real.exp (diffusionPotentialG b a x) / diffusionInvariantZ b a =
        (Real.exp (diffusionPotentialG b a A) / diffusionInvariantZ b a) *
          Real.exp (diffusionPotentialG b a x - diffusionPotentialG b a A) by
        rw [div_mul_eq_mul_div, ← Real.exp_add, add_sub_cancel]]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hG)
      (div_nonneg (Real.exp_pos _).le (diffusionInvariantZ_pos h).le)
  exact h1.trans (by dsimp [C]; rw [div_mul_eq_mul_div]; gcongr)
/-- Left-tail ratio bound: for `x ≤ -A`, `cdf x ≤ flux x / (2 * γ * σ_min ^ 2)`. -/
theorem diffusionCdf_le_flux_div {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ σ_min : ℝ, 0 < A ∧ 0 < γ ∧ 0 < σ_min ∧ (∀ y, σ_min ^ 2 ≤ σ y ^ 2) ∧
      ∀ ⦃x : ℝ⦄, x ≤ -A → diffusionCdf b (fun y ↦ σ y ^ 2) x ≤
        diffusionFlux b (fun y ↦ σ y ^ 2) x / (2 * γ * σ_min ^ 2) := by
  rcases diffusionComplCdf_le_flux_div h.reflect with ⟨A, γ, σ_min, hA, hγ, hmin, hbd, hratio⟩
  refine ⟨A, γ, σ_min, hA, hγ, hmin, fun y ↦ by simpa using hbd (-y), fun x hx ↦ ?_⟩
  simpa [diffusionComplCdf_reflect, diffusionFlux_reflect] using hratio (le_neg.mpr hx)
/-- Left-tail exponential decay of `diffusionCdf`. -/
theorem diffusionCdf_le_exp {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    ∃ A γ C : ℝ, 0 < A ∧ 0 < γ ∧ 0 < C ∧ ∀ ⦃x : ℝ⦄, x ≤ -A →
      diffusionCdf b (fun y ↦ σ y ^ 2) x ≤ C * Real.exp (-2 * γ * (-A - x)) := by
  rcases diffusionComplCdf_le_exp h.reflect with ⟨A, γ, C, hA, hγ, hC, hexp⟩
  refine ⟨A, γ, C, hA, hγ, hC, fun x hx ↦ ?_⟩
  have h1 := hexp (le_neg.mpr hx); rw [diffusionComplCdf_reflect, neg_neg] at h1
  rwa [show (-A - x : ℝ) = -x - A by ring]
private lemma diffusionCdf_add_complCdf {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) (x : ℝ) :
    diffusionCdf b (fun y ↦ σ y ^ 2) x + diffusionComplCdf b (fun y ↦ σ y ^ 2) x = 1 := by
  have hint := integrable_diffusionInvariantDensity h
  rw [diffusionCdf_apply, diffusionComplCdf_apply, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
    integral_diffusionInvariantDensity_eq_one h]
private lemma lintegral_Ioc_two_div_flux_eq {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {u v : ℝ} (huv : u ≤ v) :
    ∫⁻ y in Set.Ioc u v, ENNReal.ofReal (2 / diffusionFlux b (fun z ↦ σ z ^ 2) y) =
      ENNReal.ofReal (∫ y in u..v, 2 / diffusionFlux b (fun z ↦ σ z ^ 2) y) := by
  have hg_cont : Continuous (fun y ↦ 2 / diffusionFlux b (fun z ↦ σ z ^ 2) y) :=
    continuous_const.div (continuous_diffusionFlux h) fun y ↦ (diffusionFlux_pos h y).ne'
  rw [intervalIntegral.integral_of_le huv, ofReal_integral_eq_lintegral_ofReal
    (hg_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun y ↦ div_nonneg zero_le_two (diffusionFlux_pos h y).le)]
/-- Finiteness of `diffusionMuckenhouptPos`. -/
theorem diffusionMuckenhouptPos_lt_top {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    diffusionMuckenhouptPos b (fun y ↦ σ y ^ 2) < ⊤ := by
  let a := fun y ↦ σ y ^ 2; rcases h.σ_min_sq_le_a with ⟨σ_min, hmin, hmin_le⟩
  rcases h.drift_dissipative with ⟨A, γ, hA, hγ, hdiss⟩; let g := fun y ↦ 2 / diffusionFlux b a y
  have hg_cont : Continuous g :=
    continuous_const.div (continuous_diffusionFlux h) fun y ↦ (diffusionFlux_pos h y).ne'
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg zero_le_two (diffusionFlux_pos h y).le
  let I_A := ∫ y in (0 : ℝ)..A, g y
  let M : ℝ := max I_A ((1 / (2 * γ * σ_min ^ 2)) * (diffusionFlux b a A * I_A + 1 / γ))
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ?_) (ENNReal.ofReal_lt_top (r := M))
  have hx_pos : 0 < x := mem_Ioi.mp hx; have hcompl_nn : 0 ≤ diffusionComplCdf b a x :=
    setIntegral_nonneg measurableSet_Ici fun y _ ↦ (diffusionInvariantDensity_pos h y).le
  rw [lintegral_Ioc_two_div_flux_eq h hx_pos.le, ← ENNReal.ofReal_mul hcompl_nn]
  refine ENNReal.ofReal_le_ofReal ?_; rcases le_total x A with hxA | hAx
  · have hcdf_nn : 0 ≤ diffusionCdf b a x :=
      setIntegral_nonneg measurableSet_Iic fun y _ ↦ (diffusionInvariantDensity_pos h y).le
    have hcompl_le : diffusionComplCdf b a x ≤ 1 := by linarith [diffusionCdf_add_complCdf h x]
    have hle : ∫ y in (0 : ℝ)..x, g y ≤ I_A := intervalIntegral.integral_mono_interval (μ := volume)
      le_rfl hx_pos.le hxA (Eventually.of_forall hg_nn) (hg_cont.intervalIntegrable 0 A)
    exact (mul_le_mul hcompl_le hle (intervalIntegral.integral_nonneg hx_pos.le fun y _ ↦ hg_nn y)
      zero_le_one).trans (by rw [one_mul]; exact le_max_left _ _)
  · have hratio_x := complCdf_le_flux_div_of h hA hγ hmin hmin_le hdiss hAx
    have hsplit : ∫ y in (0 : ℝ)..x, g y = I_A + ∫ y in A..x, g y :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 A) (hg_cont.intervalIntegrable A x)).symm
    have hflux_le : diffusionFlux b a x ≤ diffusionFlux b a A := by
      rw [diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos x).ne',
        diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos A).ne',
        div_le_div_iff_of_pos_right (diffusionInvariantZ_pos h), Real.exp_le_exp]
      linarith [potentialG_sub_le_right_of h hA hdiss le_rfl hAx,
        mul_nonpos_of_nonpos_of_nonneg (by linarith : -2 * γ ≤ 0) (sub_nonneg.mpr hAx)]
    have htail : diffusionFlux b a x * ∫ y in A..x, g y ≤ 1 / γ := by
      rw [← intervalIntegral.integral_const_mul]
      have hc_exp : Continuous (fun y ↦ 2 * Real.exp (-2 * γ * (x - y))) := by fun_prop
      refine (intervalIntegral.integral_mono_on hAx ((hg_cont.intervalIntegrable A x).const_mul _)
        (hc_exp.intervalIntegrable A x) fun y hy ↦ ?_).trans ?_
      · have hfl_div : diffusionFlux b a x / diffusionFlux b a y ≤ Real.exp (-2 * γ * (x - y)) := by
          rw [diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos x).ne',
            diffusionFlux_eq_exp_div (a := a) (b := b) (h.a_pos y).ne',
            div_div_div_cancel_right₀ (diffusionInvariantZ_pos h).ne', ← Real.exp_sub]
          exact Real.exp_le_exp.mpr (potentialG_sub_le_right_of h hA hdiss hy.1 hy.2)
        calc diffusionFlux b a x * g y = 2 * (diffusionFlux b a x / diffusionFlux b a y) := by
              dsimp [g]; ring
          _ ≤ 2 * Real.exp (-2 * γ * (x - y)) := by gcongr
      · let F : ℝ → ℝ := fun y ↦ Real.exp (-2 * γ * (x - y)) / γ
        have hF : ∀ y ∈ uIcc A x, HasDerivAt F (2 * Real.exp (-2 * γ * (x - y))) y := fun y _ ↦
          (((Real.hasDerivAt_exp _).comp y (by simpa using
            ((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul (-2 * γ))).div_const
              γ).congr_deriv (by field_simp [hγ.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_exp.intervalIntegrable A x)]
        dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero]
        linarith [div_nonneg (Real.exp_pos (-2 * γ * (x - A))).le hγ.le]
    have hIA_nn : 0 ≤ I_A := intervalIntegral.integral_nonneg hA.le fun y _ ↦ hg_nn y
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..x, g y :=
      intervalIntegral.integral_nonneg hx_pos.le fun y _ ↦ hg_nn y
    exact ((mul_le_mul_of_nonneg_right hratio_x hint_nn).trans_eq (by rw [hsplit]; ring)).trans
      ((by gcongr : (1 / (2 * γ * σ_min ^ 2)) * (diffusionFlux b a x * I_A +
          diffusionFlux b a x * ∫ y in A..x, g y) ≤
        (1 / (2 * γ * σ_min ^ 2)) * (diffusionFlux b a A * I_A + 1 / γ)).trans (le_max_right _ _))
/-- Finiteness of `diffusionMuckenhouptNeg`. -/
theorem diffusionMuckenhouptNeg_lt_top {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    diffusionMuckenhouptNeg b (fun y ↦ σ y ^ 2) < ⊤ := by
  rw [← diffusionMuckenhouptPos_reflect]; exact diffusionMuckenhouptPos_lt_top h.reflect
/-- Pointwise Muckenhoupt bound on $(0, \infty)$. -/
theorem diffusionMuckenhouptPos_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {x : ℝ} (hx : 0 < x) : diffusionComplCdf b (fun y ↦ σ y ^ 2) x *
        ∫ y in (0 : ℝ)..x, 2 / diffusionFlux b (fun z ↦ σ z ^ 2) y ≤
      (diffusionMuckenhouptPos b (fun y ↦ σ y ^ 2)).toReal := by
  let a := fun y ↦ σ y ^ 2; have hcompl_nn : 0 ≤ diffusionComplCdf b a x :=
    setIntegral_nonneg measurableSet_Ici fun y _ ↦ (diffusionInvariantDensity_pos h y).le
  exact (ENNReal.ofReal_le_iff_le_toReal (diffusionMuckenhouptPos_lt_top h).ne).mp (by
    rw [ENNReal.ofReal_mul hcompl_nn, ← lintegral_Ioc_two_div_flux_eq h hx.le]
    exact le_iSup₂ (f := fun z (_ : z ∈ Ioi (0 : ℝ)) ↦ ENNReal.ofReal (diffusionComplCdf b a z) *
      ∫⁻ y in Set.Ioc 0 z, ENNReal.ofReal (2 / diffusionFlux b a y)) x hx)
/-- Pointwise Muckenhoupt bound on $(-\infty, 0)$. -/
theorem diffusionMuckenhouptNeg_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {x : ℝ} (hx : x < 0) : diffusionCdf b (fun y ↦ σ y ^ 2) x *
        ∫ y in x..(0 : ℝ), 2 / diffusionFlux b (fun z ↦ σ z ^ 2) y ≤
      (diffusionMuckenhouptNeg b (fun y ↦ σ y ^ 2)).toReal := by
  let a := fun y ↦ σ y ^ 2; have hcdf_nn : 0 ≤ diffusionCdf b a x :=
    setIntegral_nonneg measurableSet_Iic fun y _ ↦ (diffusionInvariantDensity_pos h y).le
  exact (ENNReal.ofReal_le_iff_le_toReal (diffusionMuckenhouptNeg_lt_top h).ne).mp (by
    rw [ENNReal.ofReal_mul hcdf_nn, ← lintegral_Ioc_two_div_flux_eq h hx.le]
    exact le_iSup₂ (f := fun z (_ : z ∈ Iio (0 : ℝ)) ↦ ENNReal.ofReal (diffusionCdf b a z) *
      ∫⁻ y in Set.Ioc z 0, ENNReal.ofReal (2 / diffusionFlux b a y)) x hx)
/-- Strict positivity $0 < C_P$ of `diffusionPoincareConst`. -/
theorem diffusionPoincareConst_pos {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    0 < diffusionPoincareConst b (fun y ↦ σ y ^ 2) := by
  let a := fun y ↦ σ y ^ 2; have h1 : 0 < diffusionComplCdf b a 1 := setIntegral_Ici_pos_of_cont
    (continuous_diffusionInvariantDensity h) (diffusionInvariantDensity_pos h)
    (integrable_diffusionInvariantDensity h).integrableOn zero_le_one
  have h2 : 0 < ∫ y in (0 : ℝ)..1, 2 / diffusionFlux b a y := intervalIntegral.integral_pos
    zero_lt_one (continuous_const.div (continuous_diffusionFlux h)
      fun y ↦ (diffusionFlux_pos h y).ne').continuousOn
    (fun y _ ↦ div_nonneg zero_le_two (diffusionFlux_pos h y).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, div_pos zero_lt_two (diffusionFlux_pos h 0)⟩
  rw [diffusionPoincareConst_def]; exact mul_pos (by norm_num)
    (lt_max_of_lt_left ((mul_pos h1 h2).trans_le (diffusionMuckenhouptPos_le h zero_lt_one)))
end ErgodicTailAndMuckenhouptBounds
section MuckenhouptPoincareInequality
private lemma lintegral_le_of_monotone_Ioc {g : ℝ → ℝ} {T : Set ℝ} (hT : MeasurableSet T)
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) {a b : ℕ → ℝ} (hab : ∀ n, a n ≤ b n)
    (hS_mono : Monotone fun n ↦ Ioc (a n) (b n)) (hS_union : ⋃ n : ℕ, Ioc (a n) (b n) = T)
    (hgi : ∀ n, IntervalIntegrable g volume (a n) (b n)) {C : ℝ}
    (hbd : ∀ n, (∫ y in a n..b n, g y) ≤ C) :
    ∫⁻ y in T, ENNReal.ofReal (g y) ≤ ENNReal.ofReal C := by
  let S : ℕ → Set ℝ := fun n ↦ Ioc (a n) (b n)
  have hcov : AECover (volume.restrict T) atTop S := ⟨(ae_restrict_mem hT).mono fun y hy ↦ by
    rw [← hS_union, mem_iUnion] at hy; obtain ⟨n, hn⟩ := hy
    exact eventually_atTop.mpr ⟨n, fun m hm ↦ hS_mono hm hn⟩, fun _ ↦ measurableSet_Ioc⟩
  refine le_of_tendsto (hcov.lintegral_tendsto_of_nat
    (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable) (Eventually.of_forall fun n ↦ ?_)
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (hS_union ▸ subset_iUnion S n),
    ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (hab n)).mp (hgi n)) (Eventually.of_forall hg_nn), ← intervalIntegral.integral_of_le (hab n)]
  exact ENNReal.ofReal_le_ofReal (hbd n)
private lemma lintegral_Ioc_inv_sqrt_le {ℓ : ℝ → ℝ} (hℓ_cont : Continuous ℓ)
    (hℓ_pos : ∀ x, 0 < ℓ x) {x : ℝ} (hx : 0 < x) :
    let ψ : ℝ → ℝ := fun t ↦ ∫ z in (0 : ℝ)..t, 1 / ℓ z
    ∫⁻ y in Set.Ioc 0 x, ENNReal.ofReal (1 / (ℓ y * Real.sqrt (ψ y))) ≤
      ENNReal.ofReal (2 * Real.sqrt (ψ x)) := by
  intro ψ; have hinv_cont : Continuous (fun z ↦ 1 / ℓ z) :=
    continuous_const.div hℓ_cont fun z ↦ (hℓ_pos z).ne'
  have hψ_cont : Continuous ψ :=
    intervalIntegral.continuous_primitive (fun u v ↦ hinv_cont.intervalIntegrable u v) 0
  have hψ_pos : ∀ {t : ℝ}, 0 < t → 0 < ψ t := fun {t} ht ↦
    intervalIntegral.integral_pos ht hinv_cont.continuousOn
      (fun z _ ↦ (one_div_pos.mpr (hℓ_pos z)).le) ⟨0, ⟨le_rfl, ht.le⟩, one_div_pos.mpr (hℓ_pos 0)⟩
  let a : ℕ → ℝ := fun n ↦ x / (n + 2 : ℝ)
  have hmono : Monotone fun n ↦ Ioc (a n) x := fun m n hmn y hy ↦
    ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hx.le (by positivity) (by gcongr)) hy.1, hy.2⟩
  have hunion : ⋃ n : ℕ, Ioc (a n) x = Ioc 0 x := by
    ext y; simp only [mem_iUnion, mem_Ioc, a]
    refine ⟨fun ⟨n, hn1, hn2⟩ ↦ ⟨(div_pos hx (by positivity)).trans hn1, hn2⟩, fun ⟨hy1, hy2⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (x / y); refine ⟨n, ?_, hy2⟩
    have hn2 : x / y < (n : ℝ) + 2 := hn.trans (by linarith)
    rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hy1] at hn2; linarith
  have hc : ∀ n, ContinuousOn (fun y ↦ 1 / (ℓ y * Real.sqrt (ψ y))) (Icc (a n) x) :=
    fun n y hy ↦ (continuousAt_const.div (hℓ_cont.continuousAt.mul hψ_cont.sqrt.continuousAt)
      (mul_ne_zero (hℓ_pos y).ne' (Real.sqrt_pos.mpr
        (hψ_pos ((div_pos hx (by positivity)).trans_le hy.1))).ne')).continuousWithinAt
  have hm : Measurable (fun y ↦ 1 / (ℓ y * Real.sqrt (ψ y))) := by
    convert measurable_const.div (hℓ_cont.measurable.mul hψ_cont.sqrt.measurable)
  refine lintegral_le_of_monotone_Ioc measurableSet_Ioc hm
    (fun y ↦ div_nonneg zero_le_one (mul_nonneg (hℓ_pos y).le (Real.sqrt_nonneg _)))
    (fun n ↦ div_le_self hx.le (by linarith)) hmono hunion
    (fun n ↦ (hc n).intervalIntegrable_of_Icc (div_le_self hx.le (by linarith))) fun n ↦ ?_
  have hεx : a n ≤ x := div_le_self hx.le (by linarith)
  have hder : ∀ y ∈ uIcc (a n) x, HasDerivAt (fun t ↦ 2 * Real.sqrt (ψ t))
      (1 / (ℓ y * Real.sqrt (ψ y))) y := fun y hy ↦ by
    rw [uIcc_of_le hεx] at hy; have hy_pos : 0 < y := (div_pos hx (by positivity)).trans_le hy.1
    refine ((_root_.HasDerivAt.sqrt (hinv_cont.integral_hasStrictDerivAt 0 y).hasDerivAt
      (hψ_pos hy_pos).ne').const_mul 2).congr_deriv ?_
    have hℓy := (hℓ_pos y).ne'; have hsy := (Real.sqrt_pos.mpr (hψ_pos hy_pos)).ne'
    dsimp only [ψ] at hsy ⊢; field_simp [hℓy, hsy]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hc n).intervalIntegrable_of_Icc hεx)]
  linarith [Real.sqrt_nonneg (ψ (a n))]
private lemma lintegral_Ici_inv_sqrt_tail_le {π : ℝ → ℝ} (hπ_cont : Continuous π)
    (hπ_pos : ∀ x, 0 < π x) (hπ_int : IntegrableOn π (Ici 0) volume) {y : ℝ} (hy : 0 < y) :
    let F : ℝ → ℝ := fun t ↦ ∫ z in Set.Ici t, π z
    ∫⁻ x in Set.Ici y, ENNReal.ofReal (π x / Real.sqrt (F x)) ≤
      ENNReal.ofReal (2 * Real.sqrt (F y)) := by
  intro F; let Ftilde : ℝ → ℝ := fun t ↦ F 0 - ∫ z in (0 : ℝ)..t, π z
  have hF_eq : ∀ t : ℝ, 0 ≤ t → F t = Ftilde t := fun t ht ↦ by
    dsimp only [F, Ftilde]; have h1 := intervalIntegral.integral_Ici_sub_Ici hπ_int ht
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht] at h1; linarith
  have hF_pos : ∀ t : ℝ, 0 ≤ t → 0 < F t :=
    fun t ht ↦ setIntegral_Ici_pos_of_cont hπ_cont hπ_pos hπ_int ht
  have hFtilde_cont : Continuous Ftilde := continuous_const.sub
    (intervalIntegral.continuous_primitive (fun u v ↦ hπ_cont.intervalIntegrable u v) 0)
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, setLIntegral_congr_fun measurableSet_Ioi
    (fun x hx ↦ by rw [hF_eq x (hy.le.trans (mem_Ioi.mp hx).le)])]
  let b : ℕ → ℝ := fun n ↦ y + n; have hmono : Monotone fun n ↦ Ioc y (b n) := fun m n hmn t ht ↦
    ⟨ht.1, ht.2.trans (add_le_add_right (Nat.cast_le.mpr hmn) y)⟩
  have hunion : ⋃ n : ℕ, Ioc y (b n) = Ioi y := by
    ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi, b]
    exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (t - y); ⟨n, ht, by linarith⟩⟩
  have hc : ∀ n, ContinuousOn (fun x ↦ π x / Real.sqrt (Ftilde x)) (Icc y (b n)) :=
    fun n x hx ↦ (hπ_cont.continuousAt.div hFtilde_cont.sqrt.continuousAt (Real.sqrt_pos.mpr
      (hF_eq x (hy.le.trans hx.1) ▸ hF_pos x (hy.le.trans hx.1))).ne').continuousWithinAt
  have hm : Measurable (fun x ↦ π x / Real.sqrt (Ftilde x)) := by
    convert hπ_cont.measurable.div hFtilde_cont.sqrt.measurable
  refine lintegral_le_of_monotone_Ioc measurableSet_Ioi hm
    (fun x ↦ div_nonneg (hπ_pos x).le (Real.sqrt_nonneg _))
    (fun n ↦ by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]) hmono hunion
    (fun n ↦ (hc n).intervalIntegrable_of_Icc
      (by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n])) fun n ↦ ?_
  have hyn : y ≤ b n := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hder : ∀ x ∈ uIcc y (b n), HasDerivAt (fun t ↦ -2 * Real.sqrt (Ftilde t))
      (π x / Real.sqrt (Ftilde x)) x := fun x hx ↦ by
    rw [uIcc_of_le hyn] at hx; have hx0 : 0 ≤ x := hy.le.trans hx.1
    refine ((_root_.HasDerivAt.sqrt ((hπ_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_sub
      (F 0)) (hF_eq x hx0 ▸ hF_pos x hx0).ne').const_mul (-2)).congr_deriv ?_
    have hsx := (Real.sqrt_pos.mpr (hF_eq x hx0 ▸ hF_pos x hx0)).ne'
    dsimp only [Ftilde] at hsx ⊢; field_simp [hsx]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hc n).intervalIntegrable_of_Icc hyn),
    ← hF_eq y hy.le]; linarith [Real.sqrt_nonneg (Ftilde (b n))]
private lemma lintegral_sub_zero_sq_mul_Ioi_le {π a h : ℝ → ℝ} (hπ_cont : Continuous π)
    (ha_cont : Continuous a) (hπ_pos : ∀ x, 0 < π x) (ha_pos : ∀ x, 0 < a x)
    (hπ_int : IntegrableOn π (Ici 0) volume) {B : ℝ}
    (hB : ∀ x : ℝ, 0 < x → (∫ y in Set.Ici x, π y) * (∫ y in (0 : ℝ)..x, 2 / (a y * π y)) ≤ B)
    (hh_int : ∀ x : ℝ, 0 < x → IntervalIntegrable (deriv h) volume 0 x)
    (hh_ftc : ∀ x : ℝ, 0 < x → |h x - h 0| ≤ ∫ y in (0 : ℝ)..x, |deriv h y|) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal ((h x - h 0) ^ 2 * π x) ≤
      ENNReal.ofReal (2 * B) * ∫⁻ y in Ioi 0, ENNReal.ofReal (a y * deriv h y ^ 2 * π y) := by
  let ℓ : ℝ → ℝ := fun y ↦ a y * π y; have hℓ_cont : Continuous ℓ := ha_cont.mul hπ_cont
  have hℓ_pos : ∀ y, 0 < ℓ y := fun y ↦ mul_pos (ha_pos y) (hπ_pos y)
  let ψ : ℝ → ℝ := fun t ↦ ∫ z in (0 : ℝ)..t, 1 / ℓ z
  have hinv_cont : Continuous (fun z ↦ 1 / ℓ z) :=
    continuous_const.div hℓ_cont fun z ↦ (hℓ_pos z).ne'
  have hψ_cont : Continuous ψ :=
    intervalIntegral.continuous_primitive (fun u v ↦ hinv_cont.intervalIntegrable u v) 0
  have hψ_pos : ∀ {t : ℝ}, 0 < t → 0 < ψ t := fun {t} ht ↦ intervalIntegral.integral_pos ht
    hinv_cont.continuousOn (fun z _ ↦ (one_div_pos.mpr (hℓ_pos z)).le)
    ⟨0, ⟨le_rfl, ht.le⟩, one_div_pos.mpr (hℓ_pos 0)⟩
  let F : ℝ → ℝ := fun t ↦ ∫ z in Set.Ici t, π z
  have hF_pos : ∀ t : ℝ, 0 ≤ t → 0 < F t := fun t ht ↦
    setIntegral_Ici_pos_of_cont hπ_cont hπ_pos hπ_int ht
  have hB_nn : 0 ≤ B := (mul_pos (hF_pos 1 zero_le_one) (intervalIntegral.integral_pos zero_lt_one
    (continuous_const.div hℓ_cont fun z ↦ (hℓ_pos z).ne').continuousOn
    (fun z _ ↦ div_nonneg zero_le_two (hℓ_pos z).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, div_pos zero_lt_two (hℓ_pos 0)⟩)).le.trans (hB 1 zero_lt_one)
  let A_fn : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (2 * Real.sqrt (ψ x) * π x)
  let B_fn : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ℓ y * deriv h y ^ 2 * Real.sqrt (ψ y))
  have hA_meas : Measurable A_fn := ENNReal.measurable_ofReal.comp
    ((measurable_const.mul hψ_cont.sqrt.measurable).mul hπ_cont.measurable)
  have hB_meas : Measurable B_fn := ENNReal.measurable_ofReal.comp
    ((hℓ_cont.measurable.mul ((measurable_deriv h).pow_const 2)).mul hψ_cont.sqrt.measurable)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), ENNReal.ofReal ((h x - h 0) ^ 2 * π x) ≤
      A_fn x * ∫⁻ y in Set.Ioc 0 x, B_fn y := fun x hx ↦ by
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hdiff_le : ENNReal.ofReal |h x - h 0| ≤
        ∫⁻ y in Set.Ioc 0 x, ENNReal.ofReal |deriv h y| := by
      have h1 := ENNReal.ofReal_le_ofReal (hh_ftc x hx_pos)
      rw [intervalIntegral.integral_of_le hx_pos.le] at h1; simp_rw [← Real.norm_eq_abs] at h1 ⊢
      rwa [ofReal_integral_eq_lintegral_ofReal (hh_int x hx_pos).1.norm
        (Eventually.of_forall fun y ↦ norm_nonneg _)] at h1
    let u : ℝ → ℝ≥0∞ :=
      fun y ↦ ENNReal.ofReal (|deriv h y| * Real.sqrt (ℓ y) * Real.sqrt (Real.sqrt (ψ y)))
    let v : ℝ → ℝ≥0∞ :=
      fun y ↦ ENNReal.ofReal (1 / (Real.sqrt (ℓ y) * Real.sqrt (Real.sqrt (ψ y))))
    have huv_eq : ∫⁻ y in Set.Ioc 0 x, ENNReal.ofReal |deriv h y| =
        ∫⁻ y in Set.Ioc 0 x, (u * v) y := setLIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity)]; congr 1
      have hsy := (Real.sqrt_pos.mpr (hℓ_pos y)).ne'
      have hssy := (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hψ_pos (mem_Ioc.mp hy).1))).ne'
      field_simp [hsy, hssy]
    have hm_u : Measurable u := ENNReal.measurable_ofReal.comp (((continuous_abs.measurable.comp
      (measurable_deriv h)).mul hℓ_cont.sqrt.measurable).mul hψ_cont.sqrt.sqrt.measurable)
    have hm_v : Measurable v := ENNReal.measurable_ofReal.comp
      (measurable_const.div (hℓ_cont.sqrt.measurable.mul hψ_cont.sqrt.sqrt.measurable))
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc 0 x))
      Real.HolderConjugate.two_two hm_u.aemeasurable hm_v.aemeasurable
    have hsq_step : (ENNReal.ofReal |h x - h 0|) ^ 2 ≤
        (∫⁻ y in Set.Ioc 0 x, u y ^ 2) * (∫⁻ y in Set.Ioc 0 x, v y ^ 2) :=
      ((by gcongr; exact hdiff_le.trans (huv_eq ▸ hcs) : (ENNReal.ofReal |h x - h 0|) ^ 2 ≤
        ((∫⁻ a in Set.Ioc 0 x, u a ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ a in Set.Ioc 0 x, v a ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2)).trans_eq (by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]; norm_num)
    have hu_sq : ∫⁻ y in Set.Ioc 0 x, u y ^ 2 = ∫⁻ y in Set.Ioc 0 x, B_fn y :=
      setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        rw [pow_two, ← ENNReal.ofReal_mul (by positivity)]; dsimp only [u, B_fn]; congr 1
        rw [show (|deriv h y| * Real.sqrt (ℓ y) * Real.sqrt (Real.sqrt (ψ y))) *
            (|deriv h y| * Real.sqrt (ℓ y) * Real.sqrt (Real.sqrt (ψ y))) = |deriv h y| ^ 2 *
              (Real.sqrt (ℓ y) * Real.sqrt (ℓ y)) * (Real.sqrt (Real.sqrt (ψ y)) *
              Real.sqrt (Real.sqrt (ψ y))) by ring, sq_abs, Real.mul_self_sqrt (hℓ_pos y).le,
          Real.mul_self_sqrt (Real.sqrt_nonneg (ψ y))]; ring
    have hv_sq : ∫⁻ y in Set.Ioc 0 x, v y ^ 2 ≤ ENNReal.ofReal (2 * Real.sqrt (ψ x)) :=
      (setLIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by
        rw [pow_two, ← ENNReal.ofReal_mul (by positivity)]; dsimp only [v]; congr 1
        rw [show (1 / (Real.sqrt (ℓ y) * Real.sqrt (Real.sqrt (ψ y)))) *
            (1 / (Real.sqrt (ℓ y) * Real.sqrt (Real.sqrt (ψ y)))) = 1 / ((Real.sqrt (ℓ y) *
              Real.sqrt (ℓ y)) * (Real.sqrt (Real.sqrt (ψ y)) *
              Real.sqrt (Real.sqrt (ψ y)))) by ring, Real.mul_self_sqrt (hℓ_pos y).le,
          Real.mul_self_sqrt (Real.sqrt_nonneg (ψ y))]).trans_le
        (lintegral_Ioc_inv_sqrt_le hℓ_cont hℓ_pos hx_pos)
    calc ENNReal.ofReal ((h x - h 0) ^ 2 * π x)
        = (ENNReal.ofReal |h x - h 0|) ^ 2 * ENNReal.ofReal (π x) := by rw [ENNReal.ofReal_mul
            (sq_nonneg _), ← sq_abs (h x - h 0), ENNReal.ofReal_pow (abs_nonneg _)]
      _ ≤ ((∫⁻ y in Set.Ioc 0 x, B_fn y) * ENNReal.ofReal (2 * Real.sqrt (ψ x))) *
            ENNReal.ofReal (π x) := by
          gcongr; rw [← hu_sq]; exact hsq_step.trans (mul_le_mul_right hv_sq _)
      _ = A_fn x * ∫⁻ y in Set.Ioc 0 x, B_fn y := by
          rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_comm (∫⁻ y in Set.Ioc 0 x, B_fn y)]
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 ≤ p.1 then A_fn p.1 * B_fn p.2 else 0
  have hK_meas : Measurable K := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((hA_meas.comp measurable_fst).mul (hB_meas.comp measurable_snd)) measurable_const
  have hK_row : ∀ x ∈ Ioi (0 : ℝ), A_fn x * ∫⁻ y in Set.Ioc 0 x, B_fn y = ∫⁻ y in Ioi 0, K (x, y) :=
    fun x _ ↦ by rw [show (fun y ↦ K (x, y)) = (Iic x).indicator (fun y ↦ A_fn x * B_fn y) from
      funext fun y ↦ by by_cases hle : y ≤ x <;> simp [K, hle], lintegral_indicator
      measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      lintegral_const_mul _ hB_meas]
  have hK_col : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioi 0, K (x, y) = (∫⁻ x in Ici y, A_fn x) * B_fn y :=
    fun y hy ↦ by rw [show (fun x ↦ K (x, y)) = (Ici y).indicator (fun x ↦ A_fn x * B_fn y) from
      funext fun x ↦ by by_cases hle : y ≤ x <;> simp [K, hle], lintegral_indicator
      measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (fun z hz ↦ (mem_Ioi.mp hy).trans_le hz), lintegral_mul_const _ hA_meas]
  have hA_tail : ∀ y ∈ Ioi (0 : ℝ), (∫⁻ x in Ici y, A_fn x) * B_fn y ≤
      ENNReal.ofReal (2 * B) * ENNReal.ofReal (a y * deriv h y ^ 2 * π y) := fun y hy ↦ by
    have hy_pos : 0 < y := mem_Ioi.mp hy
    have htwo_psi : ∀ t : ℝ, (∫ z in (0 : ℝ)..t, 2 / (a z * π z)) = 2 * ψ t := fun t ↦ by
      simp_rw [show ∀ z, 2 / (a z * π z) = 2 * (1 / ℓ z) by intro z; dsimp [ℓ]; ring]
      exact intervalIntegral.integral_const_mul 2 _
    have hpt_A : ∀ x ∈ Ici y, A_fn x ≤ ENNReal.ofReal (Real.sqrt (2 * B)) *
        ENNReal.ofReal (π x / Real.sqrt (F x)) := fun x hx ↦ by
      have hx_pos : 0 < x := hy_pos.trans_le (mem_Ici.mp hx)
      have hBx : F x * (2 * ψ x) ≤ B := by simpa [F, htwo_psi] using hB x hx_pos
      have hψ_bound : 2 * Real.sqrt (ψ x) ≤ Real.sqrt (2 * B) / Real.sqrt (F x) :=
        calc 2 * Real.sqrt (ψ x) = Real.sqrt (4 * ψ x) := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
                Real.sqrt_sq zero_le_two]
          _ ≤ Real.sqrt (2 * B / F x) := Real.sqrt_le_sqrt
              ((le_div_iff₀ (hF_pos x hx_pos.le)).mpr (by linarith))
          _ = Real.sqrt (2 * B) / Real.sqrt (F x) := Real.sqrt_div (by positivity) _
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]; exact ENNReal.ofReal_le_ofReal (by
        calc 2 * Real.sqrt (ψ x) * π x ≤ (Real.sqrt (2 * B) / Real.sqrt (F x)) * π x := by
              gcongr; exact (hπ_pos x).le
          _ = Real.sqrt (2 * B) * (π x / Real.sqrt (F x)) := by ring)
    have hint_A : ∫⁻ x in Ici y, A_fn x ≤
        ENNReal.ofReal (Real.sqrt (2 * B)) * ENNReal.ofReal (2 * Real.sqrt (F y)) := by
      calc ∫⁻ x in Ici y, A_fn x ≤ ∫⁻ x in Ici y, ENNReal.ofReal (Real.sqrt (2 * B)) *
          ENNReal.ofReal (π x / Real.sqrt (F x)) :=
            setLIntegral_mono_ae' measurableSet_Ici (Eventually.of_forall hpt_A)
        _ = ENNReal.ofReal (Real.sqrt (2 * B)) *
            ∫⁻ x in Ici y, ENNReal.ofReal (π x / Real.sqrt (F x)) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.sqrt (2 * B)) * ENNReal.ofReal (2 * Real.sqrt (F y)) := by
            gcongr; exact lintegral_Ici_inv_sqrt_tail_le hπ_cont hπ_pos hπ_int hy_pos
    refine (mul_le_mul_left hint_A _).trans ?_
    have hB_fn_nn : 0 ≤ ℓ y * deriv h y ^ 2 * Real.sqrt (ψ y) :=
      mul_nonneg (mul_nonneg (hℓ_pos y).le (sq_nonneg _)) (Real.sqrt_nonneg _)
    dsimp only [B_fn]; rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg zero_le_two (Real.sqrt_nonneg _))),
      ← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    have hBy : 2 * F y * ψ y ≤ B := by
      linarith [show F y * (2 * ψ y) ≤ B by simpa [F, htwo_psi] using hB y hy_pos]
    have hsq_prod : Real.sqrt (2 * B) * (2 * Real.sqrt (F y)) * Real.sqrt (ψ y) ≤ 2 * B := by
      have h2F : 0 ≤ 2 * F y := mul_nonneg zero_le_two (hF_pos y hy_pos.le).le
      calc Real.sqrt (2 * B) * (2 * Real.sqrt (F y)) * Real.sqrt (ψ y)
          = 2 * (Real.sqrt B * (Real.sqrt 2 * Real.sqrt (F y) * Real.sqrt (ψ y))) := by
            rw [Real.sqrt_mul zero_le_two B]; ring
        _ = 2 * (Real.sqrt B * Real.sqrt (2 * F y * ψ y)) := by
            rw [← Real.sqrt_mul zero_le_two (F y), ← Real.sqrt_mul h2F (ψ y)]
        _ ≤ 2 * (Real.sqrt B * Real.sqrt B) := by gcongr
        _ = 2 * B := by rw [Real.mul_self_sqrt hB_nn]
    calc Real.sqrt (2 * B) * (2 * Real.sqrt (F y)) * (ℓ y * deriv h y ^ 2 * Real.sqrt (ψ y))
        = (Real.sqrt (2 * B) * (2 * Real.sqrt (F y)) * Real.sqrt (ψ y)) *
            (a y * deriv h y ^ 2 * π y) := by dsimp [ℓ]; ring
      _ ≤ (2 * B) * (a y * deriv h y ^ 2 * π y) := by
        gcongr; exact mul_nonneg (mul_nonneg (ha_pos y).le (sq_nonneg _)) (hπ_pos y).le
  calc ∫⁻ x in Ioi 0, ENNReal.ofReal ((h x - h 0) ^ 2 * π x) ≤ ∫⁻ x in Ioi 0, ∫⁻ y in Ioi 0,
      K (x, y) := setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun x hx ↦
        (hpt x hx).trans_eq (hK_row x hx))
    _ = ∫⁻ y in Ioi 0, ∫⁻ x in Ioi 0, K (x, y) := lintegral_lintegral_swap hK_meas.aemeasurable
    _ ≤ ∫⁻ y in Ioi 0, ENNReal.ofReal (2 * B) * ENNReal.ofReal (a y * deriv h y ^ 2 * π y) :=
        setLIntegral_mono_ae' measurableSet_Ioi
          (Eventually.of_forall fun y hy ↦ (hK_col y hy) ▸ hA_tail y hy)
    _ = ENNReal.ofReal (2 * B) * ∫⁻ y in Ioi 0, ENNReal.ofReal (a y * deriv h y ^ 2 * π y) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
          ((ha_cont.measurable.mul ((measurable_deriv h).pow_const 2)).mul hπ_cont.measurable))
/-- **Muckenhoupt–Poincaré Inequality** on $\mathbb{R}$. -/
theorem variance_le_muckenhouptPoincare {π a : ℝ → ℝ} (hπ_cont : Continuous π)
    (ha_cont : Continuous a) (hπ_pos : ∀ x, 0 < π x) (ha_pos : ∀ x, 0 < a x)
    (hπ_int : Integrable π volume) (hπ_one : ∫ x, π x = 1) {B_pos B_neg : ℝ}
    (hB_pos : ∀ x : ℝ, 0 < x →
      (∫ y in Set.Ici x, π y) * (∫ y in (0 : ℝ)..x, 2 / (a y * π y)) ≤ B_pos)
    (hB_neg : ∀ x : ℝ, x < 0 →
      (∫ y in Set.Iic x, π y) * (∫ y in x..(0 : ℝ), 2 / (a y * π y)) ≤ B_neg)
    {h : ℝ → ℝ} (hh_ac : ∀ u v : ℝ, u ≤ v → AbsolutelyContinuousOnInterval h u v)
    (hh_en : Integrable (fun x ↦ a x * deriv h x ^ 2 * π x) volume) :
    MemLp h 2 (volume.withDensity (fun x ↦ ENNReal.ofReal (π x))) ∧
      Var[h; volume.withDensity (fun x ↦ ENNReal.ofReal (π x))] ≤
        (4 * max B_pos B_neg / 2) * ∫ x : ℝ, a x * deriv h x ^ 2 * π x := by
  let μ := volume.withDensity (fun x ↦ ENNReal.ofReal (π x))
  have hprob := isProbabilityMeasure_withDensity_ofReal (fun x ↦ (hπ_pos x).le) hπ_int hπ_one
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun x ↦ by
    have hcon := (hh_ac (x - 1) (x + 1) (by linarith)).continuousOn
    rw [uIcc_of_le (by linarith)] at hcon
    exact hcon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hpos_half := lintegral_sub_zero_sq_mul_Ioi_le hπ_cont ha_cont hπ_pos ha_pos
    hπ_int.integrableOn hB_pos (fun x hx ↦ (hh_ac 0 x hx.le).intervalIntegrable_deriv)
    (fun x hx ↦ (hh_ac 0 x hx.le).integral_deriv_eq_sub ▸
      intervalIntegral.abs_integral_le_integral_abs hx.le)
  let π_neg := fun x ↦ π (-x); let a_neg := fun x ↦ a (-x); let h_neg := fun x ↦ h (-x)
  have hπ_neg_int : Integrable π_neg volume := (Measure.measurePreserving_neg
    (volume : Measure ℝ)).integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding |>.mpr hπ_int
  have hB_neg' : ∀ x : ℝ, 0 < x → (∫ y in Set.Ici x, π_neg y) *
      (∫ y in (0 : ℝ)..x, 2 / (a_neg y * π_neg y)) ≤ B_neg := fun x hx ↦ by
    have hpre : (fun y : ℝ ↦ -y) ⁻¹' Iic (-x) = Ici x := by ext y; simp
    have h1 : ∫ y in Set.Ici x, π_neg y = ∫ y in Set.Iic (-x), π y := by
      simpa [hpre] using (Measure.measurePreserving_neg
        (volume : Measure ℝ)).setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding π
        (Iic (-x))
    have h2 : ∫ y in (0 : ℝ)..x, 2 / (a_neg y * π_neg y) =
        ∫ y in (-x)..(0 : ℝ), 2 / (a y * π y) := by
      simpa [a_neg, π_neg, neg_zero] using
        (intervalIntegral.integral_comp_neg (fun y ↦ 2 / (a y * π y)) (a := 0) (b := x))
    rw [h1, h2]; exact hB_neg (-x) (neg_lt_zero.mpr hx)
  have hh_neg_int : ∀ x : ℝ, 0 < x → IntervalIntegrable (deriv h_neg) volume 0 x := fun x hx ↦ by
    rw [show deriv h_neg = fun y ↦ -deriv h (-y) from funext fun y ↦ deriv_comp_neg h y]
    have h0 := (IntervalIntegrable.iff_comp_neg (f := deriv h) (a := 0) (b := -x) (by simp)).mp
      (hh_ac (-x) 0 (neg_nonpos.mpr hx.le)).intervalIntegrable_deriv.symm
    exact (by simpa [neg_zero, neg_neg] using h0.neg :
      IntervalIntegrable (-fun y ↦ deriv h (-y)) volume 0 x)
  have hh_neg_ftc : ∀ x : ℝ, 0 < x → |h_neg x - h_neg 0| ≤ ∫ y in (0 : ℝ)..x, |deriv h_neg y| :=
    fun x hx ↦ by
      have h_eq : deriv h_neg = fun y ↦ -deriv h (-y) := funext fun y ↦ deriv_comp_neg h y
      have h1 := (hh_ac (-x) 0 (neg_nonpos.mpr hx.le)).integral_deriv_eq_sub
      have h3 : ∫ y in (0 : ℝ)..x, |deriv h_neg y| = ∫ y in (-x)..(0 : ℝ), |deriv h y| := by
        simp_rw [h_eq, abs_neg]; simpa [neg_zero] using
          (intervalIntegral.integral_comp_neg (fun y ↦ |deriv h y|) (a := 0) (b := x))
      dsimp only [h_neg]; rw [neg_zero, abs_sub_comm, ← h1, h3]
      exact intervalIntegral.abs_integral_le_integral_abs (neg_nonpos.mpr hx.le)
  have hneg_half : ∫⁻ x in Iio 0, ENNReal.ofReal ((h x - h 0) ^ 2 * π x) ≤
      ENNReal.ofReal (2 * B_neg) * ∫⁻ y in Iio 0, ENNReal.ofReal (a y * deriv h y ^ 2 * π y) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio 0 = Ioi 0 := by ext x; simp
    rw [show ∫⁻ x in Iio 0, ENNReal.ofReal ((h x - h 0) ^ 2 * π x) =
        ∫⁻ x in Ioi 0, ENNReal.ofReal ((h_neg x - h_neg 0) ^ 2 * π_neg x) from by
        simpa [hpre, h_neg, π_neg] using ((Measure.measurePreserving_neg
          (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
            (Homeomorph.neg ℝ).measurableEmbedding
            (fun x ↦ ENNReal.ofReal ((h x - h 0) ^ 2 * π x)) (Iio 0)).symm,
      show ∫⁻ y in Iio 0, ENNReal.ofReal (a y * deriv h y ^ 2 * π y) =
          ∫⁻ y in Ioi 0, ENNReal.ofReal (a_neg y * deriv h_neg y ^ 2 * π_neg y) from by
        have heq1 := ((Measure.measurePreserving_neg
          (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
            (Homeomorph.neg ℝ).measurableEmbedding
            (fun y ↦ ENNReal.ofReal (a y * deriv h y ^ 2 * π y)) (Iio 0)).symm
        rw [hpre] at heq1; exact heq1.trans (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by
          simp only [a_neg, π_neg, h_neg, deriv_comp_neg, neg_sq])]
    exact lintegral_sub_zero_sq_mul_Ioi_le (hπ_cont.comp continuous_neg)
      (ha_cont.comp continuous_neg) (fun x ↦ hπ_pos (-x)) (fun x ↦ ha_pos (-x))
      hπ_neg_int.integrableOn hB_neg' hh_neg_int hh_neg_ftc
  have hsplit_union : ∀ f : ℝ → ℝ≥0∞, ∫⁻ x, f x = (∫⁻ x in Iio 0, f x) + ∫⁻ x in Ioi 0, f x :=
    fun f ↦ by rw [← setLIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)), lintegral_union
      measurableSet_Ici (Iio_disjoint_Ici le_rfl), setLIntegral_congr Ioi_ae_eq_Ici.symm]
  let C := 2 * max B_pos B_neg; have htot : ∫⁻ x, ENNReal.ofReal ((h x - h 0) ^ 2 * π x) ≤
      ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (a y * deriv h y ^ 2 * π y) := by
    have hCp := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_max_left B_pos B_neg) zero_le_two)
    have hCn := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (le_max_right B_pos B_neg) zero_le_two)
    rw [hsplit_union, hsplit_union (fun y ↦ ENNReal.ofReal (a y * deriv h y ^ 2 * π y)), mul_add]
    exact add_le_add (hneg_half.trans (mul_le_mul_left hCn _))
      (hpos_half.trans (mul_le_mul_left hCp _))
  have hrhs_eq : ∫⁻ y, ENNReal.ofReal (a y * deriv h y ^ 2 * π y) = ENNReal.ofReal (∫ y, a y *
      deriv h y ^ 2 * π y) := (ofReal_integral_eq_lintegral_ofReal hh_en (Eventually.of_forall
    fun y ↦ mul_nonneg (mul_nonneg (ha_pos y).le (sq_nonneg _)) (hπ_pos y).le)).symm
  have hC_nn : 0 ≤ C := by
    have hF1 := setIntegral_Ici_pos_of_cont
      hπ_cont hπ_pos hπ_int.integrableOn (t := (1 : ℝ)) zero_le_one
    have hI1 : 0 < ∫ y in (0 : ℝ)..1, 2 / (a y * π y) := intervalIntegral.integral_pos zero_lt_one
      (continuous_const.div (ha_cont.mul hπ_cont)
        fun y ↦ mul_ne_zero (ha_pos y).ne' (hπ_pos y).ne').continuousOn
      (fun y _ ↦ div_nonneg zero_le_two (mul_pos (ha_pos y) (hπ_pos y)).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, div_pos zero_lt_two (mul_pos (ha_pos 0) (hπ_pos 0))⟩
    have hBp_nn : 0 ≤ B_pos := (mul_pos hF1 hI1).le.trans (hB_pos 1 zero_lt_one)
    dsimp [C]; linarith [le_max_left B_pos B_neg]
  have hlint_mu : ∫⁻ x, ‖h x - h 0‖ₑ ^ 2 ∂μ = ∫⁻ x, ENNReal.ofReal ((h x - h 0) ^ 2 * π x) := by
    have hμ_eq : μ = volume.withDensity (ENNReal.ofReal ∘ π) := rfl
    rw [hμ_eq, lintegral_withDensity_eq_lintegral_mul volume (ENNReal.measurable_ofReal.comp
      hπ_cont.measurable) (Measurable.pow_const (Measurable.eNorm (hh_cont.measurable.sub_const
      (h 0))) 2)]
    exact lintegral_congr fun x ↦ by rw [Pi.mul_apply, Function.comp_apply, ← eNorm_pow,
      Real.eNorm_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (hπ_pos x).le, mul_comm]
  have hmem : MemLp h 2 μ := by
    have hsub : MemLp (fun x ↦ h x - h 0) 2 μ := (memLp_two_iff_integrable_sq (hh_cont.sub
      continuous_const).aestronglyMeasurable).2 ⟨((hh_cont.sub continuous_const).pow
      2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]; change ∫⁻ x, ‖(h x - h 0) ^ 2‖ₑ ∂μ < ⊤
      rw [lintegral_congr fun x ↦ eNorm_pow (h x - h 0) 2, hlint_mu]; exact htot.trans_lt (by
        rw [hrhs_eq, ← ENNReal.ofReal_mul hC_nn]; exact ENNReal.ofReal_lt_top)⟩
    exact (show h = _ from funext fun _ ↦ (sub_add_cancel _ _).symm) ▸ hsub.add (memLp_const _)
  refine ⟨hmem, ?_⟩; have hvar_eq : Var[h; μ] = Var[fun x ↦ h x - h 0; μ] :=
    (variance_sub_const hh_cont.aestronglyMeasurable (h 0)).symm
  have hsq_le : Var[fun x ↦ h x - h 0; μ] ≤ ∫ x, (h x - h 0) ^ 2 ∂μ :=
    variance_le_expectation_sq (μ := μ) (hh_cont.sub continuous_const).aestronglyMeasurable
  have hint_sq : ∫ x, (h x - h 0) ^ 2 ∂μ =
      (∫⁻ x, ENNReal.ofReal ((h x - h 0) ^ 2 * π x)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ (h x - h 0) ^ 2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hh_cont.sub continuous_const).aestronglyMeasurable.pow 2)]
    rw [show ∫⁻ x, ENNReal.ofReal ((h x - h 0) ^ 2) ∂μ = ∫⁻ x, ‖h x - h 0‖ₑ ^ 2 ∂μ from
      lintegral_congr fun x ↦ by rw [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow], hlint_mu]
  have hbound_real : (∫⁻ x, ENNReal.ofReal ((h x - h 0) ^ 2 * π x)).toReal ≤
      (4 * max B_pos B_neg / 2) * ∫ x, a x * deriv h x ^ 2 * π x := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (htot.trans_eq (by rw [hrhs_eq, ← ENNReal.ofReal_mul hC_nn]))
    have hI_nn : 0 ≤ ∫ x, a x * deriv h x ^ 2 * π x :=
      integral_nonneg fun x ↦ mul_nonneg (mul_nonneg (ha_pos x).le (sq_nonneg _)) (hπ_pos x).le
    rw [ENNReal.toReal_ofReal (mul_nonneg hC_nn hI_nn)] at h1
    exact h1.trans_eq (by dsimp [C]; ring)
  exact (hvar_eq.trans_le hsq_le).trans (hint_sq ▸ hbound_real)
/-- Specialization of `variance_le_muckenhouptPoincare` to an ergodic diffusion. -/
theorem variance_le_diffusionPoincareConst {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {hfn : ℝ → ℝ} (hh_ac : ∀ u v : ℝ, u ≤ v → AbsolutelyContinuousOnInterval hfn u v)
    (hh_en : Integrable (fun x ↦
      σ x ^ 2 * deriv hfn x ^ 2 * diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x) volume) :
    MemLp hfn 2 (diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)) ∧
      Var[hfn; diffusionInvariantMeasure b (fun y ↦ σ y ^ 2)] ≤
        (diffusionPoincareConst b (fun y ↦ σ y ^ 2) / 2) *
          ∫ x : ℝ, σ x ^ 2 * deriv hfn x ^ 2 *
            diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x := by
  have hmp := variance_le_muckenhouptPoincare (continuous_diffusionInvariantDensity h)
    h.continuous_a (diffusionInvariantDensity_pos h) h.a_pos
    (integrable_diffusionInvariantDensity h) (integral_diffusionInvariantDensity_eq_one h)
    (fun x hx ↦ diffusionMuckenhouptPos_le h hx) (fun x hx ↦ diffusionMuckenhouptNeg_le h hx)
    hh_ac hh_en
  exact ⟨hmp.1, hmp.2.trans_eq (by rw [diffusionPoincareConst_def])⟩
end MuckenhouptPoincareInequality
section AsymptoticVarianceFunctional
/-- Centered observable $\overline{f}(x) = f(x) - \pi(f)$ for `diffusionInvariantMeasure`. -/
noncomputable def diffusionCenteredObs (b a f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - ∫ y, f y ∂diffusionInvariantMeasure b a
lemma diffusionCenteredObs_def (b a f : ℝ → ℝ) :
    diffusionCenteredObs b a f = fun x ↦ f x - ∫ y, f y ∂diffusionInvariantMeasure b a := rfl
@[grind =] lemma diffusionCenteredObs_apply (b a f : ℝ → ℝ) (x : ℝ) :
    diffusionCenteredObs b a f x = f x - ∫ y, f y ∂diffusionInvariantMeasure b a := rfl
@[simp] lemma diffusionCenteredObs_zero (b a : ℝ → ℝ) :
    diffusionCenteredObs b a 0 = 0 := by ext x; simp [diffusionCenteredObs_apply]
/-- Centering preserves `IsBoundedMeasurable`. -/
lemma isBoundedMeasurable_diffusionCenteredObs (b a : ℝ → ℝ) {f : ℝ → ℝ}
    (hf : IsBoundedMeasurable f) : IsBoundedMeasurable (diffusionCenteredObs b a f) :=
  hf.sub (isBoundedMeasurable_const _)
/-- Mean-zero property $\int_{\mathbb{R}} \overline{f}(x)\,\pi(x)\,\mathrm{d}x = 0$. -/
lemma integral_diffusionCenteredObs_eq_zero {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) : ∫ x : ℝ, diffusionCenteredObs b
      (fun y ↦ σ y ^ 2) f x * diffusionInvariantDensity b (fun y ↦ σ y ^ 2) x = 0 := by
  have := isProbabilityMeasure_diffusionInvariantMeasure h
  rw [← integral_diffusionInvariantMeasure_eq h, diffusionCenteredObs_def, integral_sub
    hf.integrable_finite (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
/-- Tail integral $R_f(x) = \int_x^\infty \overline{f}(y)\,\pi(y)\,\mathrm{d}y$. -/
noncomputable def diffusionTailIntegral (b a f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Set.Ici x, diffusionCenteredObs b a f y * diffusionInvariantDensity b a y
lemma diffusionTailIntegral_def (b a f : ℝ → ℝ) : diffusionTailIntegral b a f =
    fun x ↦ ∫ y in Set.Ici x, diffusionCenteredObs b a f y * diffusionInvariantDensity b a y := rfl
@[grind =] lemma diffusionTailIntegral_apply (b a f : ℝ → ℝ) (x : ℝ) :
    diffusionTailIntegral b a f x =
      ∫ y in Set.Ici x, diffusionCenteredObs b a f y * diffusionInvariantDensity b a y := rfl
private lemma continuous_setIntegral_Ici {g : ℝ → ℝ} (hg : Integrable g volume) :
    Continuous (fun x ↦ ∫ y in Set.Ici x, g y) := by
  rw [show (fun x ↦ ∫ y in Set.Ici x, g y) =
      fun x ↦ (∫ y in Set.Ici (0 : ℝ), g y) - ∫ y in (0 : ℝ)..x, g y from funext fun x ↦ by
    linarith [intervalIntegral.integral_Ici_sub_Ici' hg.integrableOn hg.integrableOn
      (a := (0 : ℝ)) (b := x)]]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun _ _ ↦ hg.intervalIntegrable) 0)
private lemma integrable_centeredObs_mul_density {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) : Integrable (fun y ↦ diffusionCenteredObs b
      (fun z ↦ σ z ^ 2) f y * diffusionInvariantDensity b (fun z ↦ σ z ^ 2) y) volume := by
  rcases (isBoundedMeasurable_diffusionCenteredObs b (fun z ↦ σ z ^ 2) hf).exists_abs_le
    with ⟨M, hM⟩
  refine ((integrable_diffusionInvariantDensity h).const_mul M).mono'
    ((isBoundedMeasurable_diffusionCenteredObs b (fun z ↦ σ z ^ 2) hf).measurable.mul
      (continuous_diffusionInvariantDensity h).measurable).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffusionInvariantDensity_pos h y)]
  exact mul_le_mul_of_nonneg_right (hM y) (diffusionInvariantDensity_pos h y).le
/-- Tail-integral sign-flip $\int_x^\infty \overline{f}\pi = -\int_{-\infty}^x \overline{f}\pi$. -/
theorem diffusionTailIntegral_eq_neg_Iic {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (x : ℝ) :
    diffusionTailIntegral b (fun y ↦ σ y ^ 2) f x = -∫ y in Set.Iic x,
      diffusionCenteredObs b (fun y ↦ σ y ^ 2) f y *
        diffusionInvariantDensity b (fun y ↦ σ y ^ 2) y := by
  have hint := integrable_centeredObs_mul_density h hf
  linarith [show (∫ y in Set.Iic x, diffusionCenteredObs b (fun y ↦ σ y ^ 2) f y *
      diffusionInvariantDensity b (fun y ↦ σ y ^ 2) y) +
      diffusionTailIntegral b (fun y ↦ σ y ^ 2) f x = 0 by
    rw [diffusionTailIntegral_apply, setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn,
      integral_diffusionCenteredObs_eq_zero h hf]]
/-- Squared asymptotic variance
$\mathcal{V}_\pi(f)^2 = 4 \int_{\mathbb{R}} \frac{R_f(x)^2}{\ell(x)}\,\mathrm{d}x$. -/
noncomputable def diffusionAsympVarSq (b a f : ℝ → ℝ) : ℝ :=
  4 * ∫ x : ℝ, diffusionTailIntegral b a f x ^ 2 / diffusionFlux b a x
lemma diffusionAsympVarSq_def (b a f : ℝ → ℝ) : diffusionAsympVarSq b a f =
    4 * ∫ x : ℝ, diffusionTailIntegral b a f x ^ 2 / diffusionFlux b a x := rfl
/-- Asymptotic-variance seminorm $\mathcal{V}_\pi(f) = \sqrt{\mathcal{V}_\pi(f)^2}$. -/
noncomputable def diffusionAsympVar (b a f : ℝ → ℝ) : ℝ := Real.sqrt (diffusionAsympVarSq b a f)
lemma diffusionAsympVar_def (b a f : ℝ → ℝ) :
    diffusionAsympVar b a f = Real.sqrt (diffusionAsympVarSq b a f) := rfl
/-- Nonnegativity of `diffusionAsympVar`. -/
lemma diffusionAsympVar_nonneg (b a f : ℝ → ℝ) : 0 ≤ diffusionAsympVar b a f := Real.sqrt_nonneg _
@[simp] lemma diffusionAsympVar_zero (b a : ℝ → ℝ) : diffusionAsympVar b a 0 = 0 := by
  simp [diffusionAsympVar_def, diffusionAsympVarSq_def, diffusionTailIntegral_def]
private lemma continuous_diffusionTailIntegral {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) : Continuous (diffusionTailIntegral b
      (fun y ↦ σ y ^ 2) f) := continuous_setIntegral_Ici (integrable_centeredObs_mul_density h hf)
private lemma diffusionTailIntegral_smul (b a : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diffusionTailIntegral b a (c • f) x = c * diffusionTailIntegral b a f x := by
  have hsm : ∫ z, (c • f) z ∂diffusionInvariantMeasure b a =
      c * ∫ z, f z ∂diffusionInvariantMeasure b a := by rw [show (fun z ↦ (c • f) z) =
        fun z ↦ c * f z from funext fun z ↦ smul_eq_mul c (f z), integral_const_mul]
  rw [diffusionTailIntegral_apply, diffusionTailIntegral_apply, show (fun y ↦
    diffusionCenteredObs b a (c • f) y * diffusionInvariantDensity b a y) = fun y ↦
      c * (diffusionCenteredObs b a f y * diffusionInvariantDensity b a y) from funext fun y ↦ by
    rw [diffusionCenteredObs_apply, diffusionCenteredObs_apply, Pi.smul_apply, smul_eq_mul, hsm];
      ring, integral_const_mul]
private lemma diffusionTailIntegral_add {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f g : ℝ → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) (x : ℝ) :
    diffusionTailIntegral b (fun y ↦ σ y ^ 2) (f + g) x =
      diffusionTailIntegral b (fun y ↦ σ y ^ 2) f x +
        diffusionTailIntegral b (fun y ↦ σ y ^ 2) g x := by
  let a := fun y ↦ σ y ^ 2; have := isProbabilityMeasure_diffusionInvariantMeasure h
  have hadd := integral_add (μ := diffusionInvariantMeasure b a) hf.integrable_finite
    hg.integrable_finite
  rw [diffusionTailIntegral_apply, diffusionTailIntegral_apply, diffusionTailIntegral_apply,
    show (fun y ↦ diffusionCenteredObs b a (f + g) y * diffusionInvariantDensity b a y) = fun y ↦
      diffusionCenteredObs b a f y * diffusionInvariantDensity b a y +
        diffusionCenteredObs b a g y * diffusionInvariantDensity b a y from funext fun y ↦ by
      simp only [diffusionCenteredObs_apply, Pi.add_apply] at hadd ⊢; rw [hadd]; ring]
  exact integral_add (integrable_centeredObs_mul_density h hf).integrableOn
    (integrable_centeredObs_mul_density h hg).integrableOn
private lemma integrable_complCdf_sq_div_flux {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) :
    IntegrableOn (fun x ↦ diffusionComplCdf b (fun y ↦ σ y ^ 2) x ^ 2 /
      diffusionFlux b (fun y ↦ σ y ^ 2) x) (Ici 0) volume := by
  let a := fun y ↦ σ y ^ 2; let q := fun x ↦ diffusionComplCdf b a x ^ 2 / diffusionFlux b a x
  have hq_cont : Continuous q := ((continuous_setIntegral_Ici
    (integrable_diffusionInvariantDensity h)).pow 2).div (continuous_diffusionFlux h)
      fun x ↦ (diffusionFlux_pos h x).ne'
  rcases diffusionComplCdf_le_flux_div h with ⟨A, γ, σ_min, _, hγ, _, _, hratio⟩
  rcases diffusionComplCdf_le_exp h with ⟨A₁, γ₁, C₁, _, hγ₁, _, hexp⟩; let A₀ := max A A₁
  refine ((hq_cont.continuousOn.integrableOn_compact
    (isCompact_Icc : IsCompact (Icc 0 A₀))).union (by
    let M : ℝ := C₁ / (2 * γ * σ_min ^ 2) * Real.exp (2 * γ₁ * A₁)
    have hdom0 : IntegrableOn (fun x : ℝ ↦ M * Real.exp (-2 * γ₁ * x)) (Ioi A₀) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -2 * γ₁ < 0) A₀).const_mul M
    refine (hdom0.congr_set_ae Ioi_ae_eq_Ici.symm).mono' hq_cont.aestronglyMeasurable.restrict
      ((ae_restrict_mem measurableSet_Ici).mono fun x hx ↦ ?_)
    have hcompl_nn : 0 ≤ diffusionComplCdf b a x :=
      setIntegral_nonneg measurableSet_Ici fun y _ ↦ (diffusionInvariantDensity_pos h y).le
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (diffusionFlux_pos h x).le)]
    have hdiv : diffusionComplCdf b a x / diffusionFlux b a x ≤ 1 / (2 * γ * σ_min ^ 2) := by
      rw [div_le_iff₀ (diffusionFlux_pos h x)]
      simpa [a, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hratio ((le_max_left A A₁).trans hx)
    calc q x = diffusionComplCdf b a x * (diffusionComplCdf b a x / diffusionFlux b a x) := by
          dsimp [q]; ring
      _ ≤ (C₁ * Real.exp (-2 * γ₁ * (x - A₁))) * (1 / (2 * γ * σ_min ^ 2)) := mul_le_mul
          (hexp ((le_max_right A A₁).trans hx)) hdiv (div_nonneg hcompl_nn
          (diffusionFlux_pos h x).le) (mul_nonneg (by positivity) (Real.exp_pos _).le)
      _ = M * Real.exp (-2 * γ₁ * x) := by dsimp [M]; rw [show -2 * γ₁ * (x - A₁) =
          2 * γ₁ * A₁ + -2 * γ₁ * x by ring, Real.exp_add]; ring)).mono_set fun x hx ↦
    (le_total x A₀).elim (fun h1 ↦ Or.inl ⟨hx, h1⟩) Or.inr
private lemma abs_diffusionTailIntegral_le_right {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) {M : ℝ}
    (hM : ∀ y, |diffusionCenteredObs b (fun z ↦ σ z ^ 2) f y| ≤ M) (x : ℝ) :
    |diffusionTailIntegral b (fun y ↦ σ y ^ 2) f x| ≤
      M * diffusionComplCdf b (fun y ↦ σ y ^ 2) x := by
  rw [diffusionTailIntegral_apply, diffusionComplCdf_apply, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrable_centeredObs_mul_density h hf).integrableOn.norm
    ((integrable_diffusionInvariantDensity h).const_mul M).integrableOn measurableSet_Ici
    fun y _ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (diffusionInvariantDensity_pos h y)]
  exact mul_le_mul_of_nonneg_right (hM y) (diffusionInvariantDensity_pos h y).le
private lemma centeredObs_reflect {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (x : ℝ) :
    diffusionCenteredObs (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) (fun y ↦ f (-y)) x =
      diffusionCenteredObs b (fun y ↦ σ y ^ 2) f (-x) := by
  have hmean : ∫ y, f (-y) ∂diffusionInvariantMeasure (fun y ↦ -b (-y)) (fun y ↦ σ (-y) ^ 2) =
      ∫ y, f y ∂diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) := by
    rw [integral_diffusionInvariantMeasure_eq h.reflect, integral_diffusionInvariantMeasure_eq h]
    simp_rw [diffusionInvariantDensity_reflect]; exact integral_neg_eq_self
      (fun y ↦ f y * diffusionInvariantDensity b (fun z ↦ σ z ^ 2) y) volume
  rw [diffusionCenteredObs_apply, diffusionCenteredObs_apply, hmean]
private lemma tailIntegral_reflect {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) (y : ℝ) :
    diffusionTailIntegral (fun z ↦ -b (-z)) (fun z ↦ σ (-z) ^ 2) (fun z ↦ f (-z)) y =
      -diffusionTailIntegral b (fun z ↦ σ z ^ 2) f (-y) := by
  rw [diffusionTailIntegral_apply, diffusionTailIntegral_eq_neg_Iic h hf (-y)]
  simp_rw [centeredObs_reflect h, diffusionInvariantDensity_reflect]
  have hpre : (fun z : ℝ ↦ -z) ⁻¹' Iic (-y) = Ici y := by ext z; simp
  have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (Homeomorph.neg ℝ).measurableEmbedding (fun z ↦ diffusionCenteredObs b (fun w ↦ σ w ^ 2) f z *
      diffusionInvariantDensity b (fun w ↦ σ w ^ 2) z) (Iic (-y))
  rw [hpre] at h1; rw [h1, neg_neg]
private lemma integrableOn_tailSq_div_flux_Ici {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) : IntegrableOn (fun x ↦ diffusionTailIntegral b
      (fun y ↦ σ y ^ 2) f x ^ 2 / diffusionFlux b (fun y ↦ σ y ^ 2) x) (Ici 0) volume := by
  let a := fun y ↦ σ y ^ 2
  rcases (isBoundedMeasurable_diffusionCenteredObs b a hf).exists_abs_le with ⟨M, hM⟩
  have hcont : Continuous (fun x ↦ diffusionTailIntegral b a f x ^ 2 / diffusionFlux b a x) :=
    ((continuous_diffusionTailIntegral h hf).pow 2).div (continuous_diffusionFlux h)
      fun x ↦ (diffusionFlux_pos h x).ne'
  refine ((integrable_complCdf_sq_div_flux h).const_mul (M ^ 2)).mono'
    hcont.aestronglyMeasurable.restrict ((ae_restrict_mem measurableSet_Ici).mono fun x _ ↦ ?_)
  have hR := abs_diffusionTailIntegral_le_right h hf hM x
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (diffusionFlux_pos h x).le), ← sq_abs]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hR 2)
    (diffusionFlux_pos h x).le).trans_eq (by ring)
/-- Global integrability of $x \mapsto R_f(x)^2 / \ell(x)$ for bounded measurable observables. -/
theorem integrable_diffusionTailIntegral_sq_div_flux {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    Integrable (fun x : ℝ ↦ diffusionTailIntegral b (fun y ↦ σ y ^ 2) f x ^ 2 /
      diffusionFlux b (fun y ↦ σ y ^ 2) x) volume := by
  have hf' : IsBoundedMeasurable (fun x ↦ f (-x)) :=
    ⟨hf.measurable.comp continuous_neg.measurable, hf.exists_abs_le.imp fun M hM x ↦ hM (-x)⟩
  have hIic : IntegrableOn (fun x ↦ diffusionTailIntegral b (fun y ↦ σ y ^ 2) f x ^ 2 /
      diffusionFlux b (fun y ↦ σ y ^ 2) x) (Iic 0) volume := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, hpre]
    simpa only [Function.comp_def, tailIntegral_reflect h hf, diffusionFlux_reflect, neg_sq] using
      integrableOn_tailSq_div_flux_Ici h.reflect hf'
  rw [← integrableOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact hIic.union (integrableOn_tailSq_div_flux_Ici h hf)
/-- Positive homogeneity $\mathcal{V}_\pi(c f) = |c|\,\mathcal{V}_\pi(f)$ for arbitrary
$b, a, f : \mathbb{R} \to \mathbb{R}$ and $c \in \mathbb{R}$. -/
theorem diffusionAsympVar_smul (b a : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    diffusionAsympVar b a (c • f) = |c| * diffusionAsympVar b a f := by
  rw [diffusionAsympVar_def, diffusionAsympVar_def, diffusionAsympVarSq_def,
    diffusionAsympVarSq_def, show (fun x ↦ diffusionTailIntegral b a (c • f) x ^ 2 /
      diffusionFlux b a x) = fun x ↦ c ^ 2 * (diffusionTailIntegral b a f x ^ 2 /
      diffusionFlux b a x) from funext fun x ↦ by rw [diffusionTailIntegral_smul b a c f x]; ring,
    integral_const_mul, show 4 * (c ^ 2 * ∫ x, diffusionTailIntegral b a f x ^ 2 /
      diffusionFlux b a x) = c ^ 2 * (4 * ∫ x, diffusionTailIntegral b a f x ^ 2 /
      diffusionFlux b a x) by ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
/-- Subadditivity $\mathcal{V}_\pi(f + g) \le \mathcal{V}_\pi(f) + \mathcal{V}_\pi(g)$. -/
theorem diffusionAsympVar_add_le {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ) {f g : ℝ → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    diffusionAsympVar b (fun y ↦ σ y ^ 2) (f + g) ≤
      diffusionAsympVar b (fun y ↦ σ y ^ 2) f + diffusionAsympVar b (fun y ↦ σ y ^ 2) g := by
  let a := fun y ↦ σ y ^ 2; let φ : (ℝ → ℝ) → ℝ → ℝ :=
    fun u x ↦ 2 * diffusionTailIntegral b a u x / Real.sqrt (diffusionFlux b a x)
  have hprep : ∀ u, IsBoundedMeasurable u → MemLp (φ u) 2 volume ∧
      diffusionAsympVar b a u = Real.sqrt (∫ x, φ u x ^ 2) := fun u hu ↦ by
    have hcont : Continuous (φ u) := (continuous_const.mul
      (continuous_diffusionTailIntegral h hu)).div (continuous_diffusionFlux h).sqrt
      fun x ↦ (Real.sqrt_pos.mpr (diffusionFlux_pos h x)).ne'
    have hsq : ∀ x, φ u x ^ 2 = 4 * (diffusionTailIntegral b a u x ^ 2 / diffusionFlux b a x) :=
      fun x ↦ by dsimp [φ]; rw [div_pow, mul_pow, Real.sq_sqrt (diffusionFlux_pos h x).le]; ring
    refine ⟨(memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).2 (by
      simp_rw [hsq]; exact (integrable_diffusionTailIntegral_sq_div_flux h hu).const_mul 4), ?_⟩
    rw [diffusionAsympVar_def, diffusionAsympVarSq_def]; simp_rw [hsq, integral_const_mul]
  obtain ⟨hφ_mem, hV_f⟩ := hprep f hf; obtain ⟨hψ_mem, hV_g⟩ := hprep g hg
  have hV_fg : diffusionAsympVar b a (f + g) = Real.sqrt (∫ x, (φ f x + φ g x) ^ 2) := by
    rw [(hprep (f + g) (hf.add hg)).2]; congr 2; ext x
    dsimp [φ]; rw [diffusionTailIntegral_add h hf hg x]; ring
  rw [hV_f, hV_g, hV_fg, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hquad : ∫ x, (φ f x + φ g x) ^ 2 =
      (∫ x, φ f x ^ 2) + 2 * (∫ x, φ f x * φ g x) + ∫ x, φ g x ^ 2 := by
    have h1 := integral_add hφ_mem.integrable_sq ((hφ_mem.integrable_mul hψ_mem).const_mul 2)
    have h2 := integral_add (hφ_mem.integrable_sq.add ((hφ_mem.integrable_mul hψ_mem).const_mul 2))
      hψ_mem.integrable_sq; simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul] at h1 h2
    rw [show (fun x ↦ (φ f x + φ g x) ^ 2) = fun x ↦
      (φ f x ^ 2 + 2 * (φ f x * φ g x)) + φ g x ^ 2 from funext fun x ↦ by ring]
    exact h2.trans (by rw [h1])
  have hmul_le : ∫ x, φ f x * φ g x ≤ Real.sqrt (∫ x, φ f x ^ 2) * Real.sqrt (∫ x, φ g x ^ 2) :=
    (Real.le_sqrt_of_sq_le
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hφ_mem hψ_mem)).trans_eq
      (Real.sqrt_mul (integral_nonneg fun x ↦ sq_nonneg (φ f x)) _)
  rw [hquad, add_sq, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; nlinarith
private lemma integral_centeredObs_mul_potential_pos {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    let a := fun y ↦ σ y ^ 2
    let u : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, diffusionTailIntegral b a f y / diffusionFlux b a y
    IntegrableOn (fun x ↦ diffusionCenteredObs b a f x * u x * diffusionInvariantDensity b a x)
        (Ioi 0) volume ∧
      ∫ x in Ioi 0, diffusionCenteredObs b a f x * u x * diffusionInvariantDensity b a x =
        ∫ y in Ioi 0, diffusionTailIntegral b a f y ^ 2 / diffusionFlux b a y := by
  intro a u; let π := diffusionInvariantDensity b a; let ℓ := diffusionFlux b a
  let fbar := diffusionCenteredObs b a f; let R := diffusionTailIntegral b a f
  rcases (isBoundedMeasurable_diffusionCenteredObs b a hf).exists_abs_le with ⟨M, hM⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0); let μ₀ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then fbar p.1 * π p.1 * (R p.2 / ℓ p.2) else 0
  have hK_meas : Measurable K := Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    ((((isBoundedMeasurable_diffusionCenteredObs b a hf).measurable.comp measurable_fst).mul
      ((continuous_diffusionInvariantDensity h).measurable.comp measurable_fst)).mul
      (((continuous_diffusionTailIntegral h hf).measurable.comp measurable_snd).div
        ((continuous_diffusionFlux h).measurable.comp measurable_snd))) measurable_const
  have hK_int : Integrable K (μ₀.prod μ₀) := by
    refine ⟨hK_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hK_meas.eNorm.aemeasurable,
      lintegral_lintegral_swap hK_meas.eNorm.aemeasurable]
    have hinner : ∀ y ∈ Ioi (0 : ℝ), ∫⁻ x in Ioi 0, ‖K (x, y)‖ₑ ≤
        ENNReal.ofReal (M ^ 2 * (diffusionComplCdf b a y ^ 2 / ℓ y)) := fun y _ ↦ by
      rw [show (fun x ↦ ‖K (x, y)‖ₑ) = (Ici y).indicator (fun x ↦
          ENNReal.ofReal (|fbar x| * π x) * ENNReal.ofReal (|R y| / ℓ y)) from funext fun x ↦ by
        by_cases hle : y ≤ x
        · simp only [K, hle, ↓reduceIte, indicator_of_mem (mem_Ici.mpr hle)]
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_div,
            abs_of_pos (diffusionInvariantDensity_pos h x), abs_of_pos (diffusionFlux_pos h y),
            ENNReal.ofReal_mul (mul_nonneg (abs_nonneg _) (diffusionInvariantDensity_pos h x).le)]
        · simp [K, hle], lintegral_indicator measurableSet_Ici,
        Measure.restrict_restrict measurableSet_Ici, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hx_int : ∫⁻ x in Ici y ∩ Ioi 0, ENNReal.ofReal (|fbar x| * π x) ≤
          ENNReal.ofReal (M * diffusionComplCdf b a y) :=
        (lintegral_mono_set inter_subset_left).trans (by
          have hdom : IntegrableOn (fun x ↦ |fbar x| * π x) (Ici y) volume :=
            (integrable_centeredObs_mul_density h hf).norm.integrableOn.congr_fun (fun x _ ↦ by
              dsimp [fbar, π]; change |fbar x * π x| = |fbar x| * π x
              rw [abs_mul, abs_of_pos (diffusionInvariantDensity_pos h x)]) measurableSet_Ici
          rw [← ofReal_integral_eq_lintegral_ofReal hdom (Eventually.of_forall fun x ↦
            mul_nonneg (abs_nonneg _) (diffusionInvariantDensity_pos h x).le)]
          exact ENNReal.ofReal_le_ofReal (by
            rw [diffusionComplCdf_apply, ← integral_const_mul]
            exact setIntegral_mono_on hdom ((integrable_diffusionInvariantDensity h).const_mul
              M).integrableOn measurableSet_Ici fun x _ ↦
                mul_le_mul_of_nonneg_right (hM x) (diffusionInvariantDensity_pos h x).le))
      have h1 : ENNReal.ofReal (|R y| / ℓ y) ≤ ENNReal.ofReal (M * diffusionComplCdf b a y / ℓ y) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
          (abs_diffusionTailIntegral_le_right h hf hM y) (diffusionFlux_pos h y).le)
      exact (mul_le_mul' hx_int h1).trans_eq (by
        have hcompl_nn : 0 ≤ diffusionComplCdf b a y :=
          setIntegral_nonneg measurableSet_Ici fun _ _ ↦ (diffusionInvariantDensity_pos h _).le
        rw [← ENNReal.ofReal_mul (mul_nonneg hM0 hcompl_nn)]; congr 1; ring)
    refine (setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hinner)).trans_lt ?_
    have hion :=
      ((integrable_complCdf_sq_div_flux h).mono_set Ioi_subset_Ici_self).const_mul (M ^ 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hion (Eventually.of_forall fun y ↦
      mul_nonneg (sq_nonneg M) (div_nonneg (sq_nonneg _) (diffusionFlux_pos h y).le))]
    exact ENNReal.ofReal_lt_top
  have hrow : ∀ x ∈ Ioi (0 : ℝ), ∫ y in Ioi 0, K (x, y) = fbar x * u x * π x := fun x hx ↦ by
    rw [show (fun y ↦ K (x, y)) = (Iic x).indicator (fun y ↦ (fbar x * π x) * (R y / ℓ y)) from
        funext fun y ↦ by by_cases hle : y ≤ x <;> simp [K, hle],
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, integral_const_mul,
      ← intervalIntegral.integral_of_le (mem_Ioi.mp hx).le]; dsimp [u]; ring
  have hcol : ∀ y ∈ Ioi (0 : ℝ), ∫ x in Ioi 0, K (x, y) = R y ^ 2 / ℓ y := fun y hy ↦ by
    rw [show (fun x ↦ K (x, y)) = (Ici y).indicator (fun x ↦ (fbar x * π x) * (R y / ℓ y)) from
        funext fun x ↦ by by_cases hle : y ≤ x <;> simp [K, hle],
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      inter_eq_left.mpr (fun z hz ↦ (mem_Ioi.mp hy).trans_le hz), integral_mul_const]
    dsimp [R, diffusionTailIntegral]; ring
  refine ⟨hK_int.integral_prod_left.congr (ae_restrict_of_forall_mem measurableSet_Ioi hrow), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hrow, integral_integral_swap hK_int]
  exact setIntegral_congr_fun measurableSet_Ioi hcol
private lemma integral_centeredObs_mul_potential_neg {b σ : ℝ → ℝ}
    (h : IsErgodicDiffusionCoeff b σ) {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) :
    let a := fun y ↦ σ y ^ 2
    let u : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, diffusionTailIntegral b a f y / diffusionFlux b a y
    IntegrableOn (fun x ↦ diffusionCenteredObs b a f x * u x * diffusionInvariantDensity b a x)
        (Iio 0) volume ∧
      ∫ x in Iio 0, diffusionCenteredObs b a f x * u x * diffusionInvariantDensity b a x =
        ∫ y in Iio 0, diffusionTailIntegral b a f y ^ 2 / diffusionFlux b a y := by
  intro a u; let b' := fun y ↦ -b (-y); let a' := fun y ↦ σ (-y) ^ 2; let f' := fun y ↦ f (-y)
  have hf' : IsBoundedMeasurable f' :=
    ⟨hf.measurable.comp continuous_neg.measurable, hf.exists_abs_le.imp fun M hM x ↦ hM (-x)⟩
  have hu : ∀ x, (∫ y in (0 : ℝ)..x, diffusionTailIntegral b' a' f' y / diffusionFlux b' a' y) =
      u (-x) := fun x ↦ by
    simp_rw [show ∀ y, diffusionTailIntegral b' a' f' y = -diffusionTailIntegral b a f (-y) from
      fun y ↦ tailIntegral_reflect h hf y, show ∀ y, diffusionFlux b' a' y = diffusionFlux b a (-y)
      from fun y ↦ diffusionFlux_reflect b σ y, neg_div, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_neg (fun y ↦ diffusionTailIntegral b a f y /
      diffusionFlux b a y), neg_zero, intervalIntegral.integral_symm 0 (-x), neg_neg]
  obtain ⟨hint_pos, heq_pos⟩ := integral_centeredObs_mul_potential_pos h.reflect hf'
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
  have heq_int : (fun x ↦ diffusionCenteredObs b a f (-x) * u (-x) *
      diffusionInvariantDensity b a (-x)) = fun x ↦ diffusionCenteredObs b' a' f' x *
        (∫ y in (0 : ℝ)..x, diffusionTailIntegral b' a' f' y / diffusionFlux b' a' y) *
        diffusionInvariantDensity b' a' x := by
    ext x; rw [centeredObs_reflect h, hu, diffusionInvariantDensity_reflect]
  refine ⟨?_, ?_⟩
  · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding, hpre]
    change IntegrableOn (fun x ↦ diffusionCenteredObs b a f (-x) * u (-x) *
      diffusionInvariantDensity b a (-x)) (Ioi 0) volume; rw [heq_int]; exact hint_pos
  · have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun x ↦ diffusionCenteredObs b a f x * u x *
        diffusionInvariantDensity b a x) (Iio 0)
    have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun y ↦ diffusionTailIntegral b a f y ^ 2 /
        diffusionFlux b a y) (Iio 0)
    rw [hpre] at h1 h2; rw [← h1, ← h2, heq_int, heq_pos]; exact setIntegral_congr_fun
      measurableSet_Ioi fun y _ ↦ by rw [tailIntegral_reflect h hf, diffusionFlux_reflect, neg_sq]
/-- **Asymptotic variance domination by Poincaré constant**:
$\mathcal{V}_\pi(f)^2 \le 2\,C_P \int_{\mathbb{R}} \overline{f}(x)^2\,\mathrm{d}\pi(x)$. -/
theorem diffusionAsympVarSq_le_two_mul_poincare {b σ : ℝ → ℝ} (h : IsErgodicDiffusionCoeff b σ)
    {f : ℝ → ℝ} (hf : IsBoundedMeasurable f) : diffusionAsympVarSq b (fun y ↦ σ y ^ 2) f ≤
      2 * diffusionPoincareConst b (fun y ↦ σ y ^ 2) * ∫ x : ℝ, diffusionCenteredObs b
        (fun y ↦ σ y ^ 2) f x ^ 2 ∂diffusionInvariantMeasure b (fun y ↦ σ y ^ 2) := by
  let a := fun y ↦ σ y ^ 2; let π := diffusionInvariantDensity b a; let ℓ := diffusionFlux b a
  let fbar := diffusionCenteredObs b a f; let R := diffusionTailIntegral b a f
  let u : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, R y / ℓ y
  have hq_cont : Continuous (fun y ↦ R y / ℓ y) := (continuous_diffusionTailIntegral h hf).div
    (continuous_diffusionFlux h) fun y ↦ (diffusionFlux_pos h y).ne'
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (R x / ℓ x) x :=
    fun x ↦ (hq_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hu_c1 : ContDiff ℝ 1 u := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hu_deriv x).differentiableAt, by simp, ?_⟩
    rw [show deriv u = fun x ↦ R x / ℓ x from funext fun x ↦ (hu_deriv x).deriv]
    exact contDiff_zero.mpr hq_cont
  have hu_en_eq : (fun x ↦ a x * deriv u x ^ 2 * π x) = fun x ↦ R x ^ 2 / ℓ x := by
    ext x; rw [(hu_deriv x).deriv]; dsimp only [ℓ, π, diffusionFlux]
    field_simp [(h.a_pos x).ne', (diffusionInvariantDensity_pos h x).ne']
  obtain ⟨hu_mem, hpoinc⟩ := variance_le_diffusionPoincareConst h
    (fun _ _ _ ↦ hu_c1.contDiffOn.absolutelyContinuousOnInterval)
    (by rw [hu_en_eq]; exact integrable_diffusionTailIntegral_sq_div_flux h hf)
  rw [hu_en_eq] at hpoinc; obtain ⟨hpos_int, hpos_eq⟩ := integral_centeredObs_mul_potential_pos h hf
  obtain ⟨hneg_int, hneg_eq⟩ := integral_centeredObs_mul_potential_neg h hf
  have hprod_eq : ∫ x : ℝ, fbar x * u x * π x = ∫ y : ℝ, R y ^ 2 / ℓ y := by
    have hint := integrable_diffusionTailIntegral_sq_div_flux h hf
    have h2 := intervalIntegral.integral_Iio_add_Ici hint.integrableOn hint.integrableOn (b := 0)
    rw [show ∫ x, fbar x * u x * π x = (∫ x in Iio 0, fbar x * u x * π x) +
        ∫ x in Ioi 0, fbar x * u x * π x by rw [← intervalIntegral.integral_Iio_add_Ici hneg_int
          (hpos_int.congr_set_ae Ioi_ae_eq_Ici.symm), setIntegral_congr_set Ioi_ae_eq_Ici.symm],
      hneg_eq, hpos_eq, ← h2, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have := isProbabilityMeasure_diffusionInvariantMeasure h; let μ := diffusionInvariantMeasure b a
  have hfbar_bm := isBoundedMeasurable_diffusionCenteredObs b a hf
  rcases hfbar_bm.exists_abs_le with ⟨M, hM⟩; have hfbar_mem : MemLp fbar 2 μ := memLp_of_bounded
    (Eventually.of_forall fun x ↦ by rw [mem_Icc]; exact abs_le.mp (hM x))
    hfbar_bm.measurable.aestronglyMeasurable 2
  have hinner_eq : ∫ x, fbar x * (u x - ∫ y, u y ∂μ) ∂μ = ∫ y, R y ^ 2 / ℓ y := by
    have hint1 : Integrable (fun x ↦ fbar x * u x) μ := hfbar_mem.integrable_mul hu_mem
    have hint2 : Integrable (fun x ↦ (∫ y, u y ∂μ) * fbar x) μ :=
      (hfbar_mem.integrable one_le_two).const_mul _
    rw [show (fun x ↦ fbar x * (u x - ∫ y, u y ∂μ)) = fun x ↦ fbar x * u x -
        (∫ y, u y ∂μ) * fbar x from funext fun x ↦ by ring,
      integral_sub hint1 hint2, integral_const_mul, integral_diffusionInvariantMeasure_eq h fbar,
      integral_diffusionCenteredObs_eq_zero h hf, mul_zero, sub_zero,
      integral_diffusionInvariantMeasure_eq h (fun x ↦ fbar x * u x)]
    simp_rw [mul_assoc]; rw [← hprod_eq]; congr 1; ext x; ring
  have hu_cent_mem : MemLp (fun x ↦ u x - ∫ y, u y ∂μ) 2 μ := hu_mem.sub (memLp_const _)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hfbar_mem hu_cent_mem
  rw [hinner_eq, (variance_eq_integral hu_mem.aemeasurable).symm] at hcs
  let Vsq := diffusionAsympVarSq b a f; have hV_nn : 0 ≤ Vsq := mul_nonneg (by norm_num)
    (integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (diffusionFlux_pos h x).le)
  have hcs' : (Vsq / 4) ^ 2 ≤ (∫ x, fbar x ^ 2 ∂μ) * (diffusionPoincareConst b a / 2 *
      (Vsq / 4)) := by
    have hV4 : ∫ y, R y ^ 2 / ℓ y = Vsq / 4 := by dsimp [Vsq, diffusionAsympVarSq]; ring
    rw [hV4] at hcs hpoinc; exact hcs.trans (mul_le_mul_of_nonneg_left hpoinc
      (integral_nonneg fun _ ↦ sq_nonneg _))
  change Vsq ≤ 2 * diffusionPoincareConst b a * ∫ x, fbar x ^ 2 ∂μ
  rcases eq_or_lt_of_le hV_nn with h0 | hpos
  · rw [← h0]; exact mul_nonneg (mul_nonneg zero_le_two (diffusionPoincareConst_nonneg b a))
      (integral_nonneg fun _ ↦ sq_nonneg _)
  · rw [sq, ← mul_assoc] at hcs'
    linarith [le_of_mul_le_mul_right hcs' (div_pos hpos (by norm_num))]
/-- Concrete benchmark: 1D Ornstein–Uhlenbeck coefficients `b x = -x`, `σ x = √2`. -/
theorem isErgodicDiffusionCoeff_ou : IsErgodicDiffusionCoeff (fun x : ℝ ↦ -x)
    (fun _ : ℝ ↦ Real.sqrt 2) := by
  refine ⟨⟨1, 0, LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq],
    LipschitzWith.const _⟩, ⟨Real.sqrt 2, Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, le_rfl,
    fun _ ↦ by rw [abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]; exact ⟨le_rfl, le_rfl⟩⟩,
    ⟨1, 1 / 2, zero_lt_one, by norm_num, fun x hx ↦ ?_⟩⟩
  rw [Real.sq_sqrt zero_le_two]; have hsign : Real.sign x * x = |x| := by
    rcases lt_trichotomy x 0 with hn | rfl | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · simp at hx; linarith
    · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]
  linarith [show -x / 2 * Real.sign x = -|x| / 2 by rw [← hsign]; ring]
/-- Invariant measure of standard 1D OU diffusion (`b x = -x`, `σ x = √2`) is `gaussianReal 0 1`. -/
theorem diffusionInvariantMeasure_ou_eq_gaussianReal :
    diffusionInvariantMeasure (fun x : ℝ ↦ -x) (fun _ : ℝ ↦ Real.sqrt 2 ^ 2) =
      gaussianReal 0 1 := by
  have ha : (fun _ : ℝ ↦ Real.sqrt 2 ^ 2) = fun _ ↦ (2 : ℝ) :=
    funext fun _ ↦ Real.sq_sqrt zero_le_two
  have hG : ∀ x : ℝ, diffusionPotentialG (fun y ↦ -y) (fun _ ↦ (2 : ℝ)) x = -x ^ 2 / 2 :=
    fun x ↦ by rw [diffusionPotentialG_apply]; simp_rw [show ∀ y : ℝ, 2 * (-y) / 2 = -y by
      intro y; ring]; rw [intervalIntegral.integral_neg, integral_id]; ring
  have hZ : diffusionInvariantZ (fun y ↦ -y) (fun _ ↦ (2 : ℝ)) = Real.sqrt (2 * Real.pi) / 2 := by
    rw [diffusionInvariantZ_def]; simp_rw [hG, div_eq_mul_inv (Real.exp _), integral_mul_const]
    rw [show (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) = fun x ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) from
      funext fun x ↦ by congr 1; ring, integral_gaussian (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, div_eq_mul_inv]
  have hπ : ∀ x : ℝ, diffusionInvariantDensity (fun y ↦ -y) (fun _ ↦ (2 : ℝ)) x =
      gaussianPDFReal 0 1 x := fun x ↦ by
    rw [diffusionInvariantDensity_apply, hG, hZ, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [show Real.sqrt (2 * Real.pi) / 2 * 2 = Real.sqrt (2 * Real.pi) by ring, div_eq_inv_mul]
  rw [ha, diffusionInvariantMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]
  congr 1; ext x; exact congrArg ENNReal.ofReal (hπ x)
/-- Negative witness: 1D Brownian motion (`b = 0`, `σ = 1`) is not ergodic. -/
theorem not_isErgodicDiffusionCoeff_zero_drift : ¬ IsErgodicDiffusionCoeff (0 : ℝ → ℝ)
    (fun _ : ℝ ↦ 1) := by
  rintro ⟨_, _, A, γ, hA, hγ, hdiss⟩
  have h1 := hdiss A (by rw [abs_of_pos hA]); simp only [Pi.zero_apply, zero_div, zero_mul] at h1
  linarith
end AsymptoticVarianceFunctional
end ProbabilityTheory
