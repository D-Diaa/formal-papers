/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LinearCanonicalTransform.TwoDim
public import PaperLib.Analysis.LinearCanonicalTransform.OffsetConvolution
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.Convolution.Young
import Mathlib.Analysis.Fourier.Convolution

/-!
# Convolution and Product Theorems for the Two-Dimensional Complex LCT

This module develops the separable chirp-weighted convolution and product theorems for the
two-dimensional complex Linear Canonical Transform (`MeasureTheory.lct2D` and
`MeasureTheory.lct2DLIE`) parameterized by matrices `A₁ A₂ : SL(2, ℝ)` on `ℝ × ℝ`, together with
symplectic chirp-absorbing matrix transformations eliminating output and input quadratic chirps.

* **1D convolution weight (`MeasureTheory.lctConvWeight1D`)**:
  `lctConvWeight1D A x τ = lctNormConst (A 0 1) * exp(i τ (τ - x) A 0 0 / A 0 1)`,
  satisfying constant modulus `(2π |A 0 1|)^{-1/2}` when `A 0 1 ≠ 0`, continuity, and the
  inverse-matrix identity `lctConvWeight1D A⁻¹ u τ = star (lctNormConst (A 0 1)) *`
  `exp(i A 1 1 * τ * (u - τ) / A 0 1)`.
* **2D separable LCT convolution (`MeasureTheory.lct2DConv`)**:
  `lct2DConv A₁ A₂ f g w =`
  `∫ p, lctConvWeight1D A₁ w.1 p.1 * f p * g (w - p) * lctConvWeight1D A₂ w.2 p.2`.
  We establish commutativity, linearity, `L¹ × L¹ → L¹` closure, `L^p × L¹ → L^p` Young
  boundedness for all `1 ≤ p ≤ ⊤` via `MeasureTheory.eLpNorm_convolution_le`, the pointwise
  `L¹ × L¹` convolution theorem, and the `L² × L¹ → L²` convolution theorem for `lct2DLIE`.
* **Dual convolution and 2D LCT product theorem (`lct2DConv A₁⁻¹ A₂⁻¹`)**:
  for `U, V ∈ L²(ℝ × ℝ, ℂ)`, the dual convolution integrand is integrable at every `w : ℝ × ℝ`,
  and for all `u, v ∈ L²(ℝ × ℝ, ℂ)` (and on `L¹ ∩ L²`),
  `lct2D A₁ A₂ (fun p ↦ u p * v p * exp(i (a₁ p₁² / (2b₁) + a₂ p₂² / (2b₂)))) w =`
  `lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ _ _ (hu.toLp u)) (lct2DLIE A₁ A₂ _ _ (hv.toLp v)) w`.
* **Symplectic chirp-absorbing matrices**: `MeasureTheory.lctConvTildeMat`,
  `MeasureTheory.lctProdBreveMat`, `MeasureTheory.lctFilterHatMat`, and
  `MeasureTheory.lctMirrorCheckMat` in `SL(2, ℝ)`, yielding chirp-free 2D LCT convolution and
  product theorems, illustrated on nonzero 2D Gaussians.
-/

public section

noncomputable section

open Filter Matrix SchwartzMap
open scoped Convolution ENNReal FourierTransform InnerProductSpace MatrixGroups NNReal Real
  Topology

namespace MeasureTheory

open scoped LCT2D

/-! ### Private helpers and product-measure invariance -/

local instance instIsAddLeftInvariantProdReal :
    (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

local instance instIsNegInvariantProdReal :
    (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
  constructor; rw [Measure.neg_def, Measure.volume_eq_prod]
  change Measure.map (Prod.map Neg.neg Neg.neg) (volume.prod volume) = volume.prod volume
  rw [← Measure.map_prod_map volume volume measurable_neg measurable_neg,
    Measure.map_neg_eq_self volume]

section Helpers

private lemma sl2_det_identity' (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]

private lemma sl2_inv_zero_zero' (A : SL(2, ℝ)) : (A⁻¹ : SL(2, ℝ)) 0 0 = A 1 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma sl2_inv_zero_one' (A : SL(2, ℝ)) : (A⁻¹ : SL(2, ℝ)) 0 1 = -A 0 1 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma norm_exp_neg_real_mul_I (r : ℝ) : ‖Complex.exp (-((r : ℂ) * Complex.I))‖ = 1 := by
  rw [show -((r : ℂ) * Complex.I) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma enorm_exp_neg_real_mul_I (r : ℝ) : ‖Complex.exp (-((r : ℂ) * Complex.I))‖ₑ = 1 := by
  rw [← ofReal_norm, norm_exp_neg_real_mul_I, ENNReal.ofReal_one]

private lemma exp_neg_mul_exp (r : ℝ) :
    Complex.exp (-((r : ℂ) * Complex.I)) * Complex.exp ((r : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma exp_neg_quad_quarter_sq (A₁ A₂ : SL(2, ℝ)) (w : ℝ × ℝ) :
    Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma continuous_lctKernel1D_fst' (A : SL(2, ℝ)) (u : ℝ) :
    Continuous (fun x : ℝ ↦ lctKernel1D A x u) := by simp only [lctKernel1D_def]; fun_prop

private lemma finrank_withLp_prod_real' : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma two_pi_rpow_neg_two' : (2 * π) ^ (-((2 : ℕ) : ℝ) / 2) = (2 * π)⁻¹ := by
  rw [Nat.cast_ofNat, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]

private lemma lctNormConst_mul_inv_two_pi_mul_abs' {b : ℝ} (hb : b ≠ 0) :
    lctNormConst b * ((2 * π * |b| : ℝ) : ℂ)⁻¹ =
      star (lctNormConst b) * (lctNormConst b * lctNormConst b) := by
  have hsq : star (lctNormConst b) * lctNormConst b = ((2 * π * |b| : ℝ) : ℂ)⁻¹ := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      norm_lctNormConst hb, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv]
  rw [← hsq]; ring

private lemma integral_withLp_prod_real' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : ℝ × ℝ → G) : ∫ p : WithLp 2 (ℝ × ℝ), g (WithLp.ofLp p) = ∫ p : ℝ × ℝ, g p :=
  (WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integral_comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding g

private lemma integrable_withLp_prod_real' {g : ℝ × ℝ → ℂ} (hg : Integrable g volume) :
    Integrable (fun p : WithLp 2 (ℝ × ℝ) ↦ g (p.fst, p.snd)) volume :=
  ((WithLp.volume_preserving_ofLp (U := ℝ) (V := ℝ)).integrable_comp_emb
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph.measurableEmbedding).mpr hg

private lemma lp2_eq_of_schwartz2D'' {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {T₁ T₂ : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Y}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ φ : 𝓢(ℝ × ℝ, ℂ), T₁ (φ.toLp 2) = T₂ (φ.toLp 2))
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : T₁ f = T₂ f :=
  (SchwartzMap.denseRange_toLpCLM (E := ℝ × ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) heq

private lemma continuous_of_lipschitz' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (K : ℝ) (hK : 0 ≤ K) (h : ∀ x y, dist (f x) (f y) ≤ K * dist x y) :
    Continuous f := by
  rw [Metric.continuous_iff]; intro x₀ ε hε
  refine ⟨ε / (K + 1), by positivity, fun x hx ↦ (h x x₀).trans_lt ?_⟩
  calc K * dist x x₀ = dist x x₀ * K := mul_comm _ _
    _ < (ε / (K + 1)) * (K + 1) := mul_lt_mul' hx.le (lt_add_one K) hK (by positivity)
    _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma norm_integral_mul_le_two_prod {f g : ℝ × ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ‖∫ p : ℝ × ℝ, f p * g p‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hint : Integrable (f * g) volume := memLp_one_iff_integrable.mp (hf.mul hg)
  calc ‖∫ p : ℝ × ℝ, f p * g p‖ ≤ ∫ p : ℝ × ℝ, ‖f p * g p‖ := norm_integral_le_integral_norm _
    _ = (eLpNorm (f * g) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm hint,
          ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]; rfl
    _ ≤ (eLpNorm f 2 volume * eLpNorm g 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) (by
          simpa only [smul_eq_mul] using eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := f) (f := g)
            (p := 2) (q := 2) (r := 1) zero_lt_one)
    _ = (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := ENNReal.toReal_mul

private lemma map_prod_smul_volume' {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    Measure.map (Prod.map (fun x : ℝ ↦ c₁⁻¹ • x) (fun y : ℝ ↦ c₂⁻¹ • y))
      (volume : Measure (ℝ × ℝ)) = ENNReal.ofReal (|c₁| * |c₂|) • volume := by
  have hm (c : ℝ) (hc : c ≠ 0) :
      Measure.map (fun x : ℝ ↦ c⁻¹ • x) (volume : Measure ℝ) = ENNReal.ofReal |c| • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hc), Module.finrank_self, pow_one, inv_inv]
  nth_rw 1 [Measure.volume_eq_prod]
  rw [← Measure.map_prod_map volume volume (measurable_const_smul c₁⁻¹)
      (measurable_const_smul c₂⁻¹),
    hm c₁ hc₁, hm c₂ hc₂, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← Measure.volume_eq_prod, mul_comm |c₁| |c₂|]

end Helpers

/-! ### One-dimensional LCT convolution weight -/

section Weight1D

/-- Chirp-weighted 1D convolution kernel weight associated with `A : SL(2, ℝ)`:
`lctConvWeight1D A x τ = lctNormConst (A 0 1) * exp(i τ (τ - x) A 0 0 / A 0 1)`. -/
def lctConvWeight1D (A : SL(2, ℝ)) (x τ : ℝ) : ℂ :=
  lctNormConst (A 0 1) *
    Complex.exp (((τ * (τ - x) * (A 0 0 / A 0 1) : ℝ) : ℂ) * Complex.I)

theorem lctConvWeight1D_def (A : SL(2, ℝ)) (x τ : ℝ) :
    lctConvWeight1D A x τ = lctNormConst (A 0 1) *
      Complex.exp (((τ * (τ - x) * (A 0 0 / A 0 1) : ℝ) : ℂ) * Complex.I) := by rfl

theorem lctConvWeight1D_apply (A : SL(2, ℝ)) (x τ : ℝ) :
    lctConvWeight1D A x τ = lctNormConst (A 0 1) *
      Complex.exp (((τ * (τ - x) * (A 0 0 / A 0 1) : ℝ) : ℂ) * Complex.I) := by rfl

/-- Constant modulus of `lctConvWeight1D`: `‖lctConvWeight1D A x τ‖ = (√(2π |A 0 1|))⁻¹`
when `A 0 1 ≠ 0`. -/
theorem norm_lctConvWeight1D {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (x τ : ℝ) :
    ‖lctConvWeight1D A x τ‖ = (Real.sqrt (2 * π * |A 0 1|))⁻¹ := by
  rw [lctConvWeight1D_def, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_lctNormConst hb]

@[fun_prop]
theorem continuous_lctConvWeight1D (A : SL(2, ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ lctConvWeight1D A p.1 p.2) := by
  simp only [lctConvWeight1D_def]; fun_prop

/-- Inverse-matrix formula for the 1D LCT convolution weight:
`lctConvWeight1D A⁻¹ u τ = star (lctNormConst (A 0 1)) * exp(i A 1 1 * τ * (u - τ) / A 0 1)`. -/
theorem lctConvWeight1D_inv {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (u τ : ℝ) :
    lctConvWeight1D A⁻¹ u τ = star (lctNormConst (A 0 1)) *
      Complex.exp (((A 1 1 * τ * (u - τ) / A 0 1 : ℝ) : ℂ) * Complex.I) := by
  rw [lctConvWeight1D_def, sl2_inv_zero_zero', sl2_inv_zero_one', star_lctNormConst hb]
  congr 2
  rw [show τ * (τ - u) * (A 1 1 / -A 0 1) = A 1 1 * τ * (u - τ) / A 0 1 by rw [div_neg]; ring]

end Weight1D

/-! ### Two-dimensional separable LCT convolution -/

section Convolution2D

private def preChirp2D (A₁ A₂ : SL(2, ℝ)) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  f p * Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
    A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)

private lemma aestronglyMeasurable_preChirp2D (A₁ A₂ : SL(2, ℝ)) {f : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (preChirp2D A₁ A₂ f) volume :=
  hf.mul (Continuous.aestronglyMeasurable (by fun_prop))

private lemma integrable_preChirp2D (A₁ A₂ : SL(2, ℝ)) {f : ℝ × ℝ → ℂ}
    (hf : Integrable f volume) : Integrable (preChirp2D A₁ A₂ f) volume :=
  hf.norm.mono' (aestronglyMeasurable_preChirp2D A₁ A₂ hf.aestronglyMeasurable)
    (.of_forall fun p ↦ by rw [preChirp2D, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma eLpNorm_preChirp2D (A₁ A₂ : SL(2, ℝ)) (f : ℝ × ℝ → ℂ) (r : ℝ≥0∞)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (preChirp2D A₁ A₂ f) r volume = eLpNorm f r volume :=
  eLpNorm_congr_norm_ae (aestronglyMeasurable_preChirp2D A₁ A₂ hf) hf
    (.of_forall fun p ↦ by rw [preChirp2D, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

private lemma memLp_preChirp2D (A₁ A₂ : SL(2, ℝ)) {f : ℝ × ℝ → ℂ} {r : ℝ≥0∞}
    (hf : MemLp f r volume) : MemLp (preChirp2D A₁ A₂ f) r volume :=
  hf.norm.mono' (aestronglyMeasurable_preChirp2D A₁ A₂ hf.aestronglyMeasurable)
    (.of_forall fun p ↦ by rw [preChirp2D, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])

/-- Two-dimensional separable chirp-weighted LCT convolution associated with `A₁ A₂ : SL(2, ℝ)`:
`lct2DConv A₁ A₂ f g w =`
`∫ p : ℝ × ℝ, lctConvWeight1D A₁ w.1 p.1 * f p * g (w - p) * lctConvWeight1D A₂ w.2 p.2`. -/
def lct2DConv (A₁ A₂ : SL(2, ℝ)) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, lctConvWeight1D A₁ w.1 p.1 * f p * g (w - p) * lctConvWeight1D A₂ w.2 p.2

theorem lct2DConv_def (A₁ A₂ : SL(2, ℝ)) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ f g w =
      ∫ p : ℝ × ℝ, lctConvWeight1D A₁ w.1 p.1 * f p * g (w - p) * lctConvWeight1D A₂ w.2 p.2 :=
  by rfl

theorem lct2DConv_apply (A₁ A₂ : SL(2, ℝ)) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ f g w =
      ∫ p : ℝ × ℝ, lctConvWeight1D A₁ w.1 p.1 * f p * g (w - p) * lctConvWeight1D A₂ w.2 p.2 :=
  by rfl

private lemma lct2DConv_eq_chirp_convolution (A₁ A₂ : SL(2, ℝ)) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ f g w = lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1) *
      Complex.exp (-(((A₁ 0 0 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
      (preChirp2D A₁ A₂ f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        preChirp2D A₁ A₂ g) w := by
  rw [lct2DConv_def]
  simp only [convolution_def, ContinuousLinearMap.mul_apply', preChirp2D, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  simp only [lctConvWeight1D_def]
  have halg (a b x τ : ℝ) : a * τ ^ 2 / (2 * b) + a * (x - τ) ^ 2 / (2 * b) -
      a * x ^ 2 / (2 * b) = τ * (τ - x) * (a / b) := by
    by_cases hb : b = 0 <;> [simp [hb]; (field_simp [hb]; ring)]
  have hexp : Complex.exp (-(((A₁ 0 0 * w.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
            A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((A₁ 0 0 * (w.1 - p.1) ^ 2 / (2 * A₁ 0 1) +
            A₂ 0 0 * (w.2 - p.2) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((p.1 * (p.1 - w.1) * (A₁ 0 0 / A₁ 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((p.2 * (p.2 - w.2) * (A₂ 0 0 / A₂ 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    rw [← halg (A₁ 0 0) (A₁ 0 1) w.1 p.1, ← halg (A₂ 0 0) (A₂ 0 1) w.2 p.2]; push_cast; ring
  simp only [Prod.fst_sub, Prod.snd_sub]
  calc _ = (lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1)) *
        (Complex.exp (((p.1 * (p.1 - w.1) * (A₁ 0 0 / A₁ 0 1) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((p.2 * (p.2 - w.2) * (A₂ 0 0 / A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        (f p * g (w - p)) := by ring
    _ = _ := by rw [← hexp]; ring

theorem lct2DConv_congr_ae {A₁ A₂ : SL(2, ℝ)} {f₁ f₂ g₁ g₂ : ℝ × ℝ → ℂ}
    (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ f₁ g₁ w = lct2DConv A₁ A₂ f₂ g₂ w := by
  rw [lct2DConv_def, lct2DConv_def]; refine integral_congr_ae ?_
  filter_upwards [hf, (volume.measurePreserving_sub_left w).quasiMeasurePreserving.ae_eq_comp hg]
    with p h1 h2
  dsimp only [Function.comp_apply] at h2; rw [h1, h2]

/-- Commutativity of `lct2DConv`: `lct2DConv A₁ A₂ f g w = lct2DConv A₁ A₂ g f w`. -/
theorem lct2DConv_comm (A₁ A₂ : SL(2, ℝ)) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ f g w = lct2DConv A₁ A₂ g f w := by
  rw [lct2DConv_eq_chirp_convolution, lct2DConv_eq_chirp_convolution]; congr 1
  have hflip : ContinuousLinearMap.mul ℂ ℂ = (ContinuousLinearMap.mul ℂ ℂ).flip :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm x y
  nth_rw 1 [hflip]; rw [convolution_flip]

/-- Left additivity of `lct2DConv` at `w` when both integrands are integrable at `w`. -/
theorem lct2DConv_add_left (A₁ A₂ : SL(2, ℝ)) {f₁ f₂ g : ℝ × ℝ → ℂ} (w : ℝ × ℝ)
    (h₁ : Integrable (fun p : ℝ × ℝ ↦
      lctConvWeight1D A₁ w.1 p.1 * f₁ p * g (w - p) * lctConvWeight1D A₂ w.2 p.2) volume)
    (h₂ : Integrable (fun p : ℝ × ℝ ↦
      lctConvWeight1D A₁ w.1 p.1 * f₂ p * g (w - p) * lctConvWeight1D A₂ w.2 p.2) volume) :
    lct2DConv A₁ A₂ (f₁ + f₂) g w = lct2DConv A₁ A₂ f₁ g w + lct2DConv A₁ A₂ f₂ g w := by
  rw [lct2DConv_def, lct2DConv_def, lct2DConv_def, ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

/-- Right additivity of `lct2DConv` at `w` when both integrands are integrable at `w`. -/
theorem lct2DConv_add_right (A₁ A₂ : SL(2, ℝ)) {f g₁ g₂ : ℝ × ℝ → ℂ} (w : ℝ × ℝ)
    (h₁ : Integrable (fun p : ℝ × ℝ ↦
      lctConvWeight1D A₁ w.1 p.1 * f p * g₁ (w - p) * lctConvWeight1D A₂ w.2 p.2) volume)
    (h₂ : Integrable (fun p : ℝ × ℝ ↦
      lctConvWeight1D A₁ w.1 p.1 * f p * g₂ (w - p) * lctConvWeight1D A₂ w.2 p.2) volume) :
    lct2DConv A₁ A₂ f (g₁ + g₂) w = lct2DConv A₁ A₂ f g₁ w + lct2DConv A₁ A₂ f g₂ w := by
  rw [lct2DConv_def, lct2DConv_def, lct2DConv_def, ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [Pi.add_apply]; ring)

/-- Left additivity almost everywhere of `lct2DConv` on `L¹(ℝ × ℝ, ℂ)`. -/
theorem lct2DConv_add_left_ae (A₁ A₂ : SL(2, ℝ)) {f₁ f₂ g : ℝ × ℝ → ℂ}
    (hf₁ : Integrable f₁ volume) (hf₂ : Integrable f₂ volume) (hg : Integrable g volume) :
    lct2DConv A₁ A₂ (f₁ + f₂) g =ᵐ[volume]
      fun w ↦ lct2DConv A₁ A₂ f₁ g w + lct2DConv A₁ A₂ f₂ g w := by
  have hc₁ := (integrable_preChirp2D A₁ A₂ hf₁).ae_convolution_exists
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_preChirp2D A₁ A₂ hg)
  have hc₂ := (integrable_preChirp2D A₁ A₂ hf₂).ae_convolution_exists
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_preChirp2D A₁ A₂ hg)
  filter_upwards [hc₁, hc₂] with w hw₁ hw₂
  have hsum : preChirp2D A₁ A₂ (f₁ + f₂) = preChirp2D A₁ A₂ f₁ + preChirp2D A₁ A₂ f₂ :=
    funext fun p ↦ by simp only [preChirp2D, Pi.add_apply]; ring
  rw [lct2DConv_eq_chirp_convolution, lct2DConv_eq_chirp_convolution,
    lct2DConv_eq_chirp_convolution, hsum, hw₁.add_distrib hw₂]; ring

/-- Right additivity almost everywhere of `lct2DConv` on `L¹(ℝ × ℝ, ℂ)`. -/
theorem lct2DConv_add_right_ae (A₁ A₂ : SL(2, ℝ)) {f g₁ g₂ : ℝ × ℝ → ℂ}
    (hf : Integrable f volume) (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    lct2DConv A₁ A₂ f (g₁ + g₂) =ᵐ[volume]
      fun w ↦ lct2DConv A₁ A₂ f g₁ w + lct2DConv A₁ A₂ f g₂ w := by
  have hc₁ := (integrable_preChirp2D A₁ A₂ hf).ae_convolution_exists
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_preChirp2D A₁ A₂ hg₁)
  have hc₂ := (integrable_preChirp2D A₁ A₂ hf).ae_convolution_exists
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_preChirp2D A₁ A₂ hg₂)
  filter_upwards [hc₁, hc₂] with w hw₁ hw₂
  have hsum : preChirp2D A₁ A₂ (g₁ + g₂) = preChirp2D A₁ A₂ g₁ + preChirp2D A₁ A₂ g₂ :=
    funext fun p ↦ by simp only [preChirp2D, Pi.add_apply]; ring
  rw [lct2DConv_eq_chirp_convolution, lct2DConv_eq_chirp_convolution,
    lct2DConv_eq_chirp_convolution, hsum, hw₁.distrib_add hw₂]; ring

theorem lct2DConv_smul_left (A₁ A₂ : SL(2, ℝ)) (c : ℂ) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ (c • f) g w = c * lct2DConv A₁ A₂ f g w := by
  rw [lct2DConv_def, lct2DConv_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem lct2DConv_smul_right (A₁ A₂ : SL(2, ℝ)) (c : ℂ) (f g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2DConv A₁ A₂ f (c • g) w = c * lct2DConv A₁ A₂ f g w := by
  rw [lct2DConv_def, lct2DConv_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem aestronglyMeasurable_lct2DConv (A₁ A₂ : SL(2, ℝ)) {f g : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (lct2DConv A₁ A₂ f g) volume := by
  rw [show lct2DConv A₁ A₂ f g = fun w ↦ lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1) *
      Complex.exp (-(((A₁ 0 0 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
      (preChirp2D A₁ A₂ f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        preChirp2D A₁ A₂ g) w from funext (lct2DConv_eq_chirp_convolution A₁ A₂ f g)]
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
    ((aestronglyMeasurable_preChirp2D A₁ A₂ hf).convolution (ContinuousLinearMap.mul ℂ ℂ)
      (aestronglyMeasurable_preChirp2D A₁ A₂ hg))

/-- For `f, g ∈ L¹(ℝ × ℝ, ℂ)`, their 2D LCT convolution `lct2DConv A₁ A₂ f g` is integrable. -/
theorem integrable_lct2DConv (A₁ A₂ : SL(2, ℝ)) {f g : ℝ × ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (lct2DConv A₁ A₂ f g) volume := by
  have hconv := (integrable_preChirp2D A₁ A₂ hf).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) (integrable_preChirp2D A₁ A₂ hg)
  refine (hconv.norm.const_mul ‖lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1)‖).mono'
    (aestronglyMeasurable_lct2DConv A₁ A₂ hf.aestronglyMeasurable hg.aestronglyMeasurable)
    (.of_forall fun w ↦ ?_)
  rw [lct2DConv_eq_chirp_convolution, norm_mul, norm_mul, norm_exp_neg_real_mul_I, mul_one]

/-- Young's `L^p × L¹ → L^p` inequality for `lct2DConv` for all `1 ≤ p ≤ ⊤`:
`eLpNorm (lct2DConv A₁ A₂ f g) p ≤ ‖lctNormConst (A₁ 0 1)‖ₑ * ‖lctNormConst (A₂ 0 1)‖ₑ *`
`eLpNorm f p * eLpNorm g 1`. -/
theorem eLpNorm_lct2DConv_le (A₁ A₂ : SL(2, ℝ)) {f g : ℝ × ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (lct2DConv A₁ A₂ f g) p volume ≤
      ‖lctNormConst (A₁ 0 1)‖ₑ * ‖lctNormConst (A₂ 0 1)‖ₑ *
        eLpNorm f p volume * eLpNorm g 1 volume := by
  have hpt : ∀ w : ℝ × ℝ, ‖lct2DConv A₁ A₂ f g w‖ₑ ≤
      ‖lctNormConst (A₁ 0 1)‖ₑ * ‖lctNormConst (A₂ 0 1)‖ₑ *
        ‖(preChirp2D A₁ A₂ g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          preChirp2D A₁ A₂ f) w‖ₑ := fun w ↦ by
    rw [lct2DConv_comm, lct2DConv_eq_chirp_convolution, eNorm_mul, eNorm_mul, eNorm_mul,
      enorm_exp_neg_real_mul_I, mul_one]
  have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℂ ℂ)
    (aestronglyMeasurable_preChirp2D A₁ A₂ hg) (aestronglyMeasurable_preChirp2D A₁ A₂ hf) hp
  have hmul : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ = 1 := by
    have hnorm : ‖ContinuousLinearMap.mul ℂ ℂ‖ = 1 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
          rw [ContinuousLinearMap.mul_apply', norm_mul])
      (by simpa only [ContinuousLinearMap.mul_apply', mul_one, norm_one] using
        (ContinuousLinearMap.mul ℂ ℂ).le_opNorm₂ (1 : ℂ) (1 : ℂ))
    rw [← ofReal_norm, hnorm, ENNReal.ofReal_one]
  calc eLpNorm (lct2DConv A₁ A₂ f g) p volume
      ≤ (‖lctNormConst (A₁ 0 1)‖ₑ * ‖lctNormConst (A₂ 0 1)‖ₑ) *
          eLpNorm (preChirp2D A₁ A₂ g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            preChirp2D A₁ A₂ f) p volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (aestronglyMeasurable_lct2DConv A₁ A₂ hf hg)
          (.of_forall fun w ↦ by simpa only [mul_assoc] using hpt w)
    _ ≤ (‖lctNormConst (A₁ 0 1)‖ₑ * ‖lctNormConst (A₂ 0 1)‖ₑ) *
          (‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (preChirp2D A₁ A₂ g) 1 volume *
            eLpNorm (preChirp2D A₁ A₂ f) p volume) := by gcongr
    _ = ‖lctNormConst (A₁ 0 1)‖ₑ * ‖lctNormConst (A₂ 0 1)‖ₑ *
          eLpNorm f p volume * eLpNorm g 1 volume := by
        rw [hmul, one_mul, eLpNorm_preChirp2D A₁ A₂ g 1 hg, eLpNorm_preChirp2D A₁ A₂ f p hf]; ring

/-- For `1 ≤ p ≤ ⊤`, `f ∈ L^p(ℝ × ℝ, ℂ)`, and `g ∈ L¹(ℝ × ℝ, ℂ)`, their 2D LCT convolution
`lct2DConv A₁ A₂ f g` lies in `L^p(ℝ × ℝ, ℂ)`. -/
theorem memLp_lct2DConv (A₁ A₂ : SL(2, ℝ)) {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℝ × ℝ → ℂ}
    (hf : MemLp f p volume) (hg : Integrable g volume) :
    MemLp (lct2DConv A₁ A₂ f g) p volume := by
  rw [memLp_iff]
  exact (eLpNorm_lct2DConv_le A₁ A₂ hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top) hf.eLpNorm_lt_top)
      (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top)

private lemma ae_convolutionExistsAt_two_one_prod {f g : ℝ × ℝ → ℂ} (hf : MemLp f 2 volume)
    (hg : Integrable g volume) :
    ∀ᵐ w ∂volume, ConvolutionExistsAt f g w (ContinuousLinearMap.mul ℂ ℂ) volume := by
  let H : ℝ × ℝ → ℝ≥0∞ := (fun p ↦ ‖g p‖ₑ) ⋆ₗ[volume] (fun p ↦ ‖f p‖ₑ)
  have hH_meas : AEMeasurable H volume :=
    aemeasurable_lconvolution hg.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm
  have hH_norm : eLpNorm H 2 volume < ⊤ := by
    refine (eLpNorm_lconvolution_le (p := 1) (r := 2) (q := 2) le_rfl (by norm_num) (by simp)
      hg.aestronglyMeasurable.eNorm hf.aestronglyMeasurable.eNorm).trans_lt ?_
    rw [eLpNorm_eNorm g hg.aestronglyMeasurable, eLpNorm_eNorm f hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top (memLp_one_iff_integrable.mpr hg).eLpNorm_lt_top hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hH_meas.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div] at hH_norm
  have hH_int : ∫⁻ w : ℝ × ℝ, ‖H w‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    have hpow := ENNReal.rpow_lt_top_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2) hH_norm.ne
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hpow; exact hpow.ne
  filter_upwards [ae_lt_top' (hH_meas.eNorm.pow_const 2) hH_int] with w hw
  have hw' : H w < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    rw [htop, eNorm_eq_self, ENNReal.top_rpow_of_pos two_pos] at hw; exact hw.false
  refine convolutionExistsAt_flip.mp ⟨((ContinuousLinearMap.mul ℂ ℂ).flip.aestronglyMeasurable_comp₂
    hg.aestronglyMeasurable (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (volume.measurePreserving_sub_left w).quasiMeasurePreserving)), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) hw'
  dsimp only [H, lconvolution_def]
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', ofReal_norm, eNorm_mul,
    neg_add_eq_sub, mul_comm]

private lemma lct2D_eq_fourier_preChirp2D {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) (h : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D A₁ A₂ h w = lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1) *
      Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
      𝓕 (fun p : WithLp 2 (ℝ × ℝ) ↦ preChirp2D A₁ A₂ h (p.fst, p.snd))
        ((2 * π)⁻¹ • WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1)) := by
  rw [lct2D_eq_chirp_bochnerFourier hb₁ hb₂, bochnerFourier_eq_smul_fourier,
    finrank_withLp_prod_real', two_pi_rpow_neg_two', Complex.real_smul, Complex.ofReal_inv,
    lctNormConst_eq hb₁, lctNormConst_eq hb₂]
  have hsqrt : ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * π) : ℝ) : ℂ)⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt Real.two_pi_pos.le, Complex.ofReal_inv]
  rw [show (fun p : WithLp 2 (ℝ × ℝ) ↦
      Complex.exp (((A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * h (p.fst, p.snd)) =
      fun p : WithLp 2 (ℝ × ℝ) ↦ preChirp2D A₁ A₂ h (p.fst, p.snd) from
    funext fun p ↦ by dsimp only [preChirp2D]; ring, hsqrt.symm]
  ring

/-- **Pointwise 2D complex LCT convolution theorem** on `L¹(ℝ × ℝ, ℂ) × L¹(ℝ × ℝ, ℂ)`:
for `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`, and all `w : ℝ × ℝ`,
`lct2D A₁ A₂ (lct2DConv A₁ A₂ f g) w =`
`exp(-i (A₁ 1 1 * w.1² / (2 * A₁ 0 1) + A₂ 1 1 * w.2² / (2 * A₂ 0 1))) *`
`lct2D A₁ A₂ f w * lct2D A₁ A₂ g w`. -/
theorem lct2D_lct2DConv_of_integrable {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {f g : ℝ × ℝ → ℂ} (hf : Integrable f volume) (hg : Integrable g volume) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (lct2DConv A₁ A₂ f g) w =
      Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
      lct2D A₁ A₂ f w * lct2D A₁ A₂ g w := by
  let f₀ : WithLp 2 (ℝ × ℝ) → ℂ := fun p ↦ preChirp2D A₁ A₂ f (p.fst, p.snd)
  let g₀ : WithLp 2 (ℝ × ℝ) → ℂ := fun p ↦ preChirp2D A₁ A₂ g (p.fst, p.snd)
  have hf₀ : Integrable f₀ volume := integrable_withLp_prod_real' (integrable_preChirp2D A₁ A₂ hf)
  have hg₀ : Integrable g₀ volume := integrable_withLp_prod_real' (integrable_preChirp2D A₁ A₂ hg)
  have hconv_eq :
      (fun p : WithLp 2 (ℝ × ℝ) ↦ preChirp2D A₁ A₂ (lct2DConv A₁ A₂ f g) (p.fst, p.snd)) =
        (lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1)) •
          (f₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₀) := by
    funext p; rw [Pi.smul_apply, smul_eq_mul, preChirp2D, lct2DConv_eq_chirp_convolution]
    have hconv_lp : (preChirp2D A₁ A₂ f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        preChirp2D A₁ A₂ g) (p.fst, p.snd) = (f₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g₀) p := by
      simp only [convolution_def, ContinuousLinearMap.mul_apply']
      rw [← integral_withLp_prod_real']; rfl
    rw [← hconv_lp,
      show ∀ a b c d : ℂ, (a * b * c) * d = a * (b * d) * c from fun _ _ _ _ ↦ by ring,
      exp_neg_mul_exp, mul_one]
  rw [lct2D_eq_fourier_preChirp2D hb₁ hb₂, lct2D_eq_fourier_preChirp2D hb₁ hb₂,
    lct2D_eq_fourier_preChirp2D hb₁ hb₂, hconv_eq, Real.fourier_const_smul, Pi.smul_apply,
    smul_eq_mul, Real.fourier_mul_convolution_eq hf₀ hg₀]
  dsimp only [f₀, g₀]
  rw [show ∀ a b c d e : ℂ, a * (b * c * d) * (b * c * e) =
      b * b * ((a * c) * c) * (d * e) from fun _ _ _ _ _ ↦ by ring, exp_neg_mul_exp, one_mul]
  ring

private lemma memLp_lct2DLIE_mul {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {m : ℝ × ℝ → ℂ} (hm : Continuous m) {C : ℝ} (hm_le : ∀ w, ‖m w‖ ≤ C)
    (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (fun w ↦ (lct2DLIE A₁ A₂ hb₁ hb₂ g) w * m w) 2 volume :=
  ((Lp.memLp (lct2DLIE A₁ A₂ hb₁ hb₂ g)).norm.const_mul C).mono'
    ((Lp.aestronglyMeasurable _).mul hm.aestronglyMeasurable)
    (.of_forall fun w ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hm_le w) (norm_nonneg _))

private lemma continuous_toLp_lct2DLIE_mul {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {m : ℝ × ℝ → ℂ} (hm : Continuous m) {C : ℝ} (hC : 0 ≤ C) (hm_le : ∀ w, ‖m w‖ ≤ C) :
    Continuous (fun g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦
      (memLp_lct2DLIE_mul hb₁ hb₂ hm hm_le g).toLp
        (fun w ↦ (lct2DLIE A₁ A₂ hb₁ hb₂ g) w * m w)) := by
  let F (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    (memLp_lct2DLIE_mul hb₁ hb₂ hm hm_le g).toLp (fun w ↦ (lct2DLIE A₁ A₂ hb₁ hb₂ g) w * m w)
  change Continuous F
  refine continuous_of_lipschitz' F C hC fun g₁ g₀ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
  have hsub : ⇑(F g₁ - F g₀) =ᵐ[volume] fun w ↦ (lct2DLIE A₁ A₂ hb₁ hb₂ (g₁ - g₀)) w * m w := by
    filter_upwards [Lp.coeFn_sub (F g₁) (F g₀),
      (memLp_lct2DLIE_mul hb₁ hb₂ hm hm_le g₁).coeFn_toLp,
      (memLp_lct2DLIE_mul hb₁ hb₂ hm hm_le g₀).coeFn_toLp,
      Lp.coeFn_sub (lct2DLIE A₁ A₂ hb₁ hb₂ g₁) (lct2DLIE A₁ A₂ hb₁ hb₂ g₀)] with w hs h1 h0 hl
    rw [hs, Pi.sub_apply, h1, h0, map_sub, hl, Pi.sub_apply]; ring
  have hnorm :
      eLpNorm (lct2DLIE A₁ A₂ hb₁ hb₂ (g₁ - g₀)) 2 volume = eLpNorm (g₁ - g₀) 2 volume := by
    rw [← ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _),
      ← Lp.norm_def, ← Lp.norm_def, norm_lct2DLIE]
  have heLp :
      eLpNorm (⇑(F g₁ - F g₀)) 2 volume ≤ ENNReal.ofReal C * eLpNorm (g₁ - g₀) 2 volume := by
    rw [eLpNorm_congr_ae hsub, ← hnorm]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
      ((Lp.aestronglyMeasurable _).mul hm.aestronglyMeasurable) (.of_forall fun w ↦ by
        rw [eNorm_mul, mul_comm, ← ofReal_norm]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hm_le w)) zero_le)
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
    heLp).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

private lemma coeFn_lct2DLIE_schwartz_toLp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) (φ : 𝓢(ℝ × ℝ, ℂ)) :
    ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ (φ.toLp 2)) =ᵐ[volume] lct2D A₁ A₂ φ := by
  have hφ : φ.toLp 2 (μ := volume) = (φ.memLp 2 volume).toLp (φ : ℝ × ℝ → ℂ) :=
    Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
  rw [hφ]; exact coeFn_lct2DLIE_toLp hb₁ hb₂ φ.integrable (φ.memLp 2 volume)

/-- **2D complex LCT convolution theorem on `L² × L¹`**: for `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`,
`f ∈ Lp ℂ 2 (volume : Measure (ℝ × ℝ))`, and `g ∈ L¹(ℝ × ℝ, ℂ)`, `lct2DLIE A₁ A₂ hb₁ hb₂`
applied to the `L²` convolution `lct2DConv A₁ A₂ f g` agrees almost everywhere with
`fun w ↦ exp(-i (A₁ 1 1 * w.1² / (2 * A₁ 0 1) + A₂ 1 1 * w.2² / (2 * A₂ 0 1))) *`
`(lct2DLIE A₁ A₂ hb₁ hb₂ f) w * lct2D A₁ A₂ g w`. -/
theorem coeFn_lct2DLIE_lct2DConv {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) {g : ℝ × ℝ → ℂ} (hg : Integrable g volume) :
    ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ ((memLp_lct2DConv A₁ A₂ (by norm_num) (Lp.memLp f) hg).toLp
        (lct2DConv A₁ A₂ f g))) =ᵐ[volume]
      fun w ↦ Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        (lct2DLIE A₁ A₂ hb₁ hb₂ f) w * lct2D A₁ A₂ g w := by
  let modPhase : ℝ × ℝ → ℂ := fun w ↦ lct2D A₁ A₂ g w *
    Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
      A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I))
  let C : ℝ := (Real.sqrt (2 * π * |A₁ 0 1|))⁻¹ * (Real.sqrt (2 * π * |A₂ 0 1|))⁻¹ *
    ∫ p : ℝ × ℝ, ‖g p‖
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hmod_cont : Continuous modPhase := (continuous_lct2D hb₁ hb₂ hg).mul (by fun_prop)
  have hmod_bound : ∀ w : ℝ × ℝ, ‖modPhase w‖ ≤ C := fun w ↦ by
    dsimp only [modPhase]; rw [norm_mul, norm_exp_neg_real_mul_I, mul_one]
    exact norm_lct2D_le hb₁ hb₂ g w
  let convLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    fun fLp ↦ (memLp_lct2DConv A₁ A₂ (by norm_num) (Lp.memLp fLp) hg).toLp
      (lct2DConv A₁ A₂ fLp g)
  let T₁ := fun fLp ↦ lct2DLIE A₁ A₂ hb₁ hb₂ (convLp fLp)
  let T₂ := fun fLp ↦ (memLp_lct2DLIE_mul hb₁ hb₂ hmod_cont hmod_bound fLp).toLp
    (fun w ↦ (lct2DLIE A₁ A₂ hb₁ hb₂ fLp) w * modPhase w)
  have hT₁_cont : Continuous T₁ := by
    refine (lct2DLIE A₁ A₂ hb₁ hb₂).continuous.comp ?_
    let K : ℝ := ‖lctNormConst (A₁ 0 1)‖ * ‖lctNormConst (A₂ 0 1)‖ * ∫ p : ℝ × ℝ, ‖g p‖
    have hK : 0 ≤ K := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
    refine continuous_of_lipschitz' convLp K hK fun f₁ f₀ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Lp.norm_def, Lp.norm_def]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) ?_
      ).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK])
    have hsub_ae : ⇑(convLp f₁ - convLp f₀) =ᵐ[volume] lct2DConv A₁ A₂ (⇑(f₁ - f₀)) g := by
      have hc1 := ae_convolutionExistsAt_two_one_prod
        (memLp_preChirp2D A₁ A₂ (Lp.memLp f₁)) (integrable_preChirp2D A₁ A₂ hg)
      have hc0 := ae_convolutionExistsAt_two_one_prod
        (memLp_preChirp2D A₁ A₂ (Lp.memLp f₀)) (integrable_preChirp2D A₁ A₂ hg)
      filter_upwards [Lp.coeFn_sub (convLp f₁) (convLp f₀),
        (memLp_lct2DConv A₁ A₂ (by norm_num) (Lp.memLp f₁) hg).coeFn_toLp,
        (memLp_lct2DConv A₁ A₂ (by norm_num) (Lp.memLp f₀) hg).coeFn_toLp, hc1, hc0] with
          w hs h1 h0 hw1 hw0
      rw [hs, Pi.sub_apply, h1, h0, lct2DConv_eq_chirp_convolution,
        lct2DConv_eq_chirp_convolution, lct2DConv_eq_chirp_convolution]
      have hconv_cong : (preChirp2D A₁ A₂ ⇑(f₁ - f₀) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
            preChirp2D A₁ A₂ g) w =
          (preChirp2D A₁ A₂ f₁ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] preChirp2D A₁ A₂ g) w -
            (preChirp2D A₁ A₂ f₀ ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
              preChirp2D A₁ A₂ g) w := by
        rw [convolution_def, convolution_def, convolution_def, ← integral_sub hw1 hw0]
        refine integral_congr_ae ((Lp.coeFn_sub f₁ f₀).mono fun p hp ↦ ?_)
        dsimp only; simp only [ContinuousLinearMap.mul_apply', preChirp2D, Pi.sub_apply, hp]; ring
      rw [hconv_cong]; ring
    rw [eLpNorm_congr_ae hsub_ae]
    refine (eLpNorm_lct2DConv_le A₁ A₂ (Lp.aestronglyMeasurable _)
      hg.aestronglyMeasurable (by norm_num)).trans_eq ?_
    dsimp only [K]
    rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hg, ← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      ENNReal.ofReal_mul (norm_nonneg _)]; ring
  have hT_eq : T₁ f = T₂ f := by
    refine lp2_eq_of_schwartz2D'' hT₁_cont
      (continuous_toLp_lct2DLIE_mul hb₁ hb₂ hmod_cont hC hmod_bound) (fun φ ↦ Lp.ext ?_) f
    have hφ_conv : convLp (φ.toLp 2) =
        (memLp_lct2DConv A₁ A₂ (by norm_num) (φ.memLp 2 volume) hg).toLp
          (lct2DConv A₁ A₂ φ g) := Lp.ext_iff.mpr (by
      filter_upwards [(memLp_lct2DConv A₁ A₂ (by norm_num)
          (Lp.memLp (φ.toLp 2 : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) hg).coeFn_toLp,
        (memLp_lct2DConv A₁ A₂ (by norm_num) (φ.memLp 2 volume) hg).coeFn_toLp] with w h1 h2
      rw [h1, h2, lct2DConv_congr_ae (φ.coeFn_toLp 2 volume) Filter.EventuallyEq.rfl w])
    filter_upwards [
      show ⇑(T₁ (φ.toLp 2)) =ᵐ[volume] lct2D A₁ A₂ (lct2DConv A₁ A₂ φ g) by
        dsimp only [T₁]; rw [hφ_conv]
        exact coeFn_lct2DLIE_toLp hb₁ hb₂ (integrable_lct2DConv A₁ A₂ φ.integrable hg)
          (memLp_lct2DConv A₁ A₂ (by norm_num) (φ.memLp 2 volume) hg),
      (memLp_lct2DLIE_mul hb₁ hb₂ hmod_cont hmod_bound (φ.toLp 2)).coeFn_toLp,
      coeFn_lct2DLIE_schwartz_toLp hb₁ hb₂ φ] with w h1 h2 h3w
    dsimp only [modPhase] at h2 ⊢
    rw [h1, h2, h3w, lct2D_lct2DConv_of_integrable hb₁ hb₂ φ.integrable hg w]; ring
  filter_upwards [show (⇑(T₁ f) : ℝ × ℝ → ℂ) =ᵐ[volume] ⇑(T₂ f) by rw [hT_eq],
    (memLp_lct2DLIE_mul hb₁ hb₂ hmod_cont hmod_bound f).coeFn_toLp] with w h1 h2
  dsimp only [T₂, modPhase] at h2 ⊢; rw [h1, h2]; ring

end Convolution2D

/-! ### Dual 2D convolution and 2D complex LCT product theorem -/

section DualConvolution2D

/-- For `U, V ∈ L²(ℝ × ℝ, ℂ)`, the dual 2D convolution integrand
`p ↦ lctConvWeight1D A₁⁻¹ w.1 p.1 * U p * V (w - p) * lctConvWeight1D A₂⁻¹ w.2 p.2` is integrable
at every `w : ℝ × ℝ`. -/
theorem integrable_lct2DConv_inv_integrand (A₁ A₂ : SL(2, ℝ)) {U V : ℝ × ℝ → ℂ}
    (hU : MemLp U 2 volume) (hV : MemLp V 2 volume) (w : ℝ × ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      lctConvWeight1D A₁⁻¹ w.1 p.1 * U p * V (w - p) * lctConvWeight1D A₂⁻¹ w.2 p.2) volume := by
  have hVw : MemLp (fun p : ℝ × ℝ ↦ V (w - p)) 2 volume :=
    hV.comp_measurePreserving (volume.measurePreserving_sub_left w)
  have hc1 : Continuous fun p : ℝ × ℝ ↦ lctConvWeight1D A₁⁻¹ w.1 p.1 :=
    (continuous_lctConvWeight1D A₁⁻¹).comp (continuous_const.prodMk continuous_fst)
  have hc2 : Continuous fun p : ℝ × ℝ ↦ lctConvWeight1D A₂⁻¹ w.2 p.2 :=
    (continuous_lctConvWeight1D A₂⁻¹).comp (continuous_const.prodMk continuous_snd)
  refine ((hU.integrable_mul hVw).norm.const_mul
    (‖lctNormConst (A₁⁻¹ 0 1)‖ * ‖lctNormConst (A₂⁻¹ 0 1)‖)).mono'
    (((hc1.aestronglyMeasurable.mul hU.aestronglyMeasurable).mul
      hVw.aestronglyMeasurable).mul hc2.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  simp only [norm_mul, lctConvWeight1D_def, Complex.norm_exp_ofReal_mul_I, mul_one, Pi.mul_apply]
  exact le_of_eq (by ring)

private lemma hasTemperateGrowth_quadChirp2D_lp (r₁ r₂ : ℝ) :
    Function.HasTemperateGrowth (fun p : WithLp 2 (ℝ × ℝ) ↦
      Complex.exp (((r₁ * p.fst ^ 2 / 2 + r₂ * p.snd ^ 2 / 2 : ℝ) : ℂ) * Complex.I)) := by
  have hp1 : (fun p : WithLp 2 (ℝ × ℝ) ↦ p.fst).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).hasTemperateGrowth
  have hp2 : (fun p : WithLp 2 (ℝ × ℝ) ↦ p.snd).HasTemperateGrowth :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).hasTemperateGrowth
  refine Complex.hasTemperateGrowth_exp_mul_I.comp ?_
  rw [show (fun p : WithLp 2 (ℝ × ℝ) ↦ r₁ * p.fst ^ 2 / 2 + r₂ * p.snd ^ 2 / 2) =
      fun p ↦ (r₁ / 2) * (p.fst * p.fst) + (r₂ / 2) * (p.snd * p.snd) from
    funext fun p ↦ by ring]
  exact ((Function.HasTemperateGrowth.const (r₁ / 2)).mul (hp1.mul hp1)).add
    ((Function.HasTemperateGrowth.const (r₂ / 2)).mul (hp2.mul hp2))

private def preChirp2DSchwartz (A₁ A₂ : SL(2, ℝ)) (u : 𝓢(ℝ × ℝ, ℂ)) :
    𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun p : WithLp 2 (ℝ × ℝ) ↦
    Complex.exp (((A₁ 0 0 / A₁ 0 1 * p.fst ^ 2 / 2 +
      A₂ 0 0 / A₂ 0 1 * p.snd ^ 2 / 2 : ℝ) : ℂ) * Complex.I))
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) u)

private lemma preChirp2DSchwartz_coe (A₁ A₂ : SL(2, ℝ)) (u : 𝓢(ℝ × ℝ, ℂ)) :
    (preChirp2DSchwartz A₁ A₂ u : WithLp 2 (ℝ × ℝ) → ℂ) =
      fun p : WithLp 2 (ℝ × ℝ) ↦ preChirp2D A₁ A₂ u (p.fst, p.snd) := funext fun p ↦ by
  dsimp only [preChirp2DSchwartz]
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_quadChirp2D_lp _ _), smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    WithLp.prodContinuousLinearEquiv_apply, preChirp2D]
  change _ * u (p.fst, p.snd) = _
  rw [mul_comm, show A₁ 0 0 / A₁ 0 1 * p.fst ^ 2 / 2 + A₂ 0 0 / A₂ 0 1 * p.snd ^ 2 / 2 =
    A₁ 0 0 * p.fst ^ 2 / (2 * A₁ 0 1) + A₂ 0 0 * p.snd ^ 2 / (2 * A₂ 0 1) by ring]

private lemma fourier_mul_schwartz2D (u₀ v₀ : 𝓢(WithLp 2 (ℝ × ℝ), ℂ))
    (η : WithLp 2 (ℝ × ℝ)) :
    𝓕 (fun p : WithLp 2 (ℝ × ℝ) ↦ u₀ p * v₀ p) η =
      ∫ ξ : WithLp 2 (ℝ × ℝ), 𝓕 u₀ ξ * 𝓕 v₀ (η - ξ) := by
  let c : 𝓢(WithLp 2 (ℝ × ℝ), ℂ) :=
    SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ u₀) (𝓕⁻ v₀)
  have hc : c = 𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀) := by
    rw [← FourierTransform.fourierInv_fourier_eq
      (E := 𝓢(WithLp 2 (ℝ × ℝ), ℂ)) (F := 𝓢(WithLp 2 (ℝ × ℝ), ℂ)) c]
    congr 1; dsimp only [c]; rw [SchwartzMap.fourier_convolution]; simp
  have heval : c (-η) = (𝓕⁻ (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀) :
      𝓢(WithLp 2 (ℝ × ℝ), ℂ)) (-η) := by rw [hc]
  rw [SchwartzMap.convolution_apply,
    SchwartzMap.fourierInv_coe (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀),
    Real.fourierInv_eq_fourier_neg, neg_neg, show (⇑(SchwartzMap.pairing
      (ContinuousLinearMap.mul ℂ ℂ) u₀ v₀) : WithLp 2 (ℝ × ℝ) → ℂ) =
      fun p ↦ u₀ p * v₀ p from funext fun p ↦ by simp [SchwartzMap.pairing_apply_apply]] at heval
  rw [← heval, convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hneg : ∫ ξ : WithLp 2 (ℝ × ℝ), (𝓕⁻ u₀) (-ξ) * (𝓕⁻ v₀) (-η - -ξ) =
      ∫ t : WithLp 2 (ℝ × ℝ), (𝓕⁻ u₀) t * (𝓕⁻ v₀) (-η - t) :=
    integral_neg_eq_self (fun t : WithLp 2 (ℝ × ℝ) ↦ (𝓕⁻ u₀) t * (𝓕⁻ v₀) (-η - t)) volume
  rw [← hneg]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_); dsimp only
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    show -η - -ξ = -(η - ξ) by abel, ← SchwartzMap.fourier_coe]

private lemma lct2D_mul_chirp_schwartz {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (u v : 𝓢(ℝ × ℝ, ℂ)) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (fun p ↦ u p * v p *
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) w =
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2DSchwartz A₁ A₂ hb₁ hb₂ u)
        (lct2DSchwartz A₁ A₂ hb₁ hb₂ v) w := by
  let u₀ := preChirp2DSchwartz A₁ A₂ u; let v₀ := preChirp2DSchwartz A₁ A₂ v
  have hprod_eq : (fun p : WithLp 2 (ℝ × ℝ) ↦ preChirp2D A₁ A₂ (fun q ↦ u q * v q *
      Complex.exp (((A₁ 0 0 * q.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * q.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) (p.fst, p.snd)) =
      fun p ↦ u₀ p * v₀ p := funext fun p ↦ by
    rw [congrFun (preChirp2DSchwartz_coe A₁ A₂ u) p, congrFun (preChirp2DSchwartz_coe A₁ A₂ v) p]
    simp only [preChirp2D]; ring
  rw [lct2D_eq_fourier_preChirp2D hb₁ hb₂, hprod_eq, fourier_mul_schwartz2D u₀ v₀]
  let c₁ := 2 * π * A₁ 0 1; let c₂ := 2 * π * A₂ 0 1
  have hc₁ : c₁ ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hb₁
  have hc₂ : c₂ ≠ 0 := mul_ne_zero Real.two_pi_pos.ne' hb₂
  let H : WithLp 2 (ℝ × ℝ) → ℂ := fun ξ ↦ 𝓕 (u₀ : WithLp 2 (ℝ × ℝ) → ℂ) ξ *
    𝓕 (v₀ : WithLp 2 (ℝ × ℝ) → ℂ) ((2 * π)⁻¹ • WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1) - ξ)
  have hH_cont : Continuous H := (u₀.integrable).continuous_fourier.mul
    ((v₀.integrable).continuous_fourier.comp (continuous_const.sub continuous_id))
  let S : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x : ℝ ↦ c₁⁻¹ • x) (fun y : ℝ ↦ c₂⁻¹ • y)
  have hpos : 0 < |c₁| * |c₂| := mul_pos (abs_pos.mpr hc₁) (abs_pos.mpr hc₂)
  let Fuv (p : ℝ × ℝ) : ℂ :=
    𝓕 (u₀ : WithLp 2 (ℝ × ℝ) → ℂ) ((2 * π)⁻¹ • WithLp.toLp 2 (p.1 / A₁ 0 1, p.2 / A₂ 0 1)) *
      𝓕 (v₀ : WithLp 2 (ℝ × ℝ) → ℂ)
        ((2 * π)⁻¹ • WithLp.toLp 2 ((w.1 - p.1) / A₁ 0 1, (w.2 - p.2) / A₂ 0 1))
  have hscale : ∫ ξ : WithLp 2 (ℝ × ℝ), H ξ =
      (((2 * π * |A₁ 0 1| : ℝ) : ℂ)⁻¹ * ((2 * π * |A₂ 0 1| : ℝ) : ℂ)⁻¹) *
        ∫ p : ℝ × ℝ, Fuv p := by
    have hm := integral_map (μ := (volume : Measure (ℝ × ℝ)))
      ((measurable_const_smul c₁⁻¹).prodMap (measurable_const_smul c₂⁻¹)).aemeasurable
      (hH_cont.comp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous).aestronglyMeasurable
    rw [map_prod_smul_volume' hc₁ hc₂, integral_smul_measure, ENNReal.toReal_ofReal hpos.le] at hm
    change (|c₁| * |c₂|) • ∫ q : ℝ × ℝ, H (WithLp.toLp 2 q) = ∫ p : ℝ × ℝ, H (WithLp.toLp 2 (S p))
      at hm
    have hlp : ∫ ξ : WithLp 2 (ℝ × ℝ), H ξ = ∫ q : ℝ × ℝ, H (WithLp.toLp 2 q) := by
      simpa only [WithLp.toLp_ofLp] using
        integral_withLp_prod_real' (fun q : ℝ × ℝ ↦ H (WithLp.toLp 2 q))
    have hcoeff : (((|c₁| * |c₂|)⁻¹ : ℝ) : ℂ) =
        ((2 * π * |A₁ 0 1| : ℝ) : ℂ)⁻¹ * ((2 * π * |A₂ 0 1| : ℝ) : ℂ)⁻¹ := by
      dsimp only [c₁, c₂]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        abs_mul, abs_of_pos Real.two_pi_pos, abs_mul, abs_of_pos Real.two_pi_pos]
    rw [hlp, ← inv_smul_smul₀ hpos.ne' (∫ q : ℝ × ℝ, H (WithLp.toLp 2 q)), hm, Complex.real_smul,
      hcoeff]
    congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only [H, Fuv]
    rw [show WithLp.toLp 2 (S p) = (2 * π)⁻¹ • WithLp.toLp 2 (p.1 / A₁ 0 1, p.2 / A₂ 0 1) from
        congrArg (WithLp.toLp 2) (by ext <;> simp [S, c₁, c₂, smul_eq_mul] <;> ring),
      show (2 * π)⁻¹ • WithLp.toLp 2 (w.1 / A₁ 0 1, w.2 / A₂ 0 1) -
          (2 * π)⁻¹ • WithLp.toLp 2 (p.1 / A₁ 0 1, p.2 / A₂ 0 1) =
          (2 * π)⁻¹ • WithLp.toLp 2 ((w.1 - p.1) / A₁ 0 1, (w.2 - p.2) / A₂ 0 1) by
        rw [← smul_sub, ← WithLp.toLp_sub]
        exact congrArg (WithLp.toLp 2) (by ext <;> simp [div_sub_div_same])]
  let K₁ := lctNormConst (A₁ 0 1) * lctNormConst (A₂ 0 1)
  let K₂ := star (lctNormConst (A₁ 0 1)) * star (lctNormConst (A₂ 0 1)) * (K₁ * K₁)
  let ψw := Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
    A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)
  have hc_alg : K₁ * (((2 * π * |A₁ 0 1| : ℝ) : ℂ)⁻¹ * ((2 * π * |A₂ 0 1| : ℝ) : ℂ)⁻¹) = K₂ := by
    rw [show K₁ * (((2 * π * |A₁ 0 1| : ℝ) : ℂ)⁻¹ * ((2 * π * |A₂ 0 1| : ℝ) : ℂ)⁻¹) =
        (lctNormConst (A₁ 0 1) * ((2 * π * |A₁ 0 1| : ℝ) : ℂ)⁻¹) *
        (lctNormConst (A₂ 0 1) * ((2 * π * |A₂ 0 1| : ℝ) : ℂ)⁻¹) by dsimp only [K₁]; ring,
      lctNormConst_mul_inv_two_pi_mul_abs' hb₁, lctNormConst_mul_inv_two_pi_mul_abs' hb₂]
    dsimp only [K₁, K₂]; ring
  change K₁ * ψw * (∫ ξ : WithLp 2 (ℝ × ℝ), H ξ) = _
  rw [hscale, lct2DConv_def, show K₁ * ψw * ((((2 * π * |A₁ 0 1| : ℝ) : ℂ)⁻¹ *
      ((2 * π * |A₂ 0 1| : ℝ) : ℂ)⁻¹) * ∫ p : ℝ × ℝ, Fuv p) =
      ∫ p : ℝ × ℝ, K₂ * ψw * Fuv p by rw [integral_const_mul, ← hc_alg]; ring]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only [Fuv, K₁, K₂, ψw]
  rw [lctConvWeight1D_inv hb₁, lctConvWeight1D_inv hb₂, lct2DSchwartz_apply_of_ne_zero hb₁ hb₂ u p,
    lct2DSchwartz_apply_of_ne_zero hb₁ hb₂ v (w - p), lct2D_eq_fourier_preChirp2D hb₁ hb₂ u p,
    lct2D_eq_fourier_preChirp2D hb₁ hb₂ v (w - p),
    (preChirp2DSchwartz_coe A₁ A₂ u).symm, (preChirp2DSchwartz_coe A₁ A₂ v).symm]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have hexp_quad : Complex.exp (((A₁ 1 1 * w.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A₁ 1 1 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((A₁ 1 1 * (w.1 - p.1) ^ 2 / (2 * A₁ 0 1) +
          A₂ 1 1 * (w.2 - p.2) ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((A₁ 1 1 * p.1 * (w.1 - p.1) / A₁ 0 1 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((A₂ 1 1 * p.2 * (w.2 - p.2) / A₂ 0 1 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hb₁C : (A₁ 0 1 : ℂ) ≠ 0 := by exact_mod_cast hb₁
    have hb₂C : (A₂ 0 1 : ℂ) ≠ 0 := by exact_mod_cast hb₂
    push_cast; field_simp [hb₁C, hb₂C]; ring
  rw [hexp_quad]; ring

private def lct2DProdLHS (A₁ A₂ : SL(2, ℝ)) (w : ℝ × ℝ) (f g : ℝ × ℝ → ℂ) : ℂ :=
  lct2D A₁ A₂ (fun p : ℝ × ℝ ↦ f p * g p *
    Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
      A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) w

private lemma lct2DProdLHS_congr_ae {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {w : ℝ × ℝ} {f₁ f₂ g₁ g₂ : ℝ × ℝ → ℂ} (hf : f₁ =ᵐ[volume] f₂) (hg : g₁ =ᵐ[volume] g₂) :
    lct2DProdLHS A₁ A₂ w f₁ g₁ = lct2DProdLHS A₁ A₂ w f₂ g₂ :=
  lct2D_congr_ae hb₁ hb₂ (by filter_upwards [hf, hg] with p h1 h2; rw [h1, h2]) w

private lemma lct2DProdLHS_comm {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (w : ℝ × ℝ) (f g : ℝ × ℝ → ℂ) : lct2DProdLHS A₁ A₂ w f g = lct2DProdLHS A₁ A₂ w g f := by
  dsimp only [lct2DProdLHS]; rw [lct2D_apply_of_ne_zero hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hb₂]
  exact integral_congr_ae (.of_forall fun p ↦ by ring)

private lemma continuous_lct2DProdLHS_right {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) (w : ℝ × ℝ) (fLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Continuous (fun gLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ lct2DProdLHS A₁ A₂ w fLp gLp) := by
  let cK : ℝ := (Real.sqrt (2 * π * |A₁ 0 1|))⁻¹ * (Real.sqrt (2 * π * |A₂ 0 1|))⁻¹
  have hcK : 0 ≤ cK := by positivity
  let kerChirp : ℝ × ℝ → ℂ := fun p : ℝ × ℝ ↦
    Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
      A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
      lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2
  have hker_cont : Continuous kerChirp :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)).mul
      ((continuous_lctKernel1D_fst' A₁ w.1).comp continuous_fst)).mul
      ((continuous_lctKernel1D_fst' A₂ w.2).comp continuous_snd)
  have hker_norm : ∀ p : ℝ × ℝ, ‖kerChirp p‖ = cK := fun p ↦ by
    have hn (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) (x u : ℝ) :
        ‖lctKernel1D A x u‖ = (Real.sqrt (2 * π * |A 0 1|))⁻¹ := by
      rw [lctKernel1D_def, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        norm_exp_neg_real_mul_I, Complex.norm_exp_ofReal_mul_I, norm_lctNormConst hb]; ring
    dsimp only [kerChirp, cK]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hn A₁ hb₁ p.1 w.1,
      hn A₂ hb₂ p.2 w.2]
  have hker_mem : ∀ {g : ℝ × ℝ → ℂ}, MemLp g 2 volume →
      MemLp (fun p : ℝ × ℝ ↦ g p * kerChirp p) 2 volume := fun {g} hg ↦
    (hg.norm.const_mul cK).mono' (hg.aestronglyMeasurable.mul hker_cont.aestronglyMeasurable)
      (.of_forall fun p ↦ by rw [norm_mul, hker_norm p, mul_comm])
  refine continuous_of_lipschitz' _ (cK * ‖fLp‖) (mul_nonneg hcK (norm_nonneg _)) fun g₁ g₀ ↦ ?_
  have hint (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
      Integrable (fun p : ℝ × ℝ ↦ fLp p * (g p * kerChirp p)) volume :=
    (Lp.memLp fLp).integrable_mul (hker_mem (Lp.memLp g))
  have hr (g : ℝ × ℝ → ℂ) : (fun p : ℝ × ℝ ↦ fLp p * g p *
      Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) *
      lctKernel1D A₁ p.1 w.1 * lctKernel1D A₂ p.2 w.2) =
      fun p ↦ fLp p * (g p * kerChirp p) := funext fun p ↦ by dsimp only [kerChirp]; ring
  have hdiff : lct2DProdLHS A₁ A₂ w fLp g₁ - lct2DProdLHS A₁ A₂ w fLp g₀ =
      ∫ p : ℝ × ℝ, fLp p * ((⇑(g₁ - g₀)) p * kerChirp p) := by
    dsimp only [lct2DProdLHS]; rw [lct2D_apply_of_ne_zero hb₁ hb₂, lct2D_apply_of_ne_zero hb₁ hb₂,
      hr g₁, hr g₀, ← integral_sub (hint g₁) (hint g₀)]
    refine integral_congr_ae ((Lp.coeFn_sub g₁ g₀).mono fun p hp ↦ ?_); dsimp only
    rw [hp, Pi.sub_apply]; ring
  have heLp : eLpNorm (fun p : ℝ × ℝ ↦ (⇑(g₁ - g₀)) p * kerChirp p) 2 volume ≤
      ENNReal.ofReal cK * eLpNorm (g₁ - g₀) 2 volume :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' 2
      ((Lp.aestronglyMeasurable _).mul hker_cont.aestronglyMeasurable) (.of_forall fun p ↦ by
        rw [eNorm_mul, mul_comm, ← ofReal_norm, hker_norm p])
  have htoReal : (eLpNorm (fun p : ℝ × ℝ ↦ (⇑(g₁ - g₀)) p * kerChirp p) 2 volume).toReal ≤
      cK * ‖g₁ - g₀‖ :=
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _))
      heLp).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcK, Lp.norm_def])
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  refine (norm_integral_mul_le_two_prod (Lp.memLp fLp) (hker_mem (Lp.memLp (g₁ - g₀)))).trans ?_
  rw [← Lp.norm_def fLp, mul_comm cK ‖fLp‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left htoReal (norm_nonneg _)

private lemma continuous_lct2DConv_inv_right {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0)
    (hb₂ : A₂ 0 1 ≠ 0) (w : ℝ × ℝ) (fLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Continuous (fun gLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ fLp) (lct2DLIE A₁ A₂ hb₁ hb₂ gLp) w) := by
  let cD : ℝ := ‖star (lctNormConst (A₁ 0 1)) * star (lctNormConst (A₂ 0 1))‖
  let dualPhase : ℝ × ℝ → ℂ := fun p : ℝ × ℝ ↦
    Complex.exp (((A₁ 1 1 * p.1 * (w.1 - p.1) / A₁ 0 1 +
      A₂ 1 1 * p.2 * (w.2 - p.2) / A₂ 0 1 : ℝ) : ℂ) * Complex.I)
  have hdual_cont : Continuous dualPhase := by dsimp only [dualPhase]; fun_prop
  refine continuous_of_lipschitz' _ (cD * ‖fLp‖) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun g₁ g₀ ↦ ?_
  let U := ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ fLp)
  let V₁ := ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ g₁); let V₀ := ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ g₀)
  let Vd := ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ (g₁ - g₀))
  have hint (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) := integrable_lct2DConv_inv_integrand A₁ A₂
    (Lp.memLp (lct2DLIE A₁ A₂ hb₁ hb₂ fLp)) (Lp.memLp (lct2DLIE A₁ A₂ hb₁ hb₂ g)) w
  have hcomp : MemLp (fun p : ℝ × ℝ ↦ Vd (w - p)) 2 volume :=
    (Lp.memLp _).comp_measurePreserving (volume.measurePreserving_sub_left w)
  have hnorm_dp : ∀ p, ‖Vd (w - p) * dualPhase p‖ = ‖Vd (w - p)‖ := fun p ↦ by
    dsimp only [dualPhase]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hVd_mem : MemLp (fun p : ℝ × ℝ ↦ Vd (w - p) * dualPhase p) 2 volume :=
    hcomp.norm.mono' (hcomp.aestronglyMeasurable.mul hdual_cont.aestronglyMeasurable)
      (.of_forall fun p ↦ (hnorm_dp p).le)
  have hVd_eLp :
      (eLpNorm (fun p : ℝ × ℝ ↦ Vd (w - p) * dualPhase p) 2 volume).toReal = ‖g₁ - g₀‖ := by
    rw [show eLpNorm (fun p : ℝ × ℝ ↦ Vd (w - p) * dualPhase p) 2 volume =
        eLpNorm (fun p : ℝ × ℝ ↦ Vd (w - p)) 2 volume from
      eLpNorm_congr_norm_ae (hcomp.aestronglyMeasurable.mul hdual_cont.aestronglyMeasurable)
        hcomp.aestronglyMeasurable (.of_forall hnorm_dp)]
    change (eLpNorm (Vd ∘ fun p : ℝ × ℝ ↦ w - p) 2 volume).toReal = _
    rw [eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _)
      (volume.measurePreserving_sub_left w), ← Lp.norm_def, norm_lct2DLIE]
  have hV_sub : V₁ =ᵐ[volume] fun p ↦ V₀ p + Vd p := by
    filter_upwards [Lp.coeFn_sub (lct2DLIE A₁ A₂ hb₁ hb₂ g₁)
      (lct2DLIE A₁ A₂ hb₁ hb₂ g₀)] with p hp
    dsimp only [V₁, V₀, Vd]; rw [Pi.sub_apply] at hp; rw [map_sub, hp]; ring
  have hdiff : lct2DConv A₁⁻¹ A₂⁻¹ U V₁ w - lct2DConv A₁⁻¹ A₂⁻¹ U V₀ w =
      star (lctNormConst (A₁ 0 1)) * star (lctNormConst (A₂ 0 1)) *
        ∫ p : ℝ × ℝ, U p * (Vd (w - p) * dualPhase p) := by
    rw [lct2DConv_def, lct2DConv_def, ← integral_sub (hint g₁) (hint g₀), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(volume.measurePreserving_sub_left w).quasiMeasurePreserving.ae_eq_comp
      hV_sub] with p hp
    dsimp only [Function.comp_apply, V₁] at hp ⊢
    simp only [lctConvWeight1D_inv hb₁, lctConvWeight1D_inv hb₂, hp]
    dsimp only [dualPhase]
    have hexp_sum : Complex.exp (((A₁ 1 1 * p.1 * (w.1 - p.1) / A₁ 0 1 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((A₂ 1 1 * p.2 * (w.2 - p.2) / A₂ 0 1 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((A₁ 1 1 * p.1 * (w.1 - p.1) / A₁ 0 1 +
          A₂ 1 1 * p.2 * (w.2 - p.2) / A₂ 0 1 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp_sum]; ring
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_mul_le_two_prod (Lp.memLp (lct2DLIE A₁ A₂ hb₁ hb₂ fLp)) hVd_mem)
    (norm_nonneg _)).trans_eq ?_
  have hU : (eLpNorm U 2 volume).toReal = ‖fLp‖ := by
    simpa only [U, Lp.norm_def] using norm_lct2DLIE hb₁ hb₂ fLp
  dsimp only [cD]; rw [hU, hVd_eLp]; ring

section DensityStep2D

private lemma lct2DProdLHS_eq (A₁ A₂ : SL(2, ℝ)) (w : ℝ × ℝ) (f g : ℝ × ℝ → ℂ) :
    lct2DProdLHS A₁ A₂ w f g =
      lct2D A₁ A₂ (fun p : ℝ × ℝ ↦ f p * g p *
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) w := rfl

attribute [local irreducible] lct2DProdLHS lct2DConv

private lemma lct2DProdLHS_schwartz_lp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (w : ℝ × ℝ) (φ ψ : 𝓢(ℝ × ℝ, ℂ)) :
    lct2DProdLHS A₁ A₂ w (φ.toLp 2) (ψ.toLp 2) =
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ (φ.toLp 2))
        (lct2DLIE A₁ A₂ hb₁ hb₂ (ψ.toLp 2)) w := by
  have hlie (χ : 𝓢(ℝ × ℝ, ℂ)) : (⇑(lct2DLIE A₁ A₂ hb₁ hb₂ (χ.toLp 2)) : ℝ × ℝ → ℂ) =
      ⇑((lct2DSchwartz A₁ A₂ hb₁ hb₂ χ).toLp 2) :=
    congrArg (fun g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ (⇑g : ℝ × ℝ → ℂ))
      (lct2DLIE_toLp hb₁ hb₂ χ)
  rw [lct2DProdLHS_congr_ae hb₁ hb₂ (φ.coeFn_toLp 2 volume) (ψ.coeFn_toLp 2 volume),
    lct2DProdLHS_eq, lct2D_mul_chirp_schwartz hb₁ hb₂ φ ψ w,
    lct2DConv_congr_ae ((lct2DSchwartz A₁ A₂ hb₁ hb₂ φ).coeFn_toLp 2 volume).symm
      ((lct2DSchwartz A₁ A₂ hb₁ hb₂ ψ).coeFn_toLp 2 volume).symm w,
    ← hlie φ, ← hlie ψ]

/-- **Pointwise 2D complex LCT product theorem on `L²(ℝ × ℝ, ℂ) × L²(ℝ × ℝ, ℂ)`**:
for `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`, `u, v ∈ L²(ℝ × ℝ, ℂ)`, and every `w : ℝ × ℝ`,
`lct2D A₁ A₂ (fun p ↦ u p * v p * exp(i (A₁ 0 0 * p.1² / (2 * A₁ 0 1) +`
`A₂ 0 0 * p.2² / (2 * A₂ 0 1)))) w =`
`lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ (hu.toLp u))`
`(lct2DLIE A₁ A₂ hb₁ hb₂ (hv.toLp v)) w`. -/
theorem lct2D_mul_chirp_eq_lct2DConv_inv {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    {u v : ℝ × ℝ → ℂ} (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (fun p ↦ u p * v p *
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) w =
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ (hu.toLp u))
        (lct2DLIE A₁ A₂ hb₁ hb₂ (hv.toLp v)) w := by
  have hStep1 : ∀ (φ : 𝓢(ℝ × ℝ, ℂ)) (gLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      lct2DProdLHS A₁ A₂ w (φ.toLp 2) gLp =
        lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ (φ.toLp 2))
          (lct2DLIE A₁ A₂ hb₁ hb₂ gLp) w := fun φ gLp ↦
    lp2_eq_of_schwartz2D'' (continuous_lct2DProdLHS_right hb₁ hb₂ w (φ.toLp 2))
      (continuous_lct2DConv_inv_right hb₁ hb₂ w (φ.toLp 2))
      (lct2DProdLHS_schwartz_lp hb₁ hb₂ w φ) gLp
  have hStep2 : ∀ fLp gLp : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      lct2DProdLHS A₁ A₂ w fLp gLp =
        lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ fLp)
          (lct2DLIE A₁ A₂ hb₁ hb₂ gLp) w := fun fLp gLp ↦ by
    have hL : Continuous
        (fun f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ lct2DProdLHS A₁ A₂ w f gLp) := by
      rw [show (fun f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ lct2DProdLHS A₁ A₂ w f gLp) =
          fun f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ lct2DProdLHS A₁ A₂ w gLp f from
        funext fun f ↦ lct2DProdLHS_comm hb₁ hb₂ w f gLp]
      exact continuous_lct2DProdLHS_right hb₁ hb₂ w gLp
    have hR : Continuous (fun f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦
        lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ f) (lct2DLIE A₁ A₂ hb₁ hb₂ gLp) w) := by
      rw [show (fun f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ lct2DConv A₁⁻¹ A₂⁻¹
          (lct2DLIE A₁ A₂ hb₁ hb₂ f) (lct2DLIE A₁ A₂ hb₁ hb₂ gLp) w) =
          fun f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ lct2DConv A₁⁻¹ A₂⁻¹
          (lct2DLIE A₁ A₂ hb₁ hb₂ gLp) (lct2DLIE A₁ A₂ hb₁ hb₂ f) w from
        funext fun f ↦ lct2DConv_comm A₁⁻¹ A₂⁻¹ _ _ w]
      exact continuous_lct2DConv_inv_right hb₁ hb₂ w gLp
    exact lp2_eq_of_schwartz2D'' hL hR (fun φ ↦ hStep1 φ gLp) fLp
  rw [← lct2DProdLHS_eq]
  exact (lct2DProdLHS_congr_ae hb₁ hb₂ hu.coeFn_toLp hv.coeFn_toLp).symm.trans
    (hStep2 (hu.toLp u) (hv.toLp v))

end DensityStep2D

/-- **Pointwise 2D complex LCT product theorem on `(L¹ ∩ L²) × (L¹ ∩ L²)`**:
for `A₁ 0 1 ≠ 0`, `A₂ 0 1 ≠ 0`, `u, v ∈ L¹(ℝ × ℝ, ℂ) ∩ L²(ℝ × ℝ, ℂ)`, and every `w : ℝ × ℝ`,
`lct2D A₁ A₂ (fun p ↦ u p * v p * exp(i (A₁ 0 0 * p.1² / (2 * A₁ 0 1) +`
`A₂ 0 0 * p.2² / (2 * A₂ 0 1)))) w =`
`lct2DConv A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ u) (lct2D A₁ A₂ v) w`. -/
theorem lct2D_mul_chirp_eq_lct2DConv_inv_of_integrable {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) {u v : ℝ × ℝ → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (fun p ↦ u p * v p *
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) w =
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ u) (lct2D A₁ A₂ v) w := by
  rw [lct2D_mul_chirp_eq_lct2DConv_inv hb₁ hb₂ hu₂ hv₂ w]
  exact lct2DConv_congr_ae
    (coeFn_lct2DLIE_toLp hb₁ hb₂ hu₁ hu₂) (coeFn_lct2DLIE_toLp hb₁ hb₂ hv₁ hv₂) w

end DualConvolution2D

/-! ### Symplectic chirp-absorbing matrices and chirp-free 2D LCT theorems -/

section SymplecticMatrices

/-- Symplectic matrix `(a, b; c/2 - 1/(2b), d/2)` in `SL(2, ℝ)` absorbing the output quadratic
chirp of the 2D LCT convolution theorem when `b = A 0 1 ≠ 0`. -/
def lctConvTildeMat (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![A 0 0, A 0 1], ![A 1 0 / 2 - (2 * A 0 1)⁻¹, A 1 1 / 2]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := sl2_det_identity' A; field_simp [hb]; linarith⟩

theorem lctConvTildeMat_def (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    lctConvTildeMat A hb =
      ⟨Matrix.of ![![A 0 0, A 0 1], ![A 1 0 / 2 - (2 * A 0 1)⁻¹, A 1 1 / 2]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have := sl2_det_identity' A; field_simp [hb]; linarith⟩ := by rfl

@[simp, grind =]
theorem lctConvTildeMat_apply_zero_zero (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctConvTildeMat A hb) 0 0 = A 0 0 := by rfl

@[simp, grind =]
theorem lctConvTildeMat_apply_zero_one (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctConvTildeMat A hb) 0 1 = A 0 1 := by rfl

@[simp, grind =]
theorem lctConvTildeMat_apply_one_zero (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctConvTildeMat A hb) 1 0 = A 1 0 / 2 - (2 * A 0 1)⁻¹ := by rfl

@[simp, grind =]
theorem lctConvTildeMat_apply_one_one (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctConvTildeMat A hb) 1 1 = A 1 1 / 2 := by rfl

/-- Chirp-absorption identity for `lctConvTildeMat`:
`lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) f w =`
`exp(-i (A₁ 1 1 * w.1² / (4 * A₁ 0 1) + A₂ 1 1 * w.2² / (4 * A₂ 0 1))) * lct2D A₁ A₂ f w`. -/
theorem lct2D_tilde_eq_chirp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) f w =
      Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
      lct2D A₁ A₂ f w := by
  have hb₁' : (lctConvTildeMat A₁ hb₁) 0 1 ≠ 0 := by simp [hb₁]
  have hb₂' : (lctConvTildeMat A₂ hb₂) 0 1 ≠ 0 := by simp [hb₂]
  rw [lct2D_apply_of_ne_zero hb₁' hb₂', lct2D_apply_of_ne_zero hb₁ hb₂, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  simp only [lctKernel1D_def, lctConvTildeMat_apply_zero_zero, lctConvTildeMat_apply_zero_one,
    lctConvTildeMat_apply_one_one]
  have hs (d b t : ℝ) (hb : b ≠ 0) :
      Complex.exp (((d / 2 * t ^ 2 / (2 * b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((d * t ^ 2 / (4 * b) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((d * t ^ 2 / (2 * b) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    push_cast; field_simp [hbC]; ring
  have he : Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (-(((A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hs (A₁ 1 1) (A₁ 0 1) w.1 hb₁, hs (A₂ 1 1) (A₂ 0 1) w.2 hb₂, ← he]; ring

/-- **Chirp-free pointwise 2D LCT convolution theorem** on `L¹(ℝ × ℝ, ℂ) × L¹(ℝ × ℝ, ℂ)`:
`lct2D A₁ A₂ (lct2DConv A₁ A₂ f g) w =`
`lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) f w *`
`lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) g w`. -/
theorem lct2D_lct2DConv_eq_mul_tilde_of_integrable {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) {f g : ℝ × ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (w : ℝ × ℝ) :
    lct2D A₁ A₂ (lct2DConv A₁ A₂ f g) w =
      lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) f w *
        lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) g w := by
  rw [lct2D_lct2DConv_of_integrable hb₁ hb₂ hf hg w, lct2D_tilde_eq_chirp hb₁ hb₂ f w,
    lct2D_tilde_eq_chirp hb₁ hb₂ g w, mul_mul_mul_comm, exp_neg_quad_quarter_sq, ← mul_assoc]

/-- Almost-everywhere `L²` chirp-absorption identity for `lct2DLIE` with `lctConvTildeMat`. -/
theorem coeFn_lct2DLIE_tilde {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (lctConvTildeMat A₁ hb₁) 0 1 ≠ 0 := by simpa using hb₁)
    (hb₂' : (lctConvTildeMat A₂ hb₂) 0 1 ≠ 0 := by simpa using hb₂)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ⇑(lct2DLIE (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) hb₁' hb₂' f) =ᵐ[volume]
      fun w ↦ Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) +
        A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I)) *
        (lct2DLIE A₁ A₂ hb₁ hb₂ f) w := by
  let chirp : ℝ × ℝ → ℂ := fun w ↦ Complex.exp (-(((A₁ 1 1 * w.1 ^ 2 / (4 * A₁ 0 1) +
    A₂ 1 1 * w.2 ^ 2 / (4 * A₂ 0 1) : ℝ) : ℂ) * Complex.I))
  have hchirp : Continuous chirp := by dsimp only [chirp]; fun_prop
  have hnorm : ∀ w, ‖chirp w‖ ≤ 1 := fun w ↦ (norm_exp_neg_real_mul_I _).le
  let T := fun g ↦ (memLp_lct2DLIE_mul hb₁ hb₂ hchirp hnorm g).toLp
    (fun w ↦ (lct2DLIE A₁ A₂ hb₁ hb₂ g) w * chirp w)
  have heq : lct2DLIE (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) hb₁' hb₂' f = T f := by
    refine lp2_eq_of_schwartz2D'' (lct2DLIE _ _ hb₁' hb₂').continuous
      (continuous_toLp_lct2DLIE_mul hb₁ hb₂ hchirp zero_le_one hnorm) (fun φ ↦ Lp.ext ?_) f
    filter_upwards [coeFn_lct2DLIE_schwartz_toLp hb₁' hb₂' φ,
      (memLp_lct2DLIE_mul hb₁ hb₂ hchirp hnorm (φ.toLp 2)).coeFn_toLp,
      coeFn_lct2DLIE_schwartz_toLp hb₁ hb₂ φ] with w hL hR hφ
    rw [hL, hR, hφ, lct2D_tilde_eq_chirp hb₁ hb₂ φ w, mul_comm]
  filter_upwards [show (⇑(lct2DLIE _ _ hb₁' hb₂' f) : ℝ × ℝ → ℂ) =ᵐ[volume] ⇑(T f) by rw [heq],
    (memLp_lct2DLIE_mul hb₁ hb₂ hchirp hnorm f).coeFn_toLp] with w h1 h2
  rw [h1, h2, mul_comm]

/-- **Chirp-free 2D LCT convolution theorem on `L² × L¹`**:
`lct2DLIE A₁ A₂ hb₁ hb₂ ((memLp_lct2DConv A₁ A₂ _ (Lp.memLp f) hg).toLp (lct2DConv A₁ A₂ f g))`
agrees almost everywhere with
`fun w ↦ (lct2DLIE (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) hb₁' hb₂' f) w *`
`lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) g w`. -/
theorem coeFn_lct2DLIE_lct2DConv_eq_mul_tilde {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (hb₁' : (lctConvTildeMat A₁ hb₁) 0 1 ≠ 0 := by simpa using hb₁)
    (hb₂' : (lctConvTildeMat A₂ hb₂) 0 1 ≠ 0 := by simpa using hb₂)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) {g : ℝ × ℝ → ℂ} (hg : Integrable g volume) :
    ⇑(lct2DLIE A₁ A₂ hb₁ hb₂ ((memLp_lct2DConv A₁ A₂ (by norm_num) (Lp.memLp f) hg).toLp
        (lct2DConv A₁ A₂ f g))) =ᵐ[volume]
      fun w ↦ (lct2DLIE (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) hb₁' hb₂' f) w *
        lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) g w := by
  filter_upwards [coeFn_lct2DLIE_lct2DConv hb₁ hb₂ f hg,
    coeFn_lct2DLIE_tilde hb₁ hb₂ hb₁' hb₂' f] with w hconv htilde
  rw [hconv, htilde, lct2D_tilde_eq_chirp hb₁ hb₂ g w, mul_mul_mul_comm,
    exp_neg_quad_quarter_sq, ← mul_assoc]

/-- Symplectic matrix `(2a, b; 2c + 1/b, d)` in `SL(2, ℝ)` absorbing the input quadratic chirp
of the 2D LCT product theorem when `b = A 0 1 ≠ 0`. -/
def lctProdBreveMat (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![2 * A 0 0, A 0 1], ![2 * A 1 0 + (A 0 1)⁻¹, A 1 1]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := sl2_det_identity' A; field_simp [hb]; linarith⟩

theorem lctProdBreveMat_def (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    lctProdBreveMat A hb =
      ⟨Matrix.of ![![2 * A 0 0, A 0 1], ![2 * A 1 0 + (A 0 1)⁻¹, A 1 1]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have := sl2_det_identity' A; field_simp [hb]; linarith⟩ := by rfl

@[simp, grind =]
theorem lctProdBreveMat_apply_zero_zero (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctProdBreveMat A hb) 0 0 = 2 * A 0 0 := by rfl

@[simp, grind =]
theorem lctProdBreveMat_apply_zero_one (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctProdBreveMat A hb) 0 1 = A 0 1 := by rfl

@[simp, grind =]
theorem lctProdBreveMat_apply_one_zero (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctProdBreveMat A hb) 1 0 = 2 * A 1 0 + (A 0 1)⁻¹ := by rfl

@[simp, grind =]
theorem lctProdBreveMat_apply_one_one (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctProdBreveMat A hb) 1 1 = A 1 1 := by rfl

/-- Input chirp-absorption identity for `lctProdBreveMat`:
`lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) f w =`
`lct2D A₁ A₂ (fun p ↦ exp(i (A₁ 0 0 * p.1² / (2 * A₁ 0 1) + A₂ 0 0 * p.2² / (2 * A₂ 0 1))) *`
`f p) w`. -/
theorem lct2D_breve_eq_chirp {A₁ A₂ : SL(2, ℝ)} (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0)
    (f : ℝ × ℝ → ℂ) (w : ℝ × ℝ) :
    lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) f w =
      lct2D A₁ A₂ (fun p ↦
        Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
          A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * f p) w := by
  have hb₁' : (lctProdBreveMat A₁ hb₁) 0 1 ≠ 0 := by simp [hb₁]
  have hb₂' : (lctProdBreveMat A₂ hb₂) 0 1 ≠ 0 := by simp [hb₂]
  rw [lct2D_apply_of_ne_zero hb₁' hb₂', lct2D_apply_of_ne_zero hb₁ hb₂]
  refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
  simp only [lctKernel1D_def, lctProdBreveMat_apply_zero_zero, lctProdBreveMat_apply_zero_one,
    lctProdBreveMat_apply_one_one]
  have hs (a b t : ℝ) : Complex.exp (((2 * a * t ^ 2 / (2 * b) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((a * t ^ 2 / (2 * b) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((a * t ^ 2 / (2 * b) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have he : Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hs (A₁ 0 0) (A₁ 0 1) p.1, hs (A₂ 0 0) (A₂ 0 1) p.2, ← he]; ring

/-- **Chirp-free 2D LCT product theorem** on `L²(ℝ × ℝ, ℂ) × L²(ℝ × ℝ, ℂ)`:
`lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) (fun p ↦ u p * v p) w =`
`lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ (hu.toLp u))`
`(lct2DLIE A₁ A₂ hb₁ hb₂ (hv.toLp v)) w`. -/
theorem lct2D_breve_mul_eq_lct2DConv_inv {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) {u v : ℝ × ℝ → ℂ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (w : ℝ × ℝ) :
    lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) (fun p ↦ u p * v p) w =
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2DLIE A₁ A₂ hb₁ hb₂ (hu.toLp u))
        (lct2DLIE A₁ A₂ hb₁ hb₂ (hv.toLp v)) w := by
  rw [lct2D_breve_eq_chirp hb₁ hb₂ (fun p ↦ u p * v p) w,
    show (fun p : ℝ × ℝ ↦ Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) * (u p * v p)) =
      fun p ↦ u p * v p * Complex.exp (((A₁ 0 0 * p.1 ^ 2 / (2 * A₁ 0 1) +
        A₂ 0 0 * p.2 ^ 2 / (2 * A₂ 0 1) : ℝ) : ℂ) * Complex.I) from funext fun p ↦ by ring]
  exact lct2D_mul_chirp_eq_lct2DConv_inv hb₁ hb₂ hu hv w

/-- **Chirp-free 2D LCT product theorem** on `(L¹ ∩ L²) × (L¹ ∩ L²)`:
`lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) (fun p ↦ u p * v p) w =`
`lct2DConv A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ u) (lct2D A₁ A₂ v) w`. -/
theorem lct2D_breve_mul_eq_lct2DConv_inv_of_integrable {A₁ A₂ : SL(2, ℝ)}
    (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) {u v : ℝ × ℝ → ℂ}
    (hu₁ : Integrable u volume) (hu₂ : MemLp u 2 volume)
    (hv₁ : Integrable v volume) (hv₂ : MemLp v 2 volume) (w : ℝ × ℝ) :
    lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) (fun p ↦ u p * v p) w =
      lct2DConv A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ u) (lct2D A₁ A₂ v) w := by
  rw [lct2D_breve_mul_eq_lct2DConv_inv hb₁ hb₂ hu₂ hv₂ w]
  exact lct2DConv_congr_ae
    (coeFn_lct2DLIE_toLp hb₁ hb₂ hu₁ hu₂) (coeFn_lct2DLIE_toLp hb₁ hb₂ hv₁ hv₂) w

/-- Symplectic filter-transfer matrix `(a, b; 2c + 1/b, 2d)` in `SL(2, ℝ)` inverting
`lctConvTildeMat` when `b = A 0 1 ≠ 0`. -/
def lctFilterHatMat (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![A 0 0, A 0 1], ![2 * A 1 0 + (A 0 1)⁻¹, 2 * A 1 1]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := sl2_det_identity' A; field_simp [hb]; linarith⟩

theorem lctFilterHatMat_def (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    lctFilterHatMat A hb =
      ⟨Matrix.of ![![A 0 0, A 0 1], ![2 * A 1 0 + (A 0 1)⁻¹, 2 * A 1 1]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have := sl2_det_identity' A; field_simp [hb]; linarith⟩ := by rfl

@[simp, grind =]
theorem lctFilterHatMat_apply_zero_zero (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctFilterHatMat A hb) 0 0 = A 0 0 := by rfl

@[simp, grind =]
theorem lctFilterHatMat_apply_zero_one (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctFilterHatMat A hb) 0 1 = A 0 1 := by rfl

@[simp, grind =]
theorem lctFilterHatMat_apply_one_zero (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctFilterHatMat A hb) 1 0 = 2 * A 1 0 + (A 0 1)⁻¹ := by rfl

@[simp, grind =]
theorem lctFilterHatMat_apply_one_one (A : SL(2, ℝ)) (hb : A 0 1 ≠ 0) :
    (lctFilterHatMat A hb) 1 1 = 2 * A 1 1 := by rfl

@[simp]
theorem lctConvTildeMat_lctFilterHatMat {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (hb' : (lctFilterHatMat A hb) 0 1 ≠ 0 := by simpa using hb) :
    lctConvTildeMat (lctFilterHatMat A hb) hb' = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

@[simp]
theorem lctFilterHatMat_lctConvTildeMat {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (hb' : (lctConvTildeMat A hb) 0 1 ≠ 0 := by simpa using hb) :
    lctFilterHatMat (lctConvTildeMat A hb) hb' = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Symplectic sign-mirror matrix `(-a, b; c, -d)` in `SL(2, ℝ)`. -/
def lctMirrorCheckMat (A : SL(2, ℝ)) : SL(2, ℝ) :=
  ⟨Matrix.of ![![-A 0 0, A 0 1], ![A 1 0, -A 1 1]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, mul_neg, neg_neg]
    exact sl2_det_identity' A⟩

theorem lctMirrorCheckMat_def (A : SL(2, ℝ)) :
    lctMirrorCheckMat A =
      ⟨Matrix.of ![![-A 0 0, A 0 1], ![A 1 0, -A 1 1]], by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, mul_neg, neg_neg]
        exact sl2_det_identity' A⟩ := by rfl

@[simp, grind =]
theorem lctMirrorCheckMat_apply_zero_zero (A : SL(2, ℝ)) :
    (lctMirrorCheckMat A) 0 0 = -A 0 0 := by rfl

@[simp, grind =]
theorem lctMirrorCheckMat_apply_zero_one (A : SL(2, ℝ)) :
    (lctMirrorCheckMat A) 0 1 = A 0 1 := by rfl

@[simp, grind =]
theorem lctMirrorCheckMat_apply_one_zero (A : SL(2, ℝ)) :
    (lctMirrorCheckMat A) 1 0 = A 1 0 := by rfl

@[simp, grind =]
theorem lctMirrorCheckMat_apply_one_one (A : SL(2, ℝ)) :
    (lctMirrorCheckMat A) 1 1 = -A 1 1 := by rfl

@[simp]
theorem lctMirrorCheckMat_lctMirrorCheckMat (A : SL(2, ℝ)) :
    lctMirrorCheckMat (lctMirrorCheckMat A) = A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end SymplecticMatrices

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness: on the quarter-turn matrices `(J, J)` and the 2D standard Gaussian
`f = g`, both the chirp-free 2D LCT convolution theorem
(`lct2D_lct2DConv_eq_mul_tilde_of_integrable`) and the chirp-free 2D LCT product theorem
(`lct2D_breve_mul_eq_lct2DConv_inv_of_integrable`) hold with nonzero output at `(0, 0)`. -/
theorem exists_nonzero_lct2DConv_product :
    ∃ (A₁ A₂ : SL(2, ℝ)) (hb₁ : A₁ 0 1 ≠ 0) (hb₂ : A₂ 0 1 ≠ 0) (f g : ℝ × ℝ → ℂ),
      Integrable f volume ∧ MemLp f 2 volume ∧ Integrable g volume ∧ MemLp g 2 volume ∧
        lct2D A₁ A₂ (lct2DConv A₁ A₂ f g) (0, 0) =
          lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) f (0, 0) *
            lct2D (lctConvTildeMat A₁ hb₁) (lctConvTildeMat A₂ hb₂) g (0, 0) ∧
        lct2D A₁ A₂ (lct2DConv A₁ A₂ f g) (0, 0) ≠ 0 ∧
        lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) (fun p ↦ f p * g p) (0, 0) =
          lct2DConv A₁⁻¹ A₂⁻¹ (lct2D A₁ A₂ f) (lct2D A₁ A₂ g) (0, 0) ∧
        lct2D (lctProdBreveMat A₁ hb₁) (lctProdBreveMat A₂ hb₂) (fun p ↦ f p * g p) (0, 0) ≠ 0
      := by
  let J : SL(2, ℝ) := ⟨Matrix.of ![![0, 1], ![-1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩
  have hJ : J 0 1 ≠ 0 := by simp [J]
  let g₁ : ℝ → ℂ := fun x ↦ (Real.exp (-(1 / 2 : ℝ) * x ^ 2) : ℂ)
  let f : ℝ × ℝ → ℂ := fun p ↦ g₁ p.1 * g₁ p.2
  have hg₁_int : Integrable g₁ volume :=
    Complex.ofRealCLM.integrable_comp (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2))
  have hf_int : Integrable f volume := by
    rw [Measure.volume_eq_prod]; exact hg₁_int.mul_prod hg₁_int
  have hf_mem : MemLp f 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hf_int.aestronglyMeasurable).mpr ?_
    have h2 (x : ℝ) : Real.exp (-(1 / 2 : ℝ) * x ^ 2) ^ 2 = Real.exp (-1 * x ^ 2) := by
      rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
    rw [Measure.volume_eq_prod]
    exact ((integrable_exp_neg_mul_sq zero_lt_one).mul_prod
      (integrable_exp_neg_mul_sq zero_lt_one)).congr (.of_forall fun p ↦ by
        simp only [f, g₁, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
          mul_pow, h2])
  have hgauss (c : ℝ) (hc : 0 < c) : ∫ x : ℝ, (Real.exp (-c * x ^ 2) : ℂ) ≠ 0 := by
    rw [show (∫ x : ℝ, (Real.exp (-c * x ^ 2) : ℂ)) =
        ((∫ x : ℝ, Real.exp (-c * x ^ 2) : ℝ) : ℂ) from integral_ofReal, integral_gaussian c]
    exact_mod_cast (Real.sqrt_pos.mpr (div_pos Real.pi_pos hc)).ne'
  have hlct_eval (h : ℝ × ℝ → ℂ) : lct2D J J h (0, 0) =
      (lctNormConst 1 * lctNormConst 1) * ∫ p : ℝ × ℝ, h p := by
    rw [lct2D_apply_of_ne_zero hJ hJ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
    have h0 : J 0 0 = 0 := rfl; have h1 : J 0 1 = 1 := rfl; have h2 : J 1 1 = 0 := rfl
    rw [lctKernel1D_def, lctKernel1D_def, h0, h1, h2]
    simp only [zero_mul, zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one]; ring
  have hc_ne : lctNormConst 1 * lctNormConst 1 ≠ 0 :=
    mul_ne_zero (lctNormConst_ne_zero one_ne_zero) (lctNormConst_ne_zero one_ne_zero)
  have htilde_ne : lct2D (lctConvTildeMat J hJ) (lctConvTildeMat J hJ) f (0, 0) ≠ 0 := by
    rw [lct2D_tilde_eq_chirp hJ hJ f (0, 0), show J 1 1 = 0 from rfl]
    simp only [zero_mul, zero_div, add_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
      one_mul, hlct_eval, Measure.volume_eq_prod]
    dsimp only [f]; rw [integral_prod_mul]
    exact mul_ne_zero hc_ne (mul_ne_zero (hgauss (1 / 2) (by positivity))
      (hgauss (1 / 2) (by positivity)))
  have hconv_eq := lct2D_lct2DConv_eq_mul_tilde_of_integrable hJ hJ hf_int hf_int (0, 0)
  have hbreve_eq :=
    lct2D_breve_mul_eq_lct2DConv_inv_of_integrable hJ hJ hf_int hf_mem hf_int hf_mem (0, 0)
  have hbreve_ne :
      lct2D (lctProdBreveMat J hJ) (lctProdBreveMat J hJ) (fun p ↦ f p * f p) (0, 0) ≠ 0 := by
    rw [lct2D_breve_eq_chirp hJ hJ (fun p ↦ f p * f p) (0, 0), show J 0 0 = 0 from rfl]
    simp only [zero_mul, zero_div, add_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul,
      hlct_eval, Measure.volume_eq_prod]
    let h₁ : ℝ → ℂ := fun x ↦ (Real.exp (-(1 : ℝ) * x ^ 2) : ℂ)
    have hmul_exp (x : ℝ) : g₁ x * g₁ x = h₁ x := by
      dsimp only [g₁, h₁]; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [show (fun p : ℝ × ℝ ↦ f p * f p) = fun p ↦ h₁ p.1 * h₁ p.2 from
      funext fun p ↦ by simp only [f, ← hmul_exp]; ring, integral_prod_mul]
    exact mul_ne_zero hc_ne (mul_ne_zero (hgauss 1 zero_lt_one) (hgauss 1 zero_lt_one))
  exact ⟨J, J, hJ, hJ, f, f, hf_int, hf_mem, hf_int, hf_mem, hconv_eq,
    by rw [hconv_eq]; exact mul_ne_zero htilde_ne htilde_ne, hbreve_eq, hbreve_ne⟩

end Witnesses

end MeasureTheory

end
