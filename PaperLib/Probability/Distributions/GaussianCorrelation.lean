/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.SymmetricBetaTruncation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.Distributions.FourParamBeta
import TauCeti.Probability.Distributions.Gaussian.Projection
import TauCeti.Probability.Distributions.Beta.Symmetric

/-!
# Hotelling Distribution of Gaussian Direction Cosines

Formalizes the centered symmetric Beta law on `[-1, 1]` and Hotelling's (1953) exact
distribution for the uncentered correlation coefficient (direction cosine) of isotropic Gaussian
vectors in a finite-dimensional real inner product space `E` of dimension at least `2`:

1. **Centered symmetric Beta law (`centeredSymmetricBetaMeasure`)**: pushforward of
   `betaMeasure c c` under `x ↦ -1 + 2 * x`, with its Lebesgue density on `(-1, 1)`, support
   `[-1, 1]`, cumulative distribution function, mean `0`, and variance `(2 * c + 1)⁻¹`.
2. **Fixed-direction cosine (`hasLaw_inner_div_norm_stdGaussian`)**: if `X ~ stdGaussian E` with
   `2 ≤ Module.finrank ℝ E` and `y ≠ 0`, then `⟪X, y⟫_ℝ / (‖X‖ * ‖y‖)` follows
   `centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)`, with the coordinate
   corollary `hasLaw_sum_mul_div_norm_pi_gaussian_const` for i.i.d. `N(0, σ²)` vectors.
3. **Two independent isotropic Gaussians (`hasLaw_inner_div_norm_indep_stdGaussian`)**: if `X` and
   `Y` are independent `stdGaussian E` vectors with `2 ≤ Module.finrank ℝ E`, then the random
   cosine `⟪X, Y⟫_ℝ / (‖X‖ * ‖Y‖)` follows
   `centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)` with mean `0` and variance
   `(Module.finrank ℝ E : ℝ)⁻¹`, together with the scaled Euclidean coordinate corollaries
   `hasLaw_sum_mul_div_norm_indep_gaussian` and exact mean `0` and variance `(T : ℝ)⁻¹`.

## Main declarations

`centeredSymmetricBetaMeasure`, `centeredSymmetricBetaMeasure_def`,
`isProbabilityMeasure_centeredSymmetricBetaMeasure`, `centeredSymmetricBetaMeasure_eq_withDensity`,
`ae_mem_Ioo_centeredSymmetricBetaMeasure`, `ae_mem_Icc_centeredSymmetricBetaMeasure`,
`support_centeredSymmetricBetaMeasure`, `cdf_centeredSymmetricBetaMeasure_eq`,
`memLp_id_centeredSymmetricBetaMeasure`, `integrable_id_centeredSymmetricBetaMeasure`,
`integral_id_centeredSymmetricBetaMeasure`, `variance_id_centeredSymmetricBetaMeasure`,
`hasLaw_inner_div_norm_stdGaussian`, `integral_inner_div_norm_stdGaussian`,
`variance_inner_div_norm_stdGaussian`, `hasLaw_sum_mul_div_norm_pi_gaussian_const`,
`hasLaw_inner_div_norm_indep_stdGaussian`, `integral_inner_div_norm_indep_stdGaussian`,
`variance_inner_div_norm_indep_stdGaussian`, `hasLaw_sum_mul_div_norm_indep_gaussian_of_indepFun`,
`hasLaw_sum_mul_div_norm_indep_gaussian`, `integral_sum_mul_div_norm_indep_gaussian`,
`variance_sum_mul_div_norm_indep_gaussian` (all in namespace `ProbabilityTheory`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Centered symmetric Beta distribution on `[-1, 1]` -/

section CenteredSymmetricBeta

/-- The centered symmetric Beta law on `[-1, 1]` with shape parameter `c`, defined as the
pushforward of `betaMeasure c c` under `x ↦ -1 + 2 * x`. -/
def centeredSymmetricBetaMeasure (c : ℝ) : Measure ℝ :=
  (betaMeasure c c).map (fun x ↦ -1 + 2 * x)

/-- Definitional unfolding of `centeredSymmetricBetaMeasure`. -/
theorem centeredSymmetricBetaMeasure_def (c : ℝ) :
    centeredSymmetricBetaMeasure c = (betaMeasure c c).map (fun x ↦ -1 + 2 * x) := by rfl

private lemma centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure (c : ℝ) :
    centeredSymmetricBetaMeasure c = fourParamBetaMeasure c c (-1) 1 := by
  rw [centeredSymmetricBetaMeasure_def, fourParamBetaMeasure_def]
  congr 1; ext x; ring

/-- For `0 < c`, `centeredSymmetricBetaMeasure c` is a probability measure. -/
theorem isProbabilityMeasure_centeredSymmetricBetaMeasure {c : ℝ} (hc : 0 < c) :
    IsProbabilityMeasure (centeredSymmetricBetaMeasure c) := by
  rw [centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure]
  exact isProbabilityMeasure_fourParamBetaMeasure hc hc (-1) 1

/-- Density presentation of `centeredSymmetricBetaMeasure c` with respect to Lebesgue measure. -/
theorem centeredSymmetricBetaMeasure_eq_withDensity (c : ℝ) :
    centeredSymmetricBetaMeasure c =
      volume.withDensity ((Ioo (-1 : ℝ) 1).indicator fun z ↦
        ENNReal.ofReal ((1 - z ^ 2) ^ (c - 1) / beta (1 / 2) c)) := by
  rw [centeredSymmetricBetaMeasure_def]
  exact TauCeti.Probability.betaMeasure_map_centered_eq_withDensity c

/-- `centeredSymmetricBetaMeasure c` is carried almost everywhere by `(-1, 1)`. -/
theorem ae_mem_Ioo_centeredSymmetricBetaMeasure (c : ℝ) :
    ∀ᵐ x ∂centeredSymmetricBetaMeasure c, x ∈ Ioo (-1 : ℝ) 1 := by
  rw [centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure]
  exact ae_mem_Ioo_fourParamBetaMeasure (by norm_num : (-1 : ℝ) < 1)

/-- `centeredSymmetricBetaMeasure c` is carried almost everywhere by `[-1, 1]`. -/
theorem ae_mem_Icc_centeredSymmetricBetaMeasure (c : ℝ) :
    ∀ᵐ x ∂centeredSymmetricBetaMeasure c, x ∈ Icc (-1 : ℝ) 1 :=
  (ae_mem_Ioo_centeredSymmetricBetaMeasure c).mono fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩

/-- The topological support of `centeredSymmetricBetaMeasure c` for `0 < c` is `[-1, 1]`. -/
@[simp]
theorem support_centeredSymmetricBetaMeasure {c : ℝ} (hc : 0 < c) :
    (centeredSymmetricBetaMeasure c).support = Icc (-1 : ℝ) 1 := by
  rw [centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure]
  exact support_fourParamBetaMeasure hc hc (by norm_num : (-1 : ℝ) < 1)

/-- Closed-form cumulative distribution function of `centeredSymmetricBetaMeasure c` (`0 < c`). -/
@[simp]
theorem cdf_centeredSymmetricBetaMeasure_eq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    cdf (centeredSymmetricBetaMeasure c) x =
      TauCeti.regularizedIncompleteBeta c c ((x + 1) / 2) := by
  rw [centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure,
    cdf_fourParamBetaMeasure_eq hc hc (by norm_num : (-1 : ℝ) < 1)]
  ring_nf

/-- The identity belongs to `L^p` for every `p : ℝ≥0∞` under `centeredSymmetricBetaMeasure c`
when `0 < c`. -/
theorem memLp_id_centeredSymmetricBetaMeasure {c : ℝ} (hc : 0 < c) (p : ℝ≥0∞) :
    MemLp id p (centeredSymmetricBetaMeasure c) := by
  let _ := isProbabilityMeasure_centeredSymmetricBetaMeasure hc
  exact memLp_of_bounded (ae_mem_Icc_centeredSymmetricBetaMeasure c)
    measurable_id.aestronglyMeasurable p

/-- The identity is integrable under `centeredSymmetricBetaMeasure c` for `0 < c`. -/
theorem integrable_id_centeredSymmetricBetaMeasure {c : ℝ} (hc : 0 < c) :
    Integrable id (centeredSymmetricBetaMeasure c) :=
  memLp_one_iff_integrable.1 (memLp_id_centeredSymmetricBetaMeasure hc 1)

/-- The mean of `centeredSymmetricBetaMeasure c` for `0 < c` is `0`. -/
@[simp]
theorem integral_id_centeredSymmetricBetaMeasure {c : ℝ} (hc : 0 < c) :
    ∫ x, x ∂centeredSymmetricBetaMeasure c = 0 := by
  rw [centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure,
    integral_id_fourParamBetaMeasure hc hc (-1) 1]
  field_simp [hc.ne']; ring

/-- The variance of `centeredSymmetricBetaMeasure c` for `0 < c` is `(2 * c + 1)⁻¹`. -/
@[simp]
theorem variance_id_centeredSymmetricBetaMeasure {c : ℝ} (hc : 0 < c) :
    variance id (centeredSymmetricBetaMeasure c) = (2 * c + 1)⁻¹ := by
  rw [centeredSymmetricBetaMeasure_eq_fourParamBetaMeasure,
    variance_id_fourParamBetaMeasure hc hc (-1) 1]
  field_simp [hc.ne']; ring

end CenteredSymmetricBeta

/-! ### Fixed-direction Gaussian cosine distribution -/

section FixedDirection

private lemma inner_unit_div_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) = ⟪x, ‖y‖⁻¹ • y⟫_ℝ / ‖x‖ := by
  rw [real_inner_smul_right]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma hasLaw_inner_unit_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {X : Ω → E} (hX : HasLaw X (stdGaussian E) P) {u : E} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ ⟪u, X ω⟫_ℝ) (gaussianReal 0 1) P := by
  let L : StrongDual ℝ E := innerSL ℝ u
  have hmap : (stdGaussian E).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    have hnorm : ‖L‖ = 1 := by simpa [L, innerSL_apply_norm] using hu
    simp [hnorm]
  exact (HasLaw.mk L.continuous.measurable.aemeasurable hmap).fun_comp hX

private lemma nat_sub_one_pos {d : ℕ} (hd : 2 ≤ d) : 0 < (d : ℝ) - 1 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- For a standard Gaussian vector `X ~ stdGaussian E` in a space of dimension at least `2` and
any deterministic nonzero vector `y : E`, the direction cosine `⟪X, y⟫_ℝ / (‖X‖ * ‖y‖)` has law
`centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)`. -/
theorem hasLaw_inner_div_norm_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    {X : Ω → E} (hX : HasLaw X (stdGaussian E) P) {y : E} (hy : y ≠ 0) :
    HasLaw (fun ω ↦ ⟪X ω, y⟫_ℝ / (‖X ω‖ * ‖y‖))
      (centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)) P := by
  let u : E := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, hy]
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let K : Submodule ℝ E := ℝ ∙ u
  have hd_eq : (Module.finrank ℝ Kᗮ : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton hu_ne
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    have hnat : Module.finrank ℝ Kᗮ = Module.finrank ℝ E - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega), Nat.cast_one]
  have hd_pos : 0 < (Module.finrank ℝ Kᗮ : ℝ) := hd_eq ▸ nat_sub_one_pos hdim
  let Z : Ω → ℝ := fun ω ↦ ⟪u, X ω⟫_ℝ
  let W : Ω → ℝ := fun ω ↦ ‖Kᗮ.orthogonalProjectionOnto (X ω)‖ ^ 2
  have hZ : HasLaw Z (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) P := by
    have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [h1]
    exact hasLaw_inner_unit_stdGaussian hX hu_norm
  have hW : HasLaw (fun ω ↦ W ω / (1 : ℝ) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (Module.finrank ℝ Kᗮ)) P := by
    simpa [W] using hX.norm_sq_orthogonalProjectionOnto_stdGaussian Kᗮ
  have hZW : IndepFun Z W P := by
    let Ks : Bool → Submodule ℝ E := fun b ↦ _root_.cond b K Kᗮ
    have hKs_ortho : Pairwise fun b₁ b₂ ↦ Ks b₁ ⟂ Ks b₂ := by
      intro b₁ b₂ hne
      cases b₁ <;> cases b₂
      · exact absurd rfl hne
      · exact Submodule.isOrtho_orthogonal_left K
      · exact Submodule.isOrtho_orthogonal_right K
      · exact absurd rfl hne
    have hind := (hX.iIndepFun_orthogonalProjectionOnto_stdGaussian Ks hKs_ortho).indepFun
      (show (true : Bool) ≠ false by decide)
    let uK : K := ⟨u, Submodule.mem_span_singleton_self u⟩
    let φ : Ks true → ℝ := fun v ↦ ⟪uK, v⟫_ℝ
    let ψ : Ks false → ℝ := fun w ↦ ‖w‖ ^ 2
    have hcomp := hind.comp (Continuous.measurable (continuous_const.inner continuous_id) :
      Measurable φ) (Continuous.measurable (continuous_norm.pow 2) : Measurable ψ)
    have hφ_eq : φ ∘ (fun ω ↦ (Ks true).orthogonalProjectionOnto (X ω)) = Z :=
      funext fun ω ↦ Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left uK (X ω)
    have hψ_eq : ψ ∘ (fun ω ↦ (Ks false).orthogonalProjectionOnto (X ω)) = W := rfl
    rwa [hφ_eq, hψ_eq] at hcomp
  have hratio := hasLaw_signedRatio_of_indepFun one_pos hd_pos hZW hZ hW
  rw [hd_eq, ← centeredSymmetricBetaMeasure_def] at hratio
  refine hratio.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hnorm_sq : ‖X ω‖ ^ 2 = W ω + Z ω ^ 2 := by
    have hpyth := K.norm_sq_eq_add_norm_sq_starProjection (X ω)
    have hK_proj : K.starProjection (X ω) = Z ω • u :=
      Submodule.starProjection_unit_singleton ℝ hu_norm (X ω)
    have hK_norm : ‖K.starProjection (X ω)‖ ^ 2 = Z ω ^ 2 := by
      rw [hK_proj, norm_smul, hu_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hKorth_norm : ‖Kᗮ.starProjection (X ω)‖ ^ 2 = W ω := by
      rw [Submodule.starProjection_apply, Submodule.norm_coe]
    linarith
  have hsqrt : √(W ω + Z ω ^ 2) = ‖X ω‖ := by rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt, inner_unit_div_norm_eq (X ω) y]
  change ⟪X ω, u⟫_ℝ / ‖X ω‖ = Z ω / ‖X ω‖
  rw [real_inner_comm]

/-- Mean of the fixed-direction Gaussian cosine is `0` when `2 ≤ Module.finrank ℝ E`. -/
theorem integral_inner_div_norm_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    {X : Ω → E} (hX : HasLaw X (stdGaussian E) P) {y : E} (hy : y ≠ 0) :
    P[fun ω ↦ ⟪X ω, y⟫_ℝ / (‖X ω‖ * ‖y‖)] = 0 := by
  have hc : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := half_pos (nat_sub_one_pos hdim)
  rw [(hasLaw_inner_div_norm_stdGaussian hdim hX hy).integral_eq,
    integral_id_centeredSymmetricBetaMeasure hc]

/-- Variance of the fixed-direction Gaussian cosine is `(Module.finrank ℝ E : ℝ)⁻¹` when
`2 ≤ Module.finrank ℝ E`. -/
theorem variance_inner_div_norm_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    {X : Ω → E} (hX : HasLaw X (stdGaussian E) P) {y : E} (hy : y ≠ 0) :
    Var[fun ω ↦ ⟪X ω, y⟫_ℝ / (‖X ω‖ * ‖y‖); P] = (Module.finrank ℝ E : ℝ)⁻¹ := by
  have hc : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := half_pos (nat_sub_one_pos hdim)
  rw [(hasLaw_inner_div_norm_stdGaussian hdim hX hy).variance_eq,
    variance_id_centeredSymmetricBetaMeasure hc]
  congr 1; ring

private lemma hasLaw_toLp_scaled_pi_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {X : Fin T → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX_ind : iIndepFun X P)
    (hX : ∀ t, HasLaw (X t) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (fun t ↦ σ⁻¹ * X t ω))
      (stdGaussian (EuclideanSpace ℝ (Fin T))) P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hpi_raw : HasLaw (fun ω t ↦ X t ω) (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v) P :=
    hX_ind.hasLaw_pi hX
  have hg : (gaussianReal 0 v).map (fun r : ℝ ↦ σ⁻¹ * r) = gaussianReal 0 1 := by
    rw [gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) σ⁻¹, mul_zero]
    congr 1
    apply NNReal.coe_injective
    change (σ⁻¹) ^ 2 * σ ^ 2 = 1
    field_simp [hσ.ne']
  have : ∀ _ : Fin T, SigmaFinite ((gaussianReal 0 v).map (fun r : ℝ ↦ σ⁻¹ * r)) :=
    fun _ ↦ by rw [hg]; infer_instance
  have hscale :
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 v).map (fun x t ↦ σ⁻¹ * x t) =
        Measure.pi fun _ : Fin T ↦ gaussianReal 0 1 := by
    rw [Measure.pi_map_pi fun _ ↦ (measurable_const_mul σ⁻¹).aemeasurable]
    congr 1; funext _; exact hg
  have hscale_meas : Measurable (fun (x : Fin T → ℝ) t ↦ σ⁻¹ * x t) :=
    Measurable.of_eval fun t ↦ measurable_const.mul (measurable_pi_apply t)
  have hpi_std : HasLaw (fun ω t ↦ σ⁻¹ * X t ω)
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1) P :=
    (HasLaw.mk hscale_meas.aemeasurable hscale).fun_comp hpi_raw
  have htoLp : HasLaw (WithLp.toLp 2 : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T))
      (stdGaussian (EuclideanSpace ℝ (Fin T)))
      (Measure.pi fun _ : Fin T ↦ gaussianReal 0 1) :=
    ⟨(WithLp.measurable_toLp 2 (Fin T → ℝ)).aemeasurable, map_pi_eq_stdGaussian⟩
  exact htoLp.fun_comp hpi_std

private lemma euclideanSpace_inner_toLp (T : ℕ) (a b : Fin T → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℝ = ∑ t, a t * b t := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp [mul_comm]

private lemma euclideanSpace_norm_toLp (T : ℕ) (a : Fin T → ℝ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin T))‖ = √(∑ t, a t ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun t _ ↦ ?_)
  simp [Real.norm_eq_abs, sq_abs]

private lemma sum_mul_div_norm_inv_mul {T : ℕ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (a b : Fin T → ℝ) :
    ⟪WithLp.toLp 2 (fun t ↦ σ₁⁻¹ * a t), WithLp.toLp 2 (fun t ↦ σ₂⁻¹ * b t)⟫_ℝ /
        (‖(WithLp.toLp 2 (fun t ↦ σ₁⁻¹ * a t) : EuclideanSpace ℝ (Fin T))‖ *
          ‖(WithLp.toLp 2 (fun t ↦ σ₂⁻¹ * b t) : EuclideanSpace ℝ (Fin T))‖) =
      (∑ t, a t * b t) / (√(∑ t, a t ^ 2) * √(∑ t, b t ^ 2)) := by
  rw [euclideanSpace_inner_toLp, euclideanSpace_norm_toLp, euclideanSpace_norm_toLp]
  have hnum : (∑ t : Fin T, (σ₁⁻¹ * a t) * (σ₂⁻¹ * b t)) =
      (σ₁⁻¹ * σ₂⁻¹) * ∑ t : Fin T, a t * b t := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hden₁ : √(∑ t : Fin T, (σ₁⁻¹ * a t) ^ 2) = σ₁⁻¹ * √(∑ t : Fin T, a t ^ 2) := by
    have hsum : (∑ t : Fin T, (σ₁⁻¹ * a t) ^ 2) = (σ₁⁻¹) ^ 2 * ∑ t : Fin T, a t ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hσ₁).le]
  have hden₂ : √(∑ t : Fin T, (σ₂⁻¹ * b t) ^ 2) = σ₂⁻¹ * √(∑ t : Fin T, b t ^ 2) := by
    have hsum : (∑ t : Fin T, (σ₂⁻¹ * b t) ^ 2) = (σ₂⁻¹) ^ 2 * ∑ t : Fin T, b t ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hσ₂).le]
  rw [hnum, hden₁, hden₂, show (σ₁⁻¹ * √(∑ t, a t ^ 2)) * (σ₂⁻¹ * √(∑ t, b t ^ 2)) =
    (σ₁⁻¹ * σ₂⁻¹) * (√(∑ t, a t ^ 2) * √(∑ t, b t ^ 2)) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (inv_ne_zero hσ₁.ne') (inv_ne_zero hσ₂.ne'))

/-- Coordinate form of the fixed-direction Gaussian cosine theorem for `T ≥ 2` i.i.d.
`N(0, σ²)` coordinates (`0 < σ`) and a deterministic nonzero vector `y : Fin T → ℝ`. -/
theorem hasLaw_sum_mul_div_norm_pi_gaussian_const
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} (hT : 2 ≤ T)
    {X : Fin T → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX_ind : iIndepFun X P)
    (hX : ∀ t, HasLaw (X t) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    {y : Fin T → ℝ} (hy : y ≠ 0) :
    HasLaw (fun ω ↦ (∑ t, X t ω * y t) / (√(∑ t, X t ω ^ 2) * √(∑ t, y t ^ 2)))
      (centeredSymmetricBetaMeasure (((T : ℝ) - 1) / 2)) P := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) := by
    simpa [finrank_euclideanSpace_fin] using hT
  have hy_vec : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin T)) ≠ 0 := by
    intro h; apply hy; funext t
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin T) ↦ v t) h
  have hvec := hasLaw_inner_div_norm_stdGaussian hdim
    (hasLaw_toLp_scaled_pi_gaussian hσ hX_ind hX) hy_vec
  rw [finrank_euclideanSpace_fin] at hvec
  refine hvec.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simpa only [inv_one, one_mul] using (sum_mul_div_norm_inv_mul hσ one_pos (fun t ↦ X t ω) y).symm

end FixedDirection

/-! ### Hotelling (1953) distribution for two independent isotropic Gaussians -/

section IndepGaussians

private lemma stdGaussian_singleton_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    stdGaussian E ({0} : Set E) = 0 := by
  have hmap := TauCeti.Probability.stdGaussian_map_norm_sq E
  have hpre : (fun x : E ↦ ‖x‖ ^ 2) ⁻¹' ({0} : Set ℝ) = ({0} : Set E) := by
    ext x; simp [mem_preimage, mem_singleton_iff]
  rw [← hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hmap]
  have hpos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  exact TauCeti.Probability.chiSquaredMeasure_singleton hpos 0

/-- **Hotelling (1953) theorem** for two independent standard Gaussian vectors
`X, Y ~ stdGaussian E` in a finite-dimensional real inner product space of dimension at least `2`:
the random direction cosine `⟪X, Y⟫_ℝ / (‖X‖ * ‖Y‖)` has law
`centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)`. -/
theorem hasLaw_inner_div_norm_indep_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    {X Y : Ω → E} (hXY : IndepFun X Y P)
    (hX : HasLaw X (stdGaussian E) P) (hY : HasLaw Y (stdGaussian E) P) :
    HasLaw (fun ω ↦ ⟪X ω, Y ω⟫_ℝ / (‖X ω‖ * ‖Y ω‖))
      (centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2)) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let f : E × E → ℝ := fun p ↦ ⟪p.1, p.2⟫_ℝ / (‖p.1‖ * ‖p.2‖)
  have hf : Measurable f := by fun_prop
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω)) ((stdGaussian E).prod (stdGaussian E)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).1 hXY
  have hmap_prod :
      ((stdGaussian E).prod (stdGaussian E)).map f =
        centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hf hs, Measure.prod_apply_symm (hf hs)]
    have hne : ∀ᵐ y ∂stdGaussian E, y ≠ 0 := by
      rw [ae_iff]
      simpa using stdGaussian_singleton_zero (by omega)
    have hae : ∀ᵐ y ∂stdGaussian E,
        stdGaussian E ((fun x ↦ (x, y)) ⁻¹' (f ⁻¹' s)) =
          centeredSymmetricBetaMeasure (((Module.finrank ℝ E : ℝ) - 1) / 2) s := by
      filter_upwards [hne] with y hy
      have hfixed := hasLaw_inner_div_norm_stdGaussian hdim (HasLaw.id (μ := stdGaussian E)) hy
      have hfx : Measurable (fun x : E ↦ f (x, y)) :=
        hf.comp (measurable_id.prodMk measurable_const)
      rw [← hfixed.map_eq]
      exact (Measure.map_apply hfx hs).symm
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  exact (HasLaw.mk hf.aemeasurable hmap_prod).fun_comp hprod

/-- Mean of the direction cosine of two independent standard Gaussian vectors is `0` when
`2 ≤ Module.finrank ℝ E`. -/
theorem integral_inner_div_norm_indep_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    {X Y : Ω → E} (hXY : IndepFun X Y P)
    (hX : HasLaw X (stdGaussian E) P) (hY : HasLaw Y (stdGaussian E) P) :
    P[fun ω ↦ ⟪X ω, Y ω⟫_ℝ / (‖X ω‖ * ‖Y ω‖)] = 0 := by
  have hc : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := half_pos (nat_sub_one_pos hdim)
  rw [(hasLaw_inner_div_norm_indep_stdGaussian hdim hXY hX hY).integral_eq,
    integral_id_centeredSymmetricBetaMeasure hc]

/-- Variance of the direction cosine of two independent standard Gaussian vectors is
`(Module.finrank ℝ E : ℝ)⁻¹` when `2 ≤ Module.finrank ℝ E`. -/
theorem variance_inner_div_norm_indep_stdGaussian
    {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : 2 ≤ Module.finrank ℝ E)
    {X Y : Ω → E} (hXY : IndepFun X Y P)
    (hX : HasLaw X (stdGaussian E) P) (hY : HasLaw Y (stdGaussian E) P) :
    Var[fun ω ↦ ⟪X ω, Y ω⟫_ℝ / (‖X ω‖ * ‖Y ω‖); P] = (Module.finrank ℝ E : ℝ)⁻¹ := by
  have hc : 0 < ((Module.finrank ℝ E : ℝ) - 1) / 2 := half_pos (nat_sub_one_pos hdim)
  rw [(hasLaw_inner_div_norm_indep_stdGaussian hdim hXY hX hY).variance_eq,
    variance_id_centeredSymmetricBetaMeasure hc]
  congr 1; ring

/-- Coordinate form of Hotelling's (1953) theorem assuming coordinatewise independence within
`X` and `Y` and vector-level independence between `X` and `Y`, for `T ≥ 2` and positive scales
`σ₁, σ₂`. -/
theorem hasLaw_sum_mul_div_norm_indep_gaussian_of_indepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} (hT : 2 ≤ T)
    {X Y : Fin T → Ω → ℝ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hX_ind : iIndepFun X P) (hY_ind : iIndepFun Y P)
    (hXY : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P)
    (hX : ∀ t, HasLaw (X t) (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw (fun ω ↦ (∑ t, X t ω * Y t ω) / (√(∑ t, X t ω ^ 2) * √(∑ t, Y t ω ^ 2)))
      (centeredSymmetricBetaMeasure (((T : ℝ) - 1) / 2)) P := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) := by
    simpa [finrank_euclideanSpace_fin] using hT
  let s₁ : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T) := fun v ↦ WithLp.toLp 2 (fun t ↦ σ₁⁻¹ * v t)
  let s₂ : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T) := fun v ↦ WithLp.toLp 2 (fun t ↦ σ₂⁻¹ * v t)
  have hs₁ : Measurable s₁ := (WithLp.measurable_toLp 2 (Fin T → ℝ)).comp
    (Measurable.of_eval fun t ↦ measurable_const.mul (measurable_pi_apply t))
  have hs₂ : Measurable s₂ := (WithLp.measurable_toLp 2 (Fin T → ℝ)).comp
    (Measurable.of_eval fun t ↦ measurable_const.mul (measurable_pi_apply t))
  have hcos := hasLaw_inner_div_norm_indep_stdGaussian hdim (hXY.comp hs₁ hs₂)
    (hasLaw_toLp_scaled_pi_gaussian hσ₁ hX_ind hX)
    (hasLaw_toLp_scaled_pi_gaussian hσ₂ hY_ind hY)
  rw [finrank_euclideanSpace_fin] at hcos
  refine hcos.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (sum_mul_div_norm_inv_mul hσ₁ hσ₂ (fun t ↦ X t ω) (fun t ↦ Y t ω)).symm

/-- Coordinate form of Hotelling's (1953) theorem for jointly independent i.i.d. families
`X : Fin T → Ω → ℝ` (`N(0, σ₁²)`) and `Y : Fin T → Ω → ℝ` (`N(0, σ₂²)`) with `2 ≤ T` and
`0 < σ₁, σ₂`. -/
theorem hasLaw_sum_mul_div_norm_indep_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} (hT : 2 ≤ T)
    {X Y : Fin T → Ω → ℝ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hXY : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ t, HasLaw (X t) (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    HasLaw (fun ω ↦ (∑ t, X t ω * Y t ω) / (√(∑ t, X t ω ^ 2) * √(∑ t, Y t ω ^ 2)))
      (centeredSymmetricBetaMeasure (((T : ℝ) - 1) / 2)) P := by
  have hX_ind : iIndepFun X P := hXY.precomp (g := Sum.inl) Sum.inl_injective
  have hY_ind : iIndepFun Y P := hXY.precomp (g := Sum.inr) Sum.inr_injective
  let S : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let U : Finset (Fin T ⊕ Fin T) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hSU : Disjoint S U := by
    rw [Finset.disjoint_left]
    intro k hkS hkU
    simp only [S, U, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hkS hkU
    rcases hkS with ⟨t, rfl⟩; rcases hkU with ⟨s, hs⟩
    exact Sum.inl_ne_inr hs.symm
  have hmeas : ∀ k, AEMeasurable (Sum.elim X Y k) P :=
    Sum.rec (fun t ↦ (hX t).aemeasurable) (fun t ↦ (hY t).aemeasurable)
  have hind := hXY.indepFun_finset₀ S U hSU hmeas
  let π₁ : (S → ℝ) → (Fin T → ℝ) := fun f t ↦
    f ⟨Sum.inl t, Finset.mem_map.2 ⟨t, Finset.mem_univ t, rfl⟩⟩
  let π₂ : (U → ℝ) → (Fin T → ℝ) := fun f t ↦
    f ⟨Sum.inr t, Finset.mem_map.2 ⟨t, Finset.mem_univ t, rfl⟩⟩
  have hXY_vec : IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P :=
    hind.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _ : Measurable π₁)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _ : Measurable π₂)
  exact hasLaw_sum_mul_div_norm_indep_gaussian_of_indepFun hT hσ₁ hσ₂ hX_ind hY_ind hXY_vec hX hY

/-- Mean of the coordinate cosine of two jointly independent i.i.d. centered Gaussian vectors is
`0` for `2 ≤ T`. -/
theorem integral_sum_mul_div_norm_indep_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} (hT : 2 ≤ T)
    {X Y : Fin T → Ω → ℝ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hXY : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ t, HasLaw (X t) (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    P[fun ω ↦ (∑ t, X t ω * Y t ω) / (√(∑ t, X t ω ^ 2) * √(∑ t, Y t ω ^ 2))] = 0 := by
  rw [(hasLaw_sum_mul_div_norm_indep_gaussian hT hσ₁ hσ₂ hXY hX hY).integral_eq,
    integral_id_centeredSymmetricBetaMeasure (half_pos (nat_sub_one_pos hT))]

/-- Variance of the coordinate cosine of two jointly independent i.i.d. centered Gaussian vectors
is `(T : ℝ)⁻¹` for `2 ≤ T`. -/
theorem variance_sum_mul_div_norm_indep_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ} (hT : 2 ≤ T)
    {X Y : Fin T → Ω → ℝ} {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hXY : iIndepFun (Sum.elim X Y) P)
    (hX : ∀ t, HasLaw (X t) (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hY : ∀ t, HasLaw (Y t) (gaussianReal 0 ⟨σ₂ ^ 2, sq_nonneg σ₂⟩) P) :
    Var[fun ω ↦ (∑ t, X t ω * Y t ω) / (√(∑ t, X t ω ^ 2) * √(∑ t, Y t ω ^ 2)); P] =
      (T : ℝ)⁻¹ := by
  rw [(hasLaw_sum_mul_div_norm_indep_gaussian hT hσ₁ hσ₂ hXY hX hY).variance_eq,
    variance_id_centeredSymmetricBetaMeasure (half_pos (nat_sub_one_pos hT))]
  congr 1; ring

end IndepGaussians

end ProbabilityTheory
