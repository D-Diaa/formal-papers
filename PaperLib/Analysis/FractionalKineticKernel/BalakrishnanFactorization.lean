module

public import PaperLib.Analysis.FractionalKineticKernel.AnisotropicSemigroup

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Inversion

/-!
# Balakrishnan `L¹` Factorization and Bessel-Damped Semigroup Domination

For `d : ℕ` and `0 < α < 2` on `EuclideanSpace ℝ (Fin d)`, this module establishes the
Balakrishnan `L¹` factorization of `(1 + P)(1 - Δ_x)^{-2}(1 - Δ_v)^{-2}` and deduces `L^∞`
domination of Bessel-damped initial data by time-weighted norms of the anisotropic kinetic
semigroup `e^{-tP}` under standard Lean axioms:

1. **`L¹` heat-perturbation bounds on product Bessel kernels**
   (`exists_integral_norm_anisoHeatProductKernel_convolution_besselProduct_sub_le`):
   `‖K_A(t) ⋆ B₄ - B₄‖_{L¹} ≤ C min(1, t)` for all `t > 0`.
2. **Scalar Balakrishnan integral and `L¹` multiplier kernel**
   (`balakrishnanGammaConst`, `balakrishnanAnisoBesselKernel`): absolute `L¹` integrability of
   `M_P = B₄ + c(α/2) ∫₀^∞ t^{-1-α/2} (B₄ - K_A(t) ⋆ B₄) dt`, Fourier identity
   `𝓕 M_P = (1 + P) 𝓕 B₄`, and single-step factorization `M_P ⋆ R₁ =ᵐ B₄`.
3. **Iterated convolutions, resolvent powers, and `L^∞` domination**
   (`iterConv`, `anisoResolventPowerKernel`, `besselProductKernel_four_mul_convolution_le`,
   `anisoSemigroupKernel_one_mem_l1_and_bessel_dom`): `M`-fold `L¹` factorization
   `M_P^{*M} ⋆ R₁^{*M} =ᵐ B_{4M}`, identification `R₁^{*M} =ᵐ R_M`, and pointwise bound
   `|(B_{4M} ⋆ f₀)(q)| ≤ ‖M_P‖₁^M (Γ(M - κ) / (M - 1)!) K`.

## Main declarations

* `exists_integral_norm_anisoHeatProductKernel_convolution_besselProduct_sub_le`
* `balakrishnanGammaConst`, `balakrishnanGammaConst_pos`,
  `balakrishnanGammaConst_mul_integral_eq_rpow`
* `balakrishnanAnisoBesselKernel`, `integrable_balakrishnanAnisoBesselKernel`,
  `fourier_balakrishnanAnisoBesselKernel`,
  `balakrishnanAnisoBesselKernel_convolution_anisoResolventKernel`
* `iterConv`, `iterConv_balakrishnanAnisoBesselKernel_convolution_anisoResolventKernel`,
  `anisoResolventPowerKernel`, `fourier_anisoResolventPowerKernel`,
  `iterConv_anisoResolventKernel_ae_eq`, `anisoResolventPowerKernel_convolution_le`,
  `besselProductKernel_four_mul_convolution_le`,
  `anisoSemigroupKernel_one_mem_l1_and_bessel_dom`
-/

public section
noncomputable section

namespace FractionalKineticKernel

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap
  Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "ProdEuc " d:max => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
local notation "LpProdEuc " d:max =>
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))

local instance instIsAddLeftInvariantVolumeProdEucBalak (d : ℕ) :
    (volume : Measure (ProdEuc d)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

local instance instIsAddRightInvariantVolumeProdEucBalak (d : ℕ) :
    (volume : Measure (ProdEuc d)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]; infer_instance

local instance instIsNegInvariantVolumeProdEucBalak (d : ℕ) :
    (volume : Measure (ProdEuc d)).IsNegInvariant :=
  ⟨by rw [Measure.neg_def, Measure.volume_eq_prod, show (Neg.neg : ProdEuc d → ProdEuc d) =
        Prod.map Neg.neg Neg.neg from rfl,
      ← Measure.map_prod_map volume volume measurable_neg measurable_neg, Measure.map_neg_eq_self]⟩

section Helpers

private lemma integrable_withLp_iff {d : ℕ} {F : Type*} [NormedAddCommGroup F] (f : ProdEuc d → F) :
    Integrable (fun p : LpProdEuc d ↦ f (WithLp.ofLp p)) volume ↔ Integrable f volume :=
  (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (ProdEuc d)).symm.measurableEmbedding

private lemma integral_withLp_eq {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ProdEuc d → F) : ∫ p : LpProdEuc d, f (WithLp.ofLp p) = ∫ p : ProdEuc d, f p :=
  (WithLp.volume_preserving_ofLp (Euc d) (Euc d)).integral_comp
    (MeasurableEquiv.toLp 2 (ProdEuc d)).symm.measurableEmbedding f

private lemma fourier_withLp_convolution_real {d : ℕ} {f g : ProdEuc d → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ ((f ⋆ g) (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) =
      𝓕 (fun p : LpProdEuc d ↦ (f (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) *
        𝓕 (fun p : LpProdEuc d ↦ (g (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) := by
  have hconv : (fun p : LpProdEuc d ↦ ((f ⋆ g) (WithLp.ofLp p) : ℂ)) =
      (fun p : LpProdEuc d ↦ (f (WithLp.ofLp p) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun p : LpProdEuc d ↦ (g (WithLp.ofLp p) : ℂ)) := by
    ext p; simp only [convolution_def, ContinuousLinearMap.lsmul_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    rw [← integral_withLp_eq (fun q ↦ f q * g (WithLp.ofLp p - q)), ← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun q ↦ by simp [WithLp.ofLp_sub])
  rw [hconv]
  exact Real.fourier_mul_convolution_eq
    (Complex.ofRealCLM.integrable_comp ((integrable_withLp_iff f).mpr hf))
    (Complex.ofRealCLM.integrable_comp ((integrable_withLp_iff g).mpr hg)) (WithLp.toLp 2 (ξ, η))

private lemma fourier_ofReal_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : E → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : E) :
    𝓕 (fun x : E ↦ ((f x + g x : ℝ) : ℂ)) ξ =
      𝓕 (fun x : E ↦ (f x : ℂ)) ξ + 𝓕 (fun x : E ↦ (g x : ℂ)) ξ := by
  have hfi : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (f x : ℂ)) volume :=
    (Real.fourierIntegral_convergent_iff ξ).mpr (Complex.ofRealCLM.integrable_comp hf)
  have hgi : Integrable (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (g x : ℂ)) volume :=
    (Real.fourierIntegral_convergent_iff ξ).mpr (Complex.ofRealCLM.integrable_comp hg)
  rw [Real.fourier_eq, show (fun x : E ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • ((f x + g x : ℝ) : ℂ)) = fun x ↦
      𝐞 (-⟪x, ξ⟫_ℝ) • (f x : ℂ) + 𝐞 (-⟪x, ξ⟫_ℝ) • (g x : ℂ) by ext x; simp [smul_add],
    integral_add hfi hgi, ← Real.fourier_eq, ← Real.fourier_eq]

private lemma fourier_ofReal_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f g : E → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : E) :
    𝓕 (fun x : E ↦ ((f x - g x : ℝ) : ℂ)) ξ =
      𝓕 (fun x : E ↦ (f x : ℂ)) ξ - 𝓕 (fun x : E ↦ (g x : ℂ)) ξ := by
  simpa [sub_eq_add_neg] using (fourier_ofReal_add hf hg.neg ξ).trans <| by
    congr 1; rw [Real.fourier_eq, Real.fourier_eq, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by simp)

private lemma ae_eq_of_fourier_eq_single {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hF : ∀ ξ : E, 𝓕 (fun x ↦ (f x : ℂ)) ξ = 𝓕 (fun x ↦ (g x : ℂ)) ξ) : f =ᵐ[volume] g := by
  let h : E → ℂ := fun x ↦ ((f x - g x : ℝ) : ℂ)
  have hh : Integrable h volume := Complex.ofRealCLM.integrable_comp (hf.sub hg)
  have hFh : ∀ ξ : E, 𝓕 h ξ = 0 := fun ξ ↦ by
    change 𝓕 (fun x ↦ ((f x - g x : ℝ) : ℂ)) ξ = 0
    rw [fourier_ofReal_sub hf hg ξ, hF ξ, sub_self]
  have hh1 : MemLp h 1 volume := memLp_one_iff_integrable.mpr hh
  let u : Lp ℂ 1 (volume : Measure E) := hh1.toLp h
  have hdist : 𝓕 (u : 𝓢'(E, ℂ)) = ((0 : Lp ℂ 1 (volume : Measure E)) : 𝓢'(E, ℂ)) := by
    ext φ; rw [Lp.fourier_toTemperedDistribution_apply u hh hh1.coeFn_toLp φ,
      Lp.toTemperedDistribution_zero, zero_apply]; simp [hFh]
  have hinv0 : 𝓕⁻ ((0 : Lp ℂ 1 (volume : Measure E)) : E → ℂ) = 0 := by
    ext x; rw [(Real.fourierInv_congr_ae (Lp.coeFn_zero ℂ 1 (volume : Measure E))) x,
      Real.fourierInv_eq]; simp
  exact (hh1.coeFn_toLp.symm.trans ((Lp.ae_eq_fourierInv_of_fourier_eq hdist).trans
    (.of_forall fun x ↦ congr_fun hinv0 x))).mono fun x hx ↦
    sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hx)

private lemma ae_eq_of_fourier_withLp_eq {d : ℕ} {f g : ProdEuc d → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hF : ∀ ξ η : Euc d,
      𝓕 (fun p : LpProdEuc d ↦ (f (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) =
        𝓕 (fun p : LpProdEuc d ↦ (g (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η))) :
    f =ᵐ[volume] g :=
  (WithLp.volume_preserving_toLp (Euc d) (Euc d)).quasiMeasurePreserving.ae_eq_comp <|
    ae_eq_of_fourier_eq_single ((integrable_withLp_iff f).mpr hf)
      ((integrable_withLp_iff g).mpr hg) fun ζ ↦ hF ζ.fst ζ.snd

private lemma convolution_prodMul {d : ℕ} (u₁ u₂ w₁ w₂ : Euc d → ℝ) (x v : Euc d) :
    ((fun p : ProdEuc d ↦ u₁ p.1 * w₁ p.2) ⋆ (fun p : ProdEuc d ↦ u₂ p.1 * w₂ p.2)) (x, v) =
      (u₁ ⋆ u₂) x * (w₁ ⋆ w₂) v := by
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Prod.fst_sub,
    Prod.snd_sub]
  rw [show (fun q : ProdEuc d ↦ u₁ q.1 * w₁ q.2 * (u₂ (x - q.1) * w₂ (v - q.2))) =
      fun q ↦ (u₁ q.1 * u₂ (x - q.1)) * (w₁ q.2 * w₂ (v - q.2)) by ext q; ring,
    Measure.volume_eq_prod,
    integral_prod_mul (fun a ↦ u₁ a * u₂ (x - a)) (fun b ↦ w₁ b * w₂ (v - b))]

private lemma integrable_fourierChar_smul_prod {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    [SFinite μ] {d : ℕ} {H : ι → ProdEuc d → ℝ}
    (hH : Integrable (Function.uncurry H) (μ.prod volume)) (ξ η : Euc d) :
    Integrable (Function.uncurry fun u (p : LpProdEuc d) ↦
      Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) • (H u (WithLp.ofLp p) : ℂ))
      (μ.prod volume) := by
  have hbase := ((MeasurePreserving.id μ).prod
    (WithLp.volume_preserving_ofLp (Euc d) (Euc d))).integrable_comp_of_integrable hH
  have hchar : Measurable (fun q : ι × LpProdEuc d ↦
      (Real.fourierChar (-⟪q.2, WithLp.toLp 2 (ξ, η)⟫_ℝ) : ℂ)) :=
    ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg).measurable.comp
      measurable_snd
  exact hbase.norm.mono' (hchar.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable))
    (.of_forall fun ⟨u, p⟩ ↦ by simp [Function.uncurry_apply_pair, Circle.smul_def])

private lemma integral_norm_convolution_le {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] {f g : G → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x : G, |(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x| ∂μ ≤
      (∫ x : G, |f x| ∂μ) * ∫ y : G, |g y| ∂μ := by
  have hconv := hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg
  have hint_prod : Integrable (Function.uncurry fun x y : G ↦ |f y| * |g (x - y)|) (μ.prod μ) :=
    (hf.abs.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hg.abs).congr
      (.of_forall fun ⟨x, y⟩ ↦ by simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul])
  have hpt : ∀ x : G, |(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x| ≤
      ∫ y : G, |f y| * |g (x - y)| ∂μ := fun x ↦ by
    rw [convolution_def, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun y ↦ by dsimp only; simp [Real.norm_eq_abs]))
  calc ∫ x : G, |(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g) x| ∂μ
      ≤ ∫ x : G, (∫ y : G, |f y| * |g (x - y)| ∂μ) ∂μ :=
          integral_mono hconv.abs hint_prod.integral_prod_left hpt
    _ = ∫ y : G, (∫ x : G, |f y| * |g (x - y)| ∂μ) ∂μ := integral_integral_swap hint_prod
    _ = (∫ y : G, |f y| ∂μ) * ∫ z : G, |g z| ∂μ := by
        simp_rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ |g x|), integral_mul_const]

private lemma convolution_assoc_of_integrable_bdd {d : ℕ} {g₁ g₂ f : ProdEuc d → ℝ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hf_meas : AEStronglyMeasurable f volume)
    {M : ℝ} (hfM : ∀ᵐ p : ProdEuc d ∂volume, |f p| ≤ M) :
    (g₁ ⋆ g₂) ⋆ f = g₁ ⋆ (g₂ ⋆ f) := by
  ext q
  have hF_int : Integrable (Function.uncurry fun z y : ProdEuc d ↦
      g₁ y * g₂ (z - y) * f (q - z)) (volume.prod volume) := by
    refine ((hg₁.norm.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
        hg₂.norm).const_mul M).mono'
      ((hg₁.aestronglyMeasurable.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ)
        hg₂.aestronglyMeasurable).mul ((hf_meas.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving).comp_fst)) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ((Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving.ae hfM)] with ⟨z, y⟩ hp
    dsimp only [Function.uncurry_apply_pair, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hp ⊢
    simp_rw [Real.norm_eq_abs]; rw [abs_mul, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  calc ∫ z : ProdEuc d, (∫ y : ProdEuc d, g₁ y * g₂ (z - y)) * f (q - z)
      = ∫ z : ProdEuc d, ∫ y : ProdEuc d, g₁ y * g₂ (z - y) * f (q - z) :=
          integral_congr_ae (.of_forall fun z ↦ (integral_mul_const _ _).symm)
    _ = ∫ y : ProdEuc d, ∫ z : ProdEuc d, g₁ y * g₂ (z - y) * f (q - z) :=
          integral_integral_swap hF_int
    _ = ∫ y : ProdEuc d, g₁ y * ∫ z : ProdEuc d, g₂ (z - y) * f (q - z) :=
          integral_congr_ae (.of_forall fun y ↦ by
            dsimp only; rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring))
    _ = ∫ y : ProdEuc d, g₁ y * ∫ w : ProdEuc d, g₂ w * f (q - y - w) :=
          integral_congr_ae (.of_forall fun y ↦ congrArg (g₁ y * ·) <| by
            rw [← integral_add_right_eq_self (fun z : ProdEuc d ↦ g₂ (z - y) * f (q - z)) y]
            exact integral_congr_ae (.of_forall fun w ↦ by
              dsimp only; rw [add_sub_cancel_right, sub_add_eq_sub_sub_swap]))

end Helpers

/-! ### 1. `L¹` Perturbation Bounds for Heat Kernels on Product Bessel Kernels -/

section HeatBesselPerturbation

private lemma continuous_heatKernel' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) : Continuous (TauCeti.heatKernel t : E → ℝ) := by
  rw [show (TauCeti.heatKernel t : E → ℝ) = fun x ↦ (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (4 * t)) from funext (TauCeti.heatKernel_apply t)]; fun_prop

private lemma measurable_heatKernel_uncurry_nnreal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) := by
  rw [show (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) =
      fun p : ℝ≥0 × E ↦ (4 * π * (p.1 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 : ℝ))) from funext fun _ ↦ TauCeti.heatKernel_apply _ _]
  exact ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).pow_const _).mul
    (Real.continuous_exp.measurable.comp (((continuous_norm.measurable.comp
      measurable_snd).pow_const 2).neg.div (measurable_const.mul
        (measurable_subtype_coe.comp measurable_fst))))

private lemma measurable_heatKernel_real_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (Function.uncurry fun (w : ℝ) (v : E) ↦ TauCeti.heatKernel (w / (2 * π) ^ 2) v) := by
  rw [show (Function.uncurry fun (w : ℝ) (v : E) ↦ TauCeti.heatKernel (w / (2 * π) ^ 2) v) =
      fun p : ℝ × E ↦ (4 * π * (p.1 / (2 * π) ^ 2)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 / (2 * π) ^ 2))) from
    funext fun _ ↦ TauCeti.heatKernel_apply _ _]
  exact ((measurable_const.mul (measurable_fst.div_const _)).pow_const _).mul
    (Real.continuous_exp.measurable.comp (((continuous_norm.measurable.comp
      measurable_snd).pow_const 2).neg.div (measurable_const.mul (measurable_fst.div_const _))))

private lemma besselKernel_two_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) :
    TauCeti.besselKernel 2 v =
      ∫ w in Ioi (0 : ℝ), Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v := by
  rw [TauCeti.besselKernel_def, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, inv_one, one_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by simp

private lemma measurable_besselKernel_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measurable (TauCeti.besselKernel 4 : E → ℝ) := by
  have hm : Measurable (Function.uncurry fun (w : ℝ) (v : E) ↦
      w ^ ((4 : ℝ) / 2 - 1) * Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v) :=
    ((measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul
      measurable_heatKernel_real_uncurry
  simp_rw [show (TauCeti.besselKernel 4 : E → ℝ) = fun x ↦ (Real.Gamma (4 / 2))⁻¹ *
      ∫ w in Ioi (0 : ℝ), Function.uncurry (fun (w : ℝ) (v : E) ↦
        w ^ ((4 : ℝ) / 2 - 1) * Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v) (w, x)
      from funext (TauCeti.besselKernel_def 4)]
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_left.measurable

private lemma integrableOn_exp_neg_Ioi (c : ℝ) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Ioi c) volume :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr one_pos) c).congr_fun (fun _ _ ↦ by simp)
    measurableSet_Ioi

private lemma integral_exp_neg_Ioi (c : ℝ) : ∫ w in Ioi c, Real.exp (-w) = Real.exp (-c) := by
  simpa using integral_exp_mul_Ioi (neg_lt_zero.mpr one_pos) c

private lemma integrable_besselTwo_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Integrable (Function.uncurry fun (w : ℝ) (v : E) ↦
      Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hmeas : Measurable (Function.uncurry fun (w : ℝ) (v : E) ↦
      Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v) :=
    (Real.continuous_exp.measurable.comp measurable_fst.neg).mul measurable_heatKernel_real_uncurry
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖Function.uncurry (fun (w : ℝ) (v : E) ↦ Real.exp (-w) *
    TauCeti.heatKernel (w / (2 * π) ^ 2) v) q‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) < ⊤
  rw [lintegral_prod _ hmeas.eNorm.aemeasurable]; simp only [Function.uncurry_apply_pair]
  have hinner : ∀ w ∈ Ioi (0 : ℝ),
      ∫⁻ v : E, ‖Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v‖ₑ =
        ENNReal.ofReal (Real.exp (-w)) := fun w hw ↦ by
    have ht : 0 < w / (2 * π) ^ 2 := div_pos hw (by positivity)
    rw [show (∫⁻ v : E, ‖Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v‖ₑ) =
        ∫⁻ v : E, ENNReal.ofReal (Real.exp (-w)) *
          ENNReal.ofReal (TauCeti.heatKernel (w / (2 * π) ^ 2) v) from lintegral_congr fun v ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _)
              (TauCeti.heatKernel_pos ht v).le), ENNReal.ofReal_mul (Real.exp_nonneg _)],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel ht)
        (.of_forall fun v ↦ (TauCeti.heatKernel_pos ht v).le),
      TauCeti.integral_heatKernel ht, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_lt_top

private lemma heatKernel_convolution_besselKernel_two_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : ℝ} (hu : 0 < u) (v : E) :
    (TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v =
      ∫ w in Ioi ((2 * π) ^ 2 * u),
        Real.exp (-(w - (2 * π) ^ 2 * u)) * TauCeti.heatKernel (w / (2 * π) ^ 2) v := by
  let F : E → ℝ → ℝ := fun y r ↦
    TauCeti.heatKernel u y * (Real.exp (-r) * TauCeti.heatKernel (r / (2 * π) ^ 2) (v - y))
  have hmeas_F : Measurable (Function.uncurry F) :=
    ((continuous_heatKernel' u).measurable.comp measurable_fst).mul
      ((Real.continuous_exp.measurable.comp measurable_snd.neg).mul
        (measurable_heatKernel_real_uncurry.comp
          (measurable_snd.prodMk (measurable_const.sub measurable_fst))))
  have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hmeas_F.aestronglyMeasurable, ?_⟩
    change (∫⁻ q, ‖Function.uncurry F q‖ₑ ∂(volume.prod (volume.restrict (Ioi (0 : ℝ))))) < ⊤
    rw [lintegral_prod_symm _ hmeas_F.eNorm.aemeasurable]; simp only [Function.uncurry_apply_pair]
    set M : ℝ := (4 * π * u) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    have hM_nn : 0 ≤ M := by positivity
    have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫⁻ y : E, ‖F y r‖ₑ ≤ ENNReal.ofReal (M * Real.exp (-r)) :=
      fun r hr ↦ by
        have ht : 0 < r / (2 * π) ^ 2 := div_pos hr (by positivity)
        calc ∫⁻ y : E, ‖F y r‖ₑ
            ≤ ∫⁻ y : E, ENNReal.ofReal (M * Real.exp (-r)) *
                ENNReal.ofReal (TauCeti.heatKernel (r / (2 * π) ^ 2) (v - y)) :=
              lintegral_mono fun y ↦ by
                rw [Real.eNorm_eq_ofReal (mul_nonneg (TauCeti.heatKernel_pos hu y).le
                    (mul_nonneg (Real.exp_nonneg _) (TauCeti.heatKernel_pos ht _).le)),
                  ← ENNReal.ofReal_mul (mul_nonneg hM_nn (Real.exp_nonneg _))]
                exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
                  (TauCeti.heatKernel_le hu y) (mul_nonneg (Real.exp_nonneg _)
                    (TauCeti.heatKernel_pos ht _).le)).trans_eq (by ring))
          _ = ENNReal.ofReal (M * Real.exp (-r)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                (Measure.measurePreserving_sub_left volume v).lintegral_comp_emb
                  (measurableEmbedding_subLeft v)
                  (fun y ↦ ENNReal.ofReal (TauCeti.heatKernel (r / (2 * π) ^ 2) y)),
                ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel ht)
                  (.of_forall fun y ↦ (TauCeti.heatKernel_pos ht y).le),
                TauCeti.integral_heatKernel ht, ENNReal.ofReal_one, mul_one]
    refine (setLIntegral_mono' measurableSet_Ioi hinner).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi 0).const_mul M)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ mul_nonneg hM_nn (Real.exp_nonneg _))]
    exact ENNReal.ofReal_lt_top
  rw [convolution_def, show (∫ y : E, (ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.heatKernel u y)
      (TauCeti.besselKernel 2 (v - y))) = ∫ y : E, ∫ r in Ioi (0 : ℝ), F y r from
    integral_congr_ae (.of_forall fun y ↦ by
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, besselKernel_two_eq,
        ← integral_const_mul]; rfl), integral_integral_swap hF_int]
  have hconv : (∫ r in Ioi (0 : ℝ), ∫ y : E, F y r) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-r) * TauCeti.heatKernel (u + r / (2 * π) ^ 2) v := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [show (fun y : E ↦ F y r) = fun y ↦ Real.exp (-r) * (TauCeti.heatKernel u y *
        TauCeti.heatKernel (r / (2 * π) ^ 2) (v - y)) by ext y; dsimp [F]; ring, integral_const_mul]
    change Real.exp (-r) * (TauCeti.heatKernel u ⋆ TauCeti.heatKernel (r / (2 * π) ^ 2)) v = _
    rw [TauCeti.heatKernel_convolution_heatKernel hu (by positivity)]
  let c : ℝ := (2 * π) ^ 2 * u
  rw [hconv, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi c).indicator fun w ↦
      Real.exp (-(w - c)) * TauCeti.heatKernel (w / (2 * π) ^ 2) v) c]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  dsimp only; by_cases hr : 0 < r
  · simp only [indicator_of_mem (mem_Ioi.mpr hr),
      indicator_of_mem (mem_Ioi.mpr (by linarith : c < r + c))]
    rw [add_sub_cancel_right, show u + r / (2 * π) ^ 2 = (r + c) / (2 * π) ^ 2 by
      dsimp [c]; field_simp; ring]
  · simp only [indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr),
      indicator_of_notMem (show r + c ∉ Ioi c from fun h ↦ hr (by linarith [mem_Ioi.mp h]))]

private lemma exists_integral_norm_heatKernel_convolution_besselKernel_two_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      ∫ v : E, |(TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v - TauCeti.besselKernel 2 v| ≤
        C * min 1 u := by
  refine ⟨2 * (2 * π) ^ 2, by positivity, fun u hu ↦ ?_⟩
  let c : ℝ := (2 * π) ^ 2 * u
  have hc_pos : 0 < c := by positivity
  let K₂ : ℝ → E → ℝ := fun w v ↦ Real.exp (-w) * TauCeti.heatKernel (w / (2 * π) ^ 2) v
  have hK₂ := integrable_besselTwo_prod (E := E)
  have hI₁_prod : Integrable (Function.uncurry K₂) ((volume.restrict (Ioc 0 c)).prod volume) :=
    hK₂.mono_measure (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)
  have hI₂_prod : Integrable (Function.uncurry K₂) ((volume.restrict (Ioi c)).prod volume) :=
    hK₂.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioi_subset_Ioi hc_pos.le) le_rfl) le_rfl)
  let I₁ : E → ℝ := fun v ↦ ∫ w in Ioc (0 : ℝ) c, K₂ w v
  let I₂ : E → ℝ := fun v ↦ ∫ w in Ioi c, K₂ w v
  have hI₁_int : Integrable I₁ volume := hI₁_prod.integral_prod_right
  have hI₂_int : Integrable I₂ volume := hI₂_prod.integral_prod_right
  have hpt_ae : ∀ᵐ v : E ∂volume,
      |(TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v - TauCeti.besselKernel 2 v| ≤
        (Real.exp c - 1) * I₂ v + I₁ v := by
    filter_upwards [hK₂.prod_left_ae] with v (hv_int : IntegrableOn (fun w ↦ K₂ w v) (Ioi 0) volume)
    have hbes : TauCeti.besselKernel 2 v = I₁ v + I₂ v := by
      rw [besselKernel_two_eq, ← Ioc_union_Ioi_eq_Ioi hc_pos.le]
      exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hv_int.mono_set Ioc_subset_Ioi_self) (hv_int.mono_set (Ioi_subset_Ioi hc_pos.le))
    have hconv : (TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v = Real.exp c * I₂ v := by
      rw [heatKernel_convolution_besselKernel_two_eq hu v, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by
        dsimp only [K₂]; rw [show -(w - c) = c + -w by ring, Real.exp_add, mul_assoc]
    have hI1_nn : 0 ≤ I₁ v := setIntegral_nonneg measurableSet_Ioc fun w hw ↦
      mul_nonneg (Real.exp_nonneg _) (TauCeti.heatKernel_pos (div_pos hw.1 (by positivity)) v).le
    have hI2_nn : 0 ≤ I₂ v := setIntegral_nonneg measurableSet_Ioi fun w hw ↦
      mul_nonneg (Real.exp_nonneg _)
        (TauCeti.heatKernel_pos (div_pos (hc_pos.trans hw) (by positivity)) v).le
    rw [hconv, hbes, show Real.exp c * I₂ v - (I₁ v + I₂ v) = (Real.exp c - 1) * I₂ v - I₁ v by
      ring]
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hc_pos.le)) hI2_nn),
        abs_of_nonneg hI1_nn])
  have hI₁_val : ∫ v : E, I₁ v = 1 - Real.exp (-c) := by
    have hswap : ∫ v : E, I₁ v = ∫ w in Ioc (0 : ℝ) c, Real.exp (-w) :=
      (integral_integral_swap hI₁_prod).symm.trans <| setIntegral_congr_fun measurableSet_Ioc
        fun w hw ↦ by
          dsimp only [Function.uncurry_apply_pair, K₂]
          rw [integral_const_mul, TauCeti.integral_heatKernel (div_pos hw.1 (by positivity)),
            mul_one]
    have hunion := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_exp_neg_Ioi 0).mono_set Ioc_subset_Ioi_self) (integrableOn_exp_neg_Ioi c)
    rw [Ioc_union_Ioi_eq_Ioi hc_pos.le, integral_exp_neg_Ioi 0, integral_exp_neg_Ioi c,
      neg_zero, Real.exp_zero] at hunion; linarith
  have hI₂_val : ∫ v : E, I₂ v = Real.exp (-c) :=
    ((integral_integral_swap hI₂_prod).symm.trans <| setIntegral_congr_fun measurableSet_Ioi
      fun w hw ↦ by
        dsimp only [Function.uncurry_apply_pair, K₂]
        rw [integral_const_mul,
          TauCeti.integral_heatKernel (div_pos (hc_pos.trans hw) (by positivity)), mul_one]).trans
      (integral_exp_neg_Ioi c)
  have hint_lhs : Integrable (fun v : E ↦
      |(TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v - TauCeti.besselKernel 2 v|) volume :=
    (((TauCeti.integrable_heatKernel hu).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (TauCeti.integrable_besselKernel two_pos)).sub (TauCeti.integrable_besselKernel two_pos)).abs
  calc ∫ v : E, |(TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v - TauCeti.besselKernel 2 v|
      ≤ ∫ v : E, ((Real.exp c - 1) * I₂ v + I₁ v) :=
          integral_mono_ae hint_lhs ((hI₂_int.const_mul _).add hI₁_int) hpt_ae
    _ = (Real.exp c - 1) * Real.exp (-c) + (1 - Real.exp (-c)) := by
          rw [integral_add (hI₂_int.const_mul _) hI₁_int, integral_const_mul, hI₂_val, hI₁_val]
    _ = 2 * (1 - Real.exp (-c)) := by
          rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, two_mul]
    _ ≤ 2 * (2 * π) ^ 2 * min 1 u := by
          have h1 : 1 - Real.exp (-c) ≤ min 1 c :=
            le_min (by linarith [Real.exp_pos (-c)]) (by linarith [Real.add_one_le_exp (-c)])
          have h2 : min 1 c ≤ (2 * π) ^ 2 * min 1 u := by
            rcases le_or_gt 1 u with hu1 | hu1
            · rw [min_eq_left hu1, mul_one]; exact min_le_of_left_le (by nlinarith [Real.two_le_pi])
            · rw [min_eq_right hu1.le]; exact min_le_right _ _
          linarith

private lemma exists_integral_norm_heatKernel_convolution_besselKernel_four_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      ∫ v : E, |(TauCeti.heatKernel u ⋆ TauCeti.besselKernel 4) v - TauCeti.besselKernel 4 v| ≤
        C * min 1 u := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_integral_norm_heatKernel_convolution_besselKernel_two_sub_le (E := E)
  refine ⟨C, hC_pos, fun u hu ↦ ?_⟩
  have hKu := TauCeti.integrable_heatKernel (E := E) hu
  have hi2 := TauCeti.integrable_besselKernel (E := E) two_pos
  have hi4 := TauCeti.integrable_besselKernel (E := E) (by norm_num : (0 : ℝ) < 4)
  let diff₂ : E → ℝ := fun v ↦ (TauCeti.heatKernel u ⋆ TauCeti.besselKernel 2) v -
    TauCeti.besselKernel 2 v
  have hdiff₂_int : Integrable diff₂ volume :=
    (hKu.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi2).sub hi2
  have hae : (fun v : E ↦ (TauCeti.heatKernel u ⋆ TauCeti.besselKernel 4) v -
      TauCeti.besselKernel 4 v) =ᵐ[volume] diff₂ ⋆ TauCeti.besselKernel 2 := by
    refine ae_eq_of_fourier_eq_single
      ((hKu.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi4).sub hi4)
      (hdiff₂_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi2) fun ξ ↦ ?_
    have hF_conv : ∀ {a b : E → ℝ} (_ : Integrable a volume) (_ : Integrable b volume),
        𝓕 (fun x : E ↦ (((a ⋆ b) x : ℝ) : ℂ)) ξ =
          𝓕 (fun x : E ↦ (a x : ℂ)) ξ * 𝓕 (fun x : E ↦ (b x : ℂ)) ξ := fun {a b} ha hb ↦ by
      have hc : (fun x : E ↦ (((a ⋆ b) x : ℝ) : ℂ)) =
          (fun x : E ↦ (a x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x : E ↦ (b x : ℂ)) := by
        ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply,
          ContinuousLinearMap.mul_apply', smul_eq_mul, ← integral_complex_ofReal]
        exact integral_congr_ae (.of_forall fun y ↦ Complex.ofReal_mul _ _)
      have hfm := Real.fourier_mul_convolution_eq (Complex.ofRealCLM.integrable_comp ha)
        (Complex.ofRealCLM.integrable_comp hb) ξ
      dsimp only [Complex.ofRealCLM_apply] at hfm; rw [hc, hfm]
    rw [fourier_ofReal_sub (hKu.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi4) hi4,
      hF_conv hKu hi4, hF_conv hdiff₂_int hi2,
      fourier_ofReal_sub (hKu.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi2) hi2,
      hF_conv hKu hi2, TauCeti.fourier_besselKernel two_pos ξ,
      TauCeti.fourier_besselKernel (by norm_num : (0 : ℝ) < 4) ξ,
      show (1 + ‖ξ‖ ^ 2) ^ (-(4 : ℝ) / 2) = (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2) *
        (1 + ‖ξ‖ ^ 2) ^ (-(2 : ℝ) / 2) by
        rw [← Real.rpow_add (by positivity : 0 < 1 + ‖ξ‖ ^ 2)]; congr 1; norm_num,
      Complex.ofReal_mul]; ring
  calc ∫ v : E, |(TauCeti.heatKernel u ⋆ TauCeti.besselKernel 4) v - TauCeti.besselKernel 4 v|
      = ∫ v : E, |(diff₂ ⋆ TauCeti.besselKernel 2) v| :=
          integral_congr_ae (hae.mono fun v hv ↦ by dsimp only at hv ⊢; rw [hv])
    _ ≤ (∫ v : E, |diff₂ v|) * ∫ y : E, |TauCeti.besselKernel 2 y| :=
          integral_norm_convolution_le hdiff₂_int hi2
    _ = ∫ v : E, |diff₂ v| := by
          rw [show (fun y : E ↦ |TauCeti.besselKernel 2 y|) = TauCeti.besselKernel 2 from
              funext fun y ↦ abs_of_nonneg (TauCeti.besselKernel_nonneg two_pos y),
            TauCeti.integral_besselKernel two_pos, mul_one]
    _ ≤ C * min 1 u := hC u hu

private lemma exists_integral_norm_fracHeatKernel_convolution_besselKernel_four_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∫ x : E, |(TauCeti.RealFracSobolev.fracHeatKernel s t ⋆ TauCeti.besselKernel 4) x -
          TauCeti.besselKernel 4 x| ≤ C * min 1 t := by
  obtain ⟨C_h, hC_h_pos, hC_h⟩ :=
    exists_integral_norm_heatKernel_convolution_besselKernel_four_sub_le (E := E)
  have hc_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨C_h * (1 - Real.exp (-1))⁻¹, by positivity, fun t ht ↦ ?_⟩
  let μ := TauCeti.RealFracSobolev.fracSubordinatorMeasure s t
  have : IsProbabilityMeasure μ :=
    TauCeti.RealFracSobolev.isProbabilityMeasure_fracSubordinatorMeasure hs0 hs1.le ht.le
  have hsing : ∀ᵐ u : ℝ≥0 ∂μ, u ≠ 0 := compl_mem_ae_iff.mpr
    (TauCeti.RealFracSobolev.fracSubordinatorMeasure_singleton_zero hs0 hs1.le ht)
  have hker_meas : Measurable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦
      |(TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x - TauCeti.besselKernel 4 x|) :=
    continuous_abs.measurable.comp ((((measurable_heatKernel_uncurry_nnreal.comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_besselKernel_four.comp ((measurable_snd.comp measurable_fst).sub
          measurable_snd))).stronglyMeasurable.integral_prod_right.measurable).sub
        (measurable_besselKernel_four.comp measurable_snd))
  have hpt : ∀ x : E,
      |(TauCeti.RealFracSobolev.fracHeatKernel s t ⋆ TauCeti.besselKernel 4) x -
          TauCeti.besselKernel 4 x| ≤
        ∫ u : ℝ≥0, |(TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x -
            TauCeti.besselKernel 4 x| ∂μ := fun x ↦ by
    let G : ℝ≥0 → E → ℝ := fun u y ↦ TauCeti.heatKernel (u : ℝ) y * TauCeti.besselKernel 4 (x - y)
    have hG_meas : Measurable (Function.uncurry G) :=
      (measurable_heatKernel_uncurry_nnreal.comp (measurable_fst.prodMk measurable_snd)).mul
        (measurable_besselKernel_four.comp (measurable_const.sub measurable_snd))
    have hG_int : Integrable (Function.uncurry G) (μ.prod volume) := by
      refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
      change (∫⁻ q, ‖Function.uncurry G q‖ₑ ∂(μ.prod volume)) < ⊤
      rw [lintegral_prod _ hG_meas.eNorm.aemeasurable]; simp only [Function.uncurry_apply_pair, G]
      have hbes1 : ∫⁻ y : E, ‖TauCeti.besselKernel 4 (x - y)‖ₑ = 1 := by
        rw [(Measure.measurePreserving_sub_left volume x).lintegral_comp_emb
            (measurableEmbedding_subLeft x) (fun y ↦ ‖TauCeti.besselKernel 4 y‖ₑ),
          show (∫⁻ y : E, ‖TauCeti.besselKernel 4 y‖ₑ) =
            ∫⁻ y : E, ENNReal.ofReal (TauCeti.besselKernel 4 y) from lintegral_congr fun y ↦
            Real.eNorm_eq_ofReal (TauCeti.besselKernel_nonneg (by norm_num) y),
          ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_besselKernel (by norm_num))
            (.of_forall fun y ↦ TauCeti.besselKernel_nonneg (by norm_num) y),
          TauCeti.integral_besselKernel (by norm_num), ENNReal.ofReal_one]
      rcases subsingleton_or_nontrivial E with hsub | hnt
      · have hinner : ∀ᵐ u : ℝ≥0 ∂μ, ∫⁻ y : E, ‖TauCeti.heatKernel (u : ℝ) y *
            TauCeti.besselKernel 4 (x - y)‖ₑ ≤ 1 := hsing.mono fun u hu ↦ by
          have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
          refine (lintegral_mono fun y ↦ ?_).trans_eq hbes1
          rw [eNorm_mul]; refine mul_le_of_le_one_left' ?_
          rw [Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos hu_pos y).le, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (by simpa [Module.finrank_zero_of_subsingleton] using TauCeti.heatKernel_le hu_pos y)
        exact (lintegral_mono_ae hinner).trans_lt (by simp)
      · set N : ℝ := (Module.finrank ℝ E : ℝ)
        have hN2 : 0 < N / 2 := div_pos (Nat.cast_pos.mpr Module.finrank_pos) two_pos
        have hinner : ∀ᵐ u : ℝ≥0 ∂μ, ∫⁻ y : E, ‖TauCeti.heatKernel (u : ℝ) y *
              TauCeti.besselKernel 4 (x - y)‖ₑ ≤
            ENNReal.ofReal ((4 * π) ^ (-(N / 2)) * (u : ℝ) ^ (-(N / 2))) :=
          hsing.mono fun u hu ↦ by
            have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
            calc ∫⁻ y : E, ‖TauCeti.heatKernel (u : ℝ) y * TauCeti.besselKernel 4 (x - y)‖ₑ
                ≤ ∫⁻ y : E, ENNReal.ofReal ((4 * π) ^ (-(N / 2)) * (u : ℝ) ^ (-(N / 2))) *
                    ‖TauCeti.besselKernel 4 (x - y)‖ₑ := lintegral_mono fun y ↦ by
                  rw [eNorm_mul]; refine mul_le_mul_of_nonneg_right ?_ zero_le
                  rw [Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos hu_pos y).le]
                  exact ENNReal.ofReal_le_ofReal ((TauCeti.heatKernel_le hu_pos y).trans_eq <| by
                    rw [show -(Module.finrank ℝ E : ℝ) / 2 = -(N / 2) by ring,
                      Real.mul_rpow (by positivity) hu_pos.le])
              _ = ENNReal.ofReal ((4 * π) ^ (-(N / 2)) * (u : ℝ) ^ (-(N / 2))) := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hbes1, mul_one]
        refine (lintegral_mono_ae hinner).trans_lt ?_
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (4 * π) ^ (-(N / 2)))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          TauCeti.RealFracSobolev.lintegral_rpow_neg_fracSubordinatorMeasure_eq hs0 hs1.le ht hN2]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hconv_swap : (TauCeti.RealFracSobolev.fracHeatKernel s t ⋆ TauCeti.besselKernel 4) x =
        ∫ u : ℝ≥0, (TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x ∂μ := by
      rw [convolution_def, show (∫ y : E, (ContinuousLinearMap.lsmul ℝ ℝ)
          (TauCeti.RealFracSobolev.fracHeatKernel s t y) (TauCeti.besselKernel 4 (x - y))) =
          ∫ y : E, ∫ u : ℝ≥0, G u y ∂μ from integral_congr_ae (.of_forall fun y ↦ by
            simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul,
              TauCeti.RealFracSobolev.fracHeatKernel_of_pos hs0 hs1 ht, ← integral_mul_const]; rfl),
        ← integral_integral_swap hG_int]; rfl
    have hconv_int_u : Integrable
        (fun u : ℝ≥0 ↦ (TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x) μ :=
      hG_int.integral_prod_left
    have hsub_eq : (TauCeti.RealFracSobolev.fracHeatKernel s t ⋆ TauCeti.besselKernel 4) x -
        TauCeti.besselKernel 4 x = ∫ u : ℝ≥0,
          ((TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x - TauCeti.besselKernel 4 x) ∂μ :=
      by rw [hconv_swap, integral_sub hconv_int_u (integrable_const _), integral_const]
         simp [measureReal_def]
    rw [hsub_eq, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun _ ↦ Real.norm_eq_abs _))
  have hint_lhs : Integrable (fun x : E ↦
      |(TauCeti.RealFracSobolev.fracHeatKernel s t ⋆ TauCeti.besselKernel 4) x -
        TauCeti.besselKernel 4 x|) volume :=
    (((TauCeti.RealFracSobolev.integrable_fracHeatKernel hs0 hs1 ht).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.integrable_besselKernel (by norm_num))).sub
      (TauCeti.integrable_besselKernel (by norm_num))).abs
  have hmin_u : ∀ u : ℝ≥0, min 1 (u : ℝ) ≤ (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-(u : ℝ))) :=
    fun u ↦ by
      by_cases hu1 : (u : ℝ) ≤ 1
      · have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (sub_nonneg.mpr hu1) u.coe_nonneg (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_neg, mul_one] at hconv
        rw [min_eq_right hu1]; exact (le_inv_mul_iff₀ hc_pos).mpr (by linarith)
      · push Not at hu1; rw [min_eq_left hu1.le]
        exact (le_inv_mul_iff₀ hc_pos).mpr
          (by linarith [Real.exp_le_exp.mpr (by linarith : -(u : ℝ) ≤ -1)])
  have hint_exp0 : Integrable (fun u : ℝ≥0 ↦ Real.exp (-(u : ℝ))) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp measurable_subtype_coe.neg).aestronglyMeasurable
      (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_one_iff.mpr (by simp))
  have hint_exp : Integrable (fun u : ℝ≥0 ↦ 1 - Real.exp (-(u : ℝ))) μ :=
    (integrable_const 1).sub hint_exp0
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (le_min zero_le_one ht.le)),
    ofReal_integral_eq_lintegral_ofReal hint_lhs (.of_forall fun _ ↦ abs_nonneg _)]
  calc ∫⁻ x : E, ENNReal.ofReal
        |(TauCeti.RealFracSobolev.fracHeatKernel s t ⋆ TauCeti.besselKernel 4) x -
          TauCeti.besselKernel 4 x|
      ≤ ∫⁻ x : E, ∫⁻ u : ℝ≥0, ENNReal.ofReal
          |(TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x -
            TauCeti.besselKernel 4 x| ∂μ := lintegral_mono fun x ↦
          (ENNReal.ofReal_le_ofReal (hpt x)).trans <| by
            rw [← Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
            exact (eNorm_integral_le_lintegral_eNorm _).trans_eq
              (lintegral_congr fun u ↦ Real.eNorm_eq_ofReal (abs_nonneg _))
    _ = ∫⁻ u : ℝ≥0, (∫⁻ x : E, ENNReal.ofReal
          |(TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x -
            TauCeti.besselKernel 4 x|) ∂μ :=
        lintegral_lintegral_swap
          (ENNReal.measurable_ofReal.comp (hker_meas.comp measurable_swap)).aemeasurable
    _ ≤ ∫⁻ u : ℝ≥0, ENNReal.ofReal (C_h * (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-(u : ℝ)))) ∂μ :=
        lintegral_mono_ae (hsing.mono fun u hu ↦ by
          have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
          have hint_u : Integrable (fun x : E ↦
              |(TauCeti.heatKernel (u : ℝ) ⋆ TauCeti.besselKernel 4) x -
                TauCeti.besselKernel 4 x|) volume :=
            (((TauCeti.integrable_heatKernel hu_pos).integrable_convolution
              (ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.integrable_besselKernel (by norm_num))).sub
              (TauCeti.integrable_besselKernel (by norm_num))).abs
          rw [← ofReal_integral_eq_lintegral_ofReal hint_u (.of_forall fun _ ↦ abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ((hC_h (u : ℝ) hu_pos).trans ?_)
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hmin_u u) hC_h_pos.le)
    _ = ENNReal.ofReal (C_h * (1 - Real.exp (-1))⁻¹ * (1 - Real.exp (-t))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_exp.const_mul _) (.of_forall fun u ↦
            mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp)))),
          integral_const_mul, integral_sub (integrable_const 1) hint_exp0]
        have hL : ∫ u : ℝ≥0, Real.exp (-(u : ℝ)) ∂μ = Real.exp (-t) := by
          have := TauCeti.RealFracSobolev.laplaceTransform_fracSubordinatorMeasure
            hs0.le hs1.le ht.le zero_le_one
          rw [TauCeti.laplaceTransform_apply] at this; simpa [one_mul, Real.one_rpow] using this
        rw [integral_const, hL]; simp [measureReal_def]
    _ ≤ ENNReal.ofReal (C_h * (1 - Real.exp (-1))⁻¹ * min 1 t) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (le_min (by linarith [Real.exp_pos (-t)]) (by linarith [Real.add_one_le_exp (-t)]))
          (by positivity))

/-- `L¹` perturbation bound for `anisoHeatProductKernel d α t` acting on
`besselProductKernel d 4`. -/
theorem exists_integral_norm_anisoHeatProductKernel_convolution_besselProduct_sub_le
    {d : ℕ} {α : ℝ} (hα0 : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      ∫ p : ProdEuc d,
        |((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
            besselProductKernel d 4) p - besselProductKernel d 4 p| ≤ C * min 1 t := by
  have hs0 : 0 < 1 / (1 + α) := by positivity
  have hs1 : 1 / (1 + α) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
    exists_integral_norm_fracHeatKernel_convolution_besselKernel_four_sub_le (E := Euc d) hs0 hs1
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_integral_norm_heatKernel_convolution_besselKernel_four_sub_le (E := Euc d)
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun t ht ↦ ?_⟩
  let u := TauCeti.RealFracSobolev.fracHeatKernel (1 / (1 + α)) t (E := Euc d) ⋆
    TauCeti.besselKernel 4
  let w := TauCeti.heatKernel t (E := Euc d) ⋆ TauCeti.besselKernel 4
  let g := TauCeti.besselKernel 4 (E := Euc d)
  have hg_int : Integrable g volume := TauCeti.integrable_besselKernel (by norm_num)
  have hu_int : Integrable u volume :=
    (TauCeti.RealFracSobolev.integrable_fracHeatKernel hs0 hs1 ht).integrable_convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hg_int
  have hw_int : Integrable w volume :=
    (TauCeti.integrable_heatKernel ht).integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_int
  have hw_L1 : ∫ v : Euc d, |w v| = 1 := by
    rw [show (fun v ↦ |w v|) = w from funext fun v ↦ abs_of_nonneg
        (integral_nonneg fun y ↦ mul_nonneg (TauCeti.heatKernel_pos ht y).le
          (TauCeti.besselKernel_nonneg (by norm_num) _)),
      integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) (TauCeti.integrable_heatKernel ht)
        hg_int, TauCeti.integral_heatKernel ht, TauCeti.integral_besselKernel (by norm_num),
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_one]
  have hg_L1 : ∫ x : Euc d, |g x| = 1 := by
    rw [show (fun x ↦ |g x|) = g from funext fun x ↦
        abs_of_nonneg (TauCeti.besselKernel_nonneg (by norm_num) x),
      TauCeti.integral_besselKernel (by norm_num)]
  have hconv_eq : ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
      besselProductKernel d 4) = fun p ↦ u p.1 * w p.2 := by
    ext ⟨x, v⟩
    simp_rw [anisoHeatProductKernel_of_pos d α ht, show besselProductKernel d 4 =
      fun p : ProdEuc d ↦ g p.1 * g p.2 from funext (besselProductKernel_def d 4)]
    exact convolution_prodMul _ _ _ _ x v
  rw [hconv_eq]; simp_rw [besselProductKernel_def d 4]
  change ∫ p : ProdEuc d, |u p.1 * w p.2 - g p.1 * g p.2| ≤ (C₁ + C₂) * min 1 t
  have h1 : Integrable (fun p : ProdEuc d ↦ |u p.1 - g p.1| * |w p.2|) (volume.prod volume) :=
    (hu_int.sub hg_int).abs.mul_prod hw_int.abs
  have h2 : Integrable (fun p : ProdEuc d ↦ |g p.1| * |w p.2 - g p.2|) (volume.prod volume) :=
    hg_int.abs.mul_prod (hw_int.sub hg_int).abs
  rw [Measure.volume_eq_prod]
  calc ∫ p : ProdEuc d, |u p.1 * w p.2 - g p.1 * g p.2| ∂(volume.prod volume)
      ≤ ∫ p : ProdEuc d, (|u p.1 - g p.1| * |w p.2| + |g p.1| * |w p.2 - g p.2|)
          ∂(volume.prod volume) :=
        integral_mono ((hu_int.mul_prod hw_int).sub (hg_int.mul_prod hg_int)).abs (h1.add h2)
          fun p ↦ by
            rw [show u p.1 * w p.2 - g p.1 * g p.2 =
                (u p.1 - g p.1) * w p.2 + g p.1 * (w p.2 - g p.2) by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ = (∫ x : Euc d, |u x - g x|) * (∫ v : Euc d, |w v|) +
          (∫ x : Euc d, |g x|) * (∫ v : Euc d, |w v - g v|) := by
        rw [integral_add h1 h2, integral_prod_mul (fun x ↦ |u x - g x|) (fun v ↦ |w v|),
          integral_prod_mul (fun x ↦ |g x|) (fun v ↦ |w v - g v|)]
    _ ≤ (C₁ * min 1 t) * 1 + 1 * (C₂ * min 1 t) := by
        rw [hw_L1, hg_L1]; gcongr; exacts [hC₁ t ht, hC₂ t ht]
    _ = (C₁ + C₂) * min 1 t := by ring

end HeatBesselPerturbation

/-! ### 2. Scalar Balakrishnan Integral and Anisotropic Balakrishnan `L¹` Kernel -/

section BalakrishnanKernel

/-- The Balakrishnan normalizing constant `(∫₀^∞ t^{-1-s} (1 - e^{-t}) dt)⁻¹` for `0 < s < 1`. -/
def balakrishnanGammaConst (s : ℝ) : ℝ :=
  (∫ t in Ioi (0 : ℝ), t ^ (-1 - s) * (1 - Real.exp (-t)))⁻¹

/-- Definitional formula for `balakrishnanGammaConst`. -/
theorem balakrishnanGammaConst_def (s : ℝ) :
    balakrishnanGammaConst s = (∫ t in Ioi (0 : ℝ), t ^ (-1 - s) * (1 - Real.exp (-t)))⁻¹ := by rfl

private lemma integrableOn_balakrishnanScalar {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 - s) * (1 - Real.exp (-t * a))) (Ioi 0) volume := by
  have hm : Measurable (fun t : ℝ ↦ t ^ (-1 - s) * (1 - Real.exp (-t * a))) :=
    (measurable_id.pow_const _).mul (measurable_const.sub
      (Real.continuous_exp.measurable.comp (measurable_neg.mul_const a)))
  have h01 : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - s) * (1 - Real.exp (-t * a))) (Ioc 0 1) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -s)).const_mul a)).mono'
      hm.aestronglyMeasurable.restrict <|
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        have hbd : 0 ≤ 1 - Real.exp (-t * a) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [ht.1]))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) hbd)]
        calc t ^ (-1 - s) * (1 - Real.exp (-t * a))
            ≤ t ^ (-1 - s) * (t * a) := mul_le_mul_of_nonneg_left
                (by linarith [Real.add_one_le_exp (-t * a)]) (Real.rpow_nonneg ht.1.le _)
          _ = a * (t ^ (-1 - s) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = a * t ^ (-s) := by rw [← Real.rpow_add ht.1]; ring_nf)
  have h1i : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - s) * (1 - Real.exp (-t * a))) (Ioi 1) volume :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - s < -1) one_pos).mono'
      hm.aestronglyMeasurable.restrict <|
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 1 < t) ↦ by
        have hbd : 0 ≤ 1 - Real.exp (-t * a) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht).le _) hbd)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
          (by linarith [Real.exp_pos (-t * a)]))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h01.union h1i

/-- Positivity of `balakrishnanGammaConst s` for `0 < s < 1`. -/
theorem balakrishnanGammaConst_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < balakrishnanGammaConst s := by
  rw [balakrishnanGammaConst_def, inv_pos]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - s) * (1 - Real.exp (-t))) (Ioi 0) volume := by
    simpa using integrableOn_balakrishnanScalar hs0 hs1 zero_le_one
  refine (setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun t (ht : 0 < t) ↦ mul_nonneg (Real.rpow_nonneg ht.le _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) hint).mpr ?_
  have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦ t ^ (-1 - s) * (1 - Real.exp (-t))) :=
    fun t (ht : 0 < t) ↦ mul_ne_zero (Real.rpow_pos_of_pos ht _).ne'
      (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith)).ne')
  rw [Set.inter_eq_right.mpr hsub, Real.volume_Ioi]; exact ENNReal.zero_lt_top

/-- Exact fractional power identity for the scalar Balakrishnan integral (`0 < s < 1`, `0 ≤ a`). -/
theorem balakrishnanGammaConst_mul_integral_eq_rpow {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ha : 0 ≤ a) :
    balakrishnanGammaConst s * ∫ t in Ioi (0 : ℝ), t ^ (-1 - s) * (1 - Real.exp (-t * a)) =
      a ^ s := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hs0.ne']
  have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), t ^ (-1 - s) * (1 - Real.exp (-t)) :=
    inv_pos.mp (balakrishnanGammaConst_pos hs0 hs1)
  let g : ℝ → ℝ := fun u ↦ u ^ (-1 - s) * (1 - Real.exp (-u))
  have hcov : ∫ t in Ioi (0 : ℝ), t ^ (-1 - s) * (1 - Real.exp (-t * a)) =
      a ^ s * ∫ u in Ioi (0 : ℝ), g u := calc
    ∫ t in Ioi (0 : ℝ), t ^ (-1 - s) * (1 - Real.exp (-t * a))
        = ∫ t in Ioi (0 : ℝ), a ^ (1 + s) * g (t * a) :=
            setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
              dsimp [g]; rw [Real.mul_rpow ht.le ha_pos.le, show -t * a = -(t * a) by ring,
                show a ^ (1 + s) * (t ^ (-1 - s) * a ^ (-1 - s) * (1 - Real.exp (-(t * a)))) =
                  (a ^ (1 + s) * a ^ (-1 - s)) * (t ^ (-1 - s) * (1 - Real.exp (-(t * a)))) by ring,
                ← Real.rpow_add ha_pos, show (1 + s) + (-1 - s) = 0 by ring, Real.rpow_zero,
                one_mul]
    _ = a ^ (1 + s) * (a⁻¹ * ∫ u in Ioi (0 : ℝ), g u) := by
          rw [integral_const_mul, integral_comp_mul_right_Ioi g 0 ha_pos, zero_mul, smul_eq_mul]
    _ = a ^ s * ∫ u in Ioi (0 : ℝ), g u := by
          rw [← mul_assoc, ← Real.rpow_neg_one a, ← Real.rpow_add ha_pos,
            show (1 + s) + -1 = s by ring]
  rw [hcov, balakrishnanGammaConst_def, mul_left_comm, inv_mul_cancel₀ hI_pos.ne', mul_one]

/-- The Balakrishnan `L¹` kernel `M_P = B₄ + c_B(α/2) ∫₀^∞ t^{-1-α/2} (B₄ - K_A(t) ⋆ B₄) dt`. -/
def balakrishnanAnisoBesselKernel (d : ℕ) (α : ℝ) (p : ProdEuc d) : ℝ :=
  besselProductKernel d 4 p + balakrishnanGammaConst (α / 2) *
    ∫ t in Ioi (0 : ℝ), t ^ (-1 - α / 2) * (besselProductKernel d 4 p -
      ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆ besselProductKernel d 4) p)

/-- Definitional formula for `balakrishnanAnisoBesselKernel`. -/
theorem balakrishnanAnisoBesselKernel_def (d : ℕ) (α : ℝ) (p : ProdEuc d) :
    balakrishnanAnisoBesselKernel d α p = besselProductKernel d 4 p +
      balakrishnanGammaConst (α / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-1 - α / 2) *
        (besselProductKernel d 4 p - ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
          besselProductKernel d 4) p) := by rfl

private lemma integrable_balakrishnanTail_prod {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Integrable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦ t ^ (-1 - α / 2) *
        (besselProductKernel d 4 p -
          ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
            besselProductKernel d 4) p))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm_b4 : Measurable (besselProductKernel d 4) := by
    rw [show besselProductKernel d 4 = fun p ↦ TauCeti.besselKernel 4 p.1 *
        TauCeti.besselKernel 4 p.2 from funext (besselProductKernel_def d 4)]
    exact (measurable_besselKernel_four.comp measurable_fst).mul
      (measurable_besselKernel_four.comp measurable_snd)
  have hm_conv : Measurable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
      ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
        besselProductKernel d 4) p) := by
    have hm_ker : Measurable (Function.uncurry fun (r : ℝ × ProdEuc d) (q : ProdEuc d) ↦
        anisoHeatProductKernel d α r.1 q.1 q.2 * besselProductKernel d 4 (r.2 - q)) :=
      ((measurable_anisoHeatProductKernel_uncurry d α).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hm_b4.comp ((measurable_snd.comp measurable_fst).sub measurable_snd))
    rw [show (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
          ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
            besselProductKernel d 4) p) =
        fun r : ℝ × ProdEuc d ↦ ∫ q : ProdEuc d,
          anisoHeatProductKernel d α r.1 q.1 q.2 * besselProductKernel d 4 (r.2 - q) from
        funext fun ⟨t, p⟩ ↦ by simp [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]]
    exact hm_ker.stronglyMeasurable.integral_prod_right.measurable
  have hm : Measurable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦ t ^ (-1 - α / 2) *
      (besselProductKernel d 4 p -
        ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
          besselProductKernel d 4) p)) :=
    (measurable_fst.pow_const _).mul ((hm_b4.comp measurable_snd).sub hm_conv)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖Function.uncurry (fun (t : ℝ) (p : ProdEuc d) ↦ t ^ (-1 - α / 2) *
      (besselProductKernel d 4 p -
        ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
          besselProductKernel d 4) p)) q‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]; simp only [Function.uncurry_apply_pair]
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_integral_norm_anisoHeatProductKernel_convolution_besselProduct_sub_le (d := d) hα0
  have hb4_int := integrable_besselProductKernel (d := d) (by norm_num : (0 : ℝ) < 4)
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ p : ProdEuc d, ‖t ^ (-1 - α / 2) * (besselProductKernel d 4 p -
          ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
            besselProductKernel d 4) p)‖ₑ ≤
        ENNReal.ofReal (C * (t ^ (-1 - α / 2) * min 1 t)) := fun t (ht : 0 < t) ↦ by
    have htp : 0 ≤ t ^ (-1 - α / 2) := Real.rpow_nonneg ht.le _
    have hint_diff : Integrable (fun p : ProdEuc d ↦ |((fun q : ProdEuc d ↦
        anisoHeatProductKernel d α t q.1 q.2) ⋆ besselProductKernel d 4) p -
        besselProductKernel d 4 p|) volume :=
      (((integrable_anisoHeatProductKernel (d := d) hα0 ht).integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hb4_int).sub hb4_int).abs
    calc ∫⁻ p : ProdEuc d, ‖t ^ (-1 - α / 2) * (besselProductKernel d 4 p -
            ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
              besselProductKernel d 4) p)‖ₑ
        = ENNReal.ofReal (t ^ (-1 - α / 2)) * ∫⁻ p : ProdEuc d, ENNReal.ofReal
            |((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
              besselProductKernel d 4) p - besselProductKernel d 4 p| := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun p ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg htp, abs_sub_comm,
                ENNReal.ofReal_mul htp]
      _ = ENNReal.ofReal (t ^ (-1 - α / 2)) * ENNReal.ofReal (∫ p : ProdEuc d,
            |((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
              besselProductKernel d 4) p - besselProductKernel d 4 p|) := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ abs_nonneg _)]
      _ ≤ ENNReal.ofReal (t ^ (-1 - α / 2)) * ENNReal.ofReal (C * min 1 t) :=
            mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hC t ht)) zero_le
      _ = ENNReal.ofReal (C * (t ^ (-1 - α / 2) * min 1 t)) := by
            rw [← ENNReal.ofReal_mul htp]; congr 1; ring
  have h1D : IntegrableOn (fun t : ℝ ↦ C * (t ^ (-1 - α / 2) * min 1 t)) (Ioi 0) volume := by
    have h01 : IntegrableOn (fun t : ℝ ↦ C * (t ^ (-1 - α / 2) * min 1 t)) (Ioc 0 1) volume :=
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -(α / 2)))).congr_fun
        (fun t ht ↦ by
          rw [min_eq_right ht.2, show t ^ (-1 - α / 2) * t = t ^ (-1 - α / 2) * t ^ (1 : ℝ) by
            rw [Real.rpow_one], ← Real.rpow_add ht.1]; congr 1; ring) measurableSet_Ioc).const_mul C
    have h1i : IntegrableOn (fun t : ℝ ↦ C * (t ^ (-1 - α / 2) * min 1 t)) (Ioi 1) volume :=
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α / 2 < -1) one_pos).congr_fun
        (fun t (ht : 1 < t) ↦ by rw [min_eq_left ht.le, mul_one]) measurableSet_Ioi).const_mul C
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact h01.union h1i
  refine (setLIntegral_mono' measurableSet_Ioi hinner).trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal h1D ((ae_restrict_mem measurableSet_Ioi).mono
    fun t (ht : 0 < t) ↦ mul_nonneg hC_pos.le (mul_nonneg (Real.rpow_nonneg ht.le _)
      (le_min zero_le_one ht.le)))]
  exact ENNReal.ofReal_lt_top

/-- Integrability of `balakrishnanAnisoBesselKernel d α` on `E × E` for `0 < α < 2`. -/
theorem integrable_balakrishnanAnisoBesselKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    Integrable (balakrishnanAnisoBesselKernel d α) volume := by
  rw [show balakrishnanAnisoBesselKernel d α = fun p ↦ besselProductKernel d 4 p +
      balakrishnanGammaConst (α / 2) * ∫ t in Ioi (0 : ℝ), t ^ (-1 - α / 2) *
        (besselProductKernel d 4 p - ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
          besselProductKernel d 4) p) from funext (balakrishnanAnisoBesselKernel_def d α)]
  exact (integrable_besselProductKernel (d := d) (by norm_num)).add
    (((integrable_balakrishnanTail_prod (d := d) hα0 hα2).integral_prod_right).const_mul _)

/-- **Fourier transform of `balakrishnanAnisoBesselKernel`**:
`𝓕 M_P(ξ, η) = (1 + anisoSymbol d α ξ η) * 𝓕 B₄(ξ, η)`. -/
theorem fourier_balakrishnanAnisoBesselKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ (balakrishnanAnisoBesselKernel d α (WithLp.ofLp p) : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      ((1 + anisoSymbol d α ξ η : ℝ) : ℂ) *
        𝓕 (fun p : LpProdEuc d ↦ (besselProductKernel d 4 (WithLp.ofLp p) : ℂ))
          (WithLp.toLp 2 (ξ, η)) := by
  let H : ℝ → ProdEuc d → ℝ := fun t p ↦ t ^ (-1 - α / 2) *
    (besselProductKernel d 4 p -
      ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆ besselProductKernel d 4) p)
  have hH_int := integrable_balakrishnanTail_prod (d := d) hα0 hα2
  have htail_int : Integrable (fun p : ProdEuc d ↦ ∫ t in Ioi (0 : ℝ), H t p) volume :=
    hH_int.integral_prod_right
  have hb4_int := integrable_besselProductKernel (d := d) (by norm_num : (0 : ℝ) < 4)
  let F : ℝ → LpProdEuc d → ℂ := fun t p ↦
    Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) • (H t (WithLp.ofLp p) : ℂ)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_fourierChar_smul_prod hH_int ξ η
  have hsplit : 𝓕 (fun p : LpProdEuc d ↦ (balakrishnanAnisoBesselKernel d α (WithLp.ofLp p) : ℂ))
      (WithLp.toLp 2 (ξ, η)) =
      𝓕 (fun p : LpProdEuc d ↦ (besselProductKernel d 4 (WithLp.ofLp p) : ℂ))
        (WithLp.toLp 2 (ξ, η)) +
      (balakrishnanGammaConst (α / 2) : ℂ) * ∫ t in Ioi (0 : ℝ), ∫ p : LpProdEuc d, F t p := by
    rw [show (fun p : LpProdEuc d ↦ (balakrishnanAnisoBesselKernel d α (WithLp.ofLp p) : ℂ)) =
        fun p ↦ ((besselProductKernel d 4 (WithLp.ofLp p) +
          (balakrishnanGammaConst (α / 2) * ∫ t in Ioi (0 : ℝ), H t (WithLp.ofLp p)) : ℝ) : ℂ)
        from funext fun p ↦ congrArg Complex.ofReal (balakrishnanAnisoBesselKernel_def d α _),
      fourier_ofReal_add ((integrable_withLp_iff _).mpr hb4_int)
        ((integrable_withLp_iff _).mpr (htail_int.const_mul _))]
    congr 1
    rw [Real.fourier_eq, show (∫ p : LpProdEuc d,
          Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
            ((balakrishnanGammaConst (α / 2) * ∫ t in Ioi (0 : ℝ), H t (WithLp.ofLp p) : ℝ) : ℂ)) =
        (balakrishnanGammaConst (α / 2) : ℂ) * ∫ p : LpProdEuc d, ∫ t in Ioi (0 : ℝ), F t p from by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
          rw [Complex.ofReal_mul, ← integral_complex_ofReal, Circle.smul_def, smul_eq_mul,
            mul_left_comm, ← integral_const_mul]; rfl,
      ← integral_integral_swap hF_int]
  let A : ℝ := (2 * π * ‖ξ‖) ^ (2 / (1 + α)) + (2 * π * ‖η‖) ^ 2
  have hA_nn : 0 ≤ A := add_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫ p : LpProdEuc d, F t p) =
      ((t ^ (-1 - α / 2) * (1 - Real.exp (-t * A)) : ℝ) : ℂ) *
        𝓕 (fun p : LpProdEuc d ↦ (besselProductKernel d 4 (WithLp.ofLp p) : ℂ))
          (WithLp.toLp 2 (ξ, η)) := fun t (ht : 0 < t) ↦ by
    have hka := integrable_anisoHeatProductKernel (d := d) hα0 ht
    have hconv_int := hka.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hb4_int
    rw [show (fun p : LpProdEuc d ↦ F t p) = fun p ↦ ((t ^ (-1 - α / 2) : ℝ) : ℂ) *
        (Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
          ((besselProductKernel d 4 (WithLp.ofLp p) -
            ((fun q : ProdEuc d ↦ anisoHeatProductKernel d α t q.1 q.2) ⋆
              besselProductKernel d 4) (WithLp.ofLp p) : ℝ) : ℂ)) by
        ext p; simp only [F, H, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]; ring,
      integral_const_mul, ← Real.fourier_eq,
      fourier_ofReal_sub ((integrable_withLp_iff _).mpr hb4_int)
        ((integrable_withLp_iff _).mpr hconv_int),
      fourier_withLp_convolution_real hka hb4_int ξ η]
    change ((t ^ (-1 - α / 2) : ℝ) : ℂ) * (_ -
      𝓕 (fun p : LpProdEuc d ↦ (anisoHeatProductKernel d α t p.fst p.snd : ℂ))
        (WithLp.toLp 2 (ξ, η)) * _) = _
    rw [fourier_anisoHeatProductKernel hα0 ht ξ η]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
    have hexp_eq : -(t * A) = -t * A := by ring
    dsimp [A] at hexp_eq ⊢; rw [hexp_eq]; ring
  rw [hsplit, setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
    integral_complex_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    balakrishnanGammaConst_mul_integral_eq_rpow (half_pos hα0) (by linarith) hA_nn,
    show A ^ (α / 2) = anisoSymbol d α ξ η from (anisoSymbol_def d α ξ η).symm,
    Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul]

/-- **Single-step Balakrishnan identity**: `M_P ⋆ R₁ =ᵐ B₄`. -/
theorem balakrishnanAnisoBesselKernel_convolution_anisoResolventKernel {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    balakrishnanAnisoBesselKernel d α ⋆ anisoResolventKernel d α =ᵐ[volume]
      besselProductKernel d 4 := by
  have hM := integrable_balakrishnanAnisoBesselKernel (d := d) hα0 hα2
  have hR := integrable_anisoResolventKernel (d := d) hα0 hα2
  refine ae_eq_of_fourier_withLp_eq
    (hM.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hR)
    (integrable_besselProductKernel (d := d) (by norm_num)) fun ξ η ↦ ?_
  rw [fourier_withLp_convolution_real hM hR ξ η, fourier_balakrishnanAnisoBesselKernel hα0 hα2 ξ η,
    fourier_anisoResolventKernel hα0 hα2 ξ η, Complex.ofReal_inv, mul_right_comm,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [anisoSymbol_nonneg d α ξ η])),
    one_mul]

end BalakrishnanKernel

/-! ### 3. Iterated Convolutions, Resolvent Powers, and `L^∞` Domination -/

section IteratedFactorization

/-- Iterated convolution `f^{*M}` on `E × E` for `M ≥ 1` (`iterConv f 0 = 0`,
`iterConv f 1 = f`). -/
def iterConv {d : ℕ} (f : ProdEuc d → ℝ) : ℕ → ProdEuc d → ℝ
  | 0 => 0
  | 1 => f
  | n + 2 => iterConv f (n + 1) ⋆ f

@[simp, grind =] theorem iterConv_zero {d : ℕ} (f : ProdEuc d → ℝ) : iterConv f 0 = 0 := by rfl

@[simp, grind =] theorem iterConv_one {d : ℕ} (f : ProdEuc d → ℝ) : iterConv f 1 = f := by rfl

/-- Recursion step `iterConv f (n + 1) = iterConv f n ⋆ f` for `1 ≤ n`. -/
theorem iterConv_succ {d : ℕ} (f : ProdEuc d → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    iterConv f (n + 1) = iterConv f n ⋆ f := by cases n with | zero => omega | succ _ => rfl

/-- Integrability of `iterConv f M` for `M ≥ 1` when `f ∈ L¹(E × E)`. -/
theorem integrable_iterConv {d : ℕ} {f : ProdEuc d → ℝ} (hf : Integrable f volume) :
    ∀ {M : ℕ}, 1 ≤ M → Integrable (iterConv f M) volume
  | 0, hM => absurd hM (by omega)
  | 1, _ => (iterConv_one f).symm ▸ hf
  | n + 2, _ => by
      rw [iterConv_succ f (by omega)]
      exact (integrable_iterConv hf (by omega)).integrable_convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- `L¹` norm bound `‖f^{*M}‖₁ ≤ ‖f‖₁^M` for `M ≥ 1`. -/
theorem integral_norm_iterConv_le {d : ℕ} {f : ProdEuc d → ℝ} (hf : Integrable f volume) :
    ∀ {M : ℕ}, 1 ≤ M →
      ∫ p : ProdEuc d, |iterConv f M p| ≤ (∫ p : ProdEuc d, |f p|) ^ M
  | 0, hM => absurd hM (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      calc ∫ p : ProdEuc d, |iterConv f (n + 2) p|
          = ∫ p : ProdEuc d, |(iterConv f (n + 1) ⋆ f) p| := by rw [iterConv_succ f (by omega)]
        _ ≤ (∫ p : ProdEuc d, |iterConv f (n + 1) p|) * ∫ p : ProdEuc d, |f p| :=
            integral_norm_convolution_le (integrable_iterConv hf (by omega)) hf
        _ ≤ (∫ p : ProdEuc d, |f p|) ^ (n + 1) * ∫ p : ProdEuc d, |f p| :=
            mul_le_mul_of_nonneg_right (integral_norm_iterConv_le hf (M := n + 1) (by omega))
              (integral_nonneg fun _ ↦ abs_nonneg _)
        _ = (∫ p : ProdEuc d, |f p|) ^ (n + 2) := (pow_succ _ _).symm

/-- **Fourier transform of `iterConv`**: `𝓕 (f^{*M}) = (𝓕 f)^M` for `M ≥ 1`. -/
theorem fourier_iterConv {d : ℕ} {f : ProdEuc d → ℝ} (hf : Integrable f volume) (ξ η : Euc d) :
    ∀ {M : ℕ}, 1 ≤ M →
      𝓕 (fun p : LpProdEuc d ↦ (iterConv f M (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η)) =
        (𝓕 (fun p : LpProdEuc d ↦ (f (WithLp.ofLp p) : ℂ)) (WithLp.toLp 2 (ξ, η))) ^ M
  | 0, hM => absurd hM (by omega)
  | 1, _ => by simp
  | n + 2, _ => by
      rw [iterConv_succ f (by omega),
        fourier_withLp_convolution_real (integrable_iterConv hf (by omega)) hf ξ η,
        fourier_iterConv hf ξ η (M := n + 1) (by omega), ← pow_succ]

/-- **`M`-fold Balakrishnan `L¹` factorization**: `M_P^{*M} ⋆ R₁^{*M} =ᵐ B_{4M}`. -/
theorem iterConv_balakrishnanAnisoBesselKernel_convolution_anisoResolventKernel
    {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {M : ℕ} (hM : 1 ≤ M) :
    iterConv (balakrishnanAnisoBesselKernel d α) M ⋆
        iterConv (anisoResolventKernel d α) M =ᵐ[volume]
      besselProductKernel d (4 * (M : ℝ)) := by
  have hL := integrable_iterConv (integrable_balakrishnanAnisoBesselKernel (d := d) hα0 hα2) hM
  have hR := integrable_iterConv (integrable_anisoResolventKernel (d := d) hα0 hα2) hM
  have hMpos : (0 : ℝ) < 4 * (M : ℝ) := by positivity
  refine ae_eq_of_fourier_withLp_eq
    (hL.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hR)
    (integrable_besselProductKernel hMpos) fun ξ η ↦ ?_
  rw [fourier_withLp_convolution_real hL hR ξ η,
    fourier_iterConv (integrable_balakrishnanAnisoBesselKernel hα0 hα2) ξ η hM,
    fourier_iterConv (integrable_anisoResolventKernel hα0 hα2) ξ η hM,
    fourier_balakrishnanAnisoBesselKernel hα0 hα2 ξ η,
    fourier_anisoResolventKernel hα0 hα2 ξ η, ← mul_pow, Complex.ofReal_inv, mul_right_comm,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [anisoSymbol_nonneg d α ξ η])),
    one_mul, fourier_besselProductKernel (by norm_num : (0 : ℝ) < 4) ξ η,
    fourier_besselProductKernel hMpos ξ η, ← Complex.ofReal_pow, mul_pow]
  congr 1
  rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-(4 : ℝ) / 2)) M,
    ← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ (-(4 : ℝ) / 2)) M,
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2),
    ← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖η‖ ^ 2)]
  congr 2 <;> ring

private lemma gamma_nat_eq_factorial_pred {M : ℕ} (hM : 1 ≤ M) :
    Real.Gamma (M : ℝ) = (Nat.factorial (M - 1) : ℝ) := by
  rw [show (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 by exact_mod_cast (Nat.sub_add_cancel hM).symm,
    Real.Gamma_nat_eq_factorial]

private lemma integrable_resolventPower_prod {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) :
    Integrable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
        t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ) (p : ProdEuc d) ↦
      t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2) :=
    ((measurable_fst.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul
      (measurable_anisoSemigroupKernel_uncurry d α)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ q, ‖Function.uncurry (fun (t : ℝ) (p : ProdEuc d) ↦ t ^ ((M : ℝ) - 1) *
    Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2) q‖ₑ
      ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable]; simp only [Function.uncurry_apply_pair]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ p : ProdEuc d,
      ‖t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2‖ₑ =
      ENNReal.ofReal (t ^ ((M : ℝ) - 1) * Real.exp (-t)) := fun t (ht : 0 < t) ↦ by
    have hcoeff : 0 ≤ t ^ ((M : ℝ) - 1) * Real.exp (-t) := by positivity
    rw [show (∫⁻ p : ProdEuc d,
            ‖t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2‖ₑ) =
        ∫⁻ p : ProdEuc d, ENNReal.ofReal (t ^ ((M : ℝ) - 1) * Real.exp (-t)) *
          ENNReal.ofReal (anisoSemigroupKernel d α t p.1 p.2) from lintegral_congr fun p ↦ by
          rw [Real.eNorm_eq_ofReal (mul_nonneg hcoeff (anisoSemigroupKernel_nonneg _ _ _ _ _)),
            ENNReal.ofReal_mul hcoeff],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_anisoSemigroupKernel hα0 hα2 ht)
        (.of_forall fun p ↦ anisoSemigroupKernel_nonneg _ _ _ _ _),
      integral_anisoSemigroupKernel hα0 hα2 ht, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal
      ((Real.GammaIntegral_convergent (Nat.cast_pos.mpr hM)).congr_fun
        (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)]
  exact ENNReal.ofReal_lt_top

/-- The `M`-th power resolvent kernel `R_M = ((M-1)!)⁻¹ ∫₀^∞ t^{M-1} e^{-t} K_P(t) dt`. -/
def anisoResolventPowerKernel (d : ℕ) (α : ℝ) (M : ℕ) (p : ProdEuc d) : ℝ :=
  (Nat.factorial (M - 1) : ℝ)⁻¹ *
    ∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2

/-- Definitional formula for `anisoResolventPowerKernel`. -/
theorem anisoResolventPowerKernel_def (d : ℕ) (α : ℝ) (M : ℕ) (p : ProdEuc d) :
    anisoResolventPowerKernel d α M p = (Nat.factorial (M - 1) : ℝ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-t) *
        anisoSemigroupKernel d α t p.1 p.2 := by rfl

/-- Pointwise nonnegativity of `anisoResolventPowerKernel`. -/
theorem anisoResolventPowerKernel_nonneg (d : ℕ) (α : ℝ) (M : ℕ) (p : ProdEuc d) :
    0 ≤ anisoResolventPowerKernel d α M p := by
  rw [anisoResolventPowerKernel_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (anisoSemigroupKernel_nonneg d α t p.1 p.2))

/-- Evenness of `anisoResolventPowerKernel`. -/
@[simp, grind =]
theorem anisoResolventPowerKernel_neg (d : ℕ) (α : ℝ) (M : ℕ) (p : ProdEuc d) :
    anisoResolventPowerKernel d α M (-p) = anisoResolventPowerKernel d α M p := by
  simp [anisoResolventPowerKernel_def]

/-- Integrability of `anisoResolventPowerKernel d α M` for `0 < α < 2` and `1 ≤ M`. -/
theorem integrable_anisoResolventPowerKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) : Integrable (anisoResolventPowerKernel d α M) volume := by
  rw [show anisoResolventPowerKernel d α M = fun p ↦ (Nat.factorial (M - 1) : ℝ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2
      from funext (anisoResolventPowerKernel_def d α M)]
  exact ((integrable_resolventPower_prod hα0 hα2 hM).integral_prod_right).const_mul _

/-- Unit total mass of `anisoResolventPowerKernel d α M` for `0 < α < 2` and `1 ≤ M`. -/
@[simp]
theorem integral_anisoResolventPowerKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) :
    ∫ p : ProdEuc d, anisoResolventPowerKernel d α M p = 1 := by
  simp_rw [anisoResolventPowerKernel_def, integral_const_mul]
  rw [← integral_integral_swap (integrable_resolventPower_prod hα0 hα2 hM),
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [integral_const_mul, integral_anisoSemigroupKernel hα0 hα2 ht, mul_one],
    show (∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-t)) = Real.Gamma (M : ℝ) from by
      rw [Real.Gamma_eq_integral (Nat.cast_pos.mpr hM)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _,
    gamma_nat_eq_factorial_pred hM,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

/-- **Fourier transform of `anisoResolventPowerKernel`**: `𝓕 R_M = (1 + P)^{-M}`. -/
theorem fourier_anisoResolventPowerKernel {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) (ξ η : Euc d) :
    𝓕 (fun p : LpProdEuc d ↦ (anisoResolventPowerKernel d α M (WithLp.ofLp p) : ℂ))
        (WithLp.toLp 2 (ξ, η)) =
      (((1 + anisoSymbol d α ξ η)⁻¹ ^ M : ℝ) : ℂ) := by
  let F : ℝ → LpProdEuc d → ℂ := fun t p ↦
    Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
      ((t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.fst p.snd : ℝ) : ℂ)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    integrable_fourierChar_smul_prod (integrable_resolventPower_prod hα0 hα2 hM) ξ η
  rw [Real.fourier_eq, show (∫ p : LpProdEuc d,
        Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
          (anisoResolventPowerKernel d α M (WithLp.ofLp p) : ℂ)) =
      (((Nat.factorial (M - 1) : ℝ)⁻¹ : ℝ) : ℂ) * ∫ p, ∫ t in Ioi (0 : ℝ), F t p from by
        rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only
        rw [anisoResolventPowerKernel_def, Complex.ofReal_mul, ← integral_complex_ofReal,
          Circle.smul_def, smul_eq_mul, mul_left_comm, ← integral_const_mul]; rfl,
    ← integral_integral_swap hF_int]
  let A : ℝ := 1 + anisoSymbol d α ξ η
  have hA_pos : 0 < A := by linarith [anisoSymbol_nonneg d α ξ η]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫ p, F t p) =
      ((t ^ ((M : ℝ) - 1) * Real.exp (-A * t) : ℝ) : ℂ) := fun t ht ↦ by
    have hfac : ∀ p : LpProdEuc d, F t p = ((t ^ ((M : ℝ) - 1) * Real.exp (-t) : ℝ) : ℂ) *
        (Real.fourierChar (-⟪p, WithLp.toLp 2 (ξ, η)⟫_ℝ) •
          (anisoSemigroupKernel d α t p.fst p.snd : ℂ)) := fun p ↦ by
      simp only [F, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hfac, integral_const_mul, ← Real.fourier_eq,
      fourier_anisoSemigroupKernel hα0 hα2 ht ξ η, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
    congr 3; dsimp [A]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal,
    ← Complex.ofReal_mul]
  congr 1
  let g : ℝ → ℝ := fun u ↦ u ^ ((M : ℝ) - 1) * Real.exp (-u)
  have hEq : ∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-A * t) =
      A ^ (-(M : ℝ)) * Real.Gamma (M : ℝ) := calc
    ∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-A * t)
        = ∫ t in Ioi (0 : ℝ), A ^ (1 - (M : ℝ)) * g (t * A) :=
            setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
              dsimp [g]; rw [Real.mul_rpow ht.le hA_pos.le, show -A * t = -(t * A) by ring,
                show A ^ (1 - (M : ℝ)) * (t ^ ((M : ℝ) - 1) * A ^ ((M : ℝ) - 1) *
                  Real.exp (-(t * A))) = (A ^ (1 - (M : ℝ)) * A ^ ((M : ℝ) - 1)) *
                  (t ^ ((M : ℝ) - 1) * Real.exp (-(t * A))) by ring,
                ← Real.rpow_add hA_pos, show 1 - (M : ℝ) + ((M : ℝ) - 1) = 0 by ring,
                Real.rpow_zero, one_mul]
    _ = A ^ (1 - (M : ℝ)) * (A⁻¹ * ∫ u in Ioi (0 : ℝ), g u) := by
          rw [integral_const_mul, integral_comp_mul_right_Ioi g 0 hA_pos, zero_mul, smul_eq_mul]
    _ = A ^ (-(M : ℝ)) * Real.Gamma (M : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_neg_one A, ← Real.rpow_add hA_pos,
            show 1 - (M : ℝ) + -1 = -(M : ℝ) by ring,
            Real.Gamma_eq_integral (Nat.cast_pos.mpr hM)]
          congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ mul_comm _ _
  rw [hEq, gamma_nat_eq_factorial_pred hM, mul_left_comm,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
    mul_one, ← Real.rpow_natCast A⁻¹ M, ← Real.rpow_neg_one A, ← Real.rpow_mul hA_pos.le]
  congr 1; ring

/-- Identification `R₁^{*M} =ᵐ R_M` in `L¹(E × E)` for `0 < α < 2` and `1 ≤ M`. -/
theorem iterConv_anisoResolventKernel_ae_eq {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) :
    iterConv (anisoResolventKernel d α) M =ᵐ[volume] anisoResolventPowerKernel d α M := by
  refine ae_eq_of_fourier_withLp_eq
    (integrable_iterConv (integrable_anisoResolventKernel hα0 hα2) hM)
    (integrable_anisoResolventPowerKernel hα0 hα2 hM) fun ξ η ↦ ?_
  rw [fourier_iterConv (integrable_anisoResolventKernel hα0 hα2) ξ η hM,
    fourier_anisoResolventKernel hα0 hα2 ξ η, fourier_anisoResolventPowerKernel hα0 hα2 hM ξ η,
    ← Complex.ofReal_pow]

/-- Resolvent-power domination: for `κ < M`, `|(R_M ⋆ f₀)(q)| ≤ (Γ(M - κ) / (M - 1)!) * K`
whenever `t^κ |e^{-tP} f₀| ≤ K` for all `t > 0`. -/
theorem anisoResolventPowerKernel_convolution_le {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκM : κ < M)
    {f₀ : ProdEuc d → ℝ} (hf₀_meas : AEStronglyMeasurable f₀ volume)
    (hf₀_bdd : ∃ B : ℝ, ∀ p : ProdEuc d, |f₀ p| ≤ B) {K : ℝ}
    (hf₀_est : ∀ t : ℝ, 0 < t → ∀ q : ProdEuc d, t ^ κ * |anisoSemigroupOp d α t f₀ q| ≤ K)
    (q : ProdEuc d) :
    |(anisoResolventPowerKernel d α M ⋆ f₀) q| ≤
      ((Nat.factorial (M - 1) : ℝ)⁻¹ * Real.Gamma ((M : ℝ) - κ)) * K := by
  obtain ⟨B, hfB⟩ := hf₀_bdd
  let F : ℝ → ProdEuc d → ℝ := fun t p ↦
    (t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2) * f₀ (q - p)
  have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine ((integrable_resolventPower_prod (d := d) hα0 hα2 hM).const_mul B).mono'
      (((((measurable_fst.pow_const _).mul
        (Real.continuous_exp.measurable.comp measurable_fst.neg)).mul
        (measurable_anisoSemigroupKernel_uncurry d α)).aestronglyMeasurable).mul
        (hf₀_meas.comp_quasiMeasurePreserving (((Measure.measurePreserving_sub_left
          (volume : Measure (ProdEuc d)) q).quasiMeasurePreserving).comp
          Measure.quasiMeasurePreserving_snd))) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
      with ⟨t, p⟩ (ht : 0 < t)
    dsimp only [Function.uncurry_apply_pair, F]
    have hnn : 0 ≤ t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupKernel d α t p.1 p.2 :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _))
        (anisoSemigroupKernel_nonneg d α t p.1 p.2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hfB _) hnn
  have hslice : ∀ t ∈ Ioi (0 : ℝ), ∫ p : ProdEuc d, F t p =
      t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupOp d α t f₀ q := fun t (ht : 0 < t) ↦ by
    rw [anisoSemigroupOp_of_pos d α ht, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p ↦ by dsimp [F]; rw [mul_assoc]; rfl)
  have hconv_eq : (anisoResolventPowerKernel d α M ⋆ f₀) q = (Nat.factorial (M - 1) : ℝ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupOp d α t f₀ q := by
    rw [convolution_def, show (∫ p : ProdEuc d, (ContinuousLinearMap.lsmul ℝ ℝ)
        (anisoResolventPowerKernel d α M p) (f₀ (q - p))) =
        (Nat.factorial (M - 1) : ℝ)⁻¹ * ∫ p : ProdEuc d, ∫ t in Ioi (0 : ℝ), F t p from by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun p ↦ ?_)
      simp only [anisoResolventPowerKernel_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        ← integral_mul_const, ← integral_const_mul, F]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring,
      (integral_integral_swap hF_int).symm]
    exact congrArg _ (setIntegral_congr_fun measurableSet_Ioi hslice)
  have hgam_int : IntegrableOn (fun t : ℝ ↦ t ^ ((M : ℝ) - κ - 1) * Real.exp (-t)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (sub_pos.mpr hκM)).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
  have hinv_nn : (0 : ℝ) ≤ (Nat.factorial (M - 1) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [hconv_eq, abs_mul, abs_of_nonneg hinv_nn, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hinv_nn
  rw [← Real.norm_eq_abs]
  calc ‖∫ t in Ioi (0 : ℝ), t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupOp d α t f₀ q‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupOp d α t f₀ q‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), K * (t ^ ((M : ℝ) - κ - 1) * Real.exp (-t)) := by
          have hint_t : IntegrableOn (fun t : ℝ ↦
              t ^ ((M : ℝ) - 1) * Real.exp (-t) * anisoSemigroupOp d α t f₀ q) (Ioi 0) volume :=
            hF_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono hslice)
          refine integral_mono_ae hint_t.norm (hgam_int.const_mul K) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          have hS : |anisoSemigroupOp d α t f₀ q| ≤ K * t ^ (-κ) := by
            rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀' (Real.rpow_pos_of_pos ht κ)]
            exact hf₀_est t ht q
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
            (Real.exp_nonneg _))]
          calc t ^ ((M : ℝ) - 1) * Real.exp (-t) * |anisoSemigroupOp d α t f₀ q|
              ≤ t ^ ((M : ℝ) - 1) * Real.exp (-t) * (K * t ^ (-κ)) :=
                  mul_le_mul_of_nonneg_left hS (mul_nonneg (Real.rpow_nonneg ht.le _)
                    (Real.exp_nonneg _))
            _ = K * ((t ^ ((M : ℝ) - 1) * t ^ (-κ)) * Real.exp (-t)) := by ring
            _ = K * (t ^ ((M : ℝ) - κ - 1) * Real.exp (-t)) := by
                  rw [← Real.rpow_add ht]; congr 3; ring
    _ = Real.Gamma ((M : ℝ) - κ) * K := by
          rw [integral_const_mul, mul_comm (Real.Gamma _) K]
          congr 1; rw [Real.Gamma_eq_integral (sub_pos.mpr hκM)]
          exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- **Bessel-damped domination** via Balakrishnan factorization: for `1 ≤ M` and `κ < M`,
`|(B_{4M} ⋆ f₀)(q)| ≤ ‖M_P‖₁^M * (Γ(M - κ) / (M - 1)!) * K` whenever
`t^κ |e^{-tP} f₀| ≤ K` for all `t > 0`. -/
theorem besselProductKernel_four_mul_convolution_le {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {M : ℕ} (hM : 1 ≤ M) {κ : ℝ} (hκM : κ < M)
    {f₀ : ProdEuc d → ℝ} (hf₀_meas : AEStronglyMeasurable f₀ volume)
    (hf₀_bdd : ∃ B : ℝ, ∀ p : ProdEuc d, |f₀ p| ≤ B) {K : ℝ}
    (hf₀_est : ∀ t : ℝ, 0 < t → ∀ q : ProdEuc d, t ^ κ * |anisoSemigroupOp d α t f₀ q| ≤ K)
    (q : ProdEuc d) :
    |(besselProductKernel d (4 * (M : ℝ)) ⋆ f₀) q| ≤
      (∫ p : ProdEuc d, |balakrishnanAnisoBesselKernel d α p|) ^ M *
        ((Nat.factorial (M - 1) : ℝ)⁻¹ * Real.Gamma ((M : ℝ) - κ)) * K := by
  have hK : 0 ≤ K :=
    (mul_nonneg (Real.rpow_nonneg zero_le_one κ) (abs_nonneg _)).trans (hf₀_est 1 one_pos q)
  have hL_int := integrable_iterConv (integrable_balakrishnanAnisoBesselKernel (d := d) hα0 hα2) hM
  have hR_int := integrable_iterConv (integrable_anisoResolventKernel (d := d) hα0 hα2) hM
  have hcongr : ∀ {g₁ g₂ h : ProdEuc d → ℝ}, g₁ =ᵐ[volume] g₂ → g₁ ⋆ h = g₂ ⋆ h := fun hae ↦ by
    ext r; rw [convolution_def, convolution_def]
    exact integral_congr_ae (hae.mono fun p hp ↦ by
      dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [hp])
  obtain ⟨B, hfB⟩ := hf₀_bdd
  have hB_eq : (besselProductKernel d (4 * (M : ℝ)) ⋆ f₀) q =
      (iterConv (balakrishnanAnisoBesselKernel d α) M ⋆
        (anisoResolventPowerKernel d α M ⋆ f₀)) q := by
    rw [hcongr (iterConv_balakrishnanAnisoBesselKernel_convolution_anisoResolventKernel
        hα0 hα2 hM).symm,
      convolution_assoc_of_integrable_bdd hL_int hR_int hf₀_meas (.of_forall hfB),
      hcongr (iterConv_anisoResolventKernel_ae_eq hα0 hα2 hM)]
  let C_R : ℝ := ((Nat.factorial (M - 1) : ℝ)⁻¹ * Real.Gamma ((M : ℝ) - κ)) * K
  have hC_R_nn : 0 ≤ C_R := mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Real.Gamma_pos_of_pos (sub_pos.mpr hκM)).le) hK
  have hR_bdd := anisoResolventPowerKernel_convolution_le hα0 hα2 hM hκM hf₀_meas ⟨B, hfB⟩ hf₀_est
  have hR_meas := AEStronglyMeasurable.convolution (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_anisoResolventPowerKernel hα0 hα2 hM).aestronglyMeasurable hf₀_meas
  have hint_conv : Integrable (fun p : ProdEuc d ↦
      iterConv (balakrishnanAnisoBesselKernel d α) M p *
        (anisoResolventPowerKernel d α M ⋆ f₀) (q - p)) volume :=
    (hL_int.norm.const_mul C_R).mono' (hL_int.aestronglyMeasurable.mul
      (hR_meas.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume q).quasiMeasurePreserving))
      (.of_forall fun p ↦ by
        simp only [Real.norm_eq_abs, abs_mul, mul_comm C_R]
        exact mul_le_mul_of_nonneg_left (hR_bdd _) (abs_nonneg _))
  rw [hB_eq, convolution_def, ← Real.norm_eq_abs]
  calc ‖∫ p : ProdEuc d, (ContinuousLinearMap.lsmul ℝ ℝ)
          (iterConv (balakrishnanAnisoBesselKernel d α) M p)
          ((anisoResolventPowerKernel d α M ⋆ f₀) (q - p))‖
      ≤ (∫ p : ProdEuc d, |iterConv (balakrishnanAnisoBesselKernel d α) M p|) * C_R := by
        rw [← integral_mul_const]
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono hint_conv.norm (hL_int.abs.mul_const C_R) fun p ↦ ?_)
        dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]; rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hR_bdd _) (abs_nonneg _)
    _ ≤ (∫ p : ProdEuc d, |balakrishnanAnisoBesselKernel d α p|) ^ M * C_R :=
        mul_le_mul_of_nonneg_right
          (integral_norm_iterConv_le (integrable_balakrishnanAnisoBesselKernel hα0 hα2) hM) hC_R_nn
    _ = _ := by dsimp [C_R]; ring

/-- Combined `L¹` integrability of `anisoSemigroupKernel d α 1` and Bessel-damped `L^∞` domination
by the anisotropic Besov seminorm `sup_{t > 0} t^κ ‖e^{-tP} f₀‖_∞`. -/
theorem anisoSemigroupKernel_one_mem_l1_and_bessel_dom {d : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    Integrable (fun p : ProdEuc d ↦ anisoSemigroupKernel d α 1 p.1 p.2) volume ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ (κ : ℝ), 0 < κ → κ < M →
        ∀ (f₀ : ProdEuc d → ℝ), AEStronglyMeasurable f₀ volume →
          (∃ B : ℝ, ∀ p : ProdEuc d, |f₀ p| ≤ B) → ∀ (K : ℝ), 0 ≤ K →
            (∀ t : ℝ, 0 < t → ∀ q : ProdEuc d, t ^ κ * |anisoSemigroupOp d α t f₀ q| ≤ K) →
            ∀ q : ProdEuc d, |(besselProductKernel d (4 * (M : ℝ)) ⋆ f₀) q| ≤
              (∫ p : ProdEuc d, |balakrishnanAnisoBesselKernel d α p|) ^ M *
                ((Nat.factorial (M - 1) : ℝ)⁻¹ * Real.Gamma ((M : ℝ) - κ)) * K :=
  ⟨integrable_anisoSemigroupKernel hα0 hα2 one_pos, fun _ hM _ _ hκM _ hmeas hbdd _ _ hest q ↦
    besselProductKernel_four_mul_convolution_le hα0 hα2 hM hκM hmeas hbdd hest q⟩

end IteratedFactorization

end FractionalKineticKernel
