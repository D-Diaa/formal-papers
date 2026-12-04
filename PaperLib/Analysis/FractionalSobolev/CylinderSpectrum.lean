module

public import PaperLib.Analysis.FractionalSobolev.ExteriorDirichlet

import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Cylindrical Fractional Sobolev Tensor Products & Poincaré Lower Bound

For a finite-dimensional real inner product space `E_perp`, a cross-section `ω : Set E_perp`,
and fractional order `0 < s < 1`, this module develops the product Fourier-slice theory and
cylindrical Poincaré lower bound on the straight cylinder
`cylinderSet E_perp ω = (@WithLp.ofLp 2 (E_perp × ℝ)) ⁻¹' (ω ×ˢ univ) ⊆ WithLp 2 (E_perp × ℝ)`:

1. **Product tensor embedding** (`productTensorFrac`): `L²`-norm multiplicativity, inner-product
   factorization, Fourier factorization, and support preservation into
   `closure (cylinderSet E_perp ω)`.
2. **Partial Fourier transform & cylindrical quadratic-form lower bound**
   (`cylinder_fracSeminormSq_ge`): Fubini slicewise Fourier transform along the transverse
   cross-section `E_perp` and propagation of any transverse Poincaré inequality on `ω` to the
   infinite cylinder `ω × ℝ`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace NNReal Real SchwartzMap
  Topology

/-! ### Part 1: Product Fourier-Slice Infrastructure on `WithLp 2 (E_perp × ℝ)` -/

section ProductTensor

variable {E_perp : Type*} [NormedAddCommGroup E_perp] [InnerProductSpace ℝ E_perp]
  [FiniteDimensional ℝ E_perp] [MeasurableSpace E_perp] [BorelSpace E_perp]

private lemma volume_preserving_cyl_ofLp :
    MeasurePreserving (@WithLp.ofLp 2 (E_perp × ℝ)) volume
      ((volume : Measure E_perp).prod (volume : Measure ℝ)) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_ofLp E_perp ℝ

private lemma volume_preserving_cyl_toLp :
    MeasurePreserving (@WithLp.toLp 2 (E_perp × ℝ))
      ((volume : Measure E_perp).prod (volume : Measure ℝ)) volume := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_toLp E_perp ℝ

omit [FiniteDimensional ℝ E_perp] in
private lemma measurableEmbedding_cyl_ofLp :
    MeasurableEmbedding (@WithLp.ofLp 2 (E_perp × ℝ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E_perp ℝ).toHomeomorph.measurableEmbedding

omit [FiniteDimensional ℝ E_perp] in
private lemma measurableEmbedding_cyl_toLp :
    MeasurableEmbedding (@WithLp.toLp 2 (E_perp × ℝ)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E_perp ℝ).symm.toHomeomorph.measurableEmbedding

private def cylProdL2 (𝕜 : Type*) [RCLike 𝕜] :
    Lp 𝕜 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) ≃ₗᵢ[𝕜]
      Lp 𝕜 2 ((volume : Measure E_perp).prod (volume : Measure ℝ)) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (Lp.compMeasurePreservingₗᵢ 𝕜 _ (volume_preserving_cyl_toLp (E_perp := E_perp))).toLinearMap
    (Lp.compMeasurePreservingₗᵢ 𝕜 _ (volume_preserving_cyl_ofLp (E_perp := E_perp))).toLinearMap
    (by
      ext1 f
      apply Lp.ext
      have h1 := Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (@WithLp.ofLp 2 (E_perp × ℝ)) volume_preserving_cyl_ofLp f)
        volume_preserving_cyl_toLp
      have h2 := volume_preserving_cyl_toLp.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f volume_preserving_cyl_ofLp)
      exact h1.trans h2)
    (by
      ext1 f
      apply Lp.ext
      have h1 := Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (@WithLp.toLp 2 (E_perp × ℝ)) volume_preserving_cyl_toLp f)
        volume_preserving_cyl_ofLp
      have h2 := volume_preserving_cyl_ofLp.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f volume_preserving_cyl_toLp)
      exact h1.trans h2)
  norm_map' :=
    (Lp.compMeasurePreservingₗᵢ 𝕜 _ (volume_preserving_cyl_toLp (E_perp := E_perp))).norm_map

private lemma coeFn_cylProdL2 {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :
    (cylProdL2 𝕜 f : E_perp × ℝ → 𝕜) =ᵐ[volume.prod volume]
      fun p ↦ f (WithLp.toLp 2 p) :=
  Lp.coeFn_compMeasurePreserving f volume_preserving_cyl_toLp

private lemma coeFn_cylProdL2_symm {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 ((volume : Measure E_perp).prod (volume : Measure ℝ))) :
    ((cylProdL2 𝕜).symm f : WithLp 2 (E_perp × ℝ) → 𝕜) =ᵐ[volume]
      fun w ↦ f w.ofLp :=
  Lp.coeFn_compMeasurePreserving f volume_preserving_cyl_ofLp

private def cylTensorL2 {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (volume : Measure E_perp)) (g : Lp 𝕜 2 (volume : Measure ℝ)) :
    Lp 𝕜 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
  (cylProdL2 𝕜).symm (Lp.prodMul f g)

private lemma coeFn_cylTensorL2 {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (volume : Measure E_perp)) (g : Lp 𝕜 2 (volume : Measure ℝ)) :
    (cylTensorL2 f g : WithLp 2 (E_perp × ℝ) → 𝕜) =ᵐ[volume]
      fun w ↦ f w.fst * g w.snd := by
  filter_upwards [coeFn_cylProdL2_symm (Lp.prodMul f g),
    volume_preserving_cyl_ofLp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul f g)]
    with w h1 h2
  exact h1.trans h2

private lemma cylProdL2_cylTensorL2 {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (volume : Measure E_perp)) (g : Lp 𝕜 2 (volume : Measure ℝ)) :
    cylProdL2 𝕜 (cylTensorL2 f g) = Lp.prodMul f g :=
  (cylProdL2 𝕜).apply_symm_apply _

private lemma inner_cylTensorL2 {𝕜 : Type*} [RCLike 𝕜]
    (f₁ f₂ : Lp 𝕜 2 (volume : Measure E_perp)) (g₁ g₂ : Lp 𝕜 2 (volume : Measure ℝ)) :
    ⟪cylTensorL2 f₁ g₁, cylTensorL2 f₂ g₂⟫_𝕜 = ⟪f₁, f₂⟫_𝕜 * ⟪g₁, g₂⟫_𝕜 := by
  rw [← (cylProdL2 𝕜).inner_map_map, cylProdL2_cylTensorL2, cylProdL2_cylTensorL2,
    Lp.inner_prodMul]

private lemma norm_cylTensorL2 {𝕜 : Type*} [RCLike 𝕜]
    (f : Lp 𝕜 2 (volume : Measure E_perp)) (g : Lp 𝕜 2 (volume : Measure ℝ)) :
    ‖cylTensorL2 f g‖ = ‖f‖ * ‖g‖ := by
  rw [← (cylProdL2 𝕜).norm_map, cylProdL2_cylTensorL2, Lp.norm_prodMul]

private lemma ofReal_compLp_cylTensorL2
    (f : Lp ℝ 2 (volume : Measure E_perp)) (g : Lp ℝ 2 (volume : Measure ℝ)) :
    Complex.ofRealCLM.compLp (cylTensorL2 f g) =
      cylTensorL2 (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g) := by
  have qfst := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.fst
  have qsnd := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.snd
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (cylTensorL2 f g),
    coeFn_cylTensorL2 f g,
    coeFn_cylTensorL2 (Complex.ofRealCLM.compLp f) (Complex.ofRealCLM.compLp g),
    qfst.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp f),
    qsnd.ae_eq_comp (Complex.ofRealCLM.coeFn_compLp g)] with w h1 h2 h3 h4 h5
  have h4' : (Complex.ofRealCLM.compLp f : E_perp → ℂ) w.fst = (f w.fst : ℂ) := h4
  have h5' : (Complex.ofRealCLM.compLp g : ℝ → ℂ) w.snd = (g w.snd : ℂ) := h5
  rw [h1, Complex.ofRealCLM_apply, h2, h3, h4', h5', Complex.ofReal_mul]

private def cylTensorL2LeftCLM (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp ℂ 2 (volume : Measure E_perp) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
  (cylProdL2 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (Lp.prodMulL.flip g)

private lemma cylTensorL2LeftCLM_apply (g : Lp ℂ 2 (volume : Measure ℝ))
    (f : Lp ℂ 2 (volume : Measure E_perp)) :
    cylTensorL2LeftCLM g f = cylTensorL2 f g := by
  simp [cylTensorL2LeftCLM, cylTensorL2]

private def cylTensorL2RightCLM (f : Lp ℂ 2 (volume : Measure E_perp)) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
  (cylProdL2 ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (Lp.prodMulL f)

private lemma cylTensorL2RightCLM_apply (f : Lp ℂ 2 (volume : Measure E_perp))
    (g : Lp ℂ 2 (volume : Measure ℝ)) :
    cylTensorL2RightCLM f g = cylTensorL2 f g := by
  simp [cylTensorL2RightCLM, cylTensorL2]

private lemma fourier_cylTensorL2
    (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (cylTensorL2 f g) = cylTensorL2 (𝓕 f) (𝓕 g) := by
  let L₁ : Lp ℂ 2 (volume : Measure E_perp) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
    (FourierTransform.fourierCLM ℂ
      (Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))).comp (cylTensorL2LeftCLM g)
  let L₂ : Lp ℂ 2 (volume : Measure E_perp) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
    (cylTensorL2LeftCLM (𝓕 g)).comp
      (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure E_perp)))
  suffices hL : L₁ f = L₂ f by
    simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
      cylTensorL2LeftCLM_apply] using hL
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := E_perp) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ ?_
  simp only [L₁, L₂, ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
    cylTensorL2LeftCLM_apply, SchwartzMap.toLpCLM_apply]
  let R₁ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
    (FourierTransform.fourierCLM ℂ
      (Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))).comp
        (cylTensorL2RightCLM (φ.toLp 2 volume))
  let R₂ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
    (cylTensorL2RightCLM (𝓕 (φ.toLp 2 volume))).comp
      (FourierTransform.fourierCLM ℂ (Lp ℂ 2 (volume : Measure ℝ)))
  suffices hR : R₁ g = R₂ g by
    simpa only [R₁, R₂, ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
      cylTensorL2RightCLM_apply] using hR
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) g
    (isClosed_eq R₁.continuous R₂.continuous) fun ψ ↦ ?_
  simp only [R₁, R₂, ContinuousLinearMap.comp_apply, FourierTransform.fourierCLM_apply,
    cylTensorL2RightCLM_apply, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq]
  let F_raw : WithLp 2 (E_perp × ℝ) → ℂ := fun w ↦ φ w.fst * ψ w.snd
  have hF_int : Integrable F_raw volume := by
    have hprod : Integrable (fun p : E_perp × ℝ ↦ φ p.1 * ψ p.2)
        ((volume : Measure E_perp).prod (volume : Measure ℝ)) :=
      (φ.integrable (μ := volume)).mul_prod (ψ.integrable (μ := volume))
    exact volume_preserving_cyl_ofLp.integrable_comp_of_integrable hprod
  have hF_mem2 : MemLp F_raw 2 volume := by
    have hprod : MemLp (fun p : E_perp × ℝ ↦ φ p.1 * ψ p.2) 2
        ((volume : Measure E_perp).prod (volume : Measure ℝ)) :=
      (φ.memLp 2 volume).mul_prod (ψ.memLp 2 volume)
    exact hprod.comp_measurePreserving volume_preserving_cyl_ofLp
  have hF_toLp : cylTensorL2 (φ.toLp 2 volume) (ψ.toLp 2 volume) = hF_mem2.toLp F_raw := by
    have qfst := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.fst
    have qsnd := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.snd
    apply Lp.ext
    filter_upwards [coeFn_cylTensorL2 (φ.toLp 2 volume) (ψ.toLp 2 volume),
      hF_mem2.coeFn_toLp,
      qfst.ae_eq_comp (φ.coeFn_toLp 2 volume),
      qsnd.ae_eq_comp (ψ.coeFn_toLp 2 volume)] with w h1 h2 h3 h4
    have h3' : (φ.toLp 2 volume : E_perp → ℂ) w.fst = φ w.fst := h3
    have h4' : (ψ.toLp 2 volume : ℝ → ℂ) w.snd = ψ w.snd := h4
    rw [h1, h2, h3', h4']
  rw [hF_toLp]
  have hF_four : ∀ ξ : WithLp 2 (E_perp × ℝ), 𝓕 F_raw ξ = (𝓕 φ) ξ.fst * (𝓕 ψ) ξ.snd := by
    intro ξ
    rw [Real.fourier_eq,
      ← volume_preserving_cyl_toLp.integral_comp measurableEmbedding_cyl_toLp
        (fun w : WithLp 2 (E_perp × ℝ) ↦ 𝐞 (-⟪w, ξ⟫_ℝ) • F_raw w)]
    have hsplit :
        (fun p : E_perp × ℝ ↦ 𝐞 (-⟪WithLp.toLp 2 p, ξ⟫_ℝ) • F_raw (WithLp.toLp 2 p)) =
        fun p : E_perp × ℝ ↦
          (𝐞 (-⟪p.1, ξ.fst⟫_ℝ) • φ p.1) * (𝐞 (-⟪p.2, ξ.snd⟫_ℝ) • ψ p.2) := by
      ext p
      simp only [F_raw, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [WithLp.prod_inner_apply, neg_add, AddChar.map_add_eq_mul, Circle.smul_def,
        Circle.smul_def, Circle.smul_def, Circle.coe_mul]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd]
      ring
    rw [hsplit, integral_prod_mul (f := fun x : E_perp ↦ 𝐞 (-⟪x, ξ.fst⟫_ℝ) • φ x)
      (g := fun z : ℝ ↦ 𝐞 (-⟪z, ξ.snd⟫_ℝ) • ψ z),
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have qfst := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.fst
  have qsnd := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.snd
  apply Lp.ext
  filter_upwards [hF_int.coeFn_fourier_toLp hF_mem2,
    coeFn_cylTensorL2 ((𝓕 φ).toLp 2 volume) ((𝓕 ψ).toLp 2 volume),
    qfst.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume),
    qsnd.ae_eq_comp ((𝓕 ψ).coeFn_toLp 2 volume)] with ξ h1 h2 h3 h4
  have h3' : ((𝓕 φ).toLp 2 volume : E_perp → ℂ) ξ.fst = (𝓕 φ) ξ.fst := h3
  have h4' : ((𝓕 ψ).toLp 2 volume : ℝ → ℂ) ξ.snd = (𝓕 ψ) ξ.snd := h4
  rw [h1, hF_four ξ, h2, h3', h4']

private lemma memSobolev_cylTensorL2 {s : ℝ} (hs : 0 ≤ s)
    (φ : RealFracSobolev E_perp s) (ψ : RealFracSobolev ℝ s) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (cylTensorL2 φ.toLp ψ.toLp))) := by
  rw [memSobolev_iff_memLp_japaneseBracket_smul_fourier]
  have hF : (𝓕 (Complex.ofRealCLM.compLp (cylTensorL2 φ.toLp ψ.toLp)) :
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) =
      cylTensorL2 φ.fourierLp ψ.fourierLp := by
    rw [ofReal_compLp_cylTensorL2, fourier_cylTensorL2, fourierLp_def, fourierLp_def]
  rw [hF]
  have hφ_jb : MemLp (fun ξ : E_perp ↦
      (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * φ.fourierLp ξ) 2 volume := by
    have h := (memSobolev_iff_memLp_japaneseBracket_smul_fourier φ.toLp).mp φ.mem_sobolev
    rw [← fourierLp_def] at h
    simpa only [smul_eq_mul] using h
  have hψ_jb : MemLp (fun ζ : ℝ ↦
      (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * ψ.fourierLp ζ) 2 volume := by
    have h := (memSobolev_iff_memLp_japaneseBracket_smul_fourier ψ.toLp).mp ψ.mem_sobolev
    rw [← fourierLp_def] at h
    simpa only [smul_eq_mul] using h
  have hdom : MemLp (fun ξ : WithLp 2 (E_perp × ℝ) ↦
      ((((1 + ‖ξ.fst‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * φ.fourierLp ξ.fst) *
        ((((1 + ‖ξ.snd‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * ψ.fourierLp ξ.snd)) 2 volume :=
    (hφ_jb.mul_prod hψ_jb).comp_measurePreserving volume_preserving_cyl_ofLp
  have hmeas : AEStronglyMeasurable
      (fun ξ : WithLp 2 (E_perp × ℝ) ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
        (cylTensorL2 φ.fourierLp ψ.fourierLp : WithLp 2 (E_perp × ℝ) → ℂ) ξ) volume := by
    refine (Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const
        (fun x ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)).ne'))
      ).aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  refine hdom.norm.mono' hmeas ?_
  filter_upwards [coeFn_cylTensorL2 φ.fourierLp ψ.fourierLp] with ξ hξ
  rw [hξ, smul_eq_mul]
  simp only [norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  have hjb : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
      (1 + ‖ξ.fst‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.snd‖ ^ 2) ^ (s / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [sq_nonneg ‖ξ.fst‖, sq_nonneg ‖ξ.snd‖]) (div_nonneg hs zero_le_two)
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (‖φ.fourierLp ξ.fst‖ * ‖ψ.fourierLp ξ.snd‖)
      ≤ ((1 + ‖ξ.fst‖ ^ 2) ^ (s / 2) * (1 + ‖ξ.snd‖ ^ 2) ^ (s / 2)) *
          (‖φ.fourierLp ξ.fst‖ * ‖ψ.fourierLp ξ.snd‖) :=
        mul_le_mul_of_nonneg_right hjb (by positivity)
    _ = ((1 + ‖ξ.fst‖ ^ 2) ^ (s / 2) * ‖φ.fourierLp ξ.fst‖) *
          ((1 + ‖ξ.snd‖ ^ 2) ^ (s / 2) * ‖ψ.fourierLp ξ.snd‖) := by ring

/-- Tensor product `(φ ⊗ ψ)(x_⊥, z) = φ(x_⊥) * ψ(z)` in
`RealFracSobolev (WithLp 2 (E_perp × ℝ)) s` for `0 ≤ s`. -/
def productTensorFrac {s : ℝ} (hs : 0 ≤ s) (φ : RealFracSobolev E_perp s)
    (ψ : RealFracSobolev ℝ s) : RealFracSobolev (WithLp 2 (E_perp × ℝ)) s where
  toLp := cylTensorL2 φ.toLp ψ.toLp
  mem_sobolev := memSobolev_cylTensorL2 hs φ ψ

/-- Definitional formula for `(productTensorFrac hs φ ψ).toLp`. -/
private lemma toLp_productTensorFrac_eq {s : ℝ} (hs : 0 ≤ s) (φ : RealFracSobolev E_perp s)
    (ψ : RealFracSobolev ℝ s) :
    (productTensorFrac hs φ ψ).toLp = cylTensorL2 φ.toLp ψ.toLp :=
  rfl

/-- Almost-everywhere evaluation of `(productTensorFrac hs φ ψ).toLp`. -/
theorem productTensorFrac_toLp_ae {s : ℝ} (hs : 0 ≤ s) (φ : RealFracSobolev E_perp s)
    (ψ : RealFracSobolev ℝ s) :
    (productTensorFrac hs φ ψ).toLp =ᵐ[volume]
      fun w : WithLp 2 (E_perp × ℝ) ↦ φ.toLp w.fst * ψ.toLp w.snd :=
  coeFn_cylTensorL2 φ.toLp ψ.toLp

/-- Almost-everywhere evaluation of `(productTensorFrac hs φ ψ).fourierLp`. -/
theorem productTensorFrac_fourierLp_ae {s : ℝ} (hs : 0 ≤ s) (φ : RealFracSobolev E_perp s)
    (ψ : RealFracSobolev ℝ s) :
    (productTensorFrac hs φ ψ).fourierLp =ᵐ[volume]
      fun ξ : WithLp 2 (E_perp × ℝ) ↦ φ.fourierLp ξ.fst * ψ.fourierLp ξ.snd := by
  have hF : (productTensorFrac hs φ ψ).fourierLp = cylTensorL2 φ.fourierLp ψ.fourierLp := by
    rw [fourierLp_def, toLp_productTensorFrac_eq, ofReal_compLp_cylTensorL2,
      fourier_cylTensorL2, fourierLp_def, fourierLp_def]
  rw [hF]
  exact coeFn_cylTensorL2 φ.fourierLp ψ.fourierLp

/-- `L²` norm multiplicativity of `productTensorFrac`:
`‖(productTensorFrac hs φ ψ).toLp‖ = ‖φ.toLp‖ * ‖ψ.toLp‖`. -/
@[simp]
theorem norm_toLp_productTensorFrac {s : ℝ} (hs : 0 ≤ s) (φ : RealFracSobolev E_perp s)
    (ψ : RealFracSobolev ℝ s) :
    ‖(productTensorFrac hs φ ψ).toLp‖ = ‖φ.toLp‖ * ‖ψ.toLp‖ :=
  norm_cylTensorL2 φ.toLp ψ.toLp

/-- `L²` inner product factorization of `productTensorFrac`. -/
@[simp]
theorem inner_toLp_productTensorFrac {s : ℝ} (hs : 0 ≤ s)
    (φ₁ φ₂ : RealFracSobolev E_perp s) (ψ₁ ψ₂ : RealFracSobolev ℝ s) :
    ⟪(productTensorFrac hs φ₁ ψ₁).toLp, (productTensorFrac hs φ₂ ψ₂).toLp⟫_ℝ =
      ⟪φ₁.toLp, φ₂.toLp⟫_ℝ * ⟪ψ₁.toLp, ψ₂.toLp⟫_ℝ :=
  inner_cylTensorL2 φ₁.toLp φ₂.toLp ψ₁.toLp ψ₂.toLp

variable (E_perp) in
/-- The straight cylinder `Π = ω × ℝ` inside `WithLp 2 (E_perp × ℝ)`, defined as
`(@WithLp.ofLp 2 (E_perp × ℝ)) ⁻¹' (ω ×ˢ Set.univ)`. -/
abbrev cylinderSet (ω : Set E_perp) : Set (WithLp 2 (E_perp × ℝ)) :=
  (@WithLp.ofLp 2 (E_perp × ℝ)) ⁻¹' (ω ×ˢ (Set.univ : Set ℝ))

/-- If `φ ∈ zeroOutsideSubmodule E_perp s (closure ω)`, then `productTensorFrac hs φ ψ` belongs to
`zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω))`. -/
theorem productTensorFrac_mem_zeroOutside {s : ℝ} (hs : 0 ≤ s) {ω : Set E_perp}
    {φ : RealFracSobolev E_perp s} (hφ : φ ∈ zeroOutsideSubmodule E_perp s (closure ω))
    (ψ : RealFracSobolev ℝ s) :
    productTensorFrac hs φ ψ ∈
      zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω)) := by
  rw [mem_zeroOutsideSubmodule_iff] at hφ ⊢
  have qfst := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.fst
  filter_upwards [productTensorFrac_toLp_ae hs φ ψ, qfst.ae hφ] with w hw hφw hw_not
  have hw_fst_not : w.fst ∉ closure ω := by
    intro hmem
    apply hw_not
    have hprod_cl : w.ofLp ∈ closure (ω ×ˢ (Set.univ : Set ℝ)) := by
      rw [closure_prod_eq, closure_univ]
      exact ⟨hmem, trivial⟩
    let hhomeo := WithLp.homeomorphProd 2 E_perp ℝ
    have hmem_pre : w ∈ hhomeo ⁻¹' closure (ω ×ˢ (Set.univ : Set ℝ)) := hprod_cl
    rw [hhomeo.preimage_closure] at hmem_pre
    exact hmem_pre
  have hφ0 : φ.toLp w.fst = 0 := hφw hw_fst_not
  rw [hw, hφ0, zero_mul]

/-! ### Part 2: Partial Fourier Transform & Cylindrical Quadratic-Form Lower Bound -/

private noncomputable def basisEperp :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E_perp))).choose ℂ
      (Lp ℂ 2 (volume : Measure E_perp)) :=
  (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E_perp))).choose_spec.choose

private noncomputable def basisEperpFourier :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E_perp))).choose ℂ
      (Lp ℂ 2 (volume : Measure E_perp)) :=
  HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ E_perp ℂ).symm.trans basisEperp.repr)

private lemma basisEperpFourier_apply
    (i : (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure E_perp))).choose) :
    basisEperpFourier (E_perp := E_perp) i =
      Lp.fourierTransformₗᵢ E_perp ℂ (basisEperp i) := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [← basisEperpFourier.repr_apply_apply]
  change basisEperp.repr ((Lp.fourierTransformₗᵢ E_perp ℂ).symm u) i = _
  rw [basisEperp.repr_apply_apply, ← (Lp.fourierTransformₗᵢ E_perp ℂ).inner_map_map,
    (Lp.fourierTransformₗᵢ E_perp ℂ).apply_symm_apply]

private noncomputable def basisReal :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose ℂ
      (Lp ℂ 2 (volume : Measure ℝ)) :=
  (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose_spec.choose

private noncomputable def basisRealFourier :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose ℂ
      (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ ℝ ℂ).symm.trans basisReal.repr)

private lemma basisRealFourier_apply
    (j : (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose) :
    basisRealFourier j = Lp.fourierTransformₗᵢ ℝ ℂ (basisReal j) := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [← basisRealFourier.repr_apply_apply]
  change basisReal.repr ((Lp.fourierTransformₗᵢ ℝ ℂ).symm u) j = _
  rw [basisReal.repr_apply_apply, ← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map,
    (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply]

private lemma trans_repr_symm_prodMul_left {ι₁ ι₂ : Type*}
    (b₁ b₁' : HilbertBasis ι₁ ℂ (Lp ℂ 2 (volume : Measure E_perp)))
    (b₂ : HilbertBasis ι₂ ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (f₁ g₁ : Lp ℂ 2 (volume : Measure E_perp)) (f₂ : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ i, ⟪b₁' i, g₁⟫_ℂ = ⟪b₁ i, f₁⟫_ℂ) :
    ((b₁.prod b₂).repr.trans (b₁'.prod b₂).repr.symm) (Lp.prodMul f₁ f₂) =
      Lp.prodMul g₁ f₂ := by
  apply (b₁'.prod b₂).repr.injective
  ext p
  rcases p with ⟨i, j⟩
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    HilbertBasis.repr_apply_apply, HilbertBasis.prod_apply, Lp.inner_prodMul, h i]

private lemma trans_repr_symm_prodMul_right {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ (Lp ℂ 2 (volume : Measure E_perp)))
    (b₂ b₂' : HilbertBasis ι₂ ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (f₁ : Lp ℂ 2 (volume : Measure E_perp)) (f₂ g₂ : Lp ℂ 2 (volume : Measure ℝ))
    (h : ∀ j, ⟪b₂' j, g₂⟫_ℂ = ⟪b₂ j, f₂⟫_ℂ) :
    ((b₁.prod b₂).repr.trans (b₁.prod b₂').repr.symm) (Lp.prodMul f₁ f₂) =
      Lp.prodMul f₁ g₂ := by
  apply (b₁.prod b₂').repr.injective
  ext p
  rcases p with ⟨i, j⟩
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    HilbertBasis.repr_apply_apply, HilbertBasis.prod_apply, Lp.inner_prodMul, h j]

private noncomputable def prodPartialFourierPerp :
    Lp ℂ 2 ((volume : Measure E_perp).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure E_perp).prod (volume : Measure ℝ)) :=
  (HilbertBasis.prod (basisEperp (E_perp := E_perp)) basisReal).repr.trans
    (HilbertBasis.prod (basisEperpFourier (E_perp := E_perp)) basisReal).repr.symm

private noncomputable def prodPartialFourierZ :
    Lp ℂ 2 ((volume : Measure E_perp).prod (volume : Measure ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure E_perp).prod (volume : Measure ℝ)) :=
  (HilbertBasis.prod (basisEperp (E_perp := E_perp)) basisReal).repr.trans
    (HilbertBasis.prod (basisEperp (E_perp := E_perp)) basisRealFourier).repr.symm

private lemma prodPartialFourierPerp_prodMul
    (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    prodPartialFourierPerp (Lp.prodMul f g) =
      Lp.prodMul (Lp.fourierTransformₗᵢ E_perp ℂ f) g :=
  trans_repr_symm_prodMul_left basisEperp basisEperpFourier basisReal f
    (Lp.fourierTransformₗᵢ E_perp ℂ f) g fun i ↦ by
      rw [basisEperpFourier_apply, (Lp.fourierTransformₗᵢ E_perp ℂ).inner_map_map]

private lemma prodPartialFourierZ_prodMul
    (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    prodPartialFourierZ (Lp.prodMul f g) =
      Lp.prodMul f (Lp.fourierTransformₗᵢ ℝ ℂ g) :=
  trans_repr_symm_prodMul_right basisEperp basisReal basisRealFourier f g
    (Lp.fourierTransformₗᵢ ℝ ℂ g) fun j ↦ by
      rw [basisRealFourier_apply, (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map]

private noncomputable def partialFourierPerpL2 :
    Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
  (cylProdL2 ℂ).trans (prodPartialFourierPerp.trans (cylProdL2 ℂ).symm)

private noncomputable def partialFourierZL2 :
    Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) :=
  (cylProdL2 ℂ).trans (prodPartialFourierZ.trans (cylProdL2 ℂ).symm)

private lemma partialFourierPerpL2_cylTensorL2
    (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    partialFourierPerpL2 (cylTensorL2 f g) = cylTensorL2 (𝓕 f) g := by
  apply (cylProdL2 ℂ).injective
  simp only [partialFourierPerpL2, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, cylProdL2_cylTensorL2, prodPartialFourierPerp_prodMul]
  rfl

private lemma partialFourierZL2_cylTensorL2
    (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    partialFourierZL2 (cylTensorL2 f g) = cylTensorL2 f (𝓕 g) := by
  apply (cylProdL2 ℂ).injective
  simp only [partialFourierZL2, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, cylProdL2_cylTensorL2, prodPartialFourierZ_prodMul]
  rfl

private lemma eq_zero_of_forall_inner_cylTensorL2
    {h : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))}
    (hz : ∀ (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      ⟪cylTensorL2 f g, h⟫_ℂ = 0) : h = 0 := by
  apply (cylProdL2 ℂ).injective
  rw [map_zero]
  have hz' : ∀ (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      ⟪Lp.prodMul f g, cylProdL2 ℂ h⟫_ℂ = 0 := fun f g ↦ by
    rw [← cylProdL2_cylTensorL2, (cylProdL2 ℂ).inner_map_map, hz f g]
  have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero (cylProdL2 ℂ h)
    (by norm_num) (by norm_num)
    (fun s _ hs' ↦ integrableOn_Lp_of_measure_ne_top (cylProdL2 ℂ h) one_le_two hs'.ne)
    (fun s hs hs' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner hz' s hs hs')
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 _).symm)

private lemma eq_of_forall_cylTensorL2
    (T₁ T₂ : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))
    (h : ∀ (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ)),
      T₁ (cylTensorL2 f g) = T₂ (cylTensorL2 f g)) : T₁ = T₂ := by
  let S : Submodule ℂ (Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :=
    Submodule.span ℂ {u | ∃ f g, u = cylTensorL2 f g}
  have hdense : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    refine eq_zero_of_forall_inner_cylTensorL2 fun f g ↦ ?_
    exact hu (cylTensorL2 f g) (Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨f, g, rfl⟩))
  ext1 u
  have hker : S ≤ LinearMap.ker (T₁ - T₂).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨f, g, rfl⟩
    simp [LinearMap.mem_ker, h f g]
  have hclosed : IsClosed (LinearMap.ker (T₁ - T₂).toLinearMap :
      Set (Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))) := by
    have heq : (LinearMap.ker (T₁ - T₂).toLinearMap :
        Set (Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))) = (T₁ - T₂) ⁻¹' {0} := by
      ext x; simp [LinearMap.mem_ker]
    rw [heq]
    exact isClosed_singleton.preimage (T₁ - T₂).continuous
  have hcl : S.topologicalClosure ≤ LinearMap.ker (T₁ - T₂).toLinearMap :=
    S.topologicalClosure_minimal hker hclosed
  have hu : u ∈ LinearMap.ker (T₁ - T₂).toLinearMap := hcl (hdense ▸ Submodule.mem_top)
  exact sub_eq_zero.1 hu

private lemma fourier_eq_partialFourierPerp_comp_Z
    (u : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :
    𝓕 u = partialFourierPerpL2 (partialFourierZL2 u) := by
  have hclm :
      (Lp.fourierTransformₗᵢ (WithLp 2 (E_perp × ℝ)) ℂ).toLinearIsometry.toContinuousLinearMap =
      partialFourierPerpL2.toLinearIsometry.toContinuousLinearMap.comp
        partialFourierZL2.toLinearIsometry.toContinuousLinearMap :=
    eq_of_forall_cylTensorL2 _ _ fun f g ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, partialFourierZL2_cylTensorL2,
        partialFourierPerpL2_cylTensorL2]
      exact fourier_cylTensorL2 f g
  exact DFunLike.congr_fun hclm u

private lemma fourier_eq_partialFourierZ_comp_Perp
    (u : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :
    𝓕 u = partialFourierZL2 (partialFourierPerpL2 u) := by
  have hclm :
      (Lp.fourierTransformₗᵢ (WithLp 2 (E_perp × ℝ)) ℂ).toLinearIsometry.toContinuousLinearMap =
      partialFourierZL2.toLinearIsometry.toContinuousLinearMap.comp
        partialFourierPerpL2.toLinearIsometry.toContinuousLinearMap :=
    eq_of_forall_cylTensorL2 _ _ fun f g ↦ by
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, partialFourierPerpL2_cylTensorL2,
        partialFourierZL2_cylTensorL2]
      exact fourier_cylTensorL2 f g
  exact DFunLike.congr_fun hclm u

private lemma inner_cylTensorL2_eq_integral
    (f : Lp ℂ 2 (volume : Measure E_perp)) (g : Lp ℂ 2 (volume : Measure ℝ))
    (h : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :
    ⟪cylTensorL2 f g, h⟫_ℂ =
      ∫ w : WithLp 2 (E_perp × ℝ), star ((f : E_perp → ℂ) w.fst * (g : ℝ → ℂ) w.snd) * h w := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_cylTensorL2 f g] with w hw
  simp only [RCLike.inner_apply', RCLike.star_def, hw]

private lemma integral_cyl_mul_prod_symm
    (a : Lp ℂ 2 (volume : Measure E_perp)) (b : Lp ℂ 2 (volume : Measure ℝ))
    {f : WithLp 2 (E_perp × ℝ) → ℂ} (hf2 : MemLp f 2 volume) :
    ∫ w : WithLp 2 (E_perp × ℝ),
        star ((a : E_perp → ℂ) w.fst * (b : ℝ → ℂ) w.snd) * (hf2.toLp f) w =
      ∫ z : ℝ, star ((b : ℝ → ℂ) z) *
        ∫ x : E_perp, star ((a : E_perp → ℂ) x) * f (WithLp.toLp 2 (x, z)) := by
  have hcongr : ∫ w : WithLp 2 (E_perp × ℝ),
        star ((a : E_perp → ℂ) w.fst * (b : ℝ → ℂ) w.snd) * (hf2.toLp f) w =
      ∫ w : WithLp 2 (E_perp × ℝ),
        star ((a : E_perp → ℂ) w.fst * (b : ℝ → ℂ) w.snd) * f w :=
    integral_congr_ae (hf2.coeFn_toLp.mono fun w hw ↦ by dsimp only; rw [hw])
  rw [hcongr]
  have hint_h : Integrable (fun w : WithLp 2 (E_perp × ℝ) ↦
      star ((a : E_perp → ℂ) w.fst * (b : ℝ → ℂ) w.snd) * f w) volume :=
    (Complex.conjCLE.toContinuousLinearMap.comp_memLp'
      ((Lp.memLp (cylTensorL2 a b)).ae_eq (coeFn_cylTensorL2 a b))).integrable_mul hf2
  have hint_p : Integrable (fun p : E_perp × ℝ ↦
      star ((a : E_perp → ℂ) p.1 * (b : ℝ → ℂ) p.2) * f (WithLp.toLp 2 p))
      (volume.prod volume) :=
    volume_preserving_cyl_toLp.integrable_comp_emb measurableEmbedding_cyl_toLp |>.2 hint_h
  have hcomp := volume_preserving_cyl_ofLp.integral_comp measurableEmbedding_cyl_ofLp
    (fun p : E_perp × ℝ ↦
      star ((a : E_perp → ℂ) p.1 * (b : ℝ → ℂ) p.2) * f (WithLp.toLp 2 p))
  change ∫ w : WithLp 2 (E_perp × ℝ),
    (fun p : E_perp × ℝ ↦
      star ((a : E_perp → ℂ) p.1 * (b : ℝ → ℂ) p.2) * f (WithLp.toLp 2 p)) w.ofLp = _
  rw [hcomp, integral_prod_symm _ hint_p]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have hrew : (fun x : E_perp ↦
      star ((a : E_perp → ℂ) x * (b : ℝ → ℂ) z) * f (WithLp.toLp 2 (x, z))) =
      fun x ↦ star ((b : ℝ → ℂ) z) *
        (star ((a : E_perp → ℂ) x) * f (WithLp.toLp 2 (x, z))) := by
    ext x; rw [star_mul']; ring
  rw [hrew, integral_const_mul]

/-- For an `L¹ ∩ L²` function `f` on `WithLp 2 (E_perp × ℝ)`, `partialFourierPerpL2` agrees almost
everywhere with the slicewise transverse Fourier transform in `E_perp`. -/
private lemma partialFourierPerpL2_ae_eq_sliceFourier
    {f : WithLp 2 (E_perp × ℝ) → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    (partialFourierPerpL2 (hf2.toLp f) : WithLp 2 (E_perp × ℝ) → ℂ) =ᵐ[volume]
      fun w ↦ 𝓕 (fun x : E_perp ↦ f (WithLp.toLp 2 (x, w.snd))) w.fst := by
  let g : WithLp 2 (E_perp × ℝ) → ℂ :=
    fun w ↦ 𝓕 (fun x : E_perp ↦ f (WithLp.toLp 2 (x, w.snd))) w.fst
  have hf_prod : Integrable (fun p : E_perp × ℝ ↦ f (WithLp.toLp 2 p)) (volume.prod volume) :=
    volume_preserving_cyl_toLp.integrable_comp_emb measurableEmbedding_cyl_toLp |>.2 hf1
  have hf2_prod : MemLp (fun p : E_perp × ℝ ↦ f (WithLp.toLp 2 p)) 2 (volume.prod volume) :=
    hf2.comp_measurePreserving volume_preserving_cyl_toLp
  have hslice_int : ∀ᵐ z ∂(volume : Measure ℝ),
      Integrable (fun x : E_perp ↦ f (WithLp.toLp 2 (x, z))) volume :=
    hf_prod.prod_left_ae
  have hslice_L2 : ∀ᵐ z ∂(volume : Measure ℝ),
      MemLp (fun x : E_perp ↦ f (WithLp.toLp 2 (x, z))) 2 volume := by
    have hsq : Integrable (fun p : E_perp × ℝ ↦ ‖f (WithLp.toLp 2 p)‖ ^ 2)
        (volume.prod volume) :=
      (memLp_two_iff_integrable_sq_norm hf2_prod.aestronglyMeasurable).1 hf2_prod
    filter_upwards [hsq.prod_left_ae, hslice_int] with z hzsq hzint
    exact (memLp_two_iff_integrable_sq_norm hzint.aestronglyMeasurable).2 hzsq
  have hg_meas_prod : AEStronglyMeasurable
      (fun p : E_perp × ℝ ↦ 𝓕 (fun x : E_perp ↦ f (WithLp.toLp 2 (x, p.2))) p.1)
      (volume.prod volume) := by
    let F_int : (E_perp × ℝ) × E_perp → ℂ := fun q ↦
      Real.fourierChar (-(⟪q.2, q.1.1⟫_ℝ : ℝ)) • f (WithLp.toLp 2 (q.2, q.1.2))
    have hF_meas : AEStronglyMeasurable F_int ((volume.prod volume).prod volume) := by
      have hc : Continuous (fun q : (E_perp × ℝ) × E_perp ↦
          (Real.fourierChar (-(⟪q.2, q.1.1⟫_ℝ : ℝ)) : ℂ)) :=
        (continuous_subtype_val.comp Real.continuous_fourierChar).comp
          (continuous_inner.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).neg
      have hmap : MeasurePreserving
          (fun q : (E_perp × ℝ) × E_perp ↦ ((q.2, q.1.2), q.1.1))
          ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
        ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
          ((measurePreserving_prodAssoc volume volume volume).symm.comp
            (((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp
              ((measurePreserving_prodAssoc volume volume volume).comp
                (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))))))
      have heq : F_int = fun q ↦
          (Real.fourierChar (-(⟪q.2, q.1.1⟫_ℝ : ℝ)) : ℂ) * f (WithLp.toLp 2 (q.2, q.1.2)) := by
        ext q; simp [F_int, Circle.smul_def]
      rw [heq]
      exact hc.aestronglyMeasurable.mul
        ((hf_prod.aestronglyMeasurable.comp_fst).comp_measurePreserving hmap)
    simpa only [Real.fourier_eq] using hF_meas.integral_prod_right'
  have hg_meas : AEStronglyMeasurable g volume :=
    hg_meas_prod.comp_measurePreserving volume_preserving_cyl_ofLp
  have hg_toLp : ∀ (ξ : E_perp) (z : ℝ),
      g (WithLp.toLp 2 (ξ, z)) = 𝓕 (fun x : E_perp ↦ f (WithLp.toLp 2 (x, z))) ξ :=
    fun ξ z ↦ by simp only [g, WithLp.toLp_fst, WithLp.toLp_snd]
  have hslice_norm : ∀ᵐ z ∂(volume : Measure ℝ),
      ∫⁻ ξ : E_perp, ‖g (WithLp.toLp 2 (ξ, z))‖ₑ ^ (2 : ℝ) =
        ∫⁻ x : E_perp, ‖f (WithLp.toLp 2 (x, z))‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hslice_int, hslice_L2] with z hz1 hz2
    have heq : eLpNorm (𝓕 (fun x : E_perp ↦ f (WithLp.toLp 2 (x, z)))) 2 volume =
        eLpNorm (fun x ↦ f (WithLp.toLp 2 (x, z))) 2 volume :=
      hz1.eLpNorm_fourier_two_eq hz2
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _ |>.congr (hz1.coeFn_fourier_toLp hz2)),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hz2.aestronglyMeasurable] at heq
    have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) heq
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    simpa only [hg_toLp] using hpow
  have hg2 : MemLp g 2 volume := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas]
    have hlint : ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖g w‖ₑ ^ (2 : ℝ) =
        ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖f w‖ₑ ^ (2 : ℝ) := by
      have hL := volume_preserving_cyl_ofLp.lintegral_comp_emb measurableEmbedding_cyl_ofLp
        (fun p : E_perp × ℝ ↦ ‖g (WithLp.toLp 2 p)‖ₑ ^ (2 : ℝ))
      have hR := volume_preserving_cyl_ofLp.lintegral_comp_emb measurableEmbedding_cyl_ofLp
        (fun p : E_perp × ℝ ↦ ‖f (WithLp.toLp 2 p)‖ₑ ^ (2 : ℝ))
      change ∫⁻ w : WithLp 2 (E_perp × ℝ),
        (fun p : E_perp × ℝ ↦ ‖g (WithLp.toLp 2 p)‖ₑ ^ (2 : ℝ)) w.ofLp =
        ∫⁻ w : WithLp 2 (E_perp × ℝ),
        (fun p : E_perp × ℝ ↦ ‖f (WithLp.toLp 2 p)‖ₑ ^ (2 : ℝ)) w.ofLp
      rw [hL, hR,
        lintegral_prod_symm _ (((hg_meas_prod.congr (Filter.Eventually.of_forall fun p ↦
          (hg_toLp p.1 p.2).symm)).eNorm.pow_const _)),
        lintegral_prod_symm _ (hf2_prod.aestronglyMeasurable.eNorm.pow_const _)]
      exact lintegral_congr_ae hslice_norm
    rw [ENNReal.toReal_ofNat, hlint]
    have hf_lt := hf2.eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf2.aestronglyMeasurable, ENNReal.toReal_ofNat] at hf_lt
  have hEq : partialFourierPerpL2 (hf2.toLp f) = hg2.toLp g := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_inner_cylTensorL2 fun u₁ u₂ ↦ ?_
    rw [inner_sub_right, sub_eq_zero]
    let v₁ := (Lp.fourierTransformₗᵢ E_perp ℂ).symm u₁
    have hu₁_eq : u₁ = 𝓕 v₁ := ((Lp.fourierTransformₗᵢ E_perp ℂ).apply_symm_apply u₁).symm
    rw [hu₁_eq, ← partialFourierPerpL2_cylTensorL2, partialFourierPerpL2.inner_map_map,
      partialFourierPerpL2_cylTensorL2, inner_cylTensorL2_eq_integral,
      inner_cylTensorL2_eq_integral, integral_cyl_mul_prod_symm v₁ u₂ hf2,
      integral_cyl_mul_prod_symm (𝓕 v₁) u₂ hg2]
    refine integral_congr_ae ?_
    filter_upwards [hslice_int, hslice_L2] with z hz1 hz2
    congr 1
    have hft := hz1.coeFn_fourier_toLp hz2
    have hplan := Lp.inner_fourier_eq v₁ (hz2.toLp _)
    rw [L2.inner_def, L2.inner_def] at hplan
    have hplan_L : ∫ ξ : E_perp,
        inner ℂ (((𝓕 v₁ : Lp ℂ 2 volume) : E_perp → ℂ) ξ)
          (((𝓕 (hz2.toLp _) : Lp ℂ 2 volume) : E_perp → ℂ) ξ) =
        ∫ ξ : E_perp, star (((𝓕 v₁ : Lp ℂ 2 volume) : E_perp → ℂ) ξ) *
          g (WithLp.toLp 2 (ξ, z)) := by
      refine integral_congr_ae ?_
      filter_upwards [hft] with ξ hξ
      simp only [RCLike.inner_apply', RCLike.star_def, hg_toLp, hξ]
    have hplan_R : ∫ x : E_perp,
        inner ℂ ((v₁ : E_perp → ℂ) x) ((hz2.toLp _ : E_perp → ℂ) x) =
        ∫ x : E_perp, star ((v₁ : E_perp → ℂ) x) * f (WithLp.toLp 2 (x, z)) := by
      refine integral_congr_ae ?_
      filter_upwards [hz2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply', RCLike.star_def, hx]
    rw [← hplan_L, ← hplan_R, hplan]
  rw [hEq]
  exact hg2.coeFn_toLp

private lemma slice_lp_tendsto_of_lintegral {ι : Type*} [MeasurableSpace ι]
    {G : ℕ → ι → ℂ} {F : ι → ℂ} {μ : Measure ι}
    (hm : Tendsto (fun j ↦ ∫⁻ x, ‖G j x - F x‖ₑ ^ (2 : ℝ) ∂μ) atTop (𝓝 0))
    (hG : ∀ j, MemLp (G j) 2 μ) (hF : MemLp F 2 μ) :
    Tendsto (fun j ↦ (hG j).toLp (G j)) atTop (𝓝 (hF.toLp F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ j,
      ENNReal.ofReal (‖(hG j).toLp (G j) - hF.toLp F‖ ^ 2) =
        ∫⁻ x, ‖G j x - F x‖ₑ ^ (2 : ℝ) ∂μ := fun j ↦ by
    have heq_eLp : eLpNorm (⇑((hG j).toLp (G j) - hF.toLp F)) 2 μ =
        (∫⁻ x, ‖G j x - F x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
        ((hG j).coeFn_toLp.sub hF.coeFn_toLp)),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          ((hG j).aestronglyMeasurable.sub hF.aestronglyMeasurable),
        ENNReal.toReal_ofNat]
      rfl
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), heq_eLp, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  have htoReal : Tendsto (fun j ↦ (∫⁻ x, ‖G j x - F x‖ₑ ^ (2 : ℝ) ∂μ).toReal) atTop (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
  have hsq_tend : Tendsto (fun j ↦ ‖(hG j).toLp (G j) - hF.toLp F‖ ^ 2) atTop (𝓝 0) :=
    htoReal.congr fun j ↦ by rw [← hnorm_sq j, ENNReal.toReal_ofReal (sq_nonneg _)]
  simpa [Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend |>.congr fun j ↦
      Real.sqrt_sq (norm_nonneg _)

/-- For any `f : Lp ℂ 2 (WithLp 2 (E_perp × ℝ))`, for almost every `z : ℝ`, the slice
`x ↦ f (toLp 2 (x, z))` lies in `L²(E_perp)` and its `L²(E_perp)` Fourier transform agrees a.e.
with `ξ ↦ partialFourierPerpL2 f (toLp 2 (ξ, z))`. -/
private lemma ae_slice_fourier_eq_partialFourierPerpL2
    (f : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :
    ∀ᵐ z ∂(volume : Measure ℝ),
      ∃ h_mem : MemLp (fun x : E_perp ↦ f (WithLp.toLp 2 (x, z))) 2 volume,
        (𝓕 (h_mem.toLp _) : Lp ℂ 2 (volume : Measure E_perp)) =ᵐ[volume]
          fun ξ : E_perp ↦ partialFourierPerpL2 f (WithLp.toLp 2 (ξ, z)) := by
  have happrox : ∀ k : ℕ, ∃ (g : WithLp 2 (E_perp × ℝ) → ℂ),
      HasCompactSupport g ∧ Continuous g ∧
      eLpNorm ((f : WithLp 2 (E_perp × ℝ) → ℂ) - g) 2 volume ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
    obtain ⟨g, hgc, hdist, hg, -⟩ :=
      (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top
        (ENNReal.pow_ne_zero (a := (2⁻¹ : ℝ≥0∞)) (by simp) k)
    exact ⟨g, hgc, hg, hdist⟩
  choose g hgc hcont hdist using happrox
  have hg1 : ∀ k, Integrable (g k) volume := fun k ↦
    (hcont k).integrable_of_hasCompactSupport (hgc k)
  have hg2 : ∀ k, MemLp (g k) 2 volume := fun k ↦
    (hcont k).memLp_of_hasCompactSupport (hgc k)
  have hg_tendsto : Tendsto (fun k ↦ (hg2 k).toLp (g k)) atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k : ℕ ↦ show ‖(hg2 k).toLp (g k) - f‖ ≤ (2⁻¹ : ℝ) ^ k by
        rw [norm_sub_rev, Lp.norm_def, eLpNorm_congr_ae
          ((Lp.coeFn_sub f ((hg2 k).toLp (g k))).trans
            (Filter.EventuallyEq.rfl.sub (hg2 k).coeFn_toLp))]
        simpa using ENNReal.toReal_mono (by simp) (hdist k))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by positivity) (by norm_num))
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure E_perp))
  have hmp_z : MeasurePreserving (fun p : ℝ × E_perp ↦ WithLp.toLp 2 (p.2, p.1))
      ((volume : Measure ℝ).prod (volume : Measure E_perp)) volume :=
    volume_preserving_cyl_toLp.comp hswap
  have hemb_z : MeasurableEmbedding (fun p : ℝ × E_perp ↦ WithLp.toLp 2 (p.2, p.1)) :=
    measurableEmbedding_cyl_toLp.comp MeasurableEquiv.prodComm.measurableEmbedding
  have hf_slice := ((Lp.memLp f).comp_measurePreserving hmp_z).ae_memLp_prod_right
  have hPf_slice :=
    ((Lp.memLp (partialFourierPerpL2 f)).comp_measurePreserving hmp_z).ae_memLp_prod_right
  let D : ℕ → ℝ → ℝ≥0∞ := fun k z ↦
    ∫⁻ x : E_perp, ‖g k (WithLp.toLp 2 (x, z)) - f (WithLp.toLp 2 (x, z))‖ₑ ^ (2 : ℝ)
  let E_err : ℕ → ℝ → ℝ≥0∞ := fun k z ↦
    ∫⁻ ξ : E_perp, ‖partialFourierPerpL2 ((hg2 k).toLp (g k)) (WithLp.toLp 2 (ξ, z)) -
      partialFourierPerpL2 f (WithLp.toLp 2 (ξ, z))‖ₑ ^ (2 : ℝ)
  have hD_meas : ∀ k, AEMeasurable (D k) volume := fun k ↦
    ((((hcont k).aestronglyMeasurable.sub (Lp.aestronglyMeasurable f)).comp_measurePreserving
      hmp_z).eNorm.pow_const (2 : ℝ)).lintegral_prod_right'
  have hE_meas : ∀ k, AEMeasurable (E_err k) volume := fun k ↦
    ((((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).comp_measurePreserving
      hmp_z).eNorm.pow_const (2 : ℝ)).lintegral_prod_right'
  have hD_tendsto : Tendsto (fun k ↦ ∫⁻ z : ℝ, D k z) atTop (𝓝 0) := by
    have heq : ∀ k, (∫⁻ z : ℝ, D k z) =
        eLpNorm ((f : WithLp 2 (E_perp × ℝ) → ℂ) - g k) 2 volume ^ (2 : ℝ) := fun k ↦ by
      have hm_w : AEStronglyMeasurable (fun w : WithLp 2 (E_perp × ℝ) ↦ g k w - f w) volume :=
        (hcont k).aestronglyMeasurable.sub (Lp.aestronglyMeasurable f)
      have h1 : (∫⁻ z : ℝ, D k z) = ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖g k w - f w‖ₑ ^ (2 : ℝ) :=
        (lintegral_prod (fun p : ℝ × E_perp ↦
          ‖g k (WithLp.toLp 2 (p.2, p.1)) - f (WithLp.toLp 2 (p.2, p.1))‖ₑ ^ (2 : ℝ))
          ((hm_w.comp_measurePreserving hmp_z).eNorm.pow_const (2 : ℝ))).symm.trans
          (hmp_z.lintegral_comp_emb hemb_z (fun w ↦ ‖g k w - f w‖ₑ ^ (2 : ℝ)))
      rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((Lp.aestronglyMeasurable f).sub (hcont k).aestronglyMeasurable),
        ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      exact lintegral_congr fun w ↦ by rw [Pi.sub_apply, eNorm_sub_rev]
    simp_rw [heq]
    have h0 : Tendsto (fun k ↦ eLpNorm ((f : WithLp 2 (E_perp × ℝ) → ℂ) - g k) 2 volume)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)) (fun _ ↦ zero_le) hdist
    have hcomp := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp h0
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos zero_lt_two] using hcomp
  have hE_tendsto : Tendsto (fun k ↦ ∫⁻ z : ℝ, E_err k z) atTop (𝓝 0) := by
    have heq : ∀ k, (∫⁻ z : ℝ, E_err k z) =
        ENNReal.ofReal (‖partialFourierPerpL2 ((hg2 k).toLp (g k) - f)‖ ^ 2) := fun k ↦ by
      set d_Lp := partialFourierPerpL2 ((hg2 k).toLp (g k) - f)
      have hsub_ae : (fun w ↦ partialFourierPerpL2 ((hg2 k).toLp (g k)) w -
          partialFourierPerpL2 f w) =ᵐ[volume] d_Lp := by
        rw [show d_Lp = partialFourierPerpL2 ((hg2 k).toLp (g k)) - partialFourierPerpL2 f from
          partialFourierPerpL2.map_sub _ _]
        exact (Lp.coeFn_sub _ _).symm
      have hm_w : AEStronglyMeasurable
          (fun w ↦ partialFourierPerpL2 ((hg2 k).toLp (g k)) w - partialFourierPerpL2 f w)
          volume := (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)
      have h1 : (∫⁻ z : ℝ, E_err k z) = ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖d_Lp w‖ₑ ^ (2 : ℝ) :=
        ((lintegral_prod (fun p : ℝ × E_perp ↦ ‖partialFourierPerpL2 ((hg2 k).toLp (g k))
              (WithLp.toLp 2 (p.2, p.1)) -
            partialFourierPerpL2 f (WithLp.toLp 2 (p.2, p.1))‖ₑ ^ (2 : ℝ))
          ((hm_w.comp_measurePreserving hmp_z).eNorm.pow_const (2 : ℝ))).symm.trans
          (hmp_z.lintegral_comp_emb hemb_z (fun w ↦
            ‖partialFourierPerpL2 ((hg2 k).toLp (g k)) w -
              partialFourierPerpL2 f w‖ₑ ^ (2 : ℝ)))).trans
          (lintegral_congr_ae (hsub_ae.mono fun w hw ↦ by
            have hw' : partialFourierPerpL2 ((hg2 k).toLp (g k)) w -
                partialFourierPerpL2 f w = d_Lp w := hw
            dsimp only; rw [hw']))
      have h2 : eLpNorm d_Lp 2 volume ^ 2 =
          ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖d_Lp w‖ₑ ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable d_Lp)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
      rw [h1, ← h2, Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top d_Lp)]
    simp_rw [heq]
    have hnorm0 : Tendsto (fun k ↦ ‖partialFourierPerpL2 ((hg2 k).toLp (g k) - f)‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [LinearIsometryEquiv.norm_map]
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hg_tendsto).pow 2
    have hcomp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm0
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  obtain ⟨φ, hφ, hDE_ae⟩ := TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral
    (F := fun k z ↦ D k z + E_err k z)
    (fun k ↦ (hD_meas k).add (hE_meas k))
    (by
      have hadd : (fun k ↦ ∫⁻ z : ℝ, (D k z + E_err k z)) =
          fun k ↦ (∫⁻ z : ℝ, D k z) + (∫⁻ z : ℝ, E_err k z) :=
        funext fun k ↦ lintegral_add_left' (hD_meas k) _
      rw [hadd]
      simpa using hD_tendsto.add hE_tendsto)
  have hg_ae_all : ∀ᵐ z ∂(volume : Measure ℝ), ∀ j : ℕ,
      (fun ξ : E_perp ↦ partialFourierPerpL2 ((hg2 (φ j)).toLp (g (φ j)))
          (WithLp.toLp 2 (ξ, z))) =ᵐ[volume]
        fun ξ : E_perp ↦ 𝓕 (fun x : E_perp ↦ g (φ j) (WithLp.toLp 2 (x, z))) ξ := by
    rw [ae_all_iff]
    exact fun j ↦ Measure.ae_ae_of_ae_prod (hmp_z.quasiMeasurePreserving.ae
      (partialFourierPerpL2_ae_eq_sliceFourier (hg1 (φ j)) (hg2 (φ j))))
  filter_upwards [hf_slice, hPf_slice, hDE_ae, hg_ae_all] with z hfz_raw hPfz_raw hDEz hgz_eq
  have hfz : MemLp (fun x : E_perp ↦ f (WithLp.toLp 2 (x, z))) 2 volume := hfz_raw
  have hPfz : MemLp (fun ξ : E_perp ↦ partialFourierPerpL2 f (WithLp.toLp 2 (ξ, z)))
      2 volume := hPfz_raw
  refine ⟨hfz, ?_⟩
  have hDz : Tendsto (fun j ↦ D (φ j) z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDEz
      (fun _ ↦ zero_le) (fun j ↦ le_self_add)
  have hEz : Tendsto (fun j ↦ E_err (φ j) z) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDEz
      (fun _ ↦ zero_le) (fun j ↦ le_add_self)
  have hg_slice_cs : ∀ j,
      HasCompactSupport (fun x : E_perp ↦ g (φ j) (WithLp.toLp 2 (x, z))) := fun j ↦ by
    obtain ⟨R, hR⟩ := (hgc (φ j)).isBounded.subset_closedBall (0 : WithLp 2 (E_perp × ℝ))
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E_perp) R)
      fun x hx ↦ ?_
    have hmem : WithLp.toLp 2 (x, z) ∈ closedBall (0 : WithLp 2 (E_perp × ℝ)) R :=
      hR (subset_tsupport _ hx)
    rw [mem_closedBall_zero_iff] at hmem ⊢
    have hsq : ‖x‖ ^ 2 ≤ ‖WithLp.toLp 2 (x, z)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      linarith [sq_nonneg ‖z‖]
    exact (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq).trans hmem
  have hg_slice_cont : ∀ j,
      Continuous (fun x : E_perp ↦ g (φ j) (WithLp.toLp 2 (x, z))) := fun j ↦
    (hcont (φ j)).comp ((WithLp.prod_continuous_toLp 2 E_perp ℝ).comp
      (continuous_id.prodMk continuous_const))
  have hg_slice_int : ∀ j, Integrable (fun x : E_perp ↦ g (φ j) (WithLp.toLp 2 (x, z))) volume :=
    fun j ↦ (hg_slice_cont j).integrable_of_hasCompactSupport (hg_slice_cs j)
  have hg_slice_2 : ∀ j, MemLp (fun x : E_perp ↦ g (φ j) (WithLp.toLp 2 (x, z))) 2 volume :=
    fun j ↦ (hg_slice_cont j).memLp_of_hasCompactSupport (hg_slice_cs j)
  have hF_slice_tend : Tendsto (fun j ↦ (𝓕 ((hg_slice_2 j).toLp _) : Lp ℂ 2 volume))
      atTop (𝓝 (𝓕 (hfz.toLp _))) :=
    (Lp.fourierTransformₗᵢ E_perp ℂ).continuous.tendsto _ |>.comp
      (slice_lp_tendsto_of_lintegral hDz hg_slice_2 hfz)
  have hF_mem : ∀ j, MemLp (fun ξ : E_perp ↦
      partialFourierPerpL2 ((hg2 (φ j)).toLp (g (φ j))) (WithLp.toLp 2 (ξ, z))) 2 volume :=
    fun j ↦ (Lp.memLp (𝓕 ((hg_slice_2 j).toLp _) : Lp ℂ 2 volume)).ae_eq
      (((hg_slice_int j).coeFn_fourier_toLp (hg_slice_2 j)).trans (hgz_eq j).symm)
  have hF_eq : ∀ j, (hF_mem j).toLp _ = (𝓕 ((hg_slice_2 j).toLp _) : Lp ℂ 2 volume) := fun j ↦
    Lp.ext ((hF_mem j).coeFn_toLp.trans
      ((((hg_slice_int j).coeFn_fourier_toLp (hg_slice_2 j)).trans (hgz_eq j).symm).symm))
  have hP_slice_tend : Tendsto (fun j ↦ (𝓕 ((hg_slice_2 j).toLp _) : Lp ℂ 2 volume))
      atTop (𝓝 (hPfz.toLp _)) :=
    (slice_lp_tendsto_of_lintegral hEz hF_mem hPfz).congr fun j ↦ hF_eq j
  rw [tendsto_nhds_unique hF_slice_tend hP_slice_tend]
  exact hPfz.coeFn_toLp

private lemma memLp_bdd_mul_fst {g : E_perp → ℂ} (hg : AEStronglyMeasurable g volume) {C : ℝ}
    (hC : ∀ ξ, ‖g ξ‖ ≤ C) (v : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))) :
    MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ g w.fst * v w) 2 volume := by
  have hg_w : AEStronglyMeasurable (fun w : WithLp 2 (E_perp × ℝ) ↦ g w.fst) volume :=
    hg.comp_quasiMeasurePreserving volume_preserving_cyl_ofLp.quasiMeasurePreserving.fst
  exact (memLp_top_of_bound hg_w C (.of_forall fun w ↦ hC w.fst)).mul (Lp.memLp v)

/-- Multiplication by a transverse symbol `m(ξ_⊥)` commutes with `partialFourierZL2`. -/
private lemma partialFourierZL2_mul_fst_symbol
    {m : E_perp → ℂ} (hm : AEStronglyMeasurable m volume)
    {u : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ)))}
    (hu_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * u w) 2 volume)
    (hZu_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * partialFourierZL2 u w) 2 volume) :
    partialFourierZL2 (hu_m.toLp _) = hZu_m.toLp _ := by
  let m_N : ℕ → E_perp → ℂ := fun N ξ ↦ if ‖m ξ‖ ≤ N then m ξ else 0
  have hmN_meas : ∀ N, AEStronglyMeasurable (m_N N) volume := fun N ↦ by
    have hm_mk : Measurable (fun ξ ↦ if ‖hm.mk m ξ‖ ≤ (N : ℝ) then hm.mk m ξ else 0) :=
      Measurable.ite (measurableSet_le hm.stronglyMeasurable_mk.measurable.norm measurable_const)
        hm.stronglyMeasurable_mk.measurable measurable_const
    refine hm_mk.aestronglyMeasurable.congr ?_
    filter_upwards [hm.ae_eq_mk] with ξ hξ
    dsimp only [m_N]; rw [hξ]
  have hmN_bdd : ∀ N ξ, ‖m_N N ξ‖ ≤ N := fun N ξ ↦ by
    dsimp only [m_N]
    split_ifs with h
    · exact h
    · simp
  let mulFun : ∀ N : ℕ, Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) →
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) := fun N v ↦
    (memLp_bdd_mul_fst (hmN_meas N) (hmN_bdd N) v).toLp (fun w ↦ m_N N w.fst * v w)
  have hmulFun_ae : ∀ N v,
      (mulFun N v : WithLp 2 (E_perp × ℝ) → ℂ) =ᵐ[volume] fun w ↦ m_N N w.fst * v w :=
    fun N v ↦ (memLp_bdd_mul_fst (hmN_meas N) (hmN_bdd N) v).coeFn_toLp
  let mulCLM_cyl : ∀ N : ℕ,
      Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) := fun N ↦
    LinearMap.mkContinuous
      { toFun := mulFun N
        map_add' := fun v₁ v₂ ↦ by
          apply Lp.ext
          filter_upwards [hmulFun_ae N (v₁ + v₂), Lp.coeFn_add (mulFun N v₁) (mulFun N v₂),
            hmulFun_ae N v₁, hmulFun_ae N v₂, Lp.coeFn_add v₁ v₂] with w h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
        map_smul' := fun c v ↦ by
          apply Lp.ext
          filter_upwards [hmulFun_ae N (c • v), Lp.coeFn_smul c (mulFun N v),
            hmulFun_ae N v, Lp.coeFn_smul c v] with w h1 h2 h3 h4
          rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, mul_left_comm] }
      N
      (fun v ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
        have hm_top : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst) ⊤ volume :=
          memLp_top_of_bound
            ((hmN_meas N).comp_quasiMeasurePreserving
              volume_preserving_cyl_ofLp.quasiMeasurePreserving.fst)
            N (.of_forall fun w ↦ hmN_bdd N w.fst)
        have htop_le : eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst) ⊤ volume ≤
            ENNReal.ofReal N := by
          rw [eLpNorm_exponent_top hm_top.aestronglyMeasurable]
          exact eLpNormEssSup_le_of_ae_bound (.of_forall fun w ↦ hmN_bdd N w.fst)
        have hle : eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst * v w) 2 volume ≤
            ENNReal.ofReal N * eLpNorm v 2 volume := by
          calc eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst * v w) 2 volume
              = eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst • v w) 2 volume := rfl
            _ ≤ eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst) ⊤ volume *
                  eLpNorm v 2 volume :=
                eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm 2 hm_top.aestronglyMeasurable
            _ ≤ ENNReal.ofReal N * eLpNorm v 2 volume :=
                mul_le_mul_of_nonneg_right htop_le zero_le
        have htr := ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top v)) hle
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg N)] at htr)
  have hcomm_N : ∀ N : ℕ,
      partialFourierZL2.toLinearIsometry.toContinuousLinearMap.comp (mulCLM_cyl N) =
        (mulCLM_cyl N).comp partialFourierZL2.toLinearIsometry.toContinuousLinearMap := fun N ↦ by
    refine eq_of_forall_cylTensorL2 _ _ fun f g ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, partialFourierZL2_cylTensorL2]
    have hmf : MemLp (fun ξ : E_perp ↦ m_N N ξ * f ξ) 2 volume :=
      (memLp_top_of_bound (hmN_meas N) N (.of_forall (hmN_bdd N))).mul (Lp.memLp f)
    have hten : ∀ h : Lp ℂ 2 (volume : Measure ℝ),
        mulCLM_cyl N (cylTensorL2 f h) = cylTensorL2 (hmf.toLp _) h := fun h ↦ by
      apply Lp.ext
      have qfst := (volume_preserving_cyl_ofLp (E_perp := E_perp)).quasiMeasurePreserving.fst
      filter_upwards [hmulFun_ae N (cylTensorL2 f h), coeFn_cylTensorL2 f h,
        coeFn_cylTensorL2 (hmf.toLp _) h, qfst.ae_eq_comp hmf.coeFn_toLp] with w h1 h2 h3 h4
      have h4' : (hmf.toLp _ : E_perp → ℂ) w.fst = m_N N w.fst * f w.fst := h4
      change mulFun N (cylTensorL2 f h) w = _
      rw [h1, h2, h3, h4', mul_assoc]
    rw [hten g, partialFourierZL2_cylTensorL2, hten (𝓕 g)]
  have htend_in : ∀ (v : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))
      (hv_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * v w) 2 volume),
      Tendsto (fun N ↦ mulCLM_cyl N v) atTop (𝓝 (hv_m.toLp _)) := by
    intro v hv_m
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ N : ℕ, ‖mulCLM_cyl N v - hv_m.toLp _‖ ^ 2 =
        ∫ w : WithLp 2 (E_perp × ℝ), ‖(m_N N w.fst - m w.fst) * v w‖ ^ 2 := fun N ↦ by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
      change Complex.reCLM (∫ w, ⟪_, _⟫_ℂ) = _
      rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (mulCLM_cyl N v) (hv_m.toLp _),
        hmulFun_ae N v, hv_m.coeFn_toLp] with w hsub h1 h2
      change Complex.reCLM ⟪(mulCLM_cyl N v - hv_m.toLp _) w,
        (mulCLM_cyl N v - hv_m.toLp _) w⟫_ℂ = _
      rw [hsub, Pi.sub_apply]
      change Complex.reCLM ⟪mulFun N v w - (hv_m.toLp _) w, mulFun N v w - (hv_m.toLp _) w⟫_ℂ = _
      rw [h1, h2, ← sub_mul, Complex.reCLM_apply, RCLike.inner_apply,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hsq_tend : Tendsto
        (fun N : ℕ ↦ ∫ w : WithLp 2 (E_perp × ℝ), ‖(m_N N w.fst - m w.fst) * v w‖ ^ 2)
        atTop (𝓝 0) := by
      have hconv := tendsto_integral_of_dominated_convergence
        (F := fun N (w : WithLp 2 (E_perp × ℝ)) ↦ ‖(m_N N w.fst - m w.fst) * v w‖ ^ 2)
        (f := fun _ : WithLp 2 (E_perp × ℝ) ↦ (0 : ℝ))
        (fun w : WithLp 2 (E_perp × ℝ) ↦ ‖m w.fst * v w‖ ^ 2)
        (fun N ↦ (((((hmN_meas N).sub hm).comp_quasiMeasurePreserving
          volume_preserving_cyl_ofLp.quasiMeasurePreserving.fst).mul
          (Lp.aestronglyMeasurable v)).norm.pow 2))
        ((memLp_two_iff_integrable_sq_norm hv_m.aestronglyMeasurable).mp hv_m)
        (fun N ↦ .of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [m_N]
          split_ifs
          · rw [sub_self, zero_mul, norm_zero, zero_pow two_ne_zero]; positivity
          · simp)
        (.of_forall fun w ↦ by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖m w.fst‖
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.Ici_mem_atTop N₀] with N (hN : N₀ ≤ N)
          have hle : ‖m w.fst‖ ≤ N := hN₀.le.trans (Nat.cast_le.mpr hN)
          rw [show m_N N w.fst = m w.fst from
            ite_eq_left_iff.mpr fun hnot ↦ absurd hle hnot,
            sub_self, zero_mul, norm_zero, zero_pow two_ne_zero])
      simpa only [integral_zero] using hconv
    have hsq0 : Tendsto (fun N ↦ ‖mulCLM_cyl N v - hv_m.toLp _‖ ^ 2) atTop (𝓝 0) :=
      hsq_tend.congr fun N ↦ (hnorm_eq N).symm
    simpa [Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0 |>.congr fun N ↦
        Real.sqrt_sq (norm_nonneg _)
  exact tendsto_nhds_unique
    (partialFourierZL2.continuous.tendsto _ |>.comp (htend_in u hu_m))
    ((htend_in (partialFourierZL2 u) hZu_m).congr fun N ↦ (DFunLike.congr_fun (hcomm_N N) u).symm)

private lemma lp_norm_sq_mul_fst_eq {s : ℝ}
    (Q : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))
    (hQ_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ (((2 * π * ‖w.fst‖) ^ s : ℝ) : ℂ) * Q w)
      2 volume) :
    ‖hQ_m.toLp _‖ ^ 2 =
      ∫ w : WithLp 2 (E_perp × ℝ), (2 * π * ‖w.fst‖) ^ (2 * s) * ‖Q w‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ w, ⟪_, _⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae (hQ_m.coeFn_toLp.mono fun w hw ↦ ?_)
  dsimp only at hw ⊢
  rw [hw, Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
    ← Real.rpow_natCast ((2 * π * ‖w.fst‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
  congr 2; ring

private lemma integrable_norm_sq_mul_fst {s : ℝ}
    (Q : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))))
    (hQ_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ (((2 * π * ‖w.fst‖) ^ s : ℝ) : ℂ) * Q w)
      2 volume) :
    Integrable (fun w : WithLp 2 (E_perp × ℝ) ↦ (2 * π * ‖w.fst‖) ^ (2 * s) * ‖Q w‖ ^ 2)
      volume := by
  refine ((memLp_two_iff_integrable_sq_norm hQ_m.aestronglyMeasurable).mp hQ_m).congr
    (.of_forall fun w ↦ ?_)
  dsimp only
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
    ← Real.rpow_natCast ((2 * π * ‖w.fst‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
  congr 2; ring

/-- **Exact cylindrical quadratic-form lower bound**: if every transverse function
`v ∈ zeroOutsideSubmodule E_perp s (closure ω)` satisfies `c * ‖v.toLp‖ ^ 2 ≤ v.fracSeminormSq`,
then for `0 < s` every
`u ∈ zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω))`
satisfies `c * ‖u.toLp‖ ^ 2 ≤ u.fracSeminormSq`. -/
theorem cylinder_fracSeminormSq_ge {s c : ℝ} (hs : 0 < s) {ω : Set E_perp}
    (hω : ∀ v ∈ zeroOutsideSubmodule E_perp s (closure ω), c * ‖v.toLp‖ ^ 2 ≤ v.fracSeminormSq)
    {u : RealFracSobolev (WithLp 2 (E_perp × ℝ)) s}
    (hu : u ∈ zeroOutsideSubmodule (WithLp 2 (E_perp × ℝ)) s (closure (cylinderSet E_perp ω))) :
    c * ‖u.toLp‖ ^ 2 ≤ u.fracSeminormSq := by
  let uC : Lp ℂ 2 (volume : Measure (WithLp 2 (E_perp × ℝ))) := Complex.ofRealCLM.compLp u.toLp
  have huC_ae : (uC : WithLp 2 (E_perp × ℝ) → ℂ) =ᵐ[volume] fun w ↦ (u.toLp w : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp u.toLp
  have hswap := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure E_perp))
  have hmp_z : MeasurePreserving (fun p : ℝ × E_perp ↦ WithLp.toLp 2 (p.2, p.1))
      ((volume : Measure ℝ).prod (volume : Measure E_perp)) volume :=
    volume_preserving_cyl_toLp.comp hswap
  have hemb_z : MeasurableEmbedding (fun p : ℝ × E_perp ↦ WithLp.toLp 2 (p.2, p.1)) :=
    measurableEmbedding_cyl_toLp.comp MeasurableEquiv.prodComm.measurableEmbedding
  set P := partialFourierPerpL2 uC
  have hFZ : u.fourierLp = partialFourierZL2 P :=
    (fourierLp_def u).trans (fourier_eq_partialFourierZ_comp_Perp uC)
  let m : E_perp → ℂ := fun ξ ↦ (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ)
  have hm_meas : AEStronglyMeasurable m volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_norm).rpow_const
      fun _ ↦ Or.inr hs.le)).aestronglyMeasurable
  have hF_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * u.fourierLp w) 2 volume := by
    have hw_F := memLp_weightedFourier hs.le u
    refine hw_F.norm.mono' ((hm_meas.comp_quasiMeasurePreserving
      volume_preserving_cyl_ofLp.quasiMeasurePreserving.fst).mul
      (Lp.aestronglyMeasurable u.fourierLp)) (.of_forall fun w ↦ ?_)
    have hle_norm : ‖w.fst‖ ≤ ‖w‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖])
    rw [norm_mul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by gcongr) hs.le) (norm_nonneg _)
  have hP_m : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * P w) 2 volume := by
    let m_N : ℕ → E_perp → ℂ := fun N ξ ↦ if ‖m ξ‖ ≤ N then m ξ else 0
    have hmN_meas : ∀ N, AEStronglyMeasurable (m_N N) volume := fun N ↦ by
      have hm_mk : Measurable (fun ξ ↦ if ‖hm_meas.mk m ξ‖ ≤ (N : ℝ) then hm_meas.mk m ξ else 0) :=
        Measurable.ite
          (measurableSet_le hm_meas.stronglyMeasurable_mk.measurable.norm measurable_const)
          hm_meas.stronglyMeasurable_mk.measurable measurable_const
      refine hm_mk.aestronglyMeasurable.congr ?_
      filter_upwards [hm_meas.ae_eq_mk] with ξ hξ; dsimp only [m_N]; rw [hξ]
    have hmN_bdd : ∀ N ξ, ‖m_N N ξ‖ ≤ N := fun N ξ ↦ by
      dsimp only [m_N]; split_ifs with h
      · exact h
      · simp
    have hP_N := fun N ↦ memLp_bdd_mul_fst (hmN_meas N) (hmN_bdd N) P
    have hF_N := fun N ↦ memLp_bdd_mul_fst (hmN_meas N) (hmN_bdd N) u.fourierLp
    have hF_N_eq : ∀ N, MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦
        m_N N w.fst * partialFourierZL2 P w) 2 volume := fun N ↦ hFZ ▸ hF_N N
    have hnorm_N : ∀ N, eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst * P w) 2 volume ≤
        eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * u.fourierLp w) 2 volume := fun N ↦ by
      have hn1 : ‖(hP_N N).toLp _‖ = ‖(hF_N_eq N).toLp _‖ := by
        rw [← partialFourierZL2.norm_map ((hP_N N).toLp _),
          partialFourierZL2_mul_fst_symbol (hmN_meas N) (hP_N N) (hF_N_eq N)]
      have he1 : eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst * P w) 2 volume =
          eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst * partialFourierZL2 P w)
            2 volume := by
        rw [← ENNReal.ofReal_toReal (hP_N N).eLpNorm_ne_top,
          ← ENNReal.ofReal_toReal (hF_N_eq N).eLpNorm_ne_top,
          ← Lp.norm_toLp _ (hP_N N), ← Lp.norm_toLp _ (hF_N_eq N), hn1]
      rw [he1, ← hFZ]
      refine eLpNorm_mono (hF_N N).aestronglyMeasurable fun w ↦ ?_
      dsimp only [m_N]; split_ifs
      · exact le_rfl
      · rw [zero_mul, norm_zero]; exact norm_nonneg _
    have hmP_meas : AEStronglyMeasurable (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * P w)
        volume :=
      (hm_meas.comp_quasiMeasurePreserving
        volume_preserving_cyl_ofLp.quasiMeasurePreserving.fst).mul (Lp.aestronglyMeasurable P)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmP_meas]
    have hmono_lint : ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖m w.fst * P w‖ₑ ^ (2 : ℝ) ≤
        eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * u.fourierLp w) 2 volume ^ (2 : ℝ) := by
      have hsup : ∀ w : WithLp 2 (E_perp × ℝ),
          ‖m w.fst * P w‖ₑ ^ (2 : ℝ) = ⨆ N : ℕ, ‖m_N N w.fst * P w‖ₑ ^ (2 : ℝ) := fun w ↦ by
        refine le_antisymm ?_ (iSup_le fun N ↦ ?_)
        · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ‖m w.fst‖
          calc ‖m w.fst * P w‖ₑ ^ (2 : ℝ)
              = ‖m_N N₀ w.fst * P w‖ₑ ^ (2 : ℝ) := by
                  dsimp only [m_N]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hN₀.le hnot]
            _ ≤ ⨆ N : ℕ, ‖m_N N w.fst * P w‖ₑ ^ (2 : ℝ) :=
                le_iSup (fun N : ℕ ↦ ‖m_N N w.fst * P w‖ₑ ^ (2 : ℝ)) N₀
        · dsimp only [m_N]; split_ifs <;> simp
      simp_rw [hsup]
      rw [lintegral_iSup' (fun N ↦ ((hP_N N).aestronglyMeasurable.eNorm.pow_const (2 : ℝ)))
        (.of_forall fun w i j hij ↦ by
          dsimp only [m_N]; split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (h1.trans (Nat.cast_le.mpr hij)) h2
          · simp
          · simp)]
      refine iSup_le fun N ↦ ?_
      have heq_N : ∫⁻ w : WithLp 2 (E_perp × ℝ), ‖m_N N w.fst * P w‖ₑ ^ (2 : ℝ) =
          eLpNorm (fun w : WithLp 2 (E_perp × ℝ) ↦ m_N N w.fst * P w) 2 volume ^ (2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (hP_N N).aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
          ← ENNReal.rpow_mul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
      rw [heq_N]
      exact ENNReal.rpow_le_rpow (hnorm_N N) zero_le_two
    rw [ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hmono_lint.trans_lt (ENNReal.rpow_lt_top_of_nonneg zero_le_two hF_m.eLpNorm_ne_top)).ne)
  have hF_m' : MemLp (fun w : WithLp 2 (E_perp × ℝ) ↦ m w.fst * partialFourierZL2 P w)
      2 volume := hFZ ▸ hF_m
  have hnorm_sq_eq : ‖hP_m.toLp _‖ ^ 2 = ‖hF_m'.toLp _‖ ^ 2 := by
    rw [← partialFourierZL2.norm_map (hP_m.toLp _),
      partialFourierZL2_mul_fst_symbol hm_meas hP_m hF_m']
  have hu_slice_real := ((Lp.memLp u.toLp).comp_measurePreserving hmp_z).ae_memLp_prod_right
  have huC_slice_eq := Measure.ae_ae_of_ae_prod (hmp_z.quasiMeasurePreserving.ae huC_ae)
  have hmP_slice := (hP_m.comp_measurePreserving hmp_z).ae_memLp_prod_right
  have hu_supp_slice : ∀ᵐ z ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure E_perp),
      x ∉ closure ω → u.toLp (WithLp.toLp 2 (x, z)) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod
      (hmp_z.quasiMeasurePreserving.ae (mem_zeroOutsideSubmodule_iff.mp hu))] with z hz
    filter_upwards [hz] with x hx hx_not
    refine hx fun hw_cl ↦ hx_not ?_
    let hhomeo := WithLp.homeomorphProd 2 E_perp ℝ
    have hmem_pre : WithLp.toLp 2 (x, z) ∈
        closure (hhomeo ⁻¹' (ω ×ˢ (Set.univ : Set ℝ))) := hw_cl
    rw [← hhomeo.preimage_closure] at hmem_pre
    have hmem_prod : (x, z) ∈ closure (ω ×ˢ (Set.univ : Set ℝ)) := hmem_pre
    rw [closure_prod_eq] at hmem_prod
    exact hmem_prod.1
  have hae_z := (ae_slice_fourier_eq_partialFourierPerpL2 uC).and
    (hu_slice_real.and (huC_slice_eq.and (hmP_slice.and hu_supp_slice)))
  have hpointwise : ∀ᵐ z ∂(volume : Measure ℝ),
      c * (∫ x : E_perp, (u.toLp (WithLp.toLp 2 (x, z))) ^ 2) ≤
        ∫ ξ : E_perp, (2 * π * ‖ξ‖) ^ (2 * s) * ‖P (WithLp.toLp 2 (ξ, z))‖ ^ 2 := by
    filter_upwards [hae_z] with z ⟨⟨hC_mem, hF_slice⟩, hr_mem, huC_eq, hmP_z, hsupp_z⟩
    have hofReal_eq : Complex.ofRealCLM.compLp (hr_mem.toLp _) = hC_mem.toLp _ := by
      apply Lp.ext
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hr_mem.toLp _),
        hr_mem.coeFn_toLp, hC_mem.coeFn_toLp, huC_eq] with x h1 h2 h3 h4
      rw [h1, Complex.ofRealCLM_apply, h2, h3]; exact h4.symm
    have hv_sob : TemperedDistribution.MemSobolev s 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (hr_mem.toLp _))) := by
      rw [memSobolev_iff_memLp_rpow_smul_fourier hs.le, hofReal_eq]
      refine hmP_z.ae_eq (hF_slice.mono fun ξ hξ ↦ ?_)
      dsimp only [Function.comp_apply, WithLp.toLp_fst, m]; rw [hξ, Complex.real_smul]
    let v_z : RealFracSobolev E_perp s := ⟨hr_mem.toLp _, hv_sob⟩
    have hv_mem : v_z ∈ zeroOutsideSubmodule E_perp s (closure ω) := by
      rw [mem_zeroOutsideSubmodule_iff]
      filter_upwards [hr_mem.coeFn_toLp, hsupp_z] with x hx1 hx2 hx_not
      exact hx1.trans (hx2 hx_not)
    have hbound_z := hω v_z hv_mem
    have hnorm_vz : ‖v_z.toLp‖ ^ 2 = ∫ x : E_perp, (u.toLp (WithLp.toLp 2 (x, z))) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hr_mem.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only
      have hvx : v_z.toLp x = u.toLp (WithLp.toLp 2 (x, z)) := hx
      rw [hvx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hsemi_vz : v_z.fracSeminormSq =
        ∫ ξ : E_perp, (2 * π * ‖ξ‖) ^ (2 * s) * ‖P (WithLp.toLp 2 (ξ, z))‖ ^ 2 := by
      rw [fracSeminormSq_eq_integral hs.le, (fourierLp_def v_z).trans (congrArg 𝓕 hofReal_eq)]
      refine integral_congr_ae (hF_slice.mono fun ξ hξ ↦ ?_)
      dsimp only at hξ ⊢; rw [hξ]
    rwa [hnorm_vz, hsemi_vz] at hbound_z
  have hint_u_sq : Integrable
      (fun p : ℝ × E_perp ↦ (u.toLp (WithLp.toLp 2 (p.2, p.1))) ^ 2)
      (volume.prod volume) :=
    hmp_z.integrable_comp_emb hemb_z |>.mpr (Lp.memLp u.toLp).integrable_sq
  have hint_mP_sq : Integrable
      (fun p : ℝ × E_perp ↦
        (2 * π * ‖p.2‖) ^ (2 * s) * ‖P (WithLp.toLp 2 (p.2, p.1))‖ ^ 2)
      (volume.prod volume) :=
    hmp_z.integrable_comp_emb hemb_z |>.mpr (integrable_norm_sq_mul_fst P hP_m)
  have hint_ineq := integral_mono_ae (hint_u_sq.integral_prod_left.const_mul c)
    hint_mP_sq.integral_prod_left hpointwise
  have hLHS_eq : (∫ z : ℝ, c * ∫ x : E_perp, (u.toLp (WithLp.toLp 2 (x, z))) ^ 2) =
      c * ‖u.toLp‖ ^ 2 := by
    rw [integral_const_mul, ← integral_prod _ hint_u_sq,
      hmp_z.integral_comp hemb_z (fun w : WithLp 2 (E_perp × ℝ) ↦ (u.toLp w) ^ 2)]
    congr 1; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (.of_forall fun w ↦ by simp [sq])
  have hRHS_le : (∫ z : ℝ,
      ∫ ξ : E_perp, (2 * π * ‖ξ‖) ^ (2 * s) * ‖P (WithLp.toLp 2 (ξ, z))‖ ^ 2) ≤
      u.fracSeminormSq := by
    have hcomp_eq : (∫ p : ℝ × E_perp,
        (2 * π * ‖p.2‖) ^ (2 * s) * ‖P (WithLp.toLp 2 (p.2, p.1))‖ ^ 2 ∂volume.prod volume) =
        ∫ w : WithLp 2 (E_perp × ℝ), (2 * π * ‖w.fst‖) ^ (2 * s) * ‖P w‖ ^ 2 :=
      hmp_z.integral_comp hemb_z
        (fun w : WithLp 2 (E_perp × ℝ) ↦ (2 * π * ‖w.fst‖) ^ (2 * s) * ‖P w‖ ^ 2)
    rw [← integral_prod _ hint_mP_sq, hcomp_eq,
      ← lp_norm_sq_mul_fst_eq P hP_m, hnorm_sq_eq,
      lp_norm_sq_mul_fst_eq (partialFourierZL2 P) hF_m', ← hFZ,
      fracSeminormSq_eq_integral hs.le]
    have hint2 : Integrable
        (fun w : WithLp 2 (E_perp × ℝ) ↦
          (2 * π * ‖w‖) ^ (2 * s) * ‖u.fourierLp w‖ ^ 2) volume := by
      refine ((Lp.memLp u.weightedFourier).integrable_norm_rpow two_ne_zero
        ENNReal.ofNat_ne_top).congr ?_
      filter_upwards [weightedFourier_ae hs.le u] with w hw
      rw [hw, ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) s), mul_pow,
        ← Real.rpow_natCast ((2 * π * ‖w‖) ^ s) 2, ← Real.rpow_mul (by positivity)]
      congr 2; ring
    refine integral_mono (integrable_norm_sq_mul_fst u.fourierLp hF_m) hint2 fun w ↦ ?_
    have hle_norm : ‖w.fst‖ ≤ ‖w‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
      (by rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖w.snd‖])
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)) (sq_nonneg _)
  linarith

end ProductTensor

end TauCeti.RealFracSobolev
