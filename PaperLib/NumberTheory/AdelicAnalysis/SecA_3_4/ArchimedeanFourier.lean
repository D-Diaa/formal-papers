module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.ArchimedeanTamagawa
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_3_4.SAdeleGroup
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Global Archimedean Additive Character, Tamagawa Measure, and Self-Duality

For a number field `F`, this module defines the standard unitary additive character
`ψ_∞ = ∏_{w ∣ ∞} ψ_w` (`AdelicAnalysis.infAddChar`) and the Archimedean additive Tamagawa measure
`ν_∞ = ⨂_{w ∣ ∞} ν_w` (`AdelicAnalysis.infAddTamagawa`) on `InfiniteAdeleRing F`, together with
the Archimedean Fourier transform `infFourierTransform` and Archimedean Schwartz space
`infSchwartz`.

It proves global Archimedean Fourier inversion (`infFourierTransform_inversion`), preservation of
`infSchwartz`, and the sesquilinear and `L²` Plancherel identities
(`infFourierTransform_sesq_plancherel`, `infFourierTransform_plancherel`) via Minkowski's Euclidean
model `euclidean.mixedSpace F` and `traceToEuclidean F`.

## Main declarations

- `AdelicAnalysis.infAddChar`: standard unitary additive character on `InfiniteAdeleRing F`.
- `AdelicAnalysis.infAddTamagawa`: Archimedean additive Tamagawa measure `ν_∞ = ⨂_{w ∣ ∞} ν_w`.
- `AdelicAnalysis.infFourierTransform`: Fourier transform on `InfiniteAdeleRing F`.
- `AdelicAnalysis.infSchwartz`: Archimedean Schwartz space `𝒮(F_∞)`.
- `AdelicAnalysis.infFourierTransform_eq_mixedFourier`,
  `AdelicAnalysis.infFourierTransform_inversion`,
  `AdelicAnalysis.infFourierTransform_mem_infSchwartz`,
  `AdelicAnalysis.infFourierTransform_sesq_plancherel`,
  `AdelicAnalysis.infFourierTransform_plancherel`.

## Source correspondence

- Definition A.3.4.1(1) and Remark A.3.4.2 (Archimedean factor of `ν_S` and self-duality wrt
  `ψ_∞`).
-/

public section

noncomputable section

open Filter MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  Set Topology TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate ENNReal FourierTransform NNReal NumberField Real
  RealInnerProductSpace SchwartzMap

namespace AdelicAnalysis

attribute [local instance] Classical.propDecidable

section ArchimedeanCharactersAndMeasures

variable (F : Type*) [Field F] [NumberField F]

/-- The standard unitary additive character `ψ_∞ = ∏_{w ∣ ∞} ψ_w` on `InfiniteAdeleRing F`. -/
def infAddChar : AddChar (InfiniteAdeleRing F) ℂ where
  toFun x := ∏ w : InfinitePlace F, archimedeanAddChar w (x w)
  map_zero_eq_one' := Finset.prod_eq_one fun w _ ↦ AddChar.map_zero_eq_one (archimedeanAddChar w)
  map_add_eq_mul' x y := by
    refine (Finset.prod_congr rfl fun w _ ↦ ?_).trans Finset.prod_mul_distrib
    change archimedeanAddChar w (x w + y w) =
      archimedeanAddChar w (x w) * archimedeanAddChar w (y w)
    exact AddChar.map_add_eq_mul _ _ _

/-- Definitional formula for `infAddChar`. -/
theorem infAddChar_def (x : InfiniteAdeleRing F) :
    infAddChar F x = ∏ w : InfinitePlace F, archimedeanAddChar w (x w) := by
  rw [infAddChar]
  rfl

@[simp]
theorem infAddChar_apply (x : InfiniteAdeleRing F) :
    infAddChar F x = ∏ w : InfinitePlace F, archimedeanAddChar w (x w) :=
  infAddChar_def F x

/-- `infAddChar F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_infAddChar : Continuous (infAddChar F) := by
  have h : (infAddChar F : InfiniteAdeleRing F → ℂ) =
      fun x ↦ ∏ w : InfinitePlace F, archimedeanAddChar w (x w) :=
    funext (infAddChar_apply F)
  rw [h]
  exact continuous_finsetProd _ fun w _ ↦
    (continuous_archimedeanAddChar w).comp (continuous_apply w)

/-- `infAddChar F` takes values on the unit circle. -/
theorem norm_infAddChar (x : InfiniteAdeleRing F) : ‖infAddChar F x‖ = 1 := by
  rw [infAddChar_apply, norm_prod]
  exact Finset.prod_eq_one fun w _ ↦ norm_archimedeanAddChar w (x w)

/-- The infinite-place additive Tamagawa measure `ν_∞ = ⨂_{w ∣ ∞} ν_w` on
`InfiniteAdeleRing F`. -/
def infAddTamagawa : Measure (InfiniteAdeleRing F) :=
  Measure.pi fun w : InfinitePlace F ↦ archimedeanAddTamagawa w

/-- Definitional formula for `infAddTamagawa`. -/
theorem infAddTamagawa_def :
    infAddTamagawa F = Measure.pi fun w : InfinitePlace F ↦ archimedeanAddTamagawa w := by
  rw [infAddTamagawa]

/-- `infAddTamagawa F` is an additive Haar measure on `InfiniteAdeleRing F`. -/
instance isAddHaarMeasure_infAddTamagawa : IsAddHaarMeasure (infAddTamagawa F) := by
  rw [infAddTamagawa_def]
  exact Measure.pi.isAddHaarMeasure _

/-- `infAddTamagawa F` is `σ`-finite. -/
instance sigmaFinite_infAddTamagawa : SigmaFinite (infAddTamagawa F) :=
  inferInstanceAs <| SigmaFinite (Measure.pi fun w : InfinitePlace F ↦ archimedeanAddTamagawa w)

/-- Fourier transform on `InfiniteAdeleRing F` with respect to `infAddChar F` and
`infAddTamagawa F`. -/
def infFourierTransform (f : InfiniteAdeleRing F → ℂ) (y : InfiniteAdeleRing F) : ℂ :=
  ∫ x, f x * infAddChar F (x * y) ∂(infAddTamagawa F)

/-- Definitional formula for `infFourierTransform`. -/
theorem infFourierTransform_def (f : InfiniteAdeleRing F → ℂ) (y : InfiniteAdeleRing F) :
    infFourierTransform F f y = ∫ x, f x * infAddChar F (x * y) ∂(infAddTamagawa F) := by
  rw [infFourierTransform]

end ArchimedeanCharactersAndMeasures

section ArchimedeanGlobal

variable (F : Type*) [Field F] [NumberField F]

private lemma coe_fourierChar_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((Real.fourierChar (∑ i ∈ s, g i) : Circle) : ℂ) =
      ∏ i ∈ s, ((Real.fourierChar (g i) : Circle) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

private lemma infAddChar_eq_fourierChar_mixedInner (x y : InfiniteAdeleRing F) :
    infAddChar F (x * y) =
      (Real.fourierChar (-mixedInner F (InfiniteAdeleRing.homeomorphMixedSpace F x)
        (traceToEuclidean F (InfiniteAdeleRing.homeomorphMixedSpace F y))) : ℂ) := by
  classical
  let e := InfiniteAdeleRing.homeomorphMixedSpace F
  have hreal_coord (w : {w : InfinitePlace F // w.IsReal}) :
      (e (x * y)).1 w = (e x).1 w * (e y).1 w := by
    simp only [e, InfiniteAdeleRing.homeomorphMixedSpace_apply,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    change InfinitePlace.Completion.ringEquivRealOfIsReal w.2 (x w.1 * y w.1) = _
    exact map_mul _ _ _
  have hcomplex_coord (w : {w : InfinitePlace F // w.IsComplex}) :
      (e (x * y)).2 w = (e x).2 w * (e y).2 w := by
    simp only [e, InfiniteAdeleRing.homeomorphMixedSpace_apply,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    change InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2 (x w.1 * y w.1) = _
    exact map_mul _ _ _
  have hmixed :
      mixedInner F (e x) (traceToEuclidean F (e y)) =
        (∑ w : {w : InfinitePlace F // w.IsReal},
          InfinitePlace.Completion.ringEquivRealOfIsReal w.2 (x w.1 * y w.1)) +
        ∑ w : {w : InfinitePlace F // w.IsComplex},
          2 * (InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2 (x w.1 * y w.1)).re := by
    rw [mixedInner_def]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [traceToEuclidean_apply_isReal, ← hreal_coord w]
      simp only [e, InfiniteAdeleRing.homeomorphMixedSpace_apply,
        InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
      rfl
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [traceToEuclidean_apply_isComplex, map_mul, Complex.conj_conj]
      have hconj2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
      rw [hconj2, show (e x).2 w * (2 * (e y).2 w) = 2 * ((e x).2 w * (e y).2 w) by ring,
        ← hcomplex_coord w]
      have hre : (e (x * y)).2 w =
          InfinitePlace.Completion.ringEquivComplexOfIsComplex w.2 (x w.1 * y w.1) := by
        simp only [e, InfiniteAdeleRing.homeomorphMixedSpace_apply,
          InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
        rfl
      rw [hre, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
  rw [hmixed, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    AddChar.map_add_eq_mul, Circle.coe_mul, coe_fourierChar_sum, coe_fourierChar_sum]
  rw [infAddChar_apply]
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace F ↦ w.IsReal)
    (fun w : InfinitePlace F ↦ archimedeanAddChar w ((x * y) w))
  rw [← hsplit]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    exact archimedeanAddChar_of_isReal w.2 (x w.1 * y w.1)
  · let eC : {w : InfinitePlace F // ¬ w.IsReal} ≃ {w : InfinitePlace F // w.IsComplex} :=
      Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex
    rw [← Equiv.prod_comp eC]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hw : eC w = ⟨w.1, InfinitePlace.not_isReal_iff_isComplex.mp w.2⟩ := rfl
    rw [hw]
    change archimedeanAddChar w.1 (x w.1 * y w.1) = _
    rw [archimedeanAddChar_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp w.2)]
    ring_nf

private lemma infAddChar_neg_eq_fourierChar_mixedInner (x y : InfiniteAdeleRing F) :
    infAddChar F (-(y * x)) =
      (Real.fourierChar (mixedInner F (InfiniteAdeleRing.homeomorphMixedSpace F y)
        (traceToEuclidean F (InfiniteAdeleRing.homeomorphMixedSpace F x))) : ℂ) := by
  have h1 := infAddChar_eq_fourierChar_mixedInner F (-y) x
  have heneg : InfiniteAdeleRing.homeomorphMixedSpace F (-y) =
      -(InfiniteAdeleRing.homeomorphMixedSpace F y) := by
    simp only [InfiniteAdeleRing.homeomorphMixedSpace_apply, map_neg]
  have hmneg : mixedInner F (-InfiniteAdeleRing.homeomorphMixedSpace F y)
      (traceToEuclidean F (InfiniteAdeleRing.homeomorphMixedSpace F x)) =
      -mixedInner F (InfiniteAdeleRing.homeomorphMixedSpace F y)
        (traceToEuclidean F (InfiniteAdeleRing.homeomorphMixedSpace F x)) := by
    rw [← mixedInnerBilin_apply, map_neg, LinearMap.neg_apply, mixedInnerBilin_apply]
  rw [neg_mul] at h1
  rw [h1, heneg, hmneg, neg_neg]

/-- Pushforward of `infAddTamagawa F` to Minkowski's mixed space `mixedSpace F` equals
`2^{r₂} • volume`. -/
theorem map_homeomorphMixedSpace_infAddTamagawa :
    (infAddTamagawa F).map (InfiniteAdeleRing.homeomorphMixedSpace F) =
      (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F •
        (volume : Measure (mixedSpace F)) := by
  rw [infAddTamagawa_def]
  exact map_homeomorphMixedSpace_pi_archimedeanAddTamagawa

private lemma integrable_comp_infAddTamagawa_iff
    {f : InfiniteAdeleRing F → ℂ} :
    Integrable f (infAddTamagawa F) ↔
      Integrable (fun u : mixedSpace F ↦
        f ((InfiniteAdeleRing.homeomorphMixedSpace F).symm u))
        (volume : Measure (mixedSpace F)) := by
  let h := InfiniteAdeleRing.homeomorphMixedSpace F
  have hemb : MeasurableEmbedding (h : InfiniteAdeleRing F → mixedSpace F) :=
    h.toMeasurableEquiv.measurableEmbedding
  have h1 : Integrable (fun u : mixedSpace F ↦ f (h.symm u)) (Measure.map h (infAddTamagawa F)) ↔
      Integrable f (infAddTamagawa F) := by
    rw [hemb.integrable_map_iff]
    simp [Function.comp_def, h.symm_apply_apply]
  rw [← h1, map_homeomorphMixedSpace_infAddTamagawa F]
  have hne : (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F ≠ 0 :=
    pow_ne_zero _ (by norm_num)
  have htop : (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F ≠ ⊤ :=
    ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  exact integrable_smul_measure hne htop

/-- The global Archimedean Fourier transform `infFourierTransform` expressed via `mixedFourier`
on Minkowski's mixed space (`2^{r₂}` factor comes from `ν_∞ = 2^{r₂} dx`). -/
theorem infFourierTransform_eq_mixedFourier (f : InfiniteAdeleRing F → ℂ)
    (y : InfiniteAdeleRing F) :
    infFourierTransform F f y =
      ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
        mixedFourier F (fun u ↦ f ((InfiniteAdeleRing.homeomorphMixedSpace F).symm u))
          (traceToEuclidean F (InfiniteAdeleRing.homeomorphMixedSpace F y)) := by
  let h := InfiniteAdeleRing.homeomorphMixedSpace F
  have hemb : MeasurableEmbedding (h : InfiniteAdeleRing F → mixedSpace F) :=
    h.toMeasurableEquiv.measurableEmbedding
  rw [infFourierTransform_def, mixedFourier_apply]
  have hinter :
      ∫ x, f x * infAddChar F (x * y) ∂(infAddTamagawa F) =
        ∫ u : mixedSpace F,
          Real.fourierChar (-mixedInner F u (traceToEuclidean F (h y))) •
            f (h.symm u) ∂(Measure.map h (infAddTamagawa F)) := by
    rw [hemb.integral_map]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [h.symm_apply_apply, infAddChar_eq_fourierChar_mixedInner F x y, Circle.smul_def,
      smul_eq_mul, mul_comm]
  rw [hinter, map_homeomorphMixedSpace_infAddTamagawa F, integral_smul_measure,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, Complex.real_smul]
  push_cast
  rfl

/-- **Global Archimedean Fourier inversion** on `InfiniteAdeleRing F` with respect to
`infAddChar F` and `infAddTamagawa F`: holds for every continuous integrable `f` whose Fourier
transform `infFourierTransform F f` is also integrable. -/
theorem infFourierTransform_inversion {f : InfiniteAdeleRing F → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f (infAddTamagawa F))
    (hFf_int : Integrable (infFourierTransform F f) (infAddTamagawa F))
    (x : InfiniteAdeleRing F) :
    ∫ y, infFourierTransform F f y * infAddChar F (-(y * x)) ∂(infAddTamagawa F) = f x := by
  let h := InfiniteAdeleRing.homeomorphMixedSpace F
  let T : mixedSpace F ≃L[ℝ] mixedSpace F := traceToEuclidean F
  let g : euclidean.mixedSpace F → ℂ := fun z ↦ f (h.symm (euclidean.toMixed F z))
  have hg_cont : Continuous g :=
    hf_cont.comp (h.symm.continuous.comp (euclidean.toMixed F).continuous)
  have he_emb : MeasurableEmbedding (euclidean.toMixed F : euclidean.mixedSpace F → mixedSpace F) :=
    (euclidean.toMixed F).toHomeomorph.measurableEmbedding
  have hg_int : Integrable g (volume : Measure (euclidean.mixedSpace F)) := by
    have hm : Integrable (fun u : mixedSpace F ↦ f (h.symm u)) (volume : Measure (mixedSpace F)) :=
      (integrable_comp_infAddTamagawa_iff F).mp hf_int
    exact ((euclidean.volumePreserving_toMixed F).integrable_comp_emb he_emb).mpr hm
  have hemb_h : MeasurableEmbedding (h : InfiniteAdeleRing F → mixedSpace F) :=
    h.toMeasurableEquiv.measurableEmbedding
  have hF_rel (u : mixedSpace F) :
      infFourierTransform F f (h.symm u) =
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          mixedFourier F (fun v ↦ f (h.symm v)) (T u) := by
    rw [infFourierTransform_eq_mixedFourier F f (h.symm u), h.apply_symm_apply]
  have hFg_rel (z : euclidean.mixedSpace F) :
      infFourierTransform F f (h.symm (T.symm (euclidean.toMixed F z))) =
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) * 𝓕 g z := by
    rw [hF_rel, T.apply_symm_apply, mixedFourier_toMixed]
  have habs_det : |LinearMap.det (T : mixedSpace F →ₗ[ℝ] mixedSpace F)| =
      4 ^ InfinitePlace.nrComplexPlaces F := abs_det_traceToEuclidean F
  have hdet_ne : LinearMap.det (T : mixedSpace F →ₗ[ℝ] mixedSpace F) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at habs_det
    exact (pow_pos (by norm_num : (0 : ℝ) < 4) _).ne' habs_det.symm
  have hmap_T :
      Measure.map T.symm (volume : Measure (mixedSpace F)) =
        ENNReal.ofReal (4 ^ InfinitePlace.nrComplexPlaces F : ℝ) •
          (volume : Measure (mixedSpace F)) := by
    have hdet_symm :
        |LinearMap.det (T.symm : mixedSpace F →ₗ[ℝ] mixedSpace F)| =
          (|LinearMap.det (T : mixedSpace F →ₗ[ℝ] mixedSpace F)|)⁻¹ := by
      rw [← abs_inv]
      congr 1
      have hcomp :
          (T : mixedSpace F →ₗ[ℝ] mixedSpace F).comp (T.symm : mixedSpace F →ₗ[ℝ] mixedSpace F) =
            LinearMap.id := by
        ext v <;> simp
      have hmul :
          LinearMap.det (T : mixedSpace F →ₗ[ℝ] mixedSpace F) *
            LinearMap.det (T.symm : mixedSpace F →ₗ[ℝ] mixedSpace F) = 1 := by
        rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
      exact eq_inv_of_mul_eq_one_right hmul
    have hdet_symm_ne : LinearMap.det (T.symm : mixedSpace F →ₗ[ℝ] mixedSpace F) ≠ 0 :=
      fun h0 ↦ by
        rw [h0, abs_zero] at hdet_symm
        exact (inv_ne_zero (by rw [habs_det]; positivity)) hdet_symm.symm
    change Measure.map (T.symm : mixedSpace F →ₗ[ℝ] mixedSpace F) (volume : Measure _) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_symm_ne, abs_inv, hdet_symm,
      inv_inv, habs_det]
  have hT_emb : MeasurableEmbedding (T.symm : mixedSpace F → mixedSpace F) :=
    T.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hc2_ne : ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) ≠ 0 := by
    norm_cast
    exact pow_ne_zero _ (by norm_num)
  have hFg_int : Integrable (𝓕 g) (volume : Measure (euclidean.mixedSpace F)) := by
    have h1 : Integrable (fun u : mixedSpace F ↦ infFourierTransform F f (h.symm u))
        (volume : Measure (mixedSpace F)) :=
      (integrable_comp_infAddTamagawa_iff F).mp hFf_int
    have h2 : Integrable (fun u : mixedSpace F ↦ infFourierTransform F f (h.symm (T.symm u)))
        (volume : Measure (mixedSpace F)) := by
      have h3 : Integrable (fun u : mixedSpace F ↦ infFourierTransform F f (h.symm u))
          (Measure.map T.symm (volume : Measure (mixedSpace F))) := by
        rw [hmap_T]
        exact h1.smul_measure ENNReal.ofReal_ne_top
      exact hT_emb.integrable_map_iff.mp h3
    have h4 : Integrable (fun z : euclidean.mixedSpace F ↦
        infFourierTransform F f (h.symm (T.symm (euclidean.toMixed F z))))
        (volume : Measure (euclidean.mixedSpace F)) :=
      ((euclidean.volumePreserving_toMixed F).integrable_comp_emb he_emb).mpr h2
    have h5 := h4.const_mul (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ))⁻¹
    refine h5.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [hFg_rel z, inv_mul_cancel_left₀ hc2_ne]
  have hinter :
      ∫ y, infFourierTransform F f y * infAddChar F (-(y * x)) ∂(infAddTamagawa F) =
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          ∫ u : mixedSpace F,
            infFourierTransform F f (h.symm u) *
              (Real.fourierChar (mixedInner F u (T (h x))) : ℂ)
            ∂(volume : Measure (mixedSpace F)) := by
    have hmap := hemb_h.integral_map (μ := infAddTamagawa F)
      (fun u : mixedSpace F ↦
        infFourierTransform F f (h.symm u) *
          (Real.fourierChar (mixedInner F u (T (h x))) : ℂ))
    have hpt :
        (fun y : InfiniteAdeleRing F ↦
          infFourierTransform F f (h.symm (h y)) *
            (Real.fourierChar (mixedInner F (h y) (T (h x))) : ℂ)) =
        fun y : InfiniteAdeleRing F ↦
          infFourierTransform F f y * infAddChar F (-(y * x)) := by
      funext y
      rw [h.symm_apply_apply]
      congr 1
      exact (infAddChar_neg_eq_fourierChar_mixedInner F x y).symm.trans (by rw [mul_comm])
    rw [← integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hpt y), ← hmap,
      map_homeomorphMixedSpace_infAddTamagawa F, integral_smul_measure, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Complex.real_smul]
    push_cast
    rfl
  have hchgT :
      ∫ u : mixedSpace F,
          infFourierTransform F f (h.symm u) * (Real.fourierChar (mixedInner F u (T (h x))) : ℂ)
          ∂(volume : Measure (mixedSpace F)) =
        ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
          ∫ w : mixedSpace F,
            (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
              mixedFourier F (fun v ↦ f (h.symm v)) w) *
              (Real.fourierChar (mixedInner F (T.symm w) (T (h x))) : ℂ)
            ∂(volume : Measure (mixedSpace F)) := by
    let Tf : mixedSpace F → mixedSpace F := T
    have hTf_emb : MeasurableEmbedding Tf := T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hmap_Tf :
        Measure.map Tf (volume : Measure (mixedSpace F)) =
          ENNReal.ofReal ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ •
            (volume : Measure (mixedSpace F)) := by
      change Measure.map (T : mixedSpace F →ₗ[ℝ] mixedSpace F) volume = _
      have : IsAddHaarMeasure (volume : Measure (mixedSpace F)) := inferInstance
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv, habs_det]
    have hm := hTf_emb.integral_map (μ := (volume : Measure (mixedSpace F)))
      (fun w : mixedSpace F ↦
        (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          mixedFourier F (fun v ↦ f (h.symm v)) w) *
          (Real.fourierChar (mixedInner F (T.symm w) (T (h x))) : ℂ))
    rw [hmap_Tf, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
      at hm
    have hpt :
        (fun u : mixedSpace F ↦
          (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            mixedFourier F (fun v ↦ f (h.symm v)) (T u)) *
            (Real.fourierChar (mixedInner F (T.symm (T u)) (T (h x))) : ℂ)) =
        fun u : mixedSpace F ↦
          infFourierTransform F f (h.symm u) *
            (Real.fourierChar (mixedInner F u (T (h x))) : ℂ) := by
      funext u
      rw [hF_rel u, T.symm_apply_apply]
    have hhm :
        ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
            ∫ w : mixedSpace F,
              (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ f (h.symm v)) w) *
                (Real.fourierChar (mixedInner F (T.symm w) (T (h x))) : ℂ)
              ∂(volume : Measure (mixedSpace F)) =
          ∫ u : mixedSpace F,
            infFourierTransform F f (h.symm u) *
              (Real.fourierChar (mixedInner F u (T (h x))) : ℂ)
            ∂(volume : Measure (mixedSpace F)) := by
      calc
        ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
            ∫ w : mixedSpace F,
              (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ f (h.symm v)) w) *
                (Real.fourierChar (mixedInner F (T.symm w) (T (h x))) : ℂ)
              ∂(volume : Measure (mixedSpace F))
            = (((((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ : ℝ) : ℂ) *
                ∫ w : mixedSpace F,
                  (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                    mixedFourier F (fun v ↦ f (h.symm v)) w) *
                    (Real.fourierChar (mixedInner F (T.symm w) (T (h x))) : ℂ)
                  ∂(volume : Measure (mixedSpace F))) := by
              push_cast; rfl
        _ = ∫ u : mixedSpace F,
              (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ f (h.symm v)) (T u)) *
                (Real.fourierChar (mixedInner F (T.symm (T u)) (T (h x))) : ℂ)
              ∂(volume : Measure (mixedSpace F)) := by
              simpa [Tf] using hm
        _ = ∫ u : mixedSpace F,
              infFourierTransform F f (h.symm u) *
                (Real.fourierChar (mixedInner F u (T (h x))) : ℂ)
              ∂(volume : Measure (mixedSpace F)) := by
              rw [integral_congr_ae (Eventually.of_forall fun u ↦ congrFun hpt u)]
    exact hhm.symm
  have hinner_symm (w : mixedSpace F) :
      mixedInner F (T.symm w) (T (h x)) = mixedInner F w (h x) := by
    rw [mixedInner_def, mixedInner_def]
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      have h1 : (T.symm w).1 v = w.1 v := by
        have hT := congrArg (fun p : mixedSpace F ↦ p.1 v) (T.apply_symm_apply w)
        dsimp only [T] at hT
        rwa [traceToEuclidean_apply_isReal] at hT
      rw [h1, traceToEuclidean_apply_isReal]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hw : (T (T.symm w)).2 v = w.2 v :=
        congrArg (fun p : mixedSpace F ↦ p.2 v) (T.apply_symm_apply w)
      rw [traceToEuclidean_apply_isComplex] at hw
      have hconj2 : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
      have h1 : (T.symm w).2 v = (2 : ℝ)⁻¹ * conj (w.2 v) := by
        have hconj : conj (2 * conj ((T.symm w).2 v)) = conj (w.2 v) := congrArg conj hw
        rw [map_mul, hconj2, Complex.conj_conj] at hconj
        have h2 := congrArg ((2⁻¹ : ℂ) * ·) hconj
        rw [← mul_assoc] at h2
        simpa using h2
      rw [h1, traceToEuclidean_apply_isComplex, map_mul, hconj2, Complex.conj_conj]
      have hid : ((2 : ℝ)⁻¹ * conj (w.2 v)) * (2 * (h x).2 v) = (h x).2 v * conj (w.2 v) := by
        push_cast; ring
      rw [hid]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  have heuc :
      ∫ w : mixedSpace F,
          mixedFourier F (fun v ↦ f (h.symm v)) w *
            (Real.fourierChar (mixedInner F w (h x)) : ℂ)
          ∂(volume : Measure (mixedSpace F)) =
        f x := by
    rw [← (euclidean.volumePreserving_toMixed F).integral_comp he_emb]
    obtain ⟨x₀, hx₀⟩ := (euclidean.toMixed F).surjective (h x)
    rw [← hx₀]
    have hpt :
        (fun z : euclidean.mixedSpace F ↦
          mixedFourier F (fun v ↦ f (h.symm v)) (euclidean.toMixed F z) *
            (Real.fourierChar (mixedInner F (euclidean.toMixed F z)
              (euclidean.toMixed F x₀)) : ℂ)) =
          fun z : euclidean.mixedSpace F ↦ Real.fourierChar ⟪z, x₀⟫ • 𝓕 g z := by
      funext z
      rw [mixedFourier_toMixed, mixedInner_toMixed, Circle.smul_def, smul_eq_mul, mul_comm]
    rw [integral_congr_ae (Eventually.of_forall fun z ↦ congrFun hpt z), ← Real.fourierInv_eq,
      hg_cont.fourierInv_fourier_eq hg_int hFg_int]
    simp [g, hx₀, h.symm_apply_apply]
  rw [hinter, hchgT]
  have hrew :
      (fun w : mixedSpace F ↦
        (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          mixedFourier F (fun v ↦ f (h.symm v)) w) *
          (Real.fourierChar (mixedInner F (T.symm w) (T (h x))) : ℂ)) =
      fun w : mixedSpace F ↦
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          (mixedFourier F (fun v ↦ f (h.symm v)) w *
            (Real.fourierChar (mixedInner F w (h x)) : ℂ)) := by
    funext w
    rw [hinner_symm w]
    ring
  rw [hrew, integral_const_mul, heuc]
  have h4 : ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) =
      ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) := by
    rw [← mul_pow]
    norm_num
  rw [h4]
  field_simp [hc2_ne]

section SchwartzArchimedean

/-- The Archimedean Schwartz space `infSchwartz F`: functions `f : InfiniteAdeleRing F → ℂ`
whose pullback to `euclidean.mixedSpace F` is a Mathlib Schwartz function
`𝓢(euclidean.mixedSpace F, ℂ)`. -/
def infSchwartz : Submodule ℂ (InfiniteAdeleRing F → ℂ) where
  carrier := {f : InfiniteAdeleRing F → ℂ |
    ∃ φ : 𝓢(euclidean.mixedSpace F, ℂ),
      f = fun x ↦ φ ((euclidean.toMixed F).symm (InfiniteAdeleRing.homeomorphMixedSpace F x))}
  zero_mem' := ⟨0, rfl⟩
  add_mem' := by
    rintro f₁ f₂ ⟨φ₁, rfl⟩ ⟨φ₂, rfl⟩
    exact ⟨φ₁ + φ₂, rfl⟩
  smul_mem' := by
    rintro c f ⟨φ, rfl⟩
    exact ⟨c • φ, rfl⟩

/-- Membership characterization for `infSchwartz F`. -/
theorem mem_infSchwartz_iff {f : InfiniteAdeleRing F → ℂ} :
    f ∈ infSchwartz F ↔
      ∃ φ : 𝓢(euclidean.mixedSpace F, ℂ),
        f = fun x ↦
          φ ((euclidean.toMixed F).symm (InfiniteAdeleRing.homeomorphMixedSpace F x)) :=
  Iff.rfl

/-- Every Archimedean Schwartz function is continuous. -/
theorem continuous_of_mem_infSchwartz {f : InfiniteAdeleRing F → ℂ} (hf : f ∈ infSchwartz F) :
    Continuous f := by
  rcases hf with ⟨φ, rfl⟩
  exact φ.continuous.comp ((euclidean.toMixed F).symm.continuous.comp
    (InfiniteAdeleRing.homeomorphMixedSpace F).continuous)

/-- Every Archimedean Schwartz function is integrable with respect to `infAddTamagawa F`. -/
theorem integrable_of_mem_infSchwartz {f : InfiniteAdeleRing F → ℂ} (hf : f ∈ infSchwartz F) :
    Integrable f (infAddTamagawa F) := by
  rcases hf with ⟨φ, rfl⟩
  rw [integrable_comp_infAddTamagawa_iff]
  have hcomp :
      (fun u : mixedSpace F ↦
        φ ((euclidean.toMixed F).symm
          (InfiniteAdeleRing.homeomorphMixedSpace F
            ((InfiniteAdeleRing.homeomorphMixedSpace F).symm u)))) =
      fun u : mixedSpace F ↦ φ ((euclidean.toMixed F).symm u) := by
    funext u
    rw [(InfiniteAdeleRing.homeomorphMixedSpace F).apply_symm_apply]
  rw [hcomp]
  have he_emb :
      MeasurableEmbedding (euclidean.toMixed F : euclidean.mixedSpace F → mixedSpace F) :=
    (euclidean.toMixed F).toHomeomorph.measurableEmbedding
  have hphi_int :
      Integrable (φ : euclidean.mixedSpace F → ℂ) (volume : Measure (euclidean.mixedSpace F)) :=
    φ.integrable
  have hcomp_eq :
      (fun x : euclidean.mixedSpace F ↦ φ ((euclidean.toMixed F).symm (euclidean.toMixed F x))) =
        (φ : euclidean.mixedSpace F → ℂ) := by
    funext x; simp
  rw [← (euclidean.volumePreserving_toMixed F).integrable_comp_emb he_emb]
  exact hcomp_eq ▸ hphi_int

/-- Every Archimedean Schwartz function is square-integrable with respect to `infAddTamagawa F`. -/
theorem memLp_two_of_mem_infSchwartz {f : InfiniteAdeleRing F → ℂ} (hf : f ∈ infSchwartz F) :
    MemLp f 2 (infAddTamagawa F) := by
  rcases hf with ⟨φ, rfl⟩
  let h := InfiniteAdeleRing.homeomorphMixedSpace F
  have hmLp : MemLp (φ : euclidean.mixedSpace F → ℂ) 2
      (volume : Measure (euclidean.mixedSpace F)) :=
    φ.memLp 2 volume
  have hcont_mixed : Continuous (fun u : mixedSpace F ↦ φ ((euclidean.toMixed F).symm u)) :=
    φ.continuous.comp (euclidean.toMixed F).symm.continuous
  have hmLp_mixed :
      MemLp (fun u : mixedSpace F ↦ φ ((euclidean.toMixed F).symm u)) 2
        (volume : Measure (mixedSpace F)) := by
    rw [← (euclidean.volumePreserving_toMixed F).map_eq]
    refine (memLp_map_measure_iff hcont_mixed.aestronglyMeasurable
      (euclidean.toMixed F).continuous.aemeasurable).mpr ?_
    simpa [Function.comp_def] using hmLp
  have hmLp_map :
      MemLp (fun u : mixedSpace F ↦ φ ((euclidean.toMixed F).symm u)) 2
        (Measure.map h (infAddTamagawa F)) := by
    rw [map_homeomorphMixedSpace_infAddTamagawa F]
    have hpow : (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F ≠ ⊤ :=
      ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    exact hmLp_mixed.smul_measure hpow
  exact (memLp_map_measure_iff hcont_mixed.aestronglyMeasurable
    h.continuous.aemeasurable).mp hmLp_map

/-- `infFourierTransform F` preserves the Archimedean Schwartz space `infSchwartz F`. -/
theorem infFourierTransform_mem_infSchwartz {f : InfiniteAdeleRing F → ℂ}
    (hf : f ∈ infSchwartz F) :
    infFourierTransform F f ∈ infSchwartz F := by
  rcases hf with ⟨φ, rfl⟩
  let h := InfiniteAdeleRing.homeomorphMixedSpace F
  let T : mixedSpace F ≃L[ℝ] mixedSpace F := traceToEuclidean F
  let T' : euclidean.mixedSpace F ≃L[ℝ] mixedSpace F :=
    (euclidean.toMixed F : euclidean.mixedSpace F ≃L[ℝ] mixedSpace F).trans T
  let A : euclidean.mixedSpace F ≃L[ℝ] euclidean.mixedSpace F :=
    T'.trans (euclidean.toMixed F).symm
  let ψ : 𝓢(euclidean.mixedSpace F, ℂ) :=
    ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕 φ)
  refine ⟨ψ, funext fun y ↦ ?_⟩
  rw [infFourierTransform_eq_mixedFourier F _ y]
  have harg :
      (fun u : mixedSpace F ↦ φ ((euclidean.toMixed F).symm (h (h.symm u)))) =
      fun u : mixedSpace F ↦ φ ((euclidean.toMixed F).symm u) := by
    funext u; rw [h.apply_symm_apply]
  rw [harg]
  have heq_y : T (h y) = euclidean.toMixed F (A ((euclidean.toMixed F).symm (h y))) := by
    simp [A, T', ContinuousLinearEquiv.trans_apply]
  rw [heq_y, mixedFourier_toMixed]
  have hcomp_id :
      (fun x : euclidean.mixedSpace F ↦ φ ((euclidean.toMixed F).symm (euclidean.toMixed F x))) =
        (φ : euclidean.mixedSpace F → ℂ) := by
    funext x; simp
  rw [hcomp_id]
  simp only [ψ, _root_.smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, SchwartzMap.fourier_coe, smul_eq_mul]
  rfl

/-- Sesquilinear Plancherel identity for `infFourierTransform F` on `infSchwartz F`. -/
theorem infFourierTransform_sesq_plancherel {f g : InfiniteAdeleRing F → ℂ}
    (hf : f ∈ infSchwartz F) (hg : g ∈ infSchwartz F) :
    ∫ y, infFourierTransform F f y * conj (infFourierTransform F g y) ∂(infAddTamagawa F) =
      ∫ x, f x * conj (g x) ∂(infAddTamagawa F) := by
  rcases hf with ⟨φ, rfl⟩
  rcases hg with ⟨ψ, rfl⟩
  let h := InfiniteAdeleRing.homeomorphMixedSpace F
  let T : mixedSpace F ≃L[ℝ] mixedSpace F := traceToEuclidean F
  have hemb_h : MeasurableEmbedding (h : InfiniteAdeleRing F → mixedSpace F) :=
    h.toMeasurableEquiv.measurableEmbedding
  have he_emb : MeasurableEmbedding (euclidean.toMixed F : euclidean.mixedSpace F → mixedSpace F) :=
    (euclidean.toMixed F).toHomeomorph.measurableEmbedding
  have hT_det : |LinearMap.det (T : mixedSpace F →ₗ[ℝ] mixedSpace F)| =
      4 ^ InfinitePlace.nrComplexPlaces F := abs_det_traceToEuclidean F
  have hdet_ne : LinearMap.det (T : mixedSpace F →ₗ[ℝ] mixedSpace F) ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hT_det
    exact (pow_pos (by norm_num : (0 : ℝ) < 4) _).ne' hT_det.symm
  have hT_emb : MeasurableEmbedding (T : mixedSpace F → mixedSpace F) :=
    T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hF_rel (u : mixedSpace F) (χ : 𝓢(euclidean.mixedSpace F, ℂ)) :
      infFourierTransform F (fun x ↦ χ ((euclidean.toMixed F).symm (h x))) (h.symm u) =
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          mixedFourier F (fun v ↦ χ ((euclidean.toMixed F).symm v)) (T u) := by
    rw [infFourierTransform_eq_mixedFourier, h.apply_symm_apply]
    congr 1
    refine congrArg (fun fn ↦ mixedFourier F fn (T u)) (funext fun v ↦ ?_)
    rw [h.apply_symm_apply]
  have hmap_lhs :
      ∫ y, infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) y *
          conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x))) y)
          ∂(infAddTamagawa F) =
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          ∫ u : mixedSpace F,
            infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) (h.symm u) *
              conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x)))
                (h.symm u))
            ∂(volume : Measure (mixedSpace F)) := by
    have hm := hemb_h.integral_map (μ := infAddTamagawa F)
      (fun u : mixedSpace F ↦
        infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) (h.symm u) *
          conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x))) (h.symm u)))
    have hpt :
        (fun y ↦
          infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) (h.symm (h y)) *
            conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x)))
              (h.symm (h y)))) =
        fun y ↦
          infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) y *
            conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x))) y) := by
      funext y; simp [h.symm_apply_apply]
    rw [← integral_congr_ae (Eventually.of_forall fun y ↦ congrFun hpt y), ← hm,
      map_homeomorphMixedSpace_infAddTamagawa F, integral_smul_measure, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Complex.real_smul]
    push_cast
    rfl
  have hchgT :
      ∫ u : mixedSpace F,
          infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) (h.symm u) *
            conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x)))
              (h.symm u))
          ∂(volume : Measure (mixedSpace F)) =
        ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
          ∫ w : mixedSpace F,
            (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
              mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w) *
              conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)
            ∂(volume : Measure (mixedSpace F)) := by
    have hm := hT_emb.integral_map (μ := (volume : Measure (mixedSpace F)))
      (fun w : mixedSpace F ↦
        (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w) *
          conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w))
    have hmap_vol :
        Measure.map (T : mixedSpace F → mixedSpace F) (volume : Measure (mixedSpace F)) =
          ENNReal.ofReal ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ •
            (volume : Measure (mixedSpace F)) := by
      change Measure.map (T : mixedSpace F →ₗ[ℝ] mixedSpace F) volume = _
      have : IsAddHaarMeasure (volume : Measure (mixedSpace F)) := inferInstance
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv, hT_det]
    rw [hmap_vol, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      Complex.real_smul] at hm
    have hpt :
        (fun u : mixedSpace F ↦
          (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) (T u)) *
            conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
              mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) (T u))) =
        fun u : mixedSpace F ↦
          infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) (h.symm u) *
            conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x)))
              (h.symm u)) := by
      funext u; rw [hF_rel u φ, hF_rel u ψ]
    calc
      ∫ u : mixedSpace F,
          infFourierTransform F (fun x ↦ φ ((euclidean.toMixed F).symm (h x))) (h.symm u) *
            conj (infFourierTransform F (fun x ↦ ψ ((euclidean.toMixed F).symm (h x)))
              (h.symm u))
          ∂(volume : Measure (mixedSpace F))
          = ∫ u : mixedSpace F,
              (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) (T u)) *
                conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                  mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) (T u))
              ∂(volume : Measure (mixedSpace F)) := by
            rw [integral_congr_ae (Eventually.of_forall fun u ↦ congrFun hpt.symm u)]
      _ = (((((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F)⁻¹ : ℝ) : ℂ) *
            ∫ w : mixedSpace F,
              (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w) *
                conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                  mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)
              ∂(volume : Measure (mixedSpace F))) := hm.symm
      _ = ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ)⁻¹ *
            ∫ w : mixedSpace F,
              (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w) *
                conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
                  mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)
              ∂(volume : Measure (mixedSpace F)) := by
            push_cast; rfl
  have heuc_lhs :
      ∫ w : mixedSpace F,
          mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w *
            conj (mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)
          ∂(volume : Measure (mixedSpace F)) =
        ∫ z : euclidean.mixedSpace F, φ z * conj (ψ z)
          ∂(volume : Measure (euclidean.mixedSpace F)) := by
    have hcomp := (euclidean.volumePreserving_toMixed F).integral_comp he_emb
      (fun w : mixedSpace F ↦
        mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w *
          conj (mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w))
    have hφ_comp :
        (fun x : euclidean.mixedSpace F ↦ φ ((euclidean.toMixed F).symm (euclidean.toMixed F x))) =
          (φ : euclidean.mixedSpace F → ℂ) := by
      funext x; simp
    have hψ_comp :
        (fun x : euclidean.mixedSpace F ↦ ψ ((euclidean.toMixed F).symm (euclidean.toMixed F x))) =
          (ψ : euclidean.mixedSpace F → ℂ) := by
      funext x; simp
    have hpt :
        (fun z : euclidean.mixedSpace F ↦
          mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) (euclidean.toMixed F z) *
            conj (mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v))
              (euclidean.toMixed F z))) =
        fun z : euclidean.mixedSpace F ↦ 𝓕 (φ : euclidean.mixedSpace F → ℂ) z *
          conj (𝓕 (ψ : euclidean.mixedSpace F → ℂ) z) := by
      funext z
      rw [mixedFourier_toMixed, mixedFourier_toMixed, hφ_comp, hψ_comp]
    rw [← hcomp]
    rw [integral_congr_ae (Eventually.of_forall fun z ↦ congrFun hpt z)]
    have hpl := SchwartzMap.integral_inner_fourier_fourier ψ φ
    simp_rw [RCLike.inner_apply', SchwartzMap.fourier_coe, mul_comm] at hpl
    exact hpl
  have hrhs_eq :
      ∫ x, φ ((euclidean.toMixed F).symm (h x)) * conj (ψ ((euclidean.toMixed F).symm (h x)))
          ∂(infAddTamagawa F) =
        ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          ∫ z : euclidean.mixedSpace F, φ z * conj (ψ z)
            ∂(volume : Measure (euclidean.mixedSpace F)) := by
    have hm := hemb_h.integral_map (μ := infAddTamagawa F)
      (fun u : mixedSpace F ↦
        φ ((euclidean.toMixed F).symm u) * conj (ψ ((euclidean.toMixed F).symm u)))
    rw [map_homeomorphMixedSpace_infAddTamagawa F, integral_smul_measure, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Complex.real_smul] at hm
    have heuc_rhs :
        ∫ u : mixedSpace F,
            φ ((euclidean.toMixed F).symm u) * conj (ψ ((euclidean.toMixed F).symm u))
            ∂(volume : Measure (mixedSpace F)) =
          ∫ z : euclidean.mixedSpace F, φ z * conj (ψ z)
            ∂(volume : Measure (euclidean.mixedSpace F)) := by
      rw [← (euclidean.volumePreserving_toMixed F).map_eq,
        he_emb.integral_map (μ := (volume : Measure (euclidean.mixedSpace F)))]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp
    rw [← hm, heuc_rhs]
    push_cast
    rfl
  rw [hmap_lhs, hchgT]
  have hconst_out :
      ∫ w : mixedSpace F,
          (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w) *
            conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
              mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)
          ∂(volume : Measure (mixedSpace F)) =
        ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          ∫ w : mixedSpace F,
            mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w *
              conj (mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)
            ∂(volume : Measure (mixedSpace F)) := by
    have hpt (w : mixedSpace F) :
        (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
          mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w) *
          conj (((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w) =
          ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            (mixedFourier F (fun v ↦ φ ((euclidean.toMixed F).symm v)) w *
              conj (mixedFourier F (fun v ↦ ψ ((euclidean.toMixed F).symm v)) w)) := by
      have hconj : conj ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) =
          ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) := by
        rw [← Complex.ofReal_pow, Complex.conj_ofReal]
      have h4 : ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) =
          ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) *
            ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) := by
        rw [← mul_pow]; norm_num
      rw [map_mul, hconj, h4]
      ring
    simp_rw [hpt, integral_const_mul]
  rw [hconst_out, heuc_lhs, hrhs_eq]
  have h4ne : ((4 : ℝ) ^ InfinitePlace.nrComplexPlaces F : ℂ) ≠ 0 := by
    norm_cast
    exact pow_ne_zero _ (by norm_num)
  field_simp [h4ne]

/-- **Plancherel isometry** for `infFourierTransform F` on `infSchwartz F` with respect to
`infAddTamagawa F`. -/
theorem infFourierTransform_plancherel {f : InfiniteAdeleRing F → ℂ} (hf : f ∈ infSchwartz F) :
    ∫ y, ‖infFourierTransform F f y‖ ^ 2 ∂(infAddTamagawa F) =
      ∫ x, ‖f x‖ ^ 2 ∂(infAddTamagawa F) := by
  have h := infFourierTransform_sesq_plancherel F hf hf
  have hreal :
      (∫ y, ((‖infFourierTransform F f y‖ ^ 2 : ℝ) : ℂ) ∂(infAddTamagawa F)) =
        ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂(infAddTamagawa F) := by
    simpa [Complex.mul_conj', Complex.ofReal_pow] using h
  rw [integral_complex_ofReal, integral_complex_ofReal] at hreal
  exact Complex.ofReal_injective hreal

end SchwartzArchimedean

end ArchimedeanGlobal

end AdelicAnalysis
