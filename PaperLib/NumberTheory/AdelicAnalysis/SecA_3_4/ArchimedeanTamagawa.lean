module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IsOpenUnits

/-!
# Archimedean Local Tamagawa Measures and Standard Additive Characters

For a number field `F` and each Archimedean place `w : NumberField.InfinitePlace F`, this module
defines the standard unitary additive character `ψ_w`, the self-dual local additive Tamagawa
measure `ν_w` (`dx` at real places, `2 dx dy` at complex places), and the local multiplicative
Tamagawa measure `μ_w = |x|_w⁻¹ dν_w(x)` on `w.Completionˣ`. It proves local Fourier inversion
with respect to `ν_w` and identifies the pushforward of `⨂_{w ∣ ∞} ν_w` to Minkowski's mixed
space as `2^{r₂} • volume`.

## Main declarations

- `AdelicAnalysis.archimedeanAddChar`: standard unitary additive character `x ↦ exp(-2πi x)` at
  real places and `z ↦ exp(-4πi Re(z))` at complex places.
- `AdelicAnalysis.archimedeanAddTamagawa`: local additive Tamagawa measure `ν_w`, with
  `isAddHaarMeasure_archimedeanAddTamagawa`, `sigmaFinite_archimedeanAddTamagawa`, and
  `map_homeomorphMixedSpace_pi_archimedeanAddTamagawa`.
- `AdelicAnalysis.archimedeanFourierTransform`,
  `AdelicAnalysis.archimedeanFourierTransform_inversion`: local Fourier transform and self-dual
  Fourier inversion.
- `AdelicAnalysis.archimedeanMulTamagawa`, `AdelicAnalysis.isHaarMeasure_archimedeanMulTamagawa`,
  `AdelicAnalysis.sigmaFinite_archimedeanMulTamagawa`: local multiplicative Tamagawa measure `μ_w`
  on `w.Completionˣ`.

## Source correspondence

- Local Archimedean additive characters and Tamagawa measures (Definition A.3.4.1, Remark A.3.4.2).
-/

public section

noncomputable section

open Filter MeasureTheory Measure NumberField Set Topology
open scoped ComplexConjugate ENNReal FourierTransform NNReal NumberField Pointwise Real
  RealInnerProductSpace

namespace AdelicAnalysis

section Archimedean

variable {F : Type*} [Field F]

/-! #### Standard Archimedean additive character -/

private def realStdAddChar : AddChar ℝ ℂ :=
  Circle.coeHom.compAddChar (Real.fourierChar.compAddMonoidHom (-AddMonoidHom.id ℝ))

private def complexStdAddChar : AddChar ℂ ℂ :=
  Circle.coeHom.compAddChar (Real.fourierChar.compAddMonoidHom ((-2 : ℝ) • Complex.reAddGroupHom))

/-- Standard unitary additive character `ψ_w : F_w → ℂ` at an infinite place `w` of `F`:
at a real place, `x ↦ exp(-2πi x)` via `ringEquivRealOfIsReal`; at a complex place,
`z ↦ exp(-4πi Re(z))` via `ringEquivComplexOfIsComplex`. -/
def archimedeanAddChar (w : InfinitePlace F) : AddChar w.Completion ℂ := by
  classical
  exact if hw : w.IsReal then
    realStdAddChar.compAddMonoidHom
      (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toAddMonoidHom
  else
    complexStdAddChar.compAddMonoidHom
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)).toAddMonoidHom

/-- Formula for `archimedeanAddChar w` at a real place `w`. -/
theorem archimedeanAddChar_of_isReal {w : InfinitePlace F} (hw : w.IsReal) (x : w.Completion) :
    archimedeanAddChar w x =
      (Real.fourierChar (-(InfinitePlace.Completion.ringEquivRealOfIsReal hw x)) : ℂ) := by
  classical
  have hd : archimedeanAddChar w =
      realStdAddChar.compAddMonoidHom
        (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toAddMonoidHom := by
    rw [archimedeanAddChar]
    split_ifs
    rfl
  exact congrArg (fun φ : AddChar w.Completion ℂ ↦ φ x) hd

/-- Formula for `archimedeanAddChar w` at a complex place `w`. -/
theorem archimedeanAddChar_of_isComplex {w : InfinitePlace F} (hw : w.IsComplex)
    (z : w.Completion) : archimedeanAddChar w z =
      (Real.fourierChar (-2 * (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw z).re) :
        ℂ) := by
  classical
  have hnot : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  have hd : archimedeanAddChar w =
      complexStdAddChar.compAddMonoidHom
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).toAddMonoidHom := by
    rw [archimedeanAddChar]
    split_ifs
    rfl
  exact congrArg (fun φ : AddChar w.Completion ℂ ↦ φ z) hd

/-- `archimedeanAddChar w` is continuous. -/
@[continuity, fun_prop]
theorem continuous_archimedeanAddChar (w : InfinitePlace F) :
    Continuous (archimedeanAddChar w) := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [show (archimedeanAddChar w : w.Completion → ℂ) = fun x ↦ (Real.fourierChar
        (-(InfinitePlace.Completion.ringEquivRealOfIsReal hw x)) : ℂ) from
      funext (archimedeanAddChar_of_isReal hw)]
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      ((InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).continuous.neg))
  · rw [show (archimedeanAddChar w : w.Completion → ℂ) = fun z ↦ (Real.fourierChar
        (-2 * (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw z).re) : ℂ) from
      funext (archimedeanAddChar_of_isComplex hw)]
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.mul
      (Complex.continuous_re.comp
        (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous)))

/-- `archimedeanAddChar w` takes values on the unit circle. -/
@[simp]
theorem norm_archimedeanAddChar (w : InfinitePlace F) (x : w.Completion) :
    ‖archimedeanAddChar w x‖ = 1 := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [archimedeanAddChar_of_isReal hw]; exact Circle.norm_coe _
  · rw [archimedeanAddChar_of_isComplex hw]; exact Circle.norm_coe _

private lemma fourierChar_neg_half_ne_one : (Real.fourierChar (-(1 / 2 : ℝ)) : ℂ) ≠ 1 := by
  rw [Real.fourierChar_apply,
    show (↑(2 * π * -(1 / 2 : ℝ)) : ℂ) * Complex.I = -(↑π * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- `archimedeanAddChar w` is nontrivial at every infinite place `w`. -/
theorem exists_archimedeanAddChar_ne_one (w : InfinitePlace F) :
    ∃ x : w.Completion, archimedeanAddChar w x ≠ 1 := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · refine ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm (1 / 2 : ℝ), ?_⟩
    rw [archimedeanAddChar_of_isReal hw, RingEquiv.apply_symm_apply]
    exact fourierChar_neg_half_ne_one
  · refine ⟨(InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm ((1 / 4 : ℝ) : ℂ), ?_⟩
    rw [archimedeanAddChar_of_isComplex hw, RingEquiv.apply_symm_apply, Complex.ofReal_re,
      show (-2 : ℝ) * (1 / 4 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    exact fourierChar_neg_half_ne_one

/-! #### Local additive Tamagawa measure -/

/-- Local additive Tamagawa measure `ν_w` on `w.Completion`: Lebesgue measure `dx` transported
from `ℝ` at a real place, and `2 dx dy` transported from `ℂ` at a complex place. -/
def archimedeanAddTamagawa (w : InfinitePlace F) [MeasurableSpace w.Completion] :
    Measure w.Completion := by
  classical
  exact if hw : w.IsReal then
    (volume : Measure ℝ).map (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm
  else
    (2 : ℝ≥0∞) • ((volume : Measure ℂ).map
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw)).symm)

/-- Formula for `archimedeanAddTamagawa w` at a real place `w`. -/
theorem archimedeanAddTamagawa_of_isReal {w : InfinitePlace F} (hw : w.IsReal)
    [MeasurableSpace w.Completion] : archimedeanAddTamagawa w =
      (volume : Measure ℝ).map (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm := by
  classical simp [archimedeanAddTamagawa, hw]

/-- Formula for `archimedeanAddTamagawa w` at a complex place `w`. -/
theorem archimedeanAddTamagawa_of_isComplex {w : InfinitePlace F} (hw : w.IsComplex)
    [MeasurableSpace w.Completion] : archimedeanAddTamagawa w = (2 : ℝ≥0∞) •
      ((volume : Measure ℂ).map
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm) := by
  classical simp [archimedeanAddTamagawa, InfinitePlace.not_isReal_iff_isComplex.mpr hw]

/-- `archimedeanAddTamagawa w` is an additive Haar measure on `w.Completion`. -/
instance isAddHaarMeasure_archimedeanAddTamagawa (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    IsAddHaarMeasure (archimedeanAddTamagawa w) := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [archimedeanAddTamagawa_of_isReal hw]
    exact (InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toAddEquiv.isAddHaarMeasure_map
      volume (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous
  · rw [archimedeanAddTamagawa_of_isComplex hw]
    have : IsAddHaarMeasure ((volume : Measure ℂ).map
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm) :=
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw).symm.toAddEquiv.isAddHaarMeasure_map
        volume (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).continuous
    exact IsAddHaarMeasure.smul _ (by norm_num) (by simp)

private lemma ennreal_coe_smul_eq_nnreal {α : Type*} [MeasurableSpace α] (c : ℝ≥0)
    (μ : Measure α) : (c : ℝ≥0∞) • μ = c • μ := by
  ext s _; simp [Measure.nnreal_smul_coe_apply]

private lemma measure_pi_nnreal_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (c : ℝ≥0) (μ : Measure α) [SigmaFinite μ] :
    Measure.pi (fun _ : ι ↦ c • μ) =
      (c : ℝ≥0∞) ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ μ) := by
  refine Measure.pi_eq (μ := fun _ : ι ↦ c • μ)
    (μ' := (c : ℝ≥0∞) ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ μ)) fun s _ ↦ ?_
  rw [smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Measure.nnreal_smul_coe_apply c μ (s i)).symm

/-- `archimedeanAddTamagawa w` is `σ`-finite. -/
instance sigmaFinite_archimedeanAddTamagawa (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    SigmaFinite (archimedeanAddTamagawa w) := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · rw [archimedeanAddTamagawa_of_isReal hw]
    exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
      hw).symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  · rw [archimedeanAddTamagawa_of_isComplex hw,
      show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ennreal_coe_smul_eq_nnreal]
    have : SigmaFinite ((volume : Measure ℂ).map
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm) :=
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
    infer_instance

/-- The pushforward of the product of the local additive Tamagawa measures along
`InfiniteAdeleRing.homeomorphMixedSpace F` equals `2^{r₂} • volume` on `mixedSpace F`. -/
theorem map_homeomorphMixedSpace_pi_archimedeanAddTamagawa [NumberField F]
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    [DecidablePred (fun w : InfinitePlace F ↦ w.IsReal)]
    [DecidablePred (fun w : InfinitePlace F ↦ w.IsComplex)] :
    (Measure.pi (fun w : InfinitePlace F ↦ archimedeanAddTamagawa w)).map
        (fun x : (w : InfinitePlace F) → w.Completion ↦
          InfiniteAdeleRing.homeomorphMixedSpace F x) =
      (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F •
        (volume : Measure (mixedEmbedding.mixedSpace F)) := by
  classical
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun w : InfinitePlace F ↦ w.Completion)
    (fun w : InfinitePlace F ↦ w.IsReal)
  let fReal (w : {w : InfinitePlace F // w.IsReal}) : w.1.Completion → ℝ :=
    InfinitePlace.Completion.isometryEquivRealOfIsReal w.2
  let fCompl (w : {w : InfinitePlace F // ¬ w.IsReal}) : w.1.Completion → ℂ :=
    InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp w.2)
  let eComplIdx : {w : InfinitePlace F // ¬ w.IsReal} ≃ {w : InfinitePlace F // w.IsComplex} :=
    Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex
  let e2 : ((w : {w : InfinitePlace F // w.IsReal}) → w.1.Completion) →
      ((w : {w : InfinitePlace F // w.IsReal}) → ℝ) := fun x w ↦ fReal w (x w)
  let e3 : ((w : {w : InfinitePlace F // ¬ w.IsReal}) → w.1.Completion) →
      ((w : {w : InfinitePlace F // ¬ w.IsReal}) → ℂ) := fun x w ↦ fCompl w (x w)
  let e4 := MeasurableEquiv.piCongrLeft (fun _ : {w : InfinitePlace F // w.IsComplex} ↦ ℂ) eComplIdx
  have hcomp : (fun x : (w : InfinitePlace F) → w.Completion ↦
      InfiniteAdeleRing.homeomorphMixedSpace F x) = (Prod.map e2 (e4 ∘ e3)) ∘ e1 := by
    funext x
    rw [InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    ext w <;> rfl
  have hmpReal : ∀ w : {w : InfinitePlace F // w.IsReal},
      MeasurePreserving (fReal w) (archimedeanAddTamagawa w.1) (volume : Measure ℝ) := fun w ↦ by
    let iso := InfinitePlace.Completion.isometryEquivRealOfIsReal w.2
    refine ⟨iso.continuous.measurable, ?_⟩
    rw [archimedeanAddTamagawa_of_isReal w.2,
      Measure.map_map iso.continuous.measurable iso.symm.continuous.measurable,
      show (fReal w) ∘ (iso.symm : ℝ → w.1.Completion) = id from
        funext fun r ↦ iso.apply_symm_apply r,
      Measure.map_id]
  have hmpCompl : ∀ w : {w : InfinitePlace F // ¬ w.IsReal},
      MeasurePreserving (fCompl w) (archimedeanAddTamagawa w.1)
        ((2 : ℝ≥0) • (volume : Measure ℂ)) := fun w ↦ by
    have hw : w.1.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp w.2
    let iso := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    refine ⟨iso.continuous.measurable, ?_⟩
    rw [archimedeanAddTamagawa_of_isComplex hw,
      Measure.map_smul (2 : ℝ≥0∞) iso.continuous.measurable.aemeasurable,
      Measure.map_map iso.continuous.measurable iso.symm.continuous.measurable,
      show (fCompl w) ∘ (iso.symm : ℂ → w.1.Completion) = id from
        funext fun z ↦ iso.apply_symm_apply z,
      Measure.map_id, show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ennreal_coe_smul_eq_nnreal]
  have hmp1 := measurePreserving_piEquivPiSubtypeProd
    (μ := fun w : InfinitePlace F ↦ archimedeanAddTamagawa w) (fun w : InfinitePlace F ↦ w.IsReal)
  have hmpAll :=
    ((measurePreserving_pi _ _ hmpReal).prod
      ((measurePreserving_piCongrLeft (α := fun _ : {w : InfinitePlace F // w.IsComplex} ↦ ℂ)
        (fun _ ↦ (2 : ℝ≥0) • (volume : Measure ℂ)) eComplIdx).comp
        (measurePreserving_pi _ _ hmpCompl))).comp hmp1
  rw [hcomp, hmpAll.map_eq, measure_pi_nnreal_smul_const (2 : ℝ≥0) (volume : Measure ℂ),
    Measure.prod_smul_right]
  have hcard : Fintype.card {w : InfinitePlace F // w.IsComplex} =
      InfinitePlace.nrComplexPlaces F := by
    unfold InfinitePlace.nrComplexPlaces
    convert rfl
  rw [hcard, ENNReal.coe_ofNat]
  rfl

/-! #### Self-duality of `archimedeanAddTamagawa` -/

/-- Local Archimedean Fourier transform with respect to `archimedeanAddChar w` and
`archimedeanAddTamagawa w`. -/
def archimedeanFourierTransform (w : InfinitePlace F) [MeasurableSpace w.Completion]
    (f : w.Completion → ℂ) (y : w.Completion) : ℂ :=
  ∫ x, f x * archimedeanAddChar w (x * y) ∂(archimedeanAddTamagawa w)

/-- Definitional formula for `archimedeanFourierTransform`. -/
theorem archimedeanFourierTransform_def (w : InfinitePlace F) [MeasurableSpace w.Completion]
    (f : w.Completion → ℂ) (y : w.Completion) :
    archimedeanFourierTransform w f y =
      ∫ x, f x * archimedeanAddChar w (x * y) ∂(archimedeanAddTamagawa w) := by
  rw [archimedeanFourierTransform]

private lemma complex_fourier_self_dual_helper (g : ℂ → ℂ) (hg_cont : Continuous g)
    (hg_int : Integrable g (volume : Measure ℂ))
    (hG_int : Integrable (fun w : ℂ ↦ 2 * 𝓕 g ((2 : ℝ) • conj w)) (volume : Measure ℂ)) (z : ℂ) :
    ∫ w : ℂ, (2 * 𝓕 g ((2 : ℝ) • conj w)) * (Real.fourierChar (2 * (w * z).re) : ℂ)
      ∂((2 : ℝ≥0∞) • (volume : Measure ℂ)) = g z := by
  let T : ℂ ≃L[ℝ] ℂ :=
    Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero))
  have hT_apply (w : ℂ) : T w = (2 : ℝ) • conj w := rfl
  have hconj_abs_det : |LinearMap.det Complex.conjLIE.toLinearMap| = 1 := by
    have hsq : LinearMap.det Complex.conjLIE.toLinearMap ^ 2 = 1 := by
      rw [sq, ← LinearMap.det_comp]
      have hcomp : Complex.conjLIE.toLinearMap.comp Complex.conjLIE.toLinearMap = LinearMap.id := by
        ext w; simp
      rw [hcomp, LinearMap.det_id]
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have hT_det : |LinearMap.det (T : ℂ →ₗ[ℝ] ℂ)| = 4 := by
    have hcomp :
        (T : ℂ →ₗ[ℝ] ℂ) = ((2 : ℝ) • (1 : ℂ →ₗ[ℝ] ℂ)).comp Complex.conjLIE.toLinearMap := by
      ext w; simp [hT_apply]
    rw [hcomp, LinearMap.det_comp, LinearMap.det_smul, map_one, Complex.finrank_real_complex,
      abs_mul, hconj_abs_det, mul_one]
    norm_num
  have hmap_T :
      Measure.map T (volume : Measure ℂ) = ENNReal.ofReal (4 : ℝ)⁻¹ • (volume : Measure ℂ) := by
    have hdet_ne : LinearMap.det (T : ℂ →ₗ[ℝ] ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hT_det; norm_num at hT_det
    change Measure.map (T : ℂ →ₗ[ℝ] ℂ) (volume : Measure ℂ) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_ne, abs_inv, hT_det]
  have hT_emb : MeasurableEmbedding (T : ℂ → ℂ) :=
    T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hFg_int : Integrable (𝓕 g) (volume : Measure ℂ) := by
    have h1 : Integrable (fun w : ℂ ↦ 𝓕 g (T w)) (volume : Measure ℂ) := by
      simpa only [hT_apply, inv_mul_cancel_left₀ (two_ne_zero' ℂ)] using hG_int.const_mul (2 : ℂ)⁻¹
    have h2 : Integrable (𝓕 g) (Measure.map T (volume : Measure ℂ)) :=
      hT_emb.integrable_map_iff.mpr h1
    rw [hmap_T] at h2
    exact (integrable_smul_measure (by simp) (by simp)).mp h2
  have hinner (w : ℂ) : 2 * (w * z).re = ⟪T w, z⟫ := by
    rw [hT_apply, real_inner_smul_left, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul]
  have hsub :
      ∫ w : ℂ, (2 * 𝓕 g ((2 : ℝ) • conj w)) * (Real.fourierChar (2 * (w * z).re) : ℂ) =
        2 * ∫ w : ℂ, (Real.fourierChar ⟪T w, z⟫ • 𝓕 g (T w)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [← hT_apply w, hinner w, Circle.smul_def, smul_eq_mul]
    ring
  have hchg : ∫ w : ℂ, (Real.fourierChar ⟪T w, z⟫ • 𝓕 g (T w)) =
      (4 : ℝ)⁻¹ • ∫ u : ℂ, (Real.fourierChar ⟪u, z⟫ • 𝓕 g u) := by
    have hm := hT_emb.integral_map (μ := (volume : Measure ℂ))
      (fun u : ℂ ↦ Real.fourierChar ⟪u, z⟫ • 𝓕 g u)
    rw [hmap_T, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num)] at hm
    exact hm.symm
  rw [hsub, hchg, Complex.real_smul, ← Real.fourierInv_eq,
    hg_cont.fourierInv_fourier_eq hg_int hFg_int]
  push_cast
  ring

/-- **Self-duality of `archimedeanAddTamagawa w` (Fourier inversion):** for any continuous
integrable function `f : w.Completion → ℂ` whose local Fourier transform
`archimedeanFourierTransform w f` is also integrable, Fourier inversion holds at every `x`
with respect to `archimedeanAddTamagawa w` itself. -/
theorem archimedeanFourierTransform_inversion (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    {f : w.Completion → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f (archimedeanAddTamagawa w))
    (hFf_int : Integrable (archimedeanFourierTransform w f) (archimedeanAddTamagawa w))
    (x : w.Completion) :
    ∫ y, archimedeanFourierTransform w f y * archimedeanAddChar w (-(y * x))
      ∂(archimedeanAddTamagawa w) = f x := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let er := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have he_eq : (e : w.Completion → ℝ) = er := rfl
    have he_symm_eq : (e.symm : ℝ → w.Completion) = er.symm := rfl
    have he_emb : MeasurableEmbedding (e.symm : ℝ → w.Completion) :=
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    let g : ℝ → ℂ := f ∘ e.symm
    have hg_cont : Continuous g := hf_cont.comp e.symm.continuous
    have hg_int : Integrable g (volume : Measure ℝ) := by
      rw [archimedeanAddTamagawa_of_isReal hw] at hf_int
      exact he_emb.integrable_map_iff.mp hf_int
    have hF_eq (t : ℝ) : archimedeanFourierTransform w f (e.symm t) = 𝓕 g t := by
      rw [archimedeanFourierTransform, archimedeanAddTamagawa_of_isReal hw,
        he_emb.integral_map, Real.fourier_real_eq]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [g, Function.comp_apply]
      rw [archimedeanAddChar_of_isReal hw, he_symm_eq, map_mul, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply, Circle.smul_def, smul_eq_mul, mul_comm]
    have hFg_int : Integrable (𝓕 g) (volume : Measure ℝ) := by
      rw [archimedeanAddTamagawa_of_isReal hw] at hFf_int
      exact (he_emb.integrable_map_iff.mp hFf_int).congr (Eventually.of_forall hF_eq)
    rw [archimedeanAddTamagawa_of_isReal hw, he_emb.integral_map]
    have hinv_eq :
        ∫ t : ℝ, archimedeanFourierTransform w f (e.symm t) *
            archimedeanAddChar w (-(e.symm t * x)) = 𝓕⁻ (𝓕 g) (e x) := by
      rw [Real.fourierInv_eq]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [hF_eq t, archimedeanAddChar_of_isReal hw, map_neg er, neg_neg, map_mul er, he_symm_eq,
        RingEquiv.apply_symm_apply, Circle.smul_def, smul_eq_mul, mul_comm, RCLike.inner_apply,
        conj_trivial, mul_comm (e x) t, he_eq]
    rw [hinv_eq, hg_cont.fourierInv_fourier_eq hg_int hFg_int]
    simp [g]
  · let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    let ec := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    have he_eq : (e : w.Completion → ℂ) = ec := rfl
    have he_symm_eq : (e.symm : ℂ → w.Completion) = ec.symm := rfl
    have he_emb : MeasurableEmbedding (e.symm : ℂ → w.Completion) :=
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    let g : ℂ → ℂ := f ∘ e.symm
    have hg_cont : Continuous g := hf_cont.comp e.symm.continuous
    have hg_int : Integrable g (volume : Measure ℂ) := by
      rw [archimedeanAddTamagawa_of_isComplex hw] at hf_int
      exact he_emb.integrable_map_iff.mp ((integrable_smul_measure (by simp) (by simp)).mp hf_int)
    have hF_eq (u : ℂ) :
        archimedeanFourierTransform w f (e.symm u) = 2 * 𝓕 g ((2 : ℝ) • conj u) := by
      rw [archimedeanFourierTransform, archimedeanAddTamagawa_of_isComplex hw,
        integral_smul_measure, ENNReal.toReal_ofNat, Complex.real_smul,
        he_emb.integral_map, Real.fourier_eq]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only [g, Function.comp_apply]
      rw [archimedeanAddChar_of_isComplex hw, he_symm_eq, map_mul ec, RingEquiv.apply_symm_apply,
        RingEquiv.apply_symm_apply, Circle.smul_def, smul_eq_mul]
      have hre : -2 * (z * u).re = -⟪z, (2 : ℝ) • conj u⟫ := by
        rw [real_inner_smul_right, Complex.inner]
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        ring
      rw [hre, mul_comm]
    have hG_int : Integrable (fun u : ℂ ↦ 2 * 𝓕 g ((2 : ℝ) • conj u)) (volume : Measure ℂ) := by
      rw [archimedeanAddTamagawa_of_isComplex hw] at hFf_int
      have h1 := (integrable_smul_measure (by simp) (by simp)).mp hFf_int
      exact (he_emb.integrable_map_iff.mp h1).congr (Eventually.of_forall hF_eq)
    rw [archimedeanAddTamagawa_of_isComplex hw,
      ← Measure.map_smul (2 : ℝ≥0∞) e.symm.continuous.measurable.aemeasurable, he_emb.integral_map]
    have hcongr :
        (fun u : ℂ ↦ archimedeanFourierTransform w f (e.symm u) *
            archimedeanAddChar w (-(e.symm u * x))) =
          fun u : ℂ ↦ (2 * 𝓕 g ((2 : ℝ) • conj u)) * (Real.fourierChar (2 * (u * e x).re) : ℂ) := by
      funext u
      rw [hF_eq u, archimedeanAddChar_of_isComplex hw, map_neg ec, map_mul ec, he_symm_eq,
        RingEquiv.apply_symm_apply, Complex.neg_re, mul_neg, neg_mul, neg_neg, he_eq]
    rw [hcongr, complex_fourier_self_dual_helper g hg_cont hg_int hG_int (e x)]
    simp [g]

/-! #### Local multiplicative Tamagawa measure at Archimedean places -/

/-- Local multiplicative Tamagawa measure `μ_w` on `w.Completionˣ`, defined by
`dμ_w(x) = |x|_w⁻¹ dν_w(x)`. -/
def archimedeanMulTamagawa (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [MeasurableSpace w.Completionˣ] :
    Measure w.Completionˣ :=
  ((archimedeanAddTamagawa w).comap Units.val).withDensity
    fun x : w.Completionˣ ↦ ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹

/-- Definitional formula for `archimedeanMulTamagawa`. -/
theorem archimedeanMulTamagawa_def (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [MeasurableSpace w.Completionˣ] :
    archimedeanMulTamagawa w =
      ((archimedeanAddTamagawa w).comap Units.val).withDensity
        fun x : w.Completionˣ ↦
          ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹ := by
  rw [archimedeanMulTamagawa]

private lemma archimedeanAddTamagawa_image_mul (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    (a : w.Completionˣ) (s : Set w.Completion) :
    archimedeanAddTamagawa w ((a.1 * ·) '' s) =
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w a.1) *
        archimedeanAddTamagawa w s := by
  rcases InfinitePlace.isReal_or_isComplex w with hw | hw
  · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    let er := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have he_eq : (e : w.Completion → ℝ) = er := rfl
    have he_symm_eq : (e.symm : ℝ → w.Completion) = er.symm := rfl
    have he_emb : MeasurableEmbedding (e.symm : ℝ → w.Completion) :=
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [archimedeanAddTamagawa_of_isReal hw, he_emb.map_apply, he_emb.map_apply,
      InfinitePlace.completionNormalizedAbsValue_of_isReal w hw]
    have hpre : e.symm ⁻¹' ((a.1 * ·) '' s) = (er a.1) • (e.symm ⁻¹' s) := by
      ext r
      simp only [mem_preimage, mem_image, mem_smul_set, smul_eq_mul]
      refine ⟨fun ⟨y, hy, hyr⟩ ↦ ⟨er y, by simpa [he_symm_eq] using hy, ?_⟩,
        fun ⟨t, ht, htr⟩ ↦ ⟨e.symm t, ht, ?_⟩⟩
      · have h1 := congrArg er hyr
        rwa [map_mul, he_symm_eq, RingEquiv.apply_symm_apply] at h1
      · apply er.injective
        rw [map_mul, he_symm_eq, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, htr]
    rw [hpre, Measure.addHaar_smul, Module.finrank_self, pow_one]
    congr 2
    rw [← Real.norm_eq_abs, ← he_eq]
    exact e.isometry.norm_map_of_map_zero (map_zero er) a.1
  · let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw
    let ec := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
    have he_eq : (e : w.Completion → ℂ) = ec := rfl
    have he_symm_eq : (e.symm : ℂ → w.Completion) = ec.symm := rfl
    have he_emb : MeasurableEmbedding (e.symm : ℂ → w.Completion) :=
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [archimedeanAddTamagawa_of_isComplex hw, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      he_emb.map_apply, he_emb.map_apply,
      InfinitePlace.completionNormalizedAbsValue_of_isComplex w hw, mul_left_comm]
    congr 1
    let c : ℂ := ec a.1
    let L : ℂ →ₗ[ℝ] ℂ := (LinearMap.mul ℂ ℂ c).restrictScalars ℝ
    have hpre : e.symm ⁻¹' ((a.1 * ·) '' s) = L '' (e.symm ⁻¹' s) := by
      ext z
      simp only [mem_preimage, mem_image, L, LinearMap.coe_restrictScalars, LinearMap.mul_apply']
      refine ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨ec y, by simpa [he_symm_eq] using hy, ?_⟩,
        fun ⟨t, ht, htz⟩ ↦ ⟨e.symm t, ht, ?_⟩⟩
      · have h1 := congrArg ec hyz
        rwa [map_mul, he_symm_eq, RingEquiv.apply_symm_apply] at h1
      · apply ec.injective
        rw [map_mul, he_symm_eq, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, htz]
    have hdet : LinearMap.det L = ‖c‖ ^ 2 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
        L, LinearMap.coe_restrictScalars, LinearMap.mul_apply', Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_sub, add_zero, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hpre, Measure.addHaar_image_linearMap, hdet, abs_of_nonneg (sq_nonneg _)]
    congr 2
    have hn : ‖c‖ = ‖a.1‖ := by
      dsimp only [c]; rw [← he_eq]; exact e.isometry.norm_map_of_map_zero (map_zero ec) a.1
    rw [hn]

/-- `archimedeanMulTamagawa w` is a multiplicative Haar measure on `w.Completionˣ`. -/
instance isHaarMeasure_archimedeanMulTamagawa (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    IsHaarMeasure (archimedeanMulTamagawa w) := by
  have hemb : MeasurableEmbedding (Units.val : w.Completionˣ → w.Completion) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).measurableEmbedding
  have ht2 : T2Space w.Completionˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := w.Completion)).isEmbedding.t2Space
  have hval_pos (x : w.Completionˣ) :
      0 < InfinitePlace.completionNormalizedAbsValue w x := by
    rw [InfinitePlace.completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr x.ne_zero) _
  have hdens_cont : Continuous (fun x : w.Completionˣ ↦
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹) :=
    ENNReal.continuous_ofReal.comp
      (((InfinitePlace.continuous_completionNormalizedAbsValue w).comp Units.continuous_val).inv₀
        fun x ↦ (hval_pos x).ne')
  have hdens_meas : Measurable (fun x : w.Completionˣ ↦
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹) :=
    hdens_cont.measurable
  have hmul : IsMulLeftInvariant (archimedeanMulTamagawa w) :=
    ⟨fun a ↦ by
      refine Measure.ext fun s hs ↦ ?_
      rw [Measure.map_apply (measurable_const_mul a) hs, archimedeanMulTamagawa,
        withDensity_apply _ (hs.preimage (measurable_const_mul a)), withDensity_apply _ hs]
      have hcomap_map :
          ((archimedeanAddTamagawa w).comap Units.val).map (a * ·) =
            ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w a.1)⁻¹ •
              ((archimedeanAddTamagawa w).comap Units.val) := by
        refine Measure.ext fun t ht ↦ ?_
        rw [Measure.map_apply (measurable_const_mul a) ht, smul_apply, smul_eq_mul,
          hemb.comap_apply, hemb.comap_apply]
        have himg :
            Units.val '' ((a * ·) ⁻¹' t) = ((a⁻¹.1 : w.Completion) * ·) '' (Units.val '' t) := by
          ext x
          simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨(a * u : w.Completionˣ).1, ⟨a * u, hu, rfl⟩, by
              simp [← hux, Units.val_mul]⟩,
            fun ⟨_, ⟨u, hu, rfl⟩, hux⟩ ↦ ⟨a⁻¹ * u, by simpa using hu, by
              simp [← hux, Units.val_mul]⟩⟩
        rw [himg, archimedeanAddTamagawa_image_mul w a⁻¹]
        congr 2
        exact eq_inv_of_mul_eq_one_left (by
          rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
      have hlint := lintegral_map (μ := (archimedeanAddTamagawa w).comap Units.val)
        (g := (a * ·))
        (f := s.indicator fun x : w.Completionˣ ↦
          ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹)
        (hdens_meas.indicator hs) (measurable_const_mul a)
      rw [hcomap_map, lintegral_smul_measure, lintegral_indicator hs, smul_eq_mul] at hlint
      have hleft :
          ∫⁻ x in (a * ·) ⁻¹' s,
              ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹
              ∂(archimedeanAddTamagawa w).comap Units.val =
            ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w a.1) *
              ∫⁻ x, (s.indicator fun y : w.Completionˣ ↦
                ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w y)⁻¹) (a * x)
                ∂(archimedeanAddTamagawa w).comap Units.val := by
        rw [← lintegral_const_mul _ (show Measurable (fun x : w.Completionˣ ↦
            s.indicator (fun y : w.Completionˣ ↦
              ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w y)⁻¹) (a * x)) from
            (hdens_meas.indicator hs).comp (measurable_const_mul a)),
          ← lintegral_indicator (hs.preimage (measurable_const_mul a))]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : a * x ∈ s
        · simp only [mem_preimage, hx, indicator_of_mem]
          rw [← ENNReal.ofReal_mul (hval_pos a).le, Units.val_mul, map_mul, mul_inv,
            mul_inv_cancel_left₀ (hval_pos a).ne']
        · simp [mem_preimage, hx]
      rw [hleft, ← hlint, ← mul_assoc, ← ENNReal.ofReal_mul (hval_pos a).le,
        mul_inv_cancel₀ (hval_pos a).ne', ENNReal.ofReal_one, one_mul]⟩
  have hcomp : IsFiniteMeasureOnCompacts (archimedeanMulTamagawa w) :=
    ⟨fun K hK ↦ by
      rw [archimedeanMulTamagawa, withDensity_apply _ hK.isClosed.measurableSet]
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp
      · obtain ⟨x₀, -, hx₀_max⟩ := hK.exists_isMaxOn hKne
          (((InfinitePlace.continuous_completionNormalizedAbsValue w).comp
            Units.continuous_val).inv₀ fun x ↦ (hval_pos x).ne').continuousOn
        set M : ℝ≥0∞ := ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x₀)⁻¹
        have hle :
            ∫⁻ x in K, ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w x)⁻¹
                ∂(archimedeanAddTamagawa w).comap Units.val ≤
              M * ((archimedeanAddTamagawa w).comap Units.val) K :=
          (setLIntegral_mono' hK.isClosed.measurableSet fun x hx ↦
            ENNReal.ofReal_le_ofReal (hx₀_max hx)).trans_eq (setLIntegral_const _ _)
        refine lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
        rw [hemb.comap_apply]
        exact (hK.image Units.continuous_val).measure_lt_top⟩
  have hopen : IsOpenPosMeasure (archimedeanMulTamagawa w) :=
    ⟨fun U hU hne h0 ↦ by
      rw [archimedeanMulTamagawa, withDensity_apply _ hU.measurableSet] at h0
      have hae := (setLIntegral_eq_zero_iff hU.measurableSet hdens_meas).mp h0
      have hae' : ∀ᵐ x ∂((archimedeanAddTamagawa w).comap Units.val), x ∉ U := by
        filter_upwards [hae] with x hx hxU
        exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (hval_pos x))).ne' (hx hxU)
      have hU0 : ((archimedeanAddTamagawa w).comap Units.val) U = 0 := by simpa [ae_iff] using hae'
      rw [hemb.comap_apply] at hU0
      exact ((IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap U hU).measure_pos
        (archimedeanAddTamagawa w) (hne.image Units.val)).ne' hU0⟩
  exact {}

/-- `archimedeanMulTamagawa w` is `σ`-finite. -/
instance sigmaFinite_archimedeanMulTamagawa (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    [MeasurableSpace w.Completionˣ] [BorelSpace w.Completionˣ] :
    SigmaFinite (archimedeanMulTamagawa w) := by
  have : SigmaCompactSpace w.Completion := by
    rcases InfinitePlace.isReal_or_isComplex w with hw | hw
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
        hw).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        hw).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace w.Completionᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace w.Completionˣ :=
    (Units.isClosedEmbedding_embedProduct (α := w.Completion)).sigmaCompactSpace
  exact IsHaarMeasure.sigmaFinite _

end Archimedean

end AdelicAnalysis
