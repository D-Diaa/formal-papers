module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Discriminant
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Complex

/-!
# Local Additive Tamagawa Measures on a Number Field

This module defines and characterizes the canonical local additive Tamagawa measures at all
Archimedean and non-Archimedean places of a number field $F$, together with the product measure
on the infinite adele ring $F_\infty$ and the local-to-global discriminant product formula.

At a real infinite place $w$, `localInfiniteTamagawaMeasure w` is the pullback of Lebesgue
measure on $\mathbb{R}$; at a complex infinite place $w$, it is twice the pullback of Lebesgue
measure on $\mathbb{C}$ (independent of the continuous isomorphism $F_w \simeq \mathbb{C}$).
At a finite place $v$, `localFiniteTamagawaMeasure v` scales `TauCeti.localAddHaar` by
$(\mathrm{N}(\mathfrak{D}_{F/\mathbb{Q}})_v)^{-1/2}$, where `localDifferentNorm v` is the local
contribution $N(v)^{v(\mathfrak{D}_{F/\mathbb{Q}})}$ of the different ideal.

## Main declarations

* Archimedean local measures: `localInfiniteTamagawaMeasure`,
  `isAddHaarMeasure_localInfiniteTamagawaMeasure`, `localInfiniteTamagawaMeasure_of_isReal`,
  `localInfiniteTamagawaMeasure_eq_comap_ringEquiv_real`,
  `localInfiniteTamagawaMeasure_of_isComplex`,
  `localInfiniteTamagawaMeasure_eq_comap_ringEquiv_complex`, `localInfiniteTamagawaMeasure_smul`.
* Infinite adele ring measure and covolume: `infiniteTamagawaMeasure`,
  `infiniteTamagawaMeasure_def`, `infiniteTamagawaMeasure_pi`,
  `isAddHaarMeasure_infiniteTamagawaMeasure`, `infiniteTamagawaMeasure_map_homeomorphMixedSpace`,
  `infiniteFundamentalDomain`, `infiniteFundamentalDomain_def`, `mem_infiniteFundamentalDomain_iff`,
  `measurableSet_infiniteFundamentalDomain`, `infiniteTamagawaMeasure_infiniteFundamentalDomain`.
* Local different norms and discriminant product: `localDifferentNorm`,
  `localDifferentNorm_def`, `multiplicity_differentIdeal_rat_eq_int`,
  `localDifferentNorm_eq_localField`, `localDifferentNorm_eq_residueChar_pow_discriminantExponent`,
  `localDifferentNorm_pos`, `localDifferentNorm_eq_one_iff`,
  `eventually_localDifferentNorm_eq_one`, `finprod_localDifferentNorm_eq_natAbs_discr`.
* Non-Archimedean local measures: `localFiniteTamagawaMeasure`,
  `localFiniteTamagawaMeasure_def`, `isAddHaarMeasure_localFiniteTamagawaMeasure`,
  `localFiniteTamagawaMeasure_adicCompletionIntegers`,
  `localFiniteTamagawaMeasure_adicCompletionIntegers_eq_rpow`,
  `eq_localFiniteTamagawaMeasure_of_measure_integers`,
  `eventually_localFiniteTamagawaMeasure_integers_eq_one`,
  `finprod_localFiniteTamagawaMeasure_integers`, `normalizedAbsoluteValue_adicCompletion_eq_norm`,
  `localFiniteTamagawaMeasure_smul`.
* Unified placewise local measure: `localTamagawaMeasure`, `localTamagawaMeasure_inl`,
  `localTamagawaMeasure_inr`, `isAddHaarMeasure_localTamagawaMeasure`.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory MeasureTheory.Measure NumberField Set TauCeti
  TauCeti.GlobalNumberFields Topology
open scoped ENNReal NNRat NNReal NumberField Pointwise ValuativeRel

namespace NumberField.AdelicTamagawa

/-! ### Archimedean Local Additive Tamagawa Measures -/

section ArchimedeanLocal

variable {F : Type*} [Field F]

private lemma secondCountableTopology_infiniteCompletion (w : InfinitePlace F) :
    SecondCountableTopology w.Completion :=
  (InfinitePlace.Completion.isometry_extensionEmbedding w).isClosedEmbedding
    |>.secondCountableTopology

private lemma isReal_of_ringEquiv_real {w : InfinitePlace F} (e : w.Completion ≃+* ℝ) :
    w.IsReal := by
  by_contra hnr
  have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hnr
  let e₀ := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
  let i : w.Completion := e₀.symm Complex.I
  have hi2 : i * i = -1 := by
    apply e₀.injective
    rw [map_mul, e₀.apply_symm_apply, map_neg, map_one, Complex.I_mul_I]
  have hneg : (e i) ^ 2 = -1 := by rw [sq, ← map_mul, hi2, map_neg, map_one]
  linarith [sq_nonneg (e i)]

private lemma isComplex_of_ringEquiv_complex {w : InfinitePlace F} (e : w.Completion ≃+* ℂ) :
    w.IsComplex := by
  rw [← InfinitePlace.not_isReal_iff_isComplex]
  intro hr
  let i : w.Completion := e.symm Complex.I
  have hi2 : i * i = -1 := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply, map_neg, map_one, Complex.I_mul_I]
  have hneg : (InfinitePlace.Completion.ringEquivRealOfIsReal hr i) ^ 2 = -1 := by
    rw [sq, ← map_mul, hi2, map_neg, map_one]
  linarith [sq_nonneg (InfinitePlace.Completion.ringEquivRealOfIsReal hr i)]

private lemma volume_comap_conj :
    (volume : Measure ℂ).comap (starRingEnd ℂ) = (volume : Measure ℂ) := by
  let e : ℂ ≃ᵐ ℂ := Complex.conjLIE.toHomeomorph.toMeasurableEquiv
  have he : (e : ℂ → ℂ) = starRingEnd ℂ := rfl
  have hsymm : (e.symm : ℂ → ℂ) = Complex.conjLIE := rfl
  rw [← he, ← MeasurableEquiv.map_symm, hsymm]
  exact Complex.conjLIE.measurePreserving.map_eq

/-- The canonical local additive Tamagawa measure on the completion $F_w$ at an infinite place $w$:
Lebesgue measure pulled back along $F_w \simeq \mathbb{R}$ when $w$ is real, and twice Lebesgue
measure pulled back along $F_w \simeq \mathbb{C}$ when $w$ is complex. -/
noncomputable def localInfiniteTamagawaMeasure (w : InfinitePlace F)
    [MeasurableSpace w.Completion] : Measure w.Completion :=
  let _ := Classical.dec w.IsReal
  if hw : w.IsReal then
    (volume : Measure ℝ).comap (InfinitePlace.Completion.isometryEquivRealOfIsReal hw)
  else
    (2 : ℝ≥0∞) • (volume : Measure ℂ).comap
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
        (InfinitePlace.not_isReal_iff_isComplex.mp hw))

/-- At a real infinite place $w$, `localInfiniteTamagawaMeasure w` is the pullback of Lebesgue
measure on $\mathbb{R}$ along the canonical real isometry. -/
theorem localInfiniteTamagawaMeasure_of_isReal {w : InfinitePlace F} (hw : w.IsReal)
    [MeasurableSpace w.Completion] :
    localInfiniteTamagawaMeasure w =
      (volume : Measure ℝ).comap (InfinitePlace.Completion.isometryEquivRealOfIsReal hw) := by
  simp [localInfiniteTamagawaMeasure, hw]

/-- At a complex infinite place $w$, `localInfiniteTamagawaMeasure w` is twice the pullback of
Lebesgue measure on $\mathbb{C}$ along the canonical complex isometry. -/
theorem localInfiniteTamagawaMeasure_of_isComplex {w : InfinitePlace F} (hw : w.IsComplex)
    [MeasurableSpace w.Completion] :
    localInfiniteTamagawaMeasure w =
      (2 : ℝ≥0∞) • (volume : Measure ℂ).comap
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw) := by
  have hnr : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr hw
  simp [localInfiniteTamagawaMeasure, hnr]

/-- `localInfiniteTamagawaMeasure w` is an additive Haar measure on $F_w$. -/
@[instance] theorem isAddHaarMeasure_localInfiniteTamagawaMeasure (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    (localInfiniteTamagawaMeasure w).IsAddHaarMeasure := by
  have _ : SecondCountableTopology w.Completion := secondCountableTopology_infiniteCompletion w
  by_cases hw : w.IsReal
  · rw [localInfiniteTamagawaMeasure_of_isReal hw]
    exact Measure.IsAddHaarMeasure.comap (mH := inferInstance) (volume : Measure ℝ)
      (f := (InfinitePlace.Completion.ringEquivRealOfIsReal hw).toAddMonoidHom)
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).toHomeomorph.isOpenEmbedding
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [localInfiniteTamagawaMeasure_of_isComplex hwc]
    have _ : ((volume : Measure ℂ).comap
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc)).IsAddHaarMeasure :=
      Measure.IsAddHaarMeasure.comap (mH := inferInstance) (volume : Measure ℂ)
        (f := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).toAddMonoidHom)
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).toHomeomorph.isOpenEmbedding
    exact Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num)

private lemma sigmaFinite_localInfiniteTamagawaMeasure (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    SigmaFinite (localInfiniteTamagawaMeasure w) := by
  have _ : SecondCountableTopology w.Completion := secondCountableTopology_infiniteCompletion w
  infer_instance

/-- For any ring isomorphism $e : F_w \simeq \mathbb{R}$, `localInfiniteTamagawaMeasure w` is the
pullback of Lebesgue measure on $\mathbb{R}$ along $e$. -/
theorem localInfiniteTamagawaMeasure_eq_comap_ringEquiv_real {w : InfinitePlace F}
    (e : w.Completion ≃+* ℝ) [MeasurableSpace w.Completion] :
    localInfiniteTamagawaMeasure w = (volume : Measure ℝ).comap e := by
  have hw : w.IsReal := isReal_of_ringEquiv_real e
  rw [localInfiniteTamagawaMeasure_of_isReal hw]
  have heq : (InfinitePlace.Completion.isometryEquivRealOfIsReal hw : w.Completion → ℝ) = e := by
    funext x
    let e₀ := InfinitePlace.Completion.ringEquivRealOfIsReal hw
    have h : e (e₀.symm (e₀ x)) = e₀ x :=
      Real.ringHom_apply (e.toRingHom.comp e₀.symm.toRingHom) (e₀ x)
    rw [e₀.symm_apply_apply] at h; exact h.symm
  rw [heq]

/-- For any continuous ring isomorphism $e : F_w \simeq \mathbb{C}$,
`localInfiniteTamagawaMeasure w` is twice the pullback of Lebesgue measure on $\mathbb{C}$ along
$e$, independently of which of the two conjugate identifications is chosen. -/
theorem localInfiniteTamagawaMeasure_eq_comap_ringEquiv_complex {w : InfinitePlace F}
    (e : w.Completion ≃+* ℂ) (he : Continuous e)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    localInfiniteTamagawaMeasure w = (2 : ℝ≥0∞) • (volume : Measure ℂ).comap e := by
  have hwc : w.IsComplex := isComplex_of_ringEquiv_complex e
  rw [localInfiniteTamagawaMeasure_of_isComplex hwc]; congr 1
  let e₀ := InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc
  let i₀ := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc
  have hφ : Continuous (e.toRingHom.comp e₀.symm.toRingHom) := he.comp i₀.symm.continuous
  rcases Complex.ringHom_eq_id_or_conj_of_continuous hφ with hid | hconj
  · have heq : (i₀ : w.Completion → ℂ) = e := by
      funext x
      have hx : e (e₀.symm (e₀ x)) = e₀ x := DFunLike.congr_fun hid (e₀ x)
      rw [e₀.symm_apply_apply] at hx; exact hx.symm
    rw [heq]
  · have heq : (e : w.Completion → ℂ) = (starRingEnd ℂ) ∘ (i₀ : w.Completion → ℂ) := by
      funext x
      have hx : e (e₀.symm (e₀ x)) = (starRingEnd ℂ) (e₀ x) := DFunLike.congr_fun hconj (e₀ x)
      rw [e₀.symm_apply_apply] at hx; exact hx
    have hmeas_i₀ : ∀ s : Set w.Completion, MeasurableSet s → MeasurableSet (i₀ '' s) :=
      fun _ hs ↦ i₀.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs
    have hmeas_conj : ∀ s : Set ℂ, MeasurableSet s → MeasurableSet ((starRingEnd ℂ) '' s) :=
      fun _ hs ↦
        Complex.conjLIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
          hs
    rw [heq, ← Measure.comap_comap hmeas_i₀ (starRingEnd ℂ).injective hmeas_conj, volume_comap_conj]

/-- Modular scaling law at an infinite place: multiplication by $a \in F_w$ scales
`localInfiniteTamagawaMeasure w` by the normalized absolute value
`InfinitePlace.completionNormalizedAbsValue w a`. -/
theorem localInfiniteTamagawaMeasure_smul (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion]
    (a : w.Completion) (E : Set w.Completion) :
    localInfiniteTamagawaMeasure w (a • E) =
      ENNReal.ofReal (InfinitePlace.completionNormalizedAbsValue w a) *
        localInfiniteTamagawaMeasure w E := by
  by_cases hw : w.IsReal
  · rw [localInfiniteTamagawaMeasure_of_isReal hw]
    let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have himg : e '' (a • E) = e a • (e '' E) :=
      Set.image_smul_distrib (InfinitePlace.Completion.ringEquivRealOfIsReal hw) a E
    rw [hemb.comap_apply, hemb.comap_apply, himg, Measure.addHaar_smul, Module.finrank_self,
      pow_one, InfinitePlace.completionNormalizedAbsValue_of_isReal w hw,
      ← e.isometry.norm_map_of_map_zero
        (map_zero (InfinitePlace.Completion.ringEquivRealOfIsReal hw)), Real.norm_eq_abs]
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [localInfiniteTamagawaMeasure_of_isComplex hwc, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul]
    let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc
    have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have himg : e '' (a • E) = (Algebra.lmul ℝ ℂ (e a)) '' (e '' E) :=
      Set.image_smul_distrib (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc) a E
    rw [hemb.comap_apply, hemb.comap_apply, himg,
      Measure.addHaar_image_linearMap (volume : Measure ℂ) (Algebra.lmul ℝ ℂ (e a)),
      ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq,
      abs_of_nonneg (sq_nonneg _),
      e.isometry.norm_map_of_map_zero
        (map_zero (InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc)),
      ← InfinitePlace.completionNormalizedAbsValue_of_isComplex w hwc, mul_left_comm]

end ArchimedeanLocal

/-! ### Infinite Adele Ring Tamagawa Measure and Covolume -/

section InfiniteAdeleRing

variable (F : Type*) [Field F]

/-- The product measurable space on the infinite adele ring $F_\infty$. -/
scoped instance instMeasurableSpaceInfiniteAdeleRing
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion] :
    MeasurableSpace (InfiniteAdeleRing F) := MeasurableSpace.pi

variable [NumberField F]

/-- The canonical `Fintype` instance on the real infinite places of a number field. -/
noncomputable scoped instance instFintypeRealInfinitePlace :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _

/-- The canonical `Fintype` instance on the complex infinite places of a number field. -/
noncomputable scoped instance instFintypeComplexInfinitePlace :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) _

/-- The product Tamagawa measure on $F_\infty = \prod_{w \mid \infty} F_w$. -/
noncomputable def infiniteTamagawaMeasure
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion] : Measure (InfiniteAdeleRing F) :=
  Measure.pi fun w : InfinitePlace F ↦ localInfiniteTamagawaMeasure w

/-- Definitional formula for `infiniteTamagawaMeasure F` as the product of
`localInfiniteTamagawaMeasure w` over all infinite places. -/
theorem infiniteTamagawaMeasure_def
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion] :
    infiniteTamagawaMeasure F =
      Measure.pi fun w : InfinitePlace F ↦ localInfiniteTamagawaMeasure w := rfl

/-- `infiniteTamagawaMeasure F` is an additive Haar measure on $F_\infty$. -/
@[instance] theorem isAddHaarMeasure_infiniteTamagawaMeasure
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion] :
    (infiniteTamagawaMeasure F).IsAddHaarMeasure := by
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  exact Measure.pi.isAddHaarMeasure (fun w : InfinitePlace F ↦ localInfiniteTamagawaMeasure w)

/-- Product-box evaluation formula for `infiniteTamagawaMeasure F`. -/
theorem infiniteTamagawaMeasure_pi
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion]
    (s : ∀ w : InfinitePlace F, Set w.Completion) :
    infiniteTamagawaMeasure F (Set.univ.pi s) =
      ∏ w : InfinitePlace F, localInfiniteTamagawaMeasure w (s w) := by
  have _ (w : InfinitePlace F) : SigmaFinite (localInfiniteTamagawaMeasure w) :=
    sigmaFinite_localInfiniteTamagawaMeasure w
  rw [infiniteTamagawaMeasure, Measure.pi_pi]

private lemma measurePreserving_comap_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ : Measure β) : MeasurePreserving e (μ.comap e) μ :=
  ⟨e.measurable, by rw [← MeasurableEquiv.map_symm, Measure.map_map e.measurable e.symm.measurable]
                    simp⟩

/-- Pushing `infiniteTamagawaMeasure F` forward along `InfiniteAdeleRing.homeomorphMixedSpace F`
yields $2^{r_2}$ times Lebesgue measure on Minkowski mixed space. -/
theorem infiniteTamagawaMeasure_map_homeomorphMixedSpace
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion] :
    (infiniteTamagawaMeasure F).map (InfiniteAdeleRing.homeomorphMixedSpace F) =
      (2 ^ InfinitePlace.nrComplexPlaces F : ℝ≥0∞) •
        (volume : Measure (mixedEmbedding.mixedSpace F)) := by
  classical
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have _ (w : InfinitePlace F) : SigmaFinite (localInfiniteTamagawaMeasure w) :=
    sigmaFinite_localInfiniteTamagawaMeasure w
  have _ : ((2 : ℝ≥0∞) • (volume : Measure ℂ)).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (by norm_num) (by norm_num)
  have _ : SigmaFinite ((2 : ℝ≥0∞) • (volume : Measure ℂ)) := inferInstance
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd
    (fun w : InfinitePlace F ↦ w.Completion) (fun w ↦ w.IsReal)
  let fR : ((w : {w : InfinitePlace F // w.IsReal}) → w.1.Completion) →
      ({w : InfinitePlace F // w.IsReal} → ℝ) :=
    fun a w ↦ InfinitePlace.Completion.isometryEquivRealOfIsReal w.2 (a w)
  let fC₁ : ((w : {w : InfinitePlace F // ¬ w.IsReal}) → w.1.Completion) →
      ({w : InfinitePlace F // ¬ w.IsReal} → ℂ) :=
    fun a w ↦ InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp w.2) (a w)
  let eC₂ := MeasurableEquiv.piCongrLeft (fun _ : {w : InfinitePlace F // w.IsComplex} ↦ ℂ)
    (Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex)
  have hfun : (InfiniteAdeleRing.homeomorphMixedSpace F :
      InfiniteAdeleRing F → mixedEmbedding.mixedSpace F) = Prod.map fR (eC₂ ∘ fC₁) ∘ e₁ := by
    funext x
    rw [InfiniteAdeleRing.homeomorphMixedSpace_apply, InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
    rfl
  rw [hfun]
  have hmp₁ := measurePreserving_piEquivPiSubtypeProd
    (fun w : InfinitePlace F ↦ localInfiniteTamagawaMeasure w) (fun w ↦ w.IsReal)
  have hmpR : MeasurePreserving fR
      (Measure.pi fun w : {w : InfinitePlace F // w.IsReal} ↦ localInfiniteTamagawaMeasure w.1)
      (volume : Measure ({w : InfinitePlace F // w.IsReal} → ℝ)) := by
    refine measurePreserving_pi (fun w : {w : InfinitePlace F // w.IsReal} ↦
      localInfiniteTamagawaMeasure w.1) (fun _ ↦ (volume : Measure ℝ)) fun w ↦ ?_
    rw [localInfiniteTamagawaMeasure_of_isReal w.2]
    exact measurePreserving_comap_equiv
      (InfinitePlace.Completion.isometryEquivRealOfIsReal w.2).toHomeomorph.toMeasurableEquiv volume
  have hmpC₁ : MeasurePreserving fC₁
      (Measure.pi fun w : {w : InfinitePlace F // ¬ w.IsReal} ↦ localInfiniteTamagawaMeasure w.1)
      (Measure.pi fun _ : {w : InfinitePlace F // ¬ w.IsReal} ↦
        (2 : ℝ≥0∞) • (volume : Measure ℂ)) := by
    refine measurePreserving_pi (fun w : {w : InfinitePlace F // ¬ w.IsReal} ↦
      localInfiniteTamagawaMeasure w.1) (fun _ ↦ (2 : ℝ≥0∞) • (volume : Measure ℂ)) fun w ↦ ?_
    have hwc := InfinitePlace.not_isReal_iff_isComplex.mp w.2
    rw [localInfiniteTamagawaMeasure_of_isComplex hwc, ← Measure.comap_smul]
    exact measurePreserving_comap_equiv
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hwc).toHomeomorph.toMeasurableEquiv
      ((2 : ℝ≥0∞) • volume)
  have hmpC₂ := measurePreserving_piCongrLeft (fun _ : {w : InfinitePlace F // w.IsComplex} ↦
    (2 : ℝ≥0∞) • (volume : Measure ℂ))
    (Equiv.subtypeEquivRight fun _ ↦ InfinitePlace.not_isReal_iff_isComplex)
  have hpiC : Measure.pi (fun _ : {w : InfinitePlace F // w.IsComplex} ↦
      (2 : ℝ≥0∞) • (volume : Measure ℂ)) =
      (2 ^ InfinitePlace.nrComplexPlaces F : ℝ≥0∞) •
        (volume : Measure ({w : InfinitePlace F // w.IsComplex} → ℂ)) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, smul_eq_mul, volume_pi_pi, InfinitePlace.nrComplexPlaces,
      ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    rfl
  have hmp := ((hmpR.prod (hpiC ▸ hmpC₂.comp hmpC₁)).comp hmp₁).map_eq
  rw [Measure.prod_smul_right] at hmp
  exact hmp

/-- The fundamental domain in $F_\infty$ for the ring of integers $\mathcal{O}_F$, obtained as the
preimage of `ZSpan.fundamentalDomain (NumberField.mixedEmbedding.latticeBasis F)` under
`InfiniteAdeleRing.homeomorphMixedSpace F`. -/
noncomputable def infiniteFundamentalDomain : Set (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F) ⁻¹'
    (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F))

/-- Definitional formula for `infiniteFundamentalDomain F`. -/
theorem infiniteFundamentalDomain_def :
    infiniteFundamentalDomain F =
      (InfiniteAdeleRing.homeomorphMixedSpace F) ⁻¹'
        (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)) := rfl

@[simp, grind =]
theorem mem_infiniteFundamentalDomain_iff (z : InfiniteAdeleRing F) :
    z ∈ infiniteFundamentalDomain F ↔
      InfiniteAdeleRing.homeomorphMixedSpace F z ∈
        ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F) := Iff.rfl

/-- The fundamental domain `infiniteFundamentalDomain F` is measurable in $F_\infty$. -/
theorem measurableSet_infiniteFundamentalDomain
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion] :
    MeasurableSet (infiniteFundamentalDomain F) := by
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have _ : BorelSpace (InfiniteAdeleRing F) := Pi.borelSpace
  exact (ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis F)).preimage
    (InfiniteAdeleRing.homeomorphMixedSpace F).continuous.measurable

/-- The covolume of `infiniteFundamentalDomain F` under `infiniteTamagawaMeasure F` equals
$\sqrt{\lvert D_F \rvert}$. -/
theorem infiniteTamagawaMeasure_infiniteFundamentalDomain
    [∀ w : InfinitePlace F, MeasurableSpace w.Completion]
    [∀ w : InfinitePlace F, BorelSpace w.Completion] :
    infiniteTamagawaMeasure F (infiniteFundamentalDomain F) =
      ENNReal.ofReal (Real.sqrt |(NumberField.discr F : ℝ)|) := by
  have _ (w : InfinitePlace F) : SecondCountableTopology w.Completion :=
    secondCountableTopology_infiniteCompletion w
  have _ : BorelSpace (InfiniteAdeleRing F) := Pi.borelSpace
  have hmeas := ZSpan.fundamentalDomain_measurableSet (mixedEmbedding.latticeBasis F)
  have hmap := congrArg (fun μ ↦ μ (ZSpan.fundamentalDomain (mixedEmbedding.latticeBasis F)))
    (infiniteTamagawaMeasure_map_homeomorphMixedSpace F)
  rw [Measure.map_apply (InfiniteAdeleRing.homeomorphMixedSpace F).continuous.measurable hmeas,
    smul_apply, smul_eq_mul, mixedEmbedding.volume_fundamentalDomain_latticeBasis F,
    ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow,
    one_mul] at hmap
  refine hmap.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnNorm, Int.norm_eq_abs]

end InfiniteAdeleRing

/-! ### Local Different Norm and Discriminant-Product Formula -/

section LocalDifferentNorm

variable {F : Type*} [Field F] [NumberField F]

/-- The local contribution $N(v)^{v(\mathfrak{D}_{F/\mathbb{Q}})}$ of a finite place $v$ to the
norm of the absolute different ideal $\mathfrak{D}_{F/\mathbb{Q}}$. -/
noncomputable def localDifferentNorm (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  v.asIdeal.absNorm ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))

/-- Definitional formula for `localDifferentNorm v`. -/
theorem localDifferentNorm_def (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentNorm v =
      v.asIdeal.absNorm ^ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := rfl

/-- The multiplicity of a height-one prime $v$ in the different ideal over $\mathcal{O}_\mathbb{Q}$
equals its multiplicity in the different ideal over $\mathbb{Z}$. -/
theorem multiplicity_differentIdeal_rat_eq_int (v : HeightOneSpectrum (𝓞 F)) :
    multiplicity v.asIdeal (differentIdeal (𝓞 ℚ) (𝓞 F)) =
      multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) := by
  rw [TauCeti.differentIdeal_ringOfIntegers_rat_eq_int]

section AdicCompletionComparison

open scoped AdicCompletionExtension

/-- Comparison with local fields: `localDifferentNorm v` equals the residue-field cardinality of
$F_v$ raised to the local different exponent of $F_v / \mathbb{Q}_p$. -/
theorem localDifferentNorm_eq_localField (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentNorm v =
      Nat.card 𝓀[v.adicCompletion F] ^
        TauCeti.differentExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) := by
  have _ : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  rw [localDifferentNorm, v.natCard_residueField_adicCompletion_eq_absNorm,
    HeightOneSpectrum.differentExponent_adicCompletion_eq_multiplicity_differentIdeal
      (v.under (𝓞 ℚ)) v,
    HeightOneSpectrum.multiplicity_differentIdeal_adicCompletionIntegers (K := ℚ) (L := F)
      (v.under (𝓞 ℚ)) v,
    multiplicity_differentIdeal_rat_eq_int]

/-- Comparison with the local discriminant exponent: `localDifferentNorm v` equals the rational
prime $p$ below $v$ raised to the local discriminant exponent of $F_v / \mathbb{Q}_p$. -/
theorem localDifferentNorm_eq_residueChar_pow_discriminantExponent
    (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentNorm v =
      Rat.HeightOneSpectrum.natGenerator (v.under (𝓞 ℚ)) ^
        TauCeti.discriminantExponent ((v.under (𝓞 ℚ)).adicCompletion ℚ) (v.adicCompletion F) := by
  have _ : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  rw [HeightOneSpectrum.discriminantExponent_adicCompletion (v.under (𝓞 ℚ)) v,
    multiplicity_differentIdeal_rat_eq_int, pow_mul,
    ← Rat.HeightOneSpectrum.absNorm_asIdeal (v.under (𝓞 ℚ)),
    Ideal.absNorm_pow_inertiaDeg (v.under (𝓞 ℚ)).asIdeal v.asIdeal, localDifferentNorm]

end AdicCompletionComparison

/-- Every local different norm is strictly positive. -/
theorem localDifferentNorm_pos (v : HeightOneSpectrum (𝓞 F)) : 0 < localDifferentNorm v :=
  pow_pos (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)) _

/-- A finite place has `localDifferentNorm v = 1` iff its multiplicity in the absolute different
ideal vanishes. -/
theorem localDifferentNorm_eq_one_iff (v : HeightOneSpectrum (𝓞 F)) :
    localDifferentNorm v = 1 ↔ multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F)) = 0 := by
  rw [localDifferentNorm, Nat.pow_eq_one]
  exact ⟨fun h ↦ h.resolve_left (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne', Or.inr⟩

end LocalDifferentNorm

section LocalDifferentNormGlobal

variable (F : Type*) [Field F] [NumberField F]

/-- All but finitely many finite places satisfy `localDifferentNorm v = 1`. -/
theorem eventually_localDifferentNorm_eq_one :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, localDifferentNorm v = 1 := by
  rw [Filter.eventually_cofinite]
  have hne : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  refine (Ideal.finite_factors hne).subset fun v hv ↦ ?_
  change localDifferentNorm v ≠ 1 at hv
  rw [ne_eq, localDifferentNorm_eq_one_iff,
    ← HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hne] at hv
  exact UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.mp hv)

/-- **Global discriminant product formula:** the product of `localDifferentNorm v` over all finite
places $v$ equals $\lvert D_F \rvert$. -/
theorem finprod_localDifferentNorm_eq_natAbs_discr :
    ∏ᶠ v : HeightOneSpectrum (𝓞 F), localDifferentNorm v = (NumberField.discr F).natAbs := by
  have hne : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  rw [← NumberField.absNorm_differentIdeal F (𝓞 F),
    ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hne]
  have hmap := Ideal.absNorm.toMonoidHom.map_finprod_of_preimage_one (by simp)
    (fun p : HeightOneSpectrum (𝓞 F) ↦ p.asIdeal ^ multiplicity p.asIdeal (differentIdeal ℤ (𝓞 F)))
  rw [show Ideal.absNorm _ = _ from hmap]
  exact finprod_congr fun v ↦ by simp [localDifferentNorm]

end LocalDifferentNormGlobal

/-! ### Non-Archimedean Local Additive Tamagawa Measures -/

section NonArchimedeanLocal

variable {F : Type*} [Field F] [NumberField F]

/-- The canonical local additive Tamagawa measure on $F_v$ at a finite place $v$, given by scaling
the $\mathcal{O}_{F_v}$-normalized additive Haar measure by `localDifferentNorm v ^ (-1 / 2)`. -/
noncomputable def localFiniteTamagawaMeasure (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    Measure (v.adicCompletion F) :=
  ENNReal.ofReal ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹) •
    TauCeti.localAddHaar (v.adicCompletion F)

/-- Definitional formula for `localFiniteTamagawaMeasure v`. -/
theorem localFiniteTamagawaMeasure_def (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    localFiniteTamagawaMeasure v =
      ENNReal.ofReal ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹) •
        TauCeti.localAddHaar (v.adicCompletion F) := rfl

private lemma ofReal_inv_sqrt_localDifferentNorm_ne_zero (v : HeightOneSpectrum (𝓞 F)) :
    ENNReal.ofReal ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (inv_pos.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (localDifferentNorm_pos v))))).ne'

/-- `localFiniteTamagawaMeasure v` is an additive Haar measure on $F_v$. -/
@[instance]
theorem isAddHaarMeasure_localFiniteTamagawaMeasure (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    (localFiniteTamagawaMeasure v).IsAddHaarMeasure :=
  Measure.IsAddHaarMeasure.smul _
    (ofReal_inv_sqrt_localDifferentNorm_ne_zero v) ENNReal.ofReal_ne_top

/-- The volume of the completed ring of integers $\mathcal{O}_{F_v}$ under
`localFiniteTamagawaMeasure v` is $(\mathrm{N}(\mathfrak{D}_F)_v)^{-1/2}$. -/
theorem localFiniteTamagawaMeasure_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹) := by
  have hset : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) := by
    rw [v.integer_eq_adicCompletionIntegers (K := F)]; rfl
  rw [localFiniteTamagawaMeasure, smul_apply, smul_eq_mul, hset,
    TauCeti.localAddHaar_integer, mul_one]

/-- The volume of $\mathcal{O}_{F_v}$ under `localFiniteTamagawaMeasure v` expressed as a real
power $(N(\mathfrak{D}_F)_v)^{-1/2}$. -/
theorem localFiniteTamagawaMeasure_adicCompletionIntegers_eq_rpow (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal ((localDifferentNorm v : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [localFiniteTamagawaMeasure_adicCompletionIntegers, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (Nat.cast_nonneg _)]

/-- Uniqueness of `localFiniteTamagawaMeasure v` among additive Haar measures on $F_v$ by its
value on the compact open subgroup $\mathcal{O}_{F_v}$. -/
theorem eq_localFiniteTamagawaMeasure_of_measure_integers (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (μ : Measure (v.adicCompletion F)) [μ.IsAddHaarMeasure]
    (hμ : μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹)) :
    μ = localFiniteTamagawaMeasure v := by
  set c : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (localDifferentNorm v : ℝ))⁻¹)
  have hc0 : c ≠ 0 := ofReal_inv_sqrt_localDifferentNorm_ne_zero v
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have _ : (c⁻¹ • μ).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)
  have hset : (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    rw [v.integer_eq_adicCompletionIntegers (K := F)]; rfl
  have h1 : (c⁻¹ • μ) (𝒪[v.adicCompletion F] : Set (v.adicCompletion F)) = 1 := by
    rw [smul_apply, smul_eq_mul, hset, hμ, ENNReal.inv_mul_cancel hc0 hctop]
  have heq : c⁻¹ • μ = TauCeti.localAddHaar (v.adicCompletion F) :=
    TauCeti.eq_localAddHaar_of_measure_integer_eq_one (v.adicCompletion F) (c⁻¹ • μ) h1
  calc
    μ = (1 : ℝ≥0∞) • μ := (one_smul _ _).symm
    _ = (c * c⁻¹) • μ := by rw [ENNReal.mul_inv_cancel hc0 hctop]
    _ = c • (c⁻¹ • μ) := mul_smul c c⁻¹ μ
    _ = localFiniteTamagawaMeasure v := by rw [heq]; rfl

/-- On the $v$-adic completion $F_v$, the local-field normalized absolute value agrees with the
norm induced by the $v$-adic valuation. -/
theorem normalizedAbsoluteValue_adicCompletion_eq_norm (v : HeightOneSpectrum (𝓞 F))
    (a : v.adicCompletion F) :
    ((TauCeti.normalizedAbsoluteValue (v.adicCompletion F) a : ℚ≥0) : ℝ) = ‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hva : (Valued.v a : WithZero (Multiplicative ℤ)) ≠ 0 := (Valued.v.ne_zero_iff).mpr ha
    have hlog : -(TauCeti.normalizedValuation (v.adicCompletion F) (Units.mk0 a ha)).toAdd =
        WithZero.log (Valued.v a) := by
      have h1 : WithZero.exp
          (TauCeti.normalizedValuation (v.adicCompletion F) (Units.mk0 a ha)).toAdd =
          (Valued.v a)⁻¹ := by
        rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd, ← TauCeti.normalizedValuationWithZero_coe,
          Units.val_mk0, v.normalizedValuationWithZero_adicCompletion]
      have h2 := congrArg WithZero.log h1
      rw [WithZero.log_exp, WithZero.log_inv] at h2
      linarith
    rw [TauCeti.normalizedAbsoluteValue_apply_ne_zero a ha,
      v.natCard_residueField_adicCompletion_eq_absNorm, hlog,
      NumberField.FinitePlace.norm_def,
      WithZeroMulInt.toNNReal_neg_apply (NumberField.HeightOneSpectrum.absNorm_ne_zero v) hva]
    push_cast; rfl

/-- Modular scaling law at a finite place: multiplication by $a \in F_v$ scales
`localFiniteTamagawaMeasure v` by $\lVert a \rVert$. -/
theorem localFiniteTamagawaMeasure_smul (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    (a : v.adicCompletion F) (E : Set (v.adicCompletion F)) :
    localFiniteTamagawaMeasure v (a • E) =
      ENNReal.ofReal ‖a‖ * localFiniteTamagawaMeasure v E := by
  rw [TauCeti.addHaar_smul_of_isNonarchimedeanLocalField (localFiniteTamagawaMeasure v) a E,
    ← normalizedAbsoluteValue_adicCompletion_eq_norm v a]
  congr 1
  change (((TauCeti.normalizedAbsoluteValue (v.adicCompletion F) a : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = _
  rw [← ENNReal.ofReal_coe_nnreal]; rfl

end NonArchimedeanLocal

section NonArchimedeanGlobal

variable (F : Type*) [Field F] [NumberField F]

/-- For all but finitely many finite places $v$, $\mathcal{O}_{F_v}$ has unit volume under
`localFiniteTamagawaMeasure v`. -/
theorem eventually_localFiniteTamagawaMeasure_integers_eq_one
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1 := by
  filter_upwards [eventually_localDifferentNorm_eq_one F] with v hv
  rw [localFiniteTamagawaMeasure_adicCompletionIntegers, hv]; simp

/-- **Global product of finite-place integer volumes:** the product over all finite places $v$ of
the local Tamagawa volumes of $\mathcal{O}_{F_v}$ equals $\lvert D_F \rvert^{-1/2}$. -/
theorem finprod_localFiniteTamagawaMeasure_integers
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)] :
    ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ENNReal.ofReal ((Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹) := by
  let φ : ℕ →* ℝ≥0∞ :=
    { toFun := fun n ↦ ENNReal.ofReal ((Real.sqrt (n : ℝ))⁻¹)
      map_one' := by simp
      map_mul' := fun m n ↦ by
        simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_inv]
        exact ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)) }
  have hfin : (localDifferentNorm (F := F)).HasFiniteMulSupport := by
    simpa [Function.HasFiniteMulSupport, Function.mulSupport, Filter.eventually_cofinite] using
      eventually_localDifferentNorm_eq_one F
  calc
    ∏ᶠ v : HeightOneSpectrum (𝓞 F),
        localFiniteTamagawaMeasure v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), φ (localDifferentNorm v) :=
        finprod_congr fun v ↦ localFiniteTamagawaMeasure_adicCompletionIntegers v
    _ = φ (∏ᶠ v : HeightOneSpectrum (𝓞 F), localDifferentNorm v) := (φ.map_finprod hfin).symm
    _ = ENNReal.ofReal ((Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹) := by
        rw [finprod_localDifferentNorm_eq_natAbs_discr F]
        change ENNReal.ofReal ((Real.sqrt ((NumberField.discr F).natAbs : ℝ))⁻¹) = _
        rw [← Int.cast_natCast (NumberField.discr F).natAbs, ← Int.abs_eq_natAbs, Int.cast_abs]

end NonArchimedeanGlobal

/-! ### Unified Placewise Local Tamagawa Measure -/

section Placewise

variable {F : Type*} [Field F] [NumberField F]

/-- The canonical topology on the completion `v.Completion` at any place `v : Place F`. -/
noncomputable scoped instance instTopologicalSpacePlaceCompletion :
    (v : Place F) → TopologicalSpace v.Completion
  | .inl _ => inferInstance
  | .inr _ => inferInstance

/-- The unified local additive Tamagawa measure at any place `v : Place F`, dispatching to
`localFiniteTamagawaMeasure` at finite places and `localInfiniteTamagawaMeasure` at infinite
places. -/
noncomputable def localTamagawaMeasure :
    (v : Place F) → [MeasurableSpace v.Completion] → [BorelSpace v.Completion] →
      Measure v.Completion
  | .inl v, _, _ => localFiniteTamagawaMeasure v
  | .inr w, _, _ => localInfiniteTamagawaMeasure w

/-- At a finite place, `localTamagawaMeasure` agrees with `localFiniteTamagawaMeasure`. -/
@[simp] theorem localTamagawaMeasure_inl (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    localTamagawaMeasure (Sum.inl v) = localFiniteTamagawaMeasure v := rfl

/-- At an infinite place, `localTamagawaMeasure` agrees with `localInfiniteTamagawaMeasure`. -/
@[simp] theorem localTamagawaMeasure_inr (w : InfinitePlace F)
    [MeasurableSpace w.Completion] [BorelSpace w.Completion] :
    localTamagawaMeasure (Sum.inr w) = localInfiniteTamagawaMeasure w := rfl

/-- `localTamagawaMeasure v` is an additive Haar measure on `v.Completion` for every place $v$. -/
@[instance] theorem isAddHaarMeasure_localTamagawaMeasure (v : Place F)
    [MeasurableSpace v.Completion] [BorelSpace v.Completion] :
    (localTamagawaMeasure v).IsAddHaarMeasure := by
  cases v with
  | inl v => exact isAddHaarMeasure_localFiniteTamagawaMeasure v
  | inr w => exact isAddHaarMeasure_localInfiniteTamagawaMeasure w

end Placewise

end NumberField.AdelicTamagawa
