module

public import PaperLib.Analysis.Gabor.Multidim.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Spatial-Frequency Box Projections and Box Kernel Estimates

Spatial and frequency cutoff projections (`projLp`, `freqProjLp`) on
$L^2(\mathbb{R}^d, \mathbb{C})$, half-open and closed coordinate boxes (`icoBox`, `closedBox`),
the exact Hilbert–Schmidt trace formula `tsum_ofReal_norm_projLp_freqProjLp_sq` for
kernel tail estimates (`tsum_ofReal_norm_projLp_freqProjLp_compl_le`), uniform box counting bounds,
and `tsum_split_pred`.

## Main declarations

- Spatial & frequency projections (`Gabor`): `projLp`, `projLp_def`, `coeFn_projLp`,
  `projLp_congr`, `norm_projLp_le`, `norm_projLp_mono`, `projLp_add_compl`,
  `projLp_euclidModulateLp`, `projLp_euclidTranslateLp`, `freqProjLp`, `freqProjLp_def`,
  `freqProjLp_apply`, `norm_freqProjLp`, `norm_freqProjLp_le`, `freqProjLp_add_compl`,
  `freqProjLp_euclidTimeFreqShiftLp`.
- Coordinate boxes & counting (`Gabor`): `icoBox`, `icoBox_def`, `mem_icoBox_iff`,
  `measurableSet_icoBox`, `closedBox`, `closedBox_def`, `mem_closedBox_iff`,
  `ncard_closedBox_le`, `ncard_closedBox_sub_le`.
- Trace, tail & kernel estimates (`Gabor`): `tsum_ofReal_norm_projLp_freqProjLp_sq`,
  `tsum_ofReal_norm_projLp_freqProjLp_compl_le`, `tsum_ofReal_norm_projLp_vadd_le`,
  `tendsto_norm_projLp_compl_icoBox`, `tsum_split_pred`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace Pointwise

namespace Gabor

variable {d : ℕ}

private lemma norm_sq_eq_integral_norm_sq
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 ∂volume := by
  have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := f) (g := f))
  rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner f f)] at h
  simpa only [inner_self_eq_norm_sq] using h

private lemma memLp_top_indicator_one (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    MemLp (E.indicator fun _ ↦ (1 : ℂ)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator hE) 1
    (.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [hx])

private def indSymbol (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_top_indicator_one E hE).toLp (E.indicator fun _ ↦ (1 : ℂ))

/-- Spatial cutoff orthogonal projection `f ↦ 1_E · f` on `L²(ℝᵈ, ℂ)`. -/
def projLp (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.multiplicationOperator (E := ℂ) (indSymbol E hE)

/-- Definitional unfolding of `projLp` as an `Lp.multiplicationOperator`. -/
theorem projLp_def (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    projLp E hE = Lp.multiplicationOperator (E := ℂ)
      ((memLp_top_of_bound (aestronglyMeasurable_const.indicator hE) 1
        (.of_forall fun x ↦ by by_cases hx : x ∈ E <;> simp [hx])).toLp
        (E.indicator fun _ ↦ (1 : ℂ))) := by
  rfl

/-- Almost-everywhere evaluation formula for `projLp E hE f`. -/
theorem coeFn_projLp (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(projLp E hE f) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] E.indicator f := by
  filter_upwards [Lp.multiplicationOperator_ae (indSymbol E hE) f,
    (memLp_top_indicator_one E hE).coeFn_toLp] with x h1 h2
  rw [projLp, h1, smul_eq_mul, show (indSymbol E hE : EuclideanSpace ℝ (Fin d) → ℂ) x =
    E.indicator (fun _ ↦ (1 : ℂ)) x from h2]
  by_cases hx : x ∈ E <;> simp [hx]

/-- Congruence of `projLp` under set equality. -/
theorem projLp_congr {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (h : E₁ = E₂) :
    projLp E₁ hE₁ = projLp E₂ hE₂ := by
  subst h; rfl

private lemma norm_projLp_sq (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖projLp E hE f‖ ^ 2 = ∫ x in E, ‖f x‖ ^ 2 ∂volume := by
  rw [norm_sq_eq_integral_norm_sq, ← integral_indicator hE]
  refine integral_congr_ae ((coeFn_projLp E hE f).mono fun x hx ↦ ?_)
  dsimp only; rw [hx]; by_cases hxm : x ∈ E <;> simp [hxm]

/-- Spatial cutoff projections are contractive on `L²(ℝᵈ, ℂ)`. -/
theorem norm_projLp_le (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ‖projLp E hE f‖ ≤ ‖f‖ :=
  Lp.norm_le_norm_of_ae_le ((coeFn_projLp E hE f).mono fun x hx ↦ by
    rw [hx]; by_cases hxm : x ∈ E <;> simp [hxm])

/-- Monotonicity of `‖projLp E hE f‖` under set inclusion `E₁ ⊆ E₂`. -/
theorem norm_projLp_mono {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hsub : E₁ ⊆ E₂)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖projLp E₁ hE₁ f‖ ≤ ‖projLp E₂ hE₂ f‖ :=
  Lp.norm_le_norm_of_ae_le (by
    filter_upwards [coeFn_projLp E₁ hE₁ f, coeFn_projLp E₂ hE₂ f] with x h1 h2
    rw [h1, h2]; by_cases hx : x ∈ E₁
    · simp [hx, hsub hx]
    · simp [hx])

private lemma projLp_adjoint (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E) :
    ContinuousLinearMap.adjoint (projLp E hE) = projLp E hE := by
  rw [projLp, Lp.adjoint_multiplicationOperator]
  congr 1; apply Lp.ext
  filter_upwards [Lp.coeFn_star (indSymbol E hE), (memLp_top_indicator_one E hE).coeFn_toLp]
    with x hs hx
  rw [hs, Pi.star_apply, show (indSymbol E hE : EuclideanSpace ℝ (Fin d) → ℂ) x =
    E.indicator (fun _ ↦ (1 : ℂ)) x from hx]
  by_cases hxm : x ∈ E <;> simp [hxm]

/-- Orthogonal complement decomposition `projLp E f + projLp Eᶜ f = f`. -/
theorem projLp_add_compl (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    projLp E hE f + projLp Eᶜ hE.compl f = f := Lp.ext (by
  filter_upwards [Lp.coeFn_add (projLp E hE f) (projLp Eᶜ hE.compl f),
    coeFn_projLp E hE f, coeFn_projLp Eᶜ hE.compl f] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]; by_cases hx : x ∈ E <;> simp [hx])

/-- Spatial cutoff projections commute with modulation `euclidModulateLp`. -/
theorem projLp_euclidModulateLp (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (s : EuclideanSpace ℝ (Fin d)) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    projLp E hE (euclidModulateLp s f) = euclidModulateLp s (projLp E hE f) := Lp.ext (by
  filter_upwards [coeFn_projLp E hE (euclidModulateLp s f), coeFn_euclidModulateLp s f,
    coeFn_euclidModulateLp s (projLp E hE f), coeFn_projLp E hE f] with x h1 h2 h3 h4
  rw [h1, h3, euclidModulateFun_apply, h4]
  by_cases hx : x ∈ E <;> simp [hx, h2])

/-- Intertwining of spatial cutoff projections with translation `euclidTranslateLp`. -/
theorem projLp_euclidTranslateLp (E : Set (EuclideanSpace ℝ (Fin d))) (hE : MeasurableSet E)
    (t : EuclideanSpace ℝ (Fin d)) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    projLp E hE (euclidTranslateLp t f) =
      euclidTranslateLp t (projLp ((-t) +ᵥ E) (hE.const_vadd (-t)) f) := Lp.ext (by
  have hq := (measurePreserving_sub_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) t).quasiMeasurePreserving
  filter_upwards [coeFn_projLp E hE (euclidTranslateLp t f), coeFn_euclidTranslateLp t f,
    coeFn_euclidTranslateLp t (projLp ((-t) +ᵥ E) (hE.const_vadd (-t)) f),
    hq.ae_eq_comp (coeFn_projLp ((-t) +ᵥ E) (hE.const_vadd (-t)) f)] with x h1 h2 h3 h4
  simp only [Function.comp_apply, euclidTranslateFun_apply] at h2 h3 h4
  rw [h1, h3, h4]
  by_cases hx : x ∈ E
  · have hx' : x - t ∈ (-t) +ᵥ E := by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hx]
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', h2]
  · have hx' : x - t ∉ (-t) +ᵥ E := by
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, hx]
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx'])

/-- Frequency cutoff orthogonal projection `𝓕⁻¹ ∘ projLp F ∘ 𝓕` on `L²(ℝᵈ, ℂ)`. -/
def freqProjLp (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  let U := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((projLp F hF).comp U.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `freqProjLp`. -/
theorem freqProjLp_def (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    freqProjLp F hF =
      let U := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((projLp F hF).comp U.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rfl

/-- Application formula for `freqProjLp F hF f`. -/
@[simp, grind =] theorem freqProjLp_apply (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProjLp F hF f = (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
      (projLp F hF (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)) := by rfl

/-- Norm identity `‖freqProjLp F f‖ = ‖projLp F (𝓕 f)‖`. -/
theorem norm_freqProjLp (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ‖freqProjLp F hF f‖ =
      ‖projLp F hF (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f)‖ :=
  (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm.norm_map _

/-- Frequency cutoff projections are contractive on `L²(ℝᵈ, ℂ)`. -/
theorem norm_freqProjLp_le (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) : ‖freqProjLp F hF f‖ ≤ ‖f‖ := by
  rw [norm_freqProjLp]
  exact (norm_projLp_le F hF _).trans_eq
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).norm_map f)

/-- Orthogonal complement decomposition `freqProjLp F f + freqProjLp Fᶜ f = f`. -/
theorem freqProjLp_add_compl (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProjLp F hF f + freqProjLp Fᶜ hF.compl f = f := by
  simp only [freqProjLp_apply, ← map_add, projLp_add_compl,
    LinearIsometryEquiv.symm_apply_apply]

private lemma freqProjLp_adjoint (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F) :
    ContinuousLinearMap.adjoint (freqProjLp F hF) = freqProjLp F hF := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (fun u v ↦ ?_) |>.symm
  simp only [freqProjLp_apply]
  have h1 := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).inner_map_map
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
      (projLp F hF (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ u))) v
  have h2 := (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).inner_map_map u
    ((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
      (projLp F hF (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ v)))
  simp only [LinearIsometryEquiv.apply_symm_apply] at h1 h2
  rw [← h1, ← h2, ← ContinuousLinearMap.adjoint_inner_right, projLp_adjoint]

/-- Intertwining of frequency cutoff projections with time-frequency shifts
`euclidTimeFreqShiftLp`. -/
theorem freqProjLp_euclidTimeFreqShiftLp (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) (t s : EuclideanSpace ℝ (Fin d))
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    freqProjLp F hF (euclidTimeFreqShiftLp t s f) =
      euclidTimeFreqShiftLp t s (freqProjLp ((-s) +ᵥ F) (hF.const_vadd (-s)) f) := by
  apply (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective
  rw [freqProjLp_apply, LinearIsometryEquiv.apply_symm_apply,
    fourierTransform_euclidTimeFreqShiftLp, fourierTransform_euclidTimeFreqShiftLp,
    freqProjLp_apply, LinearIsometryEquiv.apply_symm_apply, map_smul,
    euclidTimeFreqShiftLp_apply, euclidTimeFreqShiftLp_apply,
    projLp_euclidModulateLp, projLp_euclidTranslateLp]

private lemma fourierTransform_symm_eq_dilate_neg
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm f =
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num)
        (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f) := by
  refine DenseRange.induction_on
    (p := fun g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ↦
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm g =
        Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num)
          (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ g))
    (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℝ (Fin d)) (F := ℂ) (p := 2)
      ENNReal.ofNat_ne_top) f (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have h1 : (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (φ.toLp 2 volume) =
      (𝓕⁻ φ).toLp 2 volume := SchwartzMap.toLp_fourierInv_eq φ
  have h2 : Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (φ.toLp 2 volume) =
      (𝓕 φ).toLp 2 volume := SchwartzMap.toLp_fourier_eq φ
  rw [h1, h2]; apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by norm_num : (-1 : ℝ) ≠ 0)
  filter_upwards [(𝓕⁻ φ).coeFn_toLp 2 volume,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) ((𝓕 φ).toLp 2 volume),
    hq.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume)] with x hx1 hx2 hx3
  rw [hx1, hx2]
  simp only [Function.comp_apply, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul] at hx3 ⊢
  rw [hx3]
  rw [show ((𝓕⁻ φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : EuclideanSpace ℝ (Fin d) → ℂ) x =
      𝓕⁻ (φ : EuclideanSpace ℝ (Fin d) → ℂ) x from congrFun (SchwartzMap.fourierInv_coe φ) x,
    show ((𝓕 φ : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) : EuclideanSpace ℝ (Fin d) → ℂ) (-x) =
      𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) (-x) from congrFun (SchwartzMap.fourier_coe φ) (-x)]
  exact Real.fourierInv_eq_fourier_neg (φ : EuclideanSpace ℝ (Fin d) → ℂ) x

private lemma coeFn_fourierInv_toLp {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    (⇑((Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm (hf2.toLp f)) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  rw [fourierTransform_symm_eq_dilate_neg]
  have hq := Measure.quasiMeasurePreserving_smul
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (by norm_num : (-1 : ℝ) ≠ 0)
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hf2.toLp f)),
    hq.ae_eq_comp (hf1.coeFn_fourier_toLp hf2)] with x hx1 hx2
  rw [hx1]
  simp only [Function.comp_apply, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul] at hx2 ⊢
  rw [show (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (hf2.toLp f) :
    EuclideanSpace ℝ (Fin d) → ℂ) (-x) = 𝓕 f (-x) from hx2, Real.fourierInv_eq_fourier_neg]

/-- Half-open coordinate box `∏ᵢ [xᵢ, xᵢ + L)` in `ℝᵈ`. -/
def icoBox (x : EuclideanSpace ℝ (Fin d)) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, y i ∈ Set.Ico (x i) (x i + L)}

/-- Definitional unfolding of `icoBox`. -/
theorem icoBox_def (x : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    icoBox x L = {y | ∀ i, y i ∈ Set.Ico (x i) (x i + L)} := by rfl

/-- Membership characterization for `icoBox x L`. -/
@[simp, grind =] theorem mem_icoBox_iff {x y : EuclideanSpace ℝ (Fin d)} {L : ℝ} :
    y ∈ icoBox x L ↔ ∀ i, y i ∈ Set.Ico (x i) (x i + L) := by rfl

/-- Closed coordinate box `∏ᵢ [xᵢ, xᵢ + r]` in `ℝᵈ`. -/
def closedBox (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)}

/-- Definitional unfolding of `closedBox`. -/
theorem closedBox_def (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    closedBox x r = {y | ∀ i, y i ∈ Set.Icc (x i) (x i + r)} := by rfl

/-- Membership characterization for `closedBox x r`. -/
@[simp, grind =] theorem mem_closedBox_iff {x y : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    y ∈ closedBox x r ↔ ∀ i, y i ∈ Set.Icc (x i) (x i + r) := by rfl

/-- Every half-open coordinate box `icoBox x L` is measurable. -/
theorem measurableSet_icoBox (x : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    MeasurableSet (icoBox x L) := by
  have heq : icoBox x L = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦ Set.Ico (x i) (x i + L)) := by
    ext y; simp [icoBox]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable

private lemma icoBox_eq_vadd_smul (x : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    icoBox x L = x +ᵥ (L • unitCubeIco d) := by
  ext y
  simp only [icoBox, Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne', mem_unitCubeIco_iff, PiLp.smul_apply,
    PiLp.add_apply, PiLp.neg_apply, smul_eq_mul, Set.mem_Ico]
  refine forall_congr' fun i ↦ ?_
  rw [neg_add_eq_sub, ← div_eq_inv_mul, le_div_iff₀ hL, div_lt_iff₀ hL, zero_mul, one_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma volume_icoBox (x : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) :
    volume (icoBox x L) = ENNReal.ofReal (L ^ d) := by
  rw [icoBox_eq_vadd_smul x hL, measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    volume_unitCubeIco, mul_one, abs_pow, abs_of_pos hL]

private lemma setIntegral_icoBox_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ x in icoBox x₀ L, f x ∂volume = (L ^ d) • ∫ u in unitCubeIco d, f (x₀ + L • u) ∂volume := by
  have h1 : ∫ u in unitCubeIco d, f (x₀ + L • u) ∂volume =
      (L ^ d)⁻¹ • ∫ x in icoBox x₀ L, f x ∂volume := by
    rw [← integral_indicator (measurableSet_unitCubeIco d),
      ← integral_indicator (measurableSet_icoBox x₀ L)]
    have hsm : ∫ u : EuclideanSpace ℝ (Fin d),
        (unitCubeIco d).indicator (fun u ↦ f (x₀ + L • u)) u ∂volume =
        ∫ u : EuclideanSpace ℝ (Fin d),
          ((L • unitCubeIco d).indicator (fun v ↦ f (x₀ + v))) (L • u) ∂volume := by
      congr 1; ext u
      classical
      rw [Set.indicator_apply, Set.indicator_apply, Set.smul_mem_smul_set_iff₀ hL.ne']
    rw [hsm, Measure.integral_comp_smul volume
        ((L • unitCubeIco d).indicator (fun v ↦ f (x₀ + v))) L,
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hL d)),
      ← integral_add_left_eq_self _ (-x₀)]
    congr 2; ext v
    classical
    rw [Set.indicator_apply, Set.indicator_apply, icoBox_eq_vadd_smul x₀ hL,
      Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_neg_cancel_left]
  rw [h1, smul_smul, mul_inv_cancel₀ (pow_pos hL d).ne', one_smul]

private def boxExpFun (x₀ : EuclideanSpace ℝ (Fin d)) (L : ℝ) (n : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  (icoBox x₀ L).indicator fun y ↦
    ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * expBasisFun (L⁻¹ • zLatticeVec n) y

private lemma memLp_boxExpFun (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (n : Fin d → ℤ) : MemLp (boxExpFun x₀ L n) 2 volume := by
  have hmeas : AEStronglyMeasurable (boxExpFun x₀ L n) volume :=
    (aestronglyMeasurable_const.mul (measurable_expBasisFun _).aestronglyMeasurable).indicator
      (measurableSet_icoBox x₀ L)
  have hbound : MemLp ((icoBox x₀ L).indicator (fun _ ↦ ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ))) 2 volume :=
    (Lp.memLp (indicatorConstLp 2 (measurableSet_icoBox x₀ L)
      (by rw [volume_icoBox x₀ hL]; exact ENNReal.ofReal_ne_top)
      ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ))).ae_eq indicatorConstLp_coeFn
  refine hbound.mono hmeas (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ icoBox x₀ L
  · simp [boxExpFun, hx, norm_expBasisFun]
  · simp [boxExpFun, hx]

private lemma integrable_boxExpFun (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (n : Fin d → ℤ) : Integrable (boxExpFun x₀ L n) volume := by
  have hmeas : AEStronglyMeasurable (boxExpFun x₀ L n) volume :=
    (aestronglyMeasurable_const.mul (measurable_expBasisFun _).aestronglyMeasurable).indicator
      (measurableSet_icoBox x₀ L)
  have hbound : Integrable ((icoBox x₀ L).indicator (fun _ ↦ L ^ (-(d : ℝ) / 2))) volume :=
    (integrableOn_const
      (by rw [volume_icoBox x₀ hL]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      (measurableSet_icoBox x₀ L)
  refine hbound.mono' hmeas (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ icoBox x₀ L
  · simp [boxExpFun, hx, norm_expBasisFun, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
  · simp [boxExpFun, hx]

private def boxExpLp (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L) (n : Fin d → ℤ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (memLp_boxExpFun x₀ hL n).toLp (boxExpFun x₀ L n)

private lemma hasSum_sq_norm_inner_hilbertBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i : ι ↦ ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (Complex.reCLM.hasSum (b.hasSum_inner_mul_inner x x))
  simp only [Complex.reCLM_apply] at h
  refine (h.congr_fun fun i ↦ ?_).trans ?_
  · rw [← inner_conj_symm x (b i), Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [inner_self_eq_norm_sq_to_K]
    convert le_rfl
    norm_cast

private lemma hasSum_sq_norm_inner_boxExpLp (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    HasSum (fun n : Fin d → ℤ ↦ ‖⟪boxExpLp x₀ hL n, h⟫_ℂ‖ ^ 2)
      (‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L) h‖ ^ 2) := by
  have hscale : L ^ (-(d : ℝ) / 2) * L ^ d = L ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast L d, ← Real.rpow_add hL]; congr 1; ring
  have hscale_sq : (L ^ ((d : ℝ) / 2)) ^ 2 = L ^ d := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le,
      show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h0_mem : MemLp (fun u ↦ ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u)) 2
      (volume.restrict (unitCubeIco d)) := by
    have hq : QuasiMeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ x₀ + L • u)
        volume volume :=
      (measurePreserving_add_left volume x₀).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hL.ne')
    have hm : AEStronglyMeasurable (fun u ↦ ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u))
        (volume.restrict (unitCubeIco d)) :=
      (aestronglyMeasurable_const.mul
        ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving hq)).restrict
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hsq_eq : (fun u ↦ ‖((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u)‖ ^ 2) =
        fun u ↦ L ^ d * ‖h (x₀ + L • u)‖ ^ 2 := by
      ext u; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
        mul_pow, hscale_sq]
    rw [hsq_eq]
    have hint : Integrable (fun x ↦ ‖h x‖ ^ 2) volume := (Lp.memLp h).norm.integrable_sq
    exact (((hint.comp_add_left x₀).comp_smul hL.ne').const_mul (L ^ d)).integrableOn
  let h0 : Lp ℂ 2 (volume.restrict (unitCubeIco d)) :=
    h0_mem.toLp (fun u ↦ ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u))
  have h0_norm : ‖h0‖ ^ 2 = ‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L) h‖ ^ 2 := by
    have h1 := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (f := h0) (g := h0))
    rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner h0 h0)] at h1
    have h2 : ‖h0‖ ^ 2 = ∫ u in unitCubeIco d, ‖h0 u‖ ^ 2 ∂volume := by
      simpa only [inner_self_eq_norm_sq] using h1
    rw [h2, norm_projLp_sq, setIntegral_icoBox_eq x₀ hL, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (h0_mem.coeFn_toLp.mono fun u hu ↦ ?_)
    dsimp only
    rw [show (h0 : EuclideanSpace ℝ (Fin d) → ℂ) u =
      ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u) from hu, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), mul_pow, hscale_sq]
  have h0_inner : ∀ n : Fin d → ℤ,
      ‖⟪unitCubeIcoExpHilbertBasis d n, h0⟫_ℂ‖ ^ 2 = ‖⟪boxExpLp x₀ hL n, h⟫_ℂ‖ ^ 2 := fun n ↦ by
    have heq : ⟪unitCubeIcoExpHilbertBasis d n, h0⟫_ℂ =
        expBasisFun (L⁻¹ • zLatticeVec n) x₀ * ⟪boxExpLp x₀ hL n, h⟫_ℂ := by
      rw [unitCubeIcoExpHilbertBasis_apply, L2.inner_def, L2.inner_def]
      have hae1 : (fun u ↦ ⟪(expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n) :
          EuclideanSpace ℝ (Fin d) → ℂ) u, (h0 : EuclideanSpace ℝ (Fin d) → ℂ) u⟫_ℂ) =ᵐ[
          volume.restrict (unitCubeIco d)]
          fun u ↦ star (expBasisFun (zLatticeVec n) u) *
            (((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u)) := by
        filter_upwards [coeFn_expBasisLp (unitCubeIco d) (by simp) (zLatticeVec n),
          h0_mem.coeFn_toLp] with u hu1 hu2
        rw [hu1, show (h0 : EuclideanSpace ℝ (Fin d) → ℂ) u =
          ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u) from hu2,
          RCLike.inner_apply, mul_comm]; rfl
      have hae2 : (fun x ↦ ⟪(boxExpLp x₀ hL n : EuclideanSpace ℝ (Fin d) → ℂ) x,
          (h : EuclideanSpace ℝ (Fin d) → ℂ) x⟫_ℂ) =ᵐ[volume]
          (icoBox x₀ L).indicator fun x ↦
            ((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              star (expBasisFun (L⁻¹ • zLatticeVec n) x) * h x := by
        filter_upwards [(memLp_boxExpFun x₀ hL n).coeFn_toLp] with x hx
        rw [show (boxExpLp x₀ hL n : EuclideanSpace ℝ (Fin d) → ℂ) x = boxExpFun x₀ L n x from hx,
          RCLike.inner_apply, boxExpFun]
        by_cases hxm : x ∈ icoBox x₀ L
        · simp only [Set.indicator_of_mem hxm, map_mul, Complex.conj_ofReal, Complex.star_def]
          ring
        · simp [hxm]
      rw [integral_congr_ae hae1, integral_congr_ae hae2,
        integral_indicator (measurableSet_icoBox x₀ L), setIntegral_icoBox_eq x₀ hL,
        Complex.real_smul, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      have hexp : expBasisFun (L⁻¹ • zLatticeVec n) x₀ *
          star (expBasisFun (L⁻¹ • zLatticeVec n) (x₀ + L • u)) =
          star (expBasisFun (zLatticeVec n) u) := by
        rw [expBasisFun_add_right, star_mul, mul_comm (star (expBasisFun _ (L • u))), ← mul_assoc,
          show expBasisFun (L⁻¹ • zLatticeVec n) x₀ * star (expBasisFun (L⁻¹ • zLatticeVec n) x₀) =
            1 by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              norm_expBasisFun]; norm_num,
          one_mul, expBasisFun_inv_smul_smul hL.ne']
      calc star (expBasisFun (zLatticeVec n) u) * (((L ^ ((d : ℝ) / 2) : ℝ) : ℂ) * h (x₀ + L • u))
          = (expBasisFun (L⁻¹ • zLatticeVec n) x₀ *
              star (expBasisFun (L⁻¹ • zLatticeVec n) (x₀ + L • u))) *
              (((L ^ (-(d : ℝ) / 2) * L ^ d : ℝ) : ℂ) * h (x₀ + L • u)) := by
            rw [hexp, hscale]
        _ = (expBasisFun (L⁻¹ • zLatticeVec n) x₀ * ((L ^ d : ℝ) : ℂ)) *
              (((L ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                star (expBasisFun (L⁻¹ • zLatticeVec n) (x₀ + L • u)) * h (x₀ + L • u)) := by
            push_cast; ring
    rw [heq, norm_mul, norm_expBasisFun, one_mul]
  rw [← h0_norm]
  exact (hasSum_sq_norm_inner_hilbertBasis (unitCubeIcoExpHilbertBasis d) h0).congr_fun
    fun n ↦ (h0_inner n).symm

private lemma tsum_ofReal_norm_projLp_comp_sq {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    (B : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∑' i : ι, ENNReal.ofReal
        (‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L) (B (b i))‖ ^ 2) =
      ∑' n : Fin d → ℤ, ENNReal.ofReal (‖B.adjoint (boxExpLp x₀ hL n)‖ ^ 2) := by
  have h1 : ∀ i : ι, ENNReal.ofReal
      (‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L) (B (b i))‖ ^ 2) =
      ∑' n : Fin d → ℤ, ENNReal.ofReal (‖⟪boxExpLp x₀ hL n, B (b i)⟫_ℂ‖ ^ 2) := fun i ↦ by
    have h := hasSum_sq_norm_inner_boxExpLp x₀ hL (B (b i))
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable]
  have h2 : ∀ n : Fin d → ℤ, ∑' i : ι, ENNReal.ofReal (‖⟪boxExpLp x₀ hL n, B (b i)⟫_ℂ‖ ^ 2) =
      ENNReal.ofReal (‖B.adjoint (boxExpLp x₀ hL n)‖ ^ 2) := fun n ↦ by
    have hb := hasSum_sq_norm_inner_hilbertBasis b (B.adjoint (boxExpLp x₀ hL n))
    rw [← hb.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hb.summable]
    refine tsum_congr fun i ↦ ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← inner_conj_symm, RCLike.norm_conj]
  simp_rw [h1]
  rw [tsum_comm]
  exact tsum_congr h2

/-- Hilbert–Schmidt trace identity: for any orthonormal basis `b` of `L²(ℝᵈ, ℂ)` and positive box
side lengths `L, M > 0`, `∑' i, ‖P_{E} Q_{F} (b i)‖² = L^d * M^d`. -/
theorem tsum_ofReal_norm_projLp_freqProjLp_sq {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    ∑' i : ι, ENNReal.ofReal
        (‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L)
          (freqProjLp (icoBox ξ₀ M) (measurableSet_icoBox ξ₀ M) (b i))‖ ^ 2) =
      ENNReal.ofReal (L ^ d * M ^ d) := by
  rw [tsum_ofReal_norm_projLp_comp_sq b x₀ hL
    (freqProjLp (icoBox ξ₀ M) (measurableSet_icoBox ξ₀ M)), freqProjLp_adjoint]
  have hterm : ∀ n : Fin d → ℤ,
      ENNReal.ofReal (‖freqProjLp (icoBox ξ₀ M) (measurableSet_icoBox ξ₀ M)
        (boxExpLp x₀ hL n)‖ ^ 2) =
      ∫⁻ ξ in icoBox ξ₀ M, ENNReal.ofReal (‖𝓕 (boxExpFun x₀ L n) ξ‖ ^ 2) ∂volume := fun n ↦ by
    rw [norm_freqProjLp, norm_projLp_sq]
    have hae := (integrable_boxExpFun x₀ hL n).coeFn_fourier_toLp (memLp_boxExpFun x₀ hL n)
    have hint : IntegrableOn (fun ξ ↦ ‖(Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        (boxExpLp x₀ hL n) : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2) (icoBox ξ₀ M) volume :=
      (Lp.memLp _).norm.integrable_sq.integrableOn
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun ξ hξ ↦ by
      dsimp only
      rw [show (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
        (boxExpLp x₀ hL n) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 𝓕 (boxExpFun x₀ L n) ξ from hξ]))
  simp_rw [hterm]
  have hmeas_f : ∀ n : Fin d → ℤ,
      AEMeasurable (fun ξ ↦ ENNReal.ofReal (‖𝓕 (boxExpFun x₀ L n) ξ‖ ^ 2))
        (volume.restrict (icoBox ξ₀ M)) := fun n ↦ by
    have hc : Continuous (fun ξ ↦ ‖𝓕 (boxExpFun x₀ L n) ξ‖ ^ 2) := by
      have := (integrable_boxExpFun x₀ hL n).continuous_fourier; fun_prop
    exact hc.measurable.ennreal_ofReal.aemeasurable
  rw [← lintegral_tsum hmeas_f]
  have hpoint : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑' n : Fin d → ℤ, ENNReal.ofReal (‖𝓕 (boxExpFun x₀ L n) ξ‖ ^ 2) =
        ENNReal.ofReal (L ^ d) := fun ξ ↦ by
    have hmem_e : MemLp ((icoBox x₀ L).indicator (expBasisFun ξ)) 2 volume := by
      have hb : MemLp ((icoBox x₀ L).indicator (fun _ ↦ (1 : ℂ))) 2 volume :=
        (Lp.memLp (indicatorConstLp 2 (measurableSet_icoBox x₀ L)
          (by rw [volume_icoBox x₀ hL]; exact ENNReal.ofReal_ne_top) (1 : ℂ))).ae_eq
          indicatorConstLp_coeFn
      exact hb.mono ((measurable_expBasisFun ξ).aestronglyMeasurable.indicator
        (measurableSet_icoBox x₀ L)) (.of_forall fun x ↦ by
          by_cases hx : x ∈ icoBox x₀ L <;> simp [hx, norm_expBasisFun])
    let eξ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hmem_e.toLp _
    have hinner : ∀ n : Fin d → ℤ,
        ‖𝓕 (boxExpFun x₀ L n) ξ‖ ^ 2 = ‖⟪boxExpLp x₀ hL n, eξ⟫_ℂ‖ ^ 2 := fun n ↦ by
      have hconj : star (𝓕 (boxExpFun x₀ L n) ξ) = ⟪boxExpLp x₀ hL n, eξ⟫_ℂ := by
        rw [Real.fourier_eq', L2.inner_def, Complex.star_def, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_boxExpFun x₀ hL n).coeFn_toLp, hmem_e.coeFn_toLp] with x h1 h2
        rw [show (boxExpLp x₀ hL n : EuclideanSpace ℝ (Fin d) → ℂ) x = boxExpFun x₀ L n x from h1,
          show (eξ : EuclideanSpace ℝ (Fin d) → ℂ) x =
            (icoBox x₀ L).indicator (expBasisFun ξ) x from h2,
          RCLike.inner_apply, smul_eq_mul, map_mul, mul_comm]
        by_cases hx : x ∈ icoBox x₀ L
        · have hexp_conj : (starRingEnd ℂ) (Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I)) =
              expBasisFun ξ x := by
            rw [expBasisFun_eq_exp, ← Complex.exp_conj]; congr 1
            simp [real_inner_comm, map_ofNat]; ring
          rw [boxExpFun, Set.indicator_of_mem hx, Set.indicator_of_mem hx, hexp_conj, mul_comm]
        · simp [boxExpFun, hx]
      rw [← norm_star, hconj]
    have hp := hasSum_sq_norm_inner_boxExpLp x₀ hL eξ
    have hnorm_eξ : ‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L) eξ‖ ^ 2 = L ^ d := by
      rw [norm_projLp_sq]
      have hae : (fun x ↦ ‖(eξ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) =ᵐ[
          volume.restrict (icoBox x₀ L)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_restrict_of_ae hmem_e.coeFn_toLp,
          ae_restrict_mem (measurableSet_icoBox x₀ L)] with x hx hxm
        rw [show (eξ : EuclideanSpace ℝ (Fin d) → ℂ) x =
          (icoBox x₀ L).indicator (expBasisFun ξ) x from hx, Set.indicator_of_mem hxm,
          norm_expBasisFun, one_pow]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        volume_icoBox x₀ hL, ENNReal.toReal_ofReal (pow_nonneg hL.le d)]
    simp_rw [hinner]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp.summable, hp.tsum_eq, hnorm_eξ]
  simp_rw [hpoint]
  rw [setLIntegral_const, volume_icoBox ξ₀ hM, ← ENNReal.ofReal_mul (pow_nonneg hL.le d)]

private def boxKernel1D (a M w : ℝ) : ℂ :=
  ∫ t in Set.Ico a (a + M), Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ))

private lemma norm_boxKernel1D_le (a : ℝ) {M : ℝ} (hM : 0 < M) (w : ℝ) :
    ‖boxKernel1D a M w‖ ≤ M := by
  have h1 := norm_integral_le_integral_norm
    (μ := (volume : Measure ℝ).restrict (Set.Ico a (a + M)))
    (f := fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ)))
  have hnorm : ∀ t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ))‖ = 1 :=
    fun t ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (w : ℂ) =
        ((2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  simpa only [boxKernel1D, hnorm, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal hM.le] using h1

private lemma norm_boxKernel1D_le_inv (a : ℝ) {M : ℝ} (hM : 0 < M) {w : ℝ} (hw : w ≠ 0) :
    ‖boxKernel1D a M w‖ ≤ |w|⁻¹ := by
  let c : ℂ := 2 * Real.pi * Complex.I * (w : ℂ)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, Real.pi_ne_zero,
      Complex.I_ne_zero, hw, or_self, not_false_eq_true]
  have hderiv : ∀ t ∈ Set.uIcc a (a + M),
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ)) * c / c) t := (h1.cexp).div_const c
    rwa [mul_div_cancel_right₀ _ hc, show c * (t : ℂ) =
      2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ) by dsimp only [c]; ring] at h2
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ))) volume a (a + M) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ))).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + M),
    ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at hftc
  change boxKernel1D a M w = _ at hftc
  rw [hftc, ← sub_div, norm_div]
  have hnum : ‖Complex.exp (c * ((a + M : ℝ) : ℂ)) - Complex.exp (c * (a : ℂ))‖ ≤ 2 := by
    have hn : ∀ s : ℝ, ‖Complex.exp (c * (s : ℂ))‖ = 1 := fun s ↦ by
      rw [show c * (s : ℂ) = ((2 * Real.pi * w * s : ℝ) : ℂ) * Complex.I by
        dsimp only [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    exact (norm_sub_le _ _).trans (by rw [hn, hn]; norm_num)
  have hden : ‖c‖ = 2 * Real.pi * |w| := by
    simp [c, abs_of_pos Real.pi_pos]
  rw [hden]
  calc ‖Complex.exp (c * ((a + M : ℝ) : ℂ)) - Complex.exp (c * (a : ℂ))‖ / (2 * Real.pi * |w|)
      ≤ 2 / (2 * Real.pi * |w|) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (Real.pi * |w|)⁻¹ := by field_simp
    _ ≤ |w|⁻¹ := inv_anti₀ (abs_pos.mpr hw)
        (le_mul_of_one_le_left (abs_nonneg w) (by linarith [Real.two_le_pi]))

private lemma continuous_boxKernel1D (a M : ℝ) : Continuous (boxKernel1D a M) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ico a (a + M))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
  refine continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun w ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (w : ℂ))).aestronglyMeasurable)
    (fun w ↦ .of_forall fun t ↦ by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (w : ℂ) =
        ((2 * Real.pi * t * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
    (integrable_const 1) (.of_forall fun t ↦ by fun_prop)

private lemma setIntegral_inv_sq_abs_ge {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun w : ℝ ↦ (w ^ 2)⁻¹) {w : ℝ | ρ ≤ |w|} volume ∧
      ∫ w in {w : ℝ | ρ ≤ |w|}, (w ^ 2)⁻¹ ∂volume = 2 / ρ := by
  have hIoi : IntegrableOn (fun w : ℝ ↦ w ^ (-2 : ℝ)) (Set.Ioi ρ) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hρ
  have hIoi_eq : ∀ w ∈ Set.Ioi ρ, (w ^ 2)⁻¹ = w ^ (-2 : ℝ) := fun w hw ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hρ.trans hw).le,
      Real.rpow_natCast]
  have hIoi_int : IntegrableOn (fun w : ℝ ↦ (w ^ 2)⁻¹) (Set.Ioi ρ) volume :=
    hIoi.congr_fun (fun w hw ↦ (hIoi_eq w hw).symm) measurableSet_Ioi
  have hIoi_val : ∫ w in Set.Ioi ρ, (w ^ 2)⁻¹ ∂volume = ρ⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_eq,
      integral_Ioi_rpow_of_lt (by norm_num) hρ]
    norm_num [Real.rpow_neg_one]
  have hIio_int : IntegrableOn (fun w : ℝ ↦ (w ^ 2)⁻¹) (Set.Iio (-ρ)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi ρ) (f := fun w : ℝ ↦ (w ^ 2)⁻¹)
    have hpre : Neg.neg ⁻¹' Set.Ioi ρ = Set.Iio (-ρ) := by ext w; simp
    rw [hpre] at hcomp
    exact (hcomp.mpr hIoi_int).congr_fun (fun w _ ↦ by simp) measurableSet_Iio
  have hIio_val : ∫ w in Set.Iio (-ρ), (w ^ 2)⁻¹ ∂volume = ρ⁻¹ := by
    have hpre : Neg.neg ⁻¹' Set.Ioi ρ = Set.Iio (-ρ) := by ext w; simp
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun w : ℝ ↦ (w ^ 2)⁻¹) (Set.Ioi ρ)
    rw [hpre] at hcomp
    simpa [hIoi_val] using hcomp
  have hae : ({w : ℝ | ρ ≤ |w|} : Set ℝ) =ᵐ[volume] Set.Iio (-ρ) ∪ Set.Ioi ρ := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (t := {-ρ, ρ}) (fun w hw ↦ ?_) ((Set.toFinite _).measure_zero volume)
      rcases hw with ⟨h1, h2⟩
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_or, not_lt] at h2
      change ρ ≤ |w| at h1
      rcases le_abs.mp h1 with h | h
      · exact Or.inr (le_antisymm h2.2 h)
      · exact Or.inl (le_antisymm (by linarith) h2.1)
    · refine measure_mono_null (t := ∅) (fun w hw ↦ ?_) (by simp)
      rcases hw with ⟨h1, h2⟩
      exfalso; apply h2; change ρ ≤ |w|
      rcases h1 with h | h
      · exact le_abs.mpr (Or.inr (by linarith [Set.mem_Iio.mp h]))
      · exact le_abs.mpr (Or.inl (le_of_lt (Set.mem_Ioi.mp h)))
  have hdisj : Disjoint (Set.Iio (-ρ)) (Set.Ioi ρ) := Set.disjoint_left.mpr fun w h1 h2 ↦ by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  refine ⟨(hIio_int.union hIoi_int).congr_set_ae hae, ?_⟩
  rw [setIntegral_congr_set hae, setIntegral_union hdisj measurableSet_Ioi hIio_int hIoi_int,
    hIio_val, hIoi_val]
  ring

private lemma integrable_and_integral_norm_sq_boxKernel1D (a : ℝ) {M : ℝ} (hM : 0 < M) :
    Integrable (fun w : ℝ ↦ ‖boxKernel1D a M w‖ ^ 2) volume ∧
      ∫ w : ℝ, ‖boxKernel1D a M w‖ ^ 2 ∂volume ≤ 4 * M := by
  have hcont : Continuous (fun w : ℝ ↦ ‖boxKernel1D a M w‖ ^ 2) :=
    ((continuous_boxKernel1D a M).norm).pow 2
  have htail := setIntegral_inv_sq_abs_ge (inv_pos.mpr hM)
  have hS1 : MeasurableSet {w : ℝ | |w| < M⁻¹} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hS2 : MeasurableSet {w : ℝ | M⁻¹ ≤ |w|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have h1_int : IntegrableOn (fun w : ℝ ↦ ‖boxKernel1D a M w‖ ^ 2) {w : ℝ | |w| < M⁻¹} volume := by
    have hsub : {w : ℝ | |w| < M⁻¹} ⊆ Set.Icc (-M⁻¹) M⁻¹ := fun w hw ↦ abs_le.mp (le_of_lt hw)
    exact hcont.integrableOn_Icc.mono_set hsub
  have h2_int : IntegrableOn (fun w : ℝ ↦ ‖boxKernel1D a M w‖ ^ 2) {w : ℝ | M⁻¹ ≤ |w|} volume :=
    htail.1.mono' hcont.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem hS2 fun w hw ↦ by
      have hw0 : w ≠ 0 := fun h0 ↦ by
        change M⁻¹ ≤ |w| at hw; rw [h0, abs_zero] at hw; linarith [inv_pos.mpr hM]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖boxKernel1D a M w‖ ^ 2 ≤ (|w|⁻¹) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_boxKernel1D_le_inv a hM hw0) 2
        _ = (w ^ 2)⁻¹ := by rw [inv_pow, sq_abs])
  have hunion : {w : ℝ | |w| < M⁻¹} ∪ {w : ℝ | M⁻¹ ≤ |w|} = Set.univ := by
    ext w; simp [lt_or_ge]
  have hdisj : Disjoint {w : ℝ | |w| < M⁻¹} {w : ℝ | M⁻¹ ≤ |w|} :=
    Set.disjoint_left.mpr fun w (h1 : |w| < M⁻¹) (h2 : M⁻¹ ≤ |w|) ↦ not_lt_of_ge h2 h1
  have hint : Integrable (fun w : ℝ ↦ ‖boxKernel1D a M w‖ ^ 2) volume := by
    rw [← integrableOn_univ, ← hunion]; exact h1_int.union h2_int
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj hS2 h1_int h2_int]
  have hb1 : ∫ w in {w : ℝ | |w| < M⁻¹}, ‖boxKernel1D a M w‖ ^ 2 ∂volume ≤ 2 * M := by
    have hsub : {w : ℝ | |w| < M⁻¹} ⊆ Set.Icc (-M⁻¹) M⁻¹ := fun w hw ↦ abs_le.mp (le_of_lt hw)
    calc ∫ w in {w : ℝ | |w| < M⁻¹}, ‖boxKernel1D a M w‖ ^ 2 ∂volume
        ≤ ∫ w in Set.Icc (-M⁻¹) M⁻¹, ‖boxKernel1D a M w‖ ^ 2 ∂volume :=
          setIntegral_mono_set (hint.integrableOn) (.of_forall fun _ ↦ sq_nonneg _)
            (.of_forall hsub)
      _ ≤ ∫ _ in Set.Icc (-M⁻¹) M⁻¹, (M ^ 2 : ℝ) ∂volume :=
          setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
            fun w _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_boxKernel1D_le a hM w) 2
      _ = 2 * M := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [inv_pos.mpr hM])]
          field_simp [hM.ne']; ring
  have hb2 : ∫ w in {w : ℝ | M⁻¹ ≤ |w|}, ‖boxKernel1D a M w‖ ^ 2 ∂volume ≤ 2 * M := by
    calc ∫ w in {w : ℝ | M⁻¹ ≤ |w|}, ‖boxKernel1D a M w‖ ^ 2 ∂volume
        ≤ ∫ w in {w : ℝ | M⁻¹ ≤ |w|}, (w ^ 2)⁻¹ ∂volume :=
          setIntegral_mono_on h2_int htail.1 hS2 fun w hw ↦ by
            have hw0 : w ≠ 0 := fun h0 ↦ by
              change M⁻¹ ≤ |w| at hw; rw [h0, abs_zero] at hw; linarith [inv_pos.mpr hM]
            calc ‖boxKernel1D a M w‖ ^ 2 ≤ (|w|⁻¹) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (norm_boxKernel1D_le_inv a hM hw0) 2
              _ = (w ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      _ = 2 * M := by rw [htail.2, div_inv_eq_mul]
  linarith

private lemma setIntegral_norm_sq_boxKernel1D_abs_ge_le (a : ℝ) {M ρ : ℝ} (hM : 0 < M)
    (hρ : 0 < ρ) :
    ∫ w in {w : ℝ | ρ ≤ |w|}, ‖boxKernel1D a M w‖ ^ 2 ∂volume ≤ 2 / ρ := by
  have htail := setIntegral_inv_sq_abs_ge hρ
  have hS : MeasurableSet {w : ℝ | ρ ≤ |w|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  calc ∫ w in {w : ℝ | ρ ≤ |w|}, ‖boxKernel1D a M w‖ ^ 2 ∂volume
      ≤ ∫ w in {w : ℝ | ρ ≤ |w|}, (w ^ 2)⁻¹ ∂volume :=
        setIntegral_mono_on (integrable_and_integral_norm_sq_boxKernel1D a hM).1.integrableOn
          htail.1 hS fun w hw ↦ by
          have hw0 : w ≠ 0 := fun h0 ↦ by change ρ ≤ |w| at hw; rw [h0, abs_zero] at hw; linarith
          calc ‖boxKernel1D a M w‖ ^ 2 ≤ (|w|⁻¹) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_boxKernel1D_le_inv a hM hw0) 2
            _ = (w ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
    _ = 2 / ρ := htail.2

private def boxKernel (ξ₀ : EuclideanSpace ℝ (Fin d)) (M : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ ξ in icoBox ξ₀ M, expBasisFun ξ z ∂volume

private lemma boxKernel_eq_prod (ξ₀ : EuclideanSpace ℝ (Fin d)) (M : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    boxKernel ξ₀ M z = ∏ i : Fin d, boxKernel1D (ξ₀ i) M (z i) := by
  rw [boxKernel, ← integral_indicator (measurableSet_icoBox ξ₀ M),
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (g := (icoBox ξ₀ M).indicator fun ξ ↦ expBasisFun ξ z)]
  have hprod : (fun v : Fin d → ℝ ↦
      (icoBox ξ₀ M).indicator (fun ξ ↦ expBasisFun ξ z) (WithLp.toLp 2 v)) =
      fun v ↦ ∏ i : Fin d, (Set.Ico (ξ₀ i) (ξ₀ i + M)).indicator
        (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (z i : ℂ))) (v i) := by
    ext v
    by_cases hv : ∀ i, v i ∈ Set.Ico (ξ₀ i) (ξ₀ i + M)
    · have hmem : WithLp.toLp 2 v ∈ icoBox ξ₀ M := hv
      rw [Set.indicator_of_mem hmem, expBasisFun_eq_exp, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct]
      simp only [star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
        Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hv i)]; congr 1; ring
    · have hnot : WithLp.toLp 2 v ∉ icoBox ξ₀ M := hv
      rw [Set.indicator_of_notMem hnot]
      push Not at hv; obtain ⟨i, hi⟩ := hv
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hprod, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_indicator measurableSet_Ico]; rfl

private lemma continuous_boxKernel (ξ₀ : EuclideanSpace ℝ (Fin d)) (M : ℝ) :
    Continuous (boxKernel ξ₀ M) := by
  rw [show boxKernel ξ₀ M = fun z ↦ ∏ i : Fin d, boxKernel1D (ξ₀ i) M (z i) from
    funext (boxKernel_eq_prod ξ₀ M)]
  have h1 : ∀ i : Fin d,
      Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ boxKernel1D (ξ₀ i) M (z i)) :=
    fun i ↦ (continuous_boxKernel1D (ξ₀ i) M).comp (EuclideanSpace.proj i).continuous
  fun_prop

private lemma norm_boxKernel_le (ξ₀ : EuclideanSpace ℝ (Fin d)) {M : ℝ} (hM : 0 < M)
    (z : EuclideanSpace ℝ (Fin d)) : ‖boxKernel ξ₀ M z‖ ≤ M ^ d := by
  rw [boxKernel_eq_prod, norm_prod]
  have hle : (∏ i : Fin d, ‖boxKernel1D (ξ₀ i) M (z i)‖) ≤ ∏ _i : Fin d, M :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_boxKernel1D_le (ξ₀ i) hM (z i)
  simpa using hle

private lemma coeFn_freqProjLp_boxExpLp (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) {L M : ℝ}
    (hL : 0 < L) (hM : 0 < M) (n : Fin d → ℤ) :
    (⇑(freqProjLp (icoBox ξ₀ M) (measurableSet_icoBox ξ₀ M) (boxExpLp x₀ hL n)) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun y ↦ ∫ x in icoBox x₀ L, boxExpFun x₀ L n x * boxKernel ξ₀ M (y - x) ∂volume := by
  have hE := measurableSet_icoBox x₀ L
  have hF := measurableSet_icoBox ξ₀ M
  let ψ : EuclideanSpace ℝ (Fin d) → ℂ := (icoBox ξ₀ M).indicator (𝓕 (boxExpFun x₀ L n))
  have hψ_cont : Continuous (𝓕 (boxExpFun x₀ L n)) :=
    (integrable_boxExpFun x₀ hL n).continuous_fourier
  have hψ_bound : ∀ ξ, ‖𝓕 (boxExpFun x₀ L n) ξ‖ ≤ L ^ ((d : ℝ) / 2) := fun ξ ↦ by
    have h1 := VectorFourier.norm_fourierIntegral_le_integral_norm
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (L := innerₗ (EuclideanSpace ℝ (Fin d))) (f := boxExpFun x₀ L n) (w := ξ) Real.fourierChar
    have h2 : ∫ x, ‖boxExpFun x₀ L n x‖ ∂volume = L ^ ((d : ℝ) / 2) := by
      rw [show (fun x ↦ ‖boxExpFun x₀ L n x‖) =
          (icoBox x₀ L).indicator (fun _ ↦ L ^ (-(d : ℝ) / 2)) from funext fun x ↦ by
            by_cases hx : x ∈ icoBox x₀ L
            · simp [boxExpFun, hx, norm_expBasisFun, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
            · simp [boxExpFun, hx],
        integral_indicator hE, setIntegral_const, smul_eq_mul, Measure.real,
        volume_icoBox x₀ hL, ENNReal.toReal_ofReal (pow_nonneg hL.le d),
        ← Real.rpow_natCast L d, ← Real.rpow_add hL]
      congr 1; ring
    exact h1.trans_eq h2
  have hψ1 : Integrable ψ volume :=
    ((integrableOn_const (C := L ^ ((d : ℝ) / 2))
      (by rw [volume_icoBox ξ₀ hM]; exact ENNReal.ofReal_lt_top.ne)).integrable_indicator
      hF).mono' (hψ_cont.aestronglyMeasurable.indicator hF) (.of_forall fun ξ ↦ by
        by_cases hξ : ξ ∈ icoBox ξ₀ M
        · simpa [ψ, hξ] using hψ_bound ξ
        · simp [ψ, hξ])
  have hψ2 : MemLp ψ 2 volume :=
    ((Lp.memLp (indicatorConstLp 2 hF
        (by rw [volume_icoBox ξ₀ hM]; exact ENNReal.ofReal_ne_top)
        ((L ^ ((d : ℝ) / 2) : ℝ) : ℂ))).ae_eq indicatorConstLp_coeFn).mono
      (hψ_cont.aestronglyMeasurable.indicator hF) (.of_forall fun ξ ↦ by
        by_cases hξ : ξ ∈ icoBox ξ₀ M
        · simpa [ψ, hξ, abs_of_nonneg (Real.rpow_nonneg hL.le _)] using hψ_bound ξ
        · simp [ψ, hξ])
  have hproj_eq : projLp (icoBox ξ₀ M) hF
      (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (boxExpLp x₀ hL n)) = hψ2.toLp ψ := by
    apply Lp.ext
    filter_upwards [coeFn_projLp (icoBox ξ₀ M) hF _,
      (integrable_boxExpFun x₀ hL n).coeFn_fourier_toLp (memLp_boxExpFun x₀ hL n),
      hψ2.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h3]
    by_cases hξ : ξ ∈ icoBox ξ₀ M
    · simp only [Set.indicator_of_mem hξ, ψ]; exact h2
    · simp [hξ, ψ]
  rw [freqProjLp_apply, hproj_eq]
  refine (coeFn_fourierInv_toLp hψ1 hψ2).trans (.of_forall fun y ↦ ?_)
  rw [Real.fourierInv_eq']
  have hswap : (∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) • ψ ξ ∂volume) =
      ∫ ξ in icoBox ξ₀ M, ∫ x in icoBox x₀ L,
        expBasisFun ξ (y - x) * boxExpFun x₀ L n x ∂volume ∂volume := by
    rw [show (fun ξ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, y⟫_ℝ) * Complex.I) • ψ ξ) =
        (icoBox ξ₀ M).indicator fun ξ ↦
          expBasisFun ξ y * 𝓕 (boxExpFun x₀ L n) ξ from funext fun ξ ↦ by
        by_cases hξ : ξ ∈ icoBox ξ₀ M
        · simp only [ψ, Set.indicator_of_mem hξ, smul_eq_mul, expBasisFun_eq_exp]
          congr 2; push_cast; ring
        · simp [ψ, hξ],
      integral_indicator hF]
    refine setIntegral_congr_fun hF fun ξ _ ↦ ?_
    rw [Real.fourier_eq', ← integral_const_mul, ← integral_indicator hE]
    congr 1; ext x
    by_cases hx : x ∈ icoBox x₀ L
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, ← mul_assoc]
      congr 1
      rw [expBasisFun_eq_exp, expBasisFun_eq_exp, ← Complex.exp_add, inner_sub_right,
        real_inner_comm x ξ]
      congr 1; push_cast; ring
    · simp [boxExpFun, hx]
  rw [hswap]
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (icoBox x₀ L)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_icoBox x₀ hL]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (icoBox ξ₀ M)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_icoBox ξ₀ hM]; exact ENNReal.ofReal_lt_top⟩
  have hfub : Integrable (Function.uncurry fun ξ x ↦ expBasisFun ξ (y - x) * boxExpFun x₀ L n x)
      (((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (icoBox ξ₀ M)).prod
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (icoBox x₀ L))) := by
    refine (integrable_const (L ^ (-(d : ℝ) / 2))).mono' ?_ (.of_forall fun p ↦ ?_)
    · have hm1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          expBasisFun p.1 (y - p.2)) := by
        simp_rw [expBasisFun_eq_exp]; fun_prop
      exact hm1.aestronglyMeasurable.mul
        ((memLp_boxExpFun x₀ hL n).aestronglyMeasurable.restrict.comp_snd)
    · rw [Function.uncurry_apply_pair, norm_mul, norm_expBasisFun, one_mul]
      by_cases hx : p.2 ∈ icoBox x₀ L
      · simp [boxExpFun, hx, norm_expBasisFun, abs_of_nonneg (Real.rpow_nonneg hL.le _)]
      · simp [boxExpFun, hx, Real.rpow_nonneg hL.le]
  rw [integral_integral_swap hfub]
  refine setIntegral_congr_fun hE fun x _ ↦ ?_
  rw [boxKernel, ← integral_const_mul]
  refine setIntegral_congr_fun hF fun ξ _ ↦ mul_comm _ _

private lemma tsum_ofReal_norm_boxKernel_integral_sq (x₀ ξ₀ y : EuclideanSpace ℝ (Fin d))
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    ∑' n : Fin d → ℤ, ENNReal.ofReal
      (‖∫ x in icoBox x₀ L, boxExpFun x₀ L n x * boxKernel ξ₀ M (y - x) ∂volume‖ ^ 2) =
    ∫⁻ x in icoBox x₀ L, ENNReal.ofReal (‖boxKernel ξ₀ M (y - x)‖ ^ 2) ∂volume := by
  have hE := measurableSet_icoBox x₀ L
  have hk_mem : MemLp ((icoBox x₀ L).indicator fun x ↦ star (boxKernel ξ₀ M (y - x))) 2 volume :=
    ((Lp.memLp (indicatorConstLp 2 hE (by rw [volume_icoBox x₀ hL]; exact ENNReal.ofReal_ne_top)
        ((M ^ d : ℝ) : ℂ))).ae_eq indicatorConstLp_coeFn).mono
      ((((continuous_boxKernel ξ₀ M).comp (continuous_const.sub continuous_id)).star)
        |>.aestronglyMeasurable.indicator hE)
      (.of_forall fun x ↦ by
        by_cases hx : x ∈ icoBox x₀ L
        · simpa [hx, abs_of_pos hM] using norm_boxKernel_le ξ₀ hM (y - x)
        · simp [hx])
  let ky : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hk_mem.toLp _
  have hinner : ∀ n : Fin d → ℤ,
      ‖∫ x in icoBox x₀ L, boxExpFun x₀ L n x * boxKernel ξ₀ M (y - x) ∂volume‖ ^ 2 =
        ‖⟪boxExpLp x₀ hL n, ky⟫_ℂ‖ ^ 2 := fun n ↦ by
    have hconj : star (∫ x in icoBox x₀ L, boxExpFun x₀ L n x * boxKernel ξ₀ M (y - x) ∂volume) =
        ⟪boxExpLp x₀ hL n, ky⟫_ℂ := by
      rw [← integral_indicator hE, L2.inner_def, Complex.star_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_boxExpFun x₀ hL n).coeFn_toLp, hk_mem.coeFn_toLp] with x h1 h2
      rw [show (boxExpLp x₀ hL n : EuclideanSpace ℝ (Fin d) → ℂ) x = boxExpFun x₀ L n x from h1,
        show (ky : EuclideanSpace ℝ (Fin d) → ℂ) x =
          (icoBox x₀ L).indicator (fun x ↦ star (boxKernel ξ₀ M (y - x))) x from h2,
        RCLike.inner_apply]
      by_cases hx : x ∈ icoBox x₀ L
      · simp [hx, map_mul, mul_comm]
      · simp [boxExpFun, hx]
    rw [← norm_star, hconj]
  have hp := hasSum_sq_norm_inner_boxExpLp x₀ hL ky
  simp_rw [hinner]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hp.summable, hp.tsum_eq,
    norm_projLp_sq, ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp ky).norm.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hk_mem.coeFn_toLp, ae_restrict_mem hE] with x hx hxm
  rw [show (ky : EuclideanSpace ℝ (Fin d) → ℂ) x =
    (icoBox x₀ L).indicator (fun x ↦ star (boxKernel ξ₀ M (y - x))) x from hx,
    Set.indicator_of_mem hxm, norm_star]

/-- Hilbert–Schmidt box-kernel tail bound for the complement of a `ρ`-enlarged box. -/
theorem tsum_ofReal_norm_projLp_freqProjLp_compl_le {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
    (x₀ ξ₀ : EuclideanSpace ℝ (Fin d)) {L M ρ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) :
    let E' := icoBox (x₀ - WithLp.toLp 2 fun _ : Fin d ↦ ρ) (L + 2 * ρ)
    ∑' i : ι, ENNReal.ofReal
        (‖projLp (icoBox x₀ L) (measurableSet_icoBox x₀ L)
          (freqProjLp (icoBox ξ₀ M) (measurableSet_icoBox ξ₀ M)
            (projLp E'ᶜ (measurableSet_icoBox _ _).compl (b i)))‖ ^ 2) ≤
      ENNReal.ofReal (L ^ d * ((d : ℝ) * (2 / ρ) * (4 * M) ^ (d - 1))) := by
  intro E'
  have hE := measurableSet_icoBox x₀ L
  have hF := measurableSet_icoBox ξ₀ M
  have hE'c : MeasurableSet E'ᶜ := (measurableSet_icoBox _ _).compl
  let B := (freqProjLp (icoBox ξ₀ M) hF).comp (projLp E'ᶜ hE'c)
  have hBadj : B.adjoint = (projLp E'ᶜ hE'c).comp (freqProjLp (icoBox ξ₀ M) hF) := by
    rw [ContinuousLinearMap.adjoint_comp, projLp_adjoint, freqProjLp_adjoint]
  change ∑' i : ι, ENNReal.ofReal (‖projLp (icoBox x₀ L) hE (B (b i))‖ ^ 2) ≤ _
  rw [tsum_ofReal_norm_projLp_comp_sq b x₀ hL B, hBadj]
  have hterm : ∀ n : Fin d → ℤ,
      ENNReal.ofReal (‖projLp E'ᶜ hE'c (freqProjLp (icoBox ξ₀ M) hF (boxExpLp x₀ hL n))‖ ^ 2) =
      ∫⁻ y in E'ᶜ, ENNReal.ofReal
        (‖∫ x in icoBox x₀ L, boxExpFun x₀ L n x * boxKernel ξ₀ M (y - x) ∂volume‖ ^ 2) ∂volume :=
    fun n ↦ by
      rw [norm_projLp_sq, ofReal_integral_eq_lintegral_ofReal
        (Lp.memLp _).norm.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr_ae (ae_restrict_of_ae
        ((coeFn_freqProjLp_boxExpLp x₀ ξ₀ hL hM n).mono fun y hy ↦ by dsimp only; rw [hy]))
  simp_rw [ContinuousLinearMap.comp_apply, hterm]
  have hmeas_int : ∀ n : Fin d → ℤ,
      AEMeasurable (fun y ↦ ENNReal.ofReal
        (‖∫ x in icoBox x₀ L, boxExpFun x₀ L n x * boxKernel ξ₀ M (y - x) ∂volume‖ ^ 2))
        (volume.restrict E'ᶜ) := fun n ↦
    ((Lp.aestronglyMeasurable (freqProjLp (icoBox ξ₀ M) hF (boxExpLp x₀ hL n))).norm.pow
      2).restrict.aemeasurable.ennreal_ofReal.congr
      (ae_restrict_of_ae ((coeFn_freqProjLp_boxExpLp x₀ ξ₀ hL hM n).mono fun y hy ↦ by
        simp only [Pi.pow_apply, hy]))
  rw [← lintegral_tsum hmeas_int]
  simp_rw [tsum_ofReal_norm_boxKernel_integral_sq x₀ ξ₀ _ hL hM]
  have hmeas_K : AEMeasurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (‖boxKernel ξ₀ M (p.1 - p.2)‖ ^ 2))
      ((volume.restrict E'ᶜ).prod (volume.restrict (icoBox x₀ L))) := by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖boxKernel ξ₀ M (p.1 - p.2)‖ ^ 2) := by
      have := continuous_boxKernel ξ₀ M; fun_prop
    exact hc.measurable.ennreal_ofReal.aemeasurable
  rw [lintegral_lintegral_swap hmeas_K]
  have hslice : ∀ x ∈ icoBox x₀ L,
      ∫⁻ y in E'ᶜ, ENNReal.ofReal (‖boxKernel ξ₀ M (y - x)‖ ^ 2) ∂volume ≤
        ENNReal.ofReal ((d : ℝ) * (2 / ρ) * (4 * M) ^ (d - 1)) := fun x hx ↦ by
    have hsub : E'ᶜ ⊆ (· - x) ⁻¹' (⋃ j : Fin d, {z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|}) := by
      intro y hy; rw [Set.mem_preimage, Set.mem_iUnion]
      by_contra hnot; push Not at hnot
      apply hy; intro i
      have hxi := hx i
      have hi : |y i - x i| < ρ := by simpa [PiLp.sub_apply] using hnot i
      simp only [PiLp.sub_apply, Set.mem_Ico] at hxi ⊢
      have habs := abs_lt.mp hi
      exact ⟨by linarith [hxi.1, habs.1], by linarith [hxi.2, habs.2]⟩
    calc ∫⁻ y in E'ᶜ, ENNReal.ofReal (‖boxKernel ξ₀ M (y - x)‖ ^ 2) ∂volume
        ≤ ∫⁻ y in (· - x) ⁻¹' (⋃ j : Fin d, {z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|}),
            ENNReal.ofReal (‖boxKernel ξ₀ M (y - x)‖ ^ 2) ∂volume :=
          lintegral_mono_set hsub
      _ = ∫⁻ z in ⋃ j : Fin d, {z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|},
            ENNReal.ofReal (‖boxKernel ξ₀ M z‖ ^ 2) ∂volume :=
          (measurePreserving_sub_right volume x).setLIntegral_comp_preimage_emb
            (measurableEmbedding_subRight x) (fun z ↦ ENNReal.ofReal (‖boxKernel ξ₀ M z‖ ^ 2)) _
      _ ≤ ∑ j : Fin d, ∫⁻ z in {z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|},
            ENNReal.ofReal (‖boxKernel ξ₀ M z‖ ^ 2) ∂volume :=
          (lintegral_iUnion_le _ _).trans_eq (tsum_fintype _)
      _ ≤ ∑ _j : Fin d, ENNReal.ofReal ((2 / ρ) * (4 * M) ^ (d - 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let fj : (i : Fin d) → ℝ → ℝ := fun i w ↦
            if i = j then ({t : ℝ | ρ ≤ |t|}).indicator (fun t ↦ ‖boxKernel1D (ξ₀ i) M t‖ ^ 2) w
            else ‖boxKernel1D (ξ₀ i) M w‖ ^ 2
          have hfj_int : ∀ i : Fin d, Integrable (fj i) volume := fun i ↦ by
            by_cases hij : i = j
            · simp only [fj, hij, ↓reduceIte]
              exact (integrable_and_integral_norm_sq_boxKernel1D (ξ₀ j) hM).1.indicator
                (isClosed_le continuous_const continuous_abs).measurableSet
            · simp only [fj, hij, ↓reduceIte]
              exact (integrable_and_integral_norm_sq_boxKernel1D (ξ₀ i) hM).1
          have hprod_int : Integrable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, fj i (v i)) volume :=
            Integrable.fintype_prod_dep hfj_int
          have heq_ind : ({z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|}).indicator
              (fun z ↦ ‖boxKernel ξ₀ M z‖ ^ 2) = fun z ↦ ∏ i : Fin d, fj i (z i) := by
            ext z
            by_cases hz : ρ ≤ |z j|
            · rw [Set.indicator_of_mem hz, boxKernel_eq_prod, norm_prod, ← Finset.prod_pow]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              by_cases hij : i = j
              · subst hij; simp [fj, hz]
              · simp [fj, hij]
            · rw [Set.indicator_of_notMem hz]
              exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [fj, hz])).symm
          have hmeas_j : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|} :=
            (isClosed_le continuous_const
              (continuous_abs.comp (EuclideanSpace.proj j).continuous)).measurableSet
          have hint_j : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖boxKernel ξ₀ M z‖ ^ 2)
              {z : EuclideanSpace ℝ (Fin d) | ρ ≤ |z j|} volume := by
            rw [← integrable_indicator_iff hmeas_j, heq_ind]
            exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
              (Fin d)).integrable_comp_emb
              (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding |>.mpr hprod_int
          rw [← ofReal_integral_eq_lintegral_ofReal hint_j (.of_forall fun _ ↦ sq_nonneg _),
            ← integral_indicator hmeas_j, heq_ind,
            ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
              (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
              (g := fun z : EuclideanSpace ℝ (Fin d) ↦ ∏ i : Fin d, fj i (z i))]
          rw [integral_fintype_prod_volume_eq_prod]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          have hj_le : ∫ w : ℝ, fj j w ∂volume ≤ 2 / ρ := by
            simp only [fj, ↓reduceIte,
              integral_indicator (isClosed_le continuous_const continuous_abs).measurableSet]
            exact setIntegral_norm_sq_boxKernel1D_abs_ge_le (ξ₀ j) hM hρ
          have hfj_nn : ∀ i : Fin d, 0 ≤ ∫ w : ℝ, fj i w ∂volume := fun i ↦
            integral_nonneg fun w ↦ by
              by_cases hij : i = j
              · simp only [fj, hij, ↓reduceIte]
                exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
              · simp only [fj, hij, ↓reduceIte]; exact sq_nonneg _
          have hrest_le : (∏ i ∈ Finset.univ.erase j, ∫ w : ℝ, fj i w ∂volume) ≤
              (4 * M) ^ (d - 1) := by
            calc ∏ i ∈ Finset.univ.erase j, ∫ w : ℝ, fj i w ∂volume
                ≤ ∏ _i ∈ Finset.univ.erase j, (4 * M) :=
                  Finset.prod_le_prod₀ (fun i _ ↦ hfj_nn i) fun i hi ↦ by
                    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
                    simp only [fj, hij, ↓reduceIte]
                    exact (integrable_and_integral_norm_sq_boxKernel1D (ξ₀ i) hM).2
              _ = (4 * M) ^ (d - 1) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
                    Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul hj_le hrest_le (Finset.prod_nonneg fun i _ ↦ hfj_nn i) (by positivity)
      _ = ENNReal.ofReal ((d : ℝ) * (2 / ρ) * (4 * M) ^ (d - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_assoc]
  calc ∫⁻ x in icoBox x₀ L,
          ∫⁻ y in E'ᶜ, ENNReal.ofReal (‖boxKernel ξ₀ M (y - x)‖ ^ 2) ∂volume ∂volume
      ≤ ∫⁻ _ in icoBox x₀ L, ENNReal.ofReal ((d : ℝ) * (2 / ρ) * (4 * M) ^ (d - 1)) ∂volume :=
        setLIntegral_mono' hE hslice
    _ = ENNReal.ofReal (L ^ d * ((d : ℝ) * (2 / ρ) * (4 * M) ^ (d - 1))) := by
        rw [setLIntegral_const, volume_icoBox x₀ hL, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Uniform finite cardinality bound `(A ∩ closedBox x r).ncard ≤ K * (r + 1)^d` from a unit-cube
cardinality bound `K`. -/
theorem ncard_closedBox_le {A : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (A ∩ closedBox x r).Finite ∧ ((A ∩ closedBox x r).ncard : ℝ) ≤ (K : ℝ) * (r + 1) ^ d := by
  let N := ⌊r⌋₊ + 1
  let cell : (Fin d → Fin N) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun k ↦ A ∩ closedBox (x + WithLp.toLp 2 fun i ↦ ((k i : ℕ) : ℝ)) 1
  have hcov : A ∩ closedBox x r ⊆ ⋃ k : Fin d → Fin N, cell k := by
    rintro y ⟨hyA, hyB⟩
    refine Set.mem_iUnion.mpr ⟨fun i ↦
      ⟨⌊y i - x i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hyB i).2]))⟩, hyA, fun i ↦ ?_⟩
    have hnn : 0 ≤ y i - x i := sub_nonneg.mpr (hyB i).1
    simp only [PiLp.add_apply, Set.mem_Icc]
    exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (y i - x i)]⟩
  have hfin_c : ∀ k, (cell k).Finite := fun k ↦ (hK _).1
  have hfin_u : (⋃ k : Fin d → Fin N, cell k).Finite := Set.finite_iUnion hfin_c
  have hfin : (A ∩ closedBox x r).Finite := hfin_u.subset hcov
  refine ⟨hfin, ?_⟩
  have hcard : (A ∩ closedBox x r).ncard ≤ N ^ d * K := by
    have h1 := Set.ncard_le_ncard hcov hfin_u
    have h2 : (⋃ k : Fin d → Fin N, cell k).ncard ≤ ∑ k : Fin d → Fin N, (cell k).ncard := by
      classical
      rw [Set.ncard_eq_toFinset_card _ hfin_u]
      have heq : hfin_u.toFinset =
          Finset.univ.biUnion fun k : Fin d → Fin N ↦ (hfin_c k).toFinset := by
        ext y; simp
      rw [heq]
      exact Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun k _ ↦
        (Set.ncard_eq_toFinset_card (cell k) (hfin_c k)).symm)
    calc (A ∩ closedBox x r).ncard ≤ ∑ k : Fin d → Fin N, (cell k).ncard := h1.trans h2
      _ ≤ ∑ _k : Fin d → Fin N, K := Finset.sum_le_sum fun k _ ↦ (hK _).2
      _ = N ^ d * K := by simp [smul_eq_mul]
  have hN : (N : ℝ) ≤ r + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.floor_le hr]
  calc ((A ∩ closedBox x r).ncard : ℝ) ≤ ((N ^ d * K : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (K : ℝ) * (N : ℝ) ^ d := by push_cast; ring
    _ ≤ (K : ℝ) * (r + 1) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hN d) (Nat.cast_nonneg K)

/-- Boundary shell cardinality bound `(A ∩ closedBox x r).ncard - (A ∩ closedBox x (r - 1)).ncard
≤ d * K * (r + 1)^(d - 1)` for `r ≥ 1`. -/
theorem ncard_closedBox_sub_le {A : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 1 ≤ r) :
    ((A ∩ closedBox x r).ncard : ℝ) - ((A ∩ closedBox x (r - 1)).ncard : ℝ) ≤
      (d : ℝ) * (K : ℝ) * (r + 1) ^ (d - 1) := by
  let N := ⌊r⌋₊ + 1
  let slab (j : Fin d) (k : {i : Fin d // i ≠ j} → Fin N) : Set (EuclideanSpace ℝ (Fin d)) :=
    A ∩ closedBox
      (x + WithLp.toLp 2 fun i ↦ if h : i = j then r - 1 else ((k ⟨i, h⟩ : ℕ) : ℝ)) 1
  have hcov : A ∩ closedBox x r ⊆ (A ∩ closedBox x (r - 1)) ∪
      ⋃ j : Fin d, ⋃ k : {i : Fin d // i ≠ j} → Fin N, slab j k := by
    rintro y ⟨hyA, hyB⟩
    by_cases hsm : y ∈ closedBox x (r - 1)
    · exact Or.inl ⟨hyA, hsm⟩
    · right
      have hex : ∃ j : Fin d, x j + (r - 1) < y j := by
        by_contra hall; push Not at hall
        exact hsm fun i ↦ ⟨(hyB i).1, hall i⟩
      obtain ⟨j, hj⟩ := hex
      refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨fun i ↦
        ⟨⌊y i.1 - x i.1⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hyB i.1).2]))⟩,
        hyA, fun i ↦ ?_⟩⟩
      simp only [PiLp.add_apply, Set.mem_Icc]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte]
        exact ⟨le_of_lt hj, by linarith [(hyB i).2]⟩
      · simp only [hij, ↓reduceDIte]
        have hnn : 0 ≤ y i - x i := sub_nonneg.mpr (hyB i).1
        exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (y i - x i)]⟩
  have hfin_s : (A ∩ closedBox x (r - 1)).Finite := (ncard_closedBox_le hK x (by linarith)).1
  have hfin_sl : ∀ j k, (slab j k).Finite := fun j k ↦ (hK _).1
  have hfin_u : (⋃ j : Fin d, ⋃ k : {i : Fin d // i ≠ j} → Fin N, slab j k).Finite :=
    Set.finite_iUnion fun j ↦ Set.finite_iUnion fun k ↦ hfin_sl j k
  have hcard_u : (⋃ j : Fin d, ⋃ k : {i : Fin d // i ≠ j} → Fin N, slab j k).ncard ≤
      d * (N ^ (d - 1) * K) := by
    classical
    rw [Set.ncard_eq_toFinset_card _ hfin_u]
    have heq : hfin_u.toFinset = Finset.univ.biUnion fun j : Fin d ↦
        Finset.univ.biUnion fun k : {i : Fin d // i ≠ j} → Fin N ↦ (hfin_sl j k).toFinset := by
      ext y; simp
    rw [heq]
    calc (Finset.univ.biUnion fun j : Fin d ↦
            Finset.univ.biUnion fun k : {i : Fin d // i ≠ j} → Fin N ↦ (hfin_sl j k).toFinset).card
        ≤ ∑ j : Fin d, (Finset.univ.biUnion fun k : {i : Fin d // i ≠ j} → Fin N ↦
            (hfin_sl j k).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ j : Fin d, ∑ k : {i : Fin d // i ≠ j} → Fin N, (hfin_sl j k).toFinset.card :=
          Finset.sum_le_sum fun j _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ j : Fin d, ∑ _k : {i : Fin d // i ≠ j} → Fin N, K :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
            rw [← Set.ncard_eq_toFinset_card (slab j k) (hfin_sl j k)]; exact (hK _).2
      _ = d * (N ^ (d - 1) * K) := by
          simp [Fintype.card_subtype_compl, smul_eq_mul]
  have htot : (A ∩ closedBox x r).ncard ≤ (A ∩ closedBox x (r - 1)).ncard + d * (N ^ (d - 1) * K) :=
    (Set.ncard_le_ncard hcov (hfin_s.union hfin_u)).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left hcard_u _))
  have hN : (N : ℝ) ≤ r + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ r)]
  have htotR : ((A ∩ closedBox x r).ncard : ℝ) ≤
      ((A ∩ closedBox x (r - 1)).ncard : ℝ) + (d : ℝ) * (K : ℝ) * (N : ℝ) ^ (d - 1) := by
    have h := Nat.cast_le (α := ℝ).mpr htot
    push_cast at h; linarith
  have hpow : (d : ℝ) * (K : ℝ) * (N : ℝ) ^ (d - 1) ≤ (d : ℝ) * (K : ℝ) * (r + 1) ^ (d - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg N) hN (d - 1)) (by positivity)
  linarith

/-- Overlap-counting bound for shifted spatial cutoff norms `‖P_{-a +ᵥ E} h‖²` summed over `a ∈ A'`
when all shifted boxes lie inside `W`. -/
theorem tsum_ofReal_norm_projLp_vadd_le {A A' : Set (EuclideanSpace ℝ (Fin d))} {K : ℕ}
    (hA : A.Countable) (hsub : A' ⊆ A)
    (hK : ∀ x, (A ∩ closedBox x 1).Finite ∧ (A ∩ closedBox x 1).ncard ≤ K)
    (x₀ : EuclideanSpace ℝ (Fin d)) {L : ℝ} (hL : 0 < L)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : MeasurableSet W)
    (hcover : ∀ a ∈ A', (-a) +ᵥ icoBox x₀ L ⊆ W)
    (h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∑' a : ↥A', ENNReal.ofReal
        (‖projLp ((-a.1) +ᵥ icoBox x₀ L) ((measurableSet_icoBox x₀ L).const_vadd (-a.1)) h‖ ^ 2) ≤
      ENNReal.ofReal ((K : ℝ) * (L + 1) ^ d * ‖projLp W hW h‖ ^ 2) := by
  have : Countable ↥A' := (hA.mono hsub).to_subtype
  let φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖h y‖ ^ 2)
  have hφ_meas : AEMeasurable φ (volume.restrict W) :=
    ((Lp.aestronglyMeasurable h).norm.pow 2).restrict.aemeasurable.ennreal_ofReal
  have hterm : ∀ a : ↥A', ENNReal.ofReal
      (‖projLp ((-a.1) +ᵥ icoBox x₀ L) ((measurableSet_icoBox x₀ L).const_vadd (-a.1)) h‖ ^ 2) =
      ∫⁻ y in W, ((-a.1) +ᵥ icoBox x₀ L).indicator φ y ∂volume := fun a ↦ by
    have hm := (measurableSet_icoBox x₀ L).const_vadd (-a.1)
    rw [norm_projLp_sq, ofReal_integral_eq_lintegral_ofReal
      (Lp.memLp h).norm.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_indicator hm, Measure.restrict_restrict hm,
      Set.inter_eq_self_of_subset_left (hcover a.1 a.2)]
  simp_rw [hterm]
  rw [← lintegral_tsum (f := fun a : ↥A' ↦ ((-a.1) +ᵥ icoBox x₀ L).indicator φ)
    fun a ↦ hφ_meas.indicator ((measurableSet_icoBox x₀ L).const_vadd (-a.1))]
  have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
      ∑' a : ↥A', ((-a.1) +ᵥ icoBox x₀ L).indicator φ y ≤
        ENNReal.ofReal ((K : ℝ) * (L + 1) ^ d) * φ y := fun y ↦ by
    have hbox := ncard_closedBox_le hK (x₀ - y) hL.le
    let S_y : Finset ↥A' := (hbox.1.preimage Subtype.val_injective.injOn).toFinset
    have hsupp : ∀ a : ↥A', a ∉ S_y → ((-a.1) +ᵥ icoBox x₀ L).indicator φ y = 0 := fun a ha ↦ by
      refine Set.indicator_of_notMem (fun hym ↦ ha ?_) _
      rw [Set.Finite.mem_toFinset]
      refine ⟨hsub a.2, fun i ↦ ?_⟩
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hym
      have hi := hym i
      simp only [PiLp.add_apply, PiLp.sub_apply, Set.mem_Ico, Set.mem_Icc] at hi ⊢
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    rw [tsum_eq_sum hsupp]
    calc ∑ a ∈ S_y, ((-a.1) +ᵥ icoBox x₀ L).indicator φ y
        ≤ ∑ _a ∈ S_y, φ y :=
          Finset.sum_le_sum fun a _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) y
      _ = (S_y.card : ℝ≥0∞) * φ y := by simp
      _ ≤ ENNReal.ofReal ((K : ℝ) * (L + 1) ^ d) * φ y := by
          gcongr
          have hle_nat : S_y.card ≤ (A ∩ closedBox (x₀ - y) L).ncard := by
            rw [Set.ncard_eq_toFinset_card _ hbox.1]
            exact Finset.card_le_card_of_injOn Subtype.val
              (fun a ha ↦ hbox.1.mem_toFinset.mpr
                ((hbox.1.preimage Subtype.val_injective.injOn).mem_toFinset.mp ha))
              (fun _ _ _ _ heq ↦ Subtype.ext heq)
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal ((Nat.cast_le.mpr hle_nat).trans hbox.2)
  calc ∫⁻ y in W, ∑' a : ↥A', ((-a.1) +ᵥ icoBox x₀ L).indicator φ y ∂volume
      ≤ ∫⁻ y in W, ENNReal.ofReal ((K : ℝ) * (L + 1) ^ d) * φ y ∂volume := lintegral_mono hpt
    _ = ENNReal.ofReal ((K : ℝ) * (L + 1) ^ d) * ∫⁻ y in W, φ y ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal ((K : ℝ) * (L + 1) ^ d * ‖projLp W hW h‖ ^ 2) := by
        rw [norm_projLp_sq, ← ofReal_integral_eq_lintegral_ofReal
          (Lp.memLp h).norm.integrable_sq.integrableOn (.of_forall fun _ ↦ sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]

/-- Tail decay of `‖projLp (icoBox (-ρ) (2ρ))ᶜ f‖ → 0` as `ρ → ∞` for `f ∈ L²(ℝᵈ, ℂ)`. -/
theorem tendsto_norm_projLp_compl_icoBox
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun ρ : ℝ ↦
      ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
        (measurableSet_icoBox _ _).compl f‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun ρ : ℝ ↦
      ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
        (measurableSet_icoBox _ _).compl f‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun ρ : ℝ ↦
        ‖projLp (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ
          (measurableSet_icoBox _ _).compl f‖ ^ 2) =
        fun ρ : ℝ ↦ ∫ x, (icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ))ᶜ.indicator
          (fun x ↦ ‖f x‖ ^ 2) x ∂volume := funext fun ρ ↦ by
      rw [norm_projLp_sq, integral_indicator (measurableSet_icoBox _ _).compl]
    rw [heq, ← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ ^ 2)
      (.of_forall fun ρ ↦ ((Lp.aestronglyMeasurable f).norm.pow 2).indicator
        (measurableSet_icoBox _ _).compl)
      (.of_forall fun ρ ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
        exact Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) x)
      (Lp.memLp f).norm.integrable_sq (.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (‖x‖ + 1)] with ρ hρ
    have hmem : x ∈ icoBox (WithLp.toLp 2 fun _ ↦ -ρ) (2 * ρ) := fun i ↦ by
      have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have habs := abs_le.mp hi
      simp only [Set.mem_Ico]
      exact ⟨by linarith, by linarith⟩
    exact (Set.indicator_of_notMem (by simp [hmem]) _).symm
  have hrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt

/-- Splits an `ℝ≥0∞`-valued `tsum` across a predicate `p`. -/
theorem tsum_split_pred {α : Type*} (p : α → Prop) (f : α → ℝ≥0∞) :
    ∑' a, f a = (∑' a : {a // p a}, f a.1) + ∑' a : {a // ¬ p a}, f a.1 := by
  classical
  rw [← Equiv.tsum_eq (Equiv.sumCompl p) f]
  exact (CompleteLattice.summable (f := fun a : {a // p a} ↦ f a.1)).tsum_sum
    (CompleteLattice.summable (f := fun a : {a // ¬ p a} ↦ f a.1))

end Gabor
