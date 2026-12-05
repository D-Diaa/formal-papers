module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.UnifTight
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Pego's $L^2$ Compactness Criterion via the Fourier Transform

On a finite-dimensional real inner product space `E` equipped with Lebesgue measure `volume`,
intertwining `Measure.translateLp volume 2 y` with unitary character modulation `Lp.modulateLp y`
under Mathlib's Plancherel transform `𝓕 = Lp.fourierTransformₗᵢ E ℂ` yields R. L. Pego's $L^2$
compactness theorems (*Proc. Amer. Math. Soc.* 95 (1985), 252–254, Theorems 1–3).

## Main declarations

* `MeasureTheory.Lp.modulateLp`, `MeasureTheory.Lp.coeFn_modulateLp`,
  `MeasureTheory.Lp.fourier_translateLp`, `MeasureTheory.Lp.translateLp_fourier`,
  `MeasureTheory.Lp.fourier_modulateLp`, `MeasureTheory.Lp.fourier_fourier`,
  `MeasureTheory.Lp.integral_norm_translate_sub_sq`,
  `MeasureTheory.Lp.norm_translateLp_sub_sq_eq_integral_fourier`,
  `MeasureTheory.Lp.integral_norm_translate_sub_sq_eq_integral_fourier`,
  `MeasureTheory.HasUniformL2TailDecay`, `MeasureTheory.IsUniformlyL2Equicontinuous`,
  `MeasureTheory.HasUniformL2TailDecay.unifTight`,
  `MeasureTheory.hasUniformL2TailDecay_comp_neg_iff`,
  `MeasureTheory.isUniformlyL2Equicontinuous_comp_neg_iff`,
  `MeasureTheory.isUniformlyL2Equicontinuous_iff_norm_translateLp_sub`,
  `MeasureTheory.IsUniformlyL2Equicontinuous.hasUniformL2TailDecay_fourier`,
  `MeasureTheory.HasUniformL2TailDecay.isUniformlyL2Equicontinuous_of_fourier`,
  `MeasureTheory.isUniformlyL2Equicontinuous_iff_hasUniformL2TailDecay_fourier`,
  `MeasureTheory.hasUniformL2TailDecay_iff_isUniformlyL2Equicontinuous_fourier`,
  `MeasureTheory.totallyBounded_L2_iff`, `MeasureTheory.pegoCompactness_tfae`,
  `MeasureTheory.totallyBounded_iff_hasUniformL2TailDecay_and_fourier`,
  `MeasureTheory.isCompact_closure_iff_hasUniformL2TailDecay_and_fourier`,
  `MeasureTheory.totallyBounded_iff_isUniformlyL2Equicontinuous_and_fourier`,
  `MeasureTheory.isCompact_closure_iff_isUniformlyL2Equicontinuous_and_fourier`,
  `MeasureTheory.pegoCompactness_euclideanSpace_tfae`, `MeasureTheory.pegoUnitBoxLp`,
  `MeasureTheory.pegoCompactOrbit`, `MeasureTheory.pegoCompactOrbit_witness`,
  `MeasureTheory.pegoEscapingBoxOrbit`, `MeasureTheory.norm_pegoEscapingBox_sub`,
  `MeasureTheory.pegoEscapingBoxOrbit_sharpness`, `MeasureTheory.pegoModulatedBoxOrbit_sharpness`.
-/

public section
noncomputable section

open Filter FourierTransform MeasureTheory Metric Real Set
open scoped ENNReal FourierTransform RealInnerProductSpace Topology

namespace MeasureTheory
section GeneralInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace Lp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_fourierChar_inner (y : E) : Continuous fun ξ : E ↦ (𝐞 ⟪y, ξ⟫ : ℂ) :=
  continuous_subtype_val.comp <|
    Real.continuous_fourierChar.comp (continuous_const.inner continuous_id)

private lemma memLp_fourierChar_mul (y : E) (g : Lp ℂ 2 (volume : Measure E)) :
    MemLp (fun ξ ↦ (𝐞 ⟪y, ξ⟫ : ℂ) * g ξ) 2 volume :=
  MemLp.mono (Lp.memLp g) ((continuous_fourierChar_inner y).measurable.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable g)) <| Eventually.of_forall fun _ ↦ by
      rw [norm_mul, Circle.norm_coe, one_mul]

private lemma modulate_left_inv (y : E) (g : Lp ℂ 2 (volume : Measure E)) :
    (memLp_fourierChar_mul (-y) ((memLp_fourierChar_mul y g).toLp _)).toLp
      (fun ξ ↦ (𝐞 ⟪-y, ξ⟫ : ℂ) * ((memLp_fourierChar_mul y g).toLp _) ξ) = g := by
  refine Lp.ext ?_; set ug := (memLp_fourierChar_mul y g).toLp (fun ξ ↦ (𝐞 ⟪y, ξ⟫ : ℂ) * g ξ)
  filter_upwards [(memLp_fourierChar_mul (-y) ug).coeFn_toLp,
    (memLp_fourierChar_mul y g).coeFn_toLp] with ξ h1 h2
  rw [h1, h2, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_left,
    neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

/-- Unitary character modulation `ξ ↦ (𝐞 ⟪y, ξ⟫ : ℂ) * g ξ` on `Lp ℂ 2 (volume : Measure E)`. -/
def modulateLp (y : E) : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toFun g := (memLp_fourierChar_mul y g).toLp (fun ξ ↦ (𝐞 ⟪y, ξ⟫ : ℂ) * g ξ)
  invFun g := (memLp_fourierChar_mul (-y) g).toLp (fun ξ ↦ (𝐞 ⟪-y, ξ⟫ : ℂ) * g ξ)
  map_add' g₁ g₂ := Lp.ext <| by
    filter_upwards [(memLp_fourierChar_mul y (g₁ + g₂)).coeFn_toLp,
      (memLp_fourierChar_mul y g₁).coeFn_toLp, (memLp_fourierChar_mul y g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂, Lp.coeFn_add ((memLp_fourierChar_mul y g₁).toLp _)
        ((memLp_fourierChar_mul y g₂).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c g := Lp.ext <| by
    filter_upwards [(memLp_fourierChar_mul y (c • g)).coeFn_toLp,
      (memLp_fourierChar_mul y g).coeFn_toLp, Lp.coeFn_smul c g,
      Lp.coeFn_smul c ((memLp_fourierChar_mul y g).toLp _)] with ξ h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  left_inv := modulate_left_inv y
  right_inv g := by simpa only [neg_neg] using modulate_left_inv (-y) g
  norm_map' g := by
    change ‖(memLp_fourierChar_mul y g).toLp (fun ξ ↦ (𝐞 ⟪y, ξ⟫ : ℂ) * g ξ)‖ = ‖g‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [MemLp.norm_toLp_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae <| Eventually.of_forall fun _ ↦ by
      dsimp only; rw [norm_mul, Circle.norm_coe, one_mul]

/-- Almost-everywhere evaluation formula for `Lp.modulateLp`. -/
theorem coeFn_modulateLp (y : E) (g : Lp ℂ 2 (volume : Measure E)) :
    ⇑(modulateLp y g) =ᵐ[volume] fun ξ ↦ (𝐞 ⟪y, ξ⟫ : ℂ) * g ξ :=
  (memLp_fourierChar_mul y g).coeFn_toLp

@[simp, grind =]
theorem modulateLp_zero (g : Lp ℂ 2 (volume : Measure E)) : modulateLp 0 g = g := by
  refine Lp.ext ?_; filter_upwards [coeFn_modulateLp 0 g] with ξ hξ
  rw [hξ, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]

@[simp, grind =]
theorem modulateLp_symm (y : E) :
    (modulateLp y : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] _).symm = modulateLp (-y) := by
  unfold modulateLp; exact LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma eq_of_schwartz (T₁ T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E))
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (hφ : ∀ φ : SchwartzMap E ℂ, T₁ (φ.toLp 2 volume) = T₂ (φ.toLp 2 volume))
    (f : Lp ℂ 2 (volume : Measure E)) : T₁ f = T₂ f := by
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  exact congrFun (hdense.equalizer h₁ h₂ (funext fun φ ↦ hφ φ)) f

/-- Translating an `L²` function by `y` modulates its Plancherel Fourier transform by `y`. -/
theorem fourier_translateLp (y : E) (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (Measure.translateLp volume 2 y f) = modulateLp y (𝓕 f) := by
  refine eq_of_schwartz (fun g ↦ 𝓕 (Measure.translateLp volume 2 y g)) (fun g ↦ modulateLp y (𝓕 g))
    (continuous_fourier.comp (Measure.translateLp volume 2 y).continuous)
    ((modulateLp y).continuous.comp continuous_fourier) (fun φ ↦ ?_) f
  have hmp := measurePreserving_add_right (volume : Measure E) y
  have htr_mem : MemLp (fun x ↦ φ (x + y)) 2 volume := (φ.memLp 2 volume).comp_measurePreserving hmp
  have htr_int : Integrable (fun x ↦ φ (x + y)) volume :=
    hmp.integrable_comp_of_integrable (φ.integrable (μ := volume))
  have htr_eq : Measure.translateLp volume 2 y (φ.toLp 2 volume) = htr_mem.toLp _ :=
    Lp.ext <| (Measure.coeFn_translateLp y (φ.toLp 2 volume)).trans <|
      (hmp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume)).trans htr_mem.coeFn_toLp.symm
  rw [htr_eq, SchwartzMap.toLp_fourier_eq]; refine Lp.ext ?_
  filter_upwards [htr_int.coeFn_fourier_toLp htr_mem, coeFn_modulateLp y ((𝓕 φ).toLp 2 volume),
    (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have hrew : (fun v : E ↦ 𝐞 (-⟪v, ξ⟫) • (φ (v + y) : ℂ)) =
      fun v : E ↦ (fun u : E ↦ 𝐞 (-⟪u - y, ξ⟫) • (φ u : ℂ)) (v + y) := by
    funext v; simp only [add_sub_cancel_right]
  rw [hrew, integral_add_right_eq_self (fun u : E ↦ 𝐞 (-⟪u - y, ξ⟫) • (φ u : ℂ)) y,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
  have hin : -⟪u - y, ξ⟫ = ⟪y, ξ⟫ + -⟪u, ξ⟫ := by rw [inner_sub_left (𝕜 := ℝ)]; ring
  rw [hin, AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, Circle.coe_mul, smul_eq_mul,
    smul_eq_mul, mul_assoc]

/-- Modulating an `L²` function by `ω` translates its Plancherel Fourier transform by `-ω`. -/
theorem fourier_modulateLp (ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (modulateLp ω f) = Measure.translateLp volume 2 (-ω) (𝓕 f) := by
  refine eq_of_schwartz (fun g ↦ 𝓕 (modulateLp ω g))
    (fun g ↦ Measure.translateLp volume 2 (-ω) (𝓕 g))
    (continuous_fourier.comp (modulateLp ω).continuous)
    ((Measure.translateLp volume 2 (-ω)).continuous.comp continuous_fourier) (fun φ ↦ ?_) f
  rw [SchwartzMap.toLp_fourier_eq]
  have hmeas : AEStronglyMeasurable (fun x : E ↦ (𝐞 ⟪ω, x⟫ : ℂ)) volume :=
    (continuous_fourierChar_inner ω).measurable.aestronglyMeasurable
  have hm_int : Integrable (fun x : E ↦ (𝐞 ⟪ω, x⟫ : ℂ) * φ x) volume :=
    (φ.integrable (μ := volume)).norm.mono' (hmeas.mul (φ.integrable (μ := volume)).1)
      (Eventually.of_forall fun _ ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
  have hm_mem : MemLp (fun x : E ↦ (𝐞 ⟪ω, x⟫ : ℂ) * φ x) 2 volume :=
    MemLp.mono (φ.memLp 2 volume) (hmeas.mul (φ.memLp 2 volume).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by rw [norm_mul, Circle.norm_coe, one_mul])
  have hm_eq : modulateLp ω (φ.toLp 2 volume) = hm_mem.toLp _ := by
    refine Lp.ext ?_; filter_upwards [coeFn_modulateLp ω (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
      hm_mem.coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3]
  rw [hm_eq]; refine Lp.ext ?_; have hmp := measurePreserving_add_right (volume : Measure E) (-ω)
  filter_upwards [hm_int.coeFn_fourier_toLp hm_mem,
    Measure.coeFn_translateLp (-ω) ((𝓕 φ).toLp 2 volume),
    hmp.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp 2 volume)] with ξ h1 h2 h3
  simp only [Function.comp_apply] at h2 h3; rw [h1, h2, h3, SchwartzMap.fourier_coe]
  have hmod : (fun x : E ↦ (𝐞 ⟪ω, x⟫ : ℂ) * φ x) = fun x : E ↦ 𝐞 ⟪x, ω⟫ • (φ x : ℂ) := by
    funext x; rw [real_inner_comm, Circle.smul_def, smul_eq_mul]
  rw [hmod, TauCeti.fourier_fourierChar_smul, sub_eq_add_neg]

/-- Translating `𝓕 f` by `ω` corresponds to modulating `f` by `-ω`. -/
theorem translateLp_fourier (ω : E) (f : Lp ℂ 2 (volume : Measure E)) :
    Measure.translateLp volume 2 ω (𝓕 f) = 𝓕 (modulateLp (-ω) f) := by
  rw [fourier_modulateLp, neg_neg]

/-- Applying the unitary `L²` Fourier transform twice reflects the spatial variable. -/
theorem fourier_fourier (f : Lp ℂ 2 (volume : Measure E)) :
    𝓕 (𝓕 f) = Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f := by
  have hmp := Measure.measurePreserving_neg (volume : Measure E)
  refine eq_of_schwartz (fun g ↦ 𝓕 (𝓕 g)) (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg hmp)
    (continuous_fourier.comp continuous_fourier)
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg hmp).continuous (fun φ ↦ ?_) f
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, Lp.compMeasurePreservingₗᵢ_apply]
  refine Lp.ext ?_
  filter_upwards [(𝓕 (𝓕 φ)).coeFn_toLp 2 volume,
    Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume) hmp,
    hmp.quasiMeasurePreserving.ae_eq_comp (φ.coeFn_toLp 2 volume)] with x h1 h2 h3
  simp only [Function.comp_apply] at h2 h3; rw [h1, h2, h3]; set ψ : SchwartzMap E ℂ := 𝓕 φ
  have hinv : (𝓕 ψ : SchwartzMap E ℂ) x = (𝓕⁻ ψ : SchwartzMap E ℂ) (-x) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
      neg_neg]
  rw [hinv, fourierInv_fourier_eq]

/-- The integral of `‖f (x + y) - f x‖ ^ 2` equals `‖Measure.translateLp volume 2 y f - f‖ ^ 2`. -/
theorem integral_norm_translate_sub_sq (y : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ x : E, ‖f (x + y) - f x‖ ^ 2 = ‖Measure.translateLp volume 2 y f - f‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (Measure.translateLp volume 2 y f - f)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Measure.translateLp volume 2 y f) f,
    Measure.coeFn_translateLp y f] with x hsub htr
  rw [hsub, Pi.sub_apply, htr, Function.comp_apply]

/-- **Plancherel translation-increment identity (`L²` norm form)**. -/
theorem norm_translateLp_sub_sq_eq_integral_fourier (y : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ‖Measure.translateLp volume 2 y f - f‖ ^ 2 =
      ∫ ξ : E, ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  have hsubF : 𝓕 (Measure.translateLp volume 2 y f - f) =
      𝓕 (Measure.translateLp volume 2 y f) - 𝓕 f := (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _
  rw [← Lp.norm_fourier_eq (Measure.translateLp volume 2 y f - f), hsubF, fourier_translateLp,
    ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (modulateLp y (𝓕 f)) (𝓕 f), coeFn_modulateLp y (𝓕 f)] with ξ hs hm
  rw [hs, Pi.sub_apply, hm, ← sub_one_mul, norm_mul, mul_pow]

/-- **Plancherel translation-increment identity (integral form)**. -/
theorem integral_norm_translate_sub_sq_eq_integral_fourier
    (y : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ x : E, ‖f (x + y) - f x‖ ^ 2 =
      ∫ ξ : E, ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 := by
  rw [integral_norm_translate_sub_sq, norm_translateLp_sub_sq_eq_integral_fourier]
end Lp

private lemma int_norm_sq (g : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun x : E ↦ ‖g x‖ ^ 2) volume :=
  (Lp.memLp g).integrable_norm_pow two_ne_zero

/-- A subset `K ⊆ Lp ℂ 2 (volume : Measure E)` has *uniform `L²` tail decay* if the exterior
energy `∫ x in {x | r < ‖x‖}, ‖f x‖ ^ 2` tends to `0` as `r → ∞` uniformly over `f ∈ K`. -/
def HasUniformL2TailDecay (K : Set (Lp ℂ 2 (volume : Measure E))) : Prop :=
  ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ K, ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ 2 < ε

/-- Definitional unfolding of `HasUniformL2TailDecay`. -/
theorem hasUniformL2TailDecay_def (K : Set (Lp ℂ 2 (volume : Measure E))) :
    HasUniformL2TailDecay K ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ K, ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ 2 < ε := by
  unfold HasUniformL2TailDecay; rfl

private lemma hasUniformL2TailDecay_iff_exists_radius (K : Set (Lp ℂ 2 (volume : Measure E))) :
    HasUniformL2TailDecay K ↔
      ∀ ε > 0, ∃ R : ℝ, ∀ f ∈ K, ∫ x in {x : E | R < ‖x‖}, ‖f x‖ ^ 2 < ε := by
  rw [hasUniformL2TailDecay_def]
  refine ⟨fun h ε hε ↦ let ⟨R, hR⟩ := h ε hε; ⟨R, hR R le_rfl⟩, fun h ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := h ε hε
  exact ⟨R, fun r hr f hf ↦ (setIntegral_mono_set (int_norm_sq f).integrableOn
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ (hx : r < ‖_‖) ↦ lt_of_le_of_lt hr hx)).trans_lt (hR f hf)⟩

@[simp]
theorem hasUniformL2TailDecay_empty :
    HasUniformL2TailDecay (∅ : Set (Lp ℂ 2 (volume : Measure E))) :=
  fun _ _ ↦ ⟨0, fun _ _ _ hf ↦ False.elim hf⟩

private lemma hasUniformL2TailDecay_singleton (g : Lp ℂ 2 (volume : Measure E)) :
    HasUniformL2TailDecay ({g} : Set (Lp ℂ 2 (volume : Measure E))) := by
  rw [hasUniformL2TailDecay_iff_exists_radius]; intro ε hε
  have hmeas (n : ℕ) : MeasurableSet {x : E | (n : ℝ) < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have htend : Tendsto
      (fun n : ℕ ↦ ∫ x : E, ({x : E | (n : ℝ) < ‖x‖}.indicator (fun x ↦ ‖g x‖ ^ 2)) x)
      atTop (𝓝 (∫ _ : E, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
      (fun n ↦ (int_norm_sq g).1.indicator (hmeas n)) (int_norm_sq g)
      (fun _ ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) x)]
      exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) x
    · refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with n hn
      exact (indicator_of_notMem (not_lt.mpr ((Nat.le_ceil ‖x‖).trans (Nat.cast_le.mpr hn))) _).symm
  rw [integral_zero] at htend; obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).2 ε hε).exists
  refine ⟨(N : ℝ), fun f hf ↦ ?_⟩; rw [mem_singleton_iff.mp hf, ← integral_indicator (hmeas N)]
  exact hN

private lemma hasUniformL2TailDecay_of_finite {K : Set (Lp ℂ 2 (volume : Measure E))}
    (hK : K.Finite) : HasUniformL2TailDecay K := by
  classical
  rcases hK.exists_finset_coe with ⟨s, rfl⟩
  refine Finset.induction_on s (by simp) fun a _ _ ht ε hε ↦ ?_
  obtain ⟨R₁, hR₁⟩ := hasUniformL2TailDecay_singleton a ε hε; obtain ⟨R₂, hR₂⟩ := ht ε hε
  exact ⟨max R₁ R₂, fun r hr f hf ↦ (Finset.mem_coe.mp hf |> Finset.mem_insert.mp).elim
    (fun h ↦ hR₁ r ((le_max_left R₁ R₂).trans hr) f (mem_singleton_iff.mpr h))
    (fun h ↦ hR₂ r ((le_max_right R₁ R₂).trans hr) f h)⟩

/-- Uniform `L²` tail decay implies `MeasureTheory.UnifTight` via closed balls. -/
theorem HasUniformL2TailDecay.unifTight {K : Set (Lp ℂ 2 (volume : Measure E))}
    (hK : HasUniformL2TailDecay K) :
    UnifTight (fun i : K ↦ ⇑(i : Lp ℂ 2 (volume : Measure E))) 2 volume := by
  rw [unifTight_iff_real]; intro ε hε
  obtain ⟨R, hR⟩ := (hasUniformL2TailDecay_iff_exists_radius K).1 hK (ε ^ 2) (sq_pos_of_pos hε)
  have hmc : MeasurableSet (closedBall (0 : E) R)ᶜ :=
    (measurableSet_closedBall : MeasurableSet (closedBall (0 : E) R)).compl
  have hcompl : (closedBall (0 : E) R)ᶜ = {x : E | R < ‖x‖} := by
    ext x; simp [mem_closedBall, dist_zero_right]
  refine ⟨closedBall (0 : E) R, measure_closedBall_lt_top.ne, fun i ↦ ?_⟩
  set f : Lp ℂ 2 (volume : Measure E) := i.1
  have hm := MemLp.indicator hmc.nullMeasurableSet (Lp.memLp f)
  have hsq : ‖hm.toLp ((closedBall (0 : E) R)ᶜ.indicator ⇑f)‖ ^ 2 < ε ^ 2 := by
    rw [MemLp.norm_toLp_sq]
    have heq : ∫ x : E, ‖(closedBall (0 : E) R)ᶜ.indicator (⇑f) x‖ ^ 2 =
        ∫ x in {x : E | R < ‖x‖}, ‖f x‖ ^ 2 := by
      rw [← hcompl, ← integral_indicator hmc]
      exact integral_congr_ae <| Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ (closedBall (0 : E) R)ᶜ <;> simp [hx]
    exact heq.trans_lt (hR f i.2)
  have hnorm : (eLpNorm ((closedBall (0 : E) R)ᶜ.indicator ⇑f) 2 volume).toReal ≤ ε := by
    rw [← Lp.norm_toLp (f := (closedBall (0 : E) R)ᶜ.indicator ⇑f) hm]
    exact ((sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq).le
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]; exact ENNReal.ofReal_le_ofReal hnorm

/-- A subset `K ⊆ Lp ℂ 2 (volume : Measure E)` is *uniformly `L²`-equicontinuous* if the
translation increment `∫ x, ‖f (x + y) - f x‖ ^ 2` tends to `0` as `y → 0` uniformly on `K`. -/
def IsUniformlyL2Equicontinuous (K : Set (Lp ℂ 2 (volume : Measure E))) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : E, ‖y‖ < δ → ∀ f ∈ K, ∫ x : E, ‖f (x + y) - f x‖ ^ 2 < ε

/-- Definitional unfolding of `IsUniformlyL2Equicontinuous`. -/
theorem isUniformlyL2Equicontinuous_def (K : Set (Lp ℂ 2 (volume : Measure E))) :
    IsUniformlyL2Equicontinuous K ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : E, ‖y‖ < δ → ∀ f ∈ K, ∫ x : E, ‖f (x + y) - f x‖ ^ 2 < ε := by
  unfold IsUniformlyL2Equicontinuous; rfl

/-- Characterization of `IsUniformlyL2Equicontinuous` in terms of `Measure.translateLp` norms. -/
theorem isUniformlyL2Equicontinuous_iff_norm_translateLp_sub
    (K : Set (Lp ℂ 2 (volume : Measure E))) :
    IsUniformlyL2Equicontinuous K ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : E, ‖y‖ < δ → ∀ f ∈ K, ‖Measure.translateLp volume 2 y f - f‖ < ε := by
  rw [isUniformlyL2Equicontinuous_def]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hδK⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨δ, hδ, fun y hy f hf ↦ (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_⟩
    simpa only [← Lp.integral_norm_translate_sub_sq] using hδK y hy f hf
  · obtain ⟨δ, hδ, hδK⟩ := h √ε (Real.sqrt_pos.mpr hε)
    refine ⟨δ, hδ, fun y hy f hf ↦ ?_⟩; rw [Lp.integral_norm_translate_sub_sq, ← Real.sq_sqrt hε.le]
    exact sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg ε) |>.mpr (hδK y hy f hf)

@[simp]
theorem isUniformlyL2Equicontinuous_empty :
    IsUniformlyL2Equicontinuous (∅ : Set (Lp ℂ 2 (volume : Measure E))) :=
  fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ hf ↦ False.elim hf⟩

/-- Every singleton `{g}` in `Lp ℂ 2 (volume : Measure E)` is uniformly `L²`-equicontinuous. -/
theorem isUniformlyL2Equicontinuous_singleton (g : Lp ℂ 2 (volume : Measure E)) :
    IsUniformlyL2Equicontinuous ({g} : Set (Lp ℂ 2 (volume : Measure E))) := by
  rw [isUniformlyL2Equicontinuous_iff_norm_translateLp_sub]; intro ε hε
  let φ : E → ℝ := fun y ↦ ‖Measure.translateLp volume 2 y g - g‖
  have hcont : Continuous φ :=
    ((Measure.continuous_translateLp (by norm_num) g).sub continuous_const).norm
  have h0 : φ 0 = 0 := by simp [φ]
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp (hcont.tendsto 0) ε hε
  refine ⟨δ, hδ, fun y hy f hf ↦ ?_⟩; rw [mem_singleton_iff.mp hf]
  have hd := hball (by simpa [dist_zero_right] using hy)
  rwa [h0, Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hd

private lemma isUniformlyL2Equicontinuous_of_finite {K : Set (Lp ℂ 2 (volume : Measure E))}
    (hK : K.Finite) : IsUniformlyL2Equicontinuous K := by
  classical
  rcases hK.exists_finset_coe with ⟨s, rfl⟩
  refine Finset.induction_on s (by simp) fun a _ _ ht ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hK₁⟩ := isUniformlyL2Equicontinuous_singleton a ε hε
  obtain ⟨δ₂, hδ₂, hK₂⟩ := ht ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy f hf ↦ ?_⟩
  exact (Finset.mem_insert.mp (Finset.mem_coe.mp hf)).elim
    (fun h ↦ hK₁ y (hy.trans_le (min_le_left δ₁ δ₂)) f (mem_singleton_iff.mpr h))
    (fun h ↦ hK₂ y (hy.trans_le (min_le_right δ₁ δ₂)) f h)

private lemma setIntegral_comp_neg_tail (r : ℝ) (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ x in {x : E | r < ‖x‖},
      ‖(Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f) x‖ ^ 2 =
      ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ 2 := by
  have hmp := Measure.measurePreserving_neg (volume : Measure E); set S : Set E := {x : E | r < ‖x‖}
  have hs : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integral_indicator hs, ← integral_indicator hs]
  have hae : S.indicator (fun x ↦ ‖(Lp.compMeasurePreserving Neg.neg hmp f) x‖ ^ 2) =ᵐ[volume]
      fun x ↦ (S.indicator (fun u ↦ ‖f u‖ ^ 2)) (-x) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f hmp] with x hx
    simp only [Function.comp_apply] at hx; by_cases hxr : x ∈ S
    · rw [indicator_of_mem hxr,
        indicator_of_mem (by simpa only [S, Set.mem_ofPred_eq, norm_neg] using hxr), hx]
    · rw [indicator_of_notMem hxr,
        indicator_of_notMem (by simpa only [S, Set.mem_ofPred_eq, norm_neg] using hxr)]
  rw [integral_congr_ae hae, integral_neg_eq_self]

/-- Spatial reflection `x ↦ -x` preserves `HasUniformL2TailDecay`. -/
@[simp, grind =]
theorem hasUniformL2TailDecay_comp_neg_iff (K : Set (Lp ℂ 2 (volume : Measure E))) :
    HasUniformL2TailDecay
      (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) '' K) ↔
      HasUniformL2TailDecay K := by
  simp only [hasUniformL2TailDecay_def, Set.forall_mem_image, setIntegral_comp_neg_tail]

/-- Spatial reflection `x ↦ -x` preserves `IsUniformlyL2Equicontinuous`. -/
@[simp, grind =]
theorem isUniformlyL2Equicontinuous_comp_neg_iff (K : Set (Lp ℂ 2 (volume : Measure E))) :
    IsUniformlyL2Equicontinuous
      (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) '' K) ↔
      IsUniformlyL2Equicontinuous K := by
  have hnorm (f : Lp ℂ 2 (volume : Measure E)) (y : E) :
      ∫ x : E,
          ‖(Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f) (x + y) -
            (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f) x‖ ^ 2 =
        ∫ x : E, ‖f (x + (-y)) - f x‖ ^ 2 := by
    let hmp : MeasurePreserving (Neg.neg : E → E) volume volume :=
      Measure.measurePreserving_neg volume
    have hae₁ : (fun x : E ↦ (Lp.compMeasurePreserving Neg.neg hmp f) (x + y)) =ᵐ[volume]
        fun x : E ↦ f (-(x + y)) :=
      (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f hmp)
    have hae₂ : (fun x : E ↦ (Lp.compMeasurePreserving Neg.neg hmp f) x) =ᵐ[volume]
        fun x : E ↦ f (-x) :=
      Lp.coeFn_compMeasurePreserving f hmp
    have hae : (fun x : E ↦
        ‖(Lp.compMeasurePreserving Neg.neg hmp f) (x + y) -
          (Lp.compMeasurePreserving Neg.neg hmp f) x‖ ^ 2) =ᵐ[volume]
        fun x : E ↦ ‖f ((-x) + (-y)) - f (-x)‖ ^ 2 := by
      filter_upwards [hae₁, hae₂] with x hx₁ hx₂
      rw [hx₁, hx₂, neg_add]
    rw [integral_congr_ae hae, integral_neg_eq_self (fun u : E ↦ ‖f (u + (-y)) - f u‖ ^ 2)]
  simp only [isUniformlyL2Equicontinuous_def, Set.forall_mem_image, hnorm]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hK⟩ := h ε hε
    exact ⟨δ, hδ, fun y hy f hf ↦ by
      simpa only [neg_neg] using hK (-y) (by rwa [norm_neg]) hf⟩
  · intro h ε hε
    obtain ⟨δ, hδ, hK⟩ := h ε hε
    exact ⟨δ, hδ, fun y hy f hf ↦ hK (-y) (by rwa [norm_neg]) f hf⟩

private lemma norm_fourierChar_sub_one_sq_le_four (t : ℝ) : ‖(𝐞 t : ℂ) - 1‖ ^ 2 ≤ 4 := by
  have hle : ‖(𝐞 t : ℂ) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans_eq (by rw [Circle.norm_coe, norm_one]; norm_num)
  nlinarith [norm_nonneg ((𝐞 t : ℂ) - 1)]

private lemma norm_fourierChar_sub_one_le_two_pi (t : ℝ) : ‖(𝐞 t : ℂ) - 1‖ ≤ 2 * Real.pi * |t| := by
  rw [Real.fourierChar_apply, mul_comm (↑(2 * Real.pi * t) : ℂ) Complex.I]
  exact norm_exp_I_mul_ofReal_sub_one_le.trans_eq
    (by rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos])

private lemma two_le_integral_Icc_norm_fourierChar_sub_one_sq {v : ℝ} (hv : 1 ≤ Real.pi * |v|) :
    2 ≤ ∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 (s * v) : ℂ) - 1‖ ^ 2 := by
  set u : ℝ := 2 * Real.pi * v
  have hu2 : 2 ≤ |u| := by rw [abs_mul, abs_of_pos Real.two_pi_pos]; linarith
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu2; linarith
  have hpt (s : ℝ) : ‖(𝐞 (s * v) : ℂ) - 1‖ ^ 2 = 2 * (1 - Real.cos (u * s)) := by
    rw [Real.fourierChar_apply, mul_comm (↑(2 * Real.pi * (s * v)) : ℂ) Complex.I,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, sq_abs]
    have harg : 2 * Real.pi * (s * v) / 2 = Real.pi * v * s := by ring
    have harg2 : u * s = 2 * (Real.pi * v * s) := by dsimp [u]; ring
    rw [harg, harg2, Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq (Real.pi * v * s)]
  simp_rw [hpt]; rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun s ↦ 2 * (s - Real.sin (u * s) / u)
  have hderiv (s : ℝ) : HasDerivAt F (2 * (1 - Real.cos (u * s))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ u * t) u s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul u
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (u * t) / u) (Real.cos (u * s)) s := by
      convert ((Real.hasDerivAt_sin (u * s)).comp s h1).div_const u using 1
      · rfl
      · exact (mul_div_cancel_right₀ _ hu0).symm
    exact ((hasDerivAt_id' s).sub h2).const_mul 2
  have hcont : IntervalIntegrable (fun s : ℝ ↦ 2 * (1 - Real.cos (u * s))) volume (-1) 1 :=
    (continuous_const.mul (continuous_const.sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hcont]
  dsimp only [F]; rw [mul_one, mul_neg_one, Real.sin_neg, neg_div]
  have hsin : Real.sin u / u ≤ 1 / 2 := (le_abs_self _).trans <| (abs_div _ _).le.trans <|
    (div_le_div_of_nonneg_right (Real.abs_sin_le_one u) (abs_nonneg u)).trans
      (one_div_le_one_div_of_le zero_lt_two hu2)
  linarith

private lemma integrable_and_swap_Icc_fourier_increment (δ : ℝ) (w : E)
    (g : Lp ℂ 2 (volume : Measure E)) :
    Integrable (fun ξ : E ↦
      (∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • w, ξ⟫ : ℂ) - 1‖ ^ 2) * ‖g ξ‖ ^ 2) volume ∧
    ∫ ξ : E, (∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • w, ξ⟫ : ℂ) - 1‖ ^ 2) * ‖g ξ‖ ^ 2 =
      ∫ s in Icc (-1 : ℝ) 1, ∫ ξ : E, ‖(𝐞 ⟪(s * δ) • w, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖g ξ‖ ^ 2 := by
  set μI : Measure ℝ := volume.restrict (Icc (-1 : ℝ) 1)
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let Φ : E × ℝ → ℝ := fun p ↦ ‖(𝐞 ⟪(p.2 * δ) • w, p.1⟫ : ℂ) - 1‖ ^ 2 * ‖g p.1‖ ^ 2
  have hcont : Continuous fun p : E × ℝ ↦ ‖(𝐞 ⟪(p.2 * δ) • w, p.1⟫ : ℂ) - 1‖ ^ 2 := by
    have hsc : Continuous fun p : E × ℝ ↦ (p.2 * δ) • w :=
      (continuous_snd.mul continuous_const).smul continuous_const
    exact (continuous_pow 2).comp (((continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (hsc.inner continuous_fst))).sub continuous_const).norm)
  have hInt : Integrable Φ (volume.prod μI) :=
    ((int_norm_sq g).mul_prod (integrable_const (4 : ℝ))).mono'
      (hcont.measurable.aestronglyMeasurable.mul ((int_norm_sq g).1.comp_fst))
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm _ (4 : ℝ)]
        exact mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_sq_le_four _) (sq_nonneg _))
  exact ⟨by simpa only [Φ, integral_mul_const] using hInt.integral_prod_left,
    by simpa only [Φ, integral_mul_const] using
      (integral_prod Φ hInt).symm.trans (integral_prod_symm Φ hInt)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_coord_ge_of_lt_norm {d : ℕ} (hd : 0 < d) (b : OrthonormalBasis (Fin d) ℝ E)
    {δ : ℝ} (hδ : 0 < δ) {ξ : E} (hξ : √(d : ℝ) / (Real.pi * δ) < ‖ξ‖) :
    ∃ j : Fin d, 1 ≤ Real.pi * |δ * ⟪b j, ξ⟫| := by
  have hsq_lt : (d : ℝ) / (Real.pi ^ 2 * δ ^ 2) < ∑ j : Fin d, ⟪b j, ξ⟫ ^ 2 := by
    have hrepr : ∑ j : Fin d, ⟪b j, ξ⟫ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [← b.repr.norm_map ξ, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hrepr, show (d : ℝ) / (Real.pi ^ 2 * δ ^ 2) = (√(d : ℝ) / (Real.pi * δ)) ^ 2 by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_pow]]
    exact sq_lt_sq₀ (by positivity) (norm_nonneg ξ) |>.mpr hξ
  by_contra! hall
  have hsum_lt : ∑ j : Fin d, ⟪b j, ξ⟫ ^ 2 < ∑ _j : Fin d, 1 / (Real.pi ^ 2 * δ ^ 2) := by
    refine Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)) fun j _ ↦ ?_
    have hj := hall j; rw [abs_mul, abs_of_pos hδ, ← mul_assoc] at hj
    have hjsq := sq_lt_sq₀ (by positivity) zero_le_one |>.mpr hj
    rw [mul_pow, mul_pow, sq_abs, one_pow] at hjsq; exact (lt_div_iff₀' (by positivity)).mpr hjsq
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at hsum_lt
  exact lt_irrefl _ (hsq_lt.trans hsum_lt)

private lemma fourier_image_fourier_image (K : Set (Lp ℂ 2 (volume : Measure E))) :
    (𝓕 : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) '' (𝓕 '' K) =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) '' K := by
  rw [← image_comp]; ext g; simp only [mem_image, Function.comp_apply, Lp.fourier_fourier]

/-- **Pego's duality lemma (unconditional direction)**: uniform `L²`-equicontinuity implies uniform
`L²` tail decay of the Fourier image. -/
theorem IsUniformlyL2Equicontinuous.hasUniformL2TailDecay_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hK : IsUniformlyL2Equicontinuous K) :
    HasUniformL2TailDecay (𝓕 '' K) := by
  rw [hasUniformL2TailDecay_def]; intro ε hε
  rcases subsingleton_or_nontrivial E with hsub | hnon
  · refine ⟨0, fun r hr _ _ ↦ ?_⟩
    have hempty : {ξ : E | r < ‖ξ‖} = ∅ := by ext ξ; simp [Subsingleton.elim ξ 0, not_lt.mpr hr]
    simp [hempty, hε]
  · set d : ℕ := Module.finrank ℝ E; have hd_pos : 0 < d := Module.finrank_pos
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
    obtain ⟨δ₀, hδ₀, hδK⟩ := hK (ε / (4 * (d : ℝ))) (by positivity)
    set δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀
    refine ⟨√(d : ℝ) / (Real.pi * δ), ?_⟩; intro r hr g hg; obtain ⟨f, hfK, rfl⟩ := hg
    have hpt : ∀ ξ ∈ {ξ : E | r < ‖ξ‖}, ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤ (1 / 2 : ℝ) *
        ∑ j : Fin d, (∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • b j, ξ⟫ : ℂ) - 1‖ ^ 2) *
          ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 := fun ξ hξ ↦ by
      obtain ⟨j₀, hj₀⟩ := exists_coord_ge_of_lt_norm hd_pos b hδ_pos (lt_of_le_of_lt hr hξ)
      have h2le : 2 ≤ ∑ j : Fin d, ∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • b j, ξ⟫ : ℂ) - 1‖ ^ 2 :=
        (two_le_integral_Icc_norm_fourierChar_sub_one_sq hj₀).trans <|
          (setIntegral_congr_fun measurableSet_Icc fun s _ ↦ by
            rw [real_inner_smul_left, mul_assoc]).trans_le <|
            Finset.single_le_sum
              (f := fun j : Fin d ↦ ∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • b j, ξ⟫ : ℂ) - 1‖ ^ 2)
              (fun _ _ ↦ setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ j₀)
      rw [← Finset.sum_mul, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right h2le (sq_nonneg ‖(𝓕 f : Lp ℂ 2 volume) ξ‖)]
    have hInt_j (j : Fin d) := (integrable_and_swap_Icc_fourier_increment δ (b j) (𝓕 f)).1
    have hInt_sum := (integrable_finsetSum Finset.univ fun j _ ↦ hInt_j j).const_mul (1 / 2 : ℝ)
    have hstep1 : ∫ ξ in {ξ : E | r < ‖ξ‖}, ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        (1 / 2 : ℝ) * ∑ j : Fin d, ∫ ξ : E,
          (∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • b j, ξ⟫ : ℂ) - 1‖ ^ 2) *
            ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 := by
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hInt_j j, ← integral_const_mul]
      exact (setIntegral_mono_on (int_norm_sq (𝓕 f)).integrableOn hInt_sum.integrableOn
        (isOpen_lt continuous_const continuous_norm).measurableSet hpt).trans
        (setIntegral_le_integral hInt_sum (Eventually.of_forall fun _ ↦
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _) (sq_nonneg _))))
    have hbound_j (j : Fin d) : ∫ ξ : E,
        (∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • b j, ξ⟫ : ℂ) - 1‖ ^ 2) *
          ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤ ε / (2 * (d : ℝ)) := by
      rw [(integrable_and_swap_Icc_fourier_increment δ (b j) (𝓕 f)).2]
      simp_rw [← Lp.norm_translateLp_sub_sq_eq_integral_fourier]
      have hcont_tr : Continuous fun s : ℝ ↦
          ‖Measure.translateLp volume 2 ((s * δ) • b j) f - f‖ ^ 2 :=
        (continuous_pow 2).comp ((((Measure.continuous_translateLp (by norm_num) f).comp
          ((continuous_id.mul continuous_const).smul continuous_const)).sub continuous_const).norm)
      calc ∫ s in Icc (-1 : ℝ) 1, ‖Measure.translateLp volume 2 ((s * δ) • b j) f - f‖ ^ 2
          ≤ ∫ _s in Icc (-1 : ℝ) 1, (ε / (4 * (d : ℝ))) := by
            refine setIntegral_mono_on hcont_tr.integrableOn_Icc
              (integrableOn_const (by rw [Real.volume_Icc]; simp)) measurableSet_Icc fun s hs ↦ ?_
            have hnorm_y : ‖(s * δ) • b j‖ < δ₀ := by
              rw [norm_smul, b.orthonormal.1 j, mul_one, Real.norm_eq_abs, abs_mul,
                abs_of_pos hδ_pos]
              exact (mul_le_mul_of_nonneg_right (abs_le.mpr hs) hδ_pos.le).trans_lt
                (by rw [one_mul]; exact half_lt_self hδ₀)
            simpa only [← Lp.integral_norm_translate_sub_sq] using
              (hδK ((s * δ) • b j) hnorm_y f hfK).le
        _ = ε / (2 * (d : ℝ)) := by
            rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
    have hsum_le : ∑ j : Fin d, ∫ ξ : E,
        (∫ s in Icc (-1 : ℝ) 1, ‖(𝐞 ⟪(s * δ) • b j, ξ⟫ : ℂ) - 1‖ ^ 2) *
          ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤ ε / 2 :=
      (Finset.sum_le_sum fun j _ ↦ hbound_j j).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hd_real.ne']
    linarith

/-- Symmetric unconditional direction: `IsUniformlyL2Equicontinuous (𝓕 '' K)` implies
`HasUniformL2TailDecay K`. -/
theorem IsUniformlyL2Equicontinuous.hasUniformL2TailDecay_of_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hF : IsUniformlyL2Equicontinuous (𝓕 '' K)) :
    HasUniformL2TailDecay K := by
  simpa only [fourier_image_fourier_image, hasUniformL2TailDecay_comp_neg_iff] using
    hF.hasUniformL2TailDecay_fourier

/-- **Pego's duality lemma (bounded converse)**: for a bounded subset `K`, uniform `L²` tail decay
of the Fourier image implies uniform `L²`-equicontinuity of `K`. -/
theorem HasUniformL2TailDecay.isUniformlyL2Equicontinuous_of_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K)
    (hF : HasUniformL2TailDecay (𝓕 '' K)) : IsUniformlyL2Equicontinuous K := by
  rw [isUniformlyL2Equicontinuous_def]; intro ε hε
  obtain ⟨B, hB⟩ := hbdd.subset_closedBall (0 : Lp ℂ 2 (volume : Measure E))
  set M : ℝ := max B 1; have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hnorm_le : ∀ f ∈ K, ‖f‖ ≤ M := fun f hf ↦
    (by simpa [mem_closedBall, dist_zero_right] using hB hf : ‖f‖ ≤ B).trans (le_max_left B 1)
  obtain ⟨R₀, hR₀⟩ := hF (ε / 8) (by positivity)
  set R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  refine ⟨√(ε / 2) / (2 * Real.pi * R * M), by positivity, fun y hy f hf ↦ ?_⟩
  rw [Lp.integral_norm_translate_sub_sq_eq_integral_fourier]
  have hInt_all : Integrable
      (fun ξ : E ↦ ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2) volume :=
    ((int_norm_sq (𝓕 f)).const_mul 4).mono'
      (((continuous_pow 2).comp (((Lp.continuous_fourierChar_inner y).sub continuous_const).norm)
        |>.measurable.aestronglyMeasurable).mul (int_norm_sq (𝓕 f)).1)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_sq_le_four _) (sq_nonneg _))
  have hcompl_eq : (closedBall (0 : E) R)ᶜ = {ξ : E | R < ‖ξ‖} := by
    ext ξ; simp [mem_closedBall, dist_zero_right]
  have htail : ∫ ξ in (closedBall (0 : E) R)ᶜ,
      ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 < ε / 2 := by
    rw [hcompl_eq]
    have hle : ∫ ξ in {ξ : E | R < ‖ξ‖},
        ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        4 * ∫ ξ in {ξ : E | R < ‖ξ‖}, ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hInt_all.integrableOn ((int_norm_sq (𝓕 f)).const_mul 4).integrableOn
        (isOpen_lt continuous_const continuous_norm).measurableSet fun _ _ ↦
          mul_le_mul_of_nonneg_right (norm_fourierChar_sub_one_sq_le_four _) (sq_nonneg _)
    linarith [hR₀ R (le_max_left R₀ 1) (𝓕 f) ⟨f, hf, rfl⟩]
  have hball : ∫ ξ in closedBall (0 : E) R,
      ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 < ε / 2 := by
    have hle : ∫ ξ in closedBall (0 : E) R,
        ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤
        (2 * Real.pi * R * ‖y‖) ^ 2 *
          ∫ ξ in closedBall (0 : E) R, ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hInt_all.integrableOn
        ((int_norm_sq (𝓕 f)).const_mul _).integrableOn measurableSet_closedBall fun ξ hξ ↦ ?_
      have hξR : ‖ξ‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hξ
      have hcs : ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ≤ 2 * Real.pi * R * ‖y‖ :=
        (norm_fourierChar_sub_one_le_two_pi _).trans <|
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y ξ) Real.two_pi_pos.le).trans <|
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξR (norm_nonneg y))
            Real.two_pi_pos.le).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcs 2) (sq_nonneg _)
    have hint_le : ∫ ξ in closedBall (0 : E) R, ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 ≤ M ^ 2 :=
      (setIntegral_le_integral (int_norm_sq (𝓕 f))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans <|
        (Lp.integral_norm_sq_eq_norm_sq _).le.trans <|
          by rw [Lp.norm_fourier_eq]; exact pow_le_pow_left₀ (norm_nonneg f) (hnorm_le f hf) 2
    have hlt_sqrt := (lt_div_iff₀' (by positivity : 0 < 2 * Real.pi * R * M)).mp hy
    have hprod_lt : (2 * Real.pi * R * M * ‖y‖) ^ 2 < ε / 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ ε / 2)]
      exact sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _) |>.mpr hlt_sqrt
    calc ∫ ξ in closedBall (0 : E) R, ‖(𝐞 ⟪y, ξ⟫ : ℂ) - 1‖ ^ 2 * ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2
        ≤ (2 * Real.pi * R * ‖y‖) ^ 2 * M ^ 2 :=
          hle.trans (mul_le_mul_of_nonneg_left hint_le (sq_nonneg _))
      _ = (2 * Real.pi * R * M * ‖y‖) ^ 2 := by ring
      _ < ε / 2 := hprod_lt
  rw [← integral_add_compl measurableSet_closedBall hInt_all]
  linarith

/-- Symmetric bounded converse: bounded `HasUniformL2TailDecay K` implies
`IsUniformlyL2Equicontinuous (𝓕 '' K)`. -/
theorem HasUniformL2TailDecay.isUniformlyL2Equicontinuous_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K)
    (hK : HasUniformL2TailDecay K) : IsUniformlyL2Equicontinuous (𝓕 '' K) := by
  refine HasUniformL2TailDecay.isUniformlyL2Equicontinuous_of_fourier
    ((Lp.fourierTransformₗᵢ E ℂ).lipschitzWith.isBounded_image hbdd) ?_
  rwa [fourier_image_fourier_image, hasUniformL2TailDecay_comp_neg_iff]

/-- **Pego's translation–tail duality equivalence** for bounded subsets of `L²`. -/
theorem isUniformlyL2Equicontinuous_iff_hasUniformL2TailDecay_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K) :
    IsUniformlyL2Equicontinuous K ↔ HasUniformL2TailDecay (𝓕 '' K) :=
  ⟨IsUniformlyL2Equicontinuous.hasUniformL2TailDecay_fourier,
    HasUniformL2TailDecay.isUniformlyL2Equicontinuous_of_fourier hbdd⟩

/-- **Dual Pego translation–tail equivalence**. -/
theorem hasUniformL2TailDecay_iff_isUniformlyL2Equicontinuous_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K) :
    HasUniformL2TailDecay K ↔ IsUniformlyL2Equicontinuous (𝓕 '' K) :=
  ⟨HasUniformL2TailDecay.isUniformlyL2Equicontinuous_fourier hbdd,
    IsUniformlyL2Equicontinuous.hasUniformL2TailDecay_of_fourier⟩

/-- Every totally bounded subset of `Lp ℂ 2 (volume : Measure E)` has uniform `L²` tail decay. -/
theorem TotallyBounded.hasUniformL2TailDecay {K : Set (Lp ℂ 2 (volume : Measure E))}
    (hK : TotallyBounded K) : HasUniformL2TailDecay K := by
  rw [hasUniformL2TailDecay_def]; intro ε hε
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hK (√(ε / 4)) (by positivity)
  obtain ⟨R, hR⟩ := (hasUniformL2TailDecay_of_finite htfin) (ε / 4) (by positivity)
  refine ⟨R, fun r hr f hf ↦ ?_⟩
  obtain ⟨g, hgt, hdist⟩ := mem_iUnion₂.mp (hcov hf); rw [mem_ball, dist_eq_norm] at hdist
  have hfg_sq : ‖f - g‖ ^ 2 < ε / 4 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ ε / 4)]
    exact sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mpr hdist
  have hle : ∫ x in {x : E | r < ‖x‖}, ‖f x‖ ^ 2 ≤
      (2 * ∫ x in {x : E | r < ‖x‖}, ‖(f - g) x‖ ^ 2) +
        (2 * ∫ x in {x : E | r < ‖x‖}, ‖g x‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      (((int_norm_sq (f - g)).const_mul 2).integrableOn)
      (((int_norm_sq g).const_mul 2).integrableOn)]
    refine setIntegral_mono_ae_restrict (int_norm_sq f).integrableOn
      (((int_norm_sq (f - g)).const_mul 2).add ((int_norm_sq g).const_mul 2)).integrableOn ?_
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f g)] with x hx
    have htri : ‖f x‖ ≤ ‖(f - g) x‖ + ‖g x‖ := by
      have hfeq : f x = (f - g) x + g x := by rw [hx, Pi.sub_apply, sub_add_cancel]
      rw [hfeq]; exact norm_add_le _ _
    nlinarith [sq_nonneg (‖(f - g) x‖ - ‖g x‖), norm_nonneg (f x), norm_nonneg ((f - g) x),
      norm_nonneg (g x)]
  have hsub_le : ∫ x in {x : E | r < ‖x‖}, ‖(f - g) x‖ ^ 2 ≤ ‖f - g‖ ^ 2 :=
    (setIntegral_le_integral (int_norm_sq (f - g))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq (Lp.integral_norm_sq_eq_norm_sq (f - g))
  linarith [hR r hr g hgt]

/-- Every totally bounded subset of `Lp ℂ 2 volume` is uniformly `L²`-equicontinuous. -/
theorem TotallyBounded.isUniformlyL2Equicontinuous {K : Set (Lp ℂ 2 (volume : Measure E))}
    (hK : TotallyBounded K) : IsUniformlyL2Equicontinuous K := by
  rw [isUniformlyL2Equicontinuous_iff_norm_translateLp_sub]; intro ε hε
  obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp hK (ε / 3) (by positivity)
  obtain ⟨δ, hδ, hδt⟩ := (isUniformlyL2Equicontinuous_iff_norm_translateLp_sub t).mp
    (isUniformlyL2Equicontinuous_of_finite htfin) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun y hy f hf ↦ ?_⟩
  obtain ⟨g, hgt, hdist⟩ := mem_iUnion₂.mp (hcov hf); rw [mem_ball, dist_eq_norm] at hdist
  set T := Measure.translateLp (F := ℂ) (volume : Measure E) 2 y
  have hdecomp : T f - f = T (f - g) + (T g - g) - (f - g) := by rw [map_sub]; abel
  have h1 := (norm_sub_le (T (f - g) + (T g - g)) (f - g)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  rw [← hdecomp, T.norm_map] at h1; linarith [hδt y hy g hgt]

private lemma totallyBounded_of_isBounded_of_equi_of_unifTight
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K)
    (hequi : IsUniformlyL2Equicontinuous K)
    (htight : UnifTight (fun i : K ↦ ⇑(i : Lp ℂ 2 (volume : Measure E))) 2 volume) :
    TotallyBounded K := by
  obtain ⟨B, hB⟩ := hbdd.subset_closedBall (0 : Lp ℂ 2 (volume : Measure E))
  have hMbdd : ∀ f ∈ K, eLpNorm f 2 volume ≤ ENNReal.ofReal (max B 0) := fun f hf ↦ by
    have hfB : ‖f‖ ≤ max B 0 :=
      (by simpa [mem_closedBall, dist_zero_right] using hB hf : ‖f‖ ≤ B).trans (le_max_left B 0)
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal hfB
  have htrans : ∀ ε : ℝ≥0∞, 0 < ε → ∃ δ > 0, ∀ f ∈ K, ∀ h : E, ‖h‖ < δ →
      eLpNorm (fun x ↦ f (x + h) - f x) 2 volume ≤ ε := fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ le_top⟩
    · obtain ⟨δ, hδ, hδK⟩ := (isUniformlyL2Equicontinuous_iff_norm_translateLp_sub K).mp hequi
        ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
      refine ⟨δ, hδ, fun f hf h hh ↦ ?_⟩; rw [← Measure.enorm_translateLp_sub, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (hδK h hh f hf).le).trans ENNReal.ofReal_toReal_le
  exact TauCeti.totallyBounded_of_comp_add_sub_of_unifTight (by norm_num) ENNReal.ofReal_ne_top
    hMbdd htrans htight

/-- **Full `L²` Fréchet–Kolmogorov compactness theorem**. -/
theorem totallyBounded_L2_iff (K : Set (Lp ℂ 2 (volume : Measure E))) :
    TotallyBounded K ↔
      Bornology.IsBounded K ∧ HasUniformL2TailDecay K ∧ IsUniformlyL2Equicontinuous K :=
  ⟨fun h ↦ ⟨h.isBounded, h.hasUniformL2TailDecay, h.isUniformlyL2Equicontinuous⟩,
    fun ⟨hbdd, htail, hequi⟩ ↦
      totallyBounded_of_isBounded_of_equi_of_unifTight hbdd hequi htail.unifTight⟩

/-- **Pego's `L²` compactness theorem**: four-way equivalence among relative compactness, total
boundedness, simultaneous spatial/Fourier tail decay, and simultaneous spatial/Fourier
`L²`-equicontinuity for bounded subsets of `L²`. -/
theorem pegoCompactness_tfae {K : Set (Lp ℂ 2 (volume : Measure E))}
    (hbdd : Bornology.IsBounded K) :
    List.TFAE [ IsCompact (closure K), TotallyBounded K,
      HasUniformL2TailDecay K ∧ HasUniformL2TailDecay (𝓕 '' K),
      IsUniformlyL2Equicontinuous K ∧ IsUniformlyL2Equicontinuous (𝓕 '' K) ] := by
  tfae_have 1 → 2 := fun h ↦ h.totallyBounded.subset subset_closure
  tfae_have 2 → 3 := fun h ↦
    ⟨h.hasUniformL2TailDecay, h.isUniformlyL2Equicontinuous.hasUniformL2TailDecay_fourier⟩
  tfae_have 3 → 4 := fun h ↦
    ⟨h.2.isUniformlyL2Equicontinuous_of_fourier hbdd, h.1.isUniformlyL2Equicontinuous_fourier hbdd⟩
  tfae_have 4 → 2 := fun h ↦
    (totallyBounded_L2_iff K).mpr ⟨hbdd, h.2.hasUniformL2TailDecay_of_fourier, h.1⟩
  tfae_have 2 → 1 := fun h ↦ h.closure.isCompact_of_isClosed isClosed_closure
  tfae_finish

/-- **Pego's `L²` tail-decay compactness criterion** (total boundedness form). -/
theorem totallyBounded_iff_hasUniformL2TailDecay_and_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K) :
    TotallyBounded K ↔ HasUniformL2TailDecay K ∧ HasUniformL2TailDecay (𝓕 '' K) := by
  exact (pegoCompactness_tfae hbdd).out 2 3

/-- **Pego's `L²` tail-decay compactness criterion** (relative compactness form). -/
theorem isCompact_closure_iff_hasUniformL2TailDecay_and_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K) :
    IsCompact (closure K) ↔ HasUniformL2TailDecay K ∧ HasUniformL2TailDecay (𝓕 '' K) := by
  exact (pegoCompactness_tfae hbdd).out 1 3

/-- **Pego's `L²`-equicontinuity compactness criterion** (total boundedness form). -/
theorem totallyBounded_iff_isUniformlyL2Equicontinuous_and_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K) :
    TotallyBounded K ↔ IsUniformlyL2Equicontinuous K ∧ IsUniformlyL2Equicontinuous (𝓕 '' K) := by
  exact (pegoCompactness_tfae hbdd).out 2 4

/-- **Pego's `L²`-equicontinuity compactness criterion** (relative compactness form). -/
theorem isCompact_closure_iff_isUniformlyL2Equicontinuous_and_fourier
    {K : Set (Lp ℂ 2 (volume : Measure E))} (hbdd : Bornology.IsBounded K) :
    IsCompact (closure K) ↔
      IsUniformlyL2Equicontinuous K ∧ IsUniformlyL2Equicontinuous (𝓕 '' K) := by
  exact (pegoCompactness_tfae hbdd).out 1 4
end GeneralInnerProductSpace

/-- **Concrete Euclidean specialization of Pego's `L²` compactness theorem (`ℝⁿ`)**. -/
theorem pegoCompactness_euclideanSpace_tfae {n : ℕ}
    {K : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))}
    (hbdd : Bornology.IsBounded K) :
    List.TFAE [ IsCompact (closure K), TotallyBounded K,
      (∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ K,
          ∫ x in {x : EuclideanSpace ℝ (Fin n) | r < ‖x‖}, ‖f x‖ ^ 2 < ε) ∧
        (∀ ε > 0, ∃ R : ℝ, ∀ r ≥ R, ∀ f ∈ K,
          ∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r < ‖ξ‖}, ‖(𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 < ε),
      (∀ ε > 0, ∃ δ > 0, ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ < δ → ∀ f ∈ K,
          ∫ x : EuclideanSpace ℝ (Fin n), ‖f (x + y) - f x‖ ^ 2 < ε) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ < δ → ∀ f ∈ K,
          ∫ ξ : EuclideanSpace ℝ (Fin n),
            ‖(𝓕 f : Lp ℂ 2 volume) (ξ + ω) - (𝓕 f : Lp ℂ 2 volume) ξ‖ ^ 2 < ε) ] := by
  have hmain := pegoCompactness_tfae hbdd
  simp only [hasUniformL2TailDecay_def, isUniformlyL2Equicontinuous_def,
    Set.forall_mem_image] at hmain
  exact hmain

section Witnesses
private abbrev E₁ := EuclideanSpace ℝ (Fin 1)

private lemma volume_openUnitBox :
    volume (ball (EuclideanSpace.single 0 (1 / 2 : ℝ) : E₁) (1 / 2)) = 1 := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp)]; norm_num
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
  norm_num

/-- The unit-interval indicator `1_{(0, 1)}` (= `1_{[0, 1]}` a.e.) in `L²(ℝ¹)`. -/
def pegoUnitBoxLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
  indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne (1 : ℂ)
    (s := ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 2))

/-- Definitional unfolding of `pegoUnitBoxLp`. -/
theorem pegoUnitBoxLp_def :
    pegoUnitBoxLp = indicatorConstLp 2 measurableSet_ball measure_ball_lt_top.ne (1 : ℂ)
      (s := ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 2)) := by
  unfold pegoUnitBoxLp; rfl

@[simp, grind =]
theorem norm_pegoUnitBoxLp : ‖pegoUnitBoxLp‖ = 1 := by
  rw [pegoUnitBoxLp_def, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one,
    measureReal_def, volume_openUnitBox]; norm_num

/-- The compact translation arc `{translateLp (t • single 0 1) pegoUnitBoxLp | t ∈ [0, 1]}`. -/
def pegoCompactOrbit : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
  (fun t : ℝ ↦ Measure.translateLp volume 2 (t • EuclideanSpace.single 0 (1 : ℝ)) pegoUnitBoxLp) ''
    Icc (0 : ℝ) 1

/-- Definitional unfolding of `pegoCompactOrbit`. -/
theorem pegoCompactOrbit_def :
    pegoCompactOrbit = (fun t : ℝ ↦
      Measure.translateLp volume 2 (t • EuclideanSpace.single 0 (1 : ℝ)) pegoUnitBoxLp) ''
      Icc (0 : ℝ) 1 := by
  unfold pegoCompactOrbit; rfl

/-- **Positive witness**: `pegoCompactOrbit` is nonempty, compact, bounded of unit norm, and
satisfies all four equivalent assertions of `pegoCompactness_tfae`. -/
theorem pegoCompactOrbit_witness :
    pegoCompactOrbit.Nonempty ∧ IsCompact pegoCompactOrbit ∧
      Bornology.IsBounded pegoCompactOrbit ∧ (∀ f ∈ pegoCompactOrbit, ‖f‖ = 1) ∧
      TotallyBounded pegoCompactOrbit ∧ HasUniformL2TailDecay pegoCompactOrbit ∧
      HasUniformL2TailDecay (𝓕 '' pegoCompactOrbit) ∧
      IsUniformlyL2Equicontinuous pegoCompactOrbit ∧
      IsUniformlyL2Equicontinuous (𝓕 '' pegoCompactOrbit) := by
  have hcomp : IsCompact pegoCompactOrbit :=
    isCompact_Icc.image <| (Measure.continuous_translateLp (by norm_num) pegoUnitBoxLp).comp
      (continuous_id.smul continuous_const)
  have hbdd := hcomp.isBounded; have htb := hcomp.totallyBounded
  have hnorm : ∀ f ∈ pegoCompactOrbit, ‖f‖ = 1 := by
    rintro _ ⟨_, _, rfl⟩; rw [(Measure.translateLp volume 2 _).norm_map, norm_pegoUnitBoxLp]
  have h3 := (totallyBounded_iff_hasUniformL2TailDecay_and_fourier hbdd).mp htb
  have h4 := (totallyBounded_iff_isUniformlyL2Equicontinuous_and_fourier hbdd).mp htb
  exact ⟨⟨_, ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩⟩, hcomp, hbdd, hnorm, htb,
    h3.1, h3.2, h4.1, h4.2⟩

/-- The escaping integer-translate family `{translateLp (m • single 0 1) pegoUnitBoxLp | m : ℕ}`. -/
def pegoEscapingBoxOrbit : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) :=
  {f | ∃ m : ℕ,
    f = Measure.translateLp volume 2 (m • EuclideanSpace.single 0 (1 : ℝ)) pegoUnitBoxLp}

/-- Definitional unfolding of `pegoEscapingBoxOrbit`. -/
theorem pegoEscapingBoxOrbit_def :
    pegoEscapingBoxOrbit = {f | ∃ m : ℕ,
      f = Measure.translateLp volume 2 (m • EuclideanSpace.single 0 (1 : ℝ)) pegoUnitBoxLp} := by
  unfold pegoEscapingBoxOrbit; rfl

/-- Distinct integer translates of `pegoUnitBoxLp` lie at mutual `L²` distance `√2`. -/
theorem norm_pegoEscapingBox_sub {m k : ℕ} (hmk : m ≠ k) :
    ‖Measure.translateLp volume 2 (m • EuclideanSpace.single 0 (1 : ℝ)) pegoUnitBoxLp -
      Measure.translateLp volume 2 (k • EuclideanSpace.single 0 (1 : ℝ)) pegoUnitBoxLp‖ = √2 := by
  set e₀ : E₁ := EuclideanSpace.single 0 (1 : ℝ)
  let fn (n : ℕ) := Measure.translateLp volume 2 (n • e₀) pegoUnitBoxLp
  set s₀ : Set E₁ := ball (EuclideanSpace.single 0 (1 / 2 : ℝ)) (1 / 2)
  have hbox_ae : ⇑pegoUnitBoxLp =ᵐ[volume] s₀.indicator (fun _ ↦ (1 : ℂ)) := by
    rw [pegoUnitBoxLp_def]; exact indicatorConstLp_coeFn
  have hae (n : ℕ) := (Measure.coeFn_translateLp (n • e₀) pegoUnitBoxLp).trans
    ((measurePreserving_add_right volume (n • e₀)).quasiMeasurePreserving.ae_eq_comp hbox_ae)
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hge1 : (1 : ℝ) ≤ ‖m • e₀ - k • e₀‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ m e₀, ← Nat.cast_smul_eq_nsmul ℝ k e₀, ← sub_smul, norm_smul,
      he0_norm, mul_one, Real.norm_eq_abs]
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hdisj : ∀ᵐ x ∂volume, fn m x = 0 ∨ fn k x = 0 := by
    filter_upwards [hae m, hae k] with x hxm hxk
    by_cases hm_in : x + m • e₀ ∈ s₀
    · by_cases hk_in : x + k • e₀ ∈ s₀
      · exfalso
        have h1 : ‖m • e₀ - k • e₀‖ = dist (x + m • e₀) (x + k • e₀) := by
          rw [dist_eq_norm]; congr 1; abel
        have hlt1 : ‖m • e₀ - k • e₀‖ < 1 := by
          linarith [h1, dist_triangle (x + m • e₀) (EuclideanSpace.single 0 (1 / 2 : ℝ))
            (x + k • e₀), mem_ball.mp hm_in, mem_ball'.mp hk_in]
        linarith
      · exact Or.inr (hxk.trans (indicator_of_notMem hk_in _))
    · exact Or.inl (hxm.trans (indicator_of_notMem hm_in _))
  have hsq : ‖fn m - fn k‖ ^ 2 = 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (fn m - fn k)]
    have hae_sq : (fun x ↦ ‖(fn m - fn k) x‖ ^ 2) =ᵐ[volume]
        fun x ↦ ‖fn m x‖ ^ 2 + ‖fn k x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (fn m) (fn k), hdisj] with x hsub hor
      rw [hsub, Pi.sub_apply]; rcases hor with h0 | h0 <;> simp [h0]
    rw [integral_congr_ae hae_sq, integral_add (int_norm_sq (fn m)) (int_norm_sq (fn k)),
      Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
      (Measure.translateLp volume 2 (m • e₀)).norm_map,
      (Measure.translateLp volume 2 (k • e₀)).norm_map, norm_pegoUnitBoxLp]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp (by rw [hsq, Real.sq_sqrt zero_le_two])

/-- **Sharpness witness (`pegoEscapingBoxOrbit`)**: bounded of unit norm, uniformly
`L²`-equicontinuous, and `𝓕 '' pegoEscapingBoxOrbit` has uniform `L²` tail decay, yet
`pegoEscapingBoxOrbit` is **not** totally bounded and **fails** spatial `HasUniformL2TailDecay`. -/
theorem pegoEscapingBoxOrbit_sharpness :
    Bornology.IsBounded pegoEscapingBoxOrbit ∧ (∀ f ∈ pegoEscapingBoxOrbit, ‖f‖ = 1) ∧
      IsUniformlyL2Equicontinuous pegoEscapingBoxOrbit ∧
      HasUniformL2TailDecay (𝓕 '' pegoEscapingBoxOrbit) ∧
      ¬ TotallyBounded pegoEscapingBoxOrbit ∧ ¬ HasUniformL2TailDecay pegoEscapingBoxOrbit := by
  set e₀ : E₁ := EuclideanSpace.single 0 (1 : ℝ)
  let fn (n : ℕ) := Measure.translateLp volume 2 (n • e₀) pegoUnitBoxLp
  have hnorm : ∀ f ∈ pegoEscapingBoxOrbit, ‖f‖ = 1 := by
    rintro _ ⟨m, rfl⟩; rw [(Measure.translateLp volume 2 _).norm_map, norm_pegoUnitBoxLp]
  have hbdd : Bornology.IsBounded pegoEscapingBoxOrbit := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Lp ℂ 2 volume)]
    exact ⟨1, fun f hf ↦ by simp [mem_closedBall, dist_zero_right, hnorm f hf]⟩
  have hequi : IsUniformlyL2Equicontinuous pegoEscapingBoxOrbit := by
    rw [isUniformlyL2Equicontinuous_iff_norm_translateLp_sub]; intro ε hε
    obtain ⟨δ, hδ, hδ0⟩ := (isUniformlyL2Equicontinuous_iff_norm_translateLp_sub {pegoUnitBoxLp}).mp
      (isUniformlyL2Equicontinuous_singleton pegoUnitBoxLp) ε hε
    refine ⟨δ, hδ, ?_⟩; intro y hy f hf; rcases hf with ⟨m, rfl⟩
    have hcomm : Measure.translateLp volume 2 y (fn m) =
        Measure.translateLp volume 2 (m • e₀) (Measure.translateLp volume 2 y pegoUnitBoxLp) := by
      rw [← LinearIsometryEquiv.trans_apply, ← Measure.translateLp_add, add_comm,
        Measure.translateLp_add, LinearIsometryEquiv.trans_apply]
    rw [hcomm, ← map_sub, (Measure.translateLp volume 2 (m • e₀)).norm_map]
    exact hδ0 y hy pegoUnitBoxLp rfl
  have hFtail := hequi.hasUniformL2TailDecay_fourier
  have hnot_tb : ¬ TotallyBounded pegoEscapingBoxOrbit := by
    intro htb; obtain ⟨t, htfin, hcov⟩ := Metric.totallyBounded_iff.mp htb (1 / 2) (by norm_num)
    have hex (m : ℕ) : ∃ g : t, dist (fn m) (g : Lp ℂ 2 volume) < 1 / 2 := by
      obtain ⟨g, hgt, hdg⟩ := mem_iUnion₂.mp (hcov ⟨m, rfl⟩); exact ⟨⟨g, hgt⟩, mem_ball.mp hdg⟩
    choose c hc using hex; have : Finite t := htfin
    obtain ⟨m, k, hmk, hck⟩ := Finite.exists_ne_map_eq_of_infinite c
    have hdist : √2 < 1 := by
      calc √2 = dist (fn m) (fn k) := by rw [dist_eq_norm, norm_pegoEscapingBox_sub hmk]
        _ ≤ dist (fn m) (c m : Lp ℂ 2 volume) + dist (c m : Lp ℂ 2 volume) (fn k) :=
          dist_triangle _ _ _
        _ = dist (fn m) (c m : Lp ℂ 2 volume) + dist (fn k) (c k : Lp ℂ 2 volume) :=
          congr_arg₂ (· + ·) rfl (by rw [hck, dist_comm])
        _ < 1 / 2 + 1 / 2 := add_lt_add (hc m) (hc k)
        _ = 1 := by norm_num
    exact lt_irrefl _ ((by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two :
      (1 : ℝ) < √2).trans hdist)
  have hnot_tail : ¬ HasUniformL2TailDecay pegoEscapingBoxOrbit := fun htail ↦
    hnot_tb ((totallyBounded_iff_hasUniformL2TailDecay_and_fourier hbdd).mpr ⟨htail, hFtail⟩)
  exact ⟨hbdd, hnorm, hequi, hFtail, hnot_tb, hnot_tail⟩

/-- **Dual sharpness witness (`𝓕 '' pegoEscapingBoxOrbit`)**: bounded, has uniform spatial `L²`
tail decay, and its Fourier image is uniformly `L²`-equicontinuous, yet it is **neither** uniformly
`L²`-equicontinuous **nor** totally bounded. -/
theorem pegoModulatedBoxOrbit_sharpness :
    let K' : Set (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) := 𝓕 '' pegoEscapingBoxOrbit
    Bornology.IsBounded K' ∧ HasUniformL2TailDecay K' ∧ IsUniformlyL2Equicontinuous (𝓕 '' K') ∧
      ¬ IsUniformlyL2Equicontinuous K' ∧ ¬ TotallyBounded K' := by
  obtain ⟨hbdd, _, _, hFtail, _, hnot_tail⟩ := pegoEscapingBoxOrbit_sharpness; dsimp only
  let K' : Set (Lp ℂ 2 (volume : Measure E₁)) := 𝓕 '' pegoEscapingBoxOrbit
  have hbdd' : Bornology.IsBounded K' :=
    (Lp.fourierTransformₗᵢ E₁ ℂ).lipschitzWith.isBounded_image hbdd
  have hnot_equi' : ¬ IsUniformlyL2Equicontinuous K' := fun h ↦
    hnot_tail h.hasUniformL2TailDecay_of_fourier
  exact ⟨hbdd', hFtail, hFtail.isUniformlyL2Equicontinuous_fourier hbdd', hnot_equi',
    fun h ↦ hnot_equi' h.isUniformlyL2Equicontinuous⟩
end Witnesses
end MeasureTheory
