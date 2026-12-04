/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.BesselHankel.Plancherel
public import PaperLib.Analysis.Fourier.DunklTransform.Defs
public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import PaperLib.Analysis.Fourier.BesselHankel.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Density

/-!
# One-Dimensional Unitary Dunkl Transform and $L^2$ Plancherel Theorem

Constructs the canonical unitary one-dimensional Dunkl transform
`MeasureTheory.dunklTransform1D` on `Lp ℂ 2 (dunklMeasure1D k)` for all `-1 / 2 ≤ k` and proves the
`L²` Plancherel, Parseval, and reflection-inversion identities.

## Main declarations

* `MeasureTheory.lpReflect`, `MeasureTheory.coeFn_lpReflect`,
  `MeasureTheory.lpReflect_involutive`, `MeasureTheory.lpReflect_symm`: unitary reflection
  operator on `Lp ℂ 2 μ` for negation-invariant measures on `ℝ`.
* `MeasureTheory.smulMeasureLp2Equiv`, `MeasureTheory.dunklNegOneHalfEquiv`,
  `MeasureTheory.dunklParityEquiv`: measure-scaling and parity-splitting linear isometric
  equivalences on `L²`.
* `MeasureTheory.dunklTransform1D`, `MeasureTheory.norm_dunklTransform1D`,
  `MeasureTheory.inner_dunklTransform1D`, `MeasureTheory.dunklTransform1D_neg_one_half`,
  `MeasureTheory.dunklTransform1D_comp_self`, `MeasureTheory.dunklTransform1D_symm_eq_reflect`:
  unitary 1D Dunkl transform on `L²(μ_k)`, Plancherel/Parseval identities, `k = -1 / 2` Fourier
  specialization, and reflection inversion.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal NNReal Nat Real

namespace MeasureTheory

/-! ### 1. Reflection, Measure Scaling, and Parity Decomposition on `L²` -/

/-- Unitary reflection operator `f ↦ (x ↦ f (-x))` on `Lp ℂ 2 μ` for a negation-invariant
measure `μ` on `ℝ`. -/
def lpReflect (μ : Measure ℝ) [μ.IsNegInvariant] : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg μ)
    (Measure.measurePreserving_neg μ)
    (ae_of_all _ neg_neg)

/-- Almost-everywhere evaluation formula for `lpReflect`. -/
theorem coeFn_lpReflect (μ : Measure ℝ) [μ.IsNegInvariant] (f : Lp ℂ 2 μ) :
    ⇑(lpReflect μ f) =ᵐ[μ] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_neg μ) (Measure.measurePreserving_neg μ)
    (ae_of_all _ neg_neg) f

/-- `lpReflect μ` is an involution (`lpReflect μ (lpReflect μ f) = f`). -/
@[simp]
theorem lpReflect_involutive (μ : Measure ℝ) [μ.IsNegInvariant] (f : Lp ℂ 2 μ) :
    lpReflect μ (lpReflect μ f) = f := by
  refine Lp.ext ?_
  have hqmp := (Measure.measurePreserving_neg μ).quasiMeasurePreserving
  filter_upwards [coeFn_lpReflect μ (lpReflect μ f),
    hqmp.ae_eq_comp (coeFn_lpReflect μ f)] with x h1 h2
  dsimp only [Function.comp_apply] at h2
  rw [h1, h2, neg_neg]

/-- `(lpReflect μ).symm = lpReflect μ`. -/
@[simp]
theorem lpReflect_symm (μ : Measure ℝ) [μ.IsNegInvariant] :
    (lpReflect μ).symm = lpReflect μ := by
  refine LinearIsometryEquiv.ext fun f ↦ ?_
  apply (lpReflect μ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, lpReflect_involutive]

private lemma lpReflect_volume_eq :
    lpReflect (volume : Measure ℝ) = Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) := by
  refine LinearIsometryEquiv.ext fun f ↦ Lp.ext ?_
  filter_upwards [coeFn_lpReflect volume f,
    Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) f] with x h1 h2
  rw [h1, h2]; simp

private lemma dunklMeasure1D_ac_volume (k : ℝ) : dunklMeasure1D k ≪ volume := by
  rw [dunklMeasure1D_def]; exact withDensity_absolutelyContinuous _ _

/-- Lebesgue measure is absolutely continuous with respect to `dunklMeasure1D k` for
`-1 / 2 ≤ k`. -/
theorem volume_ac_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    volume ≪ dunklMeasure1D k := by
  rw [dunklMeasure1D_def]
  refine withDensity_absolutelyContinuous'
    (measurable_dunklWeight1D k).ennreal_ofReal.aemeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with x hx
  exact (ENNReal.ofReal_pos.mpr (dunklWeight1D_pos hk hx)).ne'

/-- Almost-everywhere equivalence between `dunklMeasure1D k` and Lebesgue measure for
`-1 / 2 ≤ k`. -/
theorem ae_dunklMeasure1D_iff_ae_volume {k : ℝ} (hk : -1 / 2 ≤ k) {P : ℝ → Prop} :
    (∀ᵐ x ∂(dunklMeasure1D k), P x) ↔ ∀ᵐ x ∂volume, P x :=
  ⟨fun h ↦ h.filter_mono (volume_ac_dunklMeasure1D hk).ae_le,
   fun h ↦ h.filter_mono (dunklMeasure1D_ac_volume k).ae_le⟩

/-- `dunklMeasure1D k` assigns strictly positive measure to every nonempty open subset of `ℝ`
for `-1 / 2 ≤ k`. -/
theorem isOpenPosMeasure_dunklMeasure1D {k : ℝ} (hk : -1 / 2 ≤ k) :
    (dunklMeasure1D k).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 ↦ ?_⟩
  have hvol : volume U = 0 := volume_ac_dunklMeasure1D hk h0
  exact (hU.measure_pos volume hne).ne' hvol

/-- The subtype inclusion `PosHalfLine → ℝ` is quasi-measure-preserving from
`besselMeasure1DSub α` to Lebesgue measure. -/
theorem quasiMeasurePreserving_coe_besselMeasure1DSub (α : ℝ) :
    QuasiMeasurePreserving (Subtype.val : PosHalfLine → ℝ) (besselMeasure1DSub α) volume :=
  ⟨continuous_subtype_val.measurable.aemeasurable,
   by rw [map_coe_besselMeasure1DSub]; exact withDensity_absolutelyContinuous _ _⟩

private lemma volume_image_eq_zero_of_besselMeasure1DSub_eq_zero (α : ℝ)
    {N : Set PosHalfLine} (hN : besselMeasure1DSub α N = 0) :
    volume (Subtype.val '' N) = 0 := by
  obtain ⟨M, hNM, hM_meas, _⟩ := exists_measurable_superset_of_null hN
  have him_meas : MeasurableSet (Subtype.val '' M) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hM_meas
  have hsub : Subtype.val '' M ⊆ Set.Ioi (0 : ℝ) := by rintro _ ⟨y, _, rfl⟩; exact y.prop
  have hb_zero : besselMeasure1D α (Subtype.val '' M) = 0 := by
    rwa [← besselMeasure1DSub_apply α hM_meas]
  rw [besselMeasure1D_def, withDensity_apply _ him_meas,
    setLIntegral_congr_fun him_meas (fun x hx ↦ ite_eq_left (mem_Ioi.mp (hsub hx)))] at hb_zero
  rw [lintegral_eq_zero_iff' (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ α))
    (by fun_prop)] at hb_zero
  have hbot : ∀ᵐ x ∂(volume.restrict (Subtype.val '' M)), False := by
    filter_upwards [hb_zero, ae_restrict_mem him_meas] with x h0 hx
    exact (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (mem_Ioi.mp (hsub hx)) α)).ne' h0
  have hvol_M : volume (Subtype.val '' M) = 0 := by
    rw [← Measure.restrict_eq_zero, ← Measure.measure_univ_eq_zero,
      show (Set.univ : Set ℝ) = {x : ℝ | ¬ False} by ext; simp]
    exact ae_iff.mp hbot
  exact measure_mono_null (Set.image_mono hNM) hvol_M

/-- Transfers a `besselMeasure1DSub α`-almost-everywhere property on `PosHalfLine` to a
Lebesgue-almost-everywhere property on `(0, ∞)`. -/
theorem ae_Ioi_of_ae_besselMeasure1DSub (α : ℝ) {P : PosHalfLine → Prop}
    (hP : ∀ᵐ y : PosHalfLine ∂(besselMeasure1DSub α), P y) :
    ∀ᵐ x : ℝ ∂volume, ∀ hx : 0 < x, P ⟨x, hx⟩ := by
  have hN : besselMeasure1DSub α {y : PosHalfLine | ¬ P y} = 0 := ae_iff.mp hP
  filter_upwards [compl_mem_ae_iff.mpr
    (volume_image_eq_zero_of_besselMeasure1DSub_eq_zero α hN)] with x hx hx0
  by_contra hnp
  exact hx ⟨⟨x, hx0⟩, hnp, rfl⟩

/-- Measure-scaling linear isometric equivalence
`Lp ℂ 2 (ENNReal.ofReal c • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ` for `0 < c`, scaling representatives
by `√c`. -/
def smulMeasureLp2Equiv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {c : ℝ} (hc : 0 < c) :
    Lp ℂ 2 (ENNReal.ofReal c • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  (TauCeti.castLpₗᵢ (withDensity_const (μ := μ) (ENNReal.ofReal c)).symm).trans
    (TauCeti.weightL2Isometry ℂ μ (fun _ ↦ c) (ae_of_all _ fun _ ↦ hc)
      measurable_const.aemeasurable)

/-- Canonical linear isometric equivalence between `Lp ℂ 2 (dunklMeasure1D (-1 / 2))` and
`Lp ℂ 2 (volume : Measure ℝ)`, scaling representatives by `(2π)^{-1/4}`. -/
def dunklNegOneHalfEquiv :
    Lp ℂ 2 (dunklMeasure1D (-1 / 2)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  (TauCeti.castLpₗᵢ dunklMeasure1D_neg_one_half).trans
    (smulMeasureLp2Equiv (volume : Measure ℝ) (by positivity))

/-- Almost-everywhere evaluation formula for `dunklNegOneHalfEquiv`. -/
theorem coeFn_dunklNegOneHalfEquiv (f : Lp ℂ 2 (dunklMeasure1D (-1 / 2))) :
    ⇑(dunklNegOneHalfEquiv f) =ᵐ[volume]
      fun x ↦ ((Real.sqrt (Real.sqrt (2 * π))⁻¹ : ℝ) : ℂ) * f x := by
  let f1 : Lp ℂ 2 (ENNReal.ofReal (Real.sqrt (2 * π))⁻¹ • (volume : Measure ℝ)) :=
    TauCeti.castLpₗᵢ (𝕜 := ℂ) dunklMeasure1D_neg_one_half f
  let f2 : Lp ℂ 2 ((volume : Measure ℝ).withDensity
      (fun _ ↦ ENNReal.ofReal (Real.sqrt (2 * π))⁻¹)) :=
    TauCeti.castLpₗᵢ (𝕜 := ℂ) (withDensity_const (μ := volume)
      (ENNReal.ofReal (Real.sqrt (2 * π))⁻¹)).symm f1
  filter_upwards [TauCeti.coeFn_weightL2Isometry (𝕜 := ℂ) (volume : Measure ℝ)
    (fun _ ↦ (Real.sqrt (2 * π))⁻¹) (ae_of_all _ fun _ ↦ by positivity)
    measurable_const.aemeasurable f2] with x hx
  change ⇑(TauCeti.weightL2Isometry ℂ (volume : Measure ℝ)
    (fun _ ↦ (Real.sqrt (2 * π))⁻¹) _ _ f2) x = _
  rw [hx, TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ, Complex.real_smul]

/-- Almost-everywhere evaluation formula for `dunklNegOneHalfEquiv.symm`. -/
theorem coeFn_dunklNegOneHalfEquiv_symm (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(dunklNegOneHalfEquiv.symm g) =ᵐ[volume]
      fun x ↦ (((Real.sqrt (Real.sqrt (2 * π))⁻¹)⁻¹ : ℝ) : ℂ) * g x := by
  filter_upwards [TauCeti.coeFn_weightL2Isometry_symm (𝕜 := ℂ) (volume : Measure ℝ)
    (fun _ ↦ (Real.sqrt (2 * π))⁻¹) (ae_of_all _ fun _ ↦ by positivity)
    measurable_const.aemeasurable g] with x hx
  rw [dunklNegOneHalfEquiv, smulMeasureLp2Equiv, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply]
  simp_rw [TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ]
  rw [hx, Complex.real_smul]

/-- Normalization factor `(2^k * Real.Gamma (k + 1))⁻¹/²` for the 1D Dunkl parity isometry. -/
@[expose] def dunklScale (k : ℝ) : ℂ :=
  ((Real.sqrt (2 ^ k * Real.Gamma (k + 1))⁻¹ : ℝ) : ℂ)

/-- Definitional unfolding of `dunklScale`. -/
theorem dunklScale_def (k : ℝ) :
    dunklScale k = ((Real.sqrt (2 ^ k * Real.Gamma (k + 1))⁻¹ : ℝ) : ℂ) := rfl

private lemma dunklScale_ne_zero {k : ℝ} (hk : -1 / 2 < k) : dunklScale k ≠ 0 := by
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  unfold dunklScale
  exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < (2 ^ k * Real.Gamma (k + 1))⁻¹)).ne'

/-- Even parity component of `f : ℝ → ℂ` on `(0, ∞)` scaled by `dunklScale k`. -/
@[expose] def dunklEvenPart (k : ℝ) (f : ℝ → ℂ) (x : PosHalfLine) : ℂ :=
  dunklScale k * ((f x.val + f (-x.val)) / 2)

/-- Evaluation formula for `dunklEvenPart`. -/
@[simp]
theorem dunklEvenPart_apply (k : ℝ) (f : ℝ → ℂ) (x : PosHalfLine) :
    dunklEvenPart k f x = dunklScale k * ((f x.val + f (-x.val)) / 2) := rfl

/-- Odd parity component of `f : ℝ → ℂ` on `(0, ∞)` scaled by `dunklScale k`. -/
@[expose] def dunklOddPart (k : ℝ) (f : ℝ → ℂ) (x : PosHalfLine) : ℂ :=
  dunklScale k * ((f x.val - f (-x.val)) / (2 * (x.val : ℂ)))

/-- Evaluation formula for `dunklOddPart`. -/
@[simp]
theorem dunklOddPart_apply (k : ℝ) (f : ℝ → ℂ) (x : PosHalfLine) :
    dunklOddPart k f x = dunklScale k * ((f x.val - f (-x.val)) / (2 * (x.val : ℂ))) := rfl

/-- Reconstruction of a function on `ℝ` from its scaled even and odd components `g₀, g₁` on
`(0, ∞)`. -/
@[expose] def dunklParityRecon (k : ℝ) (g₀ g₁ : PosHalfLine → ℂ) (x : ℝ) : ℂ :=
  if hx : 0 < x then
    (dunklScale k)⁻¹ * (g₀ ⟨x, hx⟩ + (x : ℂ) * g₁ ⟨x, hx⟩)
  else if hx' : x < 0 then
    (dunklScale k)⁻¹ * (g₀ ⟨-x, neg_pos.mpr hx'⟩ + (x : ℂ) * g₁ ⟨-x, neg_pos.mpr hx'⟩)
  else 0

/-- Evaluation of `dunklParityRecon` on `(0, ∞)`. -/
@[simp]
theorem dunklParityRecon_of_pos {k : ℝ} (g₀ g₁ : PosHalfLine → ℂ) {x : ℝ} (hx : 0 < x) :
    dunklParityRecon k g₀ g₁ x = (dunklScale k)⁻¹ * (g₀ ⟨x, hx⟩ + (x : ℂ) * g₁ ⟨x, hx⟩) :=
  dite_eq_left hx

/-- Evaluation of `dunklParityRecon` on `(-∞, 0)`. -/
@[simp]
theorem dunklParityRecon_of_neg {k : ℝ} (g₀ g₁ : PosHalfLine → ℂ) {x : ℝ} (hx : x < 0) :
    dunklParityRecon k g₀ g₁ x =
      (dunklScale k)⁻¹ * (g₀ ⟨-x, neg_pos.mpr hx⟩ + (x : ℂ) * g₁ ⟨-x, neg_pos.mpr hx⟩) := by
  have hnot : ¬ (0 < x) := by linarith
  rw [dunklParityRecon, dite_eq_right hnot, dite_eq_left hx]

/-- Evaluation of `dunklParityRecon` at `0`. -/
@[simp]
theorem dunklParityRecon_zero (k : ℝ) (g₀ g₁ : PosHalfLine → ℂ) :
    dunklParityRecon k g₀ g₁ 0 = 0 := by
  simp [dunklParityRecon]

private lemma measurable_dunklEvenPart (k : ℝ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (dunklEvenPart k f) :=
  measurable_const.mul
    (((hf.comp continuous_subtype_val.measurable).add
      (hf.comp continuous_subtype_val.measurable.neg)).div_const 2)

private lemma measurable_dunklOddPart (k : ℝ) {f : ℝ → ℂ} (hf : Measurable f) :
    Measurable (dunklOddPart k f) :=
  measurable_const.mul
    (((hf.comp continuous_subtype_val.measurable).sub
      (hf.comp continuous_subtype_val.measurable.neg)).div
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        continuous_subtype_val.measurable)))

private lemma measurable_dunklParityRecon (k : ℝ) {g₀ g₁ : PosHalfLine → ℂ}
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    Measurable (dunklParityRecon k g₀ g₁) := by
  let c : ℂ := (dunklScale k)⁻¹
  have h1 : Measurable fun x : ℝ ↦
      if hx : x ∈ Set.Ioi (0 : ℝ) then c * (g₀ ⟨x, hx⟩ + (x : ℂ) * g₁ ⟨x, hx⟩) else 0 :=
    (measurable_const.mul (hg₀.add ((Complex.continuous_ofReal.measurable.comp
      continuous_subtype_val.measurable).mul hg₁))).dite measurable_const measurableSet_Ioi
  have hneg : Measurable fun x : Set.Iio (0 : ℝ) ↦
      (⟨-x.val, neg_pos.mpr (mem_Iio.mp x.prop)⟩ : PosHalfLine) :=
    continuous_subtype_val.measurable.neg.subtype_mk
  have h2 : Measurable fun x : ℝ ↦ if hx : x ∈ Set.Iio (0 : ℝ) then
      c * (g₀ ⟨-x, neg_pos.mpr (mem_Iio.mp hx)⟩ +
        (x : ℂ) * g₁ ⟨-x, neg_pos.mpr (mem_Iio.mp hx)⟩) else 0 :=
    (measurable_const.mul ((hg₀.comp hneg).add ((Complex.continuous_ofReal.measurable.comp
      continuous_subtype_val.measurable).mul (hg₁.comp hneg)))).dite
      measurable_const measurableSet_Iio
  have heq : dunklParityRecon k g₀ g₁ = fun x ↦
      (if hx : x ∈ Set.Ioi (0 : ℝ) then c * (g₀ ⟨x, hx⟩ + (x : ℂ) * g₁ ⟨x, hx⟩) else 0) +
      (if hx : x ∈ Set.Iio (0 : ℝ) then c * (g₀ ⟨-x, neg_pos.mpr (mem_Iio.mp hx)⟩ +
        (x : ℂ) * g₁ ⟨-x, neg_pos.mpr (mem_Iio.mp hx)⟩) else 0) := by
    ext x; unfold dunklParityRecon; simp only [c]
    by_cases hpos : 0 < x
    · have hpos' : x ∈ Set.Ioi (0 : ℝ) := hpos
      have hneg2 : x ∉ Set.Iio (0 : ℝ) := by rw [mem_Iio]; linarith
      rw [dite_eq_left hpos, dite_eq_left hpos', dite_eq_right hneg2, add_zero]
    · by_cases hneg1 : x < 0
      · have hpos' : x ∉ Set.Ioi (0 : ℝ) := hpos
        have hneg2 : x ∈ Set.Iio (0 : ℝ) := hneg1
        rw [dite_eq_right hpos, dite_eq_left hneg1, dite_eq_right hpos', dite_eq_left hneg2,
          zero_add]
      · have hpos' : x ∉ Set.Ioi (0 : ℝ) := hpos
        have hneg2 : x ∉ Set.Iio (0 : ℝ) := hneg1
        rw [dite_eq_right hpos, dite_eq_right hneg1, dite_eq_right hpos', dite_eq_right hneg2,
          add_zero]
  rw [heq]; exact h1.add h2

/-- Positive-halfline formula `dunklWeight1D k x = x^(2k + 1) / (2 * 2^k * Γ(k + 1))` for
`0 < x`. -/
theorem dunklWeight1D_of_pos {k x : ℝ} (hx : 0 < x) :
    dunklWeight1D k x = x ^ (2 * k + 1) / (2 * (2 ^ k * Real.Gamma (k + 1))) := by
  rw [dunklWeight1D_def, abs_of_pos hx, show k + 1 = k + (1 : ℝ) by ring,
    Real.rpow_add two_pos, Real.rpow_one]
  ring

private lemma lintegral_dunklMeasure1D_eq_setLIntegral_Ioi (k : ℝ) {h : ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ x, h x ∂(dunklMeasure1D k) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (dunklWeight1D k x) * (h x + h (-x)) := by
  rw [dunklMeasure1D_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_dunklWeight1D k).ennreal_ofReal hh,
    ← lintegral_add_compl (s := Set.Iio (0 : ℝ)) _ measurableSet_Iio]
  have hIic : (Set.Iio (0 : ℝ))ᶜ = Set.Ici (0 : ℝ) := by ext x; simp
  have hpos : ∫⁻ x in (Set.Iio (0 : ℝ))ᶜ,
      ((fun x ↦ ENNReal.ofReal (dunklWeight1D k x)) * h) x =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (dunklWeight1D k x) * h x := by
    rw [hIic, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]; rfl
  have hneg : ∫⁻ x in Set.Iio (0 : ℝ),
      ((fun x ↦ ENNReal.ofReal (dunklWeight1D k x)) * h) x =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (dunklWeight1D k x) * h (-x) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
        (((measurable_dunklWeight1D k).ennreal_ofReal.mul hh).indicator measurableSet_Iio)]
    congr 1 with x
    by_cases hx : 0 < x
    · have hnx : -x < 0 := by linarith
      simp [hx, hnx, Pi.mul_apply, dunklWeight1D_neg]
    · have hnx : ¬ (-x < 0) := by linarith
      simp [hx, hnx]
  have hm1 : Measurable fun x : ℝ ↦ ENNReal.ofReal (dunklWeight1D k x) * h x :=
    (measurable_dunklWeight1D k).ennreal_ofReal.mul hh
  rw [hneg, hpos, add_comm, ← lintegral_add_left hm1]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← mul_add]

private lemma enorm_sq_eq_ofReal_norm_sq (z : ℂ) :
    ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg z) 2]

private lemma real_parity_norm_sq_identity {k x : ℝ} (hk : -1 / 2 < k) (hx : 0 < x)
    (a b : ℂ) :
    dunklWeight1D k x * (‖a‖ ^ 2 + ‖b‖ ^ 2) =
      x ^ (2 * k + 1) * ‖dunklScale k * ((a + b) / 2)‖ ^ 2 +
        x ^ (2 * k + 3) * ‖dunklScale k * ((a - b) / (2 * (x : ℂ)))‖ ^ 2 := by
  have hΓ : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hck : 0 < (2 ^ k * Real.Gamma (k + 1))⁻¹ := by positivity
  set s : ℝ := Real.sqrt (2 ^ k * Real.Gamma (k + 1))⁻¹
  have hs_sq : s ^ 2 = (2 ^ k * Real.Gamma (k + 1))⁻¹ := Real.sq_sqrt hck.le
  have hx3 : x ^ (2 * k + 3) = x ^ (2 * k + 1) * x ^ 2 := by
    rw [show 2 * k + 3 = (2 * k + 1) + (2 : ℝ) by ring, Real.rpow_add hx, Real.rpow_two]
  have hdiv : (a - b) / (2 * (x : ℂ)) = (a - b) / ((2 * x : ℝ) : ℂ) := by push_cast; rfl
  rw [hdiv]
  unfold dunklScale
  simp only [norm_mul, Complex.norm_real, mul_pow]
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), hs_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  rw [dunklWeight1D_of_pos hx, hx3]
  have h2k : (2 : ℝ) ^ k ≠ 0 := (Real.rpow_pos_of_pos two_pos k).ne'
  field_simp [h2k, hΓ.ne', hx.ne']; ring

private lemma lintegral_norm_sq_dunklMeasure1D {k : ℝ} (hk : -1 / 2 < k)
    {f : ℝ → ℂ} (hf : Measurable f) :
    ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(dunklMeasure1D k) =
      (∫⁻ x : PosHalfLine, ‖dunklEvenPart k f x‖ₑ ^ (2 : ℝ) ∂(besselMeasure1DSub (2 * k + 1))) +
        (∫⁻ x : PosHalfLine, ‖dunklOddPart k f x‖ₑ ^ (2 : ℝ)
          ∂(besselMeasure1DSub (2 * k + 3))) := by
  have hm_f : Measurable fun x : ℝ ↦ ‖f x‖ₑ ^ (2 : ℝ) := hf.eNorm.pow_const 2
  have hm_e : Measurable fun x : PosHalfLine ↦ ‖dunklEvenPart k f x‖ₑ ^ (2 : ℝ) :=
    (measurable_dunklEvenPart k hf).eNorm.pow_const 2
  have hm_o : Measurable fun x : PosHalfLine ↦ ‖dunklOddPart k f x‖ₑ ^ (2 : ℝ) :=
    (measurable_dunklOddPart k hf).eNorm.pow_const 2
  rw [lintegral_dunklMeasure1D_eq_setLIntegral_Ioi k hm_f]
  let ge : ℝ → ℝ≥0∞ :=
    fun x ↦ if hx : x ∈ Set.Ioi (0 : ℝ) then ‖dunklEvenPart k f ⟨x, hx⟩‖ₑ ^ (2 : ℝ) else 0
  let go : ℝ → ℝ≥0∞ :=
    fun x ↦ if hx : x ∈ Set.Ioi (0 : ℝ) then ‖dunklOddPart k f ⟨x, hx⟩‖ₑ ^ (2 : ℝ) else 0
  have hge_m : Measurable ge := hm_e.dite measurable_const measurableSet_Ioi
  have hgo_m : Measurable go := hm_o.dite measurable_const measurableSet_Ioi
  have he_eq : ∫⁻ x : PosHalfLine, ‖dunklEvenPart k f x‖ₑ ^ (2 : ℝ)
        ∂(besselMeasure1DSub (2 * k + 1)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (2 * k + 1)) * ge x := by
    rw [← lintegral_besselMeasure1DSub_eq_setLIntegral (2 * k + 1) hge_m]
    exact lintegral_congr fun x ↦ by dsimp only [ge]; rw [dite_eq_left x.prop]
  have ho_eq : ∫⁻ x : PosHalfLine, ‖dunklOddPart k f x‖ₑ ^ (2 : ℝ)
        ∂(besselMeasure1DSub (2 * k + 3)) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ (2 * k + 3)) * go x := by
    rw [← lintegral_besselMeasure1DSub_eq_setLIntegral (2 * k + 3) hgo_m]
    exact lintegral_congr fun x ↦ by dsimp only [go]; rw [dite_eq_left x.prop]
  have hm_ge : Measurable fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * k + 1)) * ge x :=
    ((measurable_id.pow_const (2 * k + 1)).ennreal_ofReal).mul hge_m
  rw [he_eq, ho_eq, ← lintegral_add_left hm_ge]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [enorm_sq_eq_ofReal_norm_sq (f x), enorm_sq_eq_ofReal_norm_sq (f (-x)),
    ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_mul (dunklWeight1D_nonneg hk.le x)]
  simp only [ge, go, dite_eq_left hx, dunklEvenPart, dunklOddPart, enorm_sq_eq_ofReal_norm_sq]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hx0.le _),
    ← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (sq_nonneg _)),
    real_parity_norm_sq_identity hk hx0 (f x) (f (-x))]

private lemma memLp_two_iff_lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℂ} (hg : AEStronglyMeasurable g μ) :
    MemLp g 2 μ ↔ ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  simp only [ENNReal.toReal_ofNat, one_div]
  exact ENNReal.rpow_lt_top_iff_of_pos (by norm_num)

private lemma norm_sq_eq_toReal_lintegral_enorm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ).toReal := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable g)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]

private lemma ae_dunklEvenPart_of_ae_volume (k : ℝ) {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g) :
    dunklEvenPart k f =ᵐ[besselMeasure1DSub (2 * k + 1)] dunklEvenPart k g := by
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [(quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 1)).ae_eq_comp hfg,
    (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 1)).ae_eq_comp hneg] with x h1 h2
  dsimp only [Function.comp_apply] at h1 h2; simp only [dunklEvenPart, h1, h2]

private lemma ae_dunklOddPart_of_ae_volume (k : ℝ) {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g) :
    dunklOddPart k f =ᵐ[besselMeasure1DSub (2 * k + 3)] dunklOddPart k g := by
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [(quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 3)).ae_eq_comp hfg,
    (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 3)).ae_eq_comp hneg] with x h1 h2
  dsimp only [Function.comp_apply] at h1 h2; simp only [dunklOddPart, h1, h2]

private lemma memLp_dunklEvenPart {k : ℝ} (hk : -1 / 2 < k) (f : Lp ℂ 2 (dunklMeasure1D k)) :
    MemLp (dunklEvenPart k f) 2 (besselMeasure1DSub (2 * k + 1)) := by
  set f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hlt : ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂(dunklMeasure1D k) < ⊤ :=
    (memLp_two_iff_lintegral_enorm_sq_lt_top hf₀_m.aestronglyMeasurable).mp
      ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
  rw [lintegral_norm_sq_dunklMeasure1D hk hf₀_m, ENNReal.add_lt_top] at hlt
  exact ((memLp_two_iff_lintegral_enorm_sq_lt_top
    (measurable_dunklEvenPart k hf₀_m).aestronglyMeasurable).mpr hlt.1).ae_eq
    (ae_dunklEvenPart_of_ae_volume k
      ((ae_dunklMeasure1D_iff_ae_volume hk.le).mp (Lp.aestronglyMeasurable f).ae_eq_mk)).symm

private lemma memLp_dunklOddPart {k : ℝ} (hk : -1 / 2 < k) (f : Lp ℂ 2 (dunklMeasure1D k)) :
    MemLp (dunklOddPart k f) 2 (besselMeasure1DSub (2 * k + 3)) := by
  set f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hlt : ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂(dunklMeasure1D k) < ⊤ :=
    (memLp_two_iff_lintegral_enorm_sq_lt_top hf₀_m.aestronglyMeasurable).mp
      ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
  rw [lintegral_norm_sq_dunklMeasure1D hk hf₀_m, ENNReal.add_lt_top] at hlt
  exact ((memLp_two_iff_lintegral_enorm_sq_lt_top
    (measurable_dunklOddPart k hf₀_m).aestronglyMeasurable).mpr hlt.2).ae_eq
    (ae_dunklOddPart_of_ae_volume k
      ((ae_dunklMeasure1D_iff_ae_volume hk.le).mp (Lp.aestronglyMeasurable f).ae_eq_mk)).symm

/-- Almost-everywhere congruence of `dunklParityRecon` under `besselMeasure1DSub`
almost-everywhere equalities. -/
theorem dunklParityRecon_ae_eq {k : ℝ} (hk : -1 / 2 < k)
    {g₀ g₀' g₁ g₁' : PosHalfLine → ℂ}
    (h0 : g₀ =ᵐ[besselMeasure1DSub (2 * k + 1)] g₀')
    (h1 : g₁ =ᵐ[besselMeasure1DSub (2 * k + 3)] g₁') :
    dunklParityRecon k g₀ g₁ =ᵐ[dunklMeasure1D k] dunklParityRecon k g₀' g₁' := by
  have hp0 := ae_Ioi_of_ae_besselMeasure1DSub (2 * k + 1) h0
  have hp1 := ae_Ioi_of_ae_besselMeasure1DSub (2 * k + 3) h1
  have hn0 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hp0
  have hn1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hp1
  refine (ae_dunklMeasure1D_iff_ae_volume hk.le).mpr ?_
  filter_upwards [hp0, hp1, hn0, hn1] with x hxp0 hxp1 hxn0 hxn1
  unfold dunklParityRecon
  split_ifs with hx hx'
  · rw [hxp0 hx, hxp1 hx]
  · rw [hxn0 (neg_pos.mpr hx'), hxn1 (neg_pos.mpr hx')]
  · rfl

private lemma dunklEvenPart_parityRecon {k : ℝ} (hk : -1 / 2 < k)
    (g₀ g₁ : PosHalfLine → ℂ) :
    dunklEvenPart k (dunklParityRecon k g₀ g₁) = g₀ := by
  have hsc : dunklScale k ≠ 0 := dunklScale_ne_zero hk
  ext x
  have hx : 0 < x.val := mem_Ioi.mp x.prop
  have hnx : ¬ (0 < -x.val) := by linarith
  have hnx' : -x.val < 0 := by linarith
  unfold dunklEvenPart dunklParityRecon
  rw [dite_eq_left hx, dite_eq_right hnx, dite_eq_left hnx',
    show (⟨- -x.val, neg_pos.mpr hnx'⟩ : PosHalfLine) = x from Subtype.ext (neg_neg x.val),
    show (⟨x.val, hx⟩ : PosHalfLine) = x from Subtype.ext rfl]
  simp only [Complex.ofReal_neg]
  field_simp [hsc]; ring

private lemma dunklOddPart_parityRecon {k : ℝ} (hk : -1 / 2 < k)
    (g₀ g₁ : PosHalfLine → ℂ) :
    dunklOddPart k (dunklParityRecon k g₀ g₁) = g₁ := by
  have hsc : dunklScale k ≠ 0 := dunklScale_ne_zero hk
  ext x
  have hx : 0 < x.val := mem_Ioi.mp x.prop
  have hnx : ¬ (0 < -x.val) := by linarith
  have hnx' : -x.val < 0 := by linarith
  unfold dunklOddPart dunklParityRecon
  rw [dite_eq_left hx, dite_eq_right hnx, dite_eq_left hnx',
    show (⟨- -x.val, neg_pos.mpr hnx'⟩ : PosHalfLine) = x from Subtype.ext (neg_neg x.val),
    show (⟨x.val, hx⟩ : PosHalfLine) = x from Subtype.ext rfl]
  have hxc : (x.val : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  simp only [Complex.ofReal_neg]
  field_simp [hsc, hxc]; ring

private lemma memLp_dunklParityRecon {k : ℝ} (hk : -1 / 2 < k)
    (g₀ : Lp ℂ 2 (besselMeasure1DSub (2 * k + 1)))
    (g₁ : Lp ℂ 2 (besselMeasure1DSub (2 * k + 3))) :
    MemLp (dunklParityRecon k g₀ g₁) 2 (dunklMeasure1D k) := by
  set g₀' : PosHalfLine → ℂ := (Lp.aestronglyMeasurable g₀).mk g₀
  set g₁' : PosHalfLine → ℂ := (Lp.aestronglyMeasurable g₁).mk g₁
  have hg₀_m : Measurable g₀' := (Lp.aestronglyMeasurable g₀).stronglyMeasurable_mk.measurable
  have hg₁_m : Measurable g₁' := (Lp.aestronglyMeasurable g₁).stronglyMeasurable_mk.measurable
  have hF_m : Measurable (dunklParityRecon k g₀' g₁') :=
    measurable_dunklParityRecon k hg₀_m hg₁_m
  have hlt0 : ∫⁻ x : PosHalfLine, ‖g₀' x‖ₑ ^ (2 : ℝ) ∂(besselMeasure1DSub (2 * k + 1)) < ⊤ :=
    (memLp_two_iff_lintegral_enorm_sq_lt_top hg₀_m.aestronglyMeasurable).mp
      ((Lp.memLp g₀).ae_eq (Lp.aestronglyMeasurable g₀).ae_eq_mk)
  have hlt1 : ∫⁻ x : PosHalfLine, ‖g₁' x‖ₑ ^ (2 : ℝ) ∂(besselMeasure1DSub (2 * k + 3)) < ⊤ :=
    (memLp_two_iff_lintegral_enorm_sq_lt_top hg₁_m.aestronglyMeasurable).mp
      ((Lp.memLp g₁).ae_eq (Lp.aestronglyMeasurable g₁).ae_eq_mk)
  have hltF : ∫⁻ x, ‖dunklParityRecon k g₀' g₁' x‖ₑ ^ (2 : ℝ) ∂(dunklMeasure1D k) < ⊤ := by
    rw [lintegral_norm_sq_dunklMeasure1D hk hF_m, dunklEvenPart_parityRecon hk,
      dunklOddPart_parityRecon hk]
    exact ENNReal.add_lt_top.mpr ⟨hlt0, hlt1⟩
  exact ((memLp_two_iff_lintegral_enorm_sq_lt_top hF_m.aestronglyMeasurable).mpr hltF).ae_eq
    (dunklParityRecon_ae_eq hk (Lp.aestronglyMeasurable g₀).ae_eq_mk.symm
      (Lp.aestronglyMeasurable g₁).ae_eq_mk.symm)

private lemma withLp_prod_ext {A B : Type*}
    {x y : WithLp 2 (A × B)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  rcases x with ⟨⟨x1, x2⟩⟩; rcases y with ⟨⟨y1, y2⟩⟩; simp_all

/-- Parity decomposition linear isometric equivalence splitting `Lp ℂ 2 (dunklMeasure1D k)` into
even and odd components on `(0, ∞)` with Bessel weights `2 * k + 1` and `2 * k + 3` for
`-1 / 2 < k`:
`f ↦ (√c_k * (f(x) + f(-x)) / 2, √c_k * (f(x) - f(-x)) / (2 * x))`,
where `c_k = (2^k * Real.Gamma (k + 1))⁻¹`. -/
def dunklParityEquiv (k : ℝ) (hk : -1 / 2 < k) :
    Lp ℂ 2 (dunklMeasure1D k) ≃ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * k + 1)) ×
        Lp ℂ 2 (besselMeasure1DSub (2 * k + 3))) where
  toFun f := WithLp.toLp 2
    ((memLp_dunklEvenPart hk f).toLp (dunklEvenPart k f),
     (memLp_dunklOddPart hk f).toLp (dunklOddPart k f))
  invFun g := (memLp_dunklParityRecon hk g.fst g.snd).toLp
    (dunklParityRecon k g.fst g.snd)
  map_add' f₁ f₂ := by
    have hadd := (ae_dunklMeasure1D_iff_ae_volume hk.le).mp (Lp.coeFn_add f₁ f₂)
    refine withLp_prod_ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(memLp_dunklEvenPart hk (f₁ + f₂)).coeFn_toLp,
        Lp.coeFn_add ((memLp_dunklEvenPart hk f₁).toLp (dunklEvenPart k f₁))
          ((memLp_dunklEvenPart hk f₂).toLp (dunklEvenPart k f₂)),
        (memLp_dunklEvenPart hk f₁).coeFn_toLp, (memLp_dunklEvenPart hk f₂).coeFn_toLp,
        ae_dunklEvenPart_of_ae_volume k hadd] with y hy0 hyadd hy1 hy2 ha
      simp only [WithLp.add_fst, WithLp.toLp_fst]
      rw [hy0, hyadd, Pi.add_apply, hy1, hy2, ha]; simp [dunklEvenPart]; ring
    · filter_upwards [(memLp_dunklOddPart hk (f₁ + f₂)).coeFn_toLp,
        Lp.coeFn_add ((memLp_dunklOddPart hk f₁).toLp (dunklOddPart k f₁))
          ((memLp_dunklOddPart hk f₂).toLp (dunklOddPart k f₂)),
        (memLp_dunklOddPart hk f₁).coeFn_toLp, (memLp_dunklOddPart hk f₂).coeFn_toLp,
        ae_dunklOddPart_of_ae_volume k hadd] with y hy0 hyadd hy1 hy2 ha
      simp only [WithLp.add_snd, WithLp.toLp_snd]
      rw [hy0, hyadd, Pi.add_apply, hy1, hy2, ha]; simp [dunklOddPart]; ring
  map_smul' c f := by
    rw [RingHom.id_apply]
    have hsm := (ae_dunklMeasure1D_iff_ae_volume hk.le).mp (Lp.coeFn_smul c f)
    refine withLp_prod_ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(memLp_dunklEvenPart hk (c • f)).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_dunklEvenPart hk f).toLp (dunklEvenPart k f)),
        (memLp_dunklEvenPart hk f).coeFn_toLp,
        ae_dunklEvenPart_of_ae_volume k hsm] with y hy0 hysm hy1 hs
      simp only [WithLp.smul_fst, WithLp.toLp_fst]
      rw [hy0, hysm, Pi.smul_apply, smul_eq_mul, hy1, hs]; simp [dunklEvenPart]; ring
    · filter_upwards [(memLp_dunklOddPart hk (c • f)).coeFn_toLp,
        Lp.coeFn_smul c ((memLp_dunklOddPart hk f).toLp (dunklOddPart k f)),
        (memLp_dunklOddPart hk f).coeFn_toLp,
        ae_dunklOddPart_of_ae_volume k hsm] with y hy0 hysm hy1 hs
      simp only [WithLp.smul_snd, WithLp.toLp_snd]
      rw [hy0, hysm, Pi.smul_apply, smul_eq_mul, hy1, hs]; simp [dunklOddPart]; ring
  left_inv f := by
    have hsc : dunklScale k ≠ 0 := dunklScale_ne_zero hk
    refine Lp.ext ?_
    have hrec := dunklParityRecon_ae_eq hk
      ((memLp_dunklEvenPart hk f).coeFn_toLp) ((memLp_dunklOddPart hk f).coeFn_toLp)
    have hne0 : ∀ᵐ x : ℝ ∂(dunklMeasure1D k), x ≠ 0 :=
      ae_iff.mpr (by simpa using dunklMeasure1D_singleton_zero hk.le)
    filter_upwards [(memLp_dunklParityRecon hk _ _).coeFn_toLp, hrec, hne0] with x hx1 hx2 hx0
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hx1, hx2]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hnx : ¬ (0 < x) := by linarith
      unfold dunklParityRecon dunklEvenPart dunklOddPart
      rw [dite_eq_right hnx, dite_eq_left hlt, neg_neg]
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hlt.ne
      simp only [Complex.ofReal_neg]
      field_simp [hsc, hxc]; ring
    · exact False.elim (hx0 rfl)
    · unfold dunklParityRecon dunklEvenPart dunklOddPart
      rw [dite_eq_left hgt]
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hgt.ne'
      field_simp [hsc, hxc]; ring
  right_inv g := by
    have hae := (ae_dunklMeasure1D_iff_ae_volume hk.le).mp
      ((memLp_dunklParityRecon hk g.fst g.snd).coeFn_toLp)
    refine withLp_prod_ext (Lp.ext ?_) (Lp.ext ?_)
    · simp only [WithLp.toLp_fst]
      filter_upwards [(memLp_dunklEvenPart hk _).coeFn_toLp,
        ae_dunklEvenPart_of_ae_volume k hae] with y hy0 hy1
      rw [hy0, hy1, dunklEvenPart_parityRecon hk]
    · simp only [WithLp.toLp_snd]
      filter_upwards [(memLp_dunklOddPart hk _).coeFn_toLp,
        ae_dunklOddPart_of_ae_volume k hae] with y hy0 hy1
      rw [hy0, hy1, dunklOddPart_parityRecon hk]
  norm_map' f := by
    change ‖WithLp.toLp 2
      ((memLp_dunklEvenPart hk f).toLp (dunklEvenPart k f),
       (memLp_dunklOddPart hk f).toLp (dunklOddPart k f))‖ = ‖f‖
    set f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable f).mk f
    have hf₀_m : Measurable f₀ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hfae : (f : ℝ → ℂ) =ᵐ[volume] f₀ :=
      (ae_dunklMeasure1D_iff_ae_volume hk.le).mp (Lp.aestronglyMeasurable f).ae_eq_mk
    have hlt : ∫⁻ x, ‖f₀ x‖ₑ ^ (2 : ℝ) ∂(dunklMeasure1D k) < ⊤ :=
      (memLp_two_iff_lintegral_enorm_sq_lt_top hf₀_m.aestronglyMeasurable).mp
        ((Lp.memLp f).ae_eq (Lp.aestronglyMeasurable f).ae_eq_mk)
    rw [lintegral_norm_sq_dunklMeasure1D hk hf₀_m, ENNReal.add_lt_top] at hlt
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_sq_eq_toReal_lintegral_enorm_sq, norm_sq_eq_toReal_lintegral_enorm_sq,
      norm_sq_eq_toReal_lintegral_enorm_sq,
      lintegral_congr_ae ((Lp.aestronglyMeasurable f).ae_eq_mk.mono fun x hx ↦ by rw [hx]),
      lintegral_congr_ae (g := fun x ↦ ‖dunklEvenPart k f₀ x‖ₑ ^ (2 : ℝ))
        (((memLp_dunklEvenPart hk f).coeFn_toLp.trans
          (ae_dunklEvenPart_of_ae_volume k hfae)).mono fun x hx ↦ by
            simp only [WithLp.toLp_fst, hx]),
      lintegral_congr_ae (g := fun x ↦ ‖dunklOddPart k f₀ x‖ₑ ^ (2 : ℝ))
        (((memLp_dunklOddPart hk f).coeFn_toLp.trans
          (ae_dunklOddPart_of_ae_volume k hfae)).mono fun x hx ↦ by
            simp only [WithLp.toLp_snd, hx]),
      ← ENNReal.toReal_add hlt.1.ne hlt.2.ne, lintegral_norm_sq_dunklMeasure1D hk hf₀_m]

/-- Almost-everywhere evaluation of the first (even) component of `dunklParityEquiv`. -/
theorem coeFn_dunklParityEquiv_fst {k : ℝ} (hk : -1 / 2 < k)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    ⇑((dunklParityEquiv k hk f).fst) =ᵐ[besselMeasure1DSub (2 * k + 1)] dunklEvenPart k f :=
  (memLp_dunklEvenPart hk f).coeFn_toLp

/-- Almost-everywhere evaluation of the second (odd) component of `dunklParityEquiv`. -/
theorem coeFn_dunklParityEquiv_snd {k : ℝ} (hk : -1 / 2 < k)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    ⇑((dunklParityEquiv k hk f).snd) =ᵐ[besselMeasure1DSub (2 * k + 3)] dunklOddPart k f :=
  (memLp_dunklOddPart hk f).coeFn_toLp

/-- Almost-everywhere evaluation of `(dunklParityEquiv k hk).symm`. -/
theorem coeFn_dunklParityEquiv_symm {k : ℝ} (hk : -1 / 2 < k)
    (g : WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * k + 1)) ×
      Lp ℂ 2 (besselMeasure1DSub (2 * k + 3)))) :
    ⇑((dunklParityEquiv k hk).symm g) =ᵐ[dunklMeasure1D k] dunklParityRecon k g.fst g.snd :=
  (memLp_dunklParityRecon hk g.fst g.snd).coeFn_toLp

/-! ### 2. Unitary One-Dimensional Dunkl Transform and Plancherel Theorem -/

private def hankelParityMulEquiv (k : ℝ) (hk : -1 / 2 < k) :
    WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * k + 1)) ×
        Lp ℂ 2 (besselMeasure1DSub (2 * k + 3))) ≃ₗᵢ[ℂ]
      WithLp 2 (Lp ℂ 2 (besselMeasure1DSub (2 * k + 1)) ×
        Lp ℂ 2 (besselMeasure1DSub (2 * k + 3))) :=
  let H0 := hankelTransform1D (2 * k + 1) (by linarith)
  let H1 := hankelTransform1D (2 * k + 3) (by linarith)
  { toFun := fun g ↦ WithLp.toLp 2 (H0 g.fst, (-Complex.I) • H1 g.snd)
    invFun := fun g ↦ WithLp.toLp 2 (H0.symm g.fst, Complex.I • H1.symm g.snd)
    map_add' := fun g h ↦ withLp_prod_ext (by simp) (by simp [smul_add])
    map_smul' := fun c g ↦ by
      rw [RingHom.id_apply]
      exact withLp_prod_ext (by simp) (by simp [smul_comm (-Complex.I) c])
    left_inv := fun g ↦ withLp_prod_ext (by simp) (by simp [smul_smul])
    right_inv := fun g ↦ withLp_prod_ext (by simp) (by simp [smul_smul])
    norm_map' := fun g ↦ by
      change ‖WithLp.toLp 2 (H0 g.fst, (-Complex.I) • H1 g.snd)‖ = ‖g‖
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
        norm_neg, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] }

/-- Canonical **one-dimensional unitary Dunkl transform** on `Lp ℂ 2 (dunklMeasure1D k)` for
`-1 / 2 ≤ k`. At `k = -1 / 2`, it coincides with the unitary angular Fourier transform
`angularFourierLIE (E := ℝ)` under `dunklNegOneHalfEquiv`; for `-1 / 2 < k`, it acts on even and
odd components via `hankelTransform1D (2 * k + 1)` and `-Complex.I • hankelTransform1D (2 * k + 3)`
under `dunklParityEquiv k hk`. -/
def dunklTransform1D (k : ℝ) (hk : -1 / 2 ≤ k) :
    Lp ℂ 2 (dunklMeasure1D k) ≃ₗᵢ[ℂ] Lp ℂ 2 (dunklMeasure1D k) :=
  if hk_eq : k = -1 / 2 then
    let e := (TauCeti.castLpₗᵢ (congrArg dunklMeasure1D hk_eq)).trans dunklNegOneHalfEquiv
    e.trans ((angularFourierLIE (E := ℝ)).trans e.symm)
  else
    let hk_lt : -1 / 2 < k := lt_of_le_of_ne hk (Ne.symm hk_eq)
    (dunklParityEquiv k hk_lt).trans
      ((hankelParityMulEquiv k hk_lt).trans (dunklParityEquiv k hk_lt).symm)

/-- **Plancherel identity** for the 1D unitary Dunkl transform:
`‖dunklTransform1D k hk f‖ = ‖f‖`. -/
@[grind =]
theorem norm_dunklTransform1D {k : ℝ} (hk : -1 / 2 ≤ k) (f : Lp ℂ 2 (dunklMeasure1D k)) :
    ‖dunklTransform1D k hk f‖ = ‖f‖ :=
  (dunklTransform1D k hk).norm_map f

/-- **Parseval inner-product identity** for the 1D unitary Dunkl transform:
`⟪dunklTransform1D k hk f, dunklTransform1D k hk g⟫ = ⟪f, g⟫`. -/
theorem inner_dunklTransform1D {k : ℝ} (hk : -1 / 2 ≤ k) (f g : Lp ℂ 2 (dunklMeasure1D k)) :
    ⟪dunklTransform1D k hk f, dunklTransform1D k hk g⟫ = ⟪f, g⟫ :=
  (dunklTransform1D k hk).inner_map_map f g

/-- Specialization at `k = -1 / 2`: `dunklTransform1D (-1 / 2) hk` is conjugate via
`dunklNegOneHalfEquiv` to `angularFourierLIE (E := ℝ)`. -/
theorem dunklTransform1D_neg_one_half (hk : -1 / 2 ≤ (-1 / 2 : ℝ)) :
    dunklTransform1D (-1 / 2) hk =
      dunklNegOneHalfEquiv.trans
        ((angularFourierLIE (E := ℝ)).trans dunklNegOneHalfEquiv.symm) := by
  have hcast : TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) (p := 2)
      (congrArg dunklMeasure1D (rfl : (-1 / 2 : ℝ) = -1 / 2)) =
      LinearIsometryEquiv.refl ℂ (Lp ℂ 2 (dunklMeasure1D (-1 / 2))) :=
    LinearIsometryEquiv.ext fun f ↦ Lp.ext (ae_of_all _ fun x ↦ TauCeti.coeFn_castLpₗᵢ _ f x)
  rw [dunklTransform1D, dite_eq_left rfl]
  dsimp only
  rw [hcast, LinearIsometryEquiv.refl_trans]

/-- Parity-decomposition evaluation formula for `dunklTransform1D k hk.le` when `-1 / 2 < k`. -/
theorem dunklTransform1D_of_gt {k : ℝ} (hk : -1 / 2 < k) (f : Lp ℂ 2 (dunklMeasure1D k)) :
    dunklTransform1D k hk.le f = (dunklParityEquiv k hk).symm
      (WithLp.toLp 2
        (hankelTransform1D (2 * k + 1) (by linarith) (dunklParityEquiv k hk f).fst,
         (-Complex.I) • hankelTransform1D (2 * k + 3) (by linarith)
           (dunklParityEquiv k hk f).snd)) := by
  have hne : k ≠ -1 / 2 := ne_of_gt hk
  rw [dunklTransform1D, dite_eq_right hne]
  rfl

private lemma dunklNegOneHalfEquiv_lpReflect (f : Lp ℂ 2 (dunklMeasure1D (-1 / 2))) :
    dunklNegOneHalfEquiv (lpReflect (dunklMeasure1D (-1 / 2)) f) =
      lpReflect (volume : Measure ℝ) (dunklNegOneHalfEquiv f) := by
  refine Lp.ext ?_
  have h1 := (ae_dunklMeasure1D_iff_ae_volume (by norm_num)).mp
    (coeFn_lpReflect (dunklMeasure1D (-1 / 2)) f)
  have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_dunklNegOneHalfEquiv f)
  filter_upwards [coeFn_dunklNegOneHalfEquiv (lpReflect (dunklMeasure1D (-1 / 2)) f),
    coeFn_lpReflect volume (dunklNegOneHalfEquiv f), h1, h2] with x hx1 hx2 ha1 ha2
  dsimp only [Function.comp_apply] at ha2
  rw [hx1, ha1, hx2, ha2]

private lemma dunklParityEquiv_lpReflect {k : ℝ} (hk : -1 / 2 < k)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    dunklParityEquiv k hk (lpReflect (dunklMeasure1D k) f) =
      WithLp.toLp 2 ((dunklParityEquiv k hk f).fst, -(dunklParityEquiv k hk f).snd) := by
  have href := (ae_dunklMeasure1D_iff_ae_volume hk.le).mp (coeFn_lpReflect (dunklMeasure1D k) f)
  have href_neg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    href
  refine withLp_prod_ext (Lp.ext ?_) (Lp.ext ?_)
  · have h1 := (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 1)).ae_eq_comp href
    have h2 := (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 1)).ae_eq_comp href_neg
    filter_upwards [coeFn_dunklParityEquiv_fst hk (lpReflect (dunklMeasure1D k) f),
      coeFn_dunklParityEquiv_fst hk f, h1, h2] with y hy1 hy2 ha1 ha2
    dsimp only [Function.comp_apply] at ha1 ha2
    simp only [WithLp.toLp_fst]
    rw [hy1, hy2]; unfold dunklEvenPart; rw [ha1, ha2, neg_neg, add_comm (f (-y.val)) (f y.val)]
  · have h1 := (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 3)).ae_eq_comp href
    have h2 := (quasiMeasurePreserving_coe_besselMeasure1DSub (2 * k + 3)).ae_eq_comp href_neg
    filter_upwards [coeFn_dunklParityEquiv_snd hk (lpReflect (dunklMeasure1D k) f),
      Lp.coeFn_neg (dunklParityEquiv k hk f).snd,
      coeFn_dunklParityEquiv_snd hk f, h1, h2] with y hy1 hyneg hy2 ha1 ha2
    dsimp only [Function.comp_apply] at ha1 ha2
    simp only [WithLp.toLp_snd, Pi.neg_apply] at hyneg ⊢
    rw [hy1, hyneg, hy2]; unfold dunklOddPart; rw [ha1, ha2, neg_neg]; ring

/-- **Square-reflection identity**: applying `dunklTransform1D k hk` twice yields the spatial
reflection `lpReflect (dunklMeasure1D k)`. -/
theorem dunklTransform1D_comp_self {k : ℝ} (hk : -1 / 2 ≤ k) (f : Lp ℂ 2 (dunklMeasure1D k)) :
    dunklTransform1D k hk (dunklTransform1D k hk f) = lpReflect (dunklMeasure1D k) f := by
  rcases hk.eq_or_lt with rfl | hk_lt
  · rw [dunklTransform1D_neg_one_half hk]
    apply dunklNegOneHalfEquiv.injective
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [dunklNegOneHalfEquiv_lpReflect, angularFourierLIE_eq_bochnerPlancherelEquiv,
      lpReflect_volume_eq]
    set F := Lp.bochnerPlancherelEquiv ℝ ℂ
    set R := Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
    have hsymm : ∀ h : Lp ℂ 2 (volume : Measure ℝ), F.symm h = R (F h) := fun h ↦ by
      rw [Lp.bochnerPlancherelEquiv_symm_eq]; rfl
    have hR2 : ∀ x : Lp ℂ 2 (volume : Measure ℝ), R (R x) = x := by
      intro x; dsimp only [R]; rw [← lpReflect_volume_eq]; exact lpReflect_involutive volume x
    have h := congrArg R (hsymm (F (dunklNegOneHalfEquiv f)))
    rw [F.symm_apply_apply, hR2] at h
    exact h.symm
  · have hne : k ≠ -1 / 2 := ne_of_gt hk_lt
    rw [dunklTransform1D, dite_eq_right hne]
    apply (dunklParityEquiv k hk_lt).injective
    rw [dunklParityEquiv_lpReflect hk_lt f]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
    refine withLp_prod_ext (Lp.ext ?_) (Lp.ext ?_)
    · simp [hankelParityMulEquiv]
    · simp [hankelParityMulEquiv, smul_smul]

/-- **Reflection-inversion identity**: the inverse unitary Dunkl transform satisfies
`(dunklTransform1D k hk).symm f = lpReflect (dunklMeasure1D k) (dunklTransform1D k hk f)`. -/
theorem dunklTransform1D_symm_eq_reflect {k : ℝ} (hk : -1 / 2 ≤ k)
    (f : Lp ℂ 2 (dunklMeasure1D k)) :
    (dunklTransform1D k hk).symm f = lpReflect (dunklMeasure1D k) (dunklTransform1D k hk f) := by
  have h := dunklTransform1D_comp_self hk ((dunklTransform1D k hk).symm f)
  rw [(dunklTransform1D k hk).apply_symm_apply] at h
  have h2 := congrArg (lpReflect (dunklMeasure1D k)) h
  rw [lpReflect_involutive] at h2
  exact h2.symm

end MeasureTheory
