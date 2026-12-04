module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Weighted First-Order Hilbert--Sobolev Spaces

Let `E` be a finite-dimensional real inner product space equipped with its Borel `σ`-algebra and
canonical Lebesgue measure `volume`, and let `w : E → ℝ` be a continuous strictly positive weight.
This module constructs the weighted first-order Hilbert--Sobolev space `H¹(E, w dx)` as a closed
Hilbert subspace of `L²(E, w dx; ℝ ⊕₂ E)`, building directly on `TauCeti.Sobolev1Jet`,
`TauCeti.HasWeakFDerivOn`, and `TauCeti.W1p`.

## Main declarations

* `Sobolev.weightedMeasure`: `volume.withDensity (fun x ↦ ENNReal.ofReal (w x))` with
  `weightedMeasure_def`, `ae_weightedMeasure_iff`, `integral_weightedMeasure_eq`,
  `integrable_weightedMeasure_iff`, and `memLp_weightedMeasure_iff`.
* `Sobolev.weightedH1Submodule`, `Sobolev.WeightedH1`, `Sobolev.isClosed_weightedH1Submodule`,
  and `Sobolev.WeightedH1.completeSpace`.
* `Sobolev.WeightedH1.valueL`, `Sobolev.WeightedH1.value`, `Sobolev.WeightedH1.gradientL`,
  `Sobolev.WeightedH1.gradient`, `Sobolev.WeightedH1.ext`, `Sobolev.WeightedH1.ext_value`,
  `Sobolev.WeightedH1.hasWeakFDerivOn`, `Sobolev.WeightedH1.inner_eq_integral`, and
  `Sobolev.WeightedH1.norm_sq_eq_integral`.
* Constructors and embeddings: `Sobolev.WeightedH1.ofHasWeakFDerivOn`,
  `Sobolev.WeightedH1.ofContDiff`, `Sobolev.WeightedH1.ofTestFunction`,
  `Sobolev.WeightedH1.const`, `Sobolev.WeightedH1.ofWeightLE`, and local restriction
  `Sobolev.WeightedH1.toW1pL` / `Sobolev.WeightedH1.toW1p`.
* `Sobolev.WeightedH1.exists_testFunction_approx`: density of compactly supported smooth test
  functions in `WeightedH1 w` for any continuous strictly positive weight `w`.
* Stampacchia truncation: `Sobolev.WeightedH1.posPart`, `Sobolev.WeightedH1.negPart`,
  `Sobolev.WeightedH1.posPartSubConst`, and `Sobolev.WeightedH1.posPart_sub_negPart`.
* `Sobolev.WeightedH1.compLinearIsometryEquiv`: isometric invariance under weight-preserving
  linear isometries.
* Examples on `EuclideanSpace ℝ (Fin 1)`: `Sobolev.integrable_gaussianWeight_fin1`,
  `Sobolev.exists_ne_zero_weightedH1_gaussianWeight`, and
  `Sobolev.not_memLp_const_one_weightedMeasure_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Sobolev

section WeightedH1Core

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Weighted measure -/

/-- The Lebesgue measure on `E` weighted by `x ↦ ENNReal.ofReal (w x)`. -/
def weightedMeasure (w : E → ℝ) : Measure E :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (w x))

/-- Definitional unfolding of `Sobolev.weightedMeasure`. -/
theorem weightedMeasure_def (w : E → ℝ) :
    weightedMeasure w = volume.withDensity (fun x ↦ ENNReal.ofReal (w x)) := (rfl)

/-- `weightedMeasure w` is always absolutely continuous with respect to `volume`. -/
theorem weightedMeasure_absolutelyContinuous (w : E → ℝ) :
    weightedMeasure w ≪ (volume : Measure E) :=
  withDensity_absolutelyContinuous _ _

/-- For a continuous strictly positive weight `w`, `volume` is absolutely continuous with respect
to `weightedMeasure w`. -/
theorem volume_absolutelyContinuous_weightedMeasure {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) : (volume : Measure E) ≪ weightedMeasure w :=
  withDensity_absolutelyContinuous' hw_cont.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x ↦ (ENNReal.ofReal_pos.2 (hw_pos x)).ne')

/-- For a continuous strictly positive weight `w`, `weightedMeasure w` and `volume` share the exact
same null sets, so almost-everywhere predicates coincide. -/
theorem ae_weightedMeasure_iff {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {p : E → Prop} : (∀ᵐ x ∂weightedMeasure w, p x) ↔ ∀ᵐ x ∂volume, p x :=
  ⟨fun h ↦ (volume_absolutelyContinuous_weightedMeasure hw_cont hw_pos) h,
    fun h ↦ (weightedMeasure_absolutelyContinuous w) h⟩

/-- Bochner integration against `weightedMeasure w` equals Lebesgue integration against `w • f`. -/
theorem integral_weightedMeasure_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) (f : E → F) :
    ∫ x, f x ∂weightedMeasure w = ∫ x, w x • f x := by
  rw [weightedMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hw_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hw_pos x).le])

/-- Integrability against `weightedMeasure w` is equivalent to integrability of `w • f` against
`volume`. -/
theorem integrable_weightedMeasure_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) {f : E → F} :
    Integrable f (weightedMeasure w) ↔ Integrable (fun x ↦ w x • f x) volume := by
  rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul'
    hw_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (Eventually.of_forall fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hw_pos x).le])

/-- Membership in `L²(E, w dx)` is equivalent to `AEStronglyMeasurable f volume` together with
integrability of `x ↦ w x * ‖f x‖ ^ 2`. -/
theorem memLp_weightedMeasure_iff {F : Type*} [NormedAddCommGroup F]
    {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) {f : E → F} :
    MemLp f 2 (weightedMeasure w) ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun x ↦ w x * ‖f x‖ ^ 2) volume := by
  have hae : AEStronglyMeasurable f (weightedMeasure w) ↔ AEStronglyMeasurable f volume :=
    ⟨fun h ↦ h.mono_ac (volume_absolutelyContinuous_weightedMeasure hw_cont hw_pos),
      fun h ↦ h.mono_ac (weightedMeasure_absolutelyContinuous w)⟩
  constructor
  · intro hf
    exact ⟨hae.1 hf.aestronglyMeasurable, by
      simpa only [smul_eq_mul] using (integrable_weightedMeasure_iff hw_cont hw_pos).1
        ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)⟩
  · rintro ⟨hm, hint⟩
    exact (memLp_two_iff_integrable_sq_norm (hae.2 hm)).2 <|
      (integrable_weightedMeasure_iff hw_cont hw_pos).2 (by simpa only [smul_eq_mul] using hint)

/-- `weightedMeasure w` is a finite measure whenever `w` is integrable against `volume`. -/
theorem isFiniteMeasure_weightedMeasure {w : E → ℝ} (hw : Integrable w volume) :
    IsFiniteMeasure (weightedMeasure w) :=
  isFiniteMeasure_withDensity_ofReal hw.hasFiniteIntegral

private theorem exists_pos_volume_restrict_le_smul_weightedMeasure {w : E → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) {K : Set E} (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ (∀ x ∈ K, c ≤ w x) ∧
      (volume.restrict K : Measure E) ≤ ENNReal.ofReal c⁻¹ • weightedMeasure w := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, fun _ h ↦ h.elim, by simp [Measure.restrict_empty, Measure.zero_le]⟩
  obtain ⟨x₀, _, hmin⟩ := hK.exists_isMinOn hKne hw_cont.continuousOn
  have hc : 0 < w x₀ := hw_pos x₀
  refine ⟨w x₀, hc, fun x hx ↦ hmin hx, Measure.le_intro fun s hs _ ↦ ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hs, weightedMeasure_def,
    withDensity_apply _ hs, ← lintegral_const_mul _ hw_cont.measurable.ennreal_ofReal]
  calc volume (s ∩ K) = ∫⁻ _ in s ∩ K, (1 : ℝ≥0∞) ∂volume := by simp
    _ ≤ ∫⁻ x in s ∩ K, ENNReal.ofReal (w x₀)⁻¹ * ENNReal.ofReal (w x) ∂volume := by
      refine setLIntegral_mono' (hs.inter hK.measurableSet) fun x hx ↦ ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc.le), inv_mul_eq_div]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal ((one_le_div hc).2 (hmin hx.2))
    _ ≤ ∫⁻ x in s, ENNReal.ofReal (w x₀)⁻¹ * ENNReal.ofReal (w x) ∂volume :=
      lintegral_mono_set inter_subset_left

private theorem exists_nonneg_weightedMeasure_restrict_le_smul_volume {w : E → ℝ}
    (hw_cont : Continuous w) {K : Set E} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ K, w x ≤ M) ∧
      (weightedMeasure w).restrict K ≤ ENNReal.ofReal M • (volume.restrict K : Measure E) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ h ↦ h.elim, by simp [Measure.restrict_empty]⟩
  obtain ⟨x₀, _, hmax⟩ := hK.exists_isMaxOn hKne hw_cont.continuousOn
  set M := max (w x₀) 0
  have hle : ∀ x ∈ K, w x ≤ M := fun x hx ↦ (hmax hx).trans (le_max_left _ _)
  refine ⟨M, le_max_right _ _, hle, Measure.le_intro fun s hs _ ↦ ?_⟩
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    Measure.restrict_apply hs, weightedMeasure_def, withDensity_apply _ (hs.inter hK.measurableSet)]
  calc ∫⁻ x in s ∩ K, ENNReal.ofReal (w x) ∂volume
      ≤ ∫⁻ _ in s ∩ K, ENNReal.ofReal M ∂volume :=
        setLIntegral_mono' (hs.inter hK.measurableSet) fun x hx ↦
          ENNReal.ofReal_le_ofReal (hle x hx.2)
    _ = ENNReal.ofReal M * volume (s ∩ K) := setLIntegral_const _ _

private theorem weightedMeasure_le_smul_of_le {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, w₁ x ≤ C * w₂ x) :
    weightedMeasure w₁ ≤ ENNReal.ofReal C • weightedMeasure w₂ := by
  refine Measure.le_intro fun s hs _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, weightedMeasure_def, weightedMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (hw x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem absolutelyContinuous_of_le_smul {μ ν : Measure E} {c : ℝ≥0∞}
    (h : μ ≤ c • ν) : μ ≪ ν :=
  Measure.AbsolutelyContinuous.mk fun s _ hν ↦ by
    have hle : μ s ≤ (c • ν) s := h s
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hν, mul_zero] at hle
    exact le_antisymm hle zero_le

/-! ### Weighted Sobolev submodule and Hilbert space `WeightedH1 w` -/

/-- The submodule of `Lp (Sobolev1Jet E) 2 (weightedMeasure w)` admitting a value-gradient
representative `(f, g)` satisfying `HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x))`. -/
def weightedH1Submodule (w : E → ℝ) :
    Submodule ℝ (Lp (Sobolev1Jet E) 2 (weightedMeasure w)) where
  carrier := {J | ∃ (f : E → ℝ) (g : E → E),
    (∀ᵐ x ∂weightedMeasure w, J x = WithLp.toLp 2 (f x, g x)) ∧
    HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x))}
  zero_mem' := ⟨0, 0,
    (Lp.coeFn_zero (Sobolev1Jet E) 2 (weightedMeasure w)).mono fun _ hx ↦
      hx.trans ((WithLp.ext_iff _).2 (Prod.ext rfl rfl)),
    by convert hasWeakFDerivOn_zero (μ := volume) (Ω := (⊤ : Opens E)) (F := ℝ) using 1
       ext x v; simp⟩
  add_mem' := by
    rintro J K ⟨f₁, g₁, hJ, hw₁⟩ ⟨f₂, g₂, hK, hw₂⟩
    refine ⟨f₁ + f₂, g₁ + g₂, ?_, by convert hw₁.add hw₂ using 1; ext x v; simp⟩
    filter_upwards [Lp.coeFn_add J K, hJ, hK] with x hadd hxJ hxK
    rw [hadd, Pi.add_apply, hxJ, hxK]; exact (WithLp.ext_iff _).2 (Prod.ext rfl rfl)
  smul_mem' := by
    rintro c J ⟨f, g, hJ, hw⟩
    refine ⟨c • f, c • g, ?_, by convert hw.const_smul c using 1; ext x v; simp⟩
    filter_upwards [Lp.coeFn_smul c J, hJ] with x hsmul hxJ
    rw [hsmul, Pi.smul_apply, hxJ]; exact (WithLp.ext_iff _).2 (Prod.ext rfl rfl)

/-- Membership characterization of `Sobolev.weightedH1Submodule`. -/
theorem mem_weightedH1Submodule_iff {w : E → ℝ}
    (J : Lp (Sobolev1Jet E) 2 (weightedMeasure w)) :
    J ∈ weightedH1Submodule w ↔
      ∃ (f : E → ℝ) (g : E → E),
        (∀ᵐ x ∂weightedMeasure w, J x = WithLp.toLp 2 (f x, g x)) ∧
        HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x)) := Iff.rfl

/-- For a continuous strictly positive weight `w`, a weighted `L²` jet lies in
`weightedH1Submodule w` iff its first coordinate has weak Fréchet derivative on `E` represented
by its second coordinate. -/
theorem mem_weightedH1Submodule_iff_hasWeakFDerivOn {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (J : Lp (Sobolev1Jet E) 2 (weightedMeasure w)) :
    J ∈ weightedH1Submodule w ↔
      HasWeakFDerivOn volume ⊤ (fun x ↦ WithLp.fst (J x))
        (fun x ↦ innerSL ℝ (WithLp.snd (J x))) := by
  constructor
  · rintro ⟨f, g, hfg, hweak⟩
    have hfg_vol := (ae_weightedMeasure_iff hw_cont hw_pos).1 hfg
    refine (hweak.congr_ae ?_).congr_ae_deriv ?_ <;> rw [Opens.coe_top, Measure.restrict_univ]
    · exact hfg_vol.mono fun x hx ↦ by dsimp only; rw [hx, WithLp.toLp_fst]
    · exact hfg_vol.mono fun x hx ↦ by dsimp only; rw [hx, WithLp.toLp_snd]
  · exact fun hweak ↦ ⟨fun x ↦ WithLp.fst (J x), fun x ↦ WithLp.snd (J x),
      Eventually.of_forall fun _ ↦ (WithLp.ext_iff _).2 (Prod.ext rfl rfl), hweak⟩

private def jetToW1pL {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    Lp (Sobolev1Jet E) 2 (weightedMeasure w) →L[ℝ] Sobolev1JetLp volume Ω 2 :=
  let hc := exists_pos_volume_restrict_le_smul_weightedMeasure hw_cont hw_pos hΩ.isCompact_closure
  Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    ((Measure.restrict_mono subset_closure le_rfl).trans hc.choose_spec.2.2)

private theorem coeFn_jetToW1pL {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    (J : Lp (Sobolev1Jet E) 2 (weightedMeasure w)) :
    jetToW1pL hw_cont hw_pos hΩ J =ᵐ[volume.restrict Ω] J :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ J

private theorem mem_weightedH1Submodule_iff_forall_jetToW1pL {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (J : Lp (Sobolev1Jet E) 2 (weightedMeasure w)) :
    J ∈ weightedH1Submodule w ↔
      ∀ (Ω : Opens E) (hΩ : Bornology.IsBounded (Ω : Set E)),
        jetToW1pL hw_cont hw_pos hΩ J ∈ w1pSubmodule volume Ω 2 := by
  rw [mem_weightedH1Submodule_iff_hasWeakFDerivOn hw_cont hw_pos]
  constructor
  · intro hweak Ω hΩ
    rw [mem_w1pSubmodule_iff_hasWeakFDerivOn]
    have hcoe := coeFn_jetToW1pL hw_cont hw_pos hΩ J
    refine ((hweak.mono le_top).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [Sobolev1JetLp.value_apply_ae (jetToW1pL hw_cont hw_pos hΩ J), hcoe]
        with x hvx hx; rw [hvx, hx]
    · filter_upwards [Sobolev1JetLp.gradient_apply_ae (jetToW1pL hw_cont hw_pos hΩ J), hcoe]
        with x hgx hx; rw [Sobolev1JetLp.candidateWeakFDeriv_def, hgx, hx]
  · intro hloc
    rw [hasWeakFDerivOn_iff_forall_isCompact_closure]
    intro V hVc _
    have hV_bdd : Bornology.IsBounded (V : Set E) := hVc.isBounded.subset subset_closure
    have hmem := (mem_w1pSubmodule_iff_hasWeakFDerivOn _).1 (hloc V hV_bdd)
    have hcoe := coeFn_jetToW1pL hw_cont hw_pos hV_bdd J
    refine (hmem.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [Sobolev1JetLp.value_apply_ae (jetToW1pL hw_cont hw_pos hV_bdd J), hcoe]
        with x hvx hx; rw [hvx, hx]
    · filter_upwards [Sobolev1JetLp.gradient_apply_ae (jetToW1pL hw_cont hw_pos hV_bdd J), hcoe]
        with x hgx hx; rw [Sobolev1JetLp.candidateWeakFDeriv_def, hgx, hx]

/-- For a continuous strictly positive weight `w`, `weightedH1Submodule w` is a closed subspace
of `Lp (Sobolev1Jet E) 2 (weightedMeasure w)`. -/
theorem isClosed_weightedH1Submodule {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) :
    IsClosed (weightedH1Submodule w : Set (Lp (Sobolev1Jet E) 2 (weightedMeasure w))) := by
  have heq : (weightedH1Submodule w : Set (Lp (Sobolev1Jet E) 2 (weightedMeasure w))) =
      ⋂ (Ω : Opens E) (hΩ : Bornology.IsBounded (Ω : Set E)),
        (jetToW1pL hw_cont hw_pos hΩ) ⁻¹' (w1pSubmodule volume Ω 2 : Set _) := by
    ext J
    simp only [SetLike.mem_coe, mem_iInter, mem_preimage,
      mem_weightedH1Submodule_iff_forall_jetToW1pL hw_cont hw_pos]
  rw [heq]
  exact isClosed_iInter fun Ω ↦ isClosed_iInter fun hΩ ↦
    (w1pSubmodule volume Ω 2).isClosed.preimage (jetToW1pL hw_cont hw_pos hΩ).continuous

/-- The weighted first-order Hilbert--Sobolev space `H¹(E, w dx)`, represented as a submodule of
`Lp (Sobolev1Jet E) 2 (weightedMeasure w)`. -/
abbrev WeightedH1 (w : E → ℝ) := weightedH1Submodule w

/-- For a continuous strictly positive weight `w`, `WeightedH1 w` is a complete real Hilbert
space. -/
theorem WeightedH1.completeSpace {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x) :
    CompleteSpace (WeightedH1 w) :=
  (isClosed_weightedH1Submodule hw_cont hw_pos).completeSpace_coe

/-! ### Value and gradient projections, extensionality, and inner product -/

/-- The continuous linear projection from `WeightedH1 w` to its `L²(E, w dx)` value component. -/
def WeightedH1.valueL {w : E → ℝ} : WeightedH1 w →L[ℝ] Lp ℝ 2 (weightedMeasure w) :=
  ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 (weightedMeasure w)).comp (weightedH1Submodule w).subtypeL

/-- The `L²(E, w dx)` value component of a weighted Sobolev function. -/
def WeightedH1.value {w : E → ℝ} (u : WeightedH1 w) : Lp ℝ 2 (weightedMeasure w) :=
  WeightedH1.valueL u

@[simp, grind =]
theorem WeightedH1.valueL_apply {w : E → ℝ} (u : WeightedH1 w) :
    WeightedH1.valueL u = WeightedH1.value u := (rfl)

/-- The continuous linear projection from `WeightedH1 w` to its `L²(E, w dx)` weak-gradient
component. -/
def WeightedH1.gradientL {w : E → ℝ} : WeightedH1 w →L[ℝ] Lp E 2 (weightedMeasure w) :=
  ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 (weightedMeasure w)).comp (weightedH1Submodule w).subtypeL

/-- The `L²(E, w dx)` weak-gradient component of a weighted Sobolev function. -/
def WeightedH1.gradient {w : E → ℝ} (u : WeightedH1 w) : Lp E 2 (weightedMeasure w) :=
  WeightedH1.gradientL u

@[simp, grind =]
theorem WeightedH1.gradientL_apply {w : E → ℝ} (u : WeightedH1 w) :
    WeightedH1.gradientL u = WeightedH1.gradient u := (rfl)

/-- The value component of `u : WeightedH1 w` agrees `weightedMeasure w`-a.e. with the first
coordinate of its ambient jet. -/
theorem WeightedH1.value_apply_ae {w : E → ℝ} (u : WeightedH1 w) :
    ∀ᵐ x ∂weightedMeasure w,
      WeightedH1.value u x = WithLp.fst ((u : Lp (Sobolev1Jet E) 2 (weightedMeasure w)) x) := by
  change ∀ᵐ x ∂weightedMeasure w,
    ((WithLp.fstL 2 ℝ ℝ E).compLpL 2 (weightedMeasure w) u.1) x = WithLp.fst (u.1 x)
  exact ((WithLp.fstL 2 ℝ ℝ E).coeFn_compLpL u.1).mono fun _ hx ↦ by
    simpa only [WithLp.fstL_apply] using hx

/-- The gradient component of `u : WeightedH1 w` agrees `weightedMeasure w`-a.e. with the second
coordinate of its ambient jet. -/
theorem WeightedH1.gradient_apply_ae {w : E → ℝ} (u : WeightedH1 w) :
    ∀ᵐ x ∂weightedMeasure w,
      WeightedH1.gradient u x = WithLp.snd ((u : Lp (Sobolev1Jet E) 2 (weightedMeasure w)) x) := by
  change ∀ᵐ x ∂weightedMeasure w,
    ((WithLp.sndL 2 ℝ ℝ E).compLpL 2 (weightedMeasure w) u.1) x = WithLp.snd (u.1 x)
  exact ((WithLp.sndL 2 ℝ ℝ E).coeFn_compLpL u.1).mono fun _ hx ↦ by
    simpa only [WithLp.sndL_apply] using hx

/-- Two elements of `WeightedH1 w` are equal if their value and gradient components coincide. -/
@[ext]
theorem WeightedH1.ext {w : E → ℝ} {u v : WeightedH1 w}
    (hval : WeightedH1.value u = WeightedH1.value v)
    (hgrad : WeightedH1.gradient u = WeightedH1.gradient v) : u = v := by
  apply Subtype.ext; apply Lp.ext
  have hv : (WeightedH1.value u : E → ℝ) =ᵐ[weightedMeasure w] WeightedH1.value v := by
    rwa [← Lp.ext_iff]
  have hg : (WeightedH1.gradient u : E → E) =ᵐ[weightedMeasure w] WeightedH1.gradient v := by
    rwa [← Lp.ext_iff]
  filter_upwards [WeightedH1.value_apply_ae u, WeightedH1.value_apply_ae v,
    WeightedH1.gradient_apply_ae u, WeightedH1.gradient_apply_ae v, hv, hg]
    with x huv hvv hug hvg hveq hgeq
  exact (WithLp.ext_iff _).2 (Prod.ext (huv.symm.trans (hveq.trans hvv))
    (hug.symm.trans (hgeq.trans hvg)))

/-- For a continuous strictly positive weight `w`, the value and gradient components of
`u : WeightedH1 w` satisfy the global weak Fréchet derivative identity against `volume`. -/
theorem WeightedH1.hasWeakFDerivOn {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u : WeightedH1 w) :
    HasWeakFDerivOn volume ⊤ (WeightedH1.value u)
      (fun x ↦ innerSL ℝ (WeightedH1.gradient u x)) := by
  have hweak := (mem_weightedH1Submodule_iff_hasWeakFDerivOn hw_cont hw_pos u.1).1 u.2
  refine (hweak.congr_ae ?_).congr_ae_deriv ?_ <;> rw [Opens.coe_top, Measure.restrict_univ]
  · exact ((ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.value_apply_ae u)).mono
      fun _ hx ↦ hx.symm
  · exact ((ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.gradient_apply_ae u)).mono
      fun _ hx ↦ by dsimp only; rw [hx]

/-- For a continuous strictly positive weight `w`, an element of `WeightedH1 w` is uniquely
determined by its value component alone. -/
theorem WeightedH1.ext_value {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {u v : WeightedH1 w} (hval : WeightedH1.value u = WeightedH1.value v) : u = v := by
  refine WeightedH1.ext hval (Lp.ext ?_)
  have hderiv : (fun x ↦ innerSL ℝ (WeightedH1.gradient u x)) =ᵐ[volume]
      fun x ↦ innerSL ℝ (WeightedH1.gradient v x) := by
    have h := (WeightedH1.hasWeakFDerivOn hw_cont hw_pos u).ae_eq
      (by simpa only [hval] using WeightedH1.hasWeakFDerivOn hw_cont hw_pos v)
    rwa [Opens.coe_top, Measure.restrict_univ] at h
  exact ((ae_weightedMeasure_iff hw_cont hw_pos).2 hderiv).mono fun _ hx ↦ innerSL_inj.1 hx

/-- Exact integral formula for the Hilbert inner product on `WeightedH1 w`. -/
theorem WeightedH1.inner_eq_integral {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u v : WeightedH1 w) :
    ⟪u, v⟫_ℝ = (∫ x, w x * (WeightedH1.value u x * WeightedH1.value v x)) +
      ∫ x, w x * ⟪WeightedH1.gradient u x, WeightedH1.gradient v x⟫_ℝ := by
  have hint_v : Integrable (fun x ↦ WeightedH1.value u x * WeightedH1.value v x)
      (weightedMeasure w) := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
      L2.integrable_inner (𝕜 := ℝ) (WeightedH1.value u) (WeightedH1.value v)
  have hint_g : Integrable (fun x ↦ ⟪WeightedH1.gradient u x, WeightedH1.gradient v x⟫_ℝ)
      (weightedMeasure w) :=
    L2.integrable_inner (𝕜 := ℝ) (WeightedH1.gradient u) (WeightedH1.gradient v)
  calc ⟪u, v⟫_ℝ = ∫ x, ⟪u.1 x, v.1 x⟫_ℝ ∂weightedMeasure w := by
        rw [Submodule.coe_inner, L2.inner_def]
    _ = ∫ x, (WeightedH1.value u x * WeightedH1.value v x +
          ⟪WeightedH1.gradient u x, WeightedH1.gradient v x⟫_ℝ) ∂weightedMeasure w := by
        refine integral_congr_ae ?_
        filter_upwards [WeightedH1.value_apply_ae u, WeightedH1.value_apply_ae v,
          WeightedH1.gradient_apply_ae u, WeightedH1.gradient_apply_ae v] with x huv hvv hug hvg
        rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
          WithLp.ofLp_snd, ← huv, ← hvv, ← hug, ← hvg, RCLike.inner_apply, conj_trivial, mul_comm]
    _ = (∫ x, WeightedH1.value u x * WeightedH1.value v x ∂weightedMeasure w) +
          ∫ x, ⟪WeightedH1.gradient u x, WeightedH1.gradient v x⟫_ℝ ∂weightedMeasure w :=
        integral_add hint_v hint_g
    _ = (∫ x, w x * (WeightedH1.value u x * WeightedH1.value v x)) +
          ∫ x, w x * ⟪WeightedH1.gradient u x, WeightedH1.gradient v x⟫_ℝ := by
        simp only [integral_weightedMeasure_eq hw_cont hw_pos, smul_eq_mul]

/-- Exact integral formula for the squared Hilbert norm on `WeightedH1 w`. -/
theorem WeightedH1.norm_sq_eq_integral {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (u : WeightedH1 w) :
    ‖u‖ ^ 2 = (∫ x, w x * (WeightedH1.value u x) ^ 2) +
      ∫ x, w x * ‖WeightedH1.gradient u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, WeightedH1.inner_eq_integral hw_cont hw_pos u u]
  simp only [sq, real_inner_self_eq_norm_sq]

/-! ### Constructors and embeddings -/

/-- Assemble an element of `WeightedH1 w` from `L²(E, w dx)` functions `f` and `g` satisfying
`HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x))`. -/
def WeightedH1.ofHasWeakFDerivOn {w : E → ℝ} {f : E → ℝ} {g : E → E}
    (hf : MemLp f 2 (weightedMeasure w)) (hg : MemLp g 2 (weightedMeasure w))
    (h : HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x))) : WeightedH1 w :=
  have hJ : MemLp (fun x ↦ WithLp.toLp 2 (f x, g x)) 2 (weightedMeasure w) :=
    MemLp.of_fst_of_snd_prodLp
      ⟨by simpa only [WithLp.toLp_fst] using hf, by simpa only [WithLp.toLp_snd] using hg⟩
  ⟨hJ.toLp _, ⟨f, g, hJ.coeFn_toLp, h⟩⟩

/-- The value component of `WeightedH1.ofHasWeakFDerivOn hf hg h` equals `f` almost everywhere
against `weightedMeasure w`. -/
theorem WeightedH1.value_ofHasWeakFDerivOn_ae {w : E → ℝ} {f : E → ℝ} {g : E → E}
    (hf : MemLp f 2 (weightedMeasure w)) (hg : MemLp g 2 (weightedMeasure w))
    (h : HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x))) :
    WeightedH1.value (WeightedH1.ofHasWeakFDerivOn hf hg h) =ᵐ[weightedMeasure w] f := by
  have hJ : MemLp (fun x ↦ WithLp.toLp 2 (f x, g x)) 2 (weightedMeasure w) :=
    MemLp.of_fst_of_snd_prodLp
      ⟨by simpa only [WithLp.toLp_fst] using hf, by simpa only [WithLp.toLp_snd] using hg⟩
  filter_upwards [WeightedH1.value_apply_ae (WeightedH1.ofHasWeakFDerivOn hf hg h),
    hJ.coeFn_toLp] with x hv hx
  rw [hv]; change WithLp.fst ((hJ.toLp _) x) = f x; rw [hx, WithLp.toLp_fst]

/-- The gradient component of `WeightedH1.ofHasWeakFDerivOn hf hg h` equals `g` almost everywhere
against `weightedMeasure w`. -/
theorem WeightedH1.gradient_ofHasWeakFDerivOn_ae {w : E → ℝ} {f : E → ℝ} {g : E → E}
    (hf : MemLp f 2 (weightedMeasure w)) (hg : MemLp g 2 (weightedMeasure w))
    (h : HasWeakFDerivOn volume ⊤ f (fun x ↦ innerSL ℝ (g x))) :
    WeightedH1.gradient (WeightedH1.ofHasWeakFDerivOn hf hg h) =ᵐ[weightedMeasure w] g := by
  have hJ : MemLp (fun x ↦ WithLp.toLp 2 (f x, g x)) 2 (weightedMeasure w) :=
    MemLp.of_fst_of_snd_prodLp
      ⟨by simpa only [WithLp.toLp_fst] using hf, by simpa only [WithLp.toLp_snd] using hg⟩
  filter_upwards [WeightedH1.gradient_apply_ae (WeightedH1.ofHasWeakFDerivOn hf hg h),
    hJ.coeFn_toLp] with x hg' hx
  rw [hg']; change WithLp.snd ((hJ.toLp _) x) = g x; rw [hx, WithLp.toLp_snd]

/-- Construct an element of `WeightedH1 w` from a `C¹` function whose value and classical gradient
belong to `L²(E, w dx)`. -/
def WeightedH1.ofContDiff {w : E → ℝ} {f : E → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (weightedMeasure w)) (hg : MemLp (∇ f) 2 (weightedMeasure w)) :
    WeightedH1 w :=
  WeightedH1.ofHasWeakFDerivOn hf hg (hasWeakFDerivOn_gradient_of_contDiffOn hf_diff.contDiffOn)

/-- The value component of `WeightedH1.ofContDiff` agrees `weightedMeasure w`-a.e. with `f`. -/
theorem WeightedH1.value_ofContDiff_ae {w : E → ℝ} {f : E → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (weightedMeasure w)) (hg : MemLp (∇ f) 2 (weightedMeasure w)) :
    WeightedH1.value (WeightedH1.ofContDiff hf_diff hf hg) =ᵐ[weightedMeasure w] f :=
  WeightedH1.value_ofHasWeakFDerivOn_ae hf hg _

/-- The gradient component of `WeightedH1.ofContDiff` agrees `weightedMeasure w`-a.e. with `∇ f`. -/
theorem WeightedH1.gradient_ofContDiff_ae {w : E → ℝ} {f : E → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hf : MemLp f 2 (weightedMeasure w)) (hg : MemLp (∇ f) 2 (weightedMeasure w)) :
    WeightedH1.gradient (WeightedH1.ofContDiff hf_diff hf hg) =ᵐ[weightedMeasure w] ∇ f :=
  WeightedH1.gradient_ofHasWeakFDerivOn_ae hf hg _

private theorem memLp_weightedMeasure_of_hasCompactSupport {F : Type*} [NormedAddCommGroup F]
    {w : E → ℝ} (hw_cont : Continuous w) {f : E → F} (hf_cont : Continuous f)
    (hf_cpt : HasCompactSupport f) : MemLp f 2 (weightedMeasure w) := by
  obtain ⟨M, -, -, hM⟩ :=
    exists_nonneg_weightedMeasure_restrict_le_smul_volume hw_cont hf_cpt
  have hmem_vol : MemLp f 2 (volume.restrict (tsupport f)) :=
    (hf_cont.memLp_of_hasCompactSupport hf_cpt).restrict _
  have hmem_w_res : MemLp f 2 ((weightedMeasure w).restrict (tsupport f)) :=
    (hmem_vol.smul_measure ENNReal.ofReal_ne_top).mono_measure hM
  have hind : (tsupport f).indicator f = f := by
    ext x; by_cases hx : x ∈ tsupport f
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  rw [← hind]
  exact (memLp_indicator_iff_restrict (isClosed_tsupport f).measurableSet.nullMeasurableSet).2
    hmem_w_res

/-- Embed a smooth compactly supported test function `φ : 𝓓((⊤ : Opens E), ℝ)` into
`WeightedH1 w` for any continuous weight `w`. -/
def WeightedH1.ofTestFunction {w : E → ℝ} (hw_cont : Continuous w)
    (φ : 𝓓((⊤ : Opens E), ℝ)) : WeightedH1 w :=
  have hφ1 : ContDiff ℝ 1 (φ : E → ℝ) := φ.contDiff.of_le (by simp)
  have hgrad_cont : Continuous (∇ (φ : E → ℝ)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hφ1.continuous_fderiv one_ne_zero)
  have hgrad_cpt : HasCompactSupport (∇ (φ : E → ℝ)) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)
  WeightedH1.ofHasWeakFDerivOn
    (memLp_weightedMeasure_of_hasCompactSupport hw_cont φ.continuous φ.hasCompactSupport)
    (memLp_weightedMeasure_of_hasCompactSupport hw_cont hgrad_cont hgrad_cpt)
    (hasWeakFDerivOn_testFunction φ)

/-- The value of `WeightedH1.ofTestFunction hw_cont φ` agrees `weightedMeasure w`-a.e. with `φ`. -/
theorem WeightedH1.value_ofTestFunction_ae {w : E → ℝ} (hw_cont : Continuous w)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    WeightedH1.value (WeightedH1.ofTestFunction hw_cont φ) =ᵐ[weightedMeasure w] φ := by
  dsimp only [WeightedH1.ofTestFunction]; exact WeightedH1.value_ofHasWeakFDerivOn_ae _ _ _

/-- The gradient of `WeightedH1.ofTestFunction hw_cont φ` agrees `weightedMeasure w`-a.e. with
`∇ φ`. -/
theorem WeightedH1.gradient_ofTestFunction_ae {w : E → ℝ} (hw_cont : Continuous w)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    WeightedH1.gradient (WeightedH1.ofTestFunction hw_cont φ) =ᵐ[weightedMeasure w]
      ∇ (φ : E → ℝ) := by
  dsimp only [WeightedH1.ofTestFunction]; exact WeightedH1.gradient_ofHasWeakFDerivOn_ae _ _ _

/-- When `w` is integrable against `volume`, every constant `c : ℝ` belongs to `WeightedH1 w` with
zero weak gradient. -/
def WeightedH1.const {w : E → ℝ} (hw : Integrable w volume) (c : ℝ) : WeightedH1 w :=
  have : IsFiniteMeasure (weightedMeasure w) := isFiniteMeasure_weightedMeasure hw
  WeightedH1.ofHasWeakFDerivOn (memLp_const c) MemLp.zero <| by
    have h : HasWeakFDerivOn volume (⊤ : Opens E) (fun _ : E ↦ c) 0 :=
      hasWeakFDerivOn_iff.2 fun _ ↦ hasWeakLineDerivOn_const c
    convert h using 1; ext x v; simp

/-- The value of `WeightedH1.const hw c` is `c` almost everywhere against `weightedMeasure w`. -/
theorem WeightedH1.value_const_ae {w : E → ℝ} (hw : Integrable w volume) (c : ℝ) :
    WeightedH1.value (WeightedH1.const hw c) =ᵐ[weightedMeasure w] fun _ ↦ c := by
  dsimp only [WeightedH1.const]; exact WeightedH1.value_ofHasWeakFDerivOn_ae _ _ _

/-- The gradient of `WeightedH1.const hw c` is `0` a.e. against `weightedMeasure w`. -/
theorem WeightedH1.gradient_const_ae {w : E → ℝ} (hw : Integrable w volume) (c : ℝ) :
    WeightedH1.gradient (WeightedH1.const hw c) =ᵐ[weightedMeasure w] 0 := by
  dsimp only [WeightedH1.const]; exact WeightedH1.gradient_ofHasWeakFDerivOn_ae _ _ _

/-- The weak gradient of `WeightedH1.const hw c` is zero in `L²(E, w dx)`. -/
@[simp]
theorem WeightedH1.gradient_const {w : E → ℝ} (hw : Integrable w volume) (c : ℝ) :
    WeightedH1.gradient (WeightedH1.const hw c) = 0 :=
  Lp.ext ((WeightedH1.gradient_const_ae hw c).trans (Lp.coeFn_zero E 2 (weightedMeasure w)).symm)

/-- Continuous linear weight-comparison embedding `WeightedH1 w₂ →L[ℝ] WeightedH1 w₁` whenever
`w₁ x ≤ C * w₂ x` everywhere with `0 ≤ C`. -/
def WeightedH1.ofWeightLE {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, w₁ x ≤ C * w₂ x) : WeightedH1 w₂ →L[ℝ] WeightedH1 w₁ :=
  ContinuousLinearMap.codRestrict
    ((Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top (weightedMeasure_le_smul_of_le hC hw)).comp
      (weightedH1Submodule w₂).subtypeL)
    (weightedH1Submodule w₁) fun u ↦ by
      rcases u.2 with ⟨f, g, hfg, hweak⟩
      have hle := weightedMeasure_le_smul_of_le hC hw
      refine ⟨f, g, ?_, hweak⟩
      filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle u.1,
        (absolutelyContinuous_of_le_smul hle) hfg] with x hx1 hx2
      exact hx1.trans hx2

/-- `WeightedH1.ofWeightLE` preserves the value representative almost everywhere against
`weightedMeasure w₁`. -/
theorem WeightedH1.value_ofWeightLE_ae {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, w₁ x ≤ C * w₂ x) (u : WeightedH1 w₂) :
    WeightedH1.value (WeightedH1.ofWeightLE hC hw u) =ᵐ[weightedMeasure w₁]
      WeightedH1.value u := by
  have hle := weightedMeasure_le_smul_of_le hC hw
  have hcoe : ((WeightedH1.ofWeightLE hC hw u : WeightedH1 w₁).1 : E → Sobolev1Jet E)
      =ᵐ[weightedMeasure w₁] u.1 :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle u.1
  filter_upwards [WeightedH1.value_apply_ae (WeightedH1.ofWeightLE hC hw u), hcoe,
    (absolutelyContinuous_of_le_smul hle) (WeightedH1.value_apply_ae u)] with x hv1 hc hv2
  rw [hv1, hc, hv2]

/-- `WeightedH1.ofWeightLE` preserves the weak-gradient representative almost everywhere against
`weightedMeasure w₁`. -/
theorem WeightedH1.gradient_ofWeightLE_ae {w₁ w₂ : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, w₁ x ≤ C * w₂ x) (u : WeightedH1 w₂) :
    WeightedH1.gradient (WeightedH1.ofWeightLE hC hw u) =ᵐ[weightedMeasure w₁]
      WeightedH1.gradient u := by
  have hle := weightedMeasure_le_smul_of_le hC hw
  have hcoe : ((WeightedH1.ofWeightLE hC hw u : WeightedH1 w₁).1 : E → Sobolev1Jet E)
      =ᵐ[weightedMeasure w₁] u.1 :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle u.1
  filter_upwards [WeightedH1.gradient_apply_ae (WeightedH1.ofWeightLE hC hw u), hcoe,
    (absolutelyContinuous_of_le_smul hle) (WeightedH1.gradient_apply_ae u)] with x hg1 hc hg2
  rw [hg1, hc, hg2]

/-! ### Local restriction to `TauCeti.W1p volume Ω 2` -/

/-- Continuous linear restriction of `WeightedH1 w` to `W1p volume Ω 2` on any bounded open set
`Ω`. -/
def WeightedH1.toW1pL {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    WeightedH1 w →L[ℝ] W1p volume Ω 2 :=
  ContinuousLinearMap.codRestrict
    ((jetToW1pL hw_cont hw_pos hΩ).comp (weightedH1Submodule w).subtypeL)
    (w1pSubmodule volume Ω 2).toSubmodule
    fun u ↦ (mem_weightedH1Submodule_iff_forall_jetToW1pL hw_cont hw_pos u.1).1 u.2 Ω hΩ

/-- Local restriction of `u : WeightedH1 w` to `W1p volume Ω 2` on a bounded open set `Ω`. -/
def WeightedH1.toW1p {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (u : WeightedH1 w) :
    W1p volume Ω 2 :=
  WeightedH1.toW1pL hw_cont hw_pos hΩ u

@[simp, grind =]
theorem WeightedH1.toW1pL_apply {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (u : WeightedH1 w) :
    WeightedH1.toW1pL hw_cont hw_pos hΩ u = WeightedH1.toW1p hw_cont hw_pos hΩ u := (rfl)

/-- The value of `WeightedH1.toW1p hw_cont hw_pos hΩ u` agrees almost everywhere on `Ω` with the
value of `u`. -/
theorem WeightedH1.value_toW1p_ae {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (u : WeightedH1 w) :
    (W1p.value (WeightedH1.toW1p hw_cont hw_pos hΩ u) : E → ℝ) =ᵐ[volume.restrict Ω]
      WeightedH1.value u := by
  have hv_vol := (ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.value_apply_ae u)
  filter_upwards [W1p.value_apply_ae (WeightedH1.toW1p hw_cont hw_pos hΩ u),
    coeFn_jetToW1pL hw_cont hw_pos hΩ u.1, ae_restrict_of_ae hv_vol] with x hv1 hcoe hv2
  rw [hv1, hv2]; exact congrArg WithLp.fst hcoe

/-- The weak gradient of `WeightedH1.toW1p hw_cont hw_pos hΩ u` agrees almost everywhere on `Ω`
with the weak gradient of `u`. -/
theorem WeightedH1.gradient_toW1p_ae {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) (u : WeightedH1 w) :
    (W1p.gradient (WeightedH1.toW1p hw_cont hw_pos hΩ u) : E → E) =ᵐ[volume.restrict Ω]
      WeightedH1.gradient u := by
  have hg_vol := (ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.gradient_apply_ae u)
  filter_upwards [W1p.gradient_apply_ae (WeightedH1.toW1p hw_cont hw_pos hΩ u),
    coeFn_jetToW1pL hw_cont hw_pos hΩ u.1, ae_restrict_of_ae hg_vol] with x hg1 hcoe hg2
  rw [hg1, hg2]; exact congrArg WithLp.snd hcoe

/-! ### Density of smooth compactly supported functions in `WeightedH1 w` -/

private def radialUnitBump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

private def radialCutoff (n : ℕ) : E → ℝ :=
  fun x ↦ radialUnitBump (E := E) (((n : ℝ) + 1)⁻¹ • x)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_radialCutoff (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialCutoff (E := E) n) :=
  (radialUnitBump (E := E)).contDiff.comp (contDiff_const_smul _)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem exists_norm_fderiv_radialUnitBump_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ (radialUnitBump (E := E)) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((radialUnitBump (E := E)).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      ((radialUnitBump (E := E)).hasCompactSupport.fderiv ℝ).norm
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun x ↦ hC ⟨x, rfl⟩⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gradient_radialCutoff_le {C : ℝ}
    (hC : ∀ x : E, ‖fderiv ℝ (radialUnitBump (E := E)) x‖ ≤ C) (n : ℕ) (x : E) :
    ‖∇ (radialCutoff n) x‖ ≤ C := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_gradient_eq_norm_fderiv]
  change ‖fderiv ℝ (fun y ↦ radialUnitBump (E := E) (((n : ℝ) + 1)⁻¹ • y)) x‖ ≤ C
  rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn)]
  calc ((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ (radialUnitBump (E := E)) (((n : ℝ) + 1)⁻¹ • x)‖
      ≤ 1 * C := mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) (hC _) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

omit [MeasurableSpace E] [BorelSpace E] in
private theorem radialCutoff_eventuallyEq_one {n : ℕ} {x : E} (hx : ‖x‖ < (n : ℝ) + 1) :
    radialCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  apply (radialUnitBump (E := E)).one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    show (radialUnitBump (E := E)).rIn = 1 from rfl, inv_mul_le_iff₀ hn, mul_one]
  exact (mem_ball_zero_iff.1 hy).le

omit [MeasurableSpace E] [BorelSpace E] in
private theorem radialCutoff_eventuallyEq_zero {n : ℕ} {x : E}
    (hx : 2 * ((n : ℝ) + 1) < ‖x‖) : radialCutoff n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  apply (radialUnitBump (E := E)).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn),
    show (radialUnitBump (E := E)).rOut = 2 from rfl, le_inv_mul_iff₀ hn]
  linarith

private def cutoffWeightedH1 {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    {C : ℝ} (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C)
    (n : ℕ) (u : WeightedH1 w) : WeightedH1 w :=
  have hχ_meas : Measurable (radialCutoff (E := E) n) :=
    (contDiff_radialCutoff n).continuous.measurable
  have hgradχ_cont : Continuous (∇ (radialCutoff (E := E) n)) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (((contDiff_radialCutoff n).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hf_mem : MemLp (fun x ↦ radialCutoff n x • WeightedH1.value u x) 2 (weightedMeasure w) :=
    (Lp.memLp (WeightedH1.value u)).of_le
      (hχ_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        have h0 : 0 ≤ radialCutoff n x := (radialUnitBump (E := E)).nonneg
        have h1 : radialCutoff n x ≤ 1 := (radialUnitBump (E := E)).le_one
        rw [norm_smul, Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1)
  have hg1_mem : MemLp (fun x ↦ radialCutoff n x • WeightedH1.gradient u x) 2
      (weightedMeasure w) :=
    (Lp.memLp (WeightedH1.gradient u)).of_le
      (hχ_meas.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by
        have h0 : 0 ≤ radialCutoff n x := (radialUnitBump (E := E)).nonneg
        have h1 : radialCutoff n x ≤ 1 := (radialUnitBump (E := E)).le_one
        rw [norm_smul, Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1)
  have hg2_mem : MemLp (fun x ↦ WeightedH1.value u x • ∇ (radialCutoff n) x) 2
      (weightedMeasure w) :=
    (Lp.memLp (WeightedH1.value u)).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable _).smul hgradχ_cont.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hgrad n x) (norm_nonneg _))
  WeightedH1.ofHasWeakFDerivOn hf_mem (hg1_mem.add hg2_mem)
    ((WeightedH1.hasWeakFDerivOn hw_cont hw_pos u).contDiff_smul_gradient
      (contDiff_radialCutoff n))

private theorem value_cutoffWeightedH1_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) {C : ℝ} (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C)
    (n : ℕ) (u : WeightedH1 w) :
    WeightedH1.value (cutoffWeightedH1 hw_cont hw_pos hgrad n u) =ᵐ[weightedMeasure w]
      fun x ↦ radialCutoff n x • WeightedH1.value u x := by
  dsimp only [cutoffWeightedH1]; exact WeightedH1.value_ofHasWeakFDerivOn_ae _ _ _

private theorem gradient_cutoffWeightedH1_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) {C : ℝ} (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C)
    (n : ℕ) (u : WeightedH1 w) :
    WeightedH1.gradient (cutoffWeightedH1 hw_cont hw_pos hgrad n u) =ᵐ[weightedMeasure w]
      fun x ↦ radialCutoff n x • WeightedH1.gradient u x +
        WeightedH1.value u x • ∇ (radialCutoff n) x := by
  dsimp only [cutoffWeightedH1]; exact WeightedH1.gradient_ofHasWeakFDerivOn_ae _ _ _

private theorem tendsto_cutoffWeightedH1 {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) {C : ℝ} (hC : 0 ≤ C)
    (hgrad : ∀ n (x : E), ‖∇ (radialCutoff n) x‖ ≤ C) (u : WeightedH1 w) :
    Tendsto (fun n ↦ cutoffWeightedH1 hw_cont hw_pos hgrad n u) atTop (𝓝 u) := by
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hval (n : ℕ) : ∀ᵐ x ∂weightedMeasure w,
      ((cutoffWeightedH1 hw_cont hw_pos hgrad n u).1 x - u.1 x).fst =
        (radialCutoff n x - 1) • WeightedH1.value u x := by
    filter_upwards [WeightedH1.value_apply_ae (cutoffWeightedH1 hw_cont hw_pos hgrad n u),
      WeightedH1.value_apply_ae u,
      value_cutoffWeightedH1_ae hw_cont hw_pos hgrad n u] with x hv1 hvu hv2
    rw [WithLp.sub_fst, ← hv1, ← hvu, hv2, sub_smul, one_smul]
  have hgrd (n : ℕ) : ∀ᵐ x ∂weightedMeasure w,
      ((cutoffWeightedH1 hw_cont hw_pos hgrad n u).1 x - u.1 x).snd =
        (radialCutoff n x - 1) • WeightedH1.gradient u x +
          WeightedH1.value u x • ∇ (radialCutoff n) x := by
    filter_upwards [WeightedH1.gradient_apply_ae (cutoffWeightedH1 hw_cont hw_pos hgrad n u),
      WeightedH1.gradient_apply_ae u,
      gradient_cutoffWeightedH1_ae hw_cont hw_pos hgrad n u] with x hg1 hgu hg2
    rw [WithLp.sub_snd, ← hg1, ← hgu, hg2, sub_smul, one_smul]; abel
  refine tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 + C).toNNReal) ENNReal.ofNat_ne_top
    (Eventually.of_forall fun _ ↦ Lp.aestronglyMeasurable _) (Lp.memLp u.1)
    (Eventually.of_forall fun n ↦ ?_) ?_
  · filter_upwards [hval n, hgrd n, WeightedH1.value_apply_ae u, WeightedH1.gradient_apply_ae u]
      with x hfst hsnd hvu hgu
    have h0 : 0 ≤ radialCutoff n x := (radialUnitBump (E := E)).nonneg
    have h1' : radialCutoff n x ≤ 1 := (radialUnitBump (E := E)).le_one
    have hs : |radialCutoff n x - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have ha : ‖WeightedH1.value u x‖ ≤ ‖u.1 x‖ := hvu ▸ WithLp.norm_fst_le (x := u.1 x)
    have hG : ‖WeightedH1.gradient u x‖ ≤ ‖u.1 x‖ := hgu ▸ WithLp.norm_snd_le (x := u.1 x)
    have hle : ‖(cutoffWeightedH1 hw_cont hw_pos hgrad n u).1 x - u.1 x‖ ≤
        (2 + C) * ‖u.1 x‖ := by
      refine (WithLp.prod_norm_le_norm_fst_add_norm_snd _).trans ?_
      rw [hfst, hsnd]
      have h1 : ‖(radialCutoff n x - 1) • WeightedH1.value u x‖ ≤ ‖WeightedH1.value u x‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hs
      have h2 : ‖(radialCutoff n x - 1) • WeightedH1.gradient u x +
          WeightedH1.value u x • ∇ (radialCutoff n) x‖ ≤
          ‖WeightedH1.gradient u x‖ + ‖WeightedH1.value u x‖ * C := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hs
        · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hgrad n x) (norm_nonneg _)
      nlinarith [norm_nonneg (WeightedH1.value u x), norm_nonneg (WeightedH1.gradient u x)]
    simpa only [ofReal_norm, ENNReal.ofNNReal_toNNReal,
      ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 2 + C)] using ENNReal.ofReal_le_ofReal hle
  · filter_upwards [ae_all_iff.2 hval, ae_all_iff.2 hgrd] with x hfst hsnd
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
    have hψ := radialCutoff_eventuallyEq_one (E := E) (n := n) (x := x) (by linarith)
    have hf0 : ((cutoffWeightedH1 hw_cont hw_pos hgrad n u).1 x - u.1 x).fst = 0 := by
      rw [hfst n, hψ.eq_of_nhds, sub_self, zero_smul]
    have hg0 : ((cutoffWeightedH1 hw_cont hw_pos hgrad n u).1 x - u.1 x).snd = 0 := by
      rw [hsnd n, hψ.eq_of_nhds, hψ.gradient_eq.trans (gradient_fun_const _ _), sub_self,
        zero_smul, smul_zero, add_zero]
    exact sub_eq_zero.1 ((WithLp.ext_iff _).2 (Prod.ext hf0 hg0))

/-- **Density of `C_c^∞(E)` in `WeightedH1 w`.** For every continuous strictly positive weight
`w : E → ℝ` (with no growth restrictions at infinity) and every `u : WeightedH1 w`, there exists a
smooth compactly supported test function approximating `u` arbitrarily closely in `WeightedH1 w`. -/
theorem WeightedH1.exists_testFunction_approx {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (u : WeightedH1 w) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓓((⊤ : Opens E), ℝ), ‖u - WeightedH1.ofTestFunction hw_cont φ‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fderiv_radialUnitBump_le (E := E)
  have hgrad := norm_gradient_radialCutoff_le hbound
  have htend := tendsto_cutoffWeightedH1 hw_cont hw_pos hC hgrad u
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 2) (half_pos hε)
  set uN := cutoffWeightedH1 hw_cont hw_pos hgrad N u
  have huN_dist : ‖u - uN‖ < ε / 2 := by rw [norm_sub_rev, ← dist_eq_norm]; exact hN N le_rfl
  set R : ℝ := 2 * ((N : ℝ) + 1)
  set K : Set E := closedBall (0 : E) R
  set Ω : Opens E := ⟨ball (0 : E) (R + 1), isOpen_ball⟩
  have hΩ_bdd : Bornology.IsBounded (Ω : Set E) := isBounded_ball
  have hKΩ : K ⊆ (Ω : Set E) := closedBall_subset_ball (by linarith)
  set v : W1p volume Ω 2 := WeightedH1.toW1p hw_cont hw_pos hΩ_bdd uN
  have huN_zero_val : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value uN x = 0 := by
    filter_upwards [(ae_weightedMeasure_iff hw_cont hw_pos).1
      (value_cutoffWeightedH1_ae hw_cont hw_pos hgrad N u)] with x hv hxK
    have hxR : R < ‖x‖ := by simpa only [K, mem_closedBall_zero_iff, not_le] using hxK
    rw [hv, (radialCutoff_eventuallyEq_zero hxR).eq_of_nhds, zero_smul]
  have huN_zero_grad : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.gradient uN x = 0 := by
    filter_upwards [(ae_weightedMeasure_iff hw_cont hw_pos).1
      (gradient_cutoffWeightedH1_ae hw_cont hw_pos hgrad N u)] with x hg hxK
    have hxR : R < ‖x‖ := by simpa only [K, mem_closedBall_zero_iff, not_le] using hxK
    have hψ := radialCutoff_eventuallyEq_zero hxR
    rw [hg, hψ.eq_of_nhds, hψ.gradient_eq.trans (gradient_fun_const _ _), zero_smul, smul_zero,
      add_zero]
  have hv_mem : v ∈ w1p0Submodule volume Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact ENNReal.ofNat_ne_top (isCompact_closedBall _ _) hKΩ ?_
    filter_upwards [WeightedH1.value_toW1p_ae hw_cont hw_pos hΩ_bdd uN,
      ae_restrict_of_ae huN_zero_val] with x h1 h2 hxK
    rw [h1, h2 hxK]
  obtain ⟨M, hM0, hMw, -⟩ :=
    exists_nonneg_weightedMeasure_restrict_le_smul_volume hw_cont hΩ_bdd.isCompact_closure
  have hM1 : 0 < M + 1 := by linarith
  have hδ_pos : 0 < ε / (2 * Real.sqrt (M + 1)) := by positivity
  have hv_cl : v ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rwa [← coe_w1p0Submodule (mu := volume) (Omega := Ω) (p := 2)]
  obtain ⟨_, ⟨ψ, rfl⟩, hψ_dist⟩ := Metric.mem_closure_iff.1 hv_cl _ hδ_pos
  let Φ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, subset_univ _⟩
  have hΦ_coe : (Φ : E → ℝ) = (ψ : E → ℝ) := rfl
  set uΦ := WeightedH1.ofTestFunction hw_cont Φ
  have hdiff_val : ∀ᵐ x ∂volume, x ∉ (Ω : Set E) → WeightedH1.value (uN - uΦ) x = 0 := by
    filter_upwards [(ae_weightedMeasure_iff hw_cont hw_pos).1
        (Lp.coeFn_sub (WeightedH1.value uN) (WeightedH1.value uΦ)), huN_zero_val,
      (ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.value_ofTestFunction_ae hw_cont Φ)]
      with x hsub h0 hΦv hxΩ
    change (WeightedH1.valueL (uN - uΦ)) x = 0
    rw [map_sub, WeightedH1.valueL_apply, WeightedH1.valueL_apply, hsub, Pi.sub_apply,
      h0 (fun h ↦ hxΩ (hKΩ h)), hΦv, hΦ_coe,
      image_eq_zero_of_notMem_tsupport (fun h ↦ hxΩ (ψ.tsupport_subset h)), sub_zero]
  have hdiff_grad : ∀ᵐ x ∂volume, x ∉ (Ω : Set E) → WeightedH1.gradient (uN - uΦ) x = 0 := by
    filter_upwards [(ae_weightedMeasure_iff hw_cont hw_pos).1
        (Lp.coeFn_sub (WeightedH1.gradient uN) (WeightedH1.gradient uΦ)), huN_zero_grad,
      (ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.gradient_ofTestFunction_ae hw_cont Φ)]
      with x hsub h0 hΦg hxΩ
    change (WeightedH1.gradientL (uN - uΦ)) x = 0
    have hgrad0 : ∇ (ψ : E → ℝ) x = 0 := by
      simp only [_root_.gradient, fderiv_of_notMem_tsupport ℝ (fun h ↦ hxΩ (ψ.tsupport_subset h)),
        map_zero]
    rw [map_sub, WeightedH1.gradientL_apply, WeightedH1.gradientL_apply, hsub, Pi.sub_apply,
      h0 (fun h ↦ hxΩ (hKΩ h)), hΦg, hΦ_coe, hgrad0, sub_zero]
  have hsq_le : ‖uN - uΦ‖ ^ 2 ≤ (M + 1) * ‖v - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ ^ 2 := by
    rw [WeightedH1.norm_sq_eq_integral hw_cont hw_pos,
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      ← W1p.integral_value_sq_eq_norm_value_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, mul_add]
    have hval_int : Integrable (fun x ↦ w x * (WeightedH1.value (uN - uΦ) x) ^ 2) volume := by
      have h := (memLp_weightedMeasure_iff hw_cont hw_pos).1 (Lp.memLp (WeightedH1.value (uN - uΦ)))
      simpa only [Real.norm_eq_abs, sq_abs] using h.2
    have hgrad_int : Integrable (fun x ↦ w x * ‖WeightedH1.gradient (uN - uΦ) x‖ ^ 2) volume :=
      ((memLp_weightedMeasure_iff hw_cont hw_pos).1 (Lp.memLp (WeightedH1.gradient (uN - uΦ)))).2
    have hv_eq : (fun x ↦ (WeightedH1.value (uN - uΦ) x) ^ 2) =ᵐ[volume.restrict Ω]
        fun x ↦ (W1p.value (v - W1p.ofTestFunctionₗ volume Ω 2 ψ) x) ^ 2 := by
      have h1 : (WeightedH1.value (uN - uΦ) : E → ℝ) =ᵐ[volume]
          fun x ↦ WeightedH1.value uN x - Φ x := by
        filter_upwards [(ae_weightedMeasure_iff hw_cont hw_pos).1
            (Lp.coeFn_sub (WeightedH1.value uN) (WeightedH1.value uΦ)),
          (ae_weightedMeasure_iff hw_cont hw_pos).1 (WeightedH1.value_ofTestFunction_ae hw_cont Φ)]
          with x hsub hΦv
        change (WeightedH1.valueL (uN - uΦ)) x = _
        rw [map_sub, WeightedH1.valueL_apply, WeightedH1.valueL_apply, hsub, Pi.sub_apply, hΦv]
      filter_upwards [ae_restrict_of_ae h1, WeightedH1.value_toW1p_ae hw_cont hw_pos hΩ_bdd uN,
        W1p.value_sub_ae v (W1p.ofTestFunctionₗ volume Ω 2 ψ),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with x hx1 htv hsub hψv
      rw [hx1, hsub, Pi.sub_apply, htv, hψv, hΦ_coe]
    have hg_eq : (fun x ↦ ‖WeightedH1.gradient (uN - uΦ) x‖ ^ 2) =ᵐ[volume.restrict Ω]
        fun x ↦ ‖W1p.gradient (v - W1p.ofTestFunctionₗ volume Ω 2 ψ) x‖ ^ 2 := by
      have h1 : (WeightedH1.gradient (uN - uΦ) : E → E) =ᵐ[volume]
          fun x ↦ WeightedH1.gradient uN x - ∇ (Φ : E → ℝ) x := by
        filter_upwards [(ae_weightedMeasure_iff hw_cont hw_pos).1
            (Lp.coeFn_sub (WeightedH1.gradient uN) (WeightedH1.gradient uΦ)),
          (ae_weightedMeasure_iff hw_cont hw_pos).1
            (WeightedH1.gradient_ofTestFunction_ae hw_cont Φ)] with x hsub hΦg
        change (WeightedH1.gradientL (uN - uΦ)) x = _
        rw [map_sub, WeightedH1.gradientL_apply, WeightedH1.gradientL_apply, hsub, Pi.sub_apply,
          hΦg]
      have hψg : (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) : E → E) =ᵐ[volume.restrict Ω]
          ∇ (ψ : E → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae 2 ψ
      have hsub_g : (W1p.gradient (v - W1p.ofTestFunctionₗ volume Ω 2 ψ) : E → E)
          =ᵐ[volume.restrict Ω]
          W1p.gradient v - W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ) := by
        simpa only [W1p.gradient_sub] using
          Lp.coeFn_sub (W1p.gradient v) (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 ψ))
      filter_upwards [ae_restrict_of_ae h1, WeightedH1.gradient_toW1p_ae hw_cont hw_pos hΩ_bdd uN,
        hsub_g, hψg] with x hx1 htg hsub hψg'
      rw [hx1, hsub, Pi.sub_apply, htg, hψg', hΦ_coe]
    have hI1 : ∫ x, w x * (WeightedH1.value (uN - uΦ) x) ^ 2 ≤
        (M + 1) * ∫ x in Ω, (W1p.value (v - W1p.ofTestFunctionₗ volume Ω 2 ψ) x) ^ 2 := by
      rw [← integral_const_mul, ← setIntegral_eq_integral_of_ae_compl_eq_zero
        (hdiff_val.mono fun x hx hxΩ ↦ by simp [hx hxΩ]),
        ← integral_congr_ae (hv_eq.mono fun _ hx ↦ congrArg ((M + 1) * ·) hx)]
      refine setIntegral_mono_ae_restrict hval_int.integrableOn
        (((Lp.memLp (W1p.value (v - W1p.ofTestFunctionₗ volume Ω 2 ψ))).norm.integrable_sq.congr
          (hv_eq.symm.mono fun _ hx ↦ by simpa [Real.norm_eq_abs, sq_abs] using hx)).const_mul
          (M + 1)) ?_
      exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hxΩ ↦
        mul_le_mul_of_nonneg_right ((hMw x (subset_closure hxΩ)).trans (by linarith)) (sq_nonneg _)
    have hI2 : ∫ x, w x * ‖WeightedH1.gradient (uN - uΦ) x‖ ^ 2 ≤
        (M + 1) * ∫ x in Ω, ‖W1p.gradient (v - W1p.ofTestFunctionₗ volume Ω 2 ψ) x‖ ^ 2 := by
      rw [← integral_const_mul, ← setIntegral_eq_integral_of_ae_compl_eq_zero
        (hdiff_grad.mono fun x hx hxΩ ↦ by simp [hx hxΩ]),
        ← integral_congr_ae (hg_eq.mono fun _ hx ↦ congrArg ((M + 1) * ·) hx)]
      refine setIntegral_mono_ae_restrict hgrad_int.integrableOn
        (((Lp.memLp (W1p.gradient (v - W1p.ofTestFunctionₗ volume Ω 2 ψ))).norm.integrable_sq.congr
          hg_eq.symm).const_mul (M + 1)) ?_
      exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hxΩ ↦
        mul_le_mul_of_nonneg_right ((hMw x (subset_closure hxΩ)).trans (by linarith)) (sq_nonneg _)
    exact add_le_add hI1 hI2
  have huN_uΦ : ‖uN - uΦ‖ < ε / 2 := by
    have hsqrt : ‖uN - uΦ‖ ≤ Real.sqrt (M + 1) * ‖v - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ := by
      calc ‖uN - uΦ‖ = Real.sqrt (‖uN - uΦ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((M + 1) * ‖v - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ ^ 2) :=
            Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (M + 1) * ‖v - W1p.ofTestFunctionₗ volume Ω 2 ψ‖ := by
            rw [Real.sqrt_mul hM1.le, Real.sqrt_sq (norm_nonneg _)]
    have hpos : 0 < Real.sqrt (M + 1) := Real.sqrt_pos.2 hM1
    refine hsqrt.trans_lt ?_
    rw [← dist_eq_norm]
    calc Real.sqrt (M + 1) * dist v (W1p.ofTestFunctionₗ volume Ω 2 ψ)
        < Real.sqrt (M + 1) * (ε / (2 * Real.sqrt (M + 1))) :=
          mul_lt_mul_of_pos_left hψ_dist hpos
      _ = ε / 2 := by field_simp [hpos.ne']
  refine ⟨Φ, ?_⟩
  calc ‖u - uΦ‖ = ‖(u - uN) + (uN - uΦ)‖ := by abel_nf
    _ ≤ ‖u - uN‖ + ‖uN - uΦ‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add huN_dist huN_uΦ
    _ = ε := add_halves ε

/-! ### Stampacchia positive and negative parts and truncation -/

/-- The positive part `u⁺` of `u : WeightedH1 w`, with value `max (value u x) 0` and weak gradient
`{x | 0 < value u x}.indicator (gradient u) x`. -/
def WeightedH1.posPart {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u : WeightedH1 w) : WeightedH1 w :=
  have hf : MemLp (fun x ↦ max (WeightedH1.value u x) 0) 2 (weightedMeasure w) :=
    (Lp.memLp (WeightedH1.value u)).pos_part
  have hmeas : MeasurableSet {x : E | 0 < WeightedH1.value u x} :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (WeightedH1.value u)).measurable
  have hg : MemLp ({x | 0 < WeightedH1.value u x}.indicator (WeightedH1.gradient u)) 2
      (weightedMeasure w) :=
    (Lp.memLp (WeightedH1.gradient u)).indicator hmeas.nullMeasurableSet
  WeightedH1.ofHasWeakFDerivOn hf hg <| by
    rw [hasWeakFDerivOn_iff_forall_isCompact_closure]
    intro V hVc _
    have hV_bdd : Bornology.IsBounded (V : Set E) := hVc.isBounded.subset subset_closure
    set v := WeightedH1.toW1p hw_cont hw_pos hV_bdd u
    refine ((W1p.hasWeakFDerivOn_posPart ENNReal.ofNat_ne_top v).congr_ae ?_).congr_ae_deriv ?_
    · exact (WeightedH1.value_toW1p_ae hw_cont hw_pos hV_bdd u).mono fun _ hx ↦ by
        dsimp only [v]; rw [hx]
    · filter_upwards [WeightedH1.value_toW1p_ae hw_cont hw_pos hV_bdd u,
        WeightedH1.gradient_toW1p_ae hw_cont hw_pos hV_bdd u] with x hvx hgx
      change W1p.value v x = WeightedH1.value u x at hvx
      change W1p.gradient v x = WeightedH1.gradient u x at hgx
      by_cases hx : 0 < WeightedH1.value u x
      · have hx' : 0 < W1p.value v x := hvx.symm ▸ hx
        simp [indicator_of_mem, hx, hx', hgx]
      · have hx' : ¬ 0 < W1p.value v x := hvx.symm ▸ hx
        simp [indicator_of_notMem, hx, hx']

/-- The value of `WeightedH1.posPart hw_cont hw_pos u` is `max (value u x) 0` almost everywhere
against `weightedMeasure w`. -/
theorem WeightedH1.value_posPart_ae {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u : WeightedH1 w) :
    WeightedH1.value (WeightedH1.posPart hw_cont hw_pos u) =ᵐ[weightedMeasure w]
      fun x ↦ max (WeightedH1.value u x) 0 := by
  dsimp only [WeightedH1.posPart]; exact WeightedH1.value_ofHasWeakFDerivOn_ae _ _ _

/-- The weak gradient of `WeightedH1.posPart hw_cont hw_pos u` is
`{x | 0 < value u x}.indicator (gradient u)` almost everywhere against `weightedMeasure w`. -/
theorem WeightedH1.gradient_posPart_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (u : WeightedH1 w) :
    WeightedH1.gradient (WeightedH1.posPart hw_cont hw_pos u) =ᵐ[weightedMeasure w]
      {x | 0 < WeightedH1.value u x}.indicator (WeightedH1.gradient u) := by
  dsimp only [WeightedH1.posPart]; exact WeightedH1.gradient_ofHasWeakFDerivOn_ae _ _ _

/-- The negative part `u⁻ = (-u)⁺` of `u : WeightedH1 w`. -/
def WeightedH1.negPart {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u : WeightedH1 w) : WeightedH1 w :=
  WeightedH1.posPart hw_cont hw_pos (-u)

/-- The value of `WeightedH1.negPart hw_cont hw_pos u` is `max (-value u x) 0` almost everywhere
against `weightedMeasure w`. -/
theorem WeightedH1.value_negPart_ae {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (u : WeightedH1 w) :
    WeightedH1.value (WeightedH1.negPart hw_cont hw_pos u) =ᵐ[weightedMeasure w]
      fun x ↦ max (-WeightedH1.value u x) 0 := by
  dsimp only [WeightedH1.negPart]
  have hneg : (WeightedH1.value (-u) : E → ℝ) =ᵐ[weightedMeasure w] -WeightedH1.value u := by
    simpa only [← WeightedH1.valueL_apply, map_neg] using Lp.coeFn_neg (WeightedH1.value u)
  filter_upwards [WeightedH1.value_posPart_ae hw_cont hw_pos (-u), hneg] with x hp hn
  rw [hp, hn, Pi.neg_apply]

/-- The weak gradient of `WeightedH1.negPart hw_cont hw_pos u` is
`- {x | value u x < 0}.indicator (gradient u)` almost everywhere against `weightedMeasure w`. -/
theorem WeightedH1.gradient_negPart_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (u : WeightedH1 w) :
    WeightedH1.gradient (WeightedH1.negPart hw_cont hw_pos u) =ᵐ[weightedMeasure w]
      fun x ↦ -({x | WeightedH1.value u x < 0}.indicator (WeightedH1.gradient u) x) := by
  dsimp only [WeightedH1.negPart]
  have hneg_v : (WeightedH1.value (-u) : E → ℝ) =ᵐ[weightedMeasure w] -WeightedH1.value u := by
    simpa only [← WeightedH1.valueL_apply, map_neg] using Lp.coeFn_neg (WeightedH1.value u)
  have hneg_g : (WeightedH1.gradient (-u) : E → E) =ᵐ[weightedMeasure w]
      -WeightedH1.gradient u := by
    simpa only [← WeightedH1.gradientL_apply, map_neg] using Lp.coeFn_neg (WeightedH1.gradient u)
  filter_upwards [WeightedH1.gradient_posPart_ae hw_cont hw_pos (-u), hneg_v, hneg_g]
    with x hp hnv hng
  rw [hp]
  by_cases hx : WeightedH1.value u x < 0
  · have hx' : 0 < WeightedH1.value (-u) x := by rw [hnv, Pi.neg_apply]; linarith
    simp [indicator_of_mem, hx, hx', hng]
  · have hx' : ¬ 0 < WeightedH1.value (-u) x := by rw [hnv, Pi.neg_apply]; linarith
    simp [indicator_of_notMem, hx, hx']

/-- Jordan decomposition `u⁺ - u⁻ = u` in `WeightedH1 w`. -/
theorem WeightedH1.posPart_sub_negPart {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (u : WeightedH1 w) :
    WeightedH1.posPart hw_cont hw_pos u - WeightedH1.negPart hw_cont hw_pos u = u := by
  refine WeightedH1.ext_value hw_cont hw_pos (Lp.ext ?_)
  have hsub : (WeightedH1.value (WeightedH1.posPart hw_cont hw_pos u -
      WeightedH1.negPart hw_cont hw_pos u) : E → ℝ) =ᵐ[weightedMeasure w]
      WeightedH1.value (WeightedH1.posPart hw_cont hw_pos u) -
        WeightedH1.value (WeightedH1.negPart hw_cont hw_pos u) := by
    simpa only [← WeightedH1.valueL_apply, map_sub] using
      Lp.coeFn_sub (WeightedH1.value (WeightedH1.posPart hw_cont hw_pos u))
        (WeightedH1.value (WeightedH1.negPart hw_cont hw_pos u))
  filter_upwards [hsub, WeightedH1.value_posPart_ae hw_cont hw_pos u,
    WeightedH1.value_negPart_ae hw_cont hw_pos u] with x hs hp hn
  rw [hs, Pi.sub_apply, hp, hn]
  rcases le_total (WeightedH1.value u x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]

/-- The shifted positive truncation `(u - k)⁺` in `WeightedH1 w` for an integrable weight `w`. -/
def WeightedH1.posPartSubConst {w : E → ℝ} (hw_cont : Continuous w) (hw_pos : ∀ x, 0 < w x)
    (hw_int : Integrable w volume) (u : WeightedH1 w) (k : ℝ) : WeightedH1 w :=
  WeightedH1.posPart hw_cont hw_pos (u - WeightedH1.const hw_int k)

/-- The value of `WeightedH1.posPartSubConst` is `max (value u x - k) 0` almost everywhere
against `weightedMeasure w`. -/
theorem WeightedH1.value_posPartSubConst_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume) (u : WeightedH1 w) (k : ℝ) :
    WeightedH1.value (WeightedH1.posPartSubConst hw_cont hw_pos hw_int u k) =ᵐ[weightedMeasure w]
      fun x ↦ max (WeightedH1.value u x - k) 0 := by
  dsimp only [WeightedH1.posPartSubConst]
  have hsub : (WeightedH1.value (u - WeightedH1.const hw_int k) : E → ℝ) =ᵐ[weightedMeasure w]
      WeightedH1.value u - WeightedH1.value (WeightedH1.const hw_int k) := by
    simpa only [← WeightedH1.valueL_apply, map_sub] using
      Lp.coeFn_sub (WeightedH1.value u) (WeightedH1.value (WeightedH1.const hw_int k))
  filter_upwards [WeightedH1.value_posPart_ae hw_cont hw_pos (u - WeightedH1.const hw_int k),
    hsub, WeightedH1.value_const_ae hw_int k] with x hp hs hc
  rw [hp, hs, Pi.sub_apply, hc]

/-- The weak gradient of `WeightedH1.posPartSubConst` is
`{x | k < value u x}.indicator (gradient u)` almost everywhere against `weightedMeasure w`. -/
theorem WeightedH1.gradient_posPartSubConst_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (hw_int : Integrable w volume) (u : WeightedH1 w) (k : ℝ) :
    WeightedH1.gradient (WeightedH1.posPartSubConst hw_cont hw_pos hw_int u k)
      =ᵐ[weightedMeasure w]
      {x | k < WeightedH1.value u x}.indicator (WeightedH1.gradient u) := by
  dsimp only [WeightedH1.posPartSubConst]
  have hsub_v : (WeightedH1.value (u - WeightedH1.const hw_int k) : E → ℝ) =ᵐ[weightedMeasure w]
      WeightedH1.value u - WeightedH1.value (WeightedH1.const hw_int k) := by
    simpa only [← WeightedH1.valueL_apply, map_sub] using
      Lp.coeFn_sub (WeightedH1.value u) (WeightedH1.value (WeightedH1.const hw_int k))
  have hsub_g : WeightedH1.gradient (u - WeightedH1.const hw_int k) = WeightedH1.gradient u := by
    rw [← WeightedH1.gradientL_apply, map_sub, WeightedH1.gradientL_apply,
      WeightedH1.gradientL_apply, WeightedH1.gradient_const, sub_zero]
  filter_upwards [WeightedH1.gradient_posPart_ae hw_cont hw_pos (u - WeightedH1.const hw_int k),
    hsub_v, WeightedH1.value_const_ae hw_int k] with x hp hsv hc
  rw [hp, hsub_g]
  have hiff : (0 < WeightedH1.value (u - WeightedH1.const hw_int k) x) ↔
      (k < WeightedH1.value u x) := by rw [hsv, Pi.sub_apply, hc, sub_pos]
  by_cases hx : k < WeightedH1.value u x
  · simp [indicator_of_mem, hx, hiff.2 hx]
  · simp [indicator_of_notMem, hx, mt hiff.1 hx]

/-! ### Linear isometry invariance -/

/-- A linear isometry `Q : E ≃ₗᵢ[ℝ] E` preserving `w` preserves `weightedMeasure w`. -/
theorem measurePreserving_weightedMeasure_of_linearIsometryEquiv {w : E → ℝ}
    (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) :
    MeasurePreserving Q (weightedMeasure w) (weightedMeasure w) := by
  refine ⟨Q.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply Q.continuous.measurable hs, weightedMeasure_def,
    withDensity_apply _ (hs.preimage Q.continuous.measurable), withDensity_apply _ hs]
  calc ∫⁻ x in Q ⁻¹' s, ENNReal.ofReal (w x) ∂volume
      = ∫⁻ x in Q ⁻¹' s, ENNReal.ofReal (w (Q x)) ∂volume :=
        setLIntegral_congr_fun (hs.preimage Q.continuous.measurable) fun x _ ↦ by rw [hwQ x]
    _ = ∫⁻ y in s, ENNReal.ofReal (w y) ∂volume :=
        Q.measurePreserving.setLIntegral_comp_preimage_emb
          Q.toHomeomorph.measurableEmbedding (fun y ↦ ENNReal.ofReal (w y)) s

private def compLinearIsometryEquivFun {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x)
    (u : WeightedH1 w) : WeightedH1 w :=
  have hQ_w := measurePreserving_weightedMeasure_of_linearIsometryEquiv Q hwQ
  have hf : MemLp (fun x ↦ WeightedH1.value u (Q x)) 2 (weightedMeasure w) :=
    (Lp.memLp (WeightedH1.value u)).comp_measurePreserving hQ_w
  have hg : MemLp (fun x ↦ Q.symm (WeightedH1.gradient u (Q x))) 2 (weightedMeasure w) :=
    ((Lp.memLp (WeightedH1.gradient u)).comp_measurePreserving hQ_w).of_le
      (Q.symm.continuous.comp_aestronglyMeasurable
        ((Lp.memLp (WeightedH1.gradient u)).comp_measurePreserving hQ_w).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
  WeightedH1.ofHasWeakFDerivOn hf hg <| by
    have hcomp := (WeightedH1.hasWeakFDerivOn hw_cont hw_pos u).comp_continuousLinearEquiv
      (U := (⊤ : Opens E)) Q.toContinuousLinearEquiv Q.measurePreserving
      (mapsTo_univ (Q : E → E) Set.univ)
    refine hcomp.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    ext v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      innerSL_apply_apply]
    rw [← Q.inner_map_map (Q.symm _) v, Q.apply_symm_apply]
    rfl

private theorem value_compLinearIsometryEquivFun_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) (u : WeightedH1 w) :
    WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u)
      =ᵐ[weightedMeasure w] fun x ↦ WeightedH1.value u (Q x) := by
  dsimp only [compLinearIsometryEquivFun]; exact WeightedH1.value_ofHasWeakFDerivOn_ae _ _ _

private theorem gradient_compLinearIsometryEquivFun_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) (u : WeightedH1 w) :
    WeightedH1.gradient (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u)
      =ᵐ[weightedMeasure w] fun x ↦ Q.symm (WeightedH1.gradient u (Q x)) := by
  dsimp only [compLinearIsometryEquivFun]; exact WeightedH1.gradient_ofHasWeakFDerivOn_ae _ _ _

private theorem norm_compLinearIsometryEquivFun {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) (u : WeightedH1 w) :
    ‖compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u‖ = ‖u‖ := by
  set v := compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [WeightedH1.norm_sq_eq_integral hw_cont hw_pos,
      WeightedH1.norm_sq_eq_integral hw_cont hw_pos]
    have hv : (WeightedH1.value v : E → ℝ) =ᵐ[volume] fun x ↦ WeightedH1.value u (Q x) :=
      (ae_weightedMeasure_iff hw_cont hw_pos).1
        (value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u)
    have hg : (WeightedH1.gradient v : E → E) =ᵐ[volume]
        fun x ↦ Q.symm (WeightedH1.gradient u (Q x)) :=
      (ae_weightedMeasure_iff hw_cont hw_pos).1
        (gradient_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u)
    have h1 : ∫ x, w x * (WeightedH1.value v x) ^ 2 = ∫ y, w y * (WeightedH1.value u y) ^ 2 :=
      (integral_congr_ae (hv.mono fun x hx ↦ by
          show w x * (WeightedH1.value v x) ^ 2 = w (Q x) * (WeightedH1.value u (Q x)) ^ 2
          rw [hx, hwQ x])).trans
        (Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding
          (fun y ↦ w y * (WeightedH1.value u y) ^ 2))
    have h2 : ∫ x, w x * ‖WeightedH1.gradient v x‖ ^ 2 =
        ∫ y, w y * ‖WeightedH1.gradient u y‖ ^ 2 :=
      (integral_congr_ae (hg.mono fun x hx ↦ by
          show w x * ‖WeightedH1.gradient v x‖ ^ 2 = w (Q x) * ‖WeightedH1.gradient u (Q x)‖ ^ 2
          rw [hx, Q.symm.norm_map, hwQ x])).trans
        (Q.measurePreserving.integral_comp Q.toHomeomorph.measurableEmbedding
          (fun y ↦ w y * ‖WeightedH1.gradient u y‖ ^ 2))
    rw [h1, h2]
  nlinarith [norm_nonneg v, norm_nonneg u]

/-- Linear isometric invariance of `WeightedH1 w` under a linear isometry `Q : E ≃ₗᵢ[ℝ] E`
preserving `w`. -/
def WeightedH1.compLinearIsometryEquiv {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) :
    WeightedH1 w ≃ₗᵢ[ℝ] WeightedH1 w :=
  have hwQ_symm : ∀ x, w (Q.symm x) = w x := fun x ↦ by
    have h := hwQ (Q.symm x); rw [Q.apply_symm_apply] at h; exact h.symm
  have hQ_w := measurePreserving_weightedMeasure_of_linearIsometryEquiv Q hwQ
  have hQs_w := measurePreserving_weightedMeasure_of_linearIsometryEquiv Q.symm hwQ_symm
  { toFun := compLinearIsometryEquivFun hw_cont hw_pos Q hwQ
    invFun := compLinearIsometryEquivFun hw_cont hw_pos Q.symm hwQ_symm
    map_add' u v := by
      refine WeightedH1.ext_value hw_cont hw_pos (Lp.ext ?_)
      have hadd : (WeightedH1.value (u + v) : E → ℝ) =ᵐ[weightedMeasure w]
          WeightedH1.value u + WeightedH1.value v := by
        simpa only [← WeightedH1.valueL_apply, map_add] using
          Lp.coeFn_add (WeightedH1.value u) (WeightedH1.value v)
      have hadd' : (WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u +
          compLinearIsometryEquivFun hw_cont hw_pos Q hwQ v) : E → ℝ) =ᵐ[weightedMeasure w]
          WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u) +
            WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ v) := by
        simpa only [← WeightedH1.valueL_apply, map_add] using
          Lp.coeFn_add (WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u))
            (WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ v))
      filter_upwards [value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ (u + v),
        value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u,
        value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ v,
        hQ_w.quasiMeasurePreserving.ae hadd, hadd'] with x huv hu hv ha ha'
      rw [huv, ha', Pi.add_apply, hu, hv, ha, Pi.add_apply]
    map_smul' c u := by
      refine WeightedH1.ext_value hw_cont hw_pos (Lp.ext ?_)
      have hsmul : (WeightedH1.value (c • u) : E → ℝ) =ᵐ[weightedMeasure w]
          c • WeightedH1.value u := by
        simpa only [← WeightedH1.valueL_apply, map_smul] using
          Lp.coeFn_smul c (WeightedH1.value u)
      have hsmul' : (WeightedH1.value (c • compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u) :
          E → ℝ) =ᵐ[weightedMeasure w]
          c • WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u) := by
        simpa only [← WeightedH1.valueL_apply, map_smul] using
          Lp.coeFn_smul c (WeightedH1.value (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u))
      filter_upwards [value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ (c • u),
        value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u,
        hQ_w.quasiMeasurePreserving.ae hsmul, hsmul'] with x hcu hu hs hs'
      rw [RingHom.id_apply, hcu, hs', Pi.smul_apply, hu, hs, Pi.smul_apply]
    left_inv u := by
      refine WeightedH1.ext_value hw_cont hw_pos (Lp.ext ?_)
      filter_upwards [value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q.symm hwQ_symm
          (compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u),
        hQs_w.quasiMeasurePreserving.ae
          (value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u)] with x h1 h2
      rw [h1, h2, Q.apply_symm_apply]
    right_inv u := by
      refine WeightedH1.ext_value hw_cont hw_pos (Lp.ext ?_)
      filter_upwards [value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ
          (compLinearIsometryEquivFun hw_cont hw_pos Q.symm hwQ_symm u),
        hQ_w.quasiMeasurePreserving.ae
          (value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q.symm hwQ_symm u)] with x h1 h2
      rw [h1, h2, Q.symm_apply_apply]
    norm_map' u := norm_compLinearIsometryEquivFun hw_cont hw_pos Q hwQ u }

/-- The value of `WeightedH1.compLinearIsometryEquiv hw_cont hw_pos Q hwQ u` is `value u ∘ Q`
almost everywhere against `weightedMeasure w`. -/
theorem WeightedH1.value_compLinearIsometryEquiv_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) (u : WeightedH1 w) :
    WeightedH1.value (WeightedH1.compLinearIsometryEquiv hw_cont hw_pos Q hwQ u)
      =ᵐ[weightedMeasure w] fun x ↦ WeightedH1.value u (Q x) :=
  value_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u

/-- The weak gradient of `WeightedH1.compLinearIsometryEquiv hw_cont hw_pos Q hwQ u` is
`x ↦ Q.symm (gradient u (Q x))` almost everywhere against `weightedMeasure w`. -/
theorem WeightedH1.gradient_compLinearIsometryEquiv_ae {w : E → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ x, 0 < w x) (Q : E ≃ₗᵢ[ℝ] E) (hwQ : ∀ x, w (Q x) = w x) (u : WeightedH1 w) :
    WeightedH1.gradient (WeightedH1.compLinearIsometryEquiv hw_cont hw_pos Q hwQ u)
      =ᵐ[weightedMeasure w] fun x ↦ Q.symm (WeightedH1.gradient u (Q x)) :=
  gradient_compLinearIsometryEquivFun_ae hw_cont hw_pos Q hwQ u

end WeightedH1Core

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private def fin1LinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]; rfl

/-- The Gaussian weight `x ↦ exp (-‖x‖²)` on `EuclideanSpace ℝ (Fin 1)` is Lebesgue integrable. -/
theorem integrable_gaussianWeight_fin1 :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖x‖ ^ 2)) volume := by
  have hcomp := fin1LinearIsometryEquiv.measurePreserving.integrable_comp_of_integrable
    (integrable_exp_neg_mul_sq one_pos)
  refine hcomp.congr (Eventually.of_forall fun x ↦ ?_)
  simp only [Function.comp_apply, neg_mul, one_mul]
  have hnorm : ‖x‖ = |fin1LinearIsometryEquiv x| := by
    rw [← Real.norm_eq_abs, fin1LinearIsometryEquiv.norm_map]
  rw [hnorm, sq_abs]

/-- Positive witness: `WeightedH1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖x‖²))` contains a
nonzero element. -/
theorem exists_ne_zero_weightedH1_gaussianWeight :
    ∃ u : WeightedH1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖x‖ ^ 2)), u ≠ 0 := by
  set w : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
  have hw_cont : Continuous w := by fun_prop
  have hw_pos : ∀ x, 0 < w x := fun x ↦ Real.exp_pos _
  refine ⟨WeightedH1.const integrable_gaussianWeight_fin1 1, fun hzero ↦ ?_⟩
  have hv0 : WeightedH1.value (WeightedH1.const integrable_gaussianWeight_fin1 1) = 0 := by
    rw [hzero, ← WeightedH1.valueL_apply, map_zero]
  have hae : (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) =ᵐ[weightedMeasure w] 0 :=
    (WeightedH1.value_const_ae integrable_gaussianWeight_fin1 1).symm.trans
      (hv0 ▸ Lp.coeFn_zero ℝ 2 (weightedMeasure w))
  have h10 : ∀ᵐ _ : EuclideanSpace ℝ (Fin 1) ∂volume, False :=
    ((ae_weightedMeasure_iff hw_cont hw_pos).1 hae).mono fun _ hx ↦ one_ne_zero hx
  have huniv : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
    rw [ae_iff] at h10; simp at h10
  have hinf : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = (∞ : ℝ≥0∞) := by
    have hpre : fin1LinearIsometryEquiv ⁻¹' (Set.univ : Set ℝ) = Set.univ := rfl
    rw [← hpre, fin1LinearIsometryEquiv.measurePreserving.measure_preimage
      MeasurableSet.univ.nullMeasurableSet]
    exact Real.volume_univ
  exact ENNReal.zero_ne_top (huniv.symm.trans hinf)

/-- Negative witness: the constant function `1` on `EuclideanSpace ℝ (Fin 1)` does not belong to
`L²(E, 1 dx)`. -/
theorem not_memLp_const_one_weightedMeasure_one :
    ¬ MemLp (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) 2
        (weightedMeasure (fun _ ↦ (1 : ℝ))) := by
  intro hmem
  have hw1 : weightedMeasure (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) = volume := by
    rw [weightedMeasure_def]; simp only [ENNReal.ofReal_one]; exact withDensity_one
  rw [hw1] at hmem
  have hint : Integrable (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ)) volume := by
    simpa only [norm_one, one_pow] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (integrable_const_iff (c := (1 : ℝ))).1 hint |>.resolve_left one_ne_zero
  have hinf : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) = (∞ : ℝ≥0∞) := by
    have hpre : fin1LinearIsometryEquiv ⁻¹' (Set.univ : Set ℝ) = Set.univ := rfl
    rw [← hpre, fin1LinearIsometryEquiv.measurePreserving.measure_preimage
      MeasurableSet.univ.nullMeasurableSet]
    exact Real.volume_univ
  exact hfin.measure_univ_lt_top.ne hinf

end Witnesses

end Sobolev
