module

public import PaperLib.Analysis.Sobolev.WeightedManifoldH1
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

/-!
# Euclidean Weighted Sobolev Spaces and the Benci--Fortunato Compactness Theorem

For a finite-dimensional real inner product space `F` equipped with its canonical flat Riemannian
metric and an admissible potential `V : F → ℝ` (`RiemannianSobolev.IsAdmissiblePotential`), we
prove under standard Lean axioms the identification of Riemannian and Lebesgue volume, the
continuous embedding `H¹_V(F) →L[ℝ] W^{1,2}(F)`, the critical Sobolev embedding on `ℝ^d` (`d ≥ 3`),
local Rellich--Kondrachov compactness on balls, and the Benci--Fortunato compactness theorem.

## Main results

- `PaperLib.RiemannianSobolev.riemannianVolume_euclidean_eq_volume`: `riemannianVolume 𝓘(ℝ, F) F`
  coincides with Lebesgue/Haar `volume`.
- `PaperLib.RiemannianSobolev.weightedSobolevH1ToW1pTop`,
  `PaperLib.RiemannianSobolev.weightedSobolevH1ToW1pTop_ofSmoothCompact_value_ae`,
  `PaperLib.RiemannianSobolev.weightedSobolevH1ToW1pTop_ofSmoothCompact_gradient_ae`,
  `PaperLib.RiemannianSobolev.weightedSobolevH1ToW1pTop_unique`,
  `PaperLib.RiemannianSobolev.norm_weightedSobolevH1ToW1pTop_le`,
  `PaperLib.RiemannianSobolev.value_weightedSobolevH1ToW1pTop_ae`: unique continuous linear
  embedding `WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] W1p volume ⊤ 2` with norm `≤ √(max 1 v₀⁻¹)`.
- `PaperLib.RiemannianSobolev.euclidean_weightedSobolevH1_embedCritical`: critical `L^{2*}`
  embedding on `EuclideanSpace ℝ (Fin d)` for `3 ≤ d`.
- `PaperLib.RiemannianSobolev.isCompactOperator_indicator_ball_toL2_euclidean`: local compactness on
  open balls `Metric.ball (0 : F) R`.
- `PaperLib.RiemannianSobolev.euclidean_benciFortunato_exterior_tail` and
  `PaperLib.RiemannianSobolev.isCompactOperator_toL2_benciFortunato`: exterior `L²` tail bound and
  compactness of `toL2` under `∫_{B(x,1)} V⁻¹ → 0`.

## References

* V. Benci and D. Fortunato, *Discreteness conditions of the spectrum of Schrödinger operators*,
  J. Math. Anal. Appl. **64** (1978), 695–700 (zbMATH 0360.35018).
-/

public section

open Bundle Filter Function MeasureTheory Metric Module RiemannianSobolev Set TauCeti
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Manifold NNReal Topology

noncomputable section

namespace PaperLib.RiemannianSobolev

section VolumeAndEmbedding

private theorem secondCountable_of_finiteDimensional {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] : SecondCountableTopology F := by
  have := FiniteDimensional.proper ℝ F
  infer_instance

private theorem lindelof_of_finiteDimensional {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] : LindelofSpace F := by
  have := secondCountable_of_finiteDimensional (F := F)
  infer_instance

private theorem measurable_id_borel {F : Type*} [TopologicalSpace F]
    (m₁ m₂ : MeasurableSpace F) (b₁ : @BorelSpace F _ m₁) (b₂ : @BorelSpace F _ m₂) :
    @Measurable F F m₁ m₂ id := by
  intro s hs
  rw [b₁.measurable_eq]
  rw [b₂.measurable_eq] at hs
  exact hs

private theorem inner_symmL_trivializationAt_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (α y v w : F) :
    inner ℝ ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) α).symmL ℝ y v)
      ((trivializationAt F (TangentSpace 𝓘(ℝ, F)) α).symmL ℝ y w) = inner ℝ v w := by
  have hy : y ∈ (chartAt F α).source := by simp
  rw [TangentBundle.symmL_trivializationAt hy, extChartAt_model_space_eq_id,
    modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  change inner ℝ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) id y v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) id y w) =
    inner ℝ v w
  rw [inner_tangentSpace_vectorSpace, mfderiv_id]
  rfl

/-- On a finite-dimensional real inner product space `F` equipped with its canonical Riemannian
metric, the Riemannian volume measure `riemannianVolume 𝓘(ℝ, F) F` equals `(volume : Measure F)`. -/
theorem riemannianVolume_euclidean_eq_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)] :
    riemannianVolume 𝓘(ℝ, F) F = (volume : Measure F) := by
  have := lindelof_of_finiteDimensional (F := F)
  symm
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  have hsrc : (chartAt F α).source = Set.univ := by simp
  rw [hsrc, Measure.restrict_univ]
  have hL : ∀ v w : F,
      ⟪(ContinuousLinearEquiv.refl ℝ F) v, (ContinuousLinearEquiv.refl ℝ F) w⟫_ℝ =
        ⟪(trivializationAt F (TangentSpace 𝓘(ℝ, F)) α).symmL ℝ α v,
          (trivializationAt F (TangentSpace 𝓘(ℝ, F)) α).symmL ℝ α w⟫_ℝ := fun v w ↦ by
    simpa using (inner_symmL_trivializationAt_model_space α α v w).symm
  have hhaar := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓘(ℝ, F)) (M := F) α (ContinuousLinearEquiv.refl ℝ F) hL
  have hdens_eq (y : F) :
      chartVolumeDensity (I := 𝓘(ℝ, F)) α y = chartVolumeDensity (I := 𝓘(ℝ, F)) α α := by
    rw [TauCeti.chartVolumeDensity_def, TauCeti.chartVolumeDensity_def]
    congr 2
    ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL]
    rw [inner_symmL_trivializationAt_model_space, inner_symmL_trivializationAt_model_space]
  have hpos : 0 < chartVolumeDensity (I := 𝓘(ℝ, F)) α α :=
    TauCeti.chartVolumeDensity_pos (I := 𝓘(ℝ, F)) α (by simp)
  ext s hs
  rw [TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ, F)) α hs]
  have himg : extChartAt 𝓘(ℝ, F) α '' (s ∩ (extChartAt 𝓘(ℝ, F) α).source) = s := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, Set.inter_univ,
      PartialEquiv.refl_coe, Set.image_id]
  rw [himg]
  simp_rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, hdens_eq]
  rw [setLIntegral_const]
  have hmeas_refl : @Measurable F F (TauCeti.extChartAtMeasurableSpaceE (E := F)) _
      (ContinuousLinearEquiv.refl ℝ F) :=
    measurable_id_borel (TauCeti.extChartAtMeasurableSpaceE (E := F)) _
      TauCeti.extChartAtBorelSpaceE inferInstance
  have hmap := congrArg (fun ν : Measure F ↦ ν s) hhaar
  rw [Measure.map_apply hmeas_refl hs] at hmap
  rw [show (ContinuousLinearEquiv.refl ℝ F) ⁻¹' s = s from rfl] at hmap
  rw [hmap, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hmul : ((chartVolumeDensity (I := 𝓘(ℝ, F)) α α)⁻¹.toNNReal : ℝ≥0∞) *
      ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α α) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (inv_nonneg.2 hpos.le),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  calc volume s = volume s * (((chartVolumeDensity (I := 𝓘(ℝ, F)) α α)⁻¹.toNNReal : ℝ≥0∞) *
        ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α α)) := by rw [hmul, mul_one]
    _ = ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, F)) α α) *
        (((chartVolumeDensity (I := 𝓘(ℝ, F)) α α)⁻¹.toNNReal : ℝ≥0∞) * volume s) := by ring

private def smoothCompactToTestFunctionTop {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : SmoothCompactFun 𝓘(ℝ, F) F →ₗ[ℝ] 𝓓((⊤ : Opens F), ℝ) where
  toFun u := ⟨(u : F → ℝ), (contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).1 u.contMDiff,
    u.hasCompactSupport, Set.subset_univ _⟩
  map_add' u v := by ext x; simp
  map_smul' c u := by ext x; simp

private theorem integrable_potential_mul_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [hV : IsAdmissiblePotential 𝓘(ℝ, F) F V]
    (u : SmoothCompactFun 𝓘(ℝ, F) F) :
    Integrable (fun x ↦ V x * (u x) ^ 2) (volume : Measure F) := by
  have hvol : riemannianVolume 𝓘(ℝ, F) F = (volume : Measure F) :=
    riemannianVolume_euclidean_eq_volume
  have hcomp : HasCompactSupport (fun x ↦ (u x) ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) u.hasCompactSupport (by norm_num)
  obtain ⟨C, hC⟩ := hcomp.isCompact.exists_bound_of_continuousOn
    (u.continuous.pow 2).continuousOn
  have hint_on : IntegrableOn (fun x ↦ V x * (u x) ^ 2) (tsupport (fun x ↦ (u x) ^ 2))
      (volume : Measure F) :=
    Integrable.mono'
      (((hvol ▸ hV.locallyIntegrable).integrableOn_isCompact hcomp.isCompact).norm.const_mul C)
      ((hvol ▸ IsAdmissiblePotential.aestronglyMeasurable).mul
        (u.continuous.pow 2).aestronglyMeasurable).restrict
      ((ae_restrict_mem (isClosed_tsupport _).measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hC x hx) (abs_nonneg _))
  rw [← integrableOn_univ, ← Set.union_compl_self (tsupport (fun x ↦ (u x) ^ 2))]
  exact hint_on.union ((integrableOn_zero (μ := (volume : Measure F))).congr_fun
    (fun _ hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx])
    (isClosed_tsupport _).isOpen_compl.measurableSet)

private def preWeightedSobolevToW1pTopLinear {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (V : F → ℝ) :
    PreWeightedSobolevH1 𝓘(ℝ, F) F V →ₗ[ℝ] W1p (volume : Measure F) (⊤ : Opens F) 2 :=
  ((TauCeti.W1p.ofTestFunctionₗ (volume : Measure F) (⊤ : Opens F) 2).comp
    smoothCompactToTestFunctionTop).comp PreWeightedSobolevH1.ofPre.toLinearMap

private theorem preWeightedSobolevToW1pTopLinear_toPre {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (V : F → ℝ) (u : SmoothCompactFun 𝓘(ℝ, F) F) :
    preWeightedSobolevToW1pTopLinear V (PreWeightedSobolevH1.toPre u) =
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure F) (⊤ : Opens F) 2
        (smoothCompactToTestFunctionTop u) := by
  simp only [preWeightedSobolevToW1pTopLinear, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, PreWeightedSobolevH1.ofPre_toPre]

private theorem norm_preWeightedSobolevToW1pTop_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V]
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hlb : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, F) F, v₀ ≤ V x)
    (u : PreWeightedSobolevH1 𝓘(ℝ, F) F V) :
    ‖preWeightedSobolevToW1pTopLinear V u‖ ≤ Real.sqrt (max 1 v₀⁻¹) * ‖u‖ := by
  obtain ⟨u, rfl⟩ := PreWeightedSobolevH1.toPre.surjective u
  have hvol : riemannianVolume 𝓘(ℝ, F) F = (volume : Measure F) :=
    riemannianVolume_euclidean_eq_volume
  have hlb_vol : ∀ᵐ x ∂(volume : Measure F), v₀ ≤ V x := hvol ▸ hlb
  have hnorm_ψ : ‖TauCeti.W1p.ofTestFunctionₗ (volume : Measure F) (⊤ : Opens F) 2
        (smoothCompactToTestFunctionTop u)‖ ^ 2 =
      ∫ x, ‖mgradient 𝓘(ℝ, F) (u : F → ℝ) x‖ ^ 2 ∂(volume : Measure F) +
        ∫ x, (u x) ^ 2 ∂(volume : Measure F) := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
      TauCeti.W1p.norm_value_ofTestFunctionₗ_top_sq,
      TauCeti.W1p.norm_gradient_ofTestFunctionₗ_top_sq, add_comm]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← TauCeti.norm_gradient_eq_norm_fderiv,
      ← TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl]; rfl
  have hcomp : HasCompactSupport (fun x ↦ (u x) ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) u.hasCompactSupport (by norm_num)
  have hint_u2 : Integrable (fun x ↦ (u x) ^ 2) (volume : Measure F) :=
    (u.continuous.pow 2).integrable_of_hasCompactSupport hcomp
  have hle_u2 : ∫ x, (u x) ^ 2 ∂(volume : Measure F) ≤
      v₀⁻¹ * ∫ x, V x * (u x) ^ 2 ∂(volume : Measure F) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hint_u2 ((integrable_potential_mul_sq V u).const_mul v₀⁻¹)
      (hlb_vol.mono fun x hx ↦ ?_)
    calc (u x) ^ 2 = 1 * (u x) ^ 2 := (one_mul _).symm
      _ ≤ (V x / v₀) * (u x) ^ 2 :=
        mul_le_mul_of_nonneg_right ((one_le_div hv₀).2 hx) (sq_nonneg _)
      _ = v₀⁻¹ * (V x * (u x) ^ 2) := by ring
  have hnorm_pre : ‖PreWeightedSobolevH1.toPre (V := V) u‖ ^ 2 =
      ∫ x, ‖mgradient 𝓘(ℝ, F) (u : F → ℝ) x‖ ^ 2 ∂(volume : Measure F) +
        ∫ x, V x * (u x) ^ 2 ∂(volume : Measure F) := by
    rw [← real_inner_self_eq_norm_sq, PreWeightedSobolevH1.inner_toPre, hvol]
    simp only [real_inner_self_eq_norm_sq, sq]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _)),
    preWeightedSobolevToW1pTopLinear_toPre, hnorm_ψ, hnorm_pre]
  have h1 := le_mul_of_one_le_left
    (integral_nonneg (μ := (volume : Measure F)) fun x ↦
      sq_nonneg ‖mgradient 𝓘(ℝ, F) (u : F → ℝ) x‖)
    (le_max_left 1 v₀⁻¹)
  have h2 := hle_u2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 v₀⁻¹)
    (integral_nonneg_of_ae (hlb_vol.mono fun _ hx ↦ mul_nonneg (hv₀.le.trans hx) (sq_nonneg _))))
  linarith

private def preWeightedSobolevToW1pTop {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [hV : IsAdmissiblePotential 𝓘(ℝ, F) F V] :
    PreWeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] W1p (volume : Measure F) (⊤ : Opens F) 2 :=
  let v₀ := hV.exists_lower_bound.choose
  LinearMap.mkContinuous (preWeightedSobolevToW1pTopLinear V) (Real.sqrt (max 1 v₀⁻¹))
    (norm_preWeightedSobolevToW1pTop_le V hV.exists_lower_bound.choose_spec.1
      hV.exists_lower_bound.choose_spec.2)

/-- Continuous linear embedding `WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] W1p (volume : Measure F) ⊤ 2`
extending the inclusion of smooth compactly supported functions. -/
def weightedSobolevH1ToW1pTop {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V] :
    WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] W1p (volume : Measure F) (⊤ : Opens F) 2 :=
  (preWeightedSobolevToW1pTop V).fromCompletion

private theorem weightedSobolevH1ToW1pTop_ofSmoothCompact_eq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V] (u : SmoothCompactFun 𝓘(ℝ, F) F) :
    weightedSobolevH1ToW1pTop V (ofSmoothCompact u) =
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure F) (⊤ : Opens F) 2
        (smoothCompactToTestFunctionTop u) := by
  rw [weightedSobolevH1ToW1pTop, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]
  exact preWeightedSobolevToW1pTopLinear_toPre V u

/-- On a smooth compactly supported function `u`, the `W^{1,2}` value of
`weightedSobolevH1ToW1pTop V (ofSmoothCompact u)` agrees almost everywhere with `u`. -/
theorem weightedSobolevH1ToW1pTop_ofSmoothCompact_value_ae {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V] (u : SmoothCompactFun 𝓘(ℝ, F) F) :
    TauCeti.W1p.value (weightedSobolevH1ToW1pTop V (ofSmoothCompact u))
      =ᵐ[(volume : Measure F).restrict (⊤ : Opens F)] (u : F → ℝ) := by
  rw [weightedSobolevH1ToW1pTop_ofSmoothCompact_eq]
  exact (TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := (volume : Measure F))
    (Omega := (⊤ : Opens F)) (p := 2) (smoothCompactToTestFunctionTop u)).trans
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- On a smooth compactly supported function `u`, the `W^{1,2}` gradient of
`weightedSobolevH1ToW1pTop V (ofSmoothCompact u)` agrees almost everywhere with `gradient u`. -/
theorem weightedSobolevH1ToW1pTop_ofSmoothCompact_gradient_ae {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V] (u : SmoothCompactFun 𝓘(ℝ, F) F) :
    TauCeti.W1p.gradient (weightedSobolevH1ToW1pTop V (ofSmoothCompact u))
      =ᵐ[(volume : Measure F).restrict (⊤ : Opens F)] gradient (u : F → ℝ) := by
  rw [weightedSobolevH1ToW1pTop_ofSmoothCompact_eq]
  exact ((TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure F)) (p := 2)
    (smoothCompactToTestFunctionTop u)).filter_mono
    (le_of_eq (congrArg ae (by rw [Opens.coe_top, Measure.restrict_univ])))).trans
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Uniqueness of the continuous extension `weightedSobolevH1ToW1pTop V`: any continuous linear
operator `H¹_V(F) →L[ℝ] W^{1,2}(F)` whose `W^{1,2}` value agrees almost everywhere with `u` on
every `u ∈ C_c^∞(F)` coincides with `weightedSobolevH1ToW1pTop V`. -/
theorem weightedSobolevH1ToW1pTop_unique {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V]
    {T : WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] W1p (volume : Measure F) (⊤ : Opens F) 2}
    (hT : ∀ u : SmoothCompactFun 𝓘(ℝ, F) F,
      TauCeti.W1p.value (T (ofSmoothCompact u))
        =ᵐ[(volume : Measure F).restrict (⊤ : Opens F)] (u : F → ℝ)) :
    T = weightedSobolevH1ToW1pTop V := by
  refine ContinuousLinearMap.ext fun w ↦
    induction_on w (isClosed_eq T.continuous (weightedSobolevH1ToW1pTop V).continuous) fun u ↦ ?_
  exact TauCeti.W1p.ext_value (Lp.ext ((hT u).trans
    (weightedSobolevH1ToW1pTop_ofSmoothCompact_value_ae V u).symm))

/-- Operator norm bound for `weightedSobolevH1ToW1pTop V`: if `v₀ ≤ V` almost everywhere for
some `v₀ > 0`, then `‖weightedSobolevH1ToW1pTop V‖ ≤ Real.sqrt (max 1 v₀⁻¹)`. -/
theorem norm_weightedSobolevH1ToW1pTop_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V]
    {v₀ : ℝ} (hv₀ : 0 < v₀) (hlb : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, F) F, v₀ ≤ V x) :
    ‖weightedSobolevH1ToW1pTop V‖ ≤ Real.sqrt (max 1 v₀⁻¹) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun w ↦
    induction_on w (isClosed_le (weightedSobolevH1ToW1pTop V).continuous.norm
      (continuous_const.mul continuous_norm)) fun u ↦ ?_
  rw [weightedSobolevH1ToW1pTop, ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
  exact norm_preWeightedSobolevToW1pTop_le V hv₀ hlb (PreWeightedSobolevH1.toPre u)

/-- The `W^{1,2}` value of `weightedSobolevH1ToW1pTop V w` agrees `volume`-almost everywhere with
`toL2 w`. -/
theorem value_weightedSobolevH1ToW1pTop_ae {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V] (w : WeightedSobolevH1 𝓘(ℝ, F) F V) :
    TauCeti.W1p.value (weightedSobolevH1ToW1pTop V w) =ᵐ[(volume : Measure F)] toL2 w := by
  have htop_vol : (volume : Measure F).restrict (⊤ : Opens F) = (volume : Measure F) := by
    rw [Opens.coe_top, Measure.restrict_univ]
  let T₁ : WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] Lp ℝ 2 (volume : Measure F) :=
    (TauCeti.castLpₗᵢ htop_vol).toLinearIsometry.toContinuousLinearMap.comp
      (TauCeti.W1p.valueL.comp (weightedSobolevH1ToW1pTop V))
  let T₂ : WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] Lp ℝ 2 (volume : Measure F) :=
    (TauCeti.castLpₗᵢ
      riemannianVolume_euclidean_eq_volume).toLinearIsometry.toContinuousLinearMap.comp toL2
  have hcast1 (w' : WeightedSobolevH1 𝓘(ℝ, F) F V) (x : F) :
      (T₁ w' : F → ℝ) x = TauCeti.W1p.value (weightedSobolevH1ToW1pTop V w') x := by
    simp only [T₁, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, TauCeti.W1p.valueL_apply]
    exact TauCeti.coeFn_castLpₗᵢ htop_vol _ x
  have hcast2 (w' : WeightedSobolevH1 𝓘(ℝ, F) F V) (x : F) :
      (T₂ w' : F → ℝ) x = toL2 (V := V) w' x :=
    TauCeti.coeFn_castLpₗᵢ riemannianVolume_euclidean_eq_volume (toL2 (V := V) w') x
  have heq : T₁ w = T₂ w := by
    refine induction_on w (isClosed_eq T₁.continuous T₂.continuous) fun u ↦ Lp.ext ?_
    have h1 : (T₁ (ofSmoothCompact u) : F → ℝ) =ᵐ[(volume : Measure F)] (u : F → ℝ) :=
      EventuallyEq.trans (Filter.Eventually.of_forall (hcast1 _)) (by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          weightedSobolevH1ToW1pTop_ofSmoothCompact_value_ae V u)
    have h2 : (T₂ (ofSmoothCompact u) : F → ℝ) =ᵐ[(volume : Measure F)] (u : F → ℝ) :=
      EventuallyEq.trans (Filter.Eventually.of_forall (hcast2 _)) (by
        have hu0 := toL2_ofSmoothCompact_ae (V := V) u
        rwa [Filter.EventuallyEq, congrArg ae riemannianVolume_euclidean_eq_volume] at hu0)
    exact h1.trans h2.symm
  have heq_ae : (T₁ w : F → ℝ) =ᵐ[(volume : Measure F)] (T₂ w : F → ℝ) := by rw [heq]
  exact (EventuallyEq.trans (Filter.Eventually.of_forall fun x ↦ (hcast1 w x).symm) heq_ae).trans
    (Filter.Eventually.of_forall (hcast2 w))

/-- Continuous critical Sobolev embedding `H¹_V(ℝ^d) →L[ℝ] L^{2*}(ℝ^d)` for `d ≥ 3`. -/
theorem euclidean_weightedSobolevH1_embedCritical {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V] :
    let _ : Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp d)) :=
      fact_one_le_ofReal_of_two_le (two_lt_sobolevCriticalExp (by omega)).le
    ∃ T : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V →L[ℝ]
        Lp ℝ (ENNReal.ofReal (sobolevCriticalExp d))
          (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))),
      ∀ w, (T w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))] (toL2 w : EuclideanSpace ℝ (Fin d) → ℝ) := by
  let _ : Fact (1 ≤ ENNReal.ofReal (sobolevCriticalExp d)) :=
    fact_one_le_ofReal_of_two_le (two_lt_sobolevCriticalExp (by omega)).le
  let E_d := EuclideanSpace ℝ (Fin d)
  let pstar : ℝ≥0∞ := ENNReal.ofReal (sobolevCriticalExp d)
  have hpstar_ne_top : pstar ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.2 hd
    linarith
  have hcrit_pos : 0 < sobolevCriticalExp d := by
    rw [sobolevCriticalExp_def]; positivity
  have hexp : pstar⁻¹ + (Module.finrank ℝ E_d : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    have hp_inv : pstar⁻¹ = ENNReal.ofReal (sobolevCriticalExp d)⁻¹ := by
      simp [pstar, ENNReal.ofReal_inv_of_pos hcrit_pos]
    have hd_inv : ((d : ℝ≥0∞)⁻¹) = ENNReal.ofReal (d : ℝ)⁻¹ := by
      rw [← ENNReal.ofReal_natCast d, ENNReal.ofReal_inv_of_pos hd_pos]
    have h2_inv : ((2 : ℝ≥0∞)⁻¹) = ENNReal.ofReal (2 : ℝ)⁻¹ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ENNReal.ofReal_inv_of_pos zero_lt_two]
    rw [hp_inv, hd_inv, h2_inv, ← ENNReal.ofReal_add (inv_nonneg.2 hcrit_pos.le)
      (inv_nonneg.2 hd_pos.le)]
    congr 1
    rw [sobolevCriticalExp_def]
    field_simp
    ring
  have hmeas :
      (volume : Measure E_d).restrict (⊤ : Opens E_d) = riemannianVolume 𝓘(ℝ, E_d) E_d := by
    rw [Opens.coe_top, Measure.restrict_univ, riemannianVolume_euclidean_eq_volume]
  let S : W1p (volume : Measure E_d) (⊤ : Opens E_d) 2 →L[ℝ]
      Lp ℝ pstar ((volume : Measure E_d).restrict (⊤ : Opens E_d)) :=
    TauCeti.W1p.sobolevEmbeddingTopL (mu := (volume : Measure E_d)) (p := 2) (pstar := pstar)
      hpstar_ne_top hexp
  let T : WeightedSobolevH1 𝓘(ℝ, E_d) E_d V →L[ℝ] Lp ℝ pstar (riemannianVolume 𝓘(ℝ, E_d) E_d) :=
    (TauCeti.castLpₗᵢ hmeas).toLinearIsometry.toContinuousLinearMap.comp
      (S.comp (weightedSobolevH1ToW1pTop V))
  refine ⟨T, fun w ↦ ?_⟩
  have h1 : (T w : E_d → ℝ) = (S (weightedSobolevH1ToW1pTop V w) : E_d → ℝ) := by
    ext x
    exact TauCeti.coeFn_castLpₗᵢ hmeas (S (weightedSobolevH1ToW1pTop V w)) x
  have h2 : (S (weightedSobolevH1ToW1pTop V w) : E_d → ℝ) =ᵐ[(volume : Measure E_d)]
      TauCeti.W1p.value (weightedSobolevH1ToW1pTop V w) := by
    have hcoe := TauCeti.W1p.coeFn_sobolevEmbeddingTopL hpstar_ne_top hexp
      (weightedSobolevH1ToW1pTop V w)
    simpa only [Opens.coe_top, Measure.restrict_univ] using hcoe
  have h3 := h2.trans (value_weightedSobolevH1ToW1pTop_ae V w)
  rw [Filter.EventuallyEq, congrArg ae riemannianVolume_euclidean_eq_volume.symm] at h3
  exact EventuallyEq.trans (Filter.Eventually.of_forall (congrFun h1)) h3

/-- Local Rellich--Kondrachov compactness on balls: for any radius `R`, restricting `toL2 w` to
`Metric.ball (0 : F) R` defines a compact operator `WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] L²(F)`. -/
theorem isCompactOperator_indicator_ball_toL2_euclidean {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x)]
    (V : F → ℝ) [IsAdmissiblePotential 𝓘(ℝ, F) F V] (R : ℝ) :
    ∃ K : WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] Lp ℝ 2 (riemannianVolume 𝓘(ℝ, F) F),
      IsCompactOperator K ∧
      ∀ w, (K w : F → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, F) F]
        (Metric.ball (0 : F) R).indicator (toL2 w) := by
  let B : Opens F := ⟨Metric.ball (0 : F) R, Metric.isOpen_ball⟩
  have hBc : IsCompact (closure (B : Set F)) :=
    (isCompact_closedBall (0 : F) R).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  have hBtop : closure (B : Set F) ⊆ ((⊤ : Opens F) : Set F) := Set.subset_univ _
  let Rloc : W1p (volume : Measure F) (⊤ : Opens F) 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure F).restrict (B : Set F)) :=
    (TauCeti.W1p.valueL (mu := (volume : Measure F)) (Omega := B) (p := 2)).comp
      (TauCeti.W1p.restrictL (SetLike.coe_subset_coe.mp (Subset.trans subset_closure hBtop)))
  have hRloc_compact : IsCompactOperator Rloc :=
    TauCeti.W1p.isCompactOperator_valueL_restrictL hBc hBtop
  let extB : Lp ℝ 2 ((volume : Measure F).restrict (B : Set F)) →ₗᵢ[ℝ]
      Lp ℝ 2 ((volume : Measure F).restrict Set.univ) :=
    TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure F) B.isOpen.measurableSet.nullMeasurableSet
      (Set.subset_univ _)
  have hmeas : (volume : Measure F).restrict Set.univ = riemannianVolume 𝓘(ℝ, F) F := by
    rw [Measure.restrict_univ, riemannianVolume_euclidean_eq_volume]
  let K : WeightedSobolevH1 𝓘(ℝ, F) F V →L[ℝ] Lp ℝ 2 (riemannianVolume 𝓘(ℝ, F) F) :=
    (TauCeti.castLpₗᵢ hmeas).toLinearIsometry.toContinuousLinearMap.comp
      (extB.toContinuousLinearMap.comp (Rloc.comp (weightedSobolevH1ToW1pTop V)))
  refine ⟨K, ?_, fun w ↦ ?_⟩
  · exact ((hRloc_compact.clm_comp extB.toContinuousLinearMap).clm_comp
      (TauCeti.castLpₗᵢ hmeas).toLinearIsometry.toContinuousLinearMap).comp_clm
      (weightedSobolevH1ToW1pTop V)
  · have hcast : ∀ x : F, (K w : F → ℝ) x =
        (extB (Rloc (weightedSobolevH1ToW1pTop V w)) : F → ℝ) x := by
      intro x
      simp only [K, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry]
      exact TauCeti.coeFn_castLpₗᵢ hmeas (extB (Rloc (weightedSobolevH1ToW1pTop V w))) x
    have hext : (extB (Rloc (weightedSobolevH1ToW1pTop V w)) : F → ℝ) =ᵐ[(volume : Measure F)]
        (B : Set F).indicator (Rloc (weightedSobolevH1ToW1pTop V w) : F → ℝ) := by
      simpa only [Measure.restrict_univ] using
        TauCeti.coeFn_extendByZeroLpₗᵢ ℝ B.isOpen.measurableSet.nullMeasurableSet
          (Set.subset_univ _) (Rloc (weightedSobolevH1ToW1pTop V w))
    have hres : (Rloc (weightedSobolevH1ToW1pTop V w) : F → ℝ) =ᵐ[(volume : Measure F).restrict
        (B : Set F)] TauCeti.W1p.value (weightedSobolevH1ToW1pTop V w) := by
      simpa only [Rloc, ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply] using
        TauCeti.W1p.value_restrictL_ae (SetLike.coe_subset_coe.mp
          (Subset.trans subset_closure hBtop)) (weightedSobolevH1ToW1pTop V w)
    have hval : (TauCeti.W1p.value (weightedSobolevH1ToW1pTop V w) : F → ℝ) =ᵐ[(volume : Measure
        F).restrict (B : Set F)] (toL2 w : F → ℝ) :=
      (value_weightedSobolevH1ToW1pTop_ae V w).filter_mono
        (ae_mono Measure.restrict_le_self)
    have hind : (B : Set F).indicator (Rloc (weightedSobolevH1ToW1pTop V w) : F → ℝ)
        =ᵐ[(volume : Measure F)] (B : Set F).indicator (toL2 w : F → ℝ) := by
      have hrv : ∀ᵐ x ∂(volume : Measure F).restrict (B : Set F),
          (Rloc (weightedSobolevH1ToW1pTop V w) : F → ℝ) x = (toL2 w : F → ℝ) x := by
        filter_upwards [hres, hval] with x hx1 hx2
        exact hx1.trans hx2
      have hae := (ae_restrict_iff' B.isOpen.measurableSet).1 hrv
      filter_upwards [hae] with x hx
      by_cases hxB : x ∈ (B : Set F)
      · simp [hxB, hx hxB]
      · simp [hxB]
    have hfinal := EventuallyEq.trans (Filter.Eventually.of_forall hcast) (hext.trans hind)
    rw [Filter.EventuallyEq, congrArg ae riemannianVolume_euclidean_eq_volume.symm] at hfinal
    exact hfinal

end VolumeAndEmbedding

section BenciFortunato

private theorem ofReal_integral_eq_lintegral_ofReal' {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hfi : Integrable f μ) (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h1 := MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hfi
  simpa only [Real.norm_of_nonneg (hf _), Real.eNorm_eq_ofReal (hf _)] using h1

private def latticeCenter (d : ℕ) (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (d : ℝ)⁻¹ • WithLp.toLp 2 (fun i : Fin d ↦ (z i : ℝ))

private theorem latticeCenter_apply (d : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    latticeCenter d z i = (d : ℝ)⁻¹ * (z i : ℝ) := rfl

private theorem exists_latticeCenter_mem_ball_half {d : ℕ} (hd : 3 ≤ d)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ z : Fin d → ℤ, y ∈ Metric.ball (latticeCenter d z) (1 / 2) := by
  let z : Fin d → ℤ := fun i ↦ round ((d : ℝ) * y i)
  refine ⟨z, ?_⟩
  have hd_pos : (0 : ℝ) < d := by positivity
  have hsum : dist y (latticeCenter d z) ^ 2 ≤ (d : ℝ) * ((d : ℝ)⁻¹ * (1 / 2)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ i : Fin d, dist (y i) (latticeCenter d z i) ^ 2
        ≤ ∑ _i : Fin d, ((d : ℝ)⁻¹ * (1 / 2)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.dist_eq, latticeCenter_apply,
            show y i - (d : ℝ)⁻¹ * (z i : ℝ) =
              (d : ℝ)⁻¹ * ((d : ℝ) * y i - (z i : ℝ)) by field_simp]
          rw [abs_mul, abs_inv, abs_of_pos hd_pos]
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (abs_sub_round ((d : ℝ) * y i))
              (inv_nonneg.2 hd_pos.le)) 2
      _ = (d : ℝ) * ((d : ℝ)⁻¹ * (1 / 2)) ^ 2 := by simp
  have hlt : dist y (latticeCenter d z) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have hd3 : (3 : ℝ) ≤ d := Nat.cast_le.2 hd
    have h4 : (d : ℝ) * ((d : ℝ)⁻¹ * (1 / 2)) ^ 2 = (4 * (d : ℝ))⁻¹ := by
      field_simp; norm_num
    rw [h4] at hsum
    have hlt4 : (4 * (d : ℝ))⁻¹ < (1 / 2 : ℝ) ^ 2 := by
      rw [show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    exact hsum.trans_lt hlt4
  exact mem_ball.2 (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hlt)

private theorem latticeBall_overlap_finset {d : ℕ} (hd : 3 ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ F : Finset (Fin d → ℤ), F.card = (2 * d + 1) ^ d ∧
      ∀ z : Fin d → ℤ, x ∈ Metric.ball (latticeCenter d z) 1 → z ∈ F := by
  let B : Fin d → Finset ℤ := fun i ↦
    Finset.Icc (round ((d : ℝ) * x i) - (d : ℤ)) (round ((d : ℝ) * x i) + (d : ℤ))
  refine ⟨Fintype.piFinset B, ?_, fun z hz ↦ ?_⟩
  · rw [Fintype.card_piFinset]
    have hcard : ∀ i : Fin d, (B i).card = 2 * d + 1 := fun i ↦ by
      simp only [B, Int.card_Icc]
      omega
    simp only [hcard, Finset.prod_const, Finset.card_fin]
  · rw [Fintype.mem_piFinset]
    intro i
    have hd_pos : (0 : ℝ) < d := by positivity
    have hdist : ‖x - latticeCenter d z‖ < 1 := by
      simpa only [mem_ball, dist_eq_norm] using hz
    have hi : |x i - (d : ℝ)⁻¹ * (z i : ℝ)| < 1 := by
      simpa only [PiLp.sub_apply, latticeCenter_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - latticeCenter d z) i).trans_lt hdist
    have hdi : |(d : ℝ) * x i - (z i : ℝ)| < d := by
      have heq : (d : ℝ) * x i - (z i : ℝ) = (d : ℝ) * (x i - (d : ℝ)⁻¹ * (z i : ℝ)) := by
        field_simp
      rw [heq, abs_mul, abs_of_pos hd_pos]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hi hd_pos
    have hdiff : |(z i : ℝ) - (round ((d : ℝ) * x i) : ℝ)| < (d : ℝ) + 1 / 2 := by
      have htri : |(z i : ℝ) - (round ((d : ℝ) * x i) : ℝ)| ≤
          |(d : ℝ) * x i - (z i : ℝ)| + |(d : ℝ) * x i - (round ((d : ℝ) * x i) : ℝ)| := by
        rw [abs_sub_comm ((d : ℝ) * x i) (z i : ℝ),
          show (z i : ℝ) - (round ((d : ℝ) * x i) : ℝ) =
            ((z i : ℝ) - (d : ℝ) * x i) + ((d : ℝ) * x i - (round ((d : ℝ) * x i) : ℝ)) by ring]
        exact abs_add_le _ _
      linarith [abs_sub_round ((d : ℝ) * x i)]
    have h1 : -(d : ℤ) ≤ z i - round ((d : ℝ) * x i) := by
      by_contra hnot
      have hlt : (d : ℝ) + 1 ≤ (round ((d : ℝ) * x i) : ℝ) - (z i : ℝ) := by
        have h_int : (d : ℤ) + 1 ≤ round ((d : ℝ) * x i) - z i := by omega
        exact_mod_cast h_int
      linarith [neg_le_abs ((z i : ℝ) - (round ((d : ℝ) * x i) : ℝ))]
    have h2 : z i - round ((d : ℝ) * x i) ≤ (d : ℤ) := by
      by_contra hnot
      have hlt : (d : ℝ) + 1 ≤ (z i : ℝ) - (round ((d : ℝ) * x i) : ℝ) := by
        have h_int : (d : ℤ) + 1 ≤ z i - round ((d : ℝ) * x i) := by omega
        exact_mod_cast h_int
      linarith [le_abs_self ((z i : ℝ) - (round ((d : ℝ) * x i) : ℝ))]
    simp only [B, Finset.mem_Icc]
    omega

private theorem card_filter_mem_latticeBall_le {d : ℕ} (hd : 3 ≤ d)
    (S : Finset (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d))
    [DecidablePred (fun z ↦ x ∈ Metric.ball (latticeCenter d z) 1)] :
    ((S.filter (fun z ↦ x ∈ Metric.ball (latticeCenter d z) 1)).card : ℝ) ≤
      (2 * d + 1 : ℝ) ^ d := by
  obtain ⟨F, hF_card, hF_mem⟩ := latticeBall_overlap_finset hd x
  have hsub : S.filter (fun z ↦ x ∈ Metric.ball (latticeCenter d z) 1) ⊆ F :=
    fun z hz ↦ hF_mem z (Finset.mem_filter.1 hz).2
  have hle : (S.filter (fun z ↦ x ∈ Metric.ball (latticeCenter d z) 1)).card ≤ (2 * d + 1) ^ d :=
    (Finset.card_le_card hsub).trans_eq hF_card
  exact_mod_cast hle

private theorem exists_finset_lattice_cover_tsupport {d : ℕ} (hd : 3 ≤ d)
    (u : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (R : ℝ) :
    ∃ S : Finset (Fin d → ℤ),
      (∀ z ∈ S, R - 1 / 2 < ‖latticeCenter d z‖) ∧
      (tsupport (u : EuclideanSpace ℝ (Fin d) → ℝ) \ Metric.ball 0 R) ⊆
        ⋃ z ∈ S, Metric.ball (latticeCenter d z) (1 / 2) := by
  obtain ⟨M, hM⟩ :=
    isBounded_iff_forall_norm_le.1 u.hasCompactSupport.isCompact.isBounded
  let N : ℤ := ⌈(d : ℝ) * (max M 0 + 1)⌉
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-N) N)
  let S : Finset (Fin d → ℤ) := box.filter (fun z ↦ R - 1 / 2 < ‖latticeCenter d z‖)
  refine ⟨S, fun z hz ↦ (Finset.mem_filter.1 hz).2, fun y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_latticeCenter_mem_ball_half hd y
  have hd_pos : (0 : ℝ) < d := by positivity
  have hc_lt : ‖latticeCenter d z‖ < max M 0 + 1 / 2 := by
    have hyM : ‖y‖ ≤ max M 0 := (hM y hy.1).trans (le_max_left _ _)
    have hdy : ‖latticeCenter d z - y‖ < 1 / 2 := by
      simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    calc ‖latticeCenter d z‖ = ‖y + (latticeCenter d z - y)‖ := by abel_nf
      _ ≤ ‖y‖ + ‖latticeCenter d z - y‖ := norm_add_le _ _
      _ < max M 0 + 1 / 2 := by linarith
  have hz_box : z ∈ box := by
    rw [Fintype.mem_piFinset]
    intro i
    have hi : |(d : ℝ)⁻¹ * (z i : ℝ)| ≤ ‖latticeCenter d z‖ := by
      simpa only [latticeCenter_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (latticeCenter d z) i
    have hzi : |(z i : ℝ)| ≤ (d : ℝ) * (max M 0 + 1) := by
      have h1 : (d : ℝ)⁻¹ * |(z i : ℝ)| < max M 0 + 1 / 2 := by
        have := hi.trans_lt hc_lt
        rwa [abs_mul, abs_inv, abs_of_pos hd_pos] at this
      have h2 := mul_lt_mul_of_pos_left h1 hd_pos
      rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at h2
      linarith
    have hN : |(z i : ℝ)| ≤ (N : ℝ) := hzi.trans (Int.le_ceil _)
    rw [abs_le] at hN
    rw [Finset.mem_Icc]
    exact ⟨by exact_mod_cast hN.1, by exact_mod_cast hN.2⟩
  have hR_lt : R - 1 / 2 < ‖latticeCenter d z‖ := by
    have hyR : R ≤ ‖y‖ := by
      simpa only [mem_ball, dist_zero_right, not_lt] using hy.2
    have hdy : ‖y - latticeCenter d z‖ < 1 / 2 := by
      simpa only [mem_ball, dist_eq_norm] using hz
    have htri : ‖y‖ ≤ ‖y - latticeCenter d z‖ + ‖latticeCenter d z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - latticeCenter d z) (latticeCenter d z)
    linarith
  exact Set.mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hz_box, hR_lt⟩, hz⟩

private def unitBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem exists_bound_fderiv_unitBump (d : ℕ) :
    ∃ Mχ : ℝ, 0 ≤ Mχ ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (unitBump d) x‖ ≤ Mχ := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ (unitBump d) x‖) :=
    ((unitBump d).contDiff.continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  · exact le_trans
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM x hx)
      (le_max_left _ _)
  · have hlt : (1 : ℝ) < dist x 0 := by simpa only [mem_closedBall, not_le] using hx
    have hev : (unitBump d : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (sub_pos.2 hlt)) fun y hy ↦ ?_
      have hy_dist : (1 : ℝ) ≤ dist y 0 := by
        have := dist_triangle x y 0
        rw [dist_comm x y] at this
        have hy' : dist y x < dist x 0 - 1 := mem_ball.1 hy
        linarith
      exact (unitBump d).zero_of_le_dist hy_dist
    have h0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 :=
      (hasFDerivAt_const (0 : ℝ) x).fderiv
    rw [hev.fderiv_eq, h0, norm_zero]
    exact le_max_right _ _

private theorem fderiv_unitBump_sub (d : ℕ) (c y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z ↦ unitBump d (z - c)) y = fderiv ℝ (unitBump d) (y - c) := by
  have h1 : HasFDerivAt (unitBump d) (fderiv ℝ (unitBump d) (y - c)) (y - c) :=
    ((unitBump d).contDiff.differentiable one_ne_zero _).hasFDerivAt
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - c)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_id y).sub_const c
  exact ((h1.comp y h2).fderiv).trans (ContinuousLinearMap.comp_id _)

private theorem integrable_mgradient_sq_add_potential {d : ℕ}
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V Vpos : EuclideanSpace ℝ (Fin d) → ℝ}
    [hV : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    (hVeq : Vpos =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] V)
    (u : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun y ↦ ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (u : _ → ℝ) y‖ ^ 2 +
        Vpos y * (u y) ^ 2) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hint_grad : Integrable (fun y ↦ ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2)
      (volume : Measure E_d) := by
    have hcont : Continuous (fun y ↦ ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using continuous_inner_mgradient (I := 𝓘(ℝ, E_d))
        (M := E_d) (u.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp))
    refine hcont.integrable_of_hasCompactSupport ?_
    simpa only [real_inner_self_eq_norm_sq] using
      u.hasCompactSupport.inner_mgradient (I := 𝓘(ℝ, E_d)) (mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ))
  exact hint_grad.add ((integrable_potential_mul_sq V u).congr
    (hVeq.symm.mono fun y hy ↦ by dsimp only; rw [hy]))

private theorem single_ball_sobolev_bound {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V Vpos : EuclideanSpace ℝ (Fin d) → ℝ}
    [hV : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    {v₀ Mχ : ℝ} (hv₀ : 0 < v₀)
    (hVpos_lb : ∀ y, v₀ ≤ Vpos y)
    (hVeq : Vpos =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] V)
    (hχ_bd : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (unitBump d) x‖ ≤ Mχ)
    (u : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    let E_d := EuclideanSpace ℝ (Fin d)
    let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E_d) 2 : ℝ)
    let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
    let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
    let Eu : ℝ := ∫ y in Metric.ball c 1,
      (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2) ∂(volume : Measure E_d)
    (∫⁻ y in Metric.ball c (1 / 2), ENNReal.ofReal (|u y| ^ sobolevCriticalExp d)
        ∂(volume : Measure E_d)) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤
      ENNReal.ofReal C' * ENNReal.ofReal Eu ^ ((d : ℝ) / ((d : ℝ) + 2)) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  let μ : Measure E_d := volume
  let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ μ 2 : ℝ)
  let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
  let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
  let Eu : ℝ := ∫ y in Metric.ball c 1,
    (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2) ∂μ
  have hCS_nn : 0 ≤ C_S := NNReal.coe_nonneg _
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := Nat.cast_le.2 hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hcrit_pos : 0 < sobolevCriticalExp d := by rw [sobolevCriticalExp_def]; positivity
  let pstar : ℝ := sobolevCriticalExp d
  let pstarNN : ℝ≥0 := ⟨pstar, hcrit_pos.le⟩
  let χc : E_d → ℝ := fun y ↦ unitBump d (y - c)
  let v : E_d → ℝ := fun y ↦ χc y * u y
  have hχ_diff : ContDiff ℝ 1 χc :=
    (unitBump d).contDiff.comp (contDiff_id.sub contDiff_const)
  have hu_diff : ContDiff ℝ 1 (u : E_d → ℝ) :=
    (contMDiff_iff_contDiff.1 u.contMDiff).of_le (by simp)
  have hv_diff : ContDiff ℝ 1 v := hχ_diff.mul hu_diff
  have hv_supp : HasCompactSupport v := HasCompactSupport.mul_left u.hasCompactSupport
  have hχ_one : ∀ y ∈ Metric.ball c (1 / 2), χc y = 1 := fun y hy ↦ by
    have hle : dist (y - c) 0 ≤ (unitBump d).rIn := by
      change dist (y - c) 0 ≤ 1 / 2
      rw [dist_zero_right, ← dist_eq_norm]
      exact (mem_ball.1 hy).le
    exact (unitBump d).one_of_mem_closedBall hle
  have hχ_mem : ∀ y, 0 ≤ χc y ∧ χc y ≤ 1 := fun y ↦ ⟨(unitBump d).nonneg, (unitBump d).le_one⟩
  have hfderiv_zero : ∀ᵐ y ∂μ, y ∉ Metric.ball c 1 → fderiv ℝ v y = 0 := by
    have : Nontrivial E_d := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
      have h0 := congrArg (fun w : E_d ↦ w ⟨0, by omega⟩) h
      simp at h0⟩⟩
    have hsphere : ∀ᵐ y ∂μ, y ∉ Metric.sphere c 1 := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere (μ := μ) c 1
    filter_upwards [hsphere] with y hy_sph hy_ball
    have hy_cl : y ∉ Metric.closedBall c 1 := by
      intro hcl
      rcases (mem_closedBall_iff_norm.1 hcl).eq_or_lt with heq | hlt
      · exact hy_sph (mem_sphere_iff_norm.2 heq)
      · exact hy_ball (mem_ball_iff_norm.2 hlt)
    have hlt : (1 : ℝ) < dist y c := by simpa only [mem_closedBall, not_le] using hy_cl
    have hev : v =ᶠ[𝓝 y] 0 := by
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds y (sub_pos.2 hlt)) fun z hz ↦ ?_
      have hz_dist : (unitBump d).rOut ≤ dist (z - c) 0 := by
        change (1 : ℝ) ≤ dist (z - c) 0
        have := dist_triangle y z c
        rw [dist_comm y z] at this
        have hz' : dist z y < dist y c - 1 := mem_ball.1 hz
        simpa only [dist_zero_right, ← dist_eq_norm] using (by linarith : 1 ≤ dist z c)
      simp only [v, χc, (unitBump d).zero_of_le_dist hz_dist, zero_mul, Pi.zero_apply]
    have h0 : fderiv ℝ (0 : E_d → ℝ) y = 0 := (hasFDerivAt_const (0 : ℝ) y).fderiv
    rw [hev.fderiv_eq, h0]
  have hfderiv_pt : ∀ y, ‖fderiv ℝ v y‖ ^ 2 ≤
      C₁ * (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2) := by
    intro y
    have hfd_mul : fderiv ℝ v y =
        χc y • fderiv ℝ (u : E_d → ℝ) y + u y • fderiv ℝ χc y :=
      fderiv_mul (hχ_diff.differentiable one_ne_zero y) (hu_diff.differentiable one_ne_zero y)
    have hnorm_fd : ‖fderiv ℝ v y‖ ≤
        ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ + Mχ * |u y| := by
      rw [hfd_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_mem y).1]
        have hgrad : ‖fderiv ℝ (u : E_d → ℝ) y‖ = ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ := by
          rw [← TauCeti.norm_gradient_eq_norm_fderiv,
            ← TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl]
        rw [hgrad]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_mem y).2
      · rw [norm_smul, Real.norm_eq_abs, fderiv_unitBump_sub, mul_comm Mχ]
        exact mul_le_mul_of_nonneg_left (hχ_bd (y - c)) (abs_nonneg _)
    have hsq_le : ‖fderiv ℝ v y‖ ^ 2 ≤
        2 * ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + 2 * Mχ ^ 2 * (u y) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_fd 2
      have h2 : (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ + Mχ * |u y|) ^ 2 ≤
          2 * ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + 2 * Mχ ^ 2 * (u y) ^ 2 := by
        have hsq := sq_nonneg (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ - Mχ * |u y|)
        nlinarith [sq_abs (u y)]
      exact h1.trans h2
    have hu_le : (u y) ^ 2 ≤ v₀⁻¹ * (Vpos y * (u y) ^ 2) := by
      have h1 : 1 ≤ v₀⁻¹ * Vpos y := by
        rw [← div_eq_inv_mul, one_le_div hv₀]
        exact hVpos_lb y
      calc (u y) ^ 2 = 1 * (u y) ^ 2 := (one_mul _).symm
        _ ≤ (v₀⁻¹ * Vpos y) * (u y) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = v₀⁻¹ * (Vpos y * (u y) ^ 2) := by ring
    have hC1_1 : 2 ≤ C₁ := le_max_left _ _
    have hC1_2 : 2 * Mχ ^ 2 * v₀⁻¹ ≤ C₁ := le_max_right _ _
    calc ‖fderiv ℝ v y‖ ^ 2
        ≤ 2 * ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + 2 * Mχ ^ 2 * (u y) ^ 2 := hsq_le
      _ ≤ 2 * ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 +
          (2 * Mχ ^ 2 * v₀⁻¹) * (Vpos y * (u y) ^ 2) :=
          add_le_add le_rfl (by
            rw [mul_assoc (2 * Mχ ^ 2)]
            exact mul_le_mul_of_nonneg_left hu_le (by positivity))
      _ ≤ C₁ * ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + C₁ * (Vpos y * (u y) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_right hC1_1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hC1_2
              (mul_nonneg (hv₀.le.trans (hVpos_lb y)) (sq_nonneg _)))
      _ = C₁ * (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2) := by ring
  have hEn_int : Integrable (fun y ↦ ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 +
      Vpos y * (u y) ^ 2) μ := integrable_mgradient_sq_add_potential hVeq u
  have hfd_supp : HasCompactSupport (fun y ↦ ‖fderiv ℝ v y‖ ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hv_supp.isCompact fun y hy ↦ ?_
    by_contra hyT
    apply hy
    have hev : v =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hyT
    simp [hev.fderiv_eq]
  have hfd_int : Integrable (fun y ↦ ‖fderiv ℝ v y‖ ^ 2) μ :=
    ((hv_diff.continuous_fderiv one_ne_zero).norm.pow 2).integrable_of_hasCompactSupport hfd_supp
  have hfd_int_le : ∫ y, ‖fderiv ℝ v y‖ ^ 2 ∂μ ≤ C₁ * Eu := by
    have hzero : ∀ᵐ y ∂μ, y ∉ Metric.ball c 1 → ‖fderiv ℝ v y‖ ^ 2 = 0 :=
      Filter.Eventually.mono hfderiv_zero fun y hy hny ↦ by simp [hy hny]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero, ← integral_const_mul]
    exact setIntegral_mono_on hfd_int.integrableOn (hEn_int.integrableOn.const_mul C₁)
      measurableSet_ball fun y _ ↦ hfderiv_pt y
  have hp_eq : (pstarNN : ℝ)⁻¹ = (2 : ℝ≥0)⁻¹ - (Module.finrank ℝ E_d : ℝ)⁻¹ := by
    rw [finrank_euclideanSpace_fin]
    change pstar⁻¹ = (2 : ℝ)⁻¹ - (d : ℝ)⁻¹
    rw [show pstar = sobolevCriticalExp d from rfl, sobolevCriticalExp_def]
    field_simp
  have hsob := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq (μ := μ) hv_diff hv_supp
    (p := (2 : ℝ≥0)) (p' := pstarNN) (by norm_num) (by rw [finrank_euclideanSpace_fin]; omega) hp_eq
  have heLp_v : eLpNorm v (pstarNN : ℝ≥0∞) μ =
      (∫⁻ y, ENNReal.ofReal (|v y| ^ pstar) ∂μ) ^ (1 / pstar) := by
    have hpstarNN_ne : pstarNN ≠ 0 := by
      intro h0
      have : pstar = 0 := congrArg NNReal.toReal h0
      linarith
    have hpNN : (pstarNN : ℝ) = pstar := rfl
    rw [eLpNorm_nnreal_eq_lintegral hpstarNN_ne hv_diff.continuous.aestronglyMeasurable, hpNN]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hcrit_pos.le]
  have heLp_fd : eLpNorm (fderiv ℝ v) ((2 : ℝ≥0) : ℝ≥0∞) μ ≤
      ENNReal.ofReal (C₁ * Eu) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_nnreal_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hv_diff.continuous_fderiv one_ne_zero).aestronglyMeasurable]
    have hfd_lint : ∫⁻ y, ‖fderiv ℝ v y‖ₑ ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (∫ y, ‖fderiv ℝ v y‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal' hfd_int (fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.rpow_two, ← eNorm_norm (fderiv ℝ v y),
        Real.eNorm_eq_ofReal (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
    have h2r : ((2 : ℝ≥0) : ℝ) = (2 : ℝ) := rfl
    rw [h2r, hfd_lint]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfd_int_le) (by norm_num)
  have hpow_pstar : ∫⁻ y, ENNReal.ofReal (|v y| ^ pstar) ∂μ ≤
      ENNReal.ofReal (C_S ^ 2 * (C₁ * Eu)) ^ (pstar / 2) := by
    have h1 : (∫⁻ y, ENNReal.ofReal (|v y| ^ pstar) ∂μ) ^ (1 / pstar) ≤
        ENNReal.ofReal C_S * ENNReal.ofReal (C₁ * Eu) ^ (1 / (2 : ℝ)) := by
      rw [← heLp_v]
      refine hsob.trans (mul_le_mul' ?_ heLp_fd)
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (congrArg
        (fun p : ℝ ↦ (SNormLESNormFDerivOfEqConst ℝ μ p : ℝ))
        (by norm_num : ((2 : ℝ≥0) : ℝ) = 2)).le
    have h2 := ENNReal.rpow_le_rpow h1 hcrit_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hcrit_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hcrit_pos.le, ← ENNReal.rpow_mul,
      one_div_mul_eq_div] at h2
    have hCS_eq : ENNReal.ofReal C_S ^ pstar = ENNReal.ofReal (C_S ^ 2) ^ (pstar / 2) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hCS_nn hcrit_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.rpow_natCast C_S 2, ← Real.rpow_mul hCS_nn]
      congr 2
      ring
    rw [hCS_eq, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h2
    exact h2
  have hmono_ball : ∫⁻ y in Metric.ball c (1 / 2), ENNReal.ofReal (|u y| ^ pstar) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal (|v y| ^ pstar) ∂μ := by
    refine (setLIntegral_le_lintegral (μ := μ) (Metric.ball c (1 / 2))
      (fun y ↦ ENNReal.ofReal (|v y| ^ pstar))).trans' ?_
    refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
    simp only [v, hχ_one y hy, one_mul, le_rfl]
  have h3 := ENNReal.rpow_le_rpow (hmono_ball.trans hpow_pstar)
    (by positivity : 0 ≤ ((d : ℝ) - 2) / ((d : ℝ) + 2))
  rw [← ENNReal.rpow_mul] at h3
  have hexp_mul : pstar / 2 * (((d : ℝ) - 2) / ((d : ℝ) + 2)) = (d : ℝ) / ((d : ℝ) + 2) := by
    simp only [pstar, sobolevCriticalExp_def]
    field_simp
  rw [hexp_mul, show C_S ^ 2 * (C₁ * Eu) = (C_S ^ 2 * C₁) * Eu by ring,
    ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h3
  exact h3

private theorem single_ball_sobolev_holder_bound {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V Vpos : EuclideanSpace ℝ (Fin d) → ℝ}
    [hV : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    {v₀ Mχ : ℝ} (hv₀ : 0 < v₀)
    (hVpos_lb : ∀ y, v₀ ≤ Vpos y)
    (hVeq : Vpos =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] V)
    (hχ_bd : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (unitBump d) x‖ ≤ Mχ)
    (u : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) :
    let E_d := EuclideanSpace ℝ (Fin d)
    let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E_d) 2 : ℝ)
    let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
    let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
    ∫ y in Metric.ball c (1 / 2), (u y) ^ 2 ∂(volume : Measure E_d) ≤
      (∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂(volume : Measure E_d)) ^ (2 / ((d : ℝ) + 2)) * C' *
        ∫ y in Metric.ball c 1, (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 +
          Vpos y * (u y) ^ 2) ∂(volume : Measure E_d) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  let μ : Measure E_d := volume
  let ν : Measure E_d := μ.restrict (Metric.ball c (1 / 2))
  let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ μ 2 : ℝ)
  let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
  let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
  let Eu : ℝ := ∫ y in Metric.ball c 1,
    (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2) ∂μ
  let pstar : ℝ := sobolevCriticalExp d
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd3 : (3 : ℝ) ≤ d := Nat.cast_le.2 hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hcrit_pos : 0 < pstar := by
    rw [show pstar = sobolevCriticalExp d from rfl, sobolevCriticalExp_def]; positivity
  have hEn_int : Integrable (fun y ↦ ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 +
      Vpos y * (u y) ^ 2) μ := integrable_mgradient_sq_add_potential hVeq u
  have hEu_nn : 0 ≤ Eu := setIntegral_nonneg measurableSet_ball fun y _ ↦
    add_nonneg (sq_nonneg _) (mul_nonneg (hv₀.le.trans (hVpos_lb y)) (sq_nonneg _))
  have hsob_enn := single_ball_sobolev_bound hd hv₀ hVpos_lb hVeq hχ_bd u c
  let A : E_d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Vpos y)⁻¹
  let B : E_d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Vpos y * (u y) ^ 2)
  let C : E_d → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (|u y| ^ pstar)
  have hVpos_meas : AEMeasurable Vpos μ := by
    have hVmeas : AEStronglyMeasurable V μ := by
      have h := IsAdmissiblePotential.aestronglyMeasurable
        (I := 𝓘(ℝ, E_d)) (M := E_d) (V := V)
      rwa [riemannianVolume_euclidean_eq_volume] at h
    exact hVmeas.aemeasurable.congr hVeq.symm
  have hA_meas : AEMeasurable A ν :=
    ((hVpos_meas.inv).ennreal_ofReal).mono_measure Measure.restrict_le_self
  have hB_meas : AEMeasurable B ν :=
    ((hVpos_meas.mul (u.continuous.pow 2).aemeasurable).ennreal_ofReal).mono_measure
      Measure.restrict_le_self
  have hC_meas : AEMeasurable C ν :=
    ((u.continuous.abs.aemeasurable.pow_const pstar).ennreal_ofReal).mono_measure
      Measure.restrict_le_self
  have hpt_eq : ∀ y, ENNReal.ofReal ((u y) ^ 2) =
      ((A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ)) ^ (4 / ((d : ℝ) + 2))) *
        (C y ^ (((d : ℝ) - 2) / ((d : ℝ) + 2))) := by
    intro y
    have hVy : 0 < Vpos y := hv₀.trans_le (hVpos_lb y)
    have h1 : A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ) = ENNReal.ofReal |u y| := by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.ofReal_mul (inv_nonneg.2 hVy.le),
        show (Vpos y)⁻¹ * (Vpos y * (u y) ^ 2) = (u y) ^ 2 by field_simp,
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
        show ((u y) ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt ((u y) ^ 2) from (Real.sqrt_eq_rpow _).symm,
        Real.sqrt_sq_eq_abs]
    dsimp only [C]
    rw [h1, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul (abs_nonneg _),
      ← Real.rpow_add_of_nonneg (abs_nonneg _) (by positivity) (by positivity)]
    have hexp2 : 4 / ((d : ℝ) + 2) + pstar * (((d : ℝ) - 2) / ((d : ℝ) + 2)) = (2 : ℝ) := by
      simp only [pstar, sobolevCriticalExp_def]
      field_simp
      ring
    rw [hexp2, Real.rpow_two, sq_abs]
  have hpq1 : (((d : ℝ) + 2) / 4).HolderConjugate (((d : ℝ) + 2) / ((d : ℝ) - 2)) :=
    Real.holderConjugate_iff.2 ⟨by linarith, by field_simp; ring⟩
  have hpq2 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  let f₁ : E_d → ℝ≥0∞ := fun y ↦ (A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ)) ^ (4 / ((d : ℝ) + 2))
  let g₁ : E_d → ℝ≥0∞ := fun y ↦ C y ^ (((d : ℝ) - 2) / ((d : ℝ) + 2))
  have hf₁_meas : AEMeasurable f₁ ν :=
    ((hA_meas.pow_const (1 / 2 : ℝ)).mul (hB_meas.pow_const (1 / 2 : ℝ))).pow_const
      (4 / ((d : ℝ) + 2))
  have hg₁_meas : AEMeasurable g₁ ν := hC_meas.pow_const (((d : ℝ) - 2) / ((d : ℝ) + 2))
  have hholder1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq1 hf₁_meas hg₁_meas
  have hholder2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq2
    (hA_meas.pow_const (1 / 2 : ℝ)) (hB_meas.pow_const (1 / 2 : ℝ))
  have hcomb : ∫⁻ y, ENNReal.ofReal ((u y) ^ 2) ∂ν ≤
      (∫⁻ y, A y ∂ν) ^ (2 / ((d : ℝ) + 2)) * (∫⁻ y, B y ∂ν) ^ (2 / ((d : ℝ) + 2)) *
        (∫⁻ y, C y ∂ν) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) := by
    have hlhs : ∫⁻ y, ENNReal.ofReal ((u y) ^ 2) ∂ν = ∫⁻ y, (f₁ * g₁) y ∂ν :=
      lintegral_congr hpt_eq
    rw [hlhs]
    refine hholder1.trans ?_
    have hfp : ∀ y, f₁ y ^ (((d : ℝ) + 2) / 4) = A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ) := by
      intro y
      dsimp only [f₁]
      rw [← ENNReal.rpow_mul, show 4 / ((d : ℝ) + 2) * (((d : ℝ) + 2) / 4) = 1 by field_simp,
        ENNReal.rpow_one]
    have hgq : ∀ y, g₁ y ^ (((d : ℝ) + 2) / ((d : ℝ) - 2)) = C y := by
      intro y
      dsimp only [g₁]
      rw [← ENNReal.rpow_mul,
        show (((d : ℝ) - 2) / ((d : ℝ) + 2)) * (((d : ℝ) + 2) / ((d : ℝ) - 2)) = 1 by field_simp,
        ENNReal.rpow_one]
    have hA_2 : ∀ y, (A y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = A y := fun y ↦ by
      rw [← ENNReal.rpow_mul]; norm_num
    have hB_2 : ∀ y, (B y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = B y := fun y ↦ by
      rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hfp, hgq, one_div_div]
    have h2_eq : ∫⁻ y, (A y ^ (1 / 2 : ℝ) * B y ^ (1 / 2 : ℝ)) ∂ν ≤
        (∫⁻ y, A y ∂ν) ^ (1 / (2 : ℝ)) * (∫⁻ y, B y ∂ν) ^ (1 / (2 : ℝ)) := by
      simpa only [Pi.mul_apply, Pi.pow_apply, hA_2, hB_2] using hholder2
    have h2_pow := ENNReal.rpow_le_rpow h2_eq (by positivity : (0 : ℝ) ≤ 4 / ((d : ℝ) + 2))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * (4 / ((d : ℝ) + 2)) = 2 / ((d : ℝ) + 2) by ring]
      at h2_pow
    exact mul_le_mul_of_nonneg_right h2_pow bot_le
  have hball_sub : Metric.ball c (1 / 2) ⊆ Metric.ball c 1 := Metric.ball_subset_ball (by norm_num)
  have hIV_int : IntegrableOn (fun y ↦ (Vpos y)⁻¹) (Metric.ball c 1) μ := by
    refine Integrable.mono' (integrableOn_const (hs := measure_ball_lt_top.ne) (C := v₀⁻¹))
      (hVpos_meas.inv.aestronglyMeasurable).restrict (Filter.Eventually.of_forall fun y ↦ ?_)
    have hVy : 0 < Vpos y := hv₀.trans_le (hVpos_lb y)
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hVy.le)]
    exact inv_anti₀ hv₀ (hVpos_lb y)
  have hA_le : ∫⁻ y, A y ∂ν ≤ ENNReal.ofReal (∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ) := by
    refine (lintegral_mono' (Measure.restrict_mono hball_sub le_rfl) fun _ ↦ le_rfl).trans_eq ?_
    exact (ofReal_integral_eq_lintegral_ofReal' hIV_int
      (fun y ↦ inv_nonneg.2 (hv₀.trans_le (hVpos_lb y)).le)).symm
  have hB_le : ∫⁻ y, B y ∂ν ≤ ENNReal.ofReal Eu := by
    have hB_mono : ∫⁻ y, B y ∂ν ≤ ∫⁻ y in Metric.ball c 1,
        ENNReal.ofReal (‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2) ∂μ :=
      lintegral_mono' (Measure.restrict_mono hball_sub le_rfl) fun y ↦
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
    refine hB_mono.trans_eq ?_
    exact (ofReal_integral_eq_lintegral_ofReal' hEn_int.integrableOn
      (fun y ↦ add_nonneg (sq_nonneg _)
        (mul_nonneg (hv₀.le.trans (hVpos_lb y)) (sq_nonneg _)))).symm
  have hu2_supp : HasCompactSupport (fun y : E_d ↦ (u y) ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) u.hasCompactSupport (by norm_num)
  have hu_int : IntegrableOn (fun y ↦ (u y) ^ 2) (Metric.ball c (1 / 2)) μ :=
    ((u.continuous.pow 2).integrable_of_hasCompactSupport hu2_supp).integrableOn
  have hLHS : ENNReal.ofReal (∫ y in Metric.ball c (1 / 2), (u y) ^ 2 ∂μ) =
      ∫⁻ y, ENNReal.ofReal ((u y) ^ 2) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal' hu_int (fun _ ↦ sq_nonneg _)
  have hIV_nn : 0 ≤ ∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ :=
    setIntegral_nonneg measurableSet_ball fun y _ ↦ inv_nonneg.2 (hv₀.trans_le (hVpos_lb y)).le
  have hfinal_enn : ENNReal.ofReal (∫ y in Metric.ball c (1 / 2), (u y) ^ 2 ∂μ) ≤
      ENNReal.ofReal ((∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ) ^ (2 / ((d : ℝ) + 2)) * C' * Eu) := by
    rw [hLHS]
    refine hcomb.trans ?_
    have hm1 := mul_le_mul'
      (ENNReal.rpow_le_rpow hA_le (by positivity : (0 : ℝ) ≤ 2 / ((d : ℝ) + 2)))
      (ENNReal.rpow_le_rpow hB_le (by positivity : (0 : ℝ) ≤ 2 / ((d : ℝ) + 2)))
    have hsob_enn' : (∫⁻ y, C y ∂ν) ^ (((d : ℝ) - 2) / ((d : ℝ) + 2)) ≤
        ENNReal.ofReal C' * ENNReal.ofReal Eu ^ ((d : ℝ) / ((d : ℝ) + 2)) := hsob_enn
    have hm2 := mul_le_mul' hm1 hsob_enn'
    refine hm2.trans_eq ?_
    have hEu_sum : ENNReal.ofReal Eu ^ (2 / ((d : ℝ) + 2)) *
        ENNReal.ofReal Eu ^ ((d : ℝ) / ((d : ℝ) + 2)) = ENNReal.ofReal Eu := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show 2 / ((d : ℝ) + 2) + (d : ℝ) / ((d : ℝ) + 2) = 1 by field_simp; ring, ENNReal.rpow_one]
    calc (ENNReal.ofReal (∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ)) ^ (2 / ((d : ℝ) + 2)) *
          (ENNReal.ofReal Eu) ^ (2 / ((d : ℝ) + 2)) *
          (ENNReal.ofReal C' * (ENNReal.ofReal Eu) ^ ((d : ℝ) / ((d : ℝ) + 2)))
        = (ENNReal.ofReal (∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ)) ^ (2 / ((d : ℝ) + 2)) *
            ENNReal.ofReal C' *
            ((ENNReal.ofReal Eu) ^ (2 / ((d : ℝ) + 2)) *
              (ENNReal.ofReal Eu) ^ ((d : ℝ) / ((d : ℝ) + 2))) := by ring
      _ = (ENNReal.ofReal (∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ)) ^ (2 / ((d : ℝ) + 2)) *
            ENNReal.ofReal C' * ENNReal.ofReal Eu := by rw [hEu_sum]
      _ = ENNReal.ofReal ((∫ y in Metric.ball c 1, (Vpos y)⁻¹ ∂μ) ^ (2 / ((d : ℝ) + 2)) *
            C' * Eu) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hIV_nn (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hIV_nn _) (by positivity)) hEu_nn)).1 hfinal_enn

private theorem benciFortunato_smooth_tail_bound {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V Vpos : EuclideanSpace ℝ (Fin d) → ℝ}
    [hV : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    {v₀ Mχ : ℝ} (hv₀ : 0 < v₀) (hVpos_lb : ∀ y, v₀ ≤ Vpos y)
    (hVeq : Vpos =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))] V)
    (hχ_bd : ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (unitBump d) x‖ ≤ Mχ)
    (u : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    {R δ : ℝ} (hδ : 0 ≤ δ)
    (hV_ball : ∀ z : Fin d → ℤ, R - 1 / 2 < ‖latticeCenter d z‖ →
      ∫ y in Metric.ball (latticeCenter d z) 1, (Vpos y)⁻¹ ∂(volume : Measure _) ≤ δ) :
    let E_d := EuclideanSpace ℝ (Fin d)
    let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E_d) 2 : ℝ)
    let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
    let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
    ∫ y in (Metric.ball (0 : E_d) R)ᶜ, (u y) ^ 2 ∂(volume : Measure E_d) ≤
      δ ^ (2 / ((d : ℝ) + 2)) * C' * (2 * (d : ℝ) + 1) ^ d *
        ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
  classical
  let E_d := EuclideanSpace ℝ (Fin d)
  have hvol : riemannianVolume 𝓘(ℝ, E_d) E_d = (volume : Measure E_d) :=
    riemannianVolume_euclidean_eq_volume
  let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E_d) 2 : ℝ)
  let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
  let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
  have hC'_nn : 0 ≤ C' := by positivity
  let α : ℝ := 2 / ((d : ℝ) + 2)
  have hα_pos : 0 < α := by positivity
  obtain ⟨S, hS_norm, hS_cov⟩ := exists_finset_lattice_cover_tsupport hd u R
  have hcomp_u2 : HasCompactSupport (fun y : E_d ↦ (u y) ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) u.hasCompactSupport (by norm_num)
  have hint_u2 : Integrable (fun y : E_d ↦ (u y) ^ 2) (volume : Measure E_d) :=
    (u.continuous.pow 2).integrable_of_hasCompactSupport hcomp_u2
  have hcompl_eq : ∫ y in (Metric.ball (0 : E_d) R)ᶜ, (u y) ^ 2 ∂(volume : Measure E_d) =
      ∫ y in tsupport (u : E_d → ℝ) \ Metric.ball 0 R, (u y) ^ 2 ∂(volume : Measure E_d) := by
    rw [← integral_indicator measurableSet_ball.compl,
      ← integral_indicator (isClosed_tsupport _ |>.measurableSet.diff measurableSet_ball)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hyR : y ∈ Metric.ball (0 : E_d) R
    · simp [hyR]
    · by_cases hyT : y ∈ tsupport (u : E_d → ℝ)
      · simp [hyR, hyT]
      · simp [hyR, hyT, image_eq_zero_of_notMem_tsupport hyT]
  have hcov_le : ∫ y in tsupport (u : E_d → ℝ) \ Metric.ball 0 R, (u y) ^ 2
        ∂(volume : Measure E_d) ≤
      ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) (1 / 2), (u y) ^ 2
        ∂(volume : Measure E_d) := by
    let Ucov : Set E_d := ⋃ z ∈ S, Metric.ball (latticeCenter d z) (1 / 2)
    have hU_meas : MeasurableSet Ucov :=
      MeasurableSet.biUnion S.countable_toSet fun _ _ ↦ measurableSet_ball
    have h1 : ∫ y in tsupport (u : E_d → ℝ) \ Metric.ball 0 R, (u y) ^ 2
          ∂(volume : Measure E_d) ≤
        ∫ y in Ucov, (u y) ^ 2 ∂(volume : Measure E_d) :=
      setIntegral_mono_set hint_u2.integrableOn (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.EventuallySubset.of_subset hS_cov)
    have hsum_eq : ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) (1 / 2), (u y) ^ 2
          ∂(volume : Measure E_d) =
        ∫ y, ∑ z ∈ S, (Metric.ball (latticeCenter d z) (1 / 2)).indicator
          (fun y ↦ (u y) ^ 2) y ∂(volume : Measure E_d) := by
      simp_rw [← integral_indicator measurableSet_ball]
      exact (integral_finsetSum S fun _ _ ↦ hint_u2.indicator measurableSet_ball).symm
    have h2 : ∫ y in Ucov, (u y) ^ 2 ∂(volume : Measure E_d) ≤
        ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) (1 / 2), (u y) ^ 2
          ∂(volume : Measure E_d) := by
      rw [← integral_indicator hU_meas, hsum_eq]
      refine integral_mono (hint_u2.indicator hU_meas)
        (integrable_finsetSum S fun _ _ ↦ hint_u2.indicator measurableSet_ball) fun y ↦ ?_
      by_cases hyU : y ∈ Ucov
      · simp only [Ucov, Set.mem_iUnion, exists_prop] at hyU
        obtain ⟨z₀, hz₀S, hyz₀⟩ := hyU
        rw [indicator_of_mem (Set.mem_iUnion₂.2 ⟨z₀, hz₀S, hyz₀⟩),
          ← indicator_of_mem hyz₀ (fun y ↦ (u y) ^ 2)]
        exact Finset.single_le_sum (f := fun z ↦
          (Metric.ball (latticeCenter d z) (1 / 2)).indicator (fun y ↦ (u y) ^ 2) y)
          (fun z _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) hz₀S
      · rw [indicator_of_notMem hyU]
        exact Finset.sum_nonneg fun z _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
    exact h1.trans h2
  let f_en : E_d → ℝ := fun y ↦
    ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2 + Vpos y * (u y) ^ 2
  have hf_en_nn : ∀ y, 0 ≤ f_en y := fun y ↦
    add_nonneg (sq_nonneg _) (mul_nonneg (hv₀.trans_le (hVpos_lb y)).le (sq_nonneg _))
  have hf_en_int : Integrable f_en (volume : Measure E_d) :=
    integrable_mgradient_sq_add_potential hVeq u
  have hsum_single : ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) (1 / 2), (u y) ^ 2
        ∂(volume : Measure E_d) ≤
      δ ^ α * C' * ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) 1, f_en y
        ∂(volume : Measure E_d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hsingle := single_ball_sobolev_holder_bound hd hv₀ hVpos_lb hVeq hχ_bd u
      (latticeCenter d z)
    refine hsingle.trans ?_
    have hI := hV_ball z (hS_norm z hz)
    have hI_pow : (∫ y in Metric.ball (latticeCenter d z) 1, (Vpos y)⁻¹ ∂(volume : Measure E_d)) ^
        α ≤ δ ^ α :=
      Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball fun y _ ↦
        inv_nonneg.2 (hv₀.trans_le (hVpos_lb y)).le) hI hα_pos.le
    have hEu_nn : 0 ≤ ∫ y in Metric.ball (latticeCenter d z) 1, f_en y ∂(volume : Measure E_d) :=
      setIntegral_nonneg measurableSet_ball fun y _ ↦ hf_en_nn y
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI_pow hC'_nn) hEu_nn
  have hoverlap : ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) 1, f_en y
        ∂(volume : Measure E_d) ≤
      (2 * (d : ℝ) + 1) ^ d * ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
    simp_rw [← integral_indicator measurableSet_ball]
    rw [← integral_finsetSum S fun _ _ ↦ hf_en_int.indicator measurableSet_ball]
    have hgrad_cont : Continuous (fun y ↦ ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using
        continuous_inner_mgradient (I := 𝓘(ℝ, E_d)) (M := E_d)
          (u.contMDiff.of_le (by simp)) (u.contMDiff.of_le (by simp))
    have hgrad_int : Integrable (fun y ↦ ‖mgradient 𝓘(ℝ, E_d) (u : E_d → ℝ) y‖ ^ 2)
        (volume : Measure E_d) :=
      Integrable.mono' hf_en_int hgrad_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact le_add_of_nonneg_right (mul_nonneg (hv₀.le.trans (hVpos_lb y)) (sq_nonneg _)))
    have hVpos_int : Integrable (fun y ↦ Vpos y * (u y) ^ 2) (volume : Measure E_d) :=
      (hf_en_int.sub hgrad_int).congr (Filter.Eventually.of_forall fun y ↦ by
        simp only [f_en, Pi.sub_apply, add_sub_cancel_left])
    have hnorm_eq : ∫ y, f_en y ∂(volume : Measure E_d) = ‖ofSmoothCompact (V := V) u‖ ^ 2 := by
      rw [integral_add hgrad_int hVpos_int, norm_ofSmoothCompact_sq, hvol]
      congr 1
      exact integral_congr_ae (hVeq.mono fun y hy ↦ by dsimp only; rw [hy])
    rw [← hnorm_eq, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum S fun _ _ ↦ hf_en_int.indicator measurableSet_ball)
      (hf_en_int.const_mul _) fun y ↦ ?_
    have hsum_ind : ∑ z ∈ S, (Metric.ball (latticeCenter d z) 1).indicator f_en y =
        ((S.filter (fun z ↦ y ∈ Metric.ball (latticeCenter d z) 1)).card : ℝ) * f_en y := by
      simp only [indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_ind]
    exact mul_le_mul_of_nonneg_right (card_filter_mem_latticeBall_le hd S y) (hf_en_nn y)
  calc ∫ y in (Metric.ball (0 : E_d) R)ᶜ, (u y) ^ 2 ∂(volume : Measure E_d)
      = ∫ y in tsupport (u : E_d → ℝ) \ Metric.ball 0 R, (u y) ^ 2
          ∂(volume : Measure E_d) := hcompl_eq
    _ ≤ ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) (1 / 2), (u y) ^ 2
          ∂(volume : Measure E_d) := hcov_le
    _ ≤ δ ^ α * C' * ∑ z ∈ S, ∫ y in Metric.ball (latticeCenter d z) 1, f_en y
          ∂(volume : Measure E_d) := hsum_single
    _ ≤ δ ^ α * C' * ((2 * (d : ℝ) + 1) ^ d * ‖ofSmoothCompact (V := V) u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hoverlap (mul_nonneg (Real.rpow_nonneg hδ _) hC'_nn)
    _ = δ ^ α * C' * (2 * (d : ℝ) + 1) ^ d * ‖ofSmoothCompact (V := V) u‖ ^ 2 := by ring

private theorem l2_sub_indicator_norm_sq {d : ℕ}
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    [IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    {R : ℝ} (K_R : WeightedSobolevH1 𝓘(ℝ,
      EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V →L[ℝ]
      Lp ℝ 2 (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))))
    (hK_R : ∀ w, (K_R w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ
        (Fin d)) (EuclideanSpace ℝ (Fin d))]
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (toL2 w))
    (u : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    ‖toL2 (V := V) (ofSmoothCompact u) - K_R (ofSmoothCompact u)‖ ^ 2 =
      ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, (u y) ^ 2 ∂(volume : Measure _) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hvol : riemannianVolume 𝓘(ℝ, E_d) E_d = (volume : Measure E_d) :=
    riemannianVolume_euclidean_eq_volume
  let g : E_d → ℝ :=
    ((toL2 (V := V) (ofSmoothCompact u) - K_R (ofSmoothCompact u) :
      Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E_d) E_d)) : E_d → ℝ)
  have hinner : ‖toL2 (V := V) (ofSmoothCompact u) - K_R (ofSmoothCompact u)‖ ^ 2 =
      ∫ y, (g y) ^ 2 ∂(volume : Measure E_d) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hstep1 : ∫ y, ⟪g y, g y⟫_ℝ ∂(riemannianVolume 𝓘(ℝ, E_d) E_d) =
        ∫ y, (g y) ^ 2 ∂(riemannianVolume 𝓘(ℝ, E_d) E_d) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    exact hstep1.trans (congrArg (fun ν : Measure E_d ↦ ∫ y, (g y) ^ 2 ∂ν) hvol)
  have hae_sub : g =ᵐ[(volume : Measure E_d)]
      (Metric.ball (0 : E_d) R)ᶜ.indicator (u : E_d → ℝ) := by
    have h1 : (toL2 (V := V) (ofSmoothCompact u) : E_d → ℝ) =ᵐ[(volume : Measure E_d)]
        (u : E_d → ℝ) :=
      (toL2_ofSmoothCompact_ae (V := V) u).filter_mono (le_of_eq (congrArg ae hvol.symm))
    have h2 : (K_R (ofSmoothCompact u) : E_d → ℝ) =ᵐ[(volume : Measure E_d)]
        (Metric.ball (0 : E_d) R).indicator (u : E_d → ℝ) := by
      have h0 := (hK_R (ofSmoothCompact u)).filter_mono (le_of_eq (congrArg ae hvol.symm))
      filter_upwards [h0, h1] with y hy1 hy2
      rw [hy1]
      by_cases hyB : y ∈ Metric.ball (0 : E_d) R <;> simp [hyB, hy2]
    have hsub := (Lp.coeFn_sub (toL2 (V := V) (ofSmoothCompact u))
      (K_R (ofSmoothCompact u))).filter_mono (le_of_eq (congrArg ae hvol.symm))
    filter_upwards [hsub, h1, h2] with y hy0 hy1 hy2
    change g y = _ at hy0
    rw [hy0, Pi.sub_apply, hy1, hy2]
    by_cases hyB : y ∈ Metric.ball (0 : E_d) R <;> simp [hyB]
  rw [hinner, ← integral_indicator measurableSet_ball.compl]
  refine integral_congr_ae (hae_sub.mono fun y hy ↦ ?_)
  dsimp only
  rw [hy]
  by_cases hyB : y ∈ (Metric.ball (0 : E_d) R)ᶜ <;> simp [hyB]

/-- **Benci--Fortunato exterior `L²` tail estimate**: on `ℝ^d` (`d ≥ 3`), if `∫_{B(x,1)} V⁻¹ → 0`
as `‖x‖ → ∞`, then for every `ε > 0` there exists `R > 0` such that any continuous linear operator
agreeing with `(Metric.ball 0 R).indicator (toL2 w)` satisfies `‖toL2 w - K_R w‖ ≤ ε * ‖w‖`. -/
theorem euclidean_benciFortunato_exterior_tail {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    [hV : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    (hBF : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y in Metric.ball x 1, (V y)⁻¹)
      (Filter.comap norm atTop) (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ (K_R : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V →L[ℝ]
          Lp ℝ 2 (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))),
        (∀ w, (K_R w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ
            (Fin d)) (EuclideanSpace ℝ (Fin d))]
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R).indicator (toL2 w)) →
        ∀ w, ‖toL2 w - K_R w‖ ≤ ε * ‖w‖ := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hvol : riemannianVolume 𝓘(ℝ, E_d) E_d = (volume : Measure E_d) :=
    riemannianVolume_euclidean_eq_volume
  obtain ⟨v₀, hv₀, hlb⟩ := hV.exists_lower_bound
  have hlb_vol : ∀ᵐ y ∂(volume : Measure E_d), v₀ ≤ V y :=
    hlb.filter_mono (le_of_eq (congrArg ae hvol.symm))
  let Vpos : E_d → ℝ := fun y ↦ max v₀ (V y)
  have hVpos_lb : ∀ y, v₀ ≤ Vpos y := fun y ↦ le_max_left _ _
  have hVeq : Vpos =ᵐ[(volume : Measure E_d)] V := hlb_vol.mono fun y hy ↦ max_eq_right hy
  obtain ⟨Mχ, _, hχ_bd⟩ := exists_bound_fderiv_unitBump d
  let C_S : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E_d) 2 : ℝ)
  let C₁ : ℝ := max 2 (2 * Mχ ^ 2 * v₀⁻¹)
  let C' : ℝ := (C_S ^ 2 * C₁) ^ ((d : ℝ) / ((d : ℝ) + 2))
  intro ε hε
  let α : ℝ := 2 / ((d : ℝ) + 2)
  let denom : ℝ := C' * (2 * (d : ℝ) + 1) ^ d + 1
  have hdenom_pos : 0 < denom := by positivity
  let δ : ℝ := (ε ^ 2 / denom) ^ (((d : ℝ) + 2) / 2)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hε) hdenom_pos) _
  have hδ_pow : δ ^ α = ε ^ 2 / denom := by
    rw [← Real.rpow_mul (div_nonneg (sq_nonneg _) hdenom_pos.le)]
    have h1 : (((d : ℝ) + 2) / 2) * α = 1 := by simp only [α]; field_simp
    rw [h1, Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (eventually_comap.1 (Metric.tendsto_nhds.1 hBF δ hδ_pos))
  refine ⟨max 2 (R₀ + 1), by positivity, fun K_R hK_R w ↦ ?_⟩
  let R := max 2 (R₀ + 1)
  have hV_ball : ∀ z : Fin d → ℤ, R - 1 / 2 < ‖latticeCenter d z‖ →
      ∫ y in Metric.ball (latticeCenter d z) 1, (Vpos y)⁻¹ ∂(volume : Measure E_d) ≤ δ := by
    intro z hz
    have hR₀_le : R₀ ≤ ‖latticeCenter d z‖ := by
      have : R₀ + 1 ≤ R := le_max_right _ _
      linarith
    have heq_int : ∫ y in Metric.ball (latticeCenter d z) 1, (Vpos y)⁻¹ =
        ∫ y in Metric.ball (latticeCenter d z) 1, (V y)⁻¹ := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hVeq] with y hy _
      rw [hy]
    rw [heq_int]
    have hdist := hR₀ ‖latticeCenter d z‖ hR₀_le (latticeCenter d z) rfl
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist
    exact hdist.2.le
  have hsmooth : ∀ u : SmoothCompactFun 𝓘(ℝ, E_d) E_d,
      ‖toL2 (V := V) (ofSmoothCompact u) - K_R (ofSmoothCompact u)‖ ≤
        ε * ‖ofSmoothCompact (V := V) u‖ := fun u ↦ by
    have htail :=
      benciFortunato_smooth_tail_bound hd hv₀ hVpos_lb hVeq hχ_bd u hδ_pos.le hV_ball
    have hsq : ‖toL2 (V := V) (ofSmoothCompact u) - K_R (ofSmoothCompact u)‖ ^ 2 ≤
        (ε * ‖ofSmoothCompact (V := V) u‖) ^ 2 := by
      rw [l2_sub_indicator_norm_sq K_R hK_R u]
      refine htail.trans ?_
      rw [show δ ^ α * C' * (2 * (d : ℝ) + 1) ^ d * ‖ofSmoothCompact (V := V) u‖ ^ 2 =
          (δ ^ α * (C' * (2 * (d : ℝ) + 1) ^ d)) * ‖ofSmoothCompact (V := V) u‖ ^ 2 by ring,
        show (ε * ‖ofSmoothCompact (V := V) u‖) ^ 2 =
          ε ^ 2 * ‖ofSmoothCompact (V := V) u‖ ^ 2 by ring]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hδ_pow, div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
      have hle_den : C' * (2 * (d : ℝ) + 1) ^ d ≤ denom := by simp [denom]
      exact mul_le_mul_of_nonneg_left hle_den (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε.le (norm_nonneg _))).1 hsq
  exact induction_on w
    (isClosed_le (toL2 - K_R).continuous.norm (continuous_const.mul continuous_norm)) hsmooth

/-- **Benci--Fortunato compactness theorem**: on `ℝ^d` (`d ≥ 3`), if `V` is an admissible
potential satisfying `∫_{B(x,1)} V⁻¹ → 0` as `‖x‖ → ∞`, then the canonical embedding
`toL2 : WeightedSobolevH1 𝓘(ℝ, ℝ^d) ℝ^d V →L[ℝ] L²(ℝ^d)` is a compact linear operator. -/
theorem isCompactOperator_toL2_benciFortunato {d : ℕ} (hd : 3 ≤ d)
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin d))
      (fun x : EuclideanSpace ℝ (Fin d) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    [IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) V]
    (hBF : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ∫ y in Metric.ball x 1, (V y)⁻¹)
      (Filter.comap norm atTop) (𝓝 0)) :
    IsCompactOperator (toL2 (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (M := EuclideanSpace ℝ (Fin d)) (V := V)) := by
  let E_d := EuclideanSpace ℝ (Fin d)
  have hstep : ∀ n : ℕ, ∃ K : WeightedSobolevH1 𝓘(ℝ, E_d) E_d V →L[ℝ]
      Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E_d) E_d),
      IsCompactOperator K ∧ ‖toL2 (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        (M := EuclideanSpace ℝ (Fin d)) (V := V) - K‖ ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨R, _, hR⟩ := euclidean_benciFortunato_exterior_tail hd hBF _ hε
    obtain ⟨K, hKc, hKind⟩ := isCompactOperator_indicator_ball_toL2_euclidean V R
    refine ⟨K, hKc, ContinuousLinearMap.opNorm_le_bound _ hε.le fun w ↦ hR K hKind w⟩
  choose K hKc hKnorm using hstep
  refine isCompactOperator_of_tendsto (l := atTop) ?_ (Filter.Eventually.of_forall hKc)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [norm_sub_rev (K n)]
  exact hKnorm n

/-- Concrete witness for the Benci--Fortunato compactness theorem in dimension `3` with the
harmonic-oscillator potential `V(x) = ‖x‖² + 1`. -/
theorem isCompactOperator_toL2_harmonic_three_witness :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
        fun _ _ _ ↦ rfl⟩⟩
    let _ : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) (fun x ↦ ‖x‖ ^ 2 + 1) :=
      IsAdmissiblePotential.of_continuous ((continuous_norm.pow 2).add continuous_const)
        ⟨1, zero_lt_one, fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)⟩
    IsCompactOperator (toL2 (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (M := EuclideanSpace ℝ (Fin 3)) (V := fun x ↦ ‖x‖ ^ 2 + 1)) := by
  let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
    ⟨⟨_, (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin 3))).contMDiff.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let _ : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (fun x ↦ ‖x‖ ^ 2 + 1) :=
    IsAdmissiblePotential.of_continuous ((continuous_norm.pow 2).add continuous_const)
      ⟨1, zero_lt_one, fun _ ↦ le_add_of_nonneg_left (sq_nonneg _)⟩
  let E₃ := EuclideanSpace ℝ (Fin 3)
  let V : E₃ → ℝ := fun x ↦ ‖x‖ ^ 2 + 1
  have hBF : Tendsto (fun x : E₃ ↦ ∫ y in Metric.ball x 1, (V y)⁻¹)
      (Filter.comap norm atTop) (𝓝 0) := by
    let vol₁ : ℝ := (volume : Measure E₃).real (Metric.ball (0 : E₃) 1)
    have hlim : Tendsto (fun x : E₃ ↦ ((‖x‖ - 1) ^ 2 + 1)⁻¹ * vol₁)
        (Filter.comap norm atTop) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ ((r - 1) ^ 2 + 1)⁻¹ * vol₁) atTop (𝓝 0) := by
        have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop := by
          simpa only [sub_eq_add_neg, id_eq] using
            (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_add
              (tendsto_const_nhds (x := (-1 : ℝ)))
        have hsq : Tendsto (fun r : ℝ ↦ (r - 1) ^ 2 + 1) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero |>.comp hsub).atTop_add tendsto_const_nhds
        simpa only [Pi.inv_apply, zero_mul] using hsq.inv_tendsto_atTop.mul_const vol₁
      exact h1.comp tendsto_comap
    refine squeeze_zero' (Filter.Eventually.of_forall fun x ↦ ?_) ?_ hlim
    · exact setIntegral_nonneg measurableSet_ball fun y _ ↦
        inv_nonneg.2 (by positivity : 0 ≤ ‖y‖ ^ 2 + 1)
    · refine eventually_comap.2 (eventually_atTop.2 ⟨1, fun r hr x hx ↦ ?_⟩)
      rw [← hx] at hr
      have hx1 : 1 ≤ ‖x‖ := le_trans (by norm_num) hr
      have hV_cont : Continuous (fun y : E₃ ↦ (V y)⁻¹) :=
        ((continuous_norm.pow 2).add continuous_const).inv₀
          (fun y : E₃ ↦ ne_of_gt (by positivity : 0 < ‖y‖ ^ 2 + 1))
      have hint_V : IntegrableOn (fun y ↦ (V y)⁻¹) (Metric.ball x 1) (volume : Measure E₃) :=
        hV_cont.continuousOn.integrableOn_compact
          (isCompact_closedBall x 1) |>.mono_set Metric.ball_subset_closedBall
      have hint_c : IntegrableOn (fun _ : E₃ ↦ ((‖x‖ - 1) ^ 2 + 1)⁻¹) (Metric.ball x 1)
          (volume : Measure E₃) :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hle_int : ∫ y in Metric.ball x 1, (V y)⁻¹ ≤
          ∫ _ in Metric.ball x 1, ((‖x‖ - 1) ^ 2 + 1)⁻¹ := by
        refine setIntegral_mono_on hint_V hint_c measurableSet_ball fun y hy ↦ ?_
        have hy_dist : ‖x‖ - 1 ≤ ‖y‖ := by
          have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          have hxy : ‖x - y‖ < 1 := by
            simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hy
          linarith
        have hsq : (‖x‖ - 1) ^ 2 + 1 ≤ V y := by
          dsimp only [V]
          have := pow_le_pow_left₀ (sub_nonneg.2 hx1) hy_dist 2
          linarith
        exact inv_anti₀ (by positivity) hsq
      refine hle_int.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
        Measure.addHaar_ball_center (μ := (volume : Measure E₃)) x 1, ← measureReal_def]
  exact isCompactOperator_toL2_benciFortunato (d := 3) (by norm_num) hBF

end BenciFortunato

end PaperLib.RiemannianSobolev
end
