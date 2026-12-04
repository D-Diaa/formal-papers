/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Lp

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.WeightL2Isometry
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Exponentially Weighted Bochner $L^2$ Spaces $L_{2,\rho}(\mathbb{R}; H)$

This module constructs the exponentially weighted Hilbert space
$L_{2,\rho}(\mathbb{R}; H) := L^2(\mathbb{R}, e^{-2\rho t}\,\mathrm{d}t; H)$ for arbitrary
real weight parameter $\rho \in \mathbb{R}$ and arbitrary real Hilbert space $H$ (without any
finite-dimensionality or separability assumptions), proved under standard Lean axioms:

1. **Weighted Lebesgue measure**: `expWeight ρ t = Real.exp (-2 * ρ * t)` and
   `expWeightMeasure ρ = volume.withDensity (ENNReal.ofReal ∘ expWeight ρ)`, with
   `IsFiniteMeasureOnCompacts`, `SigmaFinite`, `IsOpenPosMeasure`, and mutual absolute
   continuity with Lebesgue measure `volume`.
2. **Canonical Bochner $L^2$ carrier & unitary equivalence**:
   `WeightedL2 ρ H := Lp H 2 (expWeightMeasure ρ)`, together with the isometric isomorphism
   `weightedL2ToUnweighted ρ H : WeightedL2 ρ H ≃ₗᵢ[ℝ] Lp H 2 volume` multiplying by
   $t \mapsto e^{-\rho t}$.
3. **Test-function density & elementary tensor density**: `testFunWeightedL2 ρ H` embeds
   $\mathcal{D}(\mathbb{R}; H)$ with dense range in `WeightedL2 ρ H`, and when $D \subseteq H$ is
   a dense submodule, the linear span `elementaryTestSubmodule ρ D` of functions
   $t \mapsto \varphi(t) x$ ($\varphi \in \mathcal{D}(\mathbb{R}; \mathbb{R})$, $x \in D$) is
   dense in `WeightedL2 ρ H`.

## Main definitions

* `PaperLib.WeightedEvolution.expWeight`, `PaperLib.WeightedEvolution.expWeightMeasure`,
  `PaperLib.WeightedEvolution.WeightedL2`, `PaperLib.WeightedEvolution.weightedL2ToUnweighted`,
  `PaperLib.WeightedEvolution.testFunWeightedL2`, `PaperLib.WeightedEvolution.tensorTestFun`,
  `PaperLib.WeightedEvolution.elementaryTestSubmodule`.

## Main results

* `PaperLib.WeightedEvolution.expWeight_def`, `PaperLib.WeightedEvolution.expWeight_pos`,
  `PaperLib.WeightedEvolution.continuous_expWeight`,
  `PaperLib.WeightedEvolution.measurable_expWeight`, `PaperLib.WeightedEvolution.sqrt_expWeight`,
  `PaperLib.WeightedEvolution.inv_sqrt_expWeight`,
  `PaperLib.WeightedEvolution.expWeightMeasure_def`,
  `PaperLib.WeightedEvolution.expWeightMeasure_absolutelyContinuous_volume`,
  `PaperLib.WeightedEvolution.volume_absolutelyContinuous_expWeightMeasure`,
  `PaperLib.WeightedEvolution.coeFn_weightedL2ToUnweighted`,
  `PaperLib.WeightedEvolution.coeFn_weightedL2ToUnweighted_symm`,
  `PaperLib.WeightedEvolution.locallyIntegrable_of_memLp_expWeightMeasure`,
  `PaperLib.WeightedEvolution.WeightedL2.inner_eq_integral_volume`.
* `PaperLib.WeightedEvolution.coeFn_testFunWeightedL2`,
  `PaperLib.WeightedEvolution.tensorTestFun_apply`,
  `PaperLib.WeightedEvolution.contDiff_exp_mul`,
  `PaperLib.WeightedEvolution.denseRange_testFunWeightedL2`,
  `PaperLib.WeightedEvolution.testFunWeightedL2_tensor_mem`,
  `PaperLib.WeightedEvolution.elementaryTestSubmodule_le_iff`,
  `PaperLib.WeightedEvolution.dense_elementaryTestSubmodule`.

## References

* R. Picard, *A structural observation for linear material laws in classical mathematical physics*,
  Math. Methods Appl. Sci. **32** (2009), no. 14, 1768–1803, `doi:10.1002/mma.1110`.
* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Springer, 2000, `doi:10.1007/b97696`.
* J. Prüss, *Evolutionary Integral Equations and Applications*, Birkhäuser, 1993,
  `doi:10.1007/978-3-0348-8570-6`.
* T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, `doi:10.1007/978-3-319-48520-1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ContDiff ENNReal NNReal InnerProductSpace Distributions Topology

namespace PaperLib.WeightedEvolution

section MeasureAndIsometry

/-- Exponential weight `t ↦ exp (-2 * ρ * t)` defining the measure `exp (-2 ρ t) dt`. -/
@[expose]
def expWeight (ρ t : ℝ) : ℝ := Real.exp (-2 * ρ * t)

/-- Definitional unfolding of `PaperLib.WeightedEvolution.expWeight`. -/
theorem expWeight_def (ρ t : ℝ) : expWeight ρ t = Real.exp (-2 * ρ * t) := rfl

/-- The exponential weight is strictly positive everywhere. -/
theorem expWeight_pos (ρ t : ℝ) : 0 < expWeight ρ t := Real.exp_pos _

/-- Continuity of `expWeight ρ`. -/
@[fun_prop]
theorem continuous_expWeight (ρ : ℝ) : Continuous (expWeight ρ) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

/-- Measurability of `expWeight ρ`. -/
@[fun_prop]
theorem measurable_expWeight (ρ : ℝ) : Measurable (expWeight ρ) :=
  (continuous_expWeight ρ).measurable

/-- Square root identity `√(exp (-2 * ρ * t)) = exp (-ρ * t)`. -/
@[simp]
theorem sqrt_expWeight (ρ t : ℝ) : √(expWeight ρ t) = Real.exp (-ρ * t) := by
  rw [expWeight_def, show -2 * ρ * t = (-ρ * t) + (-ρ * t) by ring, Real.exp_add,
    ← sq, Real.sqrt_sq (Real.exp_pos _).le]

/-- Reciprocal square root identity `(√(exp (-2 * ρ * t)))⁻¹ = exp (ρ * t)`. -/
theorem inv_sqrt_expWeight (ρ t : ℝ) : (√(expWeight ρ t))⁻¹ = Real.exp (ρ * t) := by
  rw [sqrt_expWeight, ← Real.exp_neg, neg_mul, neg_neg]

/-- The exponentially weighted Lebesgue measure `exp (-2 * ρ * t) dt` on `ℝ`. -/
@[expose]
def expWeightMeasure (ρ : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (expWeight ρ t)

/-- Definitional unfolding of `PaperLib.WeightedEvolution.expWeightMeasure`. -/
theorem expWeightMeasure_def (ρ : ℝ) :
    expWeightMeasure ρ = volume.withDensity fun t ↦ ENNReal.ofReal (expWeight ρ t) := rfl

/-- `expWeightMeasure ρ` is absolutely continuous with respect to `volume`. -/
theorem expWeightMeasure_absolutelyContinuous_volume (ρ : ℝ) :
    expWeightMeasure ρ ≪ volume :=
  withDensity_absolutelyContinuous _ _

/-- `volume` is absolutely continuous with respect to `expWeightMeasure ρ`. -/
theorem volume_absolutelyContinuous_expWeightMeasure (ρ : ℝ) :
    volume ≪ expWeightMeasure ρ :=
  absolutelyContinuous_withDensity_ofReal (measurable_expWeight ρ).aemeasurable
    (Eventually.of_forall fun t ↦ expWeight_pos ρ t)

/-- `expWeightMeasure ρ` assigns finite measure to compact subsets of `ℝ`. -/
instance instIsFiniteMeasureOnCompacts_expWeightMeasure (ρ : ℝ) :
    IsFiniteMeasureOnCompacts (expWeightMeasure ρ) := by
  refine ⟨fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne (continuous_expWeight ρ).continuousOn
  have hle : ∀ t ∈ K, ENNReal.ofReal (expWeight ρ t) ≤ ENNReal.ofReal (expWeight ρ x₀) :=
    fun t ht ↦ ENNReal.ofReal_le_ofReal (hx₀ ht)
  rw [expWeightMeasure_def, withDensity_apply _ hK.measurableSet]
  calc ∫⁻ t in K, ENNReal.ofReal (expWeight ρ t) ∂volume
      ≤ ∫⁻ _ in K, ENNReal.ofReal (expWeight ρ x₀) ∂volume := setLIntegral_mono'
        hK.measurableSet hle
    _ = ENNReal.ofReal (expWeight ρ x₀) * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- `expWeightMeasure ρ` is σ-finite on `ℝ`. -/
instance instSigmaFinite_expWeightMeasure (ρ : ℝ) : SigmaFinite (expWeightMeasure ρ) :=
  inferInstance

/-- `expWeightMeasure ρ` is positive on nonempty open subsets of `ℝ`. -/
instance instIsOpenPosMeasure_expWeightMeasure (ρ : ℝ) :
    (expWeightMeasure ρ).IsOpenPosMeasure := by
  refine ⟨fun U hU hne h0 ↦ ?_⟩
  have hvol : volume U = 0 := volume_absolutelyContinuous_expWeightMeasure ρ h0
  exact (hU.measure_pos volume hne).ne' hvol

/-- The exponentially weighted Bochner Hilbert space `L_{2,ρ}(ℝ; H)`. -/
abbrev WeightedL2 (ρ : ℝ) (H : Type*) [NormedAddCommGroup H] : Type _ :=
  Lp H 2 (expWeightMeasure ρ)

/-- The canonical linear isometric equivalence `U_ρ : L_{2,ρ}(ℝ; H) ≃ₗᵢ[ℝ] L²(ℝ; H)`
given pointwise by `(U_ρ f)(t) = exp (-ρ t) • f(t)`. -/
def weightedL2ToUnweighted (ρ : ℝ) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    WeightedL2 ρ H ≃ₗᵢ[ℝ] Lp H 2 (volume : Measure ℝ) := by
  change Lp H 2 ((volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal (expWeight ρ t)) ≃ₗᵢ[ℝ]
    Lp H 2 (volume : Measure ℝ)
  exact TauCeti.weightL2Isometry ℝ (volume : Measure ℝ) (expWeight ρ)
    (Eventually.of_forall (expWeight_pos ρ)) (measurable_expWeight ρ).aemeasurable

/-- Pointwise a.e. action of `weightedL2ToUnweighted` with respect to `volume`. -/
theorem coeFn_weightedL2ToUnweighted (ρ : ℝ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f : WeightedL2 ρ H) :
    (weightedL2ToUnweighted ρ H f : ℝ → H) =ᵐ[volume]
      fun t ↦ Real.exp (-ρ * t) • (f : ℝ → H) t := by
  let f' : Lp H 2 ((volume : Measure ℝ).withDensity fun t ↦ ENNReal.ofReal (expWeight ρ t)) := f
  have h := TauCeti.coeFn_weightL2Isometry ℝ (volume : Measure ℝ) (expWeight ρ)
    (Eventually.of_forall (expWeight_pos ρ)) (measurable_expWeight ρ).aemeasurable f'
  filter_upwards [h] with t ht
  rw [show (weightedL2ToUnweighted ρ H f : ℝ → H) =
      (TauCeti.weightL2Isometry ℝ (volume : Measure ℝ) (expWeight ρ)
        (Eventually.of_forall (expWeight_pos ρ)) (measurable_expWeight ρ).aemeasurable f' :
        ℝ → H) from rfl,
    ht, sqrt_expWeight]
  rfl

/-- Pointwise a.e. action of `weightedL2ToUnweighted.symm` with respect to `volume`. -/
theorem coeFn_weightedL2ToUnweighted_symm (ρ : ℝ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : Lp H 2 (volume : Measure ℝ)) :
    ((weightedL2ToUnweighted ρ H).symm g : ℝ → H) =ᵐ[volume]
      fun t ↦ Real.exp (ρ * t) • (g : ℝ → H) t := by
  have h := TauCeti.coeFn_weightL2Isometry_symm ℝ (volume : Measure ℝ) (expWeight ρ)
    (Eventually.of_forall (expWeight_pos ρ)) (measurable_expWeight ρ).aemeasurable g
  filter_upwards [h] with t ht
  rw [show ((weightedL2ToUnweighted ρ H).symm g : ℝ → H) =
      ((TauCeti.weightL2Isometry ℝ (volume : Measure ℝ) (expWeight ρ)
        (Eventually.of_forall (expWeight_pos ρ))
        (measurable_expWeight ρ).aemeasurable).symm g : ℝ → H) from rfl,
    ht, inv_sqrt_expWeight]

/-- Every function in `L_{2,ρ}(ℝ; H)` is locally integrable with respect to `volume`. -/
theorem locallyIntegrable_of_memLp_expWeightMeasure (ρ : ℝ) {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {u : ℝ → H}
    (hu : MemLp u 2 (expWeightMeasure ρ)) :
    LocallyIntegrable u volume := by
  let huLp : WeightedL2 ρ H := hu.toLp u
  have huae : u =ᵐ[volume] (huLp : ℝ → H) :=
    (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (hu.coeFn_toLp).symm
  have hg_loc : LocallyIntegrable (weightedL2ToUnweighted ρ H huLp : ℝ → H) volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  have hprod : LocallyIntegrable
      (fun t ↦ Real.exp (ρ * t) • (weightedL2ToUnweighted ρ H huLp : ℝ → H) t) volume :=
    hg_loc.continuous_smul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  refine hprod.congr ?_
  filter_upwards [coeFn_weightedL2ToUnweighted ρ huLp, huae] with t ht htu
  rw [htu, ht, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]

/-- Inner product in `WeightedL2 ρ H` expressed as a weighted Lebesgue integral. -/
theorem WeightedL2.inner_eq_integral_volume {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (f g : WeightedL2 ρ H) :
    ⟪f, g⟫_ℝ = ∫ t : ℝ, Real.exp (-2 * ρ * t) * ⟪f t, g t⟫_ℝ ∂volume := by
  rw [← (weightedL2ToUnweighted ρ H).inner_map_map f g, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_weightedL2ToUnweighted ρ f, coeFn_weightedL2ToUnweighted ρ g]
    with t hf hg
  rw [hf, hg, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

end MeasureAndIsometry

section TestFunctionDensity

/-- Continuous embedding of `H`-valued test functions `𝓓(⊤, H)` into `WeightedL2 ρ H`. -/
def testFunWeightedL2 (ρ : ℝ) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    𝓓((⊤ : Opens ℝ), H) →L[ℝ] WeightedL2 ρ H :=
  TestFunction.ambientToLp 2 (expWeightMeasure ρ)

/-- Pointwise a.e. action of `testFunWeightedL2 ρ H` with respect to `volume`. -/
theorem coeFn_testFunWeightedL2 (ρ : ℝ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : 𝓓((⊤ : Opens ℝ), H)) :
    (testFunWeightedL2 ρ H φ : ℝ → H) =ᵐ[volume] φ :=
  (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (TestFunction.coeFn_ambientToLp φ)

/-- Elementary rank-one test function `t ↦ φ t • x` in `𝓓(⊤, H)` for `φ : 𝓓(⊤, ℝ)` and
`x : H`. -/
@[expose]
def tensorTestFun {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : H) : 𝓓((⊤ : Opens ℝ), H) :=
  TestFunction.postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ x) φ

/-- Pointwise formula for `tensorTestFun`. -/
@[simp]
theorem tensorTestFun_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : H) (t : ℝ) :
    tensorTestFun φ x t = φ t • x := rfl

/-- Exponential factor `t ↦ exp (c * t)` is `C^∞` on `ℝ`. -/
theorem contDiff_exp_mul (c : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun t : ℝ ↦ Real.exp (c * t)) :=
  (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top

private theorem denseRange_ambientToLp_volume {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] :
    DenseRange (TestFunction.ambientToLp 2 (volume : Measure ℝ) :
      𝓓((⊤ : Opens ℝ), F) →L[ℝ] Lp F 2 volume) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  have heps : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (by linarith)
  obtain ⟨g, hgc, hfg, hg, _⟩ :=
    (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) heps.ne'
  let K : Set ℝ := tsupport g
  have hK : IsCompact K := hgc.isCompact
  let K' : Set ℝ := cthickening 1 K
  have hK' : IsCompact K' := hK.cthickening
  let V : ℝ := (volume K' ^ (1 / (2 : ℝ))).toReal
  have hK'_ne : volume K' ≠ ⊤ := hK'.measure_ne_top
  obtain ⟨η, hη, _⟩ : ∃ η : ℝ, 0 < η ∧ η * V < ε / 2 := by
    refine ⟨(ε / 4) / (V + 1), by positivity, ?_⟩
    have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
    calc ((ε / 4) / (V + 1)) * V < ((ε / 4) / (V + 1)) * (V + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one V) (by positivity)
      _ = ε / 4 := div_mul_cancel₀ _ (by linarith)
      _ < ε / 2 := by linarith
  obtain ⟨φ, hφ_supp, hφ_dist⟩ :=
    hg.exists_testFunction_dist_le (Ω := (⊤ : Opens ℝ)) hK Subset.rfl one_pos
      (subset_univ _) hη
  refine ⟨TestFunction.ambientToLp 2 volume φ, mem_range_self φ, ?_⟩
  rw [dist_eq_norm]
  have hdiff : ‖f - TestFunction.ambientToLp 2 volume φ‖ₑ ≤
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (η * V) := by
    have hmem_g : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
    have hmem_φ : MemLp (φ : ℝ → F) 2 volume :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have h1 : eLpNorm (fun t ↦ (f : ℝ → F) t - g t) 2 volume ≤ ENNReal.ofReal (ε / 2) := hfg
    have h2 : eLpNorm (fun t ↦ g t - φ t) 2 volume ≤ ENNReal.ofReal (η * V) := by
      have hpt : ∀ t, ‖g t - φ t‖ ≤ ‖K'.indicator (fun _ ↦ η) t‖ := by
        intro t
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hη.le) t)]
        by_cases ht : t ∈ K'
        · rw [indicator_of_mem ht, ← dist_eq_norm, dist_comm]
          exact hφ_dist t
        · have hg0 : g t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
            ht (self_subset_cthickening K h)
          have hφ0 : φ t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ ht (hφ_supp h)
          simp [ht, hg0, hφ0]
      calc eLpNorm (fun t ↦ g t - φ t) 2 volume
          ≤ eLpNorm (K'.indicator fun _ : ℝ ↦ η) 2 volume :=
            eLpNorm_mono (hmem_g.aestronglyMeasurable.sub hmem_φ.aestronglyMeasurable) hpt
        _ = ‖η‖ₑ * volume K' ^ (1 / (2 : ℝ)) := by
            have hK'm : NullMeasurableSet K' volume :=
              (isClosed_cthickening : IsClosed K').measurableSet.nullMeasurableSet
            simpa only [ENNReal.toReal_ofNat] using
              eLpNorm_indicator_const hK'm
                (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        _ = ENNReal.ofReal η * ENNReal.ofReal V := by
            rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hη, ENNReal.ofReal_toReal
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) hK'_ne)]
        _ = ENNReal.ofReal (η * V) := (ENNReal.ofReal_mul hη.le).symm
    have hae_sub : (↑(f - TestFunction.ambientToLp 2 volume φ) : ℝ → F) =ᵐ[volume]
        fun t ↦ ((f : ℝ → F) t - g t) + (g t - φ t) := by
      filter_upwards [Lp.coeFn_sub f (TestFunction.ambientToLp 2 volume φ),
        TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) φ] with t hsub hφ
      rw [hsub, Pi.sub_apply, hφ]
      abel
    rw [MeasureTheory.Lp.eNorm_def, eLpNorm_congr_ae hae_sub]
    have hadd := eLpNorm_add_le (μ := volume) (p := 2) (f := fun t ↦ (f : ℝ → F) t - g t)
      (g := fun t ↦ g t - φ t) (by norm_num)
    exact hadd.trans (add_le_add h1 h2)
  have hreal : ‖f - TestFunction.ambientToLp 2 volume φ‖ ≤ ε / 2 + η * V := by
    rw [← toReal_eNorm]
    calc ‖f - TestFunction.ambientToLp 2 volume φ‖ₑ.toReal
        ≤ (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (η * V)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hdiff
      _ = ε / 2 + η * V := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (mul_nonneg hη.le
              ENNReal.toReal_nonneg)]
  linarith

private theorem weightedL2ToUnweighted_testFun_eq (ρ : ℝ) {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (φ : 𝓓((⊤ : Opens ℝ), H)) :
    weightedL2ToUnweighted ρ H (testFunWeightedL2 ρ H φ) =
      TestFunction.ambientToLp 2 volume
        (TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ) := by
  apply Lp.ext
  filter_upwards [coeFn_weightedL2ToUnweighted ρ (testFunWeightedL2 ρ H φ),
    coeFn_testFunWeightedL2 ρ φ,
    TestFunction.coeFn_ambientToLp (p := 2) (ν := volume)
      (TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ)] with t h1 h2 h3
  rw [h1, h2, h3, TestFunction.smulLeftCLM_apply]

/-- Compactly supported smooth functions `𝓓(⊤, H)` embed densely into `WeightedL2 ρ H`. -/
theorem denseRange_testFunWeightedL2 (ρ : ℝ) (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℝ H] [CompleteSpace H] :
    DenseRange (testFunWeightedL2 ρ H) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨ψ, rfl⟩, hψ_dist⟩ := Metric.mem_closure_iff.mp
    (denseRange_ambientToLp_volume (weightedL2ToUnweighted ρ H f)) ε hε
  let φ : 𝓓((⊤ : Opens ℝ), H) := TestFunction.smulLeftCLM (contDiff_exp_mul ρ) ψ
  have hcomp : TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ = ψ := by
    ext t
    simp only [φ, TestFunction.smulLeftCLM_apply, smul_smul, ← Real.exp_add, neg_mul,
      neg_add_cancel, Real.exp_zero, one_smul]
  refine ⟨testFunWeightedL2 ρ H φ, mem_range_self φ, ?_⟩
  rw [dist_eq_norm, ← (weightedL2ToUnweighted ρ H).norm_map (f - testFunWeightedL2 ρ H φ),
    map_sub, weightedL2ToUnweighted_testFun_eq, hcomp, ← dist_eq_norm]
  exact hψ_dist

/-- Submodule of `WeightedL2 ρ H` spanned by elementary tensor test functions `t ↦ φ(t) • x`
with `φ : 𝓓(⊤, ℝ)` and `x ∈ D`. -/
def elementaryTestSubmodule (ρ : ℝ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Submodule ℝ H) : Submodule ℝ (WeightedL2 ρ H) :=
  Submodule.span ℝ
    { u : WeightedL2 ρ H | ∃ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : D),
      u = testFunWeightedL2 ρ H (tensorTestFun φ (x : H)) }

/-- A generator `testFunWeightedL2 ρ H (tensorTestFun φ x)` lies in `elementaryTestSubmodule ρ D`
whenever `x ∈ D`. -/
theorem testFunWeightedL2_tensor_mem (ρ : ℝ) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Submodule ℝ H} (φ : 𝓓((⊤ : Opens ℝ), ℝ)) {x : H} (hx : x ∈ D) :
    testFunWeightedL2 ρ H (tensorTestFun φ x) ∈ elementaryTestSubmodule ρ D :=
  Submodule.subset_span ⟨φ, ⟨x, hx⟩, rfl⟩

/-- A submodule contains `elementaryTestSubmodule ρ D` iff it contains every elementary tensor
`testFunWeightedL2 ρ H (tensorTestFun φ (x : H))` (`φ : 𝓓(⊤, ℝ)`, `x ∈ D`). -/
theorem elementaryTestSubmodule_le_iff {ρ : ℝ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {D : Submodule ℝ H} {S : Submodule ℝ (WeightedL2 ρ H)} :
    elementaryTestSubmodule ρ D ≤ S ↔
      ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : D),
        testFunWeightedL2 ρ H (tensorTestFun φ (x : H)) ∈ S :=
  Submodule.span_le.trans ⟨fun h φ x ↦ h ⟨φ, x, rfl⟩, by rintro h _ ⟨φ, x, rfl⟩; exact h φ x⟩

private theorem indicatorConstLp_mem_closure_elementary_volume {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {D : Submodule ℝ H}
    (hD : Dense (D : Set H)) {s : Set ℝ} (hs : MeasurableSet s) (hμs : volume s < ⊤) (c : H) :
    indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne c ∈
      _root_.closure (Submodule.span ℝ
        { g : Lp H 2 volume | ∃ (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : D),
          g = TestFunction.ambientToLp 2 volume (tensorTestFun ψ (x : H)) } :
          Set (Lp H 2 volume)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let M : ℝ := volume.real s ^ (1 / (2 : ℝ))
  obtain ⟨x, hxD, hx_dist⟩ :=
    Metric.mem_closure_iff.mp (hD.closure_eq ▸ Set.mem_univ c) ((ε / 2) / (M + 1)) (by positivity)
  have hnorm_cx : ‖indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne c -
      indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x‖ < ε / 2 := by
    have hsub : indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne c -
        indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x =
        indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne (c - x) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hs hμs.ne c)
        (indicatorConstLp 2 hs hμs.ne x),
        (indicatorConstLp_coeFn : (indicatorConstLp 2 hs hμs.ne c : ℝ → H) =ᵐ[volume] _),
        (indicatorConstLp_coeFn : (indicatorConstLp 2 hs hμs.ne x : ℝ → H) =ᵐ[volume] _),
        (indicatorConstLp_coeFn : (indicatorConstLp 2 hs hμs.ne (c - x) : ℝ → H) =ᵐ[volume] _)]
        with t h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]
      by_cases ht : t ∈ s <;> simp [ht]
    rw [hsub, norm_indicatorConstLp (by norm_num) (by norm_num), ENNReal.toReal_ofNat,
      ← dist_eq_norm]
    calc dist c x * M ≤ dist c x * (M + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < ((ε / 2) / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right hx_dist (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  obtain ⟨_, ⟨ψ, rfl⟩, hψ_dist⟩ := Metric.mem_closure_iff.mp
    (denseRange_ambientToLp_volume (indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne (1 : ℝ)))
    ((ε / 2) / (‖x‖ + 1)) (by positivity)
  have hnorm_xψ : ‖TestFunction.ambientToLp 2 volume (tensorTestFun ψ x) -
      indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x‖ < ε / 2 := by
    have hpt : ∀ᵐ t ∂volume,
        ‖(TestFunction.ambientToLp 2 volume (tensorTestFun ψ x) -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x) t‖ ≤
          ‖x‖ *
            ‖(TestFunction.ambientToLp 2 volume ψ -
              indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne (1 : ℝ)) t‖ := by
      filter_upwards [Lp.coeFn_sub (TestFunction.ambientToLp 2 volume (tensorTestFun ψ x))
          (indicatorConstLp 2 hs hμs.ne x),
        Lp.coeFn_sub (TestFunction.ambientToLp 2 volume ψ) (indicatorConstLp 2 hs hμs.ne (1 : ℝ)),
        TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) (tensorTestFun ψ x),
        TestFunction.coeFn_ambientToLp (p := 2) (ν := volume) ψ,
        (indicatorConstLp_coeFn : (indicatorConstLp 2 hs hμs.ne x : ℝ → H) =ᵐ[volume] _),
        (indicatorConstLp_coeFn : (indicatorConstLp 2 hs hμs.ne (1 : ℝ) : ℝ → ℝ) =ᵐ[volume] _)]
        with t hs1 hs2 ha1 ha2 hi1 hi2
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, ha1, ha2, hi1, hi2, tensorTestFun_apply]
      by_cases ht : t ∈ s
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht,
          show ψ t • x - x = (ψ t - 1) • x by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs, mul_comm]
      · simp only [Set.indicator_of_notMem ht, sub_zero, norm_smul, Real.norm_eq_abs]
        rw [mul_comm]
    have hle := Lp.norm_le_mul_norm_of_ae_le_mul (p := (2 : ℝ≥0∞)) hpt
    rw [dist_comm, dist_eq_norm] at hψ_dist
    calc ‖TestFunction.ambientToLp 2 volume (tensorTestFun ψ x) -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x‖
        ≤ ‖x‖ * ‖TestFunction.ambientToLp 2 volume ψ -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne (1 : ℝ)‖ := hle
      _ ≤ (‖x‖ + 1) * ‖TestFunction.ambientToLp 2 volume ψ -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne (1 : ℝ)‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (‖x‖ + 1) * ((ε / 2) / (‖x‖ + 1)) :=
          mul_lt_mul_of_pos_left hψ_dist (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨TestFunction.ambientToLp 2 volume (tensorTestFun ψ x),
    Submodule.subset_span ⟨ψ, ⟨x, hxD⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  calc ‖indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne c -
          TestFunction.ambientToLp 2 volume (tensorTestFun ψ x)‖
      ≤ ‖indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne c -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x‖ +
          ‖indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x -
            TestFunction.ambientToLp 2 volume (tensorTestFun ψ x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne c -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x‖ +
          ‖TestFunction.ambientToLp 2 volume (tensorTestFun ψ x) -
            indicatorConstLp (2 : ℝ≥0∞) hs hμs.ne x‖ := by
        rw [norm_sub_rev (indicatorConstLp 2 hs hμs.ne x) _]
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_cx hnorm_xψ
    _ = ε := add_halves ε

/-- If `D : Submodule ℝ H` is dense in `H`, then the span `elementaryTestSubmodule ρ D` of
elementary tensor test functions `t ↦ φ(t) • x` (`φ : 𝓓(⊤, ℝ)`, `x ∈ D`) is dense in
`WeightedL2 ρ H`. -/
theorem dense_elementaryTestSubmodule (ρ : ℝ) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {D : Submodule ℝ H} (hD : Dense (D : Set H)) :
    Dense (elementaryTestSubmodule ρ D : Set (WeightedL2 ρ H)) := by
  let ν : Measure ℝ := volume
  let S : Submodule ℝ (Lp H 2 ν) := Submodule.span ℝ
    { g : Lp H 2 ν | ∃ (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (x : D),
      g = TestFunction.ambientToLp 2 ν (tensorTestFun ψ (x : H)) }
  have hS_top : S.topologicalClosure = ⊤ := by
    have hsimp : Set.range ((↑) : Lp.simpleFunc H 2 ν → Lp H 2 ν) ⊆
        (S.topologicalClosure : Set (Lp H 2 ν)) := by
      rintro _ ⟨sf, rfl⟩
      induction sf using Lp.simpleFunc.induction (p := 2) (by norm_num) (by norm_num) with
      | indicatorConst c hs hμs =>
          exact indicatorConstLp_mem_closure_elementary_volume hD hs hμs c
      | add hf hg _ ihf ihg =>
          exact S.topologicalClosure.add_mem ihf ihg
    rw [eq_top_iff]
    intro g _
    have hg_cl : g ∈ _root_.closure (Set.range ((↑) : Lp.simpleFunc H 2 ν → Lp H 2 ν)) :=
      (Lp.simpleFunc.denseRange (E := H) (μ := ν) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).closure_eq ▸
        Set.mem_univ g
    have hmem : g ∈ _root_.closure (S.topologicalClosure : Set (Lp H 2 ν)) :=
      closure_mono hsimp hg_cl
    rwa [S.isClosed_topologicalClosure.closure_eq] at hmem
  have hS_dense : Dense (S : Set (Lp H 2 ν)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hS_top
  have hmod : (elementaryTestSubmodule ρ D).map
      (weightedL2ToUnweighted ρ H : WeightedL2 ρ H →ₗ[ℝ] Lp H 2 ν) = S := by
    rw [elementaryTestSubmodule, Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨φ, x, rfl⟩, rfl⟩
      have heq : weightedL2ToUnweighted ρ H (testFunWeightedL2 ρ H (tensorTestFun φ (x : H))) =
          TestFunction.ambientToLp 2 ν
            (tensorTestFun (TestFunction.smulLeftCLM (contDiff_exp_mul (-ρ)) φ) (x : H)) := by
        rw [weightedL2ToUnweighted_testFun_eq]
        congr 1
        ext t
        simp only [tensorTestFun_apply, TestFunction.smulLeftCLM_apply, smul_smul,
          smul_eq_mul]
      change weightedL2ToUnweighted ρ H (testFunWeightedL2 ρ H (tensorTestFun φ (x : H))) ∈ S
      rw [heq]
      exact Submodule.subset_span ⟨_, x, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨ψ, x, rfl⟩
      let φ : 𝓓((⊤ : Opens ℝ), ℝ) := TestFunction.smulLeftCLM (contDiff_exp_mul ρ) ψ
      refine Submodule.subset_span ⟨testFunWeightedL2 ρ H (tensorTestFun φ (x : H)),
        ⟨φ, x, rfl⟩, ?_⟩
      change weightedL2ToUnweighted ρ H (testFunWeightedL2 ρ H (tensorTestFun φ (x : H))) = _
      rw [weightedL2ToUnweighted_testFun_eq]
      congr 1
      ext t
      dsimp only [φ]
      rw [TestFunction.smulLeftCLM_apply, tensorTestFun_apply, tensorTestFun_apply,
        TestFunction.smulLeftCLM_apply, smul_smul, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
        neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hsS, hs_dist⟩ := Metric.mem_closure_iff.mp
    (hS_dense.closure_eq ▸ Set.mem_univ (weightedL2ToUnweighted ρ H f)) ε hε
  rw [← hmod, SetLike.mem_coe, Submodule.mem_map] at hsS
  obtain ⟨u, hu, hus⟩ := hsS
  refine ⟨u, hu, ?_⟩
  have hus' : weightedL2ToUnweighted ρ H u = s := hus
  rwa [dist_eq_norm, ← (weightedL2ToUnweighted ρ H).norm_map (f - u), map_sub, hus', ← dist_eq_norm]

end TestFunctionDensity

section Witnesses

-- Concrete non-vacuity witness: a compactly supported smooth bump gives a non-zero element of
-- `WeightedL2 ρ ℝ` with strictly positive norm preserved by `weightedL2ToUnweighted`.
example (ρ : ℝ) :
    ∃ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      testFunWeightedL2 ρ ℝ φ ≠ 0 ∧
      0 < ‖testFunWeightedL2 ρ ℝ φ‖ ∧
      ‖weightedL2ToUnweighted ρ ℝ (testFunWeightedL2 ρ ℝ φ)‖ = ‖testFunWeightedL2 ρ ℝ φ‖ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨⇑b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
  have hne : testFunWeightedL2 ρ ℝ φ ≠ 0 := by
    intro h0
    have hae : (φ : ℝ → ℝ) =ᵐ[volume] 0 := by
      filter_upwards [coeFn_testFunWeightedL2 ρ φ,
        (volume_absolutelyContinuous_expWeightMeasure ρ).ae_eq (Lp.coeFn_zero ℝ 2
          (expWeightMeasure ρ))] with t h1 h2
      rw [← h1, h0, h2]
    have hzero : (φ : ℝ → ℝ) = 0 :=
      (Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).mp hae
    have hb0 : b 0 = 0 := congrFun hzero 0
    have hbpos : 0 < b 0 := b.pos_of_mem_ball (Metric.mem_ball_self two_pos)
    linarith
  exact ⟨φ, hne, norm_pos_iff.mpr hne, (weightedL2ToUnweighted ρ ℝ).norm_map _⟩

end Witnesses

end PaperLib.WeightedEvolution
