module

public import PaperLib.Analysis.BoundedVariation.AnisotropicBV.Basic
public import PaperLib.Analysis.BoundedVariation.TruncationLebesgue
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Separation.Basic
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.BoundedVariation.WeakDerivative
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
import TauCeti.MeasureTheory.Measure.Subtype
import TauCeti.Topology.MetricSpace.ProperSpace
import TauCeti.Topology.Sets.Opens

/-!
# Variational Anisotropic Total Variation, Reshetnyak Representation, and Lebesgue Decomposition

This module develops variational anisotropic total variation and anisotropic perimeter on open
subsets `Ω` of finite-dimensional real inner-product spaces `E`, together with `C¹_c` test-field
equivalence, Euclidean norm comparison bounds, the Reshetnyak polar-density integral
representation, the Lebesgue decomposition into absolutely continuous and singular parts, the De
Giorgi reduced-boundary formula, exact half-space anisotropic perimeter, and level-set
measurability.

## Main declarations

* `PaperLib.AnisotropicBV.anisotropicTotalVariationOn`,
  `PaperLib.AnisotropicBV.anisotropicPerimeter`,
  `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_eq_iSup_contDiff`,
  `PaperLib.AnisotropicBV.anisotropicPerimeter_eq_iSup_contDiff`:
  variational definitions, seminorm and set-function properties, isotropic reductions, and `C¹_c`
  test-field equivalence.
* `PaperLib.AnisotropicBV.mul_totalVariationOn_le_anisotropicTotalVariationOn`,
  `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_le_mul_totalVariationOn`,
  `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_eq_lintegral_polarDensity`,
  `PaperLib.AnisotropicBV.anisotropicVariationMeasure`,
  `PaperLib.AnisotropicBV.anisotropicSingularVariationOn`,
  `anisotropicTotalVariationOn_eq_lintegral_acDerivativeDensity_add_singular`
  (in `PaperLib.AnisotropicBV`),
  `PaperLib.AnisotropicBV.HasWeakFDerivOn.anisotropicTotalVariationOn_eq_setLIntegral`,
  `HasLocallyFinitePerimeterOn.anisotropicPerimeter_eq_setLIntegral_reducedBoundary`
  (in `PaperLib.AnisotropicBV`),
  `PaperLib.AnisotropicBV.anisotropicPerimeter_setOf_inner_lt`,
  `PaperLib.AnisotropicBV.measurable_anisotropicPerimeter_setOf_lt`:
  norm equivalence, Reshetnyak polar-density representation, Lebesgue decomposition, Sobolev
  pure-AC specialization, De Giorgi reduced-boundary formula, exact half-space perimeter, and
  superlevel-set perimeter measurability.

*
  (`\label{sec:abv-reshetnyak-representation}`):
  * `\label{def:abv-reshetnyak-tv-perimeter}`:
    `PaperLib.AnisotropicBV.anisotropicTotalVariationOn`,
    `PaperLib.AnisotropicBV.anisotropicPerimeter`,
    `PaperLib.AnisotropicBV.anisotropicVariationMeasure`,
    `PaperLib.AnisotropicBV.anisotropicVariationMeasure_apply`,
    `PaperLib.AnisotropicBV.anisotropicSingularVariationOn`.
  * `\label{prop:abv-reshetnyak-variational-properties}`:
    `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_eq_iSup_contDiff`,
    `PaperLib.AnisotropicBV.anisotropicPerimeter_eq_iSup_contDiff`,
    `PaperLib.AnisotropicBV.mul_totalVariationOn_le_anisotropicTotalVariationOn`,
    `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_le_mul_totalVariationOn`.
  * `\label{thm:abv-reshetnyak-lebesgue}`:
    `PaperLib.AnisotropicBV.anisotropicTotalVariationOn_eq_lintegral_polarDensity`,
    `PaperLib.AnisotropicBV.anisotropicVariationMeasure_univ`,
    `anisotropicTotalVariationOn_eq_lintegral_acDerivativeDensity_add_singular`
    (in `PaperLib.AnisotropicBV`),
    `PaperLib.AnisotropicBV.HasWeakFDerivOn.anisotropicTotalVariationOn_eq_setLIntegral`,
    `HasLocallyFinitePerimeterOn.anisotropicPerimeter_eq_setLIntegral_reducedBoundary`
    (in `PaperLib.AnisotropicBV`),
    `PaperLib.AnisotropicBV.anisotropicPerimeter_setOf_inner_lt`.
  * `\label{cor:abv-reshetnyak-level-measurability}`:
    `PaperLib.AnisotropicBV.anisotropicPerimeter_setOf_lt_congr_ae`,
    `PaperLib.AnisotropicBV.measurable_anisotropicPerimeter_setOf_lt`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace Filter TestFunction Set Metric Module
open scoped ENNReal NNReal Distributions Topology RealInnerProductSpace Pointwise symmDiff

namespace PaperLib.AnisotropicBV

open TauCeti PaperLib.Geometry.MeasureTheory

private lemma tendsto_ofReal_sub_nhdsGT (a : ℝ) :
    Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (a - δ)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal a)) := by
  refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have hc : ContinuousAt (fun δ : ℝ ↦ a - δ) 0 := (continuous_const.sub continuous_id).continuousAt
  simpa using hc.tendsto

/-! ### Section 1: Variational Anisotropic Total Variation and Perimeter -/

section VariationalAnisotropicTV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {H : E → ℝ} {μ : Measure E} {Ω Ω' V : Opens E} {u v : E → ℝ} {F F' : Set E}

/-- The **anisotropic total variation** `|Du|_H(Ω)` of `u : E → ℝ` on `Ω` with respect to `H` and
`μ`, defined by duality against test fields `φ ∈ 𝓓(Ω, E)` with `dualNorm H (φ x) ≤ 1`. -/
@[expose] def anisotropicTotalVariationOn (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    ℝ≥0∞ :=
  ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1),
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ)

/-- Definitional unfolding of `PaperLib.AnisotropicBV.anisotropicTotalVariationOn`. -/
theorem anisotropicTotalVariationOn_def (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    anisotropicTotalVariationOn H μ Ω u =
      ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1),
        ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) := rfl

/-- Every `H°`-admissible test vector field bounds `anisotropicTotalVariationOn` from below. -/
theorem ofReal_integral_le_anisotropicTotalVariationOn (φ : 𝓓(Ω, E))
    (hφ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1) :
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) ≤ anisotropicTotalVariationOn H μ Ω u :=
  le_iSup₂ (f := fun (φ : 𝓓(Ω, E)) (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1) ↦
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ)) φ hφ

/-- Upper bounds on `anisotropicTotalVariationOn` via `H°`-admissible test vector fields. -/
theorem anisotropicTotalVariationOn_le_iff {c : ℝ≥0∞} :
    anisotropicTotalVariationOn H μ Ω u ≤ c ↔
      ∀ φ : 𝓓(Ω, E), (∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1) →
        ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) ≤ c := iSup₂_le_iff

/-- For an even gauge `H (-x) = H x`, every `H°`-admissible pairing is bounded in absolute value by
`anisotropicTotalVariationOn H μ Ω u`. -/
theorem ofReal_abs_integral_le_anisotropicTotalVariationOn (hEven : ∀ x, H (-x) = H x)
    (φ : 𝓓(Ω, E)) (hφ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1) :
    ENNReal.ofReal |∫ x, divergenceCLM φ x * u x ∂μ| ≤ anisotropicTotalVariationOn H μ Ω u := by
  rcases le_total 0 (∫ x, divergenceCLM φ x * u x ∂μ) with h | h
  · rw [abs_of_nonneg h]; exact ofReal_integral_le_anisotropicTotalVariationOn φ hφ
  · rw [abs_of_nonpos h, show -∫ x, divergenceCLM φ x * u x ∂μ =
      ∫ x, divergenceCLM (-φ) x * u x ∂μ by simp [← integral_neg]]
    exact ofReal_integral_le_anisotropicTotalVariationOn (-φ) fun x ↦ by
      simpa [dualNorm_neg_of_even hEven] using hφ x

/-- An `H°`-admissible test vector field on `Ω` supported in `Ω'` pairs to at most
`anisotropicTotalVariationOn H μ Ω' u`. -/
theorem ofReal_integral_le_anisotropicTotalVariationOn_of_tsupport_subset (φ : 𝓓(Ω, E))
    (hφ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1) (hΩ' : tsupport φ ⊆ Ω') :
    ENNReal.ofReal (∫ x, divergenceCLM φ x * u x ∂μ) ≤ anisotropicTotalVariationOn H μ Ω' u := by
  let φ' : 𝓓(Ω', E) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hΩ'⟩
  have hφ' (x : E) : divergenceCLM φ' x = divergenceCLM φ x := by simp [φ']
  simpa only [hφ'] using
    ofReal_integral_le_anisotropicTotalVariationOn (H := H) (μ := μ) (u := u) φ' hφ

/-- For the Euclidean norm, `anisotropicTotalVariationOn` coincides with `totalVariationOn`. -/
@[simp, grind =] theorem anisotropicTotalVariationOn_norm :
    anisotropicTotalVariationOn (norm : E → ℝ) μ Ω u = totalVariationOn μ Ω u := by
  simp [anisotropicTotalVariationOn_def, totalVariationOn_def]

/-- The zero function has zero anisotropic total variation for every gauge `H`. -/
@[simp, grind =] theorem anisotropicTotalVariationOn_zero :
    anisotropicTotalVariationOn H μ Ω 0 = 0 := by simp [anisotropicTotalVariationOn_def]

/-- `anisotropicTotalVariationOn` depends on `u` only `μ.restrict Ω`-almost everywhere. -/
theorem anisotropicTotalVariationOn_congr_ae (h : u =ᵐ[μ.restrict Ω] v) :
    anisotropicTotalVariationOn H μ Ω u = anisotropicTotalVariationOn H μ Ω v := by
  simp_rw [anisotropicTotalVariationOn_def, integral_divergenceCLM_mul_congr_ae h]

/-- Monotonicity of `anisotropicTotalVariationOn` in the open domain. -/
theorem anisotropicTotalVariationOn_mono (h : Ω' ≤ Ω) :
    anisotropicTotalVariationOn H μ Ω' u ≤ anisotropicTotalVariationOn H μ Ω u :=
  anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦
    ofReal_integral_le_anisotropicTotalVariationOn_of_tsupport_subset φ hφ
      (φ.tsupport_subset.trans h)

/-- Inner continuity of `anisotropicTotalVariationOn` along directed families of open sets. -/
theorem anisotropicTotalVariationOn_iSup {ι : Type*} {U : ι → Opens E} (hU : Directed (· ≤ ·) U) :
    anisotropicTotalVariationOn H μ (⨆ i, U i) u =
      ⨆ i, anisotropicTotalVariationOn H μ (U i) u := by
  refine le_antisymm (anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_)
    (iSup_le fun i ↦ anisotropicTotalVariationOn_mono (le_iSup U i))
  obtain hι | hι := isEmpty_or_nonempty ι
  · have hφ0 : φ = 0 := by
      ext x; exact image_eq_zero_of_notMem_tsupport fun hx ↦ by simpa using φ.tsupport_subset hx
    simp [hφ0]
  obtain ⟨i, hi⟩ := φ.hasCompactSupport.isCompact.elim_directed_cover (fun i ↦ (U i : Set E))
    (fun i ↦ (U i).isOpen) (by simpa using φ.tsupport_subset) (hU.mono_comp _ fun _ _ h ↦ h)
  exact le_iSup_of_le i (ofReal_integral_le_anisotropicTotalVariationOn_of_tsupport_subset φ hφ hi)

/-- Negating `u` replaces `H` by the reflected gauge `x ↦ H (-x)`. -/
theorem anisotropicTotalVariationOn_neg_eq :
    anisotropicTotalVariationOn H μ Ω (-u) =
      anisotropicTotalVariationOn (fun x ↦ H (-x)) μ Ω u := by
  have hdual (G : E → ℝ) (z : E) :
      HypersurfaceRigidity.dualNorm (fun x ↦ G (-x)) (-z) = HypersurfaceRigidity.dualNorm G z := by
    rw [HypersurfaceRigidity.dualNorm_def, HypersurfaceRigidity.dualNorm_def]
    congr 1; ext r; simp only [mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨w, hw, hr⟩ ↦ ⟨-w, hw, by simpa [inner_neg_left, inner_neg_right] using hr⟩,
      fun ⟨w, hw, hr⟩ ↦ ⟨-w, by simpa using hw,
        by simpa [inner_neg_left, inner_neg_right] using hr⟩⟩
  have key (G : E → ℝ) (w : E → ℝ) :
      anisotropicTotalVariationOn G μ Ω (-w) ≤
        anisotropicTotalVariationOn (fun x ↦ G (-x)) μ Ω w :=
    anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ by
      rw [show ∫ x, divergenceCLM φ x * (-w) x ∂μ = ∫ x, divergenceCLM (-φ) x * w x ∂μ by simp]
      exact ofReal_integral_le_anisotropicTotalVariationOn (-φ) fun x ↦ by
        rw [FunLike.coe_neg, Pi.neg_apply, hdual]; exact hφ x
  exact le_antisymm (key H u) (by simpa only [neg_neg] using key (fun x ↦ H (-x)) (-u))

/-- For a symmetric anisotropic norm `H`, `|D(-u)|_H(Ω) = |Du|_H(Ω)`. -/
theorem anisotropicTotalVariationOn_neg (hH : IsSymmetricAnisotropicNorm H) :
    anisotropicTotalVariationOn H μ Ω (-u) = anisotropicTotalVariationOn H μ Ω u := by
  rw [anisotropicTotalVariationOn_neg_eq]; congr 1; ext x; exact hH.map_neg x

/-- Positive `1`-homogeneity of `anisotropicTotalVariationOn` in `u` for `c ≥ 0`. -/
theorem anisotropicTotalVariationOn_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    anisotropicTotalVariationOn H μ Ω (c • u) =
      ENNReal.ofReal c * anisotropicTotalVariationOn H μ Ω u := by
  simp_rw [anisotropicTotalVariationOn_def, ENNReal.mul_iSup]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ ?_
  rw [← ENNReal.ofReal_mul hc, ← integral_const_mul]
  congr 2 with x; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Absolute `1`-homogeneity of `anisotropicTotalVariationOn` for symmetric anisotropic norms. -/
theorem anisotropicTotalVariationOn_smul (hH : IsSymmetricAnisotropicNorm H) (c : ℝ) :
    anisotropicTotalVariationOn H μ Ω (c • u) = ‖c‖ₑ * anisotropicTotalVariationOn H μ Ω u := by
  rw [Real.eNorm_eq_ofReal_abs]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, anisotropicTotalVariationOn_smul_of_nonneg hc]
  · rw [abs_of_nonpos hc, ← anisotropicTotalVariationOn_smul_of_nonneg (neg_nonneg.mpr hc),
      neg_smul, anisotropicTotalVariationOn_neg hH]

/-- Subadditivity: for `u` locally integrable on `Ω`, `|D(u + v)|_H(Ω) ≤ |Du|_H(Ω) + |Dv|_H(Ω)`. -/
theorem anisotropicTotalVariationOn_add_le [OpensMeasurableSpace E]
    (hu : LocallyIntegrableOn u Ω μ) :
    anisotropicTotalVariationOn H μ Ω (u + v) ≤
      anisotropicTotalVariationOn H μ Ω u + anisotropicTotalVariationOn H μ Ω v := by
  refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hiu : Integrable (fun x ↦ divergenceCLM φ x * u x) μ := by
    simpa using TestFunction.integrable_smul (divergenceCLM φ) hu
  by_cases hiv : Integrable (fun x ↦ divergenceCLM φ x * v x) μ
  · rw [show ∫ x, divergenceCLM φ x * (u + v) x ∂μ =
        ∫ x, divergenceCLM φ x * u x ∂μ + ∫ x, divergenceCLM φ x * v x ∂μ by
      simp_rw [Pi.add_apply, mul_add]; exact integral_add hiu hiv]
    exact ENNReal.ofReal_add_le.trans
      (add_le_add (ofReal_integral_le_anisotropicTotalVariationOn φ hφ)
        (ofReal_integral_le_anisotropicTotalVariationOn φ hφ))
  · rw [integral_undef fun h ↦ hiv ((h.sub hiu).congr (.of_forall fun x ↦ by simp [mul_add]))]; simp

/-- Lower semicontinuity of `anisotropicTotalVariationOn` under distributional convergence. -/
theorem anisotropicTotalVariationOn_le_liminf_of_tendsto_integral {ι : Type*} {l : Filter ι}
    {w : ι → E → ℝ} {u₀ : E → ℝ}
    (h : ∀ ψ : 𝓓(Ω, ℝ), Tendsto (fun i ↦ ∫ x, ψ x * w i x ∂μ) l (𝓝 (∫ x, ψ x * u₀ x ∂μ))) :
    anisotropicTotalVariationOn H μ Ω u₀ ≤
      liminf (fun i ↦ anisotropicTotalVariationOn H μ Ω (w i)) l := by
  obtain rfl | _ := l.eq_or_neBot; · simp
  refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  rw [← ((ENNReal.continuous_ofReal.tendsto _).comp (h (divergenceCLM φ))).liminf_eq]
  exact liminf_le_liminf (.of_forall fun _ ↦ ofReal_integral_le_anisotropicTotalVariationOn φ hφ)

/-- Lower semicontinuity of `anisotropicTotalVariationOn` under `L¹_loc(Ω)` convergence. -/
theorem anisotropicTotalVariationOn_le_liminf [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
    {w : ι → E → ℝ} {u₀ : E → ℝ} (hw : ∀ᶠ i in l, LocallyIntegrableOn (w i) Ω μ)
    (hu₀ : LocallyIntegrableOn u₀ Ω μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ ∫⁻ x in K, ‖w i x - u₀ x‖ₑ ∂μ) l (𝓝 0)) :
    anisotropicTotalVariationOn H μ Ω u₀ ≤
      liminf (fun i ↦ anisotropicTotalVariationOn H μ Ω (w i)) l := by
  refine anisotropicTotalVariationOn_le_liminf_of_tendsto_integral fun ψ ↦ ?_
  have hbound (f : E → ℝ) : ‖∫ x, ψ x * f x ∂μ‖ₑ ≤
      ‖(ψ : BoundedContinuousFunction E ℝ)‖ₑ * ∫⁻ x in tsupport ψ, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_const_mul' _ _ eNorm_ne_top,
      ← lintegral_indicator (isClosed_tsupport _).measurableSet]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
    by_cases hx : x ∈ tsupport ψ
    · rw [Set.indicator_of_mem hx, eNorm_mul]; gcongr
      exact eNorm_le_iff_norm_le.mpr <| by
        simpa using (ψ : BoundedContinuousFunction E ℝ).norm_coe_le_norm x
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [tendsto_iff_edist_tendsto_0]
  have hlim := ENNReal.Tendsto.const_mul (a := ‖(ψ : BoundedContinuousFunction E ℝ)‖ₑ)
    (h _ ψ.hasCompactSupport.isCompact ψ.tsupport_subset) (Or.inr eNorm_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ zero_le) (hw.mono fun i hi ↦ ?_)
  rw [eDist_eq_eNorm_sub, ← integral_sub (by simpa using ψ.integrable_smul hi)
    (by simpa using ψ.integrable_smul hu₀)]
  simpa only [mul_sub] using hbound fun x ↦ w i x - u₀ x

section Haar

variable [BorelSpace E]

/-- Against an additive Haar measure, adding a constant preserves `anisotropicTotalVariationOn`. -/
@[simp] theorem anisotropicTotalVariationOn_add_const [μ.IsAddHaarMeasure] (c : ℝ) :
    anisotropicTotalVariationOn H μ Ω (fun x ↦ u x + c) = anisotropicTotalVariationOn H μ Ω u := by
  simp_rw [anisotropicTotalVariationOn_def]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  have hc : Integrable (fun x ↦ divergenceCLM φ x * c) μ :=
    ((divergenceCLM φ).integrable ((locallyIntegrable_const 1).locallyIntegrableOn _)).mul_const c
  have hc0 : ∫ x, divergenceCLM φ x * c ∂μ = 0 := by
    rw [integral_mul_const, integral_divergenceCLM_eq_zero, zero_mul]
  simp_rw [mul_add]
  by_cases hu : Integrable (fun x ↦ divergenceCLM φ x * u x) μ
  · rw [integral_add hu hc, hc0, add_zero]
  · rw [integral_undef hu, integral_undef fun h ↦ hu <| by
      simpa only [Pi.sub_def, add_sub_cancel_right] using h.sub hc]

/-- For symmetric `H`, `c - u` has the same anisotropic total variation as `u`. -/
theorem anisotropicTotalVariationOn_const_sub [μ.IsAddHaarMeasure]
    (hH : IsSymmetricAnisotropicNorm H) (c : ℝ) :
    anisotropicTotalVariationOn H μ Ω (fun x ↦ c - u x) = anisotropicTotalVariationOn H μ Ω u := by
  rw [← anisotropicTotalVariationOn_neg hH (u := u),
    ← anisotropicTotalVariationOn_add_const (u := -u) c]
  simp only [Pi.neg_apply, neg_add_eq_sub]

/-- Every constant function has zero anisotropic total variation. -/
@[simp] theorem anisotropicTotalVariationOn_const [μ.IsAddHaarMeasure] (c : ℝ) :
    anisotropicTotalVariationOn H μ Ω (fun _ ↦ c) = 0 := by
  simpa using anisotropicTotalVariationOn_add_const (H := H) (μ := μ) (Ω := Ω) (u := 0) c

/-- Translating from `Ω` back to `V` does not increase `anisotropicTotalVariationOn` when
`V + a ⊆ Ω`. -/
theorem anisotropicTotalVariationOn_comp_add_right_le [μ.IsAddRightInvariant] {a : E}
    (hVO : MapsTo (· + a) V Ω) :
    anisotropicTotalVariationOn H μ V (fun x ↦ u (x + a)) ≤
      anisotropicTotalVariationOn H μ Ω u := by
  refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  let ψ : 𝓓(Ω, E) := translateTestFunction hVO φ
  rw [show (∫ x, divergenceCLM φ x * u (x + a) ∂μ) = ∫ y, divergenceCLM ψ y * u y ∂μ by
    simpa only [ψ, divergenceCLM_translateTestFunction, translateTestFunction_apply,
      add_sub_cancel_right] using integral_add_right_eq_self (fun y ↦ divergenceCLM ψ y * u y) a]
  exact ofReal_integral_le_anisotropicTotalVariationOn ψ fun y ↦ by
    simpa only [ψ, translateTestFunction_apply] using hφ (y - a)

/-- Translation invariance of `anisotropicTotalVariationOn`. -/
theorem anisotropicTotalVariationOn_comp_add_right [μ.IsAddRightInvariant] {a : E}
    (hVO : MapsTo (· + a) V Ω) (hOV : MapsTo (· - a) Ω V) :
    anisotropicTotalVariationOn H μ V (fun x ↦ u (x + a)) = anisotropicTotalVariationOn H μ Ω u :=
  le_antisymm (anisotropicTotalVariationOn_comp_add_right_le hVO) <| by
    simpa using anisotropicTotalVariationOn_comp_add_right_le (H := H) (μ := μ)
      (u := fun x ↦ u (x + a)) (a := -a) (V := Ω) (Ω := V) (by simpa [sub_eq_add_neg] using hOV)

/-- Pullback by a positive dilation `r > 0` scales `anisotropicTotalVariationOn` by at most
`r / r ^ finrank ℝ E` when `r • V ⊆ Ω`. -/
theorem anisotropicTotalVariationOn_comp_smul_le [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    (hVO : MapsTo (fun x : E ↦ r • x) V Ω) :
    anisotropicTotalVariationOn H μ V (fun x ↦ u (r • x)) ≤
      ENNReal.ofReal (r / r ^ finrank ℝ E) * anisotropicTotalVariationOn H μ Ω u := by
  refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  let ψ := dilateTestFunction hr.ne' hVO φ
  have hpair : (∫ y, divergenceCLM ψ y * u y ∂μ) =
      (r ^ finrank ℝ E / r) * ∫ x, divergenceCLM φ x * u (r • x) ∂μ := by
    calc (∫ y, divergenceCLM ψ y * u y ∂μ)
        = r⁻¹ * ∫ y, divergenceCLM φ (r⁻¹ • y) * u y ∂μ := by
          simp only [ψ, divergenceCLM_dilateTestFunction, IsSMulApply.smul_apply,
            dilateTestFunction_apply, smul_eq_mul, mul_assoc, integral_const_mul]
      _ = r⁻¹ * (r ^ finrank ℝ E * ∫ x, divergenceCLM φ x * u (r • x) ∂μ) := by
          congr 1; simpa only [smul_inv_smul₀ hr.ne', smul_eq_mul] using
            μ.integral_comp_inv_smul_of_nonneg (fun x ↦ divergenceCLM φ x * u (r • x)) hr.le
      _ = _ := by ring
  rw [show (∫ x, divergenceCLM φ x * u (r • x) ∂μ) =
      (r / r ^ finrank ℝ E) * ∫ y, divergenceCLM ψ y * u y ∂μ by rw [hpair]; field_simp,
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (ofReal_integral_le_anisotropicTotalVariationOn ψ fun y ↦ by
    simpa only [ψ, dilateTestFunction_apply] using hφ (r⁻¹ • y)) _

/-- Exact positive dilation scaling of `anisotropicTotalVariationOn`. -/
theorem anisotropicTotalVariationOn_comp_smul [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    (hVO : MapsTo (fun x : E ↦ r • x) V Ω) (hOV : MapsTo (fun y : E ↦ r⁻¹ • y) Ω V) :
    anisotropicTotalVariationOn H μ V (fun x ↦ u (r • x)) =
      ENNReal.ofReal (r / r ^ finrank ℝ E) * anisotropicTotalVariationOn H μ Ω u := by
  refine le_antisymm (anisotropicTotalVariationOn_comp_smul_le hr hVO) ?_
  have hle := anisotropicTotalVariationOn_comp_smul_le (H := H) (μ := μ) (inv_pos.mpr hr) hOV
    (u := fun x ↦ u (r • x))
  simp only [smul_inv_smul₀ hr.ne'] at hle
  have hcancel : ENNReal.ofReal (r / r ^ finrank ℝ E) *
      ENNReal.ofReal (r⁻¹ / (r⁻¹) ^ finrank ℝ E) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), show (r / r ^ finrank ℝ E) *
      (r⁻¹ / (r⁻¹) ^ finrank ℝ E) = 1 by simp only [inv_pow, div_eq_mul_inv, inv_inv]; field_simp,
      ENNReal.ofReal_one]
  calc ENNReal.ofReal (r / r ^ finrank ℝ E) * anisotropicTotalVariationOn H μ Ω u
      ≤ ENNReal.ofReal (r / r ^ finrank ℝ E) *
          (ENNReal.ofReal (r⁻¹ / (r⁻¹) ^ finrank ℝ E) *
            anisotropicTotalVariationOn H μ V (fun x ↦ u (r • x))) := mul_le_mul_right hle _
    _ = _ := by rw [← mul_assoc, hcancel, one_mul]

end Haar

/-! ### Anisotropic Perimeter and `C¹_c` Test Equivalence -/

/-- The **anisotropic perimeter** `P_H(F; Ω)` of `F ⊆ E` in `Ω`, defined as
`anisotropicTotalVariationOn H μ Ω (F.indicator 1)`. -/
@[expose] def anisotropicPerimeter (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (F : Set E) :
    ℝ≥0∞ :=
  anisotropicTotalVariationOn H μ Ω (F.indicator 1)

/-- Definitional unfolding of `PaperLib.AnisotropicBV.anisotropicPerimeter`. -/
theorem anisotropicPerimeter_def (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (F : Set E) :
    anisotropicPerimeter H μ Ω F = anisotropicTotalVariationOn H μ Ω (F.indicator 1) := rfl

/-- Variational formula for `anisotropicPerimeter` on a null-measurable set `F`. -/
theorem anisotropicPerimeter_eq_iSup (hF : NullMeasurableSet F μ) :
    anisotropicPerimeter H μ Ω F =
      ⨆ (φ : 𝓓(Ω, E)) (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1),
        ENNReal.ofReal (∫ x in F, divergenceCLM φ x ∂μ) := by
  rw [anisotropicPerimeter_def, anisotropicTotalVariationOn_def]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  rw [← integral_indicator₀ hF]; congr 1 with x; by_cases hx : x ∈ F <;> simp [hx]

/-- For the Euclidean norm, `anisotropicPerimeter` coincides with `perimeter`. -/
@[simp, grind =] theorem anisotropicPerimeter_norm :
    anisotropicPerimeter (norm : E → ℝ) μ Ω F = perimeter μ Ω F := by
  rw [anisotropicPerimeter_def, perimeter_def, anisotropicTotalVariationOn_norm]

/-- Null modifications on `Ω` preserve `anisotropicPerimeter`. -/
theorem anisotropicPerimeter_congr_ae (h : F =ᵐ[μ.restrict Ω] F') :
    anisotropicPerimeter H μ Ω F = anisotropicPerimeter H μ Ω F' :=
  anisotropicTotalVariationOn_congr_ae (indicator_ae_eq_of_ae_eq_set h)

/-- Monotonicity of `anisotropicPerimeter` in the open domain. -/
theorem anisotropicPerimeter_mono (h : Ω' ≤ Ω) :
    anisotropicPerimeter H μ Ω' F ≤ anisotropicPerimeter H μ Ω F :=
  anisotropicTotalVariationOn_mono h

/-- Inner continuity of `anisotropicPerimeter` along directed open covers. -/
theorem anisotropicPerimeter_iSup {ι : Type*} {U : ι → Opens E} (hU : Directed (· ≤ ·) U) :
    anisotropicPerimeter H μ (⨆ i, U i) F = ⨆ i, anisotropicPerimeter H μ (U i) F :=
  anisotropicTotalVariationOn_iSup hU

/-- The empty set has zero anisotropic perimeter. -/
@[simp, grind =] theorem anisotropicPerimeter_empty : anisotropicPerimeter H μ Ω ∅ = 0 := by
  rw [anisotropicPerimeter_def, indicator_empty]; exact anisotropicTotalVariationOn_zero

/-- Against an additive Haar measure, `univ` has zero anisotropic perimeter. -/
@[simp, grind =] theorem anisotropicPerimeter_univ [BorelSpace E] [μ.IsAddHaarMeasure] :
    anisotropicPerimeter H μ Ω univ = 0 := by
  rw [anisotropicPerimeter_def, indicator_univ]; exact anisotropicTotalVariationOn_const 1

/-- Against an additive Haar measure and for symmetric `H`, complements preserve
`anisotropicPerimeter`. -/
theorem anisotropicPerimeter_compl [BorelSpace E] [μ.IsAddHaarMeasure]
    (hH : IsSymmetricAnisotropicNorm H) :
    anisotropicPerimeter H μ Ω Fᶜ = anisotropicPerimeter H μ Ω F := by
  rw [anisotropicPerimeter_def, anisotropicPerimeter_def,
    show Fᶜ.indicator (1 : E → ℝ) = fun x ↦ 1 - F.indicator 1 x by
      ext x; by_cases hx : x ∈ F <;> simp [hx],
    anisotropicTotalVariationOn_const_sub hH 1]

/-- Lower semicontinuity of `anisotropicPerimeter` under local convergence in measure on `Ω`. -/
theorem anisotropicPerimeter_le_liminf [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} {s : ι → Set E} {s₀ : Set E}
    (hs : ∀ᶠ i in l, NullMeasurableSet (s i) μ) (hs₀ : NullMeasurableSet s₀ μ)
    (h : ∀ K, IsCompact K → K ⊆ Ω → Tendsto (fun i ↦ μ ((s i ∆ s₀) ∩ K)) l (𝓝 0)) :
    anisotropicPerimeter H μ Ω s₀ ≤ liminf (fun i ↦ anisotropicPerimeter H μ Ω (s i)) l := by
  have hli {t : Set E} (ht : NullMeasurableSet t μ) :
      LocallyIntegrableOn (t.indicator (1 : E → ℝ)) Ω μ :=
    locallyIntegrableOn_indicator_const (ht.mono Measure.restrict_le_self) 1
  refine anisotropicTotalVariationOn_le_liminf (hs.mono fun _ hi ↦ hli hi) (hli hs₀)
    fun K hK hKΩ ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hK hKΩ)
      (fun _ ↦ zero_le) fun i ↦ ?_
  have hpt (x : E) : ‖(s i).indicator (1 : E → ℝ) x - s₀.indicator 1 x‖ₑ =
      (s i ∆ s₀).indicator 1 x := by
    by_cases h₁ : x ∈ s i <;> by_cases h₂ : x ∈ s₀ <;> simp [mem_symmDiff, h₁, h₂]
  simp_rw [hpt]
  exact (lintegral_indicator_one_le _).trans (Measure.restrict_apply' hK.isClosed.measurableSet).le

/-- Subadditivity of `anisotropicPerimeter` on disjoint sets when the first is null-measurable. -/
theorem anisotropicPerimeter_union_le_of_disjoint [OpensMeasurableSpace E]
    [IsLocallyFiniteMeasure μ] (hF : NullMeasurableSet F (μ.restrict Ω)) (hdisj : Disjoint F F') :
    anisotropicPerimeter H μ Ω (F ∪ F') ≤
      anisotropicPerimeter H μ Ω F + anisotropicPerimeter H μ Ω F' := by
  rw [anisotropicPerimeter_def, indicator_union_of_disjoint hdisj]
  exact anisotropicTotalVariationOn_add_le (locallyIntegrableOn_indicator_const hF 1)

section Transport

variable [BorelSpace E]

/-- Translation invariance of `anisotropicPerimeter` under preimage by `(· + a)`. -/
theorem anisotropicPerimeter_preimage_add [μ.IsAddRightInvariant] {a : E}
    (hVO : MapsTo (· + a) V Ω) (hOV : MapsTo (· - a) Ω V) :
    anisotropicPerimeter H μ V ((· + a) ⁻¹' F) = anisotropicPerimeter H μ Ω F := by
  rw [anisotropicPerimeter_def, anisotropicPerimeter_def,
    show ((· + a) ⁻¹' F).indicator (1 : E → ℝ) = fun x ↦ F.indicator 1 (x + a) from funext fun x ↦
      by simpa only [Function.comp_def, Pi.one_def] using
        (Set.indicator_comp_right (s := F) (g := fun _ ↦ (1 : ℝ)) (fun y : E ↦ y + a) (x := x))]
  exact anisotropicTotalVariationOn_comp_add_right hVO hOV

/-- Pointwise translation invariance of `anisotropicPerimeter` under `a +ᵥ F`. -/
theorem anisotropicPerimeter_vadd [μ.IsAddRightInvariant] {a : E}
    (hVO : MapsTo (· - a) Ω V) (hOV : MapsTo (· + a) V Ω) :
    anisotropicPerimeter H μ Ω (a +ᵥ F) = anisotropicPerimeter H μ V F := by
  rw [show a +ᵥ F = (· + (-a)) ⁻¹' F by ext x; simp [mem_vadd_set_iff_neg_vadd_mem, add_comm]]
  exact anisotropicPerimeter_preimage_add (by simpa [sub_eq_add_neg] using hVO)
    (by simpa [sub_eq_add_neg] using hOV)

/-- Pullback of `anisotropicPerimeter` under positive scalar dilation `r > 0`. -/
theorem anisotropicPerimeter_preimage_smul [μ.IsAddHaarMeasure] {r : ℝ} (hr : 0 < r)
    (hVO : MapsTo (fun x : E ↦ r • x) V Ω) (hOV : MapsTo (fun y : E ↦ r⁻¹ • y) Ω V) :
    anisotropicPerimeter H μ V ((r • ·) ⁻¹' F) =
      ENNReal.ofReal (r / r ^ finrank ℝ E) * anisotropicPerimeter H μ Ω F := by
  rw [anisotropicPerimeter_def, anisotropicPerimeter_def,
    show ((r • ·) ⁻¹' F).indicator (1 : E → ℝ) = fun x ↦ F.indicator 1 (r • x) from funext fun x ↦
      by simpa only [Function.comp_def, Pi.one_def] using
        (Set.indicator_comp_right (s := F) (g := fun _ ↦ (1 : ℝ)) (fun y : E ↦ r • y) (x := x))]
  exact anisotropicTotalVariationOn_comp_smul hr hVO hOV

/-- Positive `(n - 1)`-homogeneity of `anisotropicPerimeter` under `r • F` when
`1 ≤ finrank ℝ E`. -/
theorem anisotropicPerimeter_smul [μ.IsAddHaarMeasure] (hn : 1 ≤ finrank ℝ E) {r : ℝ} (hr : 0 < r)
    (hVO : MapsTo (fun x : E ↦ r • x) V Ω) (hOV : MapsTo (fun y : E ↦ r⁻¹ • y) Ω V) :
    anisotropicPerimeter H μ Ω (r • F) =
      ENNReal.ofReal (r ^ (finrank ℝ E - 1)) * anisotropicPerimeter H μ V F := by
  have h := anisotropicPerimeter_preimage_smul (H := H) (μ := μ) (F := F) (inv_pos.mpr hr) hOV
    (by simpa only [inv_inv] using hVO)
  rw [preimage_smul_inv₀ hr.ne', show r⁻¹ / (r⁻¹) ^ finrank ℝ E = r ^ (finrank ℝ E - 1) by
    rw [inv_pow, div_inv_eq_mul, pow_sub₀ r hr.ne' hn]; simp [mul_comm]] at h
  exact h

end Transport

/-- **`C¹_c` test-field equivalence for `anisotropicTotalVariationOn`.** -/
theorem anisotropicTotalVariationOn_eq_iSup_contDiff [OpensMeasurableSpace E]
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ) :
    anisotropicTotalVariationOn H μ Ω u =
      ⨆ (φ : E → E) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
        (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1),
        ENNReal.ofReal (∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x) * u x ∂μ) := by
  refine le_antisymm (anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦
    le_iSup₂_of_le (φ : E → E) (φ.contDiff.of_le (by simp)) <|
      le_iSup₂_of_le φ.hasCompactSupport φ.tsupport_subset <| le_iSup_of_le hφ
        (by simp only [divergenceCLM_apply, le_rfl])) ?_
  refine iSup₂_le fun φ hφ ↦ iSup₂_le fun hc hs ↦ iSup_le fun hb ↦ ?_
  set I := ∫ x, LinearMap.trace ℝ E (fderiv ℝ φ x) * u x ∂μ
  obtain ⟨δ, hδ, hδΩ⟩ := hc.isCompact.exists_cthickening_subset_open Ω.isOpen hs
  set K := cthickening δ (tsupport φ)
  have huK : IntegrableOn u K μ := hu.integrableOn_compact_subset hδΩ hc.isCompact.cthickening
  have hH₀ := HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH
  obtain ⟨_, C, _, hCpos, hbounds⟩ := hH₀.exists_bounds
  set M := ‖traceCLM ℝ E‖ * ∫ x in K, ‖u x‖ ∂μ
  have hlim : Tendsto (fun η : ℝ ↦ ENNReal.ofReal ((1 + C * η)⁻¹ * (I - M * η)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal I)) := by
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have hcont : ContinuousAt (fun η : ℝ ↦ (1 + C * η)⁻¹ * (I - M * η)) 0 := by
      fun_prop (disch := norm_num)
    simpa using hcont.tendsto
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  have hden : 0 < 1 + C * η := by positivity
  obtain ⟨ψ, hψK, hψ⟩ :=
    hφ.exists_testFunction_dist_le_and_dist_fderiv_le hc.isCompact subset_rfl hδ hδΩ hη
  let ψ' : 𝓓(Ω, E) := (1 + C * η)⁻¹ • ψ
  have hψ'b (x : E) : HypersurfaceRigidity.dualNorm H (ψ' x) ≤ 1 := by
    simp only [ψ', FunLike.coe_smul, Pi.smul_apply]
    rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H (inv_nonneg.mpr hden.le),
      inv_mul_le_iff₀ hden, mul_one, show ψ x = φ x + (ψ x - φ x) by rw [add_sub_cancel]]
    exact (hH₀.map_add_le _ _).trans <| (add_le_add (hb x) (hbounds _).2).trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (hψ x).1)
        hCpos.le) 1
  have hdist := dist_integral_trace_fderiv_mul_le huK (ψ.contDiff.of_le (by simp)) hφ hψK
    (self_subset_cthickening _) fun x ↦ (hψ x).2
  have hI_le : I - M * η ≤ ∫ x, divergenceCLM ψ x * u x ∂μ := by
    rw [Real.dist_eq] at hdist; simp only [divergenceCLM_apply]
    linarith [(abs_le.mp hdist).1, show ‖traceCLM ℝ E‖ * η * ∫ x in K, ‖u x‖ ∂μ = M * η by ring]
  have hmul : (1 + C * η)⁻¹ * (I - M * η) ≤ ∫ x, divergenceCLM ψ' x * u x ∂μ := by
    simpa only [ψ', map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
      integral_const_mul] using mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hden.le)
  exact (ENNReal.ofReal_le_ofReal hmul).trans
    (ofReal_integral_le_anisotropicTotalVariationOn ψ' hψ'b)

/-- **`C¹_c` test-field equivalence for `anisotropicPerimeter`.** -/
theorem anisotropicPerimeter_eq_iSup_contDiff [OpensMeasurableSpace E] [IsLocallyFiniteMeasure μ]
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) (hF : NullMeasurableSet F μ) :
    anisotropicPerimeter H μ Ω F =
      ⨆ (φ : E → E) (_ : ContDiff ℝ 1 φ) (_ : HasCompactSupport φ) (_ : tsupport φ ⊆ Ω)
        (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1),
        ENNReal.ofReal (∫ x in F, LinearMap.trace ℝ E (fderiv ℝ φ x) ∂μ) := by
  have hli : LocallyIntegrableOn (F.indicator (1 : E → ℝ)) Ω μ :=
    locallyIntegrableOn_indicator_const (hF.mono Measure.restrict_le_self) 1
  rw [anisotropicPerimeter_def, anisotropicTotalVariationOn_eq_iSup_contDiff hH hli]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦ iSup_congr fun _ ↦
    iSup_congr fun _ ↦ congrArg ENNReal.ofReal ?_
  rw [← integral_indicator₀ hF]; congr 1 with x; by_cases hx : x ∈ F <;> simp [hx]

end VariationalAnisotropicTV

/-! ### Section 2: Norm Equivalence, Reshetnyak Representation, and Lebesgue Decomposition -/

section ReshetnyakAndLebesgueDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {H : E → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} {F : Set E}

/-- Lower bound comparing `anisotropicTotalVariationOn` with `totalVariationOn` when
`∀ v, α * ‖v‖ ≤ H v` (`α > 0`). -/
theorem mul_totalVariationOn_le_anisotropicTotalVariationOn
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {α : ℝ} (hα : 0 < α)
    (hαH : ∀ v, α * ‖v‖ ≤ H v) :
    ENNReal.ofReal α * totalVariationOn μ Ω u ≤ anisotropicTotalVariationOn H μ Ω u := by
  have hdual (z : E) : HypersurfaceRigidity.dualNorm H z ≤ α⁻¹ * ‖z‖ := by
    rw [HypersurfaceRigidity.dualNorm_def]
    refine csSup_le (HypersurfaceRigidity.dualNorm_set_nonempty hH z) ?_
    rintro _ ⟨v, hv : H v ≤ 1, rfl⟩
    have hvn : ‖v‖ ≤ α⁻¹ := by simpa using (le_inv_mul_iff₀ hα).mpr ((hαH v).trans hv)
    exact (real_inner_le_norm z v).trans <|
      (mul_le_mul_of_nonneg_left hvn (norm_nonneg z)).trans_eq (mul_comm _ _)
  rw [totalVariationOn_def, ENNReal.mul_iSup]
  refine iSup_le fun φ ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun hφ ↦ ?_
  let ψ : 𝓓(Ω, E) := α • φ
  have hψ (x : E) : HypersurfaceRigidity.dualNorm H (ψ x) ≤ 1 := by
    simp only [ψ, FunLike.coe_smul, Pi.smul_apply]
    rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H hα.le]
    exact (mul_le_mul_of_nonneg_left (hdual (φ x)) hα.le).trans
      ((mul_inv_cancel_left₀ hα.ne' _).le.trans (hφ x))
  rw [← ENNReal.ofReal_mul hα.le, show α * ∫ x, divergenceCLM φ x * u x ∂μ =
      ∫ x, divergenceCLM ψ x * u x ∂μ by simp [ψ, mul_assoc, integral_const_mul]]
  exact ofReal_integral_le_anisotropicTotalVariationOn ψ hψ

/-- Upper bound comparing `anisotropicTotalVariationOn` with `totalVariationOn` when
`∀ v, H v ≤ β * ‖v‖` (`β > 0`). -/
theorem anisotropicTotalVariationOn_le_mul_totalVariationOn
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) {β : ℝ} (hβ : 0 < β)
    (hHβ : ∀ v, H v ≤ β * ‖v‖) :
    anisotropicTotalVariationOn H μ Ω u ≤ ENNReal.ofReal β * totalVariationOn μ Ω u := by
  have hdual (z : E) : β⁻¹ * ‖z‖ ≤ HypersurfaceRigidity.dualNorm H z := by
    by_cases hz : z = 0; · simp [hz]
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let w : E := (β * ‖z‖)⁻¹ • z
    have hw : H w ≤ 1 := (hHβ w).trans_eq <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      field_simp [hβ.ne', hnz.ne']
    rw [HypersurfaceRigidity.dualNorm_def, show β⁻¹ * ‖z‖ = ⟪z, w⟫ by
      simp only [w, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hβ.ne', hnz.ne']]
    exact le_csSup (HypersurfaceRigidity.dualNorm_set_bddAbove hH z) ⟨w, hw, rfl⟩
  refine anisotropicTotalVariationOn_le_iff.mpr fun ψ hψ ↦ ?_
  let φ : 𝓓(Ω, E) := β⁻¹ • ψ
  have hφ (x : E) : ‖φ x‖ ≤ 1 := by
    simpa [φ, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)] using
      (hdual (ψ x)).trans (hψ x)
  rw [show ∫ x, divergenceCLM ψ x * u x ∂μ = β * ∫ x, divergenceCLM φ x * u x ∂μ by
      simp only [φ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul, mul_inv_cancel_left₀ hβ.ne'],
    ENNReal.ofReal_mul hβ.le]
  exact mul_le_mul_right (ofReal_integral_le_totalVariationOn φ hφ) _

/-- Lower bound comparing `anisotropicPerimeter` with `perimeter`. -/
theorem mul_perimeter_le_anisotropicPerimeter (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    {α : ℝ} (hα : 0 < α) (hαH : ∀ v, α * ‖v‖ ≤ H v) :
    ENNReal.ofReal α * perimeter μ Ω F ≤ anisotropicPerimeter H μ Ω F := by
  rw [anisotropicPerimeter_def, perimeter_def]
  exact mul_totalVariationOn_le_anisotropicTotalVariationOn hH hα hαH

/-- Upper bound comparing `anisotropicPerimeter` with `perimeter`. -/
theorem anisotropicPerimeter_le_mul_perimeter (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    {β : ℝ} (hβ : 0 < β) (hHβ : ∀ v, H v ≤ β * ‖v‖) :
    anisotropicPerimeter H μ Ω F ≤ ENNReal.ofReal β * perimeter μ Ω F := by
  rw [anisotropicPerimeter_def, perimeter_def]
  exact anisotropicTotalVariationOn_le_mul_totalVariationOn hH hβ hHβ

/-- Finiteness equivalence between `anisotropicTotalVariationOn` and `totalVariationOn`. -/
theorem anisotropicTotalVariationOn_lt_top_iff_totalVariationOn_lt_top
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    anisotropicTotalVariationOn H μ Ω u < ∞ ↔ totalVariationOn μ Ω u < ∞ := by
  obtain ⟨α, β, hα, hβ, hb⟩ := hH.exists_bounds
  refine ⟨fun h ↦ ?_, fun h ↦
    (anisotropicTotalVariationOn_le_mul_totalVariationOn hH hβ (fun v ↦ (hb v).2)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩
  have hmul := (mul_totalVariationOn_le_anisotropicTotalVariationOn hH hα
    (fun v ↦ (hb v).1)).trans_lt h
  by_contra htop
  rw [not_lt_top_iff.mp htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hα).ne'] at hmul
  exact lt_irrefl _ hmul

/-- Finiteness equivalence between `anisotropicPerimeter` and `perimeter`. -/
theorem anisotropicPerimeter_lt_top_iff_perimeter_lt_top
    (hH : HypersurfaceRigidity.IsAnisotropicNorm H) :
    anisotropicPerimeter H μ Ω F < ∞ ↔ perimeter μ Ω F < ∞ := by
  rw [anisotropicPerimeter_def, perimeter_def]
  exact anisotropicTotalVariationOn_lt_top_iff_totalVariationOn_lt_top hH

/-! #### Reshetnyak Integral Representation -/

private lemma exists_disjoint_open_superset_range {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (N : ℕ) {K : ℕ → Set X} (hK : ∀ k ≤ N, IsClosed (K k))
    (hdisj : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (K i) (K j)) :
    ∃ G : ℕ → Set X, (∀ k ≤ N, IsOpen (G k)) ∧ (∀ k ≤ N, K k ⊆ G k) ∧
      ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (G i) (G j) := by
  induction N with
  | zero =>
    exact ⟨fun _ ↦ univ, fun _ _ ↦ isOpen_univ, fun _ _ ↦ subset_univ _,
      fun i hi j hj hij ↦ (hij (Nat.le_zero.mp hi ▸ Nat.le_zero.mp hj ▸ rfl)).elim⟩
  | succ N ih =>
    obtain ⟨G, hGo, hKG, hGdisj⟩ := ih (fun k hk ↦ hK k (Nat.le_succ_of_le hk))
      (fun i hi j hj hij ↦ hdisj i (Nat.le_succ_of_le hi) j (Nat.le_succ_of_le hj) hij)
    let A : Set X := ⋃ k ∈ Finset.range (N + 1), K k
    have hAc : IsClosed A := isClosed_biUnion_finset fun k hk ↦
      hK k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hAK : Disjoint A (K (N + 1)) := disjoint_iUnion₂_left.mpr fun k hk ↦
      hdisj k (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (N + 1) le_rfl
        (Nat.ne_of_lt (Finset.mem_range.mp hk))
    obtain ⟨W₁, W₂, hW₁o, hW₂o, hAW₁, hKW₂, hWdisj⟩ :=
      normal_separation hAc (hK (N + 1) le_rfl) hAK
    refine ⟨fun k ↦ if k ≤ N then G k ∩ W₁ else W₂,
      fun k _ ↦ by dsimp only; split_ifs with h; exacts [(hGo k h).inter hW₁o, hW₂o],
      fun k hk ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · dsimp only; split_ifs with h
      · exact subset_inter (hKG k h)
          ((subset_biUnion_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans hAW₁)
      · exact (show k = N + 1 by omega) ▸ hKW₂
    · by_cases hiN : i ≤ N <;> by_cases hjN : j ≤ N
      · simp only [hiN, hjN, ite_true]
        exact (hGdisj i hiN j hjN hij).mono inter_subset_left inter_subset_left
      · simp only [hiN, hjN, ite_true, ite_false]; exact hWdisj.mono_left inter_subset_right
      · simp only [hiN, hjN, ite_false, ite_true]; exact hWdisj.symm.mono_right inter_subset_right
      · omega

omit [FiniteDimensional ℝ E] [MeasurableSpace E] in
private lemma continuous_finset_sup_inner (z : ℕ → E) (N : ℕ) :
    Continuous (fun v : E ↦
      (Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
        (fun j ↦ ⟪-z j, v⟫)) := by
  have hne := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)
  rw [show (fun v : E ↦ (Finset.range (N + 1)).sup' hne (fun j ↦ ⟪-z j, v⟫)) =
      (Finset.range (N + 1)).sup' hne (fun j (v : E) ↦ ⟪-z j, v⟫) by
    ext v; exact (Finset.sup'_apply hne (fun j (w : E) ↦ ⟪-z j, w⟫) v).symm]
  exact Continuous.finset_sup' hne fun _ _ ↦ continuous_const.inner continuous_id

omit [MeasurableSpace E] in
private lemma exists_dense_seq_wulffUnit (hH : IsSymmetricAnisotropicNorm H) :
    ∃ z : ℕ → E, z 0 = 0 ∧ (∀ m, HypersurfaceRigidity.dualNorm H (z m) ≤ 1) ∧
      ∀ v : E, (⨆ N : ℕ, ENNReal.ofReal
        ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
          (fun j ↦ ⟪-z j, v⟫))) = ENNReal.ofReal (H v) := by
  let W := HypersurfaceRigidity.wulffShape H 0 1
  have : Nonempty W := ⟨⟨0, by simp [W]⟩⟩
  obtain ⟨u_seq, hd⟩ := TopologicalSpace.exists_dense_seq W
  let z : ℕ → E := fun m ↦ match m with | 0 => 0 | k + 1 => (u_seq k : E)
  have hz : ∀ m, HypersurfaceRigidity.dualNorm H (z m) ≤ 1 := by
    rintro (_ | k); · simp [z]
    · have hmem : (u_seq k : E) ∈ W := (u_seq k).2
      rwa [HypersurfaceRigidity.mem_wulffShape, sub_zero] at hmem
  refine ⟨z, rfl, hz, fun v ↦ ?_⟩
  let f : ℕ → ℝ := fun N ↦
    (Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      (fun j ↦ ⟪-z j, v⟫)
  have hf_le (N : ℕ) : f N ≤ H v := Finset.sup'_le _ _ fun j _ ↦
    (HypersurfaceRigidity.inner_le_dualNorm_mul hH.toIsAnisotropicNorm (-z j) v).trans <| by
      rw [dualNorm_neg_of_even hH.map_neg]
      exact (mul_le_mul_of_nonneg_right (hz j) (hH.toIsAnisotropicNorm.nonneg v)).trans_eq
        (one_mul _)
  refine le_antisymm (iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (hf_le N)) ?_
  rw [← dualNorm_dualNorm_apply hH.toIsAnisotropicNorm v, HypersurfaceRigidity.dualNorm_def]
  have hlim : ∀ r ∈ (fun y ↦ ⟪v, y⟫) '' {y : E | HypersurfaceRigidity.dualNorm H y ≤ 1},
      ∀ δ > (0 : ℝ), ENNReal.ofReal (r - δ) ≤ ⨆ N : ℕ, ENNReal.ofReal (f N) := by
    rintro _ ⟨y, hy : HypersurfaceRigidity.dualNorm H y ≤ 1, rfl⟩ δ hδ
    have hnyW : -y ∈ W := by simpa [W, dualNorm_neg_of_even hH.map_neg] using hy
    obtain ⟨k, hk⟩ := hd.exists_dist_lt (⟨-y, hnyW⟩ : W) (by positivity : 0 < δ / (‖v‖ + 1))
    rw [Subtype.dist_eq, dist_eq_norm] at hk
    have hdiff : ⟪v, y⟫ - ⟪-z (k + 1), v⟫ ≤ δ := by
      rw [show ⟪v, y⟫ - ⟪-z (k + 1), v⟫ = ⟪v, y + (u_seq k : E)⟫ by
        simp only [z, inner_neg_left, sub_neg_eq_add]
        rw [real_inner_comm v (u_seq k : E), ← inner_add_right]]
      calc ⟪v, y + (u_seq k : E)⟫ ≤ ‖v‖ * ‖y + (u_seq k : E)‖ := real_inner_le_norm _ _
        _ = ‖v‖ * ‖-y - (u_seq k : E)‖ := by congr 1; rw [← norm_neg]; congr 1; abel
        _ ≤ ‖v‖ * (δ / (‖v‖ + 1)) := mul_le_mul_of_nonneg_left hk.le (norm_nonneg v)
        _ ≤ δ := by
            rw [← mul_div_assoc]; exact div_le_of_le_mul₀ (by positivity) hδ.le (by linarith)
    refine le_iSup_of_le (k + 1) (ENNReal.ofReal_le_ofReal ?_)
    have hle_f : ⟪-z (k + 1), v⟫ ≤ f (k + 1) :=
      Finset.le_sup' (fun j ↦ ⟪-z j, v⟫) (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))
    dsimp only at *; linarith
  have hsup_le : ∀ r ∈ (fun y ↦ ⟪v, y⟫) '' {y : E | HypersurfaceRigidity.dualNorm H y ≤ 1},
      ENNReal.ofReal r ≤ ⨆ N : ℕ, ENNReal.ofReal (f N) := fun r hr ↦
    le_of_tendsto (tendsto_ofReal_sub_nhdsGT r)
      (Filter.eventually_of_mem self_mem_nhdsWithin (hlim r hr))
  set S := (fun y ↦ ⟪v, y⟫) '' {y : E | HypersurfaceRigidity.dualNorm H y ≤ 1}
  have hSne := HypersurfaceRigidity.dualNorm_set_nonempty
    (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH.toIsAnisotropicNorm) v
  refine le_of_tendsto (tendsto_ofReal_sub_nhdsGT (sSup S)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self (sSup S) hδ)
  exact (ENNReal.ofReal_le_ofReal hr.le).trans (hsup_le r hrS)

private lemma setLIntegral_finsetSup_le_anisotropicTotalVariationOn [BorelSpace E]
    (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    {z : ℕ → E} (hz0 : z 0 = 0) (hz : ∀ m, HypersurfaceRigidity.dualNorm H (z m) ≤ 1)
    {L : Set Ω} (hL : IsCompact L) (N : ℕ) :
    ∫⁻ x in L, ENNReal.ofReal ((Finset.range (N + 1)).sup'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
        (fun j ↦ ⟪-z j, polarDensity μ Ω u x⟫)) ∂variationMeasure μ Ω u ≤
      anisotropicTotalVariationOn H μ Ω u := by
  classical
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure μ Ω u; set σ := polarDensity μ Ω u
  have hneN : (Finset.range (N + 1)).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)
  let f : E → ℝ := fun v ↦ (Finset.range (N + 1)).sup' hneN (fun j ↦ ⟪-z j, v⟫)
  have hf_cont : Continuous f := continuous_finset_sup_inner z N
  have hf_nonneg (v : E) : 0 ≤ f v := by
    simpa only [hz0, neg_zero, inner_zero_left] using
      Finset.le_sup' (fun j ↦ ⟪-z j, v⟫) (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  obtain ⟨_, β, _, hβ, hHβ⟩ := hH.toIsAnisotropicNorm.exists_bounds
  have hHσ_le : ∀ᵐ x ∂lam, H (σ x) ≤ β :=
    (ae_norm_polarDensity_eq_one hu hfin).mono fun x hx ↦
      (hHβ (σ x)).2.trans_eq (by rw [hx, mul_one])
  have hf_le_H (v : E) : f v ≤ H v := Finset.sup'_le _ _ fun j _ ↦
    (HypersurfaceRigidity.inner_le_dualNorm_mul hH.toIsAnisotropicNorm (-z j) v).trans <| by
      rw [dualNorm_neg_of_even hH.map_neg]
      exact (mul_le_mul_of_nonneg_right (hz j) (hH.toIsAnisotropicNorm.nonneg v)).trans_eq
        (one_mul _)
  have hLm : MeasurableSet L := hL.isClosed.measurableSet
  have hLfin : lam L ≠ ∞ := hL.measure_lt_top.ne
  have hf_intOn : IntegrableOn (fun x ↦ f (σ x)) L lam :=
    Measure.integrableOn_of_bounded hLfin
      (hf_cont.measurable.comp measurable_polarDensity).aestronglyMeasurable (M := β)
      (ae_restrict_of_ae (hHσ_le.mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (hf_nonneg _)]; exact (hf_le_H _).trans hx))
  rw [← ofReal_integral_eq_lintegral_ofReal hf_intOn
    (Eventually.of_forall fun x ↦ hf_nonneg (σ x))]
  set I := ∫ x in L, f (σ x) ∂lam
  refine le_of_tendsto (tendsto_ofReal_sub_nhdsGT I) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let M_set : ℕ → Set Ω := fun k ↦ {x ∈ L | f (σ x) = ⟪-z k, σ x⟫}
  have hMm (k : ℕ) : MeasurableSet (M_set k) :=
    hLm.inter (measurableSet_eq_fun (hf_cont.measurable.comp measurable_polarDensity)
      ((continuous_const.inner continuous_id).measurable.comp measurable_polarDensity))
  let B : ℕ → Set Ω := fun k ↦ M_set k \ ⋃ j ∈ Finset.range k, M_set j
  have hBm (k : ℕ) : MeasurableSet (B k) :=
    (hMm k).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hMm j)
  have hB_sub_L (k : ℕ) : B k ⊆ L := fun _ hx ↦ hx.1.1
  have hB_disj : Pairwise (Function.onFun Disjoint B) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact disjoint_left.mpr fun _ hxi hxj ↦ hxj.2 (mem_biUnion (Finset.mem_range.mpr hlt) hxi.1)
    · exact disjoint_left.mpr fun _ hxi hxj ↦ hxi.2 (mem_biUnion (Finset.mem_range.mpr hgt) hxj.1)
  have hB_union : (⋃ k ∈ Finset.range (N + 1), B k) = L := by
    ext x; refine ⟨?_, fun hxL ↦ ?_⟩
    · rintro ⟨_, ⟨k, rfl⟩, _, ⟨_, rfl⟩, hxB⟩; exact hB_sub_L k hxB
    · obtain ⟨j, hj, hxj⟩ := Finset.exists_mem_eq_sup' hneN (fun j ↦ ⟪-z j, σ x⟫)
      have hex : ∃ k, k < N + 1 ∧ x ∈ M_set k := ⟨j, Finset.mem_range.mp hj, hxL, hxj⟩
      have hk₀ := Nat.find_spec hex
      refine mem_biUnion (Finset.mem_range.mpr hk₀.1) ⟨hk₀.2, ?_⟩
      rintro ⟨_, ⟨m, rfl⟩, _, ⟨hm, rfl⟩, hxm⟩
      exact Nat.find_min hex (Finset.mem_range.mp hm) ⟨(Finset.mem_range.mp hm).trans hk₀.1, hxm⟩
  let δ : ℝ := ε / (4 * β * ((N : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  choose K hKB hKc hBK using fun k : ℕ ↦
    (hBm k).exists_isCompact_sdiff_lt (ne_top_of_le_ne_top hLfin (measure_mono (hB_sub_L k))) hδ0
  obtain ⟨G, hGo, hKG, hGdisj⟩ := exists_disjoint_open_superset_range N
    (fun k _ ↦ (hKc k).isClosed) (fun i _ j _ hij ↦ (hB_disj hij).mono (hKB i) (hKB j))
  choose O hKO hOo _ hOK using fun k : ℕ ↦
    (hKc k).isClosed.measurableSet.exists_isOpen_sdiff_lt ((hKc k).measure_lt_top (μ := lam)).ne hδ0
  let V : ℕ → Set Ω := fun k ↦ O k ∩ G k
  have hVo (k : ℕ) (hk : k ≤ N) : IsOpen (V k) := (hOo k).inter (hGo k hk)
  have hKV (k : ℕ) (hk : k ≤ N) : K k ⊆ V k := subset_inter (hKO k) (hKG k hk)
  have hVK (k : ℕ) : lam (V k \ K k) ≤ ENNReal.ofReal δ :=
    (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans (hOK k).le
  have hVdisj : ∀ i ≤ N, ∀ j ≤ N, i ≠ j → Disjoint (V i) (V j) :=
    fun i hi j hj hij ↦ (hGdisj i hi j hj hij).mono inter_subset_right inter_subset_right
  have hχ_ex (k : ℕ) : ∃ χ : 𝓓(Ω, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (k ≤ N → ∀ x ∈ K k, χ x = 1) ∧ (k ≤ N → tsupport (χ : E → ℝ) ⊆ ((↑) : Ω → E) '' V k) := by
    by_cases hk : k ≤ N
    · obtain ⟨χ, hχ01, hχ1, hχs⟩ := exists_cutoff_tsupport_subset (Ω := Ω) (n := ⊤)
        ((hKc k).image continuous_subtype_val) (Ω.isOpen.isOpenMap_subtype_val _ (hVo k hk))
        (image_mono (hKV k hk)) (Subtype.coe_image_subset _ _)
      exact ⟨χ, hχ01, fun _ y hy ↦ hχ1.self_of_nhdsSet (y : E) (mem_image_of_mem _ hy),
        fun _ ↦ hχs⟩
    · exact ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun h ↦ (hk h).elim, fun h ↦ (hk h).elim⟩
  choose χ hχ01 hχ1 hχs using hχ_ex
  let φ_k : ℕ → 𝓓(Ω, E) := fun k ↦ postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (z k)) (χ k)
  let φ : 𝓓(Ω, E) := ∑ k ∈ Finset.range (N + 1), φ_k k
  have hφ_adm (x : E) : HypersurfaceRigidity.dualNorm H (φ x) ≤ 1 := by
    rw [show φ x = ∑ k ∈ Finset.range (N + 1), χ k x • z k by simp [φ, φ_k]]
    by_cases hex_k : ∃ k₀ ∈ Finset.range (N + 1), x ∈ ((↑) : Ω → E) '' V k₀
    · obtain ⟨k₀, hk₀, hxV⟩ := hex_k
      have hk₀N : k₀ ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)
      have heq_single : (∑ k ∈ Finset.range (N + 1), χ k x • z k) = χ k₀ x • z k₀ := by
        refine Finset.sum_eq_single k₀ (fun k hk hne ↦ ?_) (fun h ↦ (h hk₀).elim)
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hxnot : x ∉ ((↑) : Ω → E) '' V k := by
          rintro ⟨y, hy, rfl⟩; obtain ⟨y₀, hy₀, hyEq⟩ := hxV; cases Subtype.val_injective hyEq
          exact disjoint_left.mp (hVdisj k₀ hk₀N k hkN hne.symm) hy₀ hy
        rw [image_eq_zero_of_notMem_tsupport fun ht ↦ hxnot (hχs k hkN ht), zero_smul]
      rw [heq_single, HypersurfaceRigidity.dualNorm_smul_of_nonneg H (hχ01 k₀ x).1]
      exact (mul_le_of_le_one_left
        (HypersurfaceRigidity.dualNorm_nonneg hH.toIsAnisotropicNorm _) (hχ01 k₀ x).2).trans
        (hz k₀)
    · push Not at hex_k
      rw [Finset.sum_eq_zero fun k hk ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun ht ↦
          hex_k k hk (hχs k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ht), zero_smul],
        HypersurfaceRigidity.dualNorm_zero]
      exact zero_le_one
  have hint_φk (k : ℕ) : Integrable (fun x : Ω ↦ χ k x * ⟪-z k, σ x⟫) lam := by
    have h1 := (φ_k k).integrable_inner_subtype
      (locallyIntegrable_polarDensity (μ := μ) (Ω := Ω) (u := u))
    exact h1.neg.congr (Eventually.of_forall fun x ↦ by
      simp [φ_k, σ, real_inner_smul_left, inner_neg_left])
  have hpair : ∫ x, divergenceCLM φ x * u x ∂μ =
      ∑ k ∈ Finset.range (N + 1), ∫ x : Ω, χ k x * ⟪-z k, σ x⟫ ∂lam := by
    rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin φ, ← integral_neg,
      show (fun x : Ω ↦ -⟪φ x, σ x⟫) =
        fun x : Ω ↦ ∑ k ∈ Finset.range (N + 1), χ k x * ⟪-z k, σ x⟫ by
          ext x
          have hsum : (φ : E → E) x = ∑ k ∈ Finset.range (N + 1), χ k x • z k := by simp [φ, φ_k]
          rw [hsum, sum_inner, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [real_inner_smul_left, inner_neg_left, mul_neg],
      integral_finsetSum _ fun k _ ↦ hint_φk k]
  have hI_sum : I = ∑ k ∈ Finset.range (N + 1), ∫ x in B k, f (σ x) ∂lam := by
    dsimp [I]; rw [← hB_union, integral_biUnion_finset (Finset.range (N + 1)) (fun k _ ↦ hBm k)
      (hB_disj.set_pairwise _) fun k _ ↦ hf_intOn.mono_set (hB_sub_L k)]
  have hterm_bound : ∀ k ∈ Finset.range (N + 1),
      (∫ x in B k, f (σ x) ∂lam) - 2 * β * δ ≤ ∫ x : Ω, χ k x * ⟪-z k, σ x⟫ ∂lam := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hVm : MeasurableSet (V k) := (hVo k hkN).measurableSet
    have hKm : MeasurableSet (K k) := (hKc k).isClosed.measurableSet
    have hsupp_V : ∫ x : Ω, χ k x * ⟪-z k, σ x⟫ ∂lam = ∫ x in V k, χ k x * ⟪-z k, σ x⟫ ∂lam :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxV ↦ by
        have h0 : (χ k : E → ℝ) (x : E) = 0 := image_eq_zero_of_notMem_tsupport fun ht ↦ hxV (by
          obtain ⟨y, hy, hEq⟩ := hχs k hkN ht; exact Subtype.val_injective hEq ▸ hy)
        simp [h0]).symm
    have hg_intV : IntegrableOn (fun x : Ω ↦ χ k x * ⟪-z k, σ x⟫) (V k) lam :=
      (hint_φk k).integrableOn
    have hsplit_V : ∫ x in V k, χ k x * ⟪-z k, σ x⟫ ∂lam =
        (∫ x in K k, f (σ x) ∂lam) + ∫ x in V k \ K k, χ k x * ⟪-z k, σ x⟫ ∂lam := by
      conv_lhs => rw [← union_sdiff_cancel (hKV k hkN)]
      rw [setIntegral_union disjoint_sdiff_self_right (hVm.diff hKm)
        (hg_intV.mono_set (hKV k hkN)) (hg_intV.mono_set sdiff_subset)]
      exact congrArg (· + _) (setIntegral_congr_fun hKm fun x hxK ↦ by
        rw [hχ1 k hkN x hxK, one_mul, ((hKB k hxK).1.2).symm])
    have hsplit_B : ∫ x in B k, f (σ x) ∂lam =
        (∫ x in K k, f (σ x) ∂lam) + ∫ x in B k \ K k, f (σ x) ∂lam := by
      conv_lhs => rw [← union_sdiff_cancel (hKB k)]
      rw [setIntegral_union disjoint_sdiff_self_right ((hBm k).diff hKm)
        (hf_intOn.mono_set ((hKB k).trans (hB_sub_L k)))
        (hf_intOn.mono_set (sdiff_subset.trans (hB_sub_L k)))]
    have hB_err : ∫ x in B k \ K k, f (σ x) ∂lam ≤ β * δ := by
      have hle1 : ‖∫ x in B k \ K k, f (σ x) ∂lam‖ ≤ β * lam.real (B k \ K k) :=
        norm_setIntegral_le_of_norm_le_const_ae ((hBK k).trans_le le_top)
          (ae_restrict_of_ae (hHσ_le.mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (hf_nonneg _)]; exact (hf_le_H _).trans hx))
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hle1).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ.le (hBK k).le) hβ.le))
    have hV_err : -(β * δ) ≤ ∫ x in V k \ K k, χ k x * ⟪-z k, σ x⟫ ∂lam := by
      have hin_le (v : E) : ‖⟪-z k, v⟫‖ ≤ H v := by
        rw [Real.norm_eq_abs, abs_le]
        have hpos (w : E) (hw : HypersurfaceRigidity.dualNorm H w ≤ 1) : ⟪w, v⟫ ≤ H v :=
          (HypersurfaceRigidity.inner_le_dualNorm_mul hH.toIsAnisotropicNorm w v).trans
            ((mul_le_mul_of_nonneg_right hw (hH.toIsAnisotropicNorm.nonneg v)).trans_eq
              (one_mul _))
        refine ⟨?_, hpos (-z k) (by rw [dualNorm_neg_of_even hH.map_neg]; exact hz k)⟩
        rw [inner_neg_left]; linarith [hpos (z k) (hz k)]
      have hle2 : ‖∫ x in V k \ K k, χ k x * ⟪-z k, σ x⟫ ∂lam‖ ≤ β * lam.real (V k \ K k) :=
        norm_setIntegral_le_of_norm_le_const_ae ((hVK k).trans_lt ENNReal.ofReal_lt_top)
          (ae_restrict_of_ae (hHσ_le.mono fun x hx ↦ by
            rw [norm_mul, Real.norm_of_nonneg (hχ01 k x).1]
            exact (mul_le_mul (hχ01 k x).2 ((hin_le (σ x)).trans hx) (norm_nonneg _)
              zero_le_one).trans_eq (one_mul β)))
      have habs := (Real.norm_eq_abs _ ▸ hle2).trans
        (mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal hδ.le (hVK k)) hβ.le)
      linarith [(abs_le.mp habs).1]
    rw [hsupp_V, hsplit_V, hsplit_B]; linarith
  have htotal : I - ε ≤ ∫ x, divergenceCLM φ x * u x ∂μ := by
    rw [hpair, hI_sum]
    have hsum_le := Finset.sum_le_sum hterm_bound
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hcalc : ((N : ℝ) + 1) * (2 * β * δ) = ε / 2 := by dsimp [δ]; field_simp [hβ.ne']; ring
    push_cast at hsum_le; linarith
  exact (ENNReal.ofReal_le_ofReal htotal).trans
    (ofReal_integral_le_anisotropicTotalVariationOn φ hφ_adm)

/-- **Reshetnyak integral representation of anisotropic total variation.** For a symmetric
anisotropic norm `H` and any `u` locally integrable on `Ω` with locally finite variation there,
`|Du|_H(Ω) = ∫_Ω H(σ_u) d|Du|`. -/
theorem anisotropicTotalVariationOn_eq_lintegral_polarDensity [BorelSpace E]
    (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :
    anisotropicTotalVariationOn H μ Ω u =
      ∫⁻ x : Ω, ENNReal.ofReal (H (polarDensity μ Ω u x)) ∂variationMeasure μ Ω u := by
  have := Ω.isOpen.locallyCompactSpace
  refine le_antisymm ?_ ?_
  · refine anisotropicTotalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
    rw [integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin φ, ← integral_neg]
    refine TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
      (lintegral_mono fun x ↦ ?_)
    rw [← inner_neg_left]; refine ENNReal.ofReal_le_ofReal ?_
    exact (HypersurfaceRigidity.inner_le_dualNorm_mul hH.toIsAnisotropicNorm _ _).trans <| by
      rw [dualNorm_neg_of_even hH.map_neg]
      exact (mul_le_mul_of_nonneg_right (hφ x) (hH.toIsAnisotropicNorm.nonneg _)).trans_eq
        (one_mul _)
  · obtain ⟨z, hz0, hz, hz_sup⟩ := exists_dense_seq_wulffUnit hH
    let f : ℕ → Ω → ℝ≥0∞ := fun N x ↦ ENNReal.ofReal
      ((Finset.range (N + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
        (fun j ↦ ⟪-z j, polarDensity μ Ω u x⟫))
    have hf_meas (N : ℕ) : Measurable (f N) := ENNReal.measurable_ofReal.comp
      ((continuous_finset_sup_inner z N).measurable.comp measurable_polarDensity)
    have hf_mono : Monotone f := fun N₁ N₂ hle x ↦ ENNReal.ofReal_le_ofReal
      (Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hle 1))
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N₁)))
    let KΩ := CompactExhaustion.choice Ω
    have hg_meas : Measurable (fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω u x))) :=
      ENNReal.measurable_ofReal.comp
        (hH.toIsAnisotropicNorm.continuous.measurable.comp measurable_polarDensity)
    have hExhaust : ∫⁻ x : Ω, ENNReal.ofReal (H (polarDensity μ Ω u x)) ∂variationMeasure μ Ω u =
        ⨆ n : ℕ, ∫⁻ x in KΩ n, ENNReal.ofReal (H (polarDensity μ Ω u x))
          ∂variationMeasure μ Ω u := by
      simp_rw [← lintegral_indicator (KΩ.isCompact _).isClosed.measurableSet]
      rw [← lintegral_iSup (fun n ↦ hg_meas.indicator (KΩ.isCompact n).isClosed.measurableSet)
        fun i j hij ↦ indicator_le_indicator_of_subset (KΩ.subset hij) (fun _ ↦ zero_le)]
      refine lintegral_congr fun x ↦ le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ _ x)
      obtain ⟨n, hxn⟩ := mem_iUnion.mp (KΩ.iUnion_eq ▸ mem_univ x)
      exact le_iSup_of_le n (by rw [indicator_of_mem hxn])
    rw [hExhaust]; refine iSup_le fun n ↦ ?_
    calc ∫⁻ x in KΩ n, ENNReal.ofReal (H (polarDensity μ Ω u x)) ∂variationMeasure μ Ω u
        = ∫⁻ x in KΩ n, (⨆ N : ℕ, f N x) ∂variationMeasure μ Ω u := by simp_rw [f, hz_sup]
      _ = ⨆ N : ℕ, ∫⁻ x in KΩ n, f N x ∂variationMeasure μ Ω u := lintegral_iSup hf_meas hf_mono
      _ ≤ anisotropicTotalVariationOn H μ Ω u := iSup_le fun N ↦
          setLIntegral_finsetSup_le_anisotropicTotalVariationOn hH hu hfin hz0 hz
            (KΩ.isCompact n) N

/-! #### Anisotropic Variation Measure, Singular Part, and Lebesgue Decomposition -/

section MeasureAndLebesgue

variable [BorelSpace E]

/-- The **anisotropic variation measure** `|Du|_H = H(σ_u) |Du|` on `Ω`. -/
@[expose] def anisotropicVariationMeasure (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    Measure Ω :=
  (variationMeasure μ Ω u).withDensity fun x ↦ ENNReal.ofReal (H (polarDensity μ Ω u x))

/-- Definitional unfolding of `PaperLib.AnisotropicBV.anisotropicVariationMeasure`. -/
theorem anisotropicVariationMeasure_def (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ) :
    anisotropicVariationMeasure H μ Ω u =
      (variationMeasure μ Ω u).withDensity fun x ↦ ENNReal.ofReal (H (polarDensity μ Ω u x)) := rfl

/-- Evaluation of `anisotropicVariationMeasure` on a measurable subset `s ⊆ Ω`. -/
@[simp, grind =] theorem anisotropicVariationMeasure_apply {s : Set Ω} (hs : MeasurableSet s) :
    anisotropicVariationMeasure H μ Ω u s =
      ∫⁻ x in s, ENNReal.ofReal (H (polarDensity μ Ω u x)) ∂variationMeasure μ Ω u :=
  withDensity_apply _ hs

/-- Total mass of `anisotropicVariationMeasure` equals `anisotropicTotalVariationOn`. -/
theorem anisotropicVariationMeasure_univ (hH : IsSymmetricAnisotropicNorm H)
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :
    anisotropicVariationMeasure H μ Ω u univ = anisotropicTotalVariationOn H μ Ω u := by
  rw [anisotropicVariationMeasure_apply MeasurableSet.univ, Measure.restrict_univ,
    anisotropicTotalVariationOn_eq_lintegral_polarDensity hH hu hfin]

/-- Isotropic specialization of `anisotropicVariationMeasure` for locally BV `u`. -/
theorem anisotropicVariationMeasure_norm (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :
    anisotropicVariationMeasure (norm : E → ℝ) μ Ω u = variationMeasure μ Ω u := by
  have hae : (fun x : Ω ↦ ENNReal.ofReal ‖polarDensity μ Ω u x‖) =ᵐ[variationMeasure μ Ω u]
      (1 : Ω → ℝ≥0∞) := (ae_norm_polarDensity_eq_one hu hfin).mono fun x hx ↦ by simp [hx]
  rw [anisotropicVariationMeasure_def, withDensity_congr_ae hae, withDensity_one]

/-- The **singular anisotropic variation** `∫_Ω H(σ_u) d(|Du|.singularPart ν)` of `u` on `Ω`. -/
@[expose] def anisotropicSingularVariationOn (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ)
    (ν : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ x : Ω, ENNReal.ofReal (H (polarDensity μ Ω u x)) ∂(variationMeasure μ Ω u).singularPart ν

/-- Definitional unfolding of `PaperLib.AnisotropicBV.anisotropicSingularVariationOn`. -/
theorem anisotropicSingularVariationOn_def (H : E → ℝ) (μ : Measure E) (Ω : Opens E) (u : E → ℝ)
    (ν : Measure Ω) :
    anisotropicSingularVariationOn H μ Ω u ν =
      ∫⁻ x : Ω, ENNReal.ofReal (H (polarDensity μ Ω u x))
        ∂(variationMeasure μ Ω u).singularPart ν := rfl

/-- Isotropic specialization of `anisotropicSingularVariationOn` for locally BV `u`. -/
theorem anisotropicSingularVariationOn_norm (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) (ν : Measure Ω) :
    anisotropicSingularVariationOn (norm : E → ℝ) μ Ω u ν =
      (variationMeasure μ Ω u).singularPart ν univ := by
  have hae : (fun x : Ω ↦ ENNReal.ofReal ‖polarDensity μ Ω u x‖) =ᵐ[
      (variationMeasure μ Ω u).singularPart ν] fun _ ↦ (1 : ℝ≥0∞) :=
    Filter.Eventually.filter_mono (ae_mono (Measure.singularPart_le _ _))
      ((ae_norm_polarDensity_eq_one hu hfin).mono fun x hx ↦ by simp [hx])
  rw [anisotropicSingularVariationOn_def, lintegral_congr_ae hae, lintegral_one]

/-- **Lebesgue decomposition of anisotropic total variation** relative to any `σ`-finite reference
measure `ν` on `Ω`. -/
theorem anisotropicTotalVariationOn_eq_lintegral_acDerivativeDensity_add_singular
    (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞)
    (ν : Measure Ω) [SigmaFinite ν] :
    anisotropicTotalVariationOn H μ Ω u =
      (∫⁻ x : Ω, ENNReal.ofReal (H (acDerivativeDensity μ Ω u ν x)) ∂ν) +
        anisotropicSingularVariationOn H μ Ω u ν := by
  have := Ω.isOpen.locallyCompactSpace
  have hg_meas : Measurable (fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω u x))) :=
    ENNReal.measurable_ofReal.comp
      (hH.toIsAnisotropicNorm.continuous.measurable.comp measurable_polarDensity)
  rw [anisotropicTotalVariationOn_eq_lintegral_polarDensity hH hu hfin,
    anisotropicSingularVariationOn_def]
  set lam := variationMeasure μ Ω u
  rw [← Measure.rnDeriv_add_singularPart lam ν, lintegral_add_measure,
    Measure.rnDeriv_add_singularPart lam ν,
    lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv lam ν) hg_meas]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top lam ν] with x htop
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ← hH.toIsAnisotropicNorm.map_smul_of_nonneg ENNReal.toReal_nonneg, acDerivativeDensity_def]

/-- Ambient-domain Lebesgue decomposition of `anisotropicTotalVariationOn` with respect to
`μ.comap Subtype.val`, integrated over `(Ω : Set E)` against `μ`. -/
theorem anisotropicTotalVariationOn_eq_setLIntegral_extend_add_singular
    [IsFiniteMeasureOnCompacts μ] (hH : IsSymmetricAnisotropicNorm H)
    (hu : LocallyIntegrableOn u Ω μ)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U u ≠ ∞) :
    anisotropicTotalVariationOn H μ Ω u =
      (∫⁻ x in (Ω : Set E),
          ENNReal.ofReal (H (Function.extend (Subtype.val : Ω → E)
            (acDerivativeDensity μ Ω u (μ.comap Subtype.val)) 0 x)) ∂μ) +
        anisotropicSingularVariationOn H μ Ω u (μ.comap Subtype.val) := by
  have := Ω.isOpen.locallyCompactSpace
  rw [anisotropicTotalVariationOn_eq_lintegral_acDerivativeDensity_add_singular hH hu hfin
      (μ.comap (Subtype.val : Ω → E))]
  congr 1
  have hsub := lintegral_subtype_comap (μ := μ) Ω.isOpen.measurableSet
    fun x ↦ ENNReal.ofReal (H (Function.extend (Subtype.val : Ω → E)
      (acDerivativeDensity μ Ω u (μ.comap Subtype.val)) 0 x))
  rw [← hsub]; exact lintegral_congr fun x ↦ by simp only [Subtype.val_injective.extend_apply]

/-- A weakly differentiable function has zero singular anisotropic variation on `Ω`. -/
theorem HasWeakFDerivOn.anisotropicSingularVariationOn_eq_zero [μ.IsAddHaarMeasure]
    {U : E → E →L[ℝ] ℝ} (hw : HasWeakFDerivOn μ Ω u U) :
    anisotropicSingularVariationOn H μ Ω u (μ.comap Subtype.val) = 0 := by
  have := Ω.isOpen.locallyCompactSpace
  rw [anisotropicSingularVariationOn_def, hw.variationMeasure_eq_withDensity,
    Measure.singularPart_eq_zero_of_ac (withDensity_absolutelyContinuous _ _),
    lintegral_zero_measure]

/-- **Pure-AC representation for Sobolev / weakly differentiable functions.** -/
theorem HasWeakFDerivOn.anisotropicTotalVariationOn_eq_setLIntegral
    [μ.IsAddHaarMeasure] (hH : IsSymmetricAnisotropicNorm H) {g : E → E}
    (hw : HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (g x))) :
    anisotropicTotalVariationOn H μ Ω u =
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (H (g x)) ∂μ := by
  have := Ω.isOpen.locallyCompactSpace
  have hΩ := Ω.isOpen.measurableSet
  set ν := μ.comap (Subtype.val : Ω → E)
  have hvar : variationMeasure μ Ω u = ν.withDensity (fun x : Ω ↦ ‖g x‖ₑ) := by
    rw [hw.variationMeasure_eq_withDensity]; congr 1 with x
    simp [← ofReal_norm, innerSL_apply_norm]
  have hgm : AEStronglyMeasurable (fun x : Ω ↦ g x) ν := by
    have hg := hw.locallyIntegrableOn_gradient.aestronglyMeasurable
    rw [← map_comap_subtype_coe hΩ] at hg
    exact (MeasurableEmbedding.subtype_coe hΩ).aestronglyMeasurable_map_iff.mp hg
  have hg_meas : Measurable (fun x : Ω ↦ ENNReal.ofReal (H (polarDensity μ Ω u x))) :=
    ENNReal.measurable_ofReal.comp
      (hH.toIsAnisotropicNorm.continuous.measurable.comp measurable_polarDensity)
  rw [anisotropicTotalVariationOn_eq_lintegral_polarDensity hH hw.locallyIntegrableOn
      (fun K hK hKΩ ↦ hw.exists_totalVariationOn_ne_top hK hKΩ),
    hvar, lintegral_withDensity_eq_lintegral_mul₀ hgm.eNorm hg_meas.aemeasurable,
    ← lintegral_subtype_comap hΩ]
  refine lintegral_congr_ae (hw.ae_norm_smul_polarDensity_eq.mono fun x hx ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← hH.toIsAnisotropicNorm.map_smul_of_nonneg (norm_nonneg _), hx]

/-- For any locally Lipschitz function `u` on `Ω`, `|Du|_H(Ω) = ∫_Ω H(∇u(x)) dμ(x)`. -/
theorem LocallyLipschitzOn.anisotropicTotalVariationOn_eq_setLIntegral_gradient
    [μ.IsAddHaarMeasure] (hH : IsSymmetricAnisotropicNorm H) (hu : LocallyLipschitzOn Ω u) :
    anisotropicTotalVariationOn H μ Ω u =
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal (H (gradient u x)) ∂μ := by
  have hfd : fderiv ℝ u = fun x ↦ innerSL ℝ (gradient u x) := funext fun _ ↦ toDual_gradient.symm
  have hw : HasWeakFDerivOn μ Ω u (fun x ↦ innerSL ℝ (gradient u x)) :=
    hfd ▸ LocallyLipschitzOn.hasWeakFDerivOn_fderiv (μ := μ) (Ω := Ω) hu
  exact HasWeakFDerivOn.anisotropicTotalVariationOn_eq_setLIntegral hH hw

/-! #### De Giorgi Reduced-Boundary Formula and Half-Space Perimeter -/

/-- **De Giorgi reduced-boundary formula for anisotropic perimeter**
(using `outerNormalBorel`). -/
theorem HasLocallyFinitePerimeterOn.anisotropicPerimeter_eq_setLIntegral_reducedBoundary
    (hH : IsSymmetricAnisotropicNorm H) (hF : HasLocallyFinitePerimeterOn volume Ω F) :
    anisotropicPerimeter H volume Ω F =
      ∫⁻ x in reducedBoundary volume Ω F,
        ENNReal.ofReal (H (outerNormalBorel volume Ω F x)) ∂μHE[finrank ℝ E - 1] := by
  rw [anisotropicPerimeter_def, anisotropicTotalVariationOn_eq_lintegral_polarDensity hH
    hF.locallyIntegrableOn (fun _ ↦ hF.exists_opens_totalVariationOn_ne_top)]
  have hae : (fun y : Ω ↦ ENNReal.ofReal (H (polarDensity volume Ω (F.indicator 1) y))) =ᵐ[
      variationMeasure volume Ω (F.indicator 1)]
      fun y : Ω ↦ ENNReal.ofReal (H (outerNormalBorel volume Ω F (y : E))) :=
    ae_outerNormalBorel_eq_neg_polarDensity.mono fun y hy ↦ by dsimp only; rw [hy, hH.map_neg]
  have hm : Measurable (fun x : E ↦ ENNReal.ofReal (H (outerNormalBorel volume Ω F x))) :=
    ENNReal.measurable_ofReal.comp
      (hH.toIsAnisotropicNorm.continuous.measurable.comp measurable_outerNormalBorel)
  rw [lintegral_congr_ae hae, ← lintegral_map hm measurable_subtype_coe,
    map_variationMeasure_eq_restrict_reducedBoundary Ω F]

/-- **De Giorgi reduced-boundary formula** written directly with `TauCeti.outerNormal`. -/
theorem HasLocallyFinitePerimeterOn.anisotropicPerimeter_eq_setLIntegral_outerNormal
    (hH : IsSymmetricAnisotropicNorm H) (hF : HasLocallyFinitePerimeterOn volume Ω F) :
    anisotropicPerimeter H volume Ω F =
      ∫⁻ x in reducedBoundary volume Ω F,
        ENNReal.ofReal (H (outerNormal volume Ω F x)) ∂μHE[finrank ℝ E - 1] :=
  (HasLocallyFinitePerimeterOn.anisotropicPerimeter_eq_setLIntegral_reducedBoundary hH hF).trans <|
    setLIntegral_congr_fun measurableSet_reducedBoundary_measurability fun x hx ↦ by
      rw [outerNormalBorel_of_mem hx]

end MeasureAndLebesgue

end ReshetnyakAndLebesgueDecomposition

section ReshetnyakAndLebesgueDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {H : E → ℝ} {μ : Measure E} {Ω : Opens E} {u : E → ℝ} {F : Set E}

section MeasureAndLebesgue

variable [BorelSpace E]

/-- **Exact anisotropic perimeter of a half-space `{x | ⟪x, ν⟫ < c}`** in any open set `Ω`. -/
theorem anisotropicPerimeter_setOf_inner_lt (hH : HypersurfaceRigidity.IsAnisotropicNorm H)
    {ν : E} (hν : ‖ν‖ = 1) (c : ℝ) (Ω : Opens E) :
    anisotropicPerimeter H volume Ω {x : E | ⟪x, ν⟫ < c} =
      ENNReal.ofReal (H ν) * μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ {x : E | ⟪x, ν⟫ = c}) := by
  set S : Set E := {x : E | ⟪x, ν⟫ = c}
  have hS : MeasurableSet S := measurableSet_eq_fun (by fun_prop) measurable_const
  have hlt : MeasurableSet {x : E | ⟪x, ν⟫ < c} := measurableSet_lt (by fun_prop) measurable_const
  have hdiv (φ : 𝓓(Ω, E)) : ∫ x in {x : E | ⟪x, ν⟫ < c}, divergenceCLM φ x =
      ∫ x in S, ⟪φ x, ν⟫ ∂μHE[finrank ℝ E - 1] := by
    simp_rw [divergenceCLM_apply]
    exact setIntegral_setOf_inner_lt_trace_fderiv hν c (φ.contDiff.of_le (by simp))
      φ.hasCompactSupport
  rw [anisotropicPerimeter_eq_iSup hlt.nullMeasurableSet]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) ?_
  · have hpt (x : E) : ENNReal.ofReal ⟪φ x, ν⟫ ≤
        (Ω : Set E).indicator (fun _ ↦ ENNReal.ofReal (H ν)) x := by
      by_cases hx : x ∈ (Ω : Set E)
      · rw [indicator_of_mem hx]; refine ENNReal.ofReal_le_ofReal ?_
        exact (HypersurfaceRigidity.inner_le_dualNorm_mul hH (φ x) ν).trans
          ((mul_le_mul_of_nonneg_right (hφ x) (hH.nonneg ν)).trans_eq (one_mul _))
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h)]
    calc ENNReal.ofReal (∫ x in {x : E | ⟪x, ν⟫ < c}, divergenceCLM φ x)
        ≤ ∫⁻ x in S, (Ω : Set E).indicator (fun _ ↦ ENNReal.ofReal (H ν)) x
            ∂μHE[finrank ℝ E - 1] := by
          rw [hdiv]; exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal.trans
            (lintegral_mono hpt)
      _ = ENNReal.ofReal (H ν) * μHE[finrank ℝ E - 1] ((Ω : Set E) ∩ S) := by
          rw [lintegral_indicator_const Ω.isOpen.measurableSet,
            Measure.restrict_apply Ω.isOpen.measurableSet]
  · have hHν_pos : 0 < H ν := hH.pos_of_ne_zero (norm_ne_zero_iff.mp (hν ▸ one_ne_zero))
    set ι : (ℝ ∙ ν)ᗮ → E := fun y ↦ c • ν + (y : E)
    have hι : Continuous ι := by fun_prop
    rw [← Measure.restrict_apply' hS, euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
      Measure.map_apply hι.measurable Ω.isOpen.measurableSet,
      (Ω.isOpen.preimage hι).measure_eq_iSup_isCompact, ENNReal.mul_iSup]
    refine iSup_le fun C ↦ ?_; rw [ENNReal.mul_iSup]; refine iSup_le fun hCΩ ↦ ?_
    rw [ENNReal.mul_iSup]; refine iSup_le fun hC ↦ ?_
    obtain ⟨χ, hχ1, hχ01⟩ := exists_eventually_eq_one (n := ⊤) (hC.image hι)
      (image_subset_iff.2 hCΩ)
    have hχι : Integrable (fun y ↦ χ (ι y)) := by
      have h := integrableOn_setOf_inner_eq hν c χ.continuous χ.hasCompactSupport
      rwa [IntegrableOn, euclideanHausdorffMeasure_restrict_setOf_inner_eq hν,
        integrable_map_measure χ.continuous.aestronglyMeasurable hι.aemeasurable] at h
    refine le_of_tendsto (ENNReal.Tendsto.mul_const (tendsto_ofReal_sub_nhdsGT (H ν))
      (Or.inr hC.measure_lt_top.ne)) ?_
    filter_upwards [Ioo_mem_nhdsGT hHν_pos] with δ ⟨hδ0, hδH⟩
    have hr_pos : 0 < H ν - δ := sub_pos.mpr hδH
    have hbipolar := dualNorm_dualNorm_apply hH ν
    rw [HypersurfaceRigidity.dualNorm_def] at hbipolar
    obtain ⟨_, ⟨z, hz : HypersurfaceRigidity.dualNorm H z ≤ 1, rfl⟩, hrz⟩ :=
      exists_lt_of_lt_csSup (HypersurfaceRigidity.dualNorm_set_nonempty
        (HypersurfaceRigidity.isAnisotropicNorm_dualNorm hH) ν)
        (hbipolar.symm ▸ sub_lt_self (H ν) hδ0)
    have hrz' : H ν - δ < ⟪z, ν⟫ := by rw [real_inner_comm]; simpa only [← hbipolar] using hrz
    let φ : 𝓓(Ω, E) := ⟨fun x ↦ χ x • z, χ.contDiff.smul contDiff_const,
      χ.hasCompactSupport.smul_right, (tsupport_smul_subset_left _ _).trans χ.tsupport_subset⟩
    have hφ (x : E) : HypersurfaceRigidity.dualNorm H (φ x) ≤ 1 := by
      simp only [φ, coe_mk]; rw [HypersurfaceRigidity.dualNorm_smul_of_nonneg H (hχ01 x).1]
      exact (mul_le_of_le_one_left (HypersurfaceRigidity.dualNorm_nonneg hH z)
        (hχ01 x).2).trans hz
    calc ENNReal.ofReal (H ν - δ) * volume C
        = ENNReal.ofReal ((H ν - δ) * ∫ y, C.indicator 1 y) := by
          rw [integral_indicator_one hC.measurableSet, ENNReal.ofReal_mul hr_pos.le,
            ofReal_measureReal hC.measure_lt_top.ne]
      _ ≤ ENNReal.ofReal (⟪z, ν⟫ * ∫ y, χ (ι y)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul hrz'.le ?_
            (integral_nonneg fun y ↦ by by_cases hy : y ∈ C <;> simp [hy])
            (hr_pos.le.trans hrz'.le))
          refine integral_mono ((integrable_indicator_iff hC.measurableSet).2
            (integrableOn_const hC.measure_lt_top.ne)) hχι fun y ↦ ?_
          by_cases hy : y ∈ C
          · rw [indicator_of_mem hy, Pi.one_apply, hχ1.self_of_nhdsSet _ (mem_image_of_mem ι hy)]
          · rw [indicator_of_notMem hy]; exact (hχ01 _).1
      _ = ENNReal.ofReal (∫ x in {x : E | ⟪x, ν⟫ < c}, divergenceCLM φ x) := by
          rw [hdiv, setIntegral_setOf_inner_eq hν]
          simp only [φ, coe_mk, real_inner_smul_left, mul_comm _ ⟪z, ν⟫, integral_const_mul, ι]
      _ ≤ _ := le_iSup₂_of_le (f := fun (φ : 𝓓(Ω, E))
          (_ : ∀ x, HypersurfaceRigidity.dualNorm H (φ x) ≤ 1) ↦
            ENNReal.ofReal (∫ x in {x : E | ⟪x, ν⟫ < c}, divergenceCLM φ x)) φ hφ le_rfl

end MeasureAndLebesgue

end ReshetnyakAndLebesgueDecomposition

/-! ### Section 3: Level-Set Measurability of Anisotropic Perimeter -/

section LevelSetMeasurability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {H : E → ℝ} {μ : Measure E} {Ω : Opens E} {u v : E → ℝ}

/-- Superlevel sets of a.e.-equal functions have equal `anisotropicPerimeter` in `Ω`. -/
theorem anisotropicPerimeter_setOf_lt_congr_ae (h : u =ᵐ[μ.restrict Ω] v) (t : ℝ) :
    anisotropicPerimeter H μ Ω {x | t < u x} = anisotropicPerimeter H μ Ω {x | t < v x} :=
  anisotropicPerimeter_congr_ae (h.mono fun _ hx ↦ by simp [hx])

private lemma lowerSemicontinuousAt_anisotropicPerimeter_setOf_lt [OpensMeasurableSpace E]
    [IsLocallyFiniteMeasure μ] (hu : Measurable u) {t : ℝ}
    (ht : μ.restrict Ω {x | u x = t} = 0) :
    LowerSemicontinuousAt (fun s : ℝ ↦ anisotropicPerimeter H μ Ω {x | s < u x}) t := by
  intro y hy
  refine eventually_lt_of_lt_liminf (hy.trans_le (anisotropicPerimeter_le_liminf
    (.of_forall fun _ ↦ (measurableSet_lt measurable_const hu).nullMeasurableSet)
    (measurableSet_lt measurable_const hu).nullMeasurableSet fun K hK hKΩ ↦ ?_))
  have : Fact (μ K < ∞) := ⟨hK.measure_lt_top⟩
  have hlim := (tendsto_measure_cthickening_of_isCompact (μ := (μ.restrict K).map u)
    (isCompact_singleton (x := t))).comp ((continuous_sub_right t).abs.tendsto' t 0 (by simp))
  have ht0 : (μ.restrict K).map u {t} = 0 := by
    rw [Measure.map_apply hu (measurableSet_singleton t)]
    exact le_antisymm ((Measure.restrict_mono hKΩ le_rfl _).trans_eq ht) zero_le
  rw [ht0] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun s ↦ ?_
  rw [Function.comp_apply, cthickening_singleton _ (abs_nonneg _),
    Measure.map_apply hu measurableSet_closedBall,
    Measure.restrict_apply' hK.isClosed.measurableSet]
  refine measure_mono (inter_subset_inter_left _ fun x hx ↦ ?_)
  rw [mem_preimage, mem_closedBall, Real.dist_eq]; rw [mem_symmDiff] at hx
  have h₁ := le_abs_self (s - t); have h₂ := neg_abs_le (s - t)
  rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;> simp only [mem_ofPred_eq, not_lt] at hx₁ hx₂ <;>
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- **Measurability in the level.** For `u` almost everywhere measurable on `Ω`,
`t ↦ anisotropicPerimeter H μ Ω {x | t < u x}` is measurable. -/
theorem measurable_anisotropicPerimeter_setOf_lt [OpensMeasurableSpace E]
    [IsLocallyFiniteMeasure μ] (hu : AEMeasurable u (μ.restrict Ω)) :
    Measurable fun t : ℝ ↦ anisotropicPerimeter H μ Ω {x | t < u x} := by
  simp_rw [anisotropicPerimeter_setOf_lt_congr_ae hu.ae_eq_mk]
  refine measurable_of_countable_not_lowerSemicontinuousAt
    ((Measure.countable_meas_level_set_pos (μ := μ.restrict Ω) hu.measurable_mk).mono
      fun t ht ↦ by
        by_contra h
        exact ht (lowerSemicontinuousAt_anisotropicPerimeter_setOf_lt hu.measurable_mk
          (nonpos_iff_eq_zero.1 (not_lt.1 h))))

end LevelSetMeasurability

end PaperLib.AnisotropicBV
