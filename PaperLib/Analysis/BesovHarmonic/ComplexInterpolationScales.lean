module

public import PaperLib.Analysis.BesovHarmonic.BesovRetractCouples
public import PaperLib.Analysis.BesovHarmonic.RealInterpolationScales
public import PaperLib.Analysis.Interpolation.ComplexComparison
public import PaperLib.Analysis.Interpolation.SteinWeiss

import PaperLib.Analysis.BesovHarmonic.ComplexBesselMultipliers
import PaperLib.Analysis.Interpolation.ComplexFunctor
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Count

/-!
# Complex Interpolation Scales for Bessel-Potential Sobolev and Besov Spaces

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure, let `F` be
a complex Banach or Hilbert space, and let `φ : ContDiffBump (0 : E)` be a smooth radial bump
generating the inhomogeneous Littlewood–Paley partition `(Δ_j)_{j ≥ 0}` and inhomogeneous Besov
spaces `B^s_{p, q}(E; F)`. This module establishes Calderón's complex interpolation isometry for
Hilbert Sobolev spaces `[H^{s₀}(E, F), H^{s₁}(E, F)]_θ ≃L[ℂ] H^{(1 - θ) s₀ + θ s₁}(E, F)` and
complex-by-real reiteration for global Besov and Bessel-potential scales, unconditionally under
standard Lean axioms.

## Main declarations

* `HarmonicAnalysis.hilbertSobolevComplexMethodEquiv`,
  `HarmonicAnalysis.toDistr_hilbertSobolevComplexMethodEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSum_hilbertSobolevComplexMethodEquiv_symm`,
  `HarmonicAnalysis.norm_hilbertSobolevComplexMethodEquiv`.
* `HarmonicAnalysis.besovComplexByRealReiterateEquiv`,
  `HarmonicAnalysis.toDistr_besovComplexByRealReiterateEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSumₗ_besovComplexByRealReiterateEquiv_symm`,
  `HarmonicAnalysis.besselPotentialComplexByRealReiterateEquiv`,
  `HarmonicAnalysis.toDistr_besselPotentialComplexByRealReiterateEquiv`,
  `HarmonicAnalysis.sumSpaceEmbed_toSumₗ_besselPotentialComplexByRealReiterateEquiv_symm`.
-/

public section

noncomputable section

open Complex Complex.HadamardThreeLines Filter FourierTransform MeasureTheory Metric Set
  TemperedDistribution TopologicalSpace Topology
open TauCeti.CompatibleCouple (ComplexMethodSpace)
open scoped BesselPotentialSpace ContDiff Distributions ENNReal NNReal SchwartzMap ZeroAtInfty

namespace HarmonicAnalysis

open TauCeti

/-! ### 1. Calderón Complex Interpolation of Hilbert Sobolev Spaces -/

section HilbertSobolevComplex

section SwapCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]

private def swapCouple (C : CompatibleCouple ℂ X₀ X₁ V) : CompatibleCouple ℂ X₁ X₀ V where
  embed₀ := C.embed₁
  embed₁ := C.embed₀
  embed₀_injective := C.embed₁_injective
  embed₁_injective := C.embed₀_injective

private def swapSumEquiv (C : CompatibleCouple ℂ X₀ X₁ V) :
    C.SumSpace ≃ₗᵢ[ℂ] (swapCouple C).SumSpace := by
  let fwd : C.SumSpace →L[ℂ] (swapCouple C).SumSpace :=
    C.sumLift (swapCouple C).sndToSum (swapCouple C).fstToSum fun x ↦
      (swapCouple C).sumSpace_ext (by
        simp only [CompatibleCouple.sumSpaceEmbed_sndToSum, CompatibleCouple.sumSpaceEmbed_fstToSum]
        exact C.embed₀_interFst x)
  let bwd : (swapCouple C).SumSpace →L[ℂ] C.SumSpace :=
    (swapCouple C).sumLift C.sndToSum C.fstToSum fun x ↦
      C.sumSpace_ext (by
        simp only [CompatibleCouple.sumSpaceEmbed_sndToSum, CompatibleCouple.sumSpaceEmbed_fstToSum]
        exact (swapCouple C).embed₀_interFst x)
  have hfb : ∀ u, bwd (fwd u) = u := fun u ↦ by
    obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
    simp [fwd, bwd, CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum]
  have hbf : ∀ v, fwd (bwd v) = v := fun v ↦ by
    obtain ⟨x₁, x₀, rfl⟩ := (swapCouple C).exists_fstToSum_add_sndToSum_eq v
    simp [fwd, bwd, CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum]
  have hnorm_le (u : C.SumSpace) : ‖fwd u‖ ≤ ‖u‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x₀, x₁, rfl, hlt⟩ := C.norm_sumSpace_lt_iff.1 (lt_add_of_pos_right ‖u‖ hε)
    rw [map_add, CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum, add_comm]
    exact ((swapCouple C).norm_fstToSum_add_sndToSum_le x₁ x₀).trans (by linarith)
  have hnorm_symm (v : (swapCouple C).SumSpace) : ‖bwd v‖ ≤ ‖v‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x₁, x₀, rfl, hlt⟩ := (swapCouple C).norm_sumSpace_lt_iff.1 (lt_add_of_pos_right ‖v‖ hε)
    rw [map_add, CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum, add_comm]
    exact (C.norm_fstToSum_add_sndToSum_le x₀ x₁).trans (by linarith)
  exact LinearIsometryEquiv.ofBounds
    { fwd.toLinearMap with invFun := bwd, left_inv := hfb, right_inv := hbf }
    hnorm_le hnorm_symm

private theorem sumSpaceEmbed_swapSumEquiv (C : CompatibleCouple ℂ X₀ X₁ V) (u : C.SumSpace) :
    (swapCouple C).sumSpaceEmbed (swapSumEquiv C u) = C.sumSpaceEmbed u := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u
  have h1 : swapSumEquiv C (C.fstToSum x₀ + C.sndToSum x₁) =
      (swapCouple C).sndToSum x₀ + (swapCouple C).fstToSum x₁ := by
    dsimp only [swapSumEquiv, LinearIsometryEquiv.ofBounds]
    simp [CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum]
  rw [h1, map_add, map_add, CompatibleCouple.sumSpaceEmbed_fstToSum,
    CompatibleCouple.sumSpaceEmbed_sndToSum, CompatibleCouple.sumSpaceEmbed_fstToSum,
    CompatibleCouple.sumSpaceEmbed_sndToSum, add_comm]
  exact add_comm _ _

private def swapTrace (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)) : C₀(ℝ, X₁) × C₀(ℝ, X₀) :=
  (ZeroAtInftyContinuousMap.congrLeft ℂ X₁ (Homeomorph.neg ℝ) g.2,
   ZeroAtInftyContinuousMap.congrLeft ℂ X₀ (Homeomorph.neg ℝ) g.1)

private theorem norm_swapTrace_le (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)) : ‖swapTrace g‖ ≤ ‖g‖ := by
  rw [Prod.norm_def, Prod.norm_def, swapTrace]
  simp only [LinearIsometryEquiv.norm_map, max_comm]
  exact le_rfl

private lemma mapsTo_one_sub_verticalStrip :
    MapsTo (fun z : ℂ ↦ 1 - z) (verticalStrip 0 1) (verticalStrip 0 1) := by
  intro z hz
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalStrip_iff] at hz ⊢
  exact ⟨by simp only [sub_re, one_re]; linarith [hz.2],
    by simp only [sub_re, one_re]; linarith [hz.1]⟩

private lemma mapsTo_one_sub_verticalClosedStrip :
    MapsTo (fun z : ℂ ↦ 1 - z) (verticalClosedStrip 0 1) (verticalClosedStrip 0 1) := by
  intro z hz
  rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hz ⊢
  exact ⟨by simp only [sub_re, one_re]; linarith [hz.2],
    by simp only [sub_re, one_re]; linarith [hz.1]⟩

private theorem isStripFunction_swap (C : CompatibleCouple ℂ X₀ X₁ V) {F : ℂ → C.SumSpace}
    {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} (hF : C.IsStripFunction F g) :
    (swapCouple C).IsStripFunction (fun z ↦ swapSumEquiv C (F (1 - z))) (swapTrace g) := by
  have hdiff : DiffContOnCl ℂ (fun z ↦ F (1 - z)) (verticalStrip 0 1) :=
    hF.diffContOnCl.comp
      ((differentiable_const (1 : ℂ)).sub differentiable_id).diffContOnCl
        mapsTo_one_sub_verticalStrip
  refine ⟨(swapSumEquiv C).toContinuousLinearEquiv.toContinuousLinearMap.differentiable
      |>.comp_diffContOnCl hdiff, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hF.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [LinearIsometryEquiv.norm_map]
    exact hM (1 - z) (mapsTo_one_sub_verticalClosedStrip hz)
  · have h1 : (1 : ℂ) - (t : ℂ) * I = 1 + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, hF.apply_one_add_mul_I]
    exact (swapCouple C).sumSpace_ext (by
      rw [sumSpaceEmbed_swapSumEquiv, CompatibleCouple.sumSpaceEmbed_sndToSum,
        CompatibleCouple.sumSpaceEmbed_fstToSum]
      simp only [swapTrace, ZeroAtInftyContinuousMap.congrLeft_apply]
      rfl)
  · have h0 : (1 : ℂ) - (1 + (t : ℂ) * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [h0, hF.apply_mul_I]
    exact (swapCouple C).sumSpace_ext (by
      rw [sumSpaceEmbed_swapSumEquiv, CompatibleCouple.sumSpaceEmbed_fstToSum,
        CompatibleCouple.sumSpaceEmbed_sndToSum]
      simp only [swapTrace, ZeroAtInftyContinuousMap.congrLeft_apply]
      rfl)

private theorem exists_swapComplexMethod (C : CompatibleCouple ℂ X₀ X₁ V) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) (u : C.ComplexMethodSpace θ) :
    ∃ v : (swapCouple C).ComplexMethodSpace (1 - θ),
      ComplexMethodSpace.toSum v = swapSumEquiv C (ComplexMethodSpace.toSum u) ∧
        ‖v‖ ≤ ‖u‖ := by
  have h1θ : 1 - θ ∈ Icc 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hsub : (1 : ℂ) - ((1 - θ : ℝ) : ℂ) = (θ : ℂ) := by push_cast; ring
  obtain ⟨g, rfl⟩ := ComplexMethodSpace.mk_surjective u
  have hswap := isStripFunction_swap C (C.isStripFunction_stripFunction g)
  have hmem : ∃ v : (swapCouple C).ComplexMethodSpace (1 - θ),
      ComplexMethodSpace.toSum v = swapSumEquiv C (ComplexMethodSpace.toSum
        (ComplexMethodSpace.mk θ g)) := by
    rw [ComplexMethodSpace.exists_toSum_eq_iff h1θ]
    refine ⟨_, _, hswap, ?_⟩
    rw [hsub, ComplexMethodSpace.toSum_mk, CompatibleCouple.stripEval_apply]
  obtain ⟨v, hv⟩ := hmem
  refine ⟨v, hv, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨g', hg'eq, hg'lt⟩ := ComplexMethodSpace.norm_lt_iff.1
    (lt_add_of_pos_right ‖ComplexMethodSpace.mk θ g‖ hε)
  have hswap' := isStripFunction_swap C (C.isStripFunction_stripFunction g')
  have hle : ‖v‖ ≤ ‖swapTrace (g' : C₀(ℝ, X₀) × C₀(ℝ, X₁))‖ :=
    ComplexMethodSpace.norm_le_of_toSum_eq h1θ hswap' (by
      rw [hv, ← hg'eq, ComplexMethodSpace.toSum_mk, CompatibleCouple.stripEval_apply, hsub])
  have hnorm_g' : ‖(g' : C₀(ℝ, X₀) × C₀(ℝ, X₁))‖ = ‖g'‖ := rfl
  exact hle.trans ((norm_swapTrace_le (g' : C₀(ℝ, X₀) × C₀(ℝ, X₁))).trans
    (hnorm_g'.le.trans hg'lt.le))

private def swapComplexMethodIsometry (C : CompatibleCouple ℂ X₀ X₁ V) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) :
    C.ComplexMethodSpace θ ≃ₗᵢ[ℂ] (swapCouple C).ComplexMethodSpace (1 - θ) := by
  have h1θ : 1 - θ ∈ Icc 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  let fwd (u : C.ComplexMethodSpace θ) : (swapCouple C).ComplexMethodSpace (1 - θ) :=
    (exists_swapComplexMethod C hθ u).choose
  have hfwd_toSum (u) : ComplexMethodSpace.toSum (fwd u) =
      swapSumEquiv C (ComplexMethodSpace.toSum u) := (exists_swapComplexMethod C hθ u).choose_spec.1
  have hfwd_norm (u) : ‖fwd u‖ ≤ ‖u‖ := (exists_swapComplexMethod C hθ u).choose_spec.2
  have hex_bwd (v : (swapCouple C).ComplexMethodSpace (1 - θ)) :
      ∃ u : C.ComplexMethodSpace θ,
        ComplexMethodSpace.toSum u = (swapSumEquiv C).symm (ComplexMethodSpace.toSum v) ∧
          ‖u‖ ≤ ‖v‖ := by
    have hsub : (1 : ℂ) - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) := by push_cast; ring
    have hinv_sum (w : (swapCouple C).SumSpace) :
        C.sumSpaceEmbed ((swapSumEquiv C).symm w) = (swapCouple C).sumSpaceEmbed w := by
      have := sumSpaceEmbed_swapSumEquiv C ((swapSumEquiv C).symm w)
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      exact this.symm
    obtain ⟨g, rfl⟩ := ComplexMethodSpace.mk_surjective v
    have hswap (g' : (swapCouple C).stripTraces) :
        C.IsStripFunction (fun z ↦ (swapSumEquiv C).symm ((swapCouple C).stripFunction g' (1 - z)))
          (swapTrace (g' : C₀(ℝ, X₁) × C₀(ℝ, X₀))) := by
      have hF := (swapCouple C).isStripFunction_stripFunction g'
      have hdiff : DiffContOnCl ℂ (fun z ↦ (swapCouple C).stripFunction g' (1 - z))
          (verticalStrip 0 1) :=
        hF.diffContOnCl.comp
          ((differentiable_const (1 : ℂ)).sub differentiable_id).diffContOnCl
            mapsTo_one_sub_verticalStrip
      refine ⟨(swapSumEquiv C).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable
          |>.comp_diffContOnCl hdiff, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
      · obtain ⟨M, hM⟩ := hF.exists_norm_le
        refine isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        rw [LinearIsometryEquiv.norm_map]
        exact hM (1 - z) (mapsTo_one_sub_verticalClosedStrip hz)
      · have h1 : (1 : ℂ) - (t : ℂ) * I = 1 + ((-t : ℝ) : ℂ) * I := by push_cast; ring
        rw [h1, hF.apply_one_add_mul_I]
        exact C.sumSpace_ext (by
          rw [hinv_sum, CompatibleCouple.sumSpaceEmbed_sndToSum,
            CompatibleCouple.sumSpaceEmbed_fstToSum]
          simp only [swapTrace, ZeroAtInftyContinuousMap.congrLeft_apply]
          rfl)
      · have h0 : (1 : ℂ) - (1 + (t : ℂ) * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
        rw [h0, hF.apply_mul_I]
        exact C.sumSpace_ext (by
          rw [hinv_sum, CompatibleCouple.sumSpaceEmbed_fstToSum,
            CompatibleCouple.sumSpaceEmbed_sndToSum]
          simp only [swapTrace, ZeroAtInftyContinuousMap.congrLeft_apply]
          rfl)
    have hmem : ∃ u : C.ComplexMethodSpace θ,
        ComplexMethodSpace.toSum u =
          (swapSumEquiv C).symm (ComplexMethodSpace.toSum (ComplexMethodSpace.mk (1 - θ) g)) := by
      rw [ComplexMethodSpace.exists_toSum_eq_iff hθ]
      refine ⟨_, _, hswap g, ?_⟩
      rw [hsub, ComplexMethodSpace.toSum_mk, CompatibleCouple.stripEval_apply]
    obtain ⟨u, hu⟩ := hmem
    refine ⟨u, hu, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨g', hg'eq, hg'lt⟩ := ComplexMethodSpace.norm_lt_iff.1
      (lt_add_of_pos_right ‖ComplexMethodSpace.mk (1 - θ) g‖ hε)
    have hle : ‖u‖ ≤ ‖swapTrace (g' : C₀(ℝ, X₁) × C₀(ℝ, X₀))‖ :=
      ComplexMethodSpace.norm_le_of_toSum_eq hθ (hswap g') (by
        rw [hu, ← hg'eq, ComplexMethodSpace.toSum_mk, CompatibleCouple.stripEval_apply, hsub])
    have hnorm_g' : ‖(g' : C₀(ℝ, X₁) × C₀(ℝ, X₀))‖ = ‖g'‖ := rfl
    exact hle.trans ((norm_swapTrace_le (g' : C₀(ℝ, X₁) × C₀(ℝ, X₀))).trans
      (hnorm_g'.le.trans hg'lt.le))
  let bwd (v : (swapCouple C).ComplexMethodSpace (1 - θ)) : C.ComplexMethodSpace θ :=
    (hex_bwd v).choose
  have hbwd_toSum (v) : ComplexMethodSpace.toSum (bwd v) =
      (swapSumEquiv C).symm (ComplexMethodSpace.toSum v) := (hex_bwd v).choose_spec.1
  have hbwd_norm (v) : ‖bwd v‖ ≤ ‖v‖ := (hex_bwd v).choose_spec.2
  exact LinearIsometryEquiv.ofBounds
    { toFun := fwd
      map_add' := fun u₁ u₂ ↦ ComplexMethodSpace.ext (by simp [hfwd_toSum])
      map_smul' := fun c u ↦ ComplexMethodSpace.ext (by simp [hfwd_toSum])
      invFun := bwd
      left_inv := fun u ↦ ComplexMethodSpace.ext (by simp [hbwd_toSum, hfwd_toSum])
      right_inv := fun v ↦ ComplexMethodSpace.ext (by simp [hfwd_toSum, hbwd_toSum]) }
    hfwd_norm hbwd_norm

private theorem sumSpaceEmbed_toSum_swapComplexMethodIsometry (C : CompatibleCouple ℂ X₀ X₁ V)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) (u : C.ComplexMethodSpace θ) :
    (swapCouple C).sumSpaceEmbed (ComplexMethodSpace.toSum (swapComplexMethodIsometry C hθ u)) =
      C.sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  have h1 : ComplexMethodSpace.toSum (swapComplexMethodIsometry C hθ u) =
      swapSumEquiv C (ComplexMethodSpace.toSum u) :=
    (exists_swapComplexMethod C hθ u).choose_spec.1
  rw [h1, sumSpaceEmbed_swapSumEquiv]

end SwapCouple

section HilbertPlancherel

private def truncBesselLog {E : Type*} [NormedAddCommGroup E] (a : ℝ) (ξ : E) : ℝ :=
  a / 2 * Real.log (1 + ‖ξ‖ ^ 2)

private theorem measurable_truncBesselLog {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (a : ℝ) : Measurable (truncBesselLog (E := E) a) := by
  unfold truncBesselLog
  fun_prop

private theorem abs_truncBesselLog_le {E : Type*} [NormedAddCommGroup E] {R : ℝ} (a : ℝ)
    {ξ : E} (hξ : ξ ∈ ball (0 : E) R) :
    |truncBesselLog a ξ| ≤ |a / 2| * Real.log (1 + R ^ 2) := by
  rw [truncBesselLog, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  rw [abs_of_nonneg (Real.log_nonneg h1)]
  rw [mem_ball_zero_iff] at hξ
  exact Real.log_le_log (by positivity) (by nlinarith [norm_nonneg ξ])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem memLp_top_truncBesselPower (R a : ℝ) (z : ℂ) :
    MemLp ((ball (0 : E) R).indicator fun ξ ↦
      Complex.exp (z * (truncBesselLog a ξ : ℂ))) ∞ (volume : Measure E) := by
  refine memLp_top_of_bound ?_ (Real.exp (|z.re| * (|a / 2| * Real.log (1 + R ^ 2)))) ?_
  · exact (Complex.continuous_exp.comp_stronglyMeasurable
      (stronglyMeasurable_const.mul
        (Complex.continuous_ofReal.comp_stronglyMeasurable
          (measurable_truncBesselLog a).stronglyMeasurable))).indicator measurableSet_ball
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun ξ ↦ ?_
    by_cases hξ : ξ ∈ ball (0 : E) R
    · rw [indicator_of_mem hξ, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_truncBesselLog_le a hξ) (abs_nonneg _)
    · rw [indicator_of_notMem hξ, norm_zero]
      exact (Real.exp_pos _).le

private def truncBesselPower (R a : ℝ) (z : ℂ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_truncBesselPower (E := E) R a z).toLp _

private theorem coeFn_truncBesselPower (R a : ℝ) (z : ℂ) :
    (truncBesselPower (E := E) R a z : E → ℂ) =ᵐ[volume]
      (ball (0 : E) R).indicator fun ξ ↦ Complex.exp (z * (truncBesselLog a ξ : ℂ)) :=
  (memLp_top_truncBesselPower (E := E) R a z).coeFn_toLp

private theorem norm_truncBesselPower_le (R a : ℝ) (z : ℂ) :
    ‖truncBesselPower (E := E) R a z‖ ≤
      Real.exp (|z.re| * (|a / 2| * Real.log (1 + R ^ 2))) := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  refine (eLpNorm_congr_ae (coeFn_truncBesselPower (E := E) R a z)).le.trans ?_
  rw [eLpNorm_exponent_top (memLp_top_truncBesselPower (E := E) R a z).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun ξ ↦ by
    by_cases hξ : ξ ∈ ball (0 : E) R
    · rw [indicator_of_mem hξ, Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_truncBesselLog_le a hξ) (abs_nonneg _)
    · rw [indicator_of_notMem hξ, norm_zero]
      exact (Real.exp_pos _).le)

private theorem norm_truncBesselPower_mul_I_le (R a t : ℝ) :
    ‖truncBesselPower (E := E) R a ((t : ℂ) * I)‖ ≤ 1 := by
  have h := norm_truncBesselPower_le (E := E) R a ((t : ℂ) * I)
  simpa using h

private theorem differentiable_truncBesselPower (R a : ℝ) :
    Differentiable ℂ (truncBesselPower (E := E) R a) := by
  intro z
  set B : ℝ := |a / 2| * Real.log (1 + R ^ 2)
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith [sq_nonneg R]))
  have hmem_deriv : MemLp ((ball (0 : E) R).indicator fun ξ ↦
      (truncBesselLog a ξ : ℂ) * Complex.exp (z * (truncBesselLog a ξ : ℂ)))
      ∞ (volume : Measure E) := by
    refine memLp_top_of_bound ?_ (B * Real.exp (|z.re| * B)) ?_
    · exact ((Complex.continuous_ofReal.comp_stronglyMeasurable
          (measurable_truncBesselLog a).stronglyMeasurable).mul
        (Complex.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul
          (Complex.continuous_ofReal.comp_stronglyMeasurable
            (measurable_truncBesselLog a).stronglyMeasurable)))).indicator measurableSet_ball
        |>.aestronglyMeasurable
    · refine Eventually.of_forall fun ξ ↦ ?_
      by_cases hξ : ξ ∈ ball (0 : E) R
      · rw [indicator_of_mem hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
          mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        refine mul_le_mul (abs_truncBesselLog_le a hξ) ?_ (Real.exp_pos _).le hB
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_truncBesselLog_le a hξ) (abs_nonneg _)
      · rw [indicator_of_notMem hξ, norm_zero]
        positivity
  refine HasDerivAt.differentiableAt (f' := hmem_deriv.toLp _)
    (hasDerivAt_iff_isLittleO_nhds_zero.2 (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_))
  set C : ℝ := Real.exp (|z.re| * B) * B ^ 2
  have hC1 : 0 < C + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 (show 0 < B + 1 by linarith)),
    Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hC1)] with w hw1 hw2
  rw [Metric.mem_ball, dist_zero_right] at hw1 hw2
  have hwB : ‖w‖ * B ≤ 1 := by
    have := (mul_le_mul_of_nonneg_right hw1.le (show 0 ≤ B + 1 by linarith)).trans_eq
      (inv_mul_cancel₀ (by linarith))
    nlinarith [norm_nonneg w]
  have hnorm_le : ‖truncBesselPower (E := E) R a (z + w) - truncBesselPower (E := E) R a z -
      w • hmem_deriv.toLp _‖ ≤ C * ‖w‖ ^ 2 := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [Lp.coeFn_sub (truncBesselPower (E := E) R a (z + w) -
        truncBesselPower (E := E) R a z) (w • hmem_deriv.toLp _),
      Lp.coeFn_sub (truncBesselPower (E := E) R a (z + w)) (truncBesselPower (E := E) R a z),
      Lp.coeFn_smul w (hmem_deriv.toLp _),
      coeFn_truncBesselPower (E := E) R a (z + w), coeFn_truncBesselPower (E := E) R a z,
      hmem_deriv.coeFn_toLp] with ξ h1 h2 h3 h4 h5 h6
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
    by_cases hξ : ξ ∈ ball (0 : E) R
    · rw [indicator_of_mem hξ, indicator_of_mem hξ, indicator_of_mem hξ]
      have hid : Complex.exp ((z + w) * (truncBesselLog a ξ : ℂ)) -
          Complex.exp (z * (truncBesselLog a ξ : ℂ)) -
          w * ((truncBesselLog a ξ : ℂ) * Complex.exp (z * (truncBesselLog a ξ : ℂ))) =
          Complex.exp (z * (truncBesselLog a ξ : ℂ)) *
            (Complex.exp (w * (truncBesselLog a ξ : ℂ)) - 1 - w * (truncBesselLog a ξ : ℂ)) := by
        rw [add_mul, Complex.exp_add]; ring
      rw [hid, norm_mul]
      have hwb : ‖w * (truncBesselLog a ξ : ℂ)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (abs_truncBesselLog_le a hξ) (norm_nonneg w)).trans hwB
      have hexp := Complex.norm_exp_sub_one_sub_id_le hwb
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow] at hexp
      have hz_bd : ‖Complex.exp (z * (truncBesselLog a ξ : ℂ))‖ ≤ Real.exp (|z.re| * B) := by
        rw [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_truncBesselLog_le a hξ) (abs_nonneg _)
      have hsq : |truncBesselLog a ξ| ^ 2 ≤ B ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_truncBesselLog_le a hξ) 2
      exact (mul_le_mul hz_bd (hexp.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)))
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
    · simp only [indicator_of_notMem hξ, mul_zero, sub_self, norm_zero]
      positivity
  have h2 : (C + 1) * ‖w‖ ≤ ε :=
    (mul_le_mul_of_nonneg_left hw2.le hC1.le).trans_eq (mul_div_cancel₀ _ hC1.ne')
  exact hnorm_le.trans (by nlinarith [norm_nonneg w])

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [InnerProductSpace ℂ F] [CompleteSpace F] in
private theorem tendsto_indicator_ball_L2 (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun n : ℕ ↦ ((Lp.memLp f).indicator (measurableSet_ball (x := (0 : E))
      (ε := (n : ℝ))).nullMeasurableSet).toLp _) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq (n : ℕ) :
      ‖((Lp.memLp f).indicator (measurableSet_ball (x := (0 : E))
          (ε := (n : ℝ))).nullMeasurableSet).toLp _ - f‖ =
        ((∫⁻ ξ, ‖((ball (0 : E) (n : ℝ))ᶜ).indicator (f : E → F) ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
          (1 / 2 : ℝ)).toReal := by
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat]
    congr 2
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (((Lp.memLp f).indicator (measurableSet_ball (x := (0 : E))
          (ε := (n : ℝ))).nullMeasurableSet).toLp _) f,
      ((Lp.memLp f).indicator (measurableSet_ball (x := (0 : E))
        (ε := (n : ℝ))).nullMeasurableSet).coeFn_toLp]
      with ξ h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases hξ : ξ ∈ ball (0 : E) (n : ℝ)
    · have hnot : ξ ∉ (ball (0 : E) (n : ℝ))ᶜ := by simpa using hξ
      simp [indicator_of_mem hξ, indicator_of_notMem hnot]
    · have hmemc : ξ ∈ (ball (0 : E) (n : ℝ))ᶜ := hξ
      simp [indicator_of_notMem hξ, indicator_of_mem hmemc]
  simp_rw [hnorm_eq]
  have hdom_lt : ∫⁻ ξ, ‖(f : E → F) ξ‖ₑ ^ (2 : ℝ) ∂volume ≠ ⊤ := by
    have := Lp.eLpNorm_lt_top f
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)] at this
    simp only [ENNReal.toReal_ofNat] at this
    intro htop; rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at this
    exact lt_irrefl ⊤ this
  have hlin0 : Tendsto (fun n : ℕ ↦
      ∫⁻ ξ, ‖((ball (0 : E) (n : ℝ))ᶜ).indicator (f : E → F) ξ‖ₑ ^ (2 : ℝ) ∂volume)
      atTop (𝓝 0) := by
    have h0 := tendsto_lintegral_of_dominated_convergence
      (F := fun n ξ ↦ ‖((ball (0 : E) (n : ℝ))ᶜ).indicator (f : E → F) ξ‖ₑ ^ (2 : ℝ))
      (f := fun _ ↦ 0)
      (fun ξ ↦ ‖(f : E → F) ξ‖ₑ ^ (2 : ℝ))
      (fun n ↦ ((Lp.stronglyMeasurable f).indicator measurableSet_ball.compl).eNorm.pow_const 2)
      (fun n ↦ Eventually.of_forall fun ξ ↦ by
        dsimp only
        by_cases hξ : ξ ∈ (ball (0 : E) (n : ℝ))ᶜ
        · rw [indicator_of_mem hξ]
        · rw [indicator_of_notMem hξ, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
          exact zero_le)
      hdom_lt
      (Eventually.of_forall fun ξ ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnot : ξ ∉ (ball (0 : E) (n : ℝ))ᶜ := by
          simpa using mem_ball_zero_iff.2 (hN.trans_le (Nat.cast_le.2 hn))
        rw [indicator_of_notMem hnot, eNorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)])
    simpa using h0
  have hrpow0 : Tendsto (fun n : ℕ ↦
      (∫⁻ ξ, ‖((ball (0 : E) (n : ℝ))ᶜ).indicator (f : E → F) ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
        (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hlin0
    rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hc
    exact hc
  have hfin := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hrpow0
  rw [ENNReal.toReal_zero] at hfin
  exact hfin

private theorem hilbert_fourier_inclusion_ae {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁) (v : H^{s₁}(E, F)) :
    (fun ξ ↦ Complex.exp (((s₁ - s₀ : ℝ) : ℂ) * (truncBesselLog 1 ξ : ℂ)) •
        ((𝓕 (BesselPotentialSpace.inclusion hle v).toLp : Lp F 2 (volume : Measure E)) :
          E → F) ξ) =ᵐ[volume]
      ((𝓕 v.toLp : Lp F 2 (volume : Measure E)) : E → F) := by
  have hcont : Continuous (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₀ - s₁) / 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')
  have hmem : MemLp (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₀ - s₁) / 2) : ℝ) : ℂ)) ∞ volume := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
  have htemp : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₀ - s₁) / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    simpa only [← TemperedDistribution.complexBesselSymbol_ofReal (s₀ - s₁)] using
      TemperedDistribution.hasTemperateGrowth_complexBesselSymbol (E := E) ((s₀ - s₁ : ℝ) : ℂ)
  have hbp : (BesselPotentialSpace.inclusion hle v).toLp =
      Lp.fourierMultiplierCLM F (hmem.toLp _) v.toLp := by
    apply LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply,
      ← Lp.fourierMultiplierCLM_toTemperedDistribution_eq (f := v.toLp) htemp hmem,
      ← BesselPotentialSpace.bessel_toDistr_eq_toLp, BesselPotentialSpace.toDistr_inclusion,
      ← BesselPotentialSpace.bessel_toDistr_eq_toLp, ← TemperedDistribution.besselPotential,
      TemperedDistribution.besselPotential_besselPotential_apply]
    congr 2; ring
  have hF := Lp.fourier_fourierMultiplierCLM (F := F) (m := hmem.toLp _) (f := v.toLp)
  rw [← hbp] at hF
  have hae : ((𝓕 (BesselPotentialSpace.inclusion hle v).toLp : Lp F 2 volume) : E → F) =ᵐ[volume]
      fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s₀ - s₁) / 2) : ℝ) : ℂ) •
        ((𝓕 v.toLp : Lp F 2 volume) : E → F) ξ := by
    rw [hF]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (hmem.toLp _) (𝓕 v.toLp : Lp F 2 volume),
      hmem.coeFn_toLp] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2]
  filter_upwards [hae] with ξ hξ
  rw [hξ, smul_smul]
  have h1 : Complex.exp (((s₁ - s₀ : ℝ) : ℂ) * (truncBesselLog 1 ξ : ℂ)) =
      (((1 + ‖ξ‖ ^ 2) ^ ((s₁ - s₀) / 2) : ℝ) : ℂ) := by
    rw [truncBesselLog, show ((s₁ - s₀ : ℝ) : ℂ) * ((1 / 2 * Real.log (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) =
      (((s₁ - s₀) / 2 * Real.log (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by positivity)]
  rw [h1, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  have hzero : (s₁ - s₀) / 2 + (s₀ - s₁) / 2 = 0 := by ring
  rw [hzero, Real.rpow_zero, Complex.ofReal_one, one_smul]

private def hilbertSumToFst {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁) :
    (besselPotentialCouple E F s₀ s₁ 2 2).SumSpace →L[ℂ] H^{s₀}(E, F) :=
  (besselPotentialCouple E F s₀ s₁ 2 2).sumLift
    (ContinuousLinearMap.id ℂ H^{s₀}(E, F))
    (BesselPotentialSpace.inclusion hle) fun x ↦ by
      apply BesselPotentialSpace.ext
      rw [ContinuousLinearMap.id_apply, BesselPotentialSpace.toDistr_inclusion]
      have h := (besselPotentialCouple E F s₀ s₁ 2 2).embed₀_interFst x
      simpa only [besselPotentialCouple_embed₀_apply, besselPotentialCouple_embed₁_apply] using h

private theorem toDistr_hilbertSumToFst {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (u : (besselPotentialCouple E F s₀ s₁ 2 2).SumSpace) :
    (hilbertSumToFst F hle u).toDistr =
      (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed u := by
  obtain ⟨u₀, u₁, rfl⟩ := (besselPotentialCouple E F s₀ s₁ 2 2).exists_fstToSum_add_sndToSum_eq u
  simp [hilbertSumToFst, CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum,
    BesselPotentialSpace.toDistr_inclusion]

private theorem norm_hilbertSumToFst_le {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    (u : (besselPotentialCouple E F s₀ s₁ 2 2).SumSpace) :
    ‖hilbertSumToFst F hle u‖ ≤ ‖u‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨u₀, u₁, rfl, hlt⟩ := (besselPotentialCouple E F s₀ s₁ 2 2).norm_sumSpace_lt_iff.1
    (lt_add_of_pos_right ‖u‖ hε)
  rw [map_add, hilbertSumToFst, CompatibleCouple.sumLift_fstToSum,
    CompatibleCouple.sumLift_sndToSum, ContinuousLinearMap.id_apply]
  exact (norm_add_le _ _).trans
    ((add_le_add le_rfl (BesselPotentialSpace.norm_inclusion_apply_le hle u₁)).trans hlt.le)

omit [CompleteSpace F] in
private theorem lpHolder_apply_eq_smul (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2 m f =
      (m • f : Lp F 2 (volume : Measure E)) := by
  refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).coeFn_holder (r := 2) m f,
    Lp.coeFn_lpSMul (r := 2) m f] with ξ h1 h2
  simp [h1, h2]

private theorem memSobolev_and_norm_le_of_hilbertComplexMethod {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (u : (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ) :
    ∃ w : H^{(1 - θ) * s₀ + θ * s₁}(E, F),
      w.toDistr = (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed
        (ComplexMethodSpace.toSum u) ∧ ‖w‖ ≤ ‖u‖ := by
  let C := besselPotentialCouple E F s₀ s₁ 2 2
  set Δ : ℝ := s₁ - s₀
  let u₀ : H^{s₀}(E, F) := hilbertSumToFst F hle (ComplexMethodSpace.toSum u)
  let H₀ : Lp F 2 (volume : Measure E) := 𝓕 u₀.toLp
  let holderOp : Lp ℂ ∞ (volume : Measure E) →L[ℂ]
      Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2
  have htrunc_le (R : ℝ) (g : C.stripTraces) (hgu : ComplexMethodSpace.mk θ g = u) :
      ‖(truncBesselPower (E := E) R Δ (θ : ℂ) • H₀ : Lp F 2 (volume : Measure E))‖ ≤ ‖g‖ := by
    let ψ : Lp F 2 (volume : Measure E) := truncBesselPower (E := E) R Δ (θ : ℂ) • H₀
    let Hmap : C.SumSpace →L[ℂ] Lp F 2 (volume : Measure E) :=
      (Lp.fourierTransformₗᵢ E F).toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((BesselPotentialSpace.toLpₗᵢ E F s₀ 2).toContinuousLinearEquiv.toContinuousLinearMap.comp
          (hilbertSumToFst F hle))
    let Hfun : ℂ → Lp F 2 (volume : Measure E) := fun z ↦ Hmap (C.stripFunction g z)
    have hHfun_eq (z : ℂ) : Hfun z = 𝓕 (hilbertSumToFst F hle (C.stripFunction g z)).toLp := by
      dsimp only [Hfun, Hmap]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        BesselPotentialSpace.toLpₗᵢ_apply]
      rfl
    let B : Lp ℂ ∞ (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) →L[ℂ] ℂ :=
      (ContinuousLinearMap.compL ℂ (Lp F 2 (volume : Measure E)) (Lp F 2 (volume : Measure E)) ℂ
        (innerSL ℂ ψ)).comp holderOp
    let φ : ℂ → ℂ := fun z ↦ B (truncBesselPower (E := E) R Δ z) (Hfun z)
    have hφ_eq (z : ℂ) : φ z = inner ℂ ψ
        ((truncBesselPower (E := E) R Δ z • Hfun z : Lp F 2 (volume : Measure E))) := by
      dsimp only [φ, B]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, lpHolder_apply_eq_smul]
    have hF := C.isStripFunction_stripFunction g
    have hH_diff : DiffContOnCl ℂ Hfun (verticalStrip 0 1) :=
      Hmap.differentiable.comp_diffContOnCl hF.diffContOnCl
    have hB_diff : DiffContOnCl ℂ (fun z ↦ B (truncBesselPower (E := E) R Δ z))
        (verticalStrip 0 1) :=
      (B.differentiable.comp (differentiable_truncBesselPower (E := E) R Δ)).diffContOnCl
    have hφ_diff : DiffContOnCl ℂ φ (verticalStrip 0 1) :=
      ⟨hB_diff.differentiableOn.clm_apply hH_diff.differentiableOn,
        hB_diff.continuousOn.clm_apply hH_diff.continuousOn⟩
    have hφ_bdd : BddAbove ((norm ∘ φ) '' verticalClosedStrip 0 1) := by
      obtain ⟨M, hM⟩ := hF.exists_norm_le
      refine ⟨‖ψ‖ * Real.exp (|Δ / 2| * Real.log (1 + R ^ 2)) * max M 0, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [Function.comp_apply, hφ_eq]
      have hz_re : |z.re| ≤ 1 := by
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hz
        rw [abs_of_nonneg hz.1]; exact hz.2
      have htm : ‖truncBesselPower (E := E) R Δ z‖ ≤
          Real.exp (|Δ / 2| * Real.log (1 + R ^ 2)) :=
        (norm_truncBesselPower_le (E := E) R Δ z).trans (Real.exp_le_exp.2 (by
          have hnn : 0 ≤ |Δ / 2| * Real.log (1 + R ^ 2) :=
            mul_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith [sq_nonneg R]))
          nlinarith))
      have hHz : ‖Hfun z‖ ≤ max M 0 := by
        rw [hHfun_eq, BesselPotentialSpace.norm_fourier_toLp_eq]
        exact (norm_hilbertSumToFst_le F hle _).trans ((hM z hz).trans (le_max_left _ _))
      refine (norm_inner_le_norm ψ _).trans ?_
      have hsm : ‖(truncBesselPower (E := E) R Δ z • Hfun z : Lp F 2 volume)‖ ≤
          Real.exp (|Δ / 2| * Real.log (1 + R ^ 2)) * max M 0 :=
        (Lp.norm_smul_le _ _).trans (mul_le_mul htm hHz (norm_nonneg _) (Real.exp_pos _).le)
      exact (mul_le_mul_of_nonneg_left hsm (norm_nonneg ψ)).trans_eq (by ring)
    have hbd0 : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖φ z‖ ≤ ‖ψ‖ * ‖g‖ := by
      intro z hz
      have hzeq : z = (z.im : ℂ) * I := Complex.ext (by simpa using hz) (by simp)
      rw [hzeq, hφ_eq]
      have hH0 : Hfun ((z.im : ℂ) * I) =
          𝓕 ((g : C₀(ℝ, H^{s₀}(E, F)) × C₀(ℝ, H^{s₁}(E, F))).1 z.im).toLp := by
        rw [hHfun_eq, C.stripFunction_mul_I]
        dsimp only [C, hilbertSumToFst]
        rw [CompatibleCouple.sumLift_fstToSum, ContinuousLinearMap.id_apply]
      refine (norm_inner_le_norm ψ _).trans ?_
      rw [hH0]
      have h1 : ‖(truncBesselPower (E := E) R Δ ((z.im : ℂ) * I) •
          𝓕 ((g : C₀(ℝ, H^{s₀}(E, F)) × C₀(ℝ, H^{s₁}(E, F))).1 z.im).toLp :
          Lp F 2 volume)‖ ≤ ‖g‖ := by
        refine (Lp.norm_smul_le _ _).trans ?_
        rw [BesselPotentialSpace.norm_fourier_toLp_eq]
        exact (mul_le_mul (norm_truncBesselPower_mul_I_le (E := E) R Δ z.im)
          ((ZeroAtInftyContinuousMap.norm_coe_le_norm _ z.im).trans (le_max_left _ _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg ψ)
    have hbd1 : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖φ z‖ ≤ ‖ψ‖ * ‖g‖ := by
      intro z hz
      have hzeq : z = 1 + (z.im : ℂ) * I := Complex.ext (by simpa using hz) (by simp)
      rw [hzeq, hφ_eq]
      set v₁ : H^{s₁}(E, F) := (g : C₀(ℝ, H^{s₀}(E, F)) × C₀(ℝ, H^{s₁}(E, F))).2 z.im
      have hH1 : Hfun (1 + (z.im : ℂ) * I) =
          𝓕 (BesselPotentialSpace.inclusion hle v₁).toLp := by
        rw [hHfun_eq, C.stripFunction_one_add_mul_I]
        dsimp only [C, hilbertSumToFst]
        rw [CompatibleCouple.sumLift_sndToSum]
      have hprod : (truncBesselPower (E := E) R Δ (1 + (z.im : ℂ) * I) •
            Hfun (1 + (z.im : ℂ) * I) : Lp F 2 volume) =
          (truncBesselPower (E := E) R Δ ((z.im : ℂ) * I) • 𝓕 v₁.toLp : Lp F 2 volume) := by
        rw [hH1]
        refine Lp.ext ?_
        filter_upwards
          [Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) R Δ (1 + (z.im : ℂ) * I))
            (𝓕 (BesselPotentialSpace.inclusion hle v₁).toLp : Lp F 2 volume),
          Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) R Δ ((z.im : ℂ) * I))
            (𝓕 v₁.toLp : Lp F 2 volume),
          coeFn_truncBesselPower (E := E) R Δ (1 + (z.im : ℂ) * I),
          coeFn_truncBesselPower (E := E) R Δ ((z.im : ℂ) * I),
          hilbert_fourier_inclusion_ae F hle v₁] with ξ h1 h2 h3 h4 h5
        rw [h1, h2, Pi.smul_apply', Pi.smul_apply', h3, h4]
        by_cases hξ : ξ ∈ ball (0 : E) R
        · rw [indicator_of_mem hξ, indicator_of_mem hξ, ← h5, smul_smul, ← Complex.exp_add]
          congr 2
          dsimp only [Δ]; simp only [truncBesselLog]
          push_cast; ring
        · simp [indicator_of_notMem hξ]
      refine (norm_inner_le_norm ψ _).trans ?_
      rw [hprod]
      have h1 : ‖(truncBesselPower (E := E) R Δ ((z.im : ℂ) * I) • 𝓕 v₁.toLp :
          Lp F 2 volume)‖ ≤ ‖g‖ := by
        refine (Lp.norm_smul_le _ _).trans ?_
        rw [BesselPotentialSpace.norm_fourier_toLp_eq]
        exact (mul_le_mul (norm_truncBesselPower_mul_I_le (E := E) R Δ z.im)
          ((ZeroAtInftyContinuousMap.norm_coe_le_norm _ z.im).trans (le_max_right _ _))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg ψ)
    have hthree := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' φ
      (z := (θ : ℂ)) (by simpa [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]
        using hθ) hφ_diff hφ_bdd hbd0 hbd1
    have hφθ : φ (θ : ℂ) = inner ℂ ψ ψ := by
      rw [hφ_eq, hHfun_eq]
      dsimp only [ψ, H₀, u₀]
      rw [← hgu, ComplexMethodSpace.toSum_mk, CompatibleCouple.stripEval_apply]
    rw [hφθ, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg ψ), ofReal_re] at hthree
    have hrhs : (‖ψ‖ * ‖g‖) ^ (1 - θ) * (‖ψ‖ * ‖g‖) ^ θ = ‖ψ‖ * ‖g‖ := by
      rw [← Real.rpow_add_of_nonneg (by positivity) (sub_nonneg.2 hθ.2) hθ.1,
        sub_add_cancel, Real.rpow_one]
    rw [hrhs, sq] at hthree
    by_cases hψ0 : ‖ψ‖ = 0
    · rw [hψ0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left hthree (lt_of_le_of_ne (norm_nonneg ψ) (Ne.symm hψ0))
  have htrunc_u (R : ℝ) :
      ‖(truncBesselPower (E := E) R Δ (θ : ℂ) • H₀ : Lp F 2 volume)‖ ≤ ‖u‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨g, hgu, hglt⟩ := ComplexMethodSpace.norm_lt_iff.1 (lt_add_of_pos_right ‖u‖ hε)
    exact (htrunc_le R g hgu).trans hglt.le
  set f : E → F := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (θ * Δ / 2) : ℝ) : ℂ) • (H₀ : E → F) ξ
  have hf_meas : AEStronglyMeasurable f volume :=
    (Complex.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun ξ ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne')).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable H₀)
  have hlin : ∫⁻ ξ, ‖f ξ‖ₑ ^ (2 : ℝ) ∂volume ≤ (ENNReal.ofReal ‖u‖) ^ (2 : ℝ) := by
    let g_n : ℕ → E → ℝ≥0∞ := fun n ξ ↦
      ((ball (0 : E) (n : ℝ)).indicator (fun ξ ↦ ‖f ξ‖ₑ ^ (2 : ℝ))) ξ
    have hg_mono : Monotone g_n := fun m n hmn ξ ↦ by
      dsimp only [g_n]
      by_cases hxm : ξ ∈ ball (0 : E) (m : ℝ)
      · rw [indicator_of_mem hxm,
          indicator_of_mem (ball_subset_ball (Nat.cast_le.2 hmn) hxm)]
      · rw [indicator_of_notMem hxm]; exact zero_le
    have hg_meas (n : ℕ) : AEMeasurable (g_n n) volume :=
      (hf_meas.eNorm.pow_const 2).indicator measurableSet_ball
    have hsup : (fun ξ ↦ ‖f ξ‖ₑ ^ (2 : ℝ)) = fun ξ ↦ ⨆ n : ℕ, g_n n ξ := by
      funext ξ
      refine le_antisymm ?_ (iSup_le fun n ↦ by
        dsimp only [g_n]; by_cases h : ξ ∈ ball (0 : E) (n : ℝ) <;> simp [h])
      obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
      exact le_iSup_of_le n (by simp [g_n, mem_ball_zero_iff.2 hn])
    rw [hsup, lintegral_iSup' hg_meas (Eventually.of_forall fun ξ ↦ fun _ _ h ↦ hg_mono h ξ)]
    refine iSup_le fun n ↦ ?_
    have hstep := htrunc_u (n : ℝ)
    rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable _)] at hstep
    simp only [ENNReal.toReal_ofNat] at hstep
    have hstep' : (∫⁻ ξ, ‖((truncBesselPower (E := E) (n : ℝ) Δ (θ : ℂ) • H₀ : Lp F 2 volume) :
        E → F) ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ‖u‖ :=
      (ENNReal.le_ofReal_iff_toReal_le (by
        have hlt := Lp.eLpNorm_lt_top (truncBesselPower (E := E) (n : ℝ) Δ (θ : ℂ) • H₀ :
          Lp F 2 volume)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable _)] at hlt
        simpa using hlt.ne) (norm_nonneg u)).2 hstep
    have hsq := ENNReal.rpow_le_rpow hstep' (show (0 : ℝ) ≤ 2 by norm_num)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one] at hsq
    refine (lintegral_mono_ae ?_).trans hsq
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) (n : ℝ) Δ (θ : ℂ)) H₀,
      coeFn_truncBesselPower (E := E) (n : ℝ) Δ (θ : ℂ)] with ξ h1 h2
    rw [h1, Pi.smul_apply', h2]
    dsimp only [g_n, f]
    by_cases hξ : ξ ∈ ball (0 : E) (n : ℝ)
    · rw [indicator_of_mem hξ, indicator_of_mem hξ]
      have hexp : Complex.exp ((θ : ℂ) * (truncBesselLog Δ ξ : ℂ)) =
          (((1 + ‖ξ‖ ^ 2) ^ (θ * Δ / 2) : ℝ) : ℂ) := by
        rw [truncBesselLog,
          show (θ : ℂ) * ((Δ / 2 * Real.log (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) =
            ((θ * Δ / 2 * Real.log (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by positivity)]
      rw [hexp]
    · simp [indicator_of_notMem hξ]
  have hf_eLp : eLpNorm f 2 volume ≤ ENNReal.ofReal ‖u‖ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf_meas]
    simp only [ENNReal.toReal_ofNat]
    exact (ENNReal.rpow_le_rpow hlin (by norm_num)).trans_eq (by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one])
  have hf_mem : MemLp f 2 volume := hf_eLp.trans_lt ENNReal.ofReal_lt_top
  let G : Lp F 2 (volume : Measure E) := hf_mem.toLp f
  let sθ : ℝ := (1 - θ) * s₀ + θ * s₁
  have hsmul : TemperedDistribution.smulLeftCLM F
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (sθ / 2) : ℝ) : ℂ))
      (𝓕 (C.sumSpaceEmbed (ComplexMethodSpace.toSum u))) = (G : 𝓢'(E, F)) := by
    have hu₀_eq : C.sumSpaceEmbed (ComplexMethodSpace.toSum u) = u₀.toDistr :=
      (toDistr_hilbertSumToFst F hle _).symm
    rw [hu₀_eq]
    have h1 : TemperedDistribution.smulLeftCLM F
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)) (𝓕 u₀.toDistr) = (H₀ : 𝓢'(E, F)) := by
      rw [← TemperedDistribution.fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
        u₀.bessel_toDistr_eq_toLp]
      exact Lp.fourier_toTemperedDistribution_eq u₀.toLp
    have hsplit : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (sθ / 2) : ℝ) : ℂ)) =
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)) *
        (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (θ * Δ / 2) : ℝ) : ℂ)) := by
      funext ξ
      simp only [Pi.mul_apply, ← Complex.ofReal_mul]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2)]
      congr 2; dsimp only [sθ, Δ]; ring
    have htemp₁ : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (θ * Δ / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      simpa only [← TemperedDistribution.complexBesselSymbol_ofReal (θ * Δ)] using
        TemperedDistribution.hasTemperateGrowth_complexBesselSymbol (E := E) ((θ * Δ : ℝ) : ℂ)
    have htemp₂ : (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
      simpa only [← TemperedDistribution.complexBesselSymbol_ofReal s₀] using
        TemperedDistribution.hasTemperateGrowth_complexBesselSymbol (E := E) (s₀ : ℂ)
    rw [hsplit, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply htemp₂ htemp₁, h1]
    ext φ
    rw [Lp.smulLeftCLM_toTemperedDistribution_apply htemp₁ H₀ φ, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp] with ξ hξ
    rw [hξ, smul_comm]
  have hmem_sob : (C.sumSpaceEmbed (ComplexMethodSpace.toSum u)).MemSobolev sθ 2 :=
    TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.2 ⟨G, hsmul⟩
  refine ⟨hmem_sob.toBesselPotentialSpace, hmem_sob.toBesselPotentialSpace_toDistr, ?_⟩
  rw [BesselPotentialSpace.norm_eq_of_smulLeftCLM_fourier_eq
    (by rw [hmem_sob.toBesselPotentialSpace_toDistr]; exact hsmul)]
  rw [Lp.norm_def, eLpNorm_congr_ae hf_mem.coeFn_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_eLp).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg u))

private theorem exists_hilbertComplexMethod_of_bessel {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) (w : H^{(1 - θ) * s₀ + θ * s₁}(E, F)) :
    ∃ u : (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ,
      (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed (ComplexMethodSpace.toSum u) =
        w.toDistr ∧ ‖u‖ ≤ ‖w‖ := by
  let C := besselPotentialCouple E F s₀ s₁ 2 2
  set Δ : ℝ := s₁ - s₀
  let sθ : ℝ := (1 - θ) * s₀ + θ * s₁
  let h : Lp F 2 (volume : Measure E) := 𝓕 w.toLp
  let holderOp : Lp ℂ ∞ (volume : Measure E) →L[ℂ]
      Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] F →L[ℂ] F).holderL volume ∞ 2 2
  have h_ball (R : ℝ) (h_in : Lp F 2 (volume : Measure E))
      (hsupp : ∀ᵐ ξ ∂volume, ξ ∉ ball (0 : E) R → h_in ξ = 0) :
      ∃ u : C.ComplexMethodSpace θ,
        (hilbertSumToFst F hle (ComplexMethodSpace.toSum u)).toLp =
          𝓕⁻ ((truncBesselPower (E := E) R (-Δ) (θ : ℂ) • h_in : Lp F 2 volume)) ∧
          ‖u‖ ≤ ‖h_in‖ := by
    let target : H^{s₀}(E, F) :=
      (BesselPotentialSpace.toLpₗᵢ E F s₀ 2).symm
        (𝓕⁻ ((truncBesselPower (E := E) R (-Δ) (θ : ℂ) • h_in : Lp F 2 volume)))
    have hstrip (ε : ℝ) (hε : 0 < ε) :
        ∃ g : C₀(ℝ, H^{s₀}(E, F)) × C₀(ℝ, H^{s₁}(E, F)),
          C.IsStripFunction (fun z ↦ C.fstToSum ((BesselPotentialSpace.toLpₗᵢ E F s₀ 2).symm
            (𝓕⁻ ((Complex.exp ((ε : ℂ) * (z - (θ : ℂ)) ^ 2)) •
              (truncBesselPower (E := E) R (-Δ) z • h_in : Lp F 2 volume))))) g ∧
            ‖g‖ ≤ Real.exp ε * ‖h_in‖ := by
      let gauss (z : ℂ) : ℂ := Complex.exp ((ε : ℂ) * (z - (θ : ℂ)) ^ 2)
      have hgauss_norm (z : ℂ) : ‖gauss z‖ = Real.exp (ε * ((z.re - θ) ^ 2 - z.im ^ 2)) := by
        rw [Complex.norm_exp]; congr 1; simp [sq]
      have hgauss_le {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) : ‖gauss z‖ ≤ Real.exp ε := by
        rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hz
        rw [hgauss_norm]
        refine Real.exp_le_exp.2 (mul_le_of_le_one_right hε.le ?_)
        have h1 : (z.re - θ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2
          (abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩)
        nlinarith [sq_nonneg z.im]
      have hgauss_vanish (a : ℝ) :
          Tendsto (fun t : ℝ ↦ ‖gauss ((a : ℂ) + (t : ℂ) * I)‖) (cocompact ℝ) (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ ↦ t ^ 2) (cocompact ℝ) atTop :=
          ((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
            fun _ ↦ by simp
        exact (Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ ((a - θ) ^ 2)
          (tendsto_neg_atTop_atBot.comp hsq)).const_mul_atBot hε)).congr fun t ↦ by
          simp [hgauss_norm, sub_eq_add_neg]
      let smulOp : Lp ℂ ∞ (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
        holderOp.flip h_in
      have hsmulOp (m : Lp ℂ ∞ (volume : Measure E)) :
          smulOp m = (m • h_in : Lp F 2 volume) := lpHolder_apply_eq_smul F m h_in
      let L₀ : Lp F 2 (volume : Measure E) →L[ℂ] H^{s₀}(E, F) :=
        (BesselPotentialSpace.toLpₗᵢ E F s₀ 2).symm.toContinuousLinearEquiv
          |>.toContinuousLinearMap.comp
          (Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      let L₁ : Lp F 2 (volume : Measure E) →L[ℂ] H^{s₁}(E, F) :=
        (BesselPotentialSpace.toLpₗᵢ E F s₁ 2).symm.toContinuousLinearEquiv
          |>.toContinuousLinearMap.comp
          (Lp.fourierTransformₗᵢ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hL₀_norm (v : Lp F 2 (volume : Measure E)) : ‖L₀ v‖ = ‖v‖ := by
        change ‖(BesselPotentialSpace.toLpₗᵢ E F s₀ 2).symm
          ((Lp.fourierTransformₗᵢ E F).symm v)‖ = _
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      have hL₁_norm (v : Lp F 2 (volume : Measure E)) : ‖L₁ v‖ = ‖v‖ := by
        change ‖(BesselPotentialSpace.toLpₗᵢ E F s₁ 2).symm
          ((Lp.fourierTransformₗᵢ E F).symm v)‖ = _
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
      let Φ₀ (z : ℂ) : H^{s₀}(E, F) := L₀ (gauss z • smulOp (truncBesselPower (E := E) R (-Δ) z))
      let Φ (z : ℂ) : C.SumSpace := C.fstToSum (Φ₀ z)
      let g₀Fun (t : ℝ) : H^{s₀}(E, F) := Φ₀ ((t : ℂ) * I)
      let g₁Fun (t : ℝ) : H^{s₁}(E, F) :=
        L₁ (gauss (1 + (t : ℂ) * I) • smulOp (truncBesselPower (E := E) R (-Δ) ((t : ℂ) * I)))
      have hgauss_diff : Differentiable ℂ gauss :=
        Complex.differentiable_exp.comp
          ((differentiable_const _).mul ((differentiable_id.sub (differentiable_const _)).pow 2))
      have hg₀_cont : Continuous g₀Fun :=
        L₀.continuous.comp <|
          (hgauss_diff.continuous.comp (Complex.continuous_ofReal.mul continuous_const)).smul
            (smulOp.continuous.comp
              ((differentiable_truncBesselPower (E := E) R (-Δ)).continuous.comp
                (Complex.continuous_ofReal.mul continuous_const)))
      have hg₁_cont : Continuous g₁Fun :=
        L₁.continuous.comp <|
          (hgauss_diff.continuous.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).smul
            (smulOp.continuous.comp
              ((differentiable_truncBesselPower (E := E) R (-Δ)).continuous.comp
                (Complex.continuous_ofReal.mul continuous_const)))
      have hg₀_norm (t : ℝ) : ‖g₀Fun t‖ ≤ ‖gauss ((t : ℂ) * I)‖ * ‖h_in‖ := by
        dsimp only [g₀Fun, Φ₀]
        rw [hL₀_norm, norm_smul, hsmulOp]
        exact mul_le_mul_of_nonneg_left
          ((Lp.norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right
            (norm_truncBesselPower_mul_I_le (E := E) R (-Δ) t) (norm_nonneg _)).trans_eq
            (one_mul _))) (norm_nonneg _)
      have hg₁_norm (t : ℝ) : ‖g₁Fun t‖ ≤ ‖gauss (1 + (t : ℂ) * I)‖ * ‖h_in‖ := by
        dsimp only [g₁Fun]
        rw [hL₁_norm, norm_smul, hsmulOp]
        exact mul_le_mul_of_nonneg_left
          ((Lp.norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right
            (norm_truncBesselPower_mul_I_le (E := E) R (-Δ) t) (norm_nonneg _)).trans_eq
            (one_mul _))) (norm_nonneg _)
      let g₀ : C₀(ℝ, H^{s₀}(E, F)) :=
        ⟨⟨g₀Fun, hg₀_cont⟩, squeeze_zero_norm hg₀_norm
          (by simpa using (hgauss_vanish 0).mul_const ‖h_in‖)⟩
      let g₁ : C₀(ℝ, H^{s₁}(E, F)) :=
        ⟨⟨g₁Fun, hg₁_cont⟩, squeeze_zero_norm hg₁_norm
          (by simpa using (hgauss_vanish 1).mul_const ‖h_in‖)⟩
      have hΦ_diff : Differentiable ℂ Φ :=
        (C.fstToSum.comp L₀).differentiable.comp <|
          hgauss_diff.smul
            (smulOp.differentiable.comp (differentiable_truncBesselPower (E := E) R (-Δ)))
      have hΦ_bdd : Bornology.IsBounded (Φ '' verticalClosedStrip 0 1) := by
        refine isBounded_iff_forall_norm_le.2
          ⟨Real.exp ε * Real.exp (|-Δ / 2| * Real.log (1 + R ^ 2)) * ‖h_in‖, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        refine (C.norm_fstToSum_le _).trans ?_
        dsimp only [Φ₀]
        rw [hL₀_norm, norm_smul, hsmulOp]
        have hz_re : |z.re| ≤ 1 := by
          rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff] at hz
          rw [abs_of_nonneg hz.1]; exact hz.2
        have htm : ‖truncBesselPower (E := E) R (-Δ) z‖ ≤
            Real.exp (|-Δ / 2| * Real.log (1 + R ^ 2)) :=
          (norm_truncBesselPower_le (E := E) R (-Δ) z).trans (Real.exp_le_exp.2 (by
            have hnn : 0 ≤ |-Δ / 2| * Real.log (1 + R ^ 2) :=
              mul_nonneg (abs_nonneg _) (Real.log_nonneg (by linarith [sq_nonneg R]))
            nlinarith))
        exact (mul_le_mul (hgauss_le hz)
          ((Lp.norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right htm (norm_nonneg _)))
          (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
      have hΦ_right (t : ℝ) : Φ (1 + (t : ℂ) * I) = C.sndToSum (g₁ t) := by
        apply C.sumSpace_ext
        rw [CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum,
          besselPotentialCouple_embed₀_apply, besselPotentialCouple_embed₁_apply]
        change (Φ₀ (1 + (t : ℂ) * I)).toDistr = (g₁Fun t).toDistr
        rw [← BesselPotentialSpace.toDistr_inclusion hle (g₁Fun t)]
        congr 1
        apply BesselPotentialSpace.injective_toLp
        apply (Lp.fourierTransformₗᵢ E F).injective
        refine Lp.ext ?_
        have hinc := hilbert_fourier_inclusion_ae F hle (g₁Fun t)
        have hfg₁ : (𝓕 (g₁Fun t).toLp : Lp F 2 volume) =
            gauss (1 + (t : ℂ) * I) •
              ((truncBesselPower (E := E) R (-Δ) ((t : ℂ) * I) • h_in : Lp F 2 volume)) := by
          dsimp only [g₁Fun, L₁]
          rw [hsmulOp]
          change 𝓕 ((BesselPotentialSpace.toLpₗᵢ E F s₁ 2).symm
            ((Lp.fourierTransformₗᵢ E F).symm _)).toLp = _
          rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
          exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
        have hfg₀ : (𝓕 (Φ₀ (1 + (t : ℂ) * I)).toLp : Lp F 2 volume) =
            gauss (1 + (t : ℂ) * I) •
              ((truncBesselPower (E := E) R (-Δ) (1 + (t : ℂ) * I) • h_in : Lp F 2 volume)) := by
          dsimp only [Φ₀, L₀]
          rw [hsmulOp]
          change 𝓕 ((BesselPotentialSpace.toLpₗᵢ E F s₀ 2).symm
            ((Lp.fourierTransformₗᵢ E F).symm _)).toLp = _
          rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
          exact (Lp.fourierTransformₗᵢ E F).apply_symm_apply _
        filter_upwards [hinc, hsupp,
          Lp.coeFn_smul (gauss (1 + (t : ℂ) * I))
            ((truncBesselPower (E := E) R (-Δ) (1 + (t : ℂ) * I) • h_in : Lp F 2 volume)),
          Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) R (-Δ) (1 + (t : ℂ) * I)) h_in,
          coeFn_truncBesselPower (E := E) R (-Δ) (1 + (t : ℂ) * I),
          Lp.coeFn_smul (gauss (1 + (t : ℂ) * I))
            ((truncBesselPower (E := E) R (-Δ) ((t : ℂ) * I) • h_in : Lp F 2 volume)),
          Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) R (-Δ) ((t : ℂ) * I)) h_in,
          coeFn_truncBesselPower (E := E) R (-Δ) ((t : ℂ) * I)] with
          ξ h1 h2 h3 h4 h5 h6 h7 h8
        change ((𝓕 (Φ₀ (1 + (t : ℂ) * I)).toLp : Lp F 2 volume) : E → F) ξ =
          ((𝓕 (BesselPotentialSpace.inclusion hle (g₁Fun t)).toLp : Lp F 2 volume) : E → F) ξ
        rw [hfg₀, h3, Pi.smul_apply, h4, Pi.smul_apply', h5]
        have hinv : ((𝓕 (BesselPotentialSpace.inclusion hle (g₁Fun t)).toLp : Lp F 2 volume) :
              E → F) ξ =
            Complex.exp (-(((s₁ - s₀ : ℝ) : ℂ) * (truncBesselLog 1 ξ : ℂ))) •
              ((𝓕 (g₁Fun t).toLp : Lp F 2 volume) : E → F) ξ := by
          rw [← h1, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
        rw [hinv, hfg₁, h6, Pi.smul_apply, h7, Pi.smul_apply', h8]
        by_cases hξ : ξ ∈ ball (0 : E) R
        · rw [indicator_of_mem hξ, indicator_of_mem hξ,
            smul_comm (Complex.exp (-(((s₁ - s₀ : ℝ) : ℂ) * (truncBesselLog 1 ξ : ℂ))))
              (gauss (1 + (t : ℂ) * I))]
          congr 1
          rw [smul_smul, ← Complex.exp_add]
          congr 2; dsimp only [Δ]; simp only [truncBesselLog]; push_cast; ring
        · simp [indicator_of_notMem hξ, h2 hξ]
      have hΦ_eq : Φ = fun z ↦ C.fstToSum ((BesselPotentialSpace.toLpₗᵢ E F s₀ 2).symm
          (𝓕⁻ ((Complex.exp ((ε : ℂ) * (z - (θ : ℂ)) ^ 2)) •
            (truncBesselPower (E := E) R (-Δ) z • h_in : Lp F 2 volume)))) := by
        funext z
        dsimp only [Φ, Φ₀, L₀, gauss]
        rw [hsmulOp]
        rfl
      refine ⟨(g₀, g₁), hΦ_eq ▸ ⟨hΦ_diff.diffContOnCl, hΦ_bdd, fun _ ↦ rfl, hΦ_right⟩, ?_⟩
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
        intro t
        exact (hg₀_norm t).trans (mul_le_mul_of_nonneg_right
          (hgauss_le (by simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]))
          (norm_nonneg _))
      · rw [ZeroAtInftyContinuousMap.norm_le (by positivity)]
        intro t
        exact (hg₁_norm t).trans (mul_le_mul_of_nonneg_right
          (hgauss_le (by simp [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff]))
          (norm_nonneg _))
    obtain ⟨g1, hg1, _⟩ := hstrip 1 zero_lt_one
    have hex : ∃ u : C.ComplexMethodSpace θ, ComplexMethodSpace.toSum u = C.fstToSum target := by
      rw [ComplexMethodSpace.exists_toSum_eq_iff hθ]
      refine ⟨_, g1, hg1, ?_⟩
      simp [target]
    obtain ⟨u, hu⟩ := hex
    refine ⟨u, ?_, ?_⟩
    · rw [hu, hilbertSumToFst, CompatibleCouple.sumLift_fstToSum, ContinuousLinearMap.id_apply]
      rw [← BesselPotentialSpace.toLpₗᵢ_apply]
      exact (BesselPotentialSpace.toLpₗᵢ E F s₀ 2).apply_symm_apply _
    · have hle_exp (ε : ℝ) (hε : 0 < ε) : ‖u‖ ≤ Real.exp ε * ‖h_in‖ := by
        obtain ⟨gε, hgε, hgnorm⟩ := hstrip ε hε
        exact (ComplexMethodSpace.norm_le_of_toSum_eq hθ hgε (by simp [hu, target])).trans hgnorm
      have htend : Tendsto (fun n : ℕ ↦ Real.exp (((n : ℝ) + 1)⁻¹) * ‖h_in‖) atTop (𝓝 ‖h_in‖) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).mul_const ‖h_in‖
      exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hle_exp _ (by positivity))
  let indMem (n : ℕ) : MemLp ((ball (0 : E) (n : ℝ)).indicator (h : E → F)) 2 volume :=
    (Lp.memLp h).indicator measurableSet_ball.nullMeasurableSet
  let hSeq (n : ℕ) : Lp F 2 (volume : Measure E) := (indMem n).toLp _
  have hSeq_supp (n : ℕ) : ∀ᵐ ξ ∂volume, ξ ∉ ball (0 : E) (n : ℝ) → hSeq n ξ = 0 := by
    filter_upwards [(indMem n).coeFn_toLp] with ξ hξ hnot
    rw [hξ, indicator_of_notMem hnot]
  have hSeq_tendsto : Tendsto hSeq atTop (𝓝 h) := tendsto_indicator_ball_L2 F h
  choose uSeq huSeq_lp huSeq_norm using fun n : ℕ ↦ h_ball (n : ℝ) (hSeq n) (hSeq_supp n)
  have huSeq_sub (m n : ℕ) : ‖uSeq m - uSeq n‖ ≤ ‖hSeq m - hSeq n‖ := by
    let k : ℕ := max m n
    have hsupp_sub : ∀ᵐ ξ ∂volume, ξ ∉ ball (0 : E) (k : ℝ) → (hSeq m - hSeq n) ξ = 0 := by
      filter_upwards [Lp.coeFn_sub (hSeq m) (hSeq n), hSeq_supp m, hSeq_supp n] with ξ h1 hm hn hk
      rw [h1, Pi.sub_apply,
        hm fun h' ↦ hk (ball_subset_ball (Nat.cast_le.2 (le_max_left m n)) h'),
        hn fun h' ↦ hk (ball_subset_ball (Nat.cast_le.2 (le_max_right m n)) h'), sub_self]
    obtain ⟨v, hv_lp, hv_norm⟩ := h_ball (k : ℝ) (hSeq m - hSeq n) hsupp_sub
    have heq : uSeq m - uSeq n = v := by
      apply ComplexMethodSpace.ext; apply C.sumSpace_ext
      rw [← toDistr_hilbertSumToFst F hle, ← toDistr_hilbertSumToFst F hle]
      congr 1; apply BesselPotentialSpace.injective_toLp
      rw [map_sub, map_sub, BesselPotentialSpace.toLp_sub, huSeq_lp m, huSeq_lp n, hv_lp]
      apply (Lp.fourierTransformₗᵢ E F).injective
      rw [map_sub]
      have hff (x : Lp F 2 (volume : Measure E)) :
          Lp.fourierTransformₗᵢ E F (𝓕⁻ x) = x :=
        (Lp.fourierTransformₗᵢ E F).apply_symm_apply x
      rw [hff, hff, hff]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub
          ((truncBesselPower (E := E) (m : ℝ) (-Δ) (θ : ℂ) • hSeq m : Lp F 2 volume))
          ((truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ) • hSeq n : Lp F 2 volume)),
        Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) (m : ℝ) (-Δ) (θ : ℂ)) (hSeq m),
        Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ)) (hSeq n),
        Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) (k : ℝ) (-Δ) (θ : ℂ)) (hSeq m - hSeq n),
        Lp.coeFn_sub (hSeq m) (hSeq n),
        coeFn_truncBesselPower (E := E) (m : ℝ) (-Δ) (θ : ℂ),
        coeFn_truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ),
        coeFn_truncBesselPower (E := E) (k : ℝ) (-Δ) (θ : ℂ),
        hSeq_supp m, hSeq_supp n] with ξ h1 h2 h3 h4 h5 h6 h7 h8 hm hn
      rw [h1, Pi.sub_apply, h2, h3, h4, Pi.smul_apply', Pi.smul_apply', Pi.smul_apply', h5,
        Pi.sub_apply, h6, h7, h8]
      by_cases hξm : ξ ∈ ball (0 : E) (m : ℝ)
      · have hξk : ξ ∈ ball (0 : E) (k : ℝ) :=
          ball_subset_ball (Nat.cast_le.2 (le_max_left m n)) hξm
        by_cases hξn : ξ ∈ ball (0 : E) (n : ℝ)
        · rw [indicator_of_mem hξm, indicator_of_mem hξn, indicator_of_mem hξk, smul_sub]
        · rw [indicator_of_mem hξm, indicator_of_notMem hξn, indicator_of_mem hξk, hn hξn]; simp
      · by_cases hξn : ξ ∈ ball (0 : E) (n : ℝ)
        · have hξk : ξ ∈ ball (0 : E) (k : ℝ) :=
            ball_subset_ball (Nat.cast_le.2 (le_max_right m n)) hξn
          rw [indicator_of_notMem hξm, indicator_of_mem hξn, indicator_of_mem hξk, hm hξm]; simp
        · rw [indicator_of_notMem hξm, indicator_of_notMem hξn, hm hξm, hn hξn]; simp
    exact heq ▸ hv_norm
  have huSeq_cauchy : CauchySeq uSeq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hSeq_tendsto.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    exact (huSeq_sub m n).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete huSeq_cauchy
  have hle_s : s₀ ≤ sθ := by dsimp only [sθ]; nlinarith [hθ.1, hθ.2, hle]
  refine ⟨u, ?_, ?_⟩
  · have hu_toLp : (hilbertSumToFst F hle (ComplexMethodSpace.toSum u)).toLp =
        (BesselPotentialSpace.inclusion hle_s w).toLp := by
      have hl1 : Tendsto (fun n ↦ (hilbertSumToFst F hle (ComplexMethodSpace.toSum (uSeq n))).toLp)
          atTop (𝓝 (hilbertSumToFst F hle (ComplexMethodSpace.toSum u)).toLp) := by
        have hcomp := ((BesselPotentialSpace.toLpₗᵢ E F s₀ 2).continuous.comp
          ((hilbertSumToFst F hle).continuous.comp ComplexMethodSpace.toSum.continuous)).tendsto u
          |>.comp hu_lim
        simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using hcomp
      set fTarget : Lp F 2 (volume : Measure E) := 𝓕 (BesselPotentialSpace.inclusion hle_s w).toLp
      have hterm_eq (n : ℕ) :
          (truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ) • hSeq n : Lp F 2 volume) =
            ((Lp.memLp fTarget).indicator (measurableSet_ball (x := (0 : E))
              (ε := (n : ℝ))).nullMeasurableSet).toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ))
            (hSeq n), coeFn_truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ),
          (indMem n).coeFn_toLp,
          ((Lp.memLp fTarget).indicator (measurableSet_ball (x := (0 : E))
            (ε := (n : ℝ))).nullMeasurableSet).coeFn_toLp,
          hilbert_fourier_inclusion_ae F hle_s w] with ξ h1 h2 h3 h4 h5
        rw [h1, Pi.smul_apply', h2, h3, h4]
        by_cases hξ : ξ ∈ ball (0 : E) (n : ℝ)
        · rw [indicator_of_mem hξ, indicator_of_mem hξ, indicator_of_mem hξ]
          have hinv : (fTarget : E → F) ξ =
              Complex.exp (-(((sθ - s₀ : ℝ) : ℂ) * (truncBesselLog 1 ξ : ℂ))) • (h : E → F) ξ := by
            rw [← h5, smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
          rw [hinv]
          congr 2; simp only [truncBesselLog, sθ, Δ]; push_cast; ring
        · simp [indicator_of_notMem hξ]
      have hl2 : Tendsto (fun n : ℕ ↦
          𝓕⁻ ((truncBesselPower (E := E) (n : ℝ) (-Δ) (θ : ℂ) • hSeq n : Lp F 2 volume)))
          atTop (𝓝 (BesselPotentialSpace.inclusion hle_s w).toLp) := by
        have h1 := ((continuous_fourierInv (E := Lp F 2 (volume : Measure E))).tendsto
          fTarget).comp ((tendsto_indicator_ball_L2 F fTarget).congr fun n ↦ (hterm_eq n).symm)
        simpa [fTarget, fourierInv_fourier_eq, Function.comp_def] using h1
      exact tendsto_nhds_unique hl1 (hl2.congr fun n ↦ (huSeq_lp n).symm)
    rw [← toDistr_hilbertSumToFst F hle]
    have heq_w : hilbertSumToFst F hle (ComplexMethodSpace.toSum u) =
        BesselPotentialSpace.inclusion hle_s w :=
      BesselPotentialSpace.injective_toLp E F s₀ 2 hu_toLp
    rw [heq_w, BesselPotentialSpace.toDistr_inclusion]
  · have hnorm_lim : Tendsto (fun n ↦ ‖uSeq n‖) atTop (𝓝 ‖u‖) :=
      continuous_norm.continuousAt.tendsto.comp hu_lim
    have hh_lim : Tendsto (fun n ↦ ‖hSeq n‖) atTop (𝓝 ‖h‖) :=
      continuous_norm.continuousAt.tendsto.comp hSeq_tendsto
    have hle_h : ‖u‖ ≤ ‖h‖ := le_of_tendsto_of_tendsto hnorm_lim hh_lim
      (Eventually.of_forall huSeq_norm)
    rwa [BesselPotentialSpace.norm_fourier_toLp_eq] at hle_h

private def hilbertSobolevComplexMethodIsometryOfLe {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      H^{(1 - θ) * s₀ + θ * s₁}(E, F) := by
  let C := besselPotentialCouple E F s₀ s₁ 2 2
  let fwd (u : C.ComplexMethodSpace θ) : H^{(1 - θ) * s₀ + θ * s₁}(E, F) :=
    (memSobolev_and_norm_le_of_hilbertComplexMethod F hle hθ u).choose
  have hfwd_distr (u) : (fwd u).toDistr = C.sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
    (memSobolev_and_norm_le_of_hilbertComplexMethod F hle hθ u).choose_spec.1
  have hfwd_norm (u) : ‖fwd u‖ ≤ ‖u‖ :=
    (memSobolev_and_norm_le_of_hilbertComplexMethod F hle hθ u).choose_spec.2
  let bwd (w : H^{(1 - θ) * s₀ + θ * s₁}(E, F)) : C.ComplexMethodSpace θ :=
    (exists_hilbertComplexMethod_of_bessel F hle hθ w).choose
  have hbwd_distr (w) : C.sumSpaceEmbed (ComplexMethodSpace.toSum (bwd w)) = w.toDistr :=
    (exists_hilbertComplexMethod_of_bessel F hle hθ w).choose_spec.1
  have hbwd_norm (w) : ‖bwd w‖ ≤ ‖w‖ :=
    (exists_hilbertComplexMethod_of_bessel F hle hθ w).choose_spec.2
  exact LinearIsometryEquiv.ofBounds
    { toFun := fwd
      map_add' := fun u₁ u₂ ↦ BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_add, hfwd_distr, hfwd_distr, hfwd_distr, map_add, map_add])
      map_smul' := fun c u ↦ BesselPotentialSpace.ext (by
        rw [RingHom.id_apply, BesselPotentialSpace.toDistr_smul, hfwd_distr, hfwd_distr,
          map_smul, map_smul])
      invFun := bwd
      left_inv := fun u ↦ ComplexMethodSpace.ext <| C.sumSpace_ext (by
        rw [hbwd_distr, hfwd_distr])
      right_inv := fun w ↦ BesselPotentialSpace.ext (by
        rw [hfwd_distr, hbwd_distr]) }
    hfwd_norm hbwd_norm

private theorem toDistr_hilbertSobolevComplexMethodIsometryOfLe {s₀ s₁ : ℝ} (hle : s₀ ≤ s₁)
    {θ : ℝ} (hθ : θ ∈ Icc 0 1) (u : (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ) :
    (hilbertSobolevComplexMethodIsometryOfLe F hle hθ u).toDistr =
      (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
  (memSobolev_and_norm_le_of_hilbertComplexMethod F hle hθ u).choose_spec.1

private def besselCopyIsometry {s s' : ℝ} (hs : s = s') :
    H^{s}(E, F) ≃ₗᵢ[ℂ] H^{s'}(E, F) :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun w ↦ w.copy s' hs
      map_add' := fun w₁ w₂ ↦ BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_copy _ hs, BesselPotentialSpace.toDistr_add,
          BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_copy _ hs,
          BesselPotentialSpace.toDistr_copy _ hs])
      map_smul' := fun c w ↦ BesselPotentialSpace.ext (by
        rw [RingHom.id_apply, BesselPotentialSpace.toDistr_copy _ hs,
          BesselPotentialSpace.toDistr_smul, BesselPotentialSpace.toDistr_smul,
          BesselPotentialSpace.toDistr_copy _ hs])
      invFun := fun w ↦ w.copy s hs.symm
      left_inv := fun w ↦ BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_copy _ hs.symm, BesselPotentialSpace.toDistr_copy _ hs])
      right_inv := fun w ↦ BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_copy _ hs, BesselPotentialSpace.toDistr_copy _ hs.symm]) }
    (fun w ↦ by
      change ‖w.copy s' hs‖ ≤ ‖w‖
      rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_copy _ hs,
        BesselPotentialSpace.norm_toLp_eq])
    (fun w ↦ by
      change ‖w.copy s hs.symm‖ ≤ ‖w‖
      rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_copy _ hs.symm,
        BesselPotentialSpace.norm_toLp_eq])

private theorem toDistr_besselCopyIsometry {s s' : ℝ} (hs : s = s') (w : H^{s}(E, F)) :
    (besselCopyIsometry F hs w).toDistr = w.toDistr :=
  BesselPotentialSpace.toDistr_copy w hs

private def hilbertSobolevComplexMethodIsometry (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ ≃ₗᵢ[ℂ]
      H^{(1 - θ) * s₀ + θ * s₁}(E, F) :=
  if hle : s₀ ≤ s₁ then hilbertSobolevComplexMethodIsometryOfLe F hle hθ
  else
    have hge : s₁ ≤ s₀ := (not_le.1 hle).le
    have h1θ : 1 - θ ∈ Icc 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hs_eq : (1 - (1 - θ)) * s₁ + (1 - θ) * s₀ = (1 - θ) * s₀ + θ * s₁ := by ring
    let eSwapCouple :
        (swapCouple (besselPotentialCouple E F s₀ s₁ 2 2)).ComplexMethodSpace (1 - θ) ≃ₗᵢ[ℂ]
        (besselPotentialCouple E F s₁ s₀ 2 2).ComplexMethodSpace (1 - θ) :=
      ComplexMethodSpace.congrIsometry (1 - θ) (LinearIsometryEquiv.refl ℂ _)
        (LinearIsometryEquiv.refl ℂ _)
        (fun x ↦ by simpa [swapCouple, besselPotentialCouple_embed₀_apply,
          besselPotentialCouple_embed₁_apply] using
          (swapCouple (besselPotentialCouple E F s₀ s₁ 2 2)).embed₀_interFst x)
        (fun y ↦ by
          have h0 : (LinearIsometryEquiv.refl ℂ H^{s₁}(E, F)).symm
              ((besselPotentialCouple E F s₁ s₀ 2 2).interFst y) =
            (besselPotentialCouple E F s₁ s₀ 2 2).interFst y := rfl
          have h1 : (LinearIsometryEquiv.refl ℂ H^{s₀}(E, F)).symm
              ((besselPotentialCouple E F s₁ s₀ 2 2).interSnd y) =
            (besselPotentialCouple E F s₁ s₀ 2 2).interSnd y := rfl
          rw [h0, h1]
          simpa [swapCouple, besselPotentialCouple_embed₀_apply,
            besselPotentialCouple_embed₁_apply] using
            (besselPotentialCouple E F s₁ s₀ 2 2).embed₀_interFst y)
    ((swapComplexMethodIsometry (besselPotentialCouple E F s₀ s₁ 2 2) hθ).trans eSwapCouple).trans
      ((hilbertSobolevComplexMethodIsometryOfLe F hge h1θ).trans (besselCopyIsometry F hs_eq))

private theorem toDistr_hilbertSobolevComplexMethodIsometry (s₀ s₁ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) (u : (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ) :
    (hilbertSobolevComplexMethodIsometry F s₀ s₁ hθ u).toDistr =
      (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed (ComplexMethodSpace.toSum u) := by
  unfold hilbertSobolevComplexMethodIsometry
  split_ifs with hle
  · exact toDistr_hilbertSobolevComplexMethodIsometryOfLe F hle hθ u
  · have hge : s₁ ≤ s₀ := (not_le.1 hle).le
    have h1θ : 1 - θ ∈ Icc 0 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hs_eq : (1 - (1 - θ)) * s₁ + (1 - θ) * s₀ = (1 - θ) * s₀ + θ * s₁ := by ring
    change (besselCopyIsometry F hs_eq
      (hilbertSobolevComplexMethodIsometryOfLe F hge h1θ _)).toDistr = _
    rw [toDistr_besselCopyIsometry F hs_eq,
      toDistr_hilbertSobolevComplexMethodIsometryOfLe F hge h1θ]
    simp only [LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ComplexMethodSpace.toSum_congrIsometry]
    have hsum : ∀ (h) (z : (swapCouple (besselPotentialCouple E F s₀ s₁ 2 2)).SumSpace),
        (besselPotentialCouple E F s₁ s₀ 2 2).sumSpaceEmbed
          ((swapCouple (besselPotentialCouple E F s₀ s₁ 2 2)).sumLift
            ((besselPotentialCouple E F s₁ s₀ 2 2).fstToSum.comp
              (LinearIsometryEquiv.refl ℂ
                H^{s₁}(E, F)).toContinuousLinearEquiv.toContinuousLinearMap)
            ((besselPotentialCouple E F s₁ s₀ 2 2).sndToSum.comp
              (LinearIsometryEquiv.refl ℂ
                H^{s₀}(E, F)).toContinuousLinearEquiv.toContinuousLinearMap) h z) =
          (swapCouple (besselPotentialCouple E F s₀ s₁ 2 2)).sumSpaceEmbed z := by
      intro h z
      obtain ⟨x₁, x₀, rfl⟩ :=
        (swapCouple (besselPotentialCouple E F s₀ s₁ 2 2)).exists_fstToSum_add_sndToSum_eq z
      rw [map_add, CompatibleCouple.sumLift_fstToSum, CompatibleCouple.sumLift_sndToSum,
        map_add, map_add]
      simp only [ContinuousLinearMap.comp_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_refl, id_eq]
      rw [CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum,
        CompatibleCouple.sumSpaceEmbed_fstToSum, CompatibleCouple.sumSpaceEmbed_sndToSum]
      simp [swapCouple]
    rw [hsum, sumSpaceEmbed_toSum_swapComplexMethodIsometry]

/-- **Calderón complex interpolation of Hilbert Sobolev spaces**
`[H^{s₀}(E, F), H^{s₁}(E, F)]_θ ≃L[ℂ] H^{(1 - θ) s₀ + θ s₁}(E, F)` for any complex Hilbert space
`F`, arbitrary smoothness indices `s₀, s₁ : ℝ`, and `θ ∈ (0, 1)`
(`\label{thm:cis-hilbert-sobolev-complex}`). -/
def hilbertSobolevComplexMethodEquiv (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ ≃L[ℂ]
      H^{(1 - θ) * s₀ + θ * s₁}(E, F) :=
  (hilbertSobolevComplexMethodIsometry F s₀ s₁ (Ioo_subset_Icc_self hθ)).toContinuousLinearEquiv

/-- The forward Hilbert Sobolev complex interpolation equivalence preserves underlying tempered
distributions. -/
@[simp, grind =]
theorem toDistr_hilbertSobolevComplexMethodEquiv (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ) :
    (hilbertSobolevComplexMethodEquiv F s₀ s₁ hθ u).toDistr =
      (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
  toDistr_hilbertSobolevComplexMethodIsometry F s₀ s₁ (Ioo_subset_Icc_self hθ) u

/-- The inverse Hilbert Sobolev complex interpolation equivalence preserves underlying tempered
distributions. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSum_hilbertSobolevComplexMethodEquiv_symm (s₀ s₁ : ℝ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (w : H^{(1 - θ) * s₀ + θ * s₁}(E, F)) :
    (besselPotentialCouple E F s₀ s₁ 2 2).sumSpaceEmbed
        (ComplexMethodSpace.toSum ((hilbertSobolevComplexMethodEquiv F s₀ s₁ hθ).symm w)) =
      w.toDistr := by
  have h := congrArg BesselPotentialSpace.toDistr
    ((hilbertSobolevComplexMethodEquiv F s₀ s₁ hθ).apply_symm_apply w)
  rwa [toDistr_hilbertSobolevComplexMethodEquiv] at h

/-- `hilbertSobolevComplexMethodEquiv` is an exact linear isometry between the Calderón complex
interpolation norm and the `H^{s_θ}(E, F)` Hilbert norm. -/
theorem norm_hilbertSobolevComplexMethodEquiv (s₀ s₁ : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    (u : (besselPotentialCouple E F s₀ s₁ 2 2).ComplexMethodSpace θ) :
    ‖hilbertSobolevComplexMethodEquiv F s₀ s₁ hθ u‖ = ‖u‖ :=
  (hilbertSobolevComplexMethodIsometry F s₀ s₁ (Ioo_subset_Icc_self hθ)).norm_map u

end HilbertPlancherel

end HilbertSobolevComplex

/-! ### 2. Complex-by-Real Reiteration for Besov and Bessel-Potential Scales -/

section ComplexByRealReiteration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem mem_Ioo_convex {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hη : η ∈ Ioo 0 1) : (1 - η) * θ₀ + η * θ₁ ∈ Ioo 0 1 :=
  ⟨by nlinarith [hθ₀.1, hθ₁.1, hη.1, hη.2], by nlinarith [hθ₀.2, hθ₁.2, hη.1, hη.2]⟩

/-- **Complex-by-real reiteration for global Besov spaces**
`([B^{s₀}_{p, q₀}, B^{s₁}_{p, q₁}]_{θ₀}, [B^{s₀}_{p, q₀}, B^{s₁}_{p, q₁}]_{θ₁})_{η, q} ≃L[ℂ]
B^{(1 - θ_*)s₀ + θ_* s₁}_{p, q}` with `θ_* = (1 - η)θ₀ + η θ₁`
(`\label{thm:cis-complex-by-real-reiteration}`). -/
def besovComplexByRealReiterateEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁)
    {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    ((besovCouple F φ s₀ s₁ p p q₀ q₁).complexMethodCouple θ₀ θ₁).KMethodSpace η q ≃L[ℂ]
      BesovSpace F φ
        ((1 - ((1 - η) * θ₀ + η * θ₁)) * s₀ + ((1 - η) * θ₀ + η * θ₁) * s₁) p q :=
  ((besovCouple F φ s₀ s₁ p p q₀ q₁).complexMethodReiterateEquiv hθ₀ hθ₁ hθne hη q).trans
    (besovKMethodEquiv F φ hs (mem_Ioo_convex hθ₀ hθ₁ hη) p q₀ q₁ q)

/-- The forward complex-by-real reiteration equivalence for Besov spaces preserves tempered
distributions. -/
@[simp, grind =]
theorem toDistr_besovComplexByRealReiterateEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ}
    (hs : s₀ ≠ s₁) {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (w : ((besovCouple F φ s₀ s₁ p p q₀ q₁).complexMethodCouple θ₀ θ₁).KMethodSpace η q) :
    (besovComplexByRealReiterateEquiv F φ hs hθ₀ hθ₁ hθne hη p q₀ q₁ q w).toDistr =
      (besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed
        (((besovCouple F φ s₀ s₁ p p q₀ q₁).complexMethodCouple θ₀ θ₁).sumSpaceEmbed
          (CompatibleCouple.KMethodSpace.toSumₗ w)) := by
  rw [besovComplexByRealReiterateEquiv, ContinuousLinearEquiv.trans_apply,
    toDistr_besovKMethodEquiv, CompatibleCouple.toSumₗ_complexMethodReiterateEquiv]

/-- The inverse complex-by-real reiteration equivalence for Besov spaces preserves tempered
distributions. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSumₗ_besovComplexByRealReiterateEquiv_symm (φ : ContDiffBump (0 : E))
    {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) (p q₀ q₁ q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ
      ((1 - ((1 - η) * θ₀ + η * θ₁)) * s₀ + ((1 - η) * θ₀ + η * θ₁) * s₁) p q) :
    (besovCouple F φ s₀ s₁ p p q₀ q₁).sumSpaceEmbed
      (((besovCouple F φ s₀ s₁ p p q₀ q₁).complexMethodCouple θ₀ θ₁).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ
          ((besovComplexByRealReiterateEquiv F φ hs hθ₀ hθ₁ hθne hη p q₀ q₁ q).symm u))) =
      u.toDistr := by
  have h := congrArg BesovSpace.toDistr
    ((besovComplexByRealReiterateEquiv F φ hs hθ₀ hθ₁ hθne hη p q₀ q₁ q).apply_symm_apply u)
  rwa [toDistr_besovComplexByRealReiterateEquiv] at h

/-- **Complex-by-real reiteration for Bessel-potential Sobolev couples**
`([H^{s₀, p}, H^{s₁, p}]_{θ₀}, [H^{s₀, p}, H^{s₁, p}]_{θ₁})_{η, q} ≃L[ℂ]
B^{(1 - θ_*)s₀ + θ_* s₁}_{p, q}` with `θ_* = (1 - η)θ₀ + η θ₁`
(`\label{thm:cis-complex-by-real-reiteration}`). -/
def besselPotentialComplexByRealReiterateEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ}
    (hs : s₀ ≠ s₁) {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    ((besselPotentialCouple E F s₀ s₁ p p).complexMethodCouple θ₀ θ₁).KMethodSpace η q ≃L[ℂ]
      BesovSpace F φ
        ((1 - ((1 - η) * θ₀ + η * θ₁)) * s₀ + ((1 - η) * θ₀ + η * θ₁) * s₁) p q :=
  ((besselPotentialCouple E F s₀ s₁ p p).complexMethodReiterateEquiv hθ₀ hθ₁ hθne hη q).trans
    (besselPotentialKMethodEquiv F φ hs (mem_Ioo_convex hθ₀ hθ₁ hη) p q)

/-- The forward complex-by-real reiteration equivalence for Bessel-potential couples preserves
tempered distributions. -/
@[simp, grind =]
theorem toDistr_besselPotentialComplexByRealReiterateEquiv (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ}
    (hs : s₀ ≠ s₁) {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w : ((besselPotentialCouple E F s₀ s₁ p p).complexMethodCouple θ₀ θ₁).KMethodSpace η q) :
    (besselPotentialComplexByRealReiterateEquiv F φ hs hθ₀ hθ₁ hθne hη p q w).toDistr =
      (besselPotentialCouple E F s₀ s₁ p p).sumSpaceEmbed
        (((besselPotentialCouple E F s₀ s₁ p p).complexMethodCouple θ₀ θ₁).sumSpaceEmbed
          (CompatibleCouple.KMethodSpace.toSumₗ w)) := by
  rw [besselPotentialComplexByRealReiterateEquiv, ContinuousLinearEquiv.trans_apply,
    toDistr_besselPotentialKMethodEquiv, CompatibleCouple.toSumₗ_complexMethodReiterateEquiv]

/-- The inverse complex-by-real reiteration equivalence for Bessel-potential couples preserves
tempered distributions. -/
@[simp, grind =]
theorem sumSpaceEmbed_toSumₗ_besselPotentialComplexByRealReiterateEquiv_symm
    (φ : ContDiffBump (0 : E)) {s₀ s₁ : ℝ} (hs : s₀ ≠ s₁) {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 1)
    (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (u : BesovSpace F φ
      ((1 - ((1 - η) * θ₀ + η * θ₁)) * s₀ + ((1 - η) * θ₀ + η * θ₁) * s₁) p q) :
    (besselPotentialCouple E F s₀ s₁ p p).sumSpaceEmbed
      (((besselPotentialCouple E F s₀ s₁ p p).complexMethodCouple θ₀ θ₁).sumSpaceEmbed
        (CompatibleCouple.KMethodSpace.toSumₗ
          ((besselPotentialComplexByRealReiterateEquiv F φ hs hθ₀ hθ₁ hθne hη p q).symm u))) =
      u.toDistr := by
  have h := congrArg BesovSpace.toDistr
    ((besselPotentialComplexByRealReiterateEquiv F φ hs hθ₀ hθ₁ hθne hη p q).apply_symm_apply u)
  rwa [toDistr_besselPotentialComplexByRealReiterateEquiv] at h

end ComplexByRealReiteration

end HarmonicAnalysis
