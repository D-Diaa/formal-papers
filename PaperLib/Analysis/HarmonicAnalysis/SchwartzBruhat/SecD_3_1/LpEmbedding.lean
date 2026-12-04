/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Bases
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.LpStripBounds
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.Space
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_1.StripCauchy

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Vertical-line `L^p` embeddings and topological equivalence on `SchwartzBergmanSpace`

This module constructs the weighted vertical-line `L^p` maps (`1 ≤ p < ∞`), product embeddings
`A_{a_•} : SchwartzBergmanSpace I →L[ℂ] (ℕ × ℕ → L^p(ℝ, ℂ))`, and vertical-slice Schwartz
embeddings on `SchwartzBergmanSpace I`, and proves that all resulting seminorm families induce
the same canonical locally convex topology on any open interval `I ⊆ ℝ`.

## Main declarations

* `Complex.SchwartzBergmanSpace.memLp_verticalPow_mul`,
  `Complex.SchwartzBergmanSpace.verticalLineLp`,
  `Complex.SchwartzBergmanSpace.verticalLineLpCLM`: weighted vertical-line restriction
  `ϕ ↦ (y ↦ (σ + i y)^N * ϕ (σ + i y))` as a continuous `ℂ`-linear map into `Lp ℂ p volume`.
* `Complex.SchwartzBergmanSpace.lpEmbed`, `Complex.SchwartzBergmanSpace.lpSeminorm`,
  `Complex.SchwartzBergmanSpace.allLinesLpSeminorm`,
  `Complex.SchwartzBergmanSpace.seqVerticalSliceCLM`,
  `Complex.SchwartzBergmanSpace.allLinesVerticalSliceCLM`,
  `Complex.SchwartzBergmanSpace.seqSchwartzSeminorm`,
  `Complex.SchwartzBergmanSpace.allLinesSchwartzSeminorm`: product `L^p` and Schwartz vertical-line
  embeddings and their induced seminorm families.
* `Complex.SchwartzBergmanSpace.norm_pow_mul_le_cauchy_verticalLines`,
  `Complex.SchwartzBergmanSpace.exists_stripSupSeminorm_le_verticalLineLp`,
  `Complex.SchwartzBergmanSpace.exists_stripSupSeminorm_le_lpSeminorm`,
  `Complex.SchwartzBergmanSpace.exists_lpSeminorm_le_stripSupSeminorm`: Cauchy integral domination
  of interior strip sup-seminorms by boundary vertical-line `L^p` norms and vice versa.
* `Complex.SchwartzBergmanSpace.withSeminorms_lpSeminorm`,
  `Complex.SchwartzBergmanSpace.withSeminorms_allLinesLpSeminorm`,
  `Complex.SchwartzBergmanSpace.withSeminorms_seqSchwartzSeminorm`,
  `Complex.SchwartzBergmanSpace.withSeminorms_allLinesSchwartzSeminorm`,
  `Complex.SchwartzBergmanSpace.lpSeminorm_topology_eq`: equivalence of all `L^p` (`1 ≤ p < ∞`) and
  Schwartz vertical-line seminorm families with `stripSupSeminorm I`, independent of the choice of
  bracketing sequence `a` and exponent `p`.
* `Complex.SchwartzBergmanSpace.isInducing_lpEmbed`,
  `Complex.SchwartzBergmanSpace.lpEmbed_injective`,
  `Complex.SchwartzBergmanSpace.isEmbedding_lpEmbed`,
  `Complex.SchwartzBergmanSpace.isUniformInducing_lpEmbed`,
  `Complex.SchwartzBergmanSpace.isUniformEmbedding_lpEmbed`,
  `Complex.SchwartzBergmanSpace.isUniformEmbedding_seqVerticalSliceCLM`,
  `Complex.SchwartzBergmanSpace.isUniformEmbedding_allLinesVerticalSliceCLM`: topological and
  uniform embedding theorems for the `L^p` and Schwartz vertical-line maps.
* `Complex.SchwartzBergmanSpace.tendsto_iff_lpEmbed`,
  `Complex.SchwartzBergmanSpace.tendsto_iff_allLinesLp`,
  `Complex.SchwartzBergmanSpace.tendsto_iff_verticalSlice_schwartz`,
  `Complex.SchwartzBergmanSpace.secondCountableTopology`,
  `Complex.SchwartzBergmanSpace.separableSpace`: convergence characterizations, second-countability,
  and separability of `SchwartzBergmanSpace I` on every open interval `I ⊆ ℝ`.

All declarations in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real SchwartzMap

namespace Complex

namespace SchwartzBergmanSpace

/-! ### Bracketing sequence accessors -/

/-- Every term of a bracketing sequence `a` for `S` lies in `S`. -/
theorem isBracketingSeq_mem {S : Set ℝ} {a : ℕ → ℝ} (ha : IsBracketingSeq S a) (m : ℕ) :
    a m ∈ S :=
  ha.mem m

/-- Every compact subinterval `[c, d] ⊆ S` is strictly bracketed by `(a m₁, a m₂)` for any
bracketing sequence `a` for `S`. -/
theorem isBracketingSeq_bracket {S : Set ℝ} {a : ℕ → ℝ} (ha : IsBracketingSeq S a)
    {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ S) :
    ∃ m₁ m₂, a m₁ < c ∧ d < a m₂ :=
  ha.bracket hcd hsub

/-! ### Weighted vertical-line `L^p` maps -/

private theorem continuous_verticalPow_mul {S : Set ℝ} {σ : ℝ} (hσ : σ ∈ S) (N : ℕ)
    (ϕ : SchwartzBergmanSpace S) :
    Continuous
      (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
  have hline : Continuous (fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  have hmem : ∀ y : ℝ, (σ : ℂ) + (y : ℂ) * Complex.I ∈ verticalStripSet S := fun y ↦ by simp [hσ]
  have hϕ : Continuous (fun y : ℝ ↦ ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)) :=
    ϕ.differentiableOn.continuousOn.comp_continuous hline hmem
  exact (hline.pow N).mul hϕ

private theorem verticalLine_mem_point {S : Set ℝ} {σ : ℝ} (hσ : σ ∈ S) (y : ℝ) :
    (σ : ℂ) + (y : ℂ) * Complex.I ∈
      verticalStripSet (Icc (CompactSubinterval.point hσ).lower
        (CompactSubinterval.point hσ).upper) := by
  simp

/-- Along any vertical line `Re(s) = σ` with `σ ∈ S`, the weighted slice
`y ↦ (σ + i y)^N * ϕ (σ + i y)` belongs to `L^p(ℝ, ℂ)` for every `1 ≤ p < ∞`. -/
theorem memLp_verticalPow_mul {S : Set ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    MemLp
      (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
      p volume := by
  let J : CompactSubinterval S := CompactSubinterval.point hσ
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
      volume :=
    (continuous_verticalPow_mul hσ N ϕ).aestronglyMeasurable
  have h1 : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        stripSupSeminorm S (J, N) ϕ := fun y ↦
    norm_pow_mul_le_stripSupSeminorm ϕ J N (verticalLine_mem_point hσ y)
  have h2 : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ (N + 2) * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        stripSupSeminorm S (J, N + 2) ϕ := fun y ↦
    norm_pow_mul_le_stripSupSeminorm ϕ J (N + 2) (verticalLine_mem_point hσ y)
  exact (memLp_pow_mul_vertical_of_bounds hp1 hp_top hmeas (apply_nonneg _ ϕ) (apply_nonneg _ ϕ)
    h1 h2).1

/-- The weighted vertical-line restriction `y ↦ (σ + i y)^N * ϕ (σ + i y)` as an element of
`Lp ℂ p (volume : Measure ℝ)` for `1 ≤ p < ∞` and `σ ∈ S`. -/
def verticalLineLp {S : Set ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    Lp ℂ p (volume : Measure ℝ) :=
  (memLp_verticalPow_mul Fact.out hp_top hσ N ϕ).toLp _

/-- Almost-everywhere evaluation of `verticalLineLp`. -/
theorem coeFn_verticalLineLp {S : Set ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    verticalLineLp p hp_top hσ N ϕ =ᵐ[volume]
      fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I) :=
  MemLp.coeFn_toLp (memLp_verticalPow_mul Fact.out hp_top hσ N ϕ)

/-- The `Lp` norm of `verticalLineLp` equals the real `eLpNorm` of the weighted vertical slice. -/
theorem norm_verticalLineLp_eq_eLpNorm {S : Set ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    ‖verticalLineLp p hp_top hσ N ϕ‖ =
      (eLpNorm
        (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
        p volume).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_verticalLineLp p hp_top hσ N ϕ)]

/-- Quantitative domination of the vertical-line `L^p` norm by strip-supremum seminorms at degrees
`N` and `N + 2` along `Re(s) = σ`. -/
theorem norm_verticalLineLp_le_stripSupSeminorm {S : Set ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    ‖verticalLineLp p hp_top hσ N ϕ‖ ≤
      (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal *
        (stripSupSeminorm S (CompactSubinterval.point hσ, N) ϕ +
          stripSupSeminorm S (CompactSubinterval.point hσ, N + 2) ϕ) := by
  let J : CompactSubinterval S := CompactSubinterval.point hσ
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ ((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I))
      volume :=
    (continuous_verticalPow_mul hσ N ϕ).aestronglyMeasurable
  have h1 : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        stripSupSeminorm S (J, N) ϕ := fun y ↦
    norm_pow_mul_le_stripSupSeminorm ϕ J N (verticalLine_mem_point hσ y)
  have h2 : ∀ y : ℝ,
      ‖((σ : ℂ) + (y : ℂ) * Complex.I) ^ (N + 2) * ϕ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        stripSupSeminorm S (J, N + 2) ϕ := fun y ↦
    norm_pow_mul_le_stripSupSeminorm ϕ J (N + 2) (verticalLine_mem_point hσ y)
  have hbound := (memLp_pow_mul_vertical_of_bounds Fact.out hp_top hmeas
    (apply_nonneg _ ϕ) (apply_nonneg _ ϕ) h1 h2).2
  have hbase := memLp_inv_one_add_sq (p := p) Fact.out hp_top
  rw [norm_verticalLineLp_eq_eLpNorm]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbase.eLpNorm_ne_top) hbound
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (add_nonneg (apply_nonneg _ ϕ) (apply_nonneg _ ϕ)), mul_comm] at htoReal
  exact htoReal

private theorem norm_verticalLineLp_le_two_mul_sup {S : Set ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    ‖verticalLineLp p hp_top hσ N ϕ‖ ≤
      (2 * (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal) *
        (stripSupSeminorm S (CompactSubinterval.point hσ, N) ϕ ⊔
          stripSupSeminorm S (CompactSubinterval.point hσ, N + 2) ϕ) := by
  let J : CompactSubinterval S := CompactSubinterval.point hσ
  have hle := norm_verticalLineLp_le_stripSupSeminorm p hp_top hσ N ϕ
  have hmax1 : stripSupSeminorm S (J, N) ϕ ≤
      stripSupSeminorm S (J, N) ϕ ⊔ stripSupSeminorm S (J, N + 2) ϕ := le_sup_left
  have hmax2 : stripSupSeminorm S (J, N + 2) ϕ ≤
      stripSupSeminorm S (J, N) ϕ ⊔ stripSupSeminorm S (J, N + 2) ϕ := le_sup_right
  have hB : 0 ≤ (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal := ENNReal.toReal_nonneg
  calc ‖verticalLineLp p hp_top hσ N ϕ‖
      ≤ (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal *
          (stripSupSeminorm S (J, N) ϕ + stripSupSeminorm S (J, N + 2) ϕ) := hle
    _ ≤ (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal *
          (2 * (stripSupSeminorm S (J, N) ϕ ⊔ stripSupSeminorm S (J, N + 2) ϕ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
    _ = (2 * (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal) *
          (stripSupSeminorm S (J, N) ϕ ⊔ stripSupSeminorm S (J, N + 2) ϕ) := by ring

/-- Weighted vertical-line restriction `ϕ ↦ (y ↦ (σ + i y)^N * ϕ (σ + i y))` as a continuous
`ℂ`-linear map from `SchwartzBergmanSpace S` into `Lp ℂ p (volume : Measure ℝ)`. -/
def verticalLineLpCLM (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) :
    SchwartzBergmanSpace S →L[ℂ] Lp ℂ p (volume : Measure ℝ) :=
  let L : SchwartzBergmanSpace S →ₗ[ℂ] Lp ℂ p (volume : Measure ℝ) :=
    { toFun := verticalLineLp p hp_top hσ N
      map_add' := fun ϕ ψ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [coeFn_verticalLineLp p hp_top hσ N (ϕ + ψ),
          coeFn_verticalLineLp p hp_top hσ N ϕ,
          coeFn_verticalLineLp p hp_top hσ N ψ,
          Lp.coeFn_add (verticalLineLp p hp_top hσ N ϕ) (verticalLineLp p hp_top hσ N ψ)]
          with y hadd hϕ hψ hlp
        rw [hadd, hlp, Pi.add_apply, hϕ, hψ, add_apply, mul_add]
      map_smul' := fun c ϕ ↦ by
        apply Lp.ext_iff.mpr
        filter_upwards [coeFn_verticalLineLp p hp_top hσ N (c • ϕ),
          coeFn_verticalLineLp p hp_top hσ N ϕ,
          Lp.coeFn_smul c (verticalLineLp p hp_top hσ N ϕ)]
          with y hsmul hϕ hlp
        rw [hsmul, RingHom.id_apply, hlp, Pi.smul_apply, hϕ, smul_apply, smul_eq_mul]
        ring }
  { toLinearMap := L
    cont := by
      classical
      let J : CompactSubinterval S := CompactSubinterval.point hσ
      let B : ℝ := (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal
      let C : ℝ≥0 := ⟨2 * B, mul_nonneg zero_le_two ENNReal.toReal_nonneg⟩
      refine WithSeminorms.continuous_normedSpace_rng (Lp ℂ p (volume : Measure ℝ))
        (withSeminorms_stripSupSeminorm S) L ⟨{(J, N), (J, N + 2)}, C, fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, _root_.smul_apply, NNReal.smul_def,
        smul_eq_mul, Finset.sup_insert, Finset.sup_singleton, Seminorm.sup_apply]
      exact norm_verticalLineLp_le_two_mul_sup p hp_top hσ N ϕ }

@[simp]
theorem verticalLineLpCLM_apply (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    verticalLineLpCLM S p hp_top hσ N ϕ = verticalLineLp p hp_top hσ N ϕ := rfl

/-! ### Product `L^p` and Schwartz vertical-line embeddings and seminorm families -/

/-- The product `L^p` embedding `A_{a_•} : SchwartzBergmanSpace S →L[ℂ] (ℕ × ℕ → L^p(ℝ, ℂ))`
sending `ϕ` to the family of weighted vertical-line slices along `a : ℕ → ℝ`. -/
def lpEmbed (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) :
    SchwartzBergmanSpace S →L[ℂ] (ℕ × ℕ → Lp ℂ p (volume : Measure ℝ)) :=
  ContinuousLinearMap.pi fun i ↦ verticalLineLpCLM S p hp_top (ha i.1) i.2

@[simp]
theorem lpEmbed_apply (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) (ϕ : SchwartzBergmanSpace S) (i : ℕ × ℕ) :
    lpEmbed S p hp_top ha ϕ i = verticalLineLpCLM S p hp_top (ha i.1) i.2 ϕ := rfl

/-- The countable `L^p` seminorm family along a sequence `a : ℕ → ℝ` in `S`. -/
def lpSeminorm (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (ℕ × ℕ) :=
  fun i ↦
    (normSeminorm ℂ (Lp ℂ p (volume : Measure ℝ))).comp
      (verticalLineLpCLM S p hp_top (ha i.1) i.2).toLinearMap

@[simp]
theorem lpSeminorm_apply (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) (i : ℕ × ℕ) (ϕ : SchwartzBergmanSpace S) :
    lpSeminorm S p hp_top ha i ϕ = ‖verticalLineLpCLM S p hp_top (ha i.1) i.2 ϕ‖ := rfl

/-- Evaluation of `lpSeminorm` as the real `eLpNorm` of the weighted vertical slice. -/
theorem lpSeminorm_apply_eq_eLpNorm (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) (m N : ℕ) (ϕ : SchwartzBergmanSpace S) :
    lpSeminorm S p hp_top ha (m, N) ϕ =
      (eLpNorm
        (fun y : ℝ ↦
          ((a m : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((a m : ℂ) + (y : ℂ) * Complex.I))
        p volume).toReal :=
  norm_verticalLineLp_eq_eLpNorm p hp_top (ha m) N ϕ

/-- The `L^p` seminorm family indexed by all vertical lines `σ ∈ S` and weights `N : ℕ`. -/
def allLinesLpSeminorm (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (S × ℕ) :=
  fun i ↦
    (normSeminorm ℂ (Lp ℂ p (volume : Measure ℝ))).comp
      (verticalLineLpCLM S p hp_top i.1.2 i.2).toLinearMap

@[simp]
theorem allLinesLpSeminorm_apply (S : Set ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (i : S × ℕ) (ϕ : SchwartzBergmanSpace S) :
    allLinesLpSeminorm S p hp_top i ϕ = ‖verticalLineLpCLM S p hp_top i.1.2 i.2 ϕ‖ := rfl

/-- Product vertical-slice Schwartz map along a sequence `a : ℕ → ℝ` in open `S`. -/
def seqVerticalSliceCLM {S : Set ℝ} (hS : IsOpen S) {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) :
    SchwartzBergmanSpace S →L[ℂ] (ℕ → 𝓢(ℝ, ℂ)) :=
  ContinuousLinearMap.pi fun m ↦ verticalSliceCLM hS (ha m)

@[simp]
theorem seqVerticalSliceCLM_apply {S : Set ℝ} (hS : IsOpen S) {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S)
    (ϕ : SchwartzBergmanSpace S) (m : ℕ) :
    seqVerticalSliceCLM hS ha ϕ m = verticalSliceCLM hS (ha m) ϕ := rfl

/-- Product vertical-slice Schwartz map over all vertical lines `σ ∈ S` for open `S`. -/
def allLinesVerticalSliceCLM {S : Set ℝ} (hS : IsOpen S) :
    SchwartzBergmanSpace S →L[ℂ] (S → 𝓢(ℝ, ℂ)) :=
  ContinuousLinearMap.pi fun σ ↦ verticalSliceCLM hS σ.2

@[simp]
theorem allLinesVerticalSliceCLM_apply {S : Set ℝ} (hS : IsOpen S)
    (ϕ : SchwartzBergmanSpace S) (σ : S) :
    allLinesVerticalSliceCLM hS ϕ σ = verticalSliceCLM hS σ.2 ϕ := rfl

/-- The countable Schwartz seminorm family along a sequence `a : ℕ → ℝ` in open `S`. -/
def seqSchwartzSeminorm {S : Set ℝ} (hS : IsOpen S) {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (ℕ × ℕ × ℕ) :=
  fun i ↦
    (SchwartzMap.seminorm ℂ i.2.1 i.2.2).comp (verticalSliceCLM hS (ha i.1)).toLinearMap

@[simp]
theorem seqSchwartzSeminorm_apply {S : Set ℝ} (hS : IsOpen S) {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S)
    (i : ℕ × ℕ × ℕ) (ϕ : SchwartzBergmanSpace S) :
    seqSchwartzSeminorm hS ha i ϕ =
      SchwartzMap.seminorm ℂ i.2.1 i.2.2 (verticalSliceCLM hS (ha i.1) ϕ) := rfl

/-- The Schwartz seminorm family indexed by all vertical lines `σ ∈ S` and orders `(k, n)`. -/
def allLinesSchwartzSeminorm {S : Set ℝ} (hS : IsOpen S) :
    SeminormFamily ℂ (SchwartzBergmanSpace S) (S × ℕ × ℕ) :=
  fun i ↦
    (SchwartzMap.seminorm ℂ i.2.1 i.2.2).comp (verticalSliceCLM hS i.1.2).toLinearMap

@[simp]
theorem allLinesSchwartzSeminorm_apply {S : Set ℝ} (hS : IsOpen S)
    (i : S × ℕ × ℕ) (ϕ : SchwartzBergmanSpace S) :
    allLinesSchwartzSeminorm hS i ϕ =
      SchwartzMap.seminorm ℂ i.2.1 i.2.2 (verticalSliceCLM hS i.1.2 ϕ) := rfl

/-! ### Vertical-strip Cauchy integral domination and seminorm comparison -/

/-- Pointwise Cauchy domination on an open interval `I`: for `c < z.re < d` with `c, d ∈ I`,
`‖z^N * ϕ z‖` is bounded by `(2π)⁻¹` times the sum of the boundary vertical-line Cauchy
integrals of `‖(σ + i y - z)⁻¹ * ((σ + i y)^N * ϕ (σ + i y))‖` at `σ = d` and `σ = c`. -/
theorem norm_pow_mul_le_cauchy_verticalLines {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {c d : ℝ} (hc : c ∈ I) (hd : d ∈ I) {z : ℂ} (hcz : c < z.re) (hzd : z.re < d)
    (N : ℕ) (ϕ : SchwartzBergmanSpace I) :
    ‖z ^ N * ϕ z‖ ≤ (2 * Real.pi)⁻¹ *
      ((∫ y : ℝ,
        ‖((d : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
          (((d : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((d : ℂ) + (y : ℂ) * Complex.I))‖) +
       (∫ y : ℝ,
        ‖((c : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
          (((c : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((c : ℂ) + (y : ℂ) * Complex.I))‖)) := by
  obtain ⟨α, β, hαc, hdβ, hIoo⟩ := exists_Ioo_subset_of_isOpen_ordConnected hI hord hc hd
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ s ^ N * ϕ s) (verticalStripSet (Ioo α β)) :=
    (differentiableOn_pow N).mul (ϕ.differentiableOn.mono (verticalStripSet_mono hIoo))
  have hcd : c ≤ d := (hcz.trans hzd).le
  have hIcc : Icc c d ⊆ I := hord.out hc hd
  have hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M :=
    ϕ.decay hcd hIcc N
  have hint_c : Integrable
      (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
        (((c : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((c : ℂ) + (y : ℂ) * Complex.I))) volume :=
    integrable_inv_vertical_sub_mul_of_memLp (p := 1) le_rfl ENNReal.one_ne_top hcz.ne
      (memLp_verticalPow_mul le_rfl ENNReal.one_ne_top hc N ϕ)
  have hint_d : Integrable
      (fun y : ℝ ↦ ((d : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
        (((d : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((d : ℂ) + (y : ℂ) * Complex.I))) volume :=
    integrable_inv_vertical_sub_mul_of_memLp (p := 1) le_rfl ENNReal.one_ne_top hzd.ne'
      (memLp_verticalPow_mul le_rfl ENNReal.one_ne_top hd N ϕ)
  exact norm_le_verticalStrip_cauchy_integral_norm hαc hcz hzd hdβ hdiff hbound hint_c hint_d

/-- For any compact subinterval `J ⊆ I` strictly bracketed by `c < J.lower` and `J.upper < d`
with `c, d ∈ I`, the strip-supremum seminorm `stripSupSeminorm I (J, N)` is bounded uniformly by a
constant times the maximum of the two boundary vertical-line `L^p` norms (`1 ≤ p < ∞`). -/
theorem exists_stripSupSeminorm_le_verticalLineLp {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (J : CompactSubinterval I) {c d : ℝ} (hc : c ∈ I) (hd : d ∈ I)
    (hcJ : c < J.lower) (hJd : J.upper < d) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ ϕ : SchwartzBergmanSpace I,
      stripSupSeminorm I (J, N) ϕ ≤
        C * max ‖verticalLineLpCLM I p hp_top hc N ϕ‖ ‖verticalLineLpCLM I p hp_top hd N ϕ‖ := by
  set δ : ℝ := min (J.lower - c) (d - J.upper)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hcJ) (sub_pos.mpr hJd)
  obtain ⟨K, hK0, hK⟩ :=
    exists_norm_integral_inv_vertical_sub_mul_le (p := p) Fact.out hp_top hδ_pos
  obtain ⟨α, β, hαc, hdβ, hIoo⟩ := exists_Ioo_subset_of_isOpen_ordConnected hI hord hc hd
  have hcd : c ≤ d := (hcJ.trans_le J.le).le.trans hJd.le
  have hIcc : Icc c d ⊆ I := hord.out hc hd
  let C : ℝ≥0 := ⟨Real.pi⁻¹ * K, mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hK0⟩
  refine ⟨C, fun ϕ ↦ ?_⟩
  refine stripSupSeminorm_le ϕ J N fun z hz ↦ ?_
  have hcz : c < z.re := hcJ.trans_le hz.1
  have hzd : z.re < d := hz.2.trans_lt hJd
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ s ^ N * ϕ s) (verticalStripSet (Ioo α β)) :=
    (differentiableOn_pow N).mul (ϕ.differentiableOn.mono (verticalStripSet_mono hIoo))
  have hbound : ∃ M : ℝ, ∀ s ∈ verticalStripSet (Icc c d), ‖s ^ N * ϕ s‖ ≤ M :=
    ϕ.decay hcd hIcc N
  have hmem_c := memLp_verticalPow_mul (p := p) Fact.out hp_top hc N ϕ
  have hmem_d := memLp_verticalPow_mul (p := p) Fact.out hp_top hd N ϕ
  have hint_c : Integrable
      (fun y : ℝ ↦ ((c : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
        (((c : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((c : ℂ) + (y : ℂ) * Complex.I))) volume :=
    integrable_inv_vertical_sub_mul_of_memLp (p := p) Fact.out hp_top hcz.ne hmem_c
  have hint_d : Integrable
      (fun y : ℝ ↦ ((d : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
        (((d : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((d : ℂ) + (y : ℂ) * Complex.I))) volume :=
    integrable_inv_vertical_sub_mul_of_memLp (p := p) Fact.out hp_top hzd.ne' hmem_d
  have hcauchy := norm_le_verticalStrip_cauchy hαc hcz hzd hdβ hdiff hbound hint_c hint_d
  have hδc : δ ≤ |c - z.re| := by
    rw [abs_of_neg (sub_neg.mpr hcz)]
    exact (min_le_left _ _).trans (by linarith [hz.1])
  have hδd : δ ≤ |d - z.re| := by
    rw [abs_of_pos (sub_pos.mpr hzd)]
    exact (min_le_right _ _).trans (by linarith [hz.2])
  have hIc := hK c z hδc hmem_c
  have hId := hK d z hδd hmem_d
  rw [← norm_verticalLineLp_eq_eLpNorm p hp_top hc N ϕ] at hIc
  rw [← norm_verticalLineLp_eq_eLpNorm p hp_top hd N ϕ] at hId
  set M := max ‖verticalLineLpCLM I p hp_top hc N ϕ‖ ‖verticalLineLpCLM I p hp_top hd N ϕ‖
  have hle_c : ‖verticalLineLp p hp_top hc N ϕ‖ ≤ M := le_max_left _ _
  have hle_d : ‖verticalLineLp p hp_top hd N ϕ‖ ≤ M := le_max_right _ _
  have hsum :
      ‖∫ y : ℝ, ((d : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
          (((d : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((d : ℂ) + (y : ℂ) * Complex.I))‖ +
      ‖∫ y : ℝ, ((c : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
          (((c : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((c : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        2 * K * M := by
    have h1 := hId.trans (mul_le_mul_of_nonneg_left hle_d hK0)
    have h2 := hIc.trans (mul_le_mul_of_nonneg_left hle_c hK0)
    linarith
  have hCcoe : (C : ℝ) = Real.pi⁻¹ * K := rfl
  calc ‖z ^ N * ϕ z‖
      ≤ (2 * Real.pi)⁻¹ *
          (‖∫ y : ℝ, ((d : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
              (((d : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((d : ℂ) + (y : ℂ) * Complex.I))‖ +
           ‖∫ y : ℝ, ((c : ℂ) + (y : ℂ) * Complex.I - z)⁻¹ *
              (((c : ℂ) + (y : ℂ) * Complex.I) ^ N * ϕ ((c : ℂ) + (y : ℂ) * Complex.I))‖) :=
        hcauchy
    _ ≤ (2 * Real.pi)⁻¹ * (2 * K * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (C : ℝ) * M := by
        rw [hCcoe]
        field_simp [Real.pi_ne_zero]

/-- On an open interval `I`, every strip-supremum seminorm is dominated by a finite supremum of
`lpSeminorm` along any bracketing sequence `a`. -/
theorem exists_stripSupSeminorm_le_lpSeminorm {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {a : ℕ → ℝ} (ha : IsBracketingSeq I a)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (J : CompactSubinterval I) (N : ℕ) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ≥0),
      stripSupSeminorm I (J, N) ≤ C • s.sup (lpSeminorm I p hp_top (isBracketingSeq_mem ha)) := by
  classical
  obtain ⟨m₁, m₂, hm₁, hm₂⟩ := isBracketingSeq_bracket ha J.le J.subset
  obtain ⟨C, hC⟩ := exists_stripSupSeminorm_le_verticalLineLp hI hord (p := p) hp_top
    J (isBracketingSeq_mem ha m₁) (isBracketingSeq_mem ha m₂) hm₁ hm₂ N
  refine ⟨{(m₁, N), (m₂, N)}, C, fun ϕ ↦ ?_⟩
  simpa only [_root_.smul_apply, NNReal.smul_def, smul_eq_mul, Finset.sup_insert,
    Finset.sup_singleton, Seminorm.sup_apply, lpSeminorm_apply] using hC ϕ

/-- On any subset `S ⊆ ℝ`, every `lpSeminorm` is dominated by a finite supremum of
`stripSupSeminorm S`. -/
theorem exists_lpSeminorm_le_stripSupSeminorm (S : Set ℝ) {a : ℕ → ℝ} (ha : ∀ m, a m ∈ S)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (m N : ℕ) :
    ∃ (s : Finset (CompactSubinterval S × ℕ)) (C : ℝ≥0),
      lpSeminorm S p hp_top ha (m, N) ≤ C • s.sup (stripSupSeminorm S) := by
  classical
  let J : CompactSubinterval S := CompactSubinterval.point (ha m)
  let B : ℝ := (eLpNorm (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) p volume).toReal
  let C : ℝ≥0 := ⟨2 * B, mul_nonneg zero_le_two ENNReal.toReal_nonneg⟩
  refine ⟨{(J, N), (J, N + 2)}, C, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
  simp only [lpSeminorm_apply, verticalLineLpCLM_apply, _root_.smul_apply, NNReal.smul_def,
    smul_eq_mul, Finset.sup_insert, Finset.sup_singleton, Seminorm.sup_apply]
  dsimp only [C, B, J]
  exact norm_verticalLineLp_le_two_mul_sup p hp_top (ha m) N ϕ

/-! ### Equivalence of seminorm families and independence of `(a, p)` -/

/-- For an open interval `I`, any bracketing sequence `a`, and any `1 ≤ p < ∞`, the countable
`L^p` seminorm family `lpSeminorm I p hp_top (isBracketingSeq_mem ha)` generates the canonical
topology on `SchwartzBergmanSpace I`. -/
theorem withSeminorms_lpSeminorm {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    WithSeminorms (lpSeminorm I p hp_top (isBracketingSeq_mem ha)) := by
  refine (withSeminorms_stripSupSeminorm I).congr ?_ ?_
  · rintro ⟨m, N⟩
    exact exists_lpSeminorm_le_stripSupSeminorm I (isBracketingSeq_mem ha) hp_top m N
  · rintro ⟨J, N⟩
    exact exists_stripSupSeminorm_le_lpSeminorm hI hord ha hp_top J N

/-- For an open interval `I` and any `1 ≤ p < ∞`, the all-lines `L^p` seminorm family
`allLinesLpSeminorm I p hp_top` generates the canonical topology on `SchwartzBergmanSpace I`. -/
theorem withSeminorms_allLinesLpSeminorm {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    WithSeminorms (allLinesLpSeminorm I p hp_top) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · refine (withSeminorms_stripSupSeminorm (∅ : Set ℝ)).congr ?_ ?_
    · rintro ⟨⟨σ, hσ⟩, _⟩
      exact hσ.elim
    · rintro ⟨J, _⟩
      exact (J.subset (left_mem_Icc.mpr J.le)).elim
  · obtain ⟨a, ha⟩ := exists_bracketingSeq hI hne
    refine (withSeminorms_stripSupSeminorm I).congr ?_ ?_
    · rintro ⟨⟨σ, hσ⟩, N⟩
      obtain ⟨s, C, hC⟩ :=
        exists_lpSeminorm_le_stripSupSeminorm I (a := fun _ ↦ σ) (fun _ ↦ hσ) hp_top 0 N
      exact ⟨s, C, fun ϕ ↦ hC ϕ⟩
    · rintro ⟨J, N⟩
      obtain ⟨m₁, m₂, hm₁, hm₂⟩ := isBracketingSeq_bracket ha J.le J.subset
      obtain ⟨C, hC⟩ := exists_stripSupSeminorm_le_verticalLineLp hI hord (p := p) hp_top
        J (isBracketingSeq_mem ha m₁) (isBracketingSeq_mem ha m₂) hm₁ hm₂ N
      classical
      refine ⟨{(⟨a m₁, isBracketingSeq_mem ha m₁⟩, N),
        (⟨a m₂, isBracketingSeq_mem ha m₂⟩, N)}, C, fun ϕ ↦ ?_⟩
      simpa only [Seminorm.comp_apply, LinearMap.id_coe, id_eq, _root_.smul_apply, NNReal.smul_def,
        smul_eq_mul, Finset.sup_insert, Finset.sup_singleton, Seminorm.sup_apply,
        allLinesLpSeminorm_apply] using hC ϕ

private theorem exists_verticalLineLp_le_schwartz {S : Set ℝ} (hS : IsOpen S)
    {σ : ℝ} (hσ : σ ∈ S) (N : ℕ) :
    ∃ (C : ℝ≥0), ∀ ϕ : SchwartzBergmanSpace S,
      ‖verticalLineLpCLM S 1 ENNReal.one_ne_top hσ N ϕ‖ ≤
        C * (Finset.Iic (N + 2, 0)).sup
          (fun m ↦
            (SchwartzMap.seminorm ℂ m.1 m.2).comp (verticalSliceCLM hS hσ).toLinearMap) ϕ := by
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_verticalPow_mul_schwartz_le (p := 1) le_rfl
    ENNReal.one_ne_top σ N
  let Cnn : ℝ≥0 := ⟨C, hC0⟩
  refine ⟨Cnn, fun ϕ ↦ ?_⟩
  have h1 := (hC (verticalSliceCLM hS hσ ϕ)).2
  rw [verticalLineLpCLM_apply, norm_verticalLineLp_eq_eLpNorm]
  have hsup :
      (Finset.Iic (N + 2, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)
          (verticalSliceCLM hS hσ ϕ) =
        (Finset.Iic (N + 2, 0)).sup
          (fun m ↦ (SchwartzMap.seminorm ℂ m.1 m.2).comp (verticalSliceCLM hS hσ).toLinearMap)
          ϕ := by
    rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
    simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, SchwartzMap.seminorm_apply]
  have hCcoe : (Cnn : ℝ) = C := rfl
  rw [hCcoe, ← hsup]
  exact h1

/-- For an open interval `I` and any bracketing sequence `a`, the countable Schwartz seminorm
family `seqSchwartzSeminorm hI (isBracketingSeq_mem ha)` generates the canonical topology on
`SchwartzBergmanSpace I`. -/
theorem withSeminorms_seqSchwartzSeminorm {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) :
    WithSeminorms (seqSchwartzSeminorm hI (isBracketingSeq_mem ha)) := by
  classical
  have hlp : WithSeminorms (lpSeminorm I 1 ENNReal.one_ne_top (isBracketingSeq_mem ha)) :=
    withSeminorms_lpSeminorm hI hord ha ENNReal.one_ne_top
  refine (withSeminorms_stripSupDerivSeminorm hI).congr ?_ ?_
  · rintro ⟨m, k, n⟩
    refine ⟨{(CompactSubinterval.point (isBracketingSeq_mem ha m), k, n)}, 1,
      Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
    simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq, seqSchwartzSeminorm_apply,
      one_smul, Finset.sup_singleton]
    rw [show verticalSliceCLM hI (isBracketingSeq_mem ha m) ϕ =
        verticalSlice hI (isBracketingSeq_mem ha m) ϕ from by ext t; rfl]
    exact schwartz_seminorm_verticalSlice_le hI (isBracketingSeq_mem ha m) k n ϕ
  · rintro ⟨J, N, k⟩
    have hcont : Continuous (stripSupDerivSeminorm hI (J, N, k)) :=
      (withSeminorms_stripSupDerivSeminorm hI).continuous_seminorm (J, N, k)
    obtain ⟨t, C₁, _, hC₁⟩ := Seminorm.bound_of_continuous hlp _ hcont
    have hstep : ∀ i ∈ t, ∃ C : ℝ≥0,
        lpSeminorm I 1 ENNReal.one_ne_top (isBracketingSeq_mem ha) i ≤
          C • ((Finset.Iic (i.2 + 2, 0)).image (fun p ↦ (i.1, p.1, p.2))).sup
            (seqSchwartzSeminorm hI (isBracketingSeq_mem ha)) := by
      intro i _
      obtain ⟨C, hC⟩ := exists_verticalLineLp_le_schwartz hI (isBracketingSeq_mem ha i.1) i.2
      refine ⟨C, fun ϕ ↦ ?_⟩
      have h1 := hC ϕ
      simp only [lpSeminorm_apply, _root_.smul_apply, NNReal.smul_def, smul_eq_mul]
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply, Finset.sup_image]
      rfl
    choose D hD using hstep
    let Sfin : Finset (ℕ × ℕ × ℕ) :=
      t.biUnion fun i ↦ (Finset.Iic (i.2 + 2, 0)).image (fun p ↦ (i.1, p.1, p.2))
    let Dmax : ℝ≥0 := t.attach.sup fun i ↦ D i.1 i.2
    refine ⟨Sfin, C₁ * Dmax, fun ϕ ↦ ?_⟩
    have h1 := hC₁ ϕ
    simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq, _root_.smul_apply, NNReal.smul_def,
      smul_eq_mul, NNReal.coe_mul] at h1 ⊢
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C₁.coe_nonneg
    refine Seminorm.finset_sup_apply_le
      (mul_nonneg Dmax.coe_nonneg (apply_nonneg _ ϕ)) fun i hi ↦ ?_
    have hi_le := hD i hi ϕ
    simp only [_root_.smul_apply, NNReal.smul_def, smul_eq_mul] at hi_le
    refine hi_le.trans ?_
    have hDle : (D i hi : ℝ) ≤ Dmax := by
      exact_mod_cast Finset.le_sup (f := fun j : {x // x ∈ t} ↦ D j.1 j.2)
        (Finset.mem_attach t ⟨i, hi⟩)
    have hsub : (Finset.Iic (i.2 + 2, 0)).image (fun p ↦ (i.1, p.1, p.2)) ⊆ Sfin :=
      Finset.subset_biUnion_of_mem
        (fun j : ℕ × ℕ ↦ (Finset.Iic (j.2 + 2, 0)).image (fun p ↦ (j.1, p.1, p.2))) hi
    have hsup_le :
        ((Finset.Iic (i.2 + 2, 0)).image (fun p ↦ (i.1, p.1, p.2))).sup
            (seqSchwartzSeminorm hI (isBracketingSeq_mem ha)) ϕ ≤
          Sfin.sup (seqSchwartzSeminorm hI (isBracketingSeq_mem ha)) ϕ :=
      Seminorm.le_def.mp (Finset.sup_mono hsub) ϕ
    exact mul_le_mul hDle hsup_le (apply_nonneg _ ϕ) Dmax.coe_nonneg

/-- For an open interval `I`, the all-lines Schwartz seminorm family `allLinesSchwartzSeminorm hI`
generates the canonical topology on `SchwartzBergmanSpace I`. -/
theorem withSeminorms_allLinesSchwartzSeminorm {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) :
    WithSeminorms (allLinesSchwartzSeminorm hI) := by
  classical
  rcases I.eq_empty_or_nonempty with rfl | hne
  · refine (withSeminorms_stripSupSeminorm (∅ : Set ℝ)).congr ?_ ?_
    · rintro ⟨⟨σ, hσ⟩, _⟩
      exact hσ.elim
    · rintro ⟨J, _⟩
      exact (J.subset (left_mem_Icc.mpr J.le)).elim
  · obtain ⟨a, ha⟩ := exists_bracketingSeq hI hne
    have hseq := withSeminorms_seqSchwartzSeminorm hI hord ha
    refine (withSeminorms_stripSupDerivSeminorm hI).congr ?_ ?_
    · rintro ⟨⟨σ, hσ⟩, k, n⟩
      refine ⟨{(CompactSubinterval.point hσ, k, n)}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
      simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq, allLinesSchwartzSeminorm_apply,
        one_smul, Finset.sup_singleton]
      rw [show verticalSliceCLM hI hσ ϕ = verticalSlice hI hσ ϕ from by ext t; rfl]
      exact schwartz_seminorm_verticalSlice_le hI hσ k n ϕ
    · rintro ⟨J, N, k⟩
      have hcont : Continuous (stripSupDerivSeminorm hI (J, N, k)) :=
        (withSeminorms_stripSupDerivSeminorm hI).continuous_seminorm (J, N, k)
      obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous hseq _ hcont
      refine ⟨s.image (fun i ↦ (⟨a i.1, isBracketingSeq_mem ha i.1⟩, i.2.1, i.2.2)), C,
        fun ϕ ↦ ?_⟩
      have h1 := hC ϕ
      simp only [Seminorm.comp_apply, LinearMap.id_coe, id_eq, _root_.smul_apply, NNReal.smul_def,
        smul_eq_mul] at h1 ⊢
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply, Finset.sup_image]
      rfl

/-- Independence of `(a, p)`: on an open interval `I`, any two bracketing sequences `a₁, a₂` and
any two exponents `1 ≤ p₁, p₂ < ∞` generate the exact same locally convex topology on
`SchwartzBergmanSpace I`. -/
theorem lpSeminorm_topology_eq {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a₁ a₂ : ℕ → ℝ} (ha₁ : IsBracketingSeq I a₁) (ha₂ : IsBracketingSeq I a₂)
    (p₁ : ℝ≥0∞) [Fact (1 ≤ p₁)] (hp₁ : p₁ ≠ ∞) (p₂ : ℝ≥0∞) [Fact (1 ≤ p₂)] (hp₂ : p₂ ≠ ∞) :
    (lpSeminorm I p₁ hp₁ (isBracketingSeq_mem ha₁)).moduleFilterBasis.topology' =
      (lpSeminorm I p₂ hp₂ (isBracketingSeq_mem ha₂)).moduleFilterBasis.topology' := by
  have h1 : (lpSeminorm I p₁ hp₁ (isBracketingSeq_mem ha₁)).moduleFilterBasis.topology =
      instTopologicalSpace :=
    (withSeminorms_lpSeminorm hI hord ha₁ hp₁).withSeminorms_eq.symm
  have h2 : (lpSeminorm I p₂ hp₂ (isBracketingSeq_mem ha₂)).moduleFilterBasis.topology =
      instTopologicalSpace :=
    (withSeminorms_lpSeminorm hI hord ha₂ hp₂).withSeminorms_eq.symm
  exact h1.trans h2.symm

/-! ### Inducing, embedding, uniform embedding, convergence, and separability -/

private theorem withSeminorms_sigma_eq_prod {E ι κ : Type*}
    [AddCommGroup E] [Module ℂ E] {p : ι → SeminormFamily ℂ E κ} :
    (SeminormFamily.sigma p).moduleFilterBasis.topology' =
      (SeminormFamily.moduleFilterBasis
        (p := (fun x : ι × κ ↦ p x.1 x.2 : SeminormFamily ℂ E (ι × κ)))).topology' := by
  let t₁ : TopologicalSpace E := (SeminormFamily.sigma p).moduleFilterBasis.topology'
  have h1 : @WithSeminorms ℂ E (Σ _ : ι, κ) _ _ _ (SeminormFamily.sigma p) t₁ := ⟨rfl⟩
  have h2 : @WithSeminorms ℂ E (ι × κ) _ _ _ (fun x : ι × κ ↦ p x.1 x.2) t₁ :=
    h1.congr
      (fun ⟨i, k⟩ ↦ ⟨{⟨i, k⟩}, 1, Seminorm.le_def.mpr fun x ↦ by
        simp [SeminormFamily.sigma]⟩)
      (fun ⟨i, k⟩ ↦ ⟨{(i, k)}, 1, Seminorm.le_def.mpr fun x ↦ by
        simp [SeminormFamily.sigma]⟩)
  exact h2.withSeminorms_eq

private theorem isInducing_of_withSeminorms_pi {ι κ : Type*} {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℂ (F i)] [∀ i, TopologicalSpace (F i)]
    {S : Set ℝ} {q : (i : ι) → SeminormFamily ℂ (F i) κ}
    (hq : ∀ i, WithSeminorms (q i))
    {f : SchwartzBergmanSpace S →L[ℂ] (∀ i, F i)}
    (hf : WithSeminorms (fun p : ι × κ ↦
      (q p.1 p.2).comp ((LinearMap.proj p.1).comp f.toLinearMap))) :
    IsInducing f := by
  have hpi := withSeminorms_pi hq
  have hind := f.toLinearMap.withSeminorms_induced hpi
  have hsig :
      (SeminormFamily.sigma fun i ↦ (q i).comp (LinearMap.proj i)).comp f.toLinearMap =
        SeminormFamily.sigma fun i ↦ ((q i).comp (LinearMap.proj i)).comp f.toLinearMap := by
    ext ⟨i, k⟩ ϕ; rfl
  refine ⟨?_⟩
  have htop_sig :=
    (withSeminorms_sigma_eq_prod
      (p := fun i ↦ ((q i).comp (LinearMap.proj i)).comp f.toLinearMap)).symm
  have htop_ind :
      (SeminormFamily.sigma fun i ↦ ((q i).comp (LinearMap.proj i)).comp f.toLinearMap
        ).moduleFilterBasis.topology' = TopologicalSpace.induced f Pi.topologicalSpace := by
    rw [← hsig]
    rcases hind with ⟨htop⟩
    exact htop.symm
  exact hf.withSeminorms_eq.trans (htop_sig.trans htop_ind)

/-- On an open interval `I`, the product `L^p` map `lpEmbed I p hp_top (isBracketingSeq_mem ha)` is
a topological inducing map for any bracketing sequence `a` and `1 ≤ p < ∞`. -/
theorem isInducing_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsInducing (lpEmbed I p hp_top (isBracketingSeq_mem ha)) := by
  refine isInducing_of_withSeminorms_pi
    (fun _ : ℕ × ℕ ↦ norm_withSeminorms ℂ (Lp ℂ p (volume : Measure ℝ))) ?_
  refine (withSeminorms_lpSeminorm hI hord ha hp_top).congr ?_ ?_
  · rintro ⟨i, ⟨⟩⟩
    refine ⟨{i}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
    simp
  · intro i
    refine ⟨{(i, PUnit.unit)}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
    simp

/-- On an open interval `I`, `lpEmbed I p hp_top (isBracketingSeq_mem ha)` is injective for any
bracketing sequence `a` and `1 ≤ p < ∞`. -/
theorem lpEmbed_injective {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Function.Injective (lpEmbed I p hp_top (isBracketingSeq_mem ha)) :=
  (isInducing_lpEmbed hI hord ha hp_top).injective

/-- On an open interval `I`, `lpEmbed I p hp_top (isBracketingSeq_mem ha)` is a topological
embedding. -/
theorem isEmbedding_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsEmbedding (lpEmbed I p hp_top (isBracketingSeq_mem ha)) :=
  ⟨isInducing_lpEmbed hI hord ha hp_top, lpEmbed_injective hI hord ha hp_top⟩

/-- On an open interval `I`, `lpEmbed I p hp_top (isBracketingSeq_mem ha)` is a uniform inducing
map. -/
theorem isUniformInducing_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsUniformInducing (lpEmbed I p hp_top (isBracketingSeq_mem ha)) :=
  AddMonoidHom.isUniformInducing_of_isInducing
    (f := (lpEmbed I p hp_top (isBracketingSeq_mem ha)).toLinearMap.toAddMonoidHom)
    (isInducing_lpEmbed hI hord ha hp_top)

/-- On an open interval `I`, `lpEmbed I p hp_top (isBracketingSeq_mem ha)` is a uniform embedding
into `ℕ × ℕ → Lp ℂ p volume`. -/
theorem isUniformEmbedding_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    IsUniformEmbedding (lpEmbed I p hp_top (isBracketingSeq_mem ha)) :=
  ⟨isUniformInducing_lpEmbed hI hord ha hp_top, lpEmbed_injective hI hord ha hp_top⟩

/-- On an open interval `I`, the countable vertical-slice Schwartz map
`seqVerticalSliceCLM hI (isBracketingSeq_mem ha)` is a uniform embedding into `ℕ → 𝓢(ℝ, ℂ)`. -/
theorem isUniformEmbedding_seqVerticalSliceCLM {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) {a : ℕ → ℝ} (ha : IsBracketingSeq I a) :
    IsUniformEmbedding (seqVerticalSliceCLM hI (isBracketingSeq_mem ha)) := by
  have hind : IsInducing (seqVerticalSliceCLM hI (isBracketingSeq_mem ha)) := by
    refine isInducing_of_withSeminorms_pi (fun _ : ℕ ↦ schwartz_withSeminorms ℂ ℝ ℂ) ?_
    refine (withSeminorms_seqSchwartzSeminorm hI hord ha).congr ?_ ?_
    · rintro ⟨m, k, n⟩
      refine ⟨{(m, k, n)}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
      simp
    · rintro ⟨m, k, n⟩
      refine ⟨{(m, (k, n))}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
      simp
  exact ⟨AddMonoidHom.isUniformInducing_of_isInducing
    (f := (seqVerticalSliceCLM hI (isBracketingSeq_mem ha)).toLinearMap.toAddMonoidHom) hind,
    hind.injective⟩

/-- On an open interval `I`, the all-lines vertical-slice Schwartz map `allLinesVerticalSliceCLM hI`
is a uniform embedding into `I → 𝓢(ℝ, ℂ)`. -/
theorem isUniformEmbedding_allLinesVerticalSliceCLM {I : Set ℝ} (hI : IsOpen I)
    (hord : I.OrdConnected) :
    IsUniformEmbedding (allLinesVerticalSliceCLM hI) := by
  have hind : IsInducing (allLinesVerticalSliceCLM hI) := by
    refine isInducing_of_withSeminorms_pi (fun _ : I ↦ schwartz_withSeminorms ℂ ℝ ℂ) ?_
    refine (withSeminorms_allLinesSchwartzSeminorm hI hord).congr ?_ ?_
    · rintro ⟨σ, k, n⟩
      refine ⟨{(σ, k, n)}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
      simp
    · rintro ⟨σ, k, n⟩
      refine ⟨{(σ, (k, n))}, 1, Seminorm.le_def.mpr fun ϕ ↦ ?_⟩
      simp
  exact ⟨AddMonoidHom.isUniformInducing_of_isInducing
    (f := (allLinesVerticalSliceCLM hI).toLinearMap.toAddMonoidHom) hind, hind.injective⟩

/-- Convergence in `SchwartzBergmanSpace I` is equivalent to componentwise `L^p` convergence along
any bracketing sequence `a` and any `1 ≤ p < ∞`. -/
theorem tendsto_iff_lpEmbed {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {a : ℕ → ℝ} (ha : IsBracketingSeq I a) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {ι : Type*} {f : ι → SchwartzBergmanSpace I} {l : Filter ι} {ψ : SchwartzBergmanSpace I} :
    Tendsto f l (𝓝 ψ) ↔
      ∀ m N, Tendsto (fun i ↦ verticalLineLpCLM I p hp_top (isBracketingSeq_mem ha m) N (f i)) l
        (𝓝 (verticalLineLpCLM I p hp_top (isBracketingSeq_mem ha m) N ψ)) := by
  rw [(isInducing_lpEmbed hI hord ha hp_top).tendsto_nhds_iff, tendsto_pi_nhds]
  simp only [Function.comp_def, lpEmbed_apply, Prod.forall]

/-- Convergence in `SchwartzBergmanSpace I` is equivalent to `L^p` convergence on every vertical
line `σ ∈ I` and every polynomial weight `N : ℕ` (`1 ≤ p < ∞`). -/
theorem tendsto_iff_allLinesLp {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {ι : Type*} {f : ι → SchwartzBergmanSpace I} {l : Filter ι} {ψ : SchwartzBergmanSpace I} :
    Tendsto f l (𝓝 ψ) ↔
      ∀ (σ : I) (N : ℕ), Tendsto (fun i ↦ verticalLineLpCLM I p hp_top σ.2 N (f i)) l
        (𝓝 (verticalLineLpCLM I p hp_top σ.2 N ψ)) := by
  rw [(withSeminorms_allLinesLpSeminorm hI hord hp_top).tendsto_nhds f ψ]
  constructor
  · intro h σ N
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact Metric.tendsto_nhds.mpr fun ε hε ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_norm, allLinesLpSeminorm_apply, ← map_sub] using
        h (σ, N) ε hε
  · rintro h ⟨σ, N⟩ ε hε
    have hlim := Metric.tendsto_nhds.mp (tendsto_iff_norm_sub_tendsto_zero.mp (h σ N)) ε hε
    simpa only [Real.dist_eq, sub_zero, abs_norm, allLinesLpSeminorm_apply, ← map_sub] using hlim

/-- Convergence in `SchwartzBergmanSpace I` is equivalent to convergence of vertical slices in
`𝓢(ℝ, ℂ)` along every vertical line `σ ∈ I`. -/
theorem tendsto_iff_verticalSlice_schwartz {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected)
    {ι : Type*} {f : ι → SchwartzBergmanSpace I} {l : Filter ι} {ψ : SchwartzBergmanSpace I} :
    Tendsto f l (𝓝 ψ) ↔
      ∀ (σ : I), Tendsto (fun i ↦ verticalSliceCLM hI σ.2 (f i)) l
        (𝓝 (verticalSliceCLM hI σ.2 ψ)) := by
  rw [(isUniformEmbedding_allLinesVerticalSliceCLM hI hord).isEmbedding.isInducing.tendsto_nhds_iff,
    tendsto_pi_nhds]
  simp only [Function.comp_def, allLinesVerticalSliceCLM_apply]

/-- For every open interval `I ⊆ ℝ`, `SchwartzBergmanSpace I` is second-countable. -/
theorem secondCountableTopology {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected) :
    SecondCountableTopology (SchwartzBergmanSpace I) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · have : Subsingleton (SchwartzBergmanSpace (∅ : Set ℝ)) :=
      ⟨fun ϕ ψ ↦ ext_on_strip fun _ hz ↦ hz.elim⟩
    infer_instance
  · obtain ⟨a, ha⟩ := exists_bracketingSeq hI hne
    have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    have : SecondCountableTopology (Lp ℂ (1 : ℝ≥0∞) (volume : Measure ℝ)) := inferInstance
    exact (isInducing_lpEmbed hI hord ha (p := 1) ENNReal.one_ne_top).secondCountableTopology

/-- For every open interval `I ⊆ ℝ`, `SchwartzBergmanSpace I` is separable. -/
theorem separableSpace {I : Set ℝ} (hI : IsOpen I) (hord : I.OrdConnected) :
    TopologicalSpace.SeparableSpace (SchwartzBergmanSpace I) := by
  have := secondCountableTopology hI hord
  infer_instance

end SchwartzBergmanSpace

end Complex
