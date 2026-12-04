/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedDeformation.StrainMeasure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Vanishing of Distributional Derivatives on Sets with Null Orthogonal Projections

This module proves that if a signed Radon measure `μ` on an open subset `Ω ⊆ ℝⁿ` represents the
distributional directional derivative `∂_e f` of an integrable function `f ∈ L¹(Ω)` along a unit
vector `e`, then `|μ|(E) = 0` on every measurable set `E ⊆ Ω` whose orthogonal projection onto the
hyperplane `(ℝ ∙ e)ᗮ` has `(n - 1)`-dimensional Lebesgue measure zero.

The proof works directly by inner regularity of `|μ|`, smooth cutoffs `ψ_m` on `(ℝ ∙ e)ᗮ`
supported in shrinking metric thickenings of the compact projected set `P`, multiplication of test
functions `φ ∈ 𝓓(Ω, ℝ)` by `ψ_m ∘ proj_e` (which commutes with `∂_e` because `proj_e e = 0`), and
dominated convergence combined with Fubini's theorem in orthogonal line coordinates. In particular,
no full BV slicing machinery is needed.

As consequences, a vector-valued BV function `u ∈ BV(Ω; ℝᴺ)` (and hence also its symmetric
distributional derivative `Eu` when `N = n`) has zero total variation on any measurable set whose
coordinate projections onto every coordinate hyperplane are null—in particular, on any measurable
set constrained to lie in Lebesgue-null sets in two distinct coordinates.

## Main declarations

* `MeasureTheory.SignedMeasure.variation_eq_zero_of_null_projection`: directional null-projection
  vanishing theorem for signed measures representing `∂_e f` with `f ∈ L¹(Ω)`.
* `MeasureTheory.HasDistributionalDeriv.variation_matrixEntry_eq_zero_of_null_projection`:
  vanishing of the `(k, j)` entry of `Du` on sets with null projection onto `(ℝ ∙ e_j)ᗮ`.
* `MeasureTheory.HasDistributionalDeriv.variation_eq_zero_of_forall_null_projection`: vanishing of
  the Frobenius variation `|Du|` when all coordinate projections are null.
* `MeasureTheory.MemBVVec.distributionalDeriv_variation_eq_zero_of_forall_null_projection` and
  `MeasureTheory.MemBVVec.symmDeriv_variation_eq_zero_of_forall_null_projection`: corresponding
  vanishing theorems for `distributionalDeriv Ω u` and `symmDeriv Ω u`.
* `MeasureTheory.volume_orthogonalProjection_image_eq_zero_of_coord_null`: if a set in `ℝⁿ` has
  its `i`-th coordinate in a Lebesgue-null set `A ⊆ ℝ`, then its orthogonal projection onto
  `(ℝ ∙ e_j)ᗮ` has zero volume for every `j ≠ i`.
* `MeasureTheory.HasDistributionalDeriv.variation_eq_zero_of_two_null_coords`,
  `MeasureTheory.MemBVVec.distributionalDeriv_variation_eq_zero_of_two_null_coords`, and
  `MeasureTheory.MemBVVec.symmDeriv_variation_eq_zero_of_two_null_coords`: vanishing of `|Du|` and
  `|Eu|` on measurable sets constrained to null sets in two distinct coordinates.
-/

public section

open MeasureTheory TopologicalSpace Filter
open scoped ContDiff NNReal Matrix Matrix.Norms.Frobenius Distributions Topology
  RealInnerProductSpace

namespace MeasureTheory

/-! ### Auxiliary lemmas for orthogonal projection cutoffs and signed measures -/

section Helpers

variable {n : ℕ}

private lemma orthogonalProjectionOnto_ortho_apply_self
    (e : EuclideanSpace ℝ (Fin n)) :
    Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ e = 0 :=
  Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self e)

private lemma integrable_testFunction_signed
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (σ : SignedMeasure Ω) (φ : 𝓓(Ω, ℝ)) :
    σ.Integrable (fun x : Ω ↦ φ x) := by
  have h := φ.toCompactlySupportedContinuousMap.continuous.integrable_of_hasCompactSupport
    (μ := σ.variation) φ.toCompactlySupportedContinuousMap.hasCompactSupport
  exact h.congr
    (Eventually.of_forall fun x ↦ TestFunction.toCompactlySupportedContinuousMap_apply φ x)

private lemma volume_preimage_orthogonalProjectionOnto_eq_zero
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {P : Set (ℝ ∙ e)ᗮ} (hP_meas : MeasurableSet P) (hP_vol : volume P = 0) :
    volume (Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ ⁻¹' P) = 0 := by
  let proj := Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ
  have hpre_meas : MeasurableSet (proj ⁻¹' P) := hP_meas.preimage proj.continuous.measurable
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
  rw [← hmp.measure_preimage hpre_meas.nullMeasurableSet]
  have hpre_eq :
      TauCeti.orthogonalLineEquiv e he ⁻¹' (proj ⁻¹' P) = P ×ˢ (Set.univ : Set ℝ) := by
    ext ⟨y, t⟩
    simp only [Set.mem_preimage, TauCeti.orthogonalLineEquiv_apply, Set.mem_prod, Set.mem_univ,
      and_true]
    have hproj_eq : proj ((y : EuclideanSpace ℝ (Fin n)) + t • e) = y := by
      rw [map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
        orthogonalProjectionOnto_ortho_apply_self, smul_zero, add_zero]
    rw [hproj_eq]
  rw [hpre_eq, Measure.prod_prod, hP_vol, zero_mul]

private lemma exists_cutoff_seq_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hP : IsCompact P) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ m, ContDiff ℝ ∞ (ψ m)) ∧
      (∀ m y, 0 ≤ ψ m y ∧ ψ m y ≤ 1) ∧
      (∀ y, Tendsto (fun m ↦ ψ m y) atTop (𝓝 (P.indicator (fun _ ↦ (1 : ℝ)) y))) := by
  have hcut : ∀ m : ℕ, ∃ g : E → ℝ,
      ContDiff ℝ ∞ g ∧ Set.range g ⊆ Set.Icc 0 1 ∧
        P ⊆ interior (g ⁻¹' {1}) ∧ HasCompactSupport g ∧
        tsupport g ⊆ Metric.thickening (1 / (m + 1 : ℝ)) P := fun m ↦
    hP.exists_contDiff_cutoff Metric.isOpen_thickening
      (Metric.self_subset_thickening (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ)) P)
  choose ψ hψ_smooth hψ_range hψ_one _ hψ_tsupp using hcut
  refine ⟨ψ, hψ_smooth, fun m y ↦ hψ_range m (Set.mem_range_self y), fun y ↦ ?_⟩
  by_cases hy : y ∈ P
  · rw [Set.indicator_of_mem hy]
    refine tendsto_const_nhds.congr fun m ↦ ?_
    have hmem : y ∈ ψ m ⁻¹' {1} := interior_subset (hψ_one m hy)
    exact (Set.mem_singleton_iff.1 hmem).symm
  · rw [Set.indicator_of_notMem hy]
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.1 hP.isClosed.isOpen_compl y hy
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    symm
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    obtain ⟨p, hp, hdist⟩ := Metric.mem_thickening_iff.1 (hψ_tsupp m hmem)
    have hlt : (1 : ℝ) / (m + 1 : ℝ) < r :=
      lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)) hN
    exact hball (Metric.mem_ball.2 (by rw [dist_comm]; exact hdist.trans hlt)) hp

private lemma integrableOn_mul_lineDeriv
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f Ω volume)
    (φ : 𝓓(Ω, ℝ)) (e : EuclideanSpace ℝ (Fin n)) :
    IntegrableOn
      (fun x ↦ f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e) Ω volume := by
  have hline : ∀ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e =
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e :=
    fun x ↦ (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  simp_rw [hline]
  have hcont : Continuous (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e) :=
    (φ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L e) (zero_apply e)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine Integrable.mono' (hf.norm.const_mul C)
    (hf.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

private lemma integral_restrict_eq_indicator_posPart_sub_negPart
    {α : Type*} [MeasurableSpace α] (μ : SignedMeasure α)
    {s : Set α} (hs : MeasurableSet s) {g : α → ℝ} (hg : μ.Integrable g) :
    ∫ᵛ x : α, g x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.restrict s] =
      (∫ x, s.indicator g x ∂μ.toJordanDecomposition.posPart) -
        (∫ x, s.indicator g x ∂μ.toJordanDecomposition.negPart) := by
  have hvar : μ.variation =
      μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation μ).symm
  have hg_sum : Integrable g (μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) :=
    hvar ▸ hg
  have hg_pos : Integrable g μ.toJordanDecomposition.posPart := hg_sum.left_of_add_measure
  have hg_neg : Integrable g μ.toJordanDecomposition.negPart := hg_sum.right_of_add_measure
  have hres : μ.restrict s =
      (μ.toJordanDecomposition.posPart.restrict s).toSignedMeasure -
        (μ.toJordanDecomposition.negPart.restrict s).toSignedMeasure := by
    ext t ht
    conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition]
    simp [VectorMeasure.restrict_apply, hs, ht, ht.inter hs, JordanDecomposition.toSignedMeasure]
  rw [hres, VectorMeasure.integral_mul_toSignedMeasure_sub hg_pos.restrict hg_neg.restrict,
    integral_indicator hs, integral_indicator hs]

private lemma lineDeriv_comp_proj_mul_testFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n)}
    {ψ : (ℝ ∙ e)ᗮ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (φ : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (fun y ↦ ψ (Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ y) * φ y) x e =
      ψ (Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ x) *
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e := by
  let proj := Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ
  have hg_diff : Differentiable ℝ (fun y ↦ ψ (proj y)) :=
    (hψ.comp proj.contDiff).differentiable (by simp)
  have hprod := TestFunction.lineDeriv_fun_smul_of_differentiableOn
    (g := fun y ↦ ψ (proj y)) hg_diff.differentiableOn φ x e
  simp only [smul_eq_mul] at hprod
  have hder : fderiv ℝ (fun y ↦ ψ (proj y)) x e = 0 := by
    have hcomp : HasFDerivAt (fun y ↦ ψ (proj y))
        ((fderiv ℝ ψ (proj x)).comp proj) x :=
      ((hψ.differentiable (by simp) (proj x)).hasFDerivAt).comp x proj.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      orthogonalProjectionOnto_ortho_apply_self, map_zero]
  rw [hprod, hder, zero_mul, add_zero]

private lemma variation_isCompact_eq_zero_of_null_projection
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f Ω volume)
    {μ : SignedMeasure Ω} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hμ : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e =
        - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ])
    {K : Set Ω} (hK : IsCompact K)
    (hproj : volume ((Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' K)) = 0) :
    μ.variation K = 0 := by
  let proj := Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ
  let P : Set (ℝ ∙ e)ᗮ := proj '' ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' K)
  have hP_cpt : IsCompact P := (hK.image continuous_subtype_val).image proj.continuous
  have hP_meas : MeasurableSet P := hP_cpt.isClosed.measurableSet
  have hvol_pre : volume (proj ⁻¹' P) = 0 :=
    volume_preimage_orthogonalProjectionOnto_eq_zero he hP_meas hproj
  let F : Set Ω := (Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) ⁻¹' (proj ⁻¹' P)
  have hF_meas : MeasurableSet F :=
    (hP_meas.preimage proj.continuous.measurable).preimage measurable_subtype_coe
  have hKF : K ⊆ F := fun x hx ↦ ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨ψ, hψ_smooth, hψ_bounds, hψ_lim⟩ := exists_cutoff_seq_of_isCompact hP_cpt
  have hres_zero : μ.restrict F = 0 := by
    refine VectorMeasure.eq_zero_of_forall_testFunction_integral_eq_zero (μ.restrict F) fun φ ↦ ?_
    have htest : ∀ m : ℕ, ∃ φm : 𝓓(Ω, ℝ),
        (φm : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ ψ m (proj x) * φ x := fun m ↦ by
      simpa only [smul_eq_mul, Function.comp_apply] using
        TestFunction.exists_coe_eq_smul_of_contDiffOn
          ((hψ_smooth m).comp proj.contDiff).contDiffOn φ
    choose φm hφm_eq using htest
    -- LHS converges to `0` by dominated convergence and `volume (proj ⁻¹' P) = 0`.
    have hlhs_tendsto :
        Tendsto (fun m ↦ ∫ x in Ω, f x *
          lineDeriv ℝ (φm m : EuclideanSpace ℝ (Fin n) → ℝ) x e) atTop (𝓝 0) := by
      have hcongr : ∀ m,
          (∫ x in Ω, f x * lineDeriv ℝ (φm m : EuclideanSpace ℝ (Fin n) → ℝ) x e) =
            ∫ x in Ω, ψ m (proj x) *
              (f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e) := fun m ↦ by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
        rw [hφm_eq m, lineDeriv_comp_proj_mul_testFunction (hψ_smooth m) φ x]
        ring
      simp_rw [hcongr]
      have hdom := integrableOn_mul_lineDeriv hf φ e
      have hlim_zero :
          (∫ x in Ω, P.indicator (fun _ ↦ (1 : ℝ)) (proj x) *
            (f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e)) = 0 := by
        have hae : ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
            P.indicator (fun _ ↦ (1 : ℝ)) (proj x) *
              (f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e) = 0 := by
          have hnot : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
              proj x ∉ P := by
            rw [ae_iff]
            have hset : {a : EuclideanSpace ℝ (Fin n) | ¬ proj a ∉ P} = proj ⁻¹' P := by
              ext a; simp
            rw [hset]
            exact hvol_pre
          filter_upwards [ae_restrict_of_ae hnot] with x hx
          rw [Set.indicator_of_notMem hx, zero_mul]
        rw [integral_congr_ae hae, integral_zero]
      rw [← hlim_zero]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ ‖f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e‖)
        (fun m ↦ ((hψ_smooth m).continuous.comp proj.continuous).aestronglyMeasurable.mul
          hdom.aestronglyMeasurable)
        hdom.norm (fun m ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ (hψ_lim (proj x)).mul_const _)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ_bounds m (proj x)).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bounds m (proj x)).2
    -- RHS converges to `- ∫ᵛ φ d(μ.restrict F)` via the Jordan decomposition of `μ`.
    have hφ_int : μ.Integrable (fun x : Ω ↦ φ x) := integrable_testFunction_signed μ φ
    have hvar : μ.variation =
        μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
      (SignedMeasure.totalVariation_eq_variation μ).symm
    have hφ_sum : Integrable (fun x : Ω ↦ φ x)
        (μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart) :=
      hvar ▸ hφ_int
    have hrhs_tendsto_part : ∀ (ν : Measure Ω), Integrable (fun x : Ω ↦ φ x) ν →
        Tendsto (fun m ↦ ∫ x : Ω, φm m x ∂ν) atTop
          (𝓝 (∫ x : Ω, F.indicator (fun y : Ω ↦ φ y) x ∂ν)) := fun ν hν ↦ by
      have hcongr : ∀ m, (∫ x : Ω, φm m x ∂ν) = ∫ x : Ω, ψ m (proj x.1) * φ x ∂ν := fun m ↦ by
        congr 1; ext x; exact congr_fun (hφm_eq m) x.1
      simp_rw [hcongr]
      refine tendsto_integral_of_dominated_convergence (fun x : Ω ↦ ‖φ x‖)
        (fun m ↦ (((hψ_smooth m).continuous.comp proj.continuous).comp
          continuous_subtype_val).aestronglyMeasurable.mul hν.aestronglyMeasurable)
        hν.norm (fun m ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hψ_bounds m (proj x.1)).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ_bounds m (proj x.1)).2
      · have hind : F.indicator (fun y : Ω ↦ φ y) x =
            P.indicator (fun _ ↦ (1 : ℝ)) (proj x.1) * φ x := by
          by_cases hx : x ∈ F
          · have hxP : proj x.1 ∈ P := hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxP, one_mul]
          · have hxP : proj x.1 ∉ P := hx
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hxP, zero_mul]
        rw [hind]
        exact (hψ_lim (proj x.1)).mul_const _
    have hrhs_tendsto :
        Tendsto (fun m ↦ - ∫ᵛ x : Ω, φm m x ∂[ContinuousLinearMap.mul ℝ ℝ; μ]) atTop
          (𝓝 (- ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.restrict F])) := by
      have hsplit : ∀ m, ∫ᵛ x : Ω, φm m x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
          (∫ x : Ω, φm m x ∂μ.toJordanDecomposition.posPart) -
            (∫ x : Ω, φm m x ∂μ.toJordanDecomposition.negPart) := fun m ↦
        VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ
          (integrable_testFunction_signed μ (φm m))
      simp_rw [hsplit]
      rw [integral_restrict_eq_indicator_posPart_sub_negPart μ hF_meas hφ_int]
      exact ((hrhs_tendsto_part _ hφ_sum.left_of_add_measure).sub
        (hrhs_tendsto_part _ hφ_sum.right_of_add_measure)).neg
    have heq_seq : (fun m ↦ ∫ x in Ω, f x *
        lineDeriv ℝ (φm m : EuclideanSpace ℝ (Fin n) → ℝ) x e) =
        fun m ↦ - ∫ᵛ x : Ω, φm m x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] :=
      funext fun m ↦ hμ (φm m)
    rw [heq_seq] at hlhs_tendsto
    have hneg_zero := tendsto_nhds_unique hrhs_tendsto hlhs_tendsto
    linarith
  have hvarF : μ.variation F = 0 := by
    have hvr := VectorMeasure.variation_restrict (μ := μ) hF_meas
    rw [hres_zero, VectorMeasure.variation_zero] at hvr
    have := congr_arg (fun ν : Measure Ω ↦ ν Set.univ) hvr.symm
    simpa [Measure.restrict_apply_univ] using this
  exact nonpos_iff_eq_zero.1 ((measure_mono hKF).trans_eq hvarF)

end Helpers

/-! ### Directional null-projection vanishing theorem -/

section NullProjection

variable {n N : ℕ}

/-- **Directional null-projection vanishing theorem.** If a signed Borel measure `μ` on an open
subset `Ω ⊆ ℝⁿ` represents the distributional directional derivative `∂_e f` of an integrable
function `f ∈ L¹(Ω)` along a unit vector `e`, then `μ.variation E = 0` on every measurable set
`E ⊆ Ω` whose orthogonal projection onto `(ℝ ∙ e)ᗮ` has `(n - 1)`-dimensional Lebesgue measure
zero. -/
theorem SignedMeasure.variation_eq_zero_of_null_projection
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IntegrableOn f Ω volume)
    (μ : SignedMeasure Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hμ : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, f x * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x e =
        - ∫ᵛ x : Ω, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ])
    {E : Set Ω} (hE : MeasurableSet E)
    (hproj : volume ((Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' E)) = 0) :
    μ.variation E = 0 := by
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  by_contra hne
  obtain ⟨K, hKE, hK_cpt, hK_pos⟩ :=
    Measure.InnerRegular.innerRegular (μ := μ.variation) hE 0 (pos_iff_ne_zero.2 hne)
  have hK_proj : volume ((Submodule.orthogonalProjectionOnto (ℝ ∙ e)ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' K)) = 0 :=
    measure_mono_null (Set.image_mono (Set.image_mono hKE)) hproj
  exact hK_pos.ne' (variation_isCompact_eq_zero_of_null_projection hf he hμ hK_cpt hK_proj)

/-! ### Coordinate-projection vanishing for `BV(Ω; ℝᴺ)` and `BD(Ω)` -/

/-- If `u` has distributional derivative `Du` on `Ω` and `E ⊆ Ω` is a measurable set whose
orthogonal projection onto `(ℝ ∙ e_j)ᗮ` has zero volume, then the `(k, j)` entry measure of `Du`
has zero variation on `E`. -/
theorem HasDistributionalDeriv.variation_matrixEntry_eq_zero_of_null_projection
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {Du : VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ)}
    (h : HasDistributionalDeriv Ω u Du)
    {E : Set Ω} (hE : MeasurableSet E) {j : Fin n}
    (hproj : volume ((Submodule.orthogonalProjectionOnto
      (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' E)) = 0)
    (k : Fin N) :
    (Du.matrixEntry k j).variation E = 0 := by
  have hu_int : IntegrableOn u Ω volume := (hasDistributionalDeriv_def.1 h).1
  have huk : IntegrableOn (fun x ↦ u x k) Ω volume :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin N ↦ ℝ) k).integrable_comp hu_int
  have h_test := (hasDistributionalDeriv_iff_testFunction.1 h).2
  exact SignedMeasure.variation_eq_zero_of_null_projection huk (Du.matrixEntry k j)
    (by simp) (fun φ ↦ h_test φ k j) hE hproj

/-- If `u` has distributional derivative `Du` on `Ω` and `E ⊆ Ω` is a measurable set whose
orthogonal projection onto every coordinate hyperplane `(ℝ ∙ e_j)ᗮ` has zero volume, then
`Du.variation E = 0`. -/
theorem HasDistributionalDeriv.variation_eq_zero_of_forall_null_projection
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {Du : VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ)}
    (h : HasDistributionalDeriv Ω u Du)
    {E : Set Ω} (hE : MeasurableSet E)
    (hproj : ∀ j : Fin n, volume ((Submodule.orthogonalProjectionOnto
      (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' E)) = 0) :
    Du.variation E = 0 := by
  refine (VectorMeasure.variation_apply_eq_zero hE).2 fun t htE ht ↦ ?_
  ext k j
  have hkj : (Du.matrixEntry k j).variation E = 0 :=
    h.variation_matrixEntry_eq_zero_of_null_projection hE (hproj j) k
  rw [← VectorMeasure.matrixEntry_apply]
  exact (VectorMeasure.variation_apply_eq_zero hE).1 hkj t htE ht

/-- For `u ∈ BV(Ω; ℝᴺ)`, the total variation of `distributionalDeriv Ω u` vanishes on every
measurable set whose coordinate projections onto all coordinate hyperplanes are null. -/
theorem MemBVVec.distributionalDeriv_variation_eq_zero_of_forall_null_projection
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : MemBVVec Ω u) {E : Set Ω} (hE : MeasurableSet E)
    (hproj : ∀ j : Fin n, volume ((Submodule.orthogonalProjectionOnto
      (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' E)) = 0) :
    (distributionalDeriv Ω u).variation E = 0 :=
  hu.hasDistributionalDeriv.variation_eq_zero_of_forall_null_projection hE hproj

/-- For `u ∈ BV(Ω; ℝⁿ)`, the total variation of the symmetric distributional derivative
`symmDeriv Ω u` vanishes on every measurable set whose coordinate projections onto all coordinate
hyperplanes are null. -/
theorem MemBVVec.symmDeriv_variation_eq_zero_of_forall_null_projection
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemBVVec Ω u) {E : Set Ω} (hE : MeasurableSet E)
    (hproj : ∀ j : Fin n, volume ((Submodule.orthogonalProjectionOnto
      (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ) ''
      ((Subtype.val : Ω → EuclideanSpace ℝ (Fin n)) '' E)) = 0) :
    (symmDeriv Ω u).variation E = 0 :=
  nonpos_iff_eq_zero.1
    ((symmDeriv_variation_le_distributionalDeriv_variation hu E).trans_eq
      (hu.distributionalDeriv_variation_eq_zero_of_forall_null_projection hE hproj))

/-! ### Null-coordinate convenience theorems -/

/-- If every point of `S ⊆ ℝⁿ` has its `i`-th coordinate in a Lebesgue-null set `A ⊆ ℝ`, then for
every `j ≠ i` the orthogonal projection of `S` onto `(ℝ ∙ e_j)ᗮ` has zero volume. -/
theorem volume_orthogonalProjection_image_eq_zero_of_coord_null
    {S : Set (EuclideanSpace ℝ (Fin n))} {i j : Fin n} (hij : i ≠ j)
    {A : Set ℝ} (hA : volume A = 0) (hS : ∀ x ∈ S, x i ∈ A) :
    volume ((Submodule.orthogonalProjectionOnto
      (ℝ ∙ EuclideanSpace.single j (1 : ℝ))ᗮ) '' S) = 0 := by
  let ei : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hei_mem : ei ∈ (ℝ ∙ ej)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [ei, ej, EuclideanSpace.inner_single_left, hij.symm]
  let v : (ℝ ∙ ej)ᗮ := ⟨ei, hei_mem⟩
  have hv : ‖v‖ = 1 := by simp [v, ei]
  let A' : Set ℝ := toMeasurable volume A
  have hA'_meas : MeasurableSet A' := measurableSet_toMeasurable volume A
  have hA'_vol : volume A' = 0 := by rw [measure_toMeasurable, hA]
  let T : Set (ℝ ∙ ej)ᗮ := {y : (ℝ ∙ ej)ᗮ | ⟪v, y⟫ ∈ A'}
  have hT_meas : MeasurableSet T :=
    hA'_meas.preimage (continuous_const.inner continuous_id).measurable
  have hsub : (Submodule.orthogonalProjectionOnto (ℝ ∙ ej)ᗮ) '' S ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    change ⟪v, Submodule.orthogonalProjectionOnto (ℝ ∙ ej)ᗮ x⟫ ∈ A'
    have hinner : ⟪v, Submodule.orthogonalProjectionOnto (ℝ ∙ ej)ᗮ x⟫ = x i := by
      simp [v, ei, EuclideanSpace.inner_single_left]
    rw [hinner]
    exact subset_toMeasurable volume A (hS x hx)
  have hT_vol : volume T = 0 := by
    have hmp := TauCeti.measurePreserving_orthogonalLineEquiv v hv
    rw [← hmp.measure_preimage hT_meas.nullMeasurableSet]
    have hpre : TauCeti.orthogonalLineEquiv v hv ⁻¹' T = (Set.univ : Set (ℝ ∙ v)ᗮ) ×ˢ A' := by
      ext ⟨w, t⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, TauCeti.orthogonalLineEquiv_apply,
        TauCeti.inner_add_smul v hv, Set.mem_prod, Set.mem_univ, true_and]
    rw [hpre, Measure.prod_prod, hA'_vol, mul_zero]
  exact measure_mono_null hsub hT_vol

/-- If `u` has distributional derivative `Du` on `Ω` and every point of a measurable set `E ⊆ Ω`
has two distinct coordinates constrained to Lebesgue-null sets, then `Du.variation E = 0`. -/
theorem HasDistributionalDeriv.variation_eq_zero_of_two_null_coords
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {Du : VectorMeasure Ω (Matrix (Fin N) (Fin n) ℝ)}
    (h : HasDistributionalDeriv Ω u Du)
    {E : Set Ω} (hE : MeasurableSet E)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    {A B : Set ℝ} (hA : volume A = 0) (hB : volume B = 0)
    (hEA : ∀ x ∈ E, x.1 i₀ ∈ A) (hEB : ∀ x ∈ E, x.1 i₁ ∈ B) :
    Du.variation E = 0 := by
  refine h.variation_eq_zero_of_forall_null_projection hE fun j ↦ ?_
  by_cases hj : i₀ = j
  · subst hj
    exact volume_orthogonalProjection_image_eq_zero_of_coord_null hne.symm hB
      (by rintro _ ⟨x, hx, rfl⟩; exact hEB x hx)
  · exact volume_orthogonalProjection_image_eq_zero_of_coord_null hj hA
      (by rintro _ ⟨x, hx, rfl⟩; exact hEA x hx)

/-- For `u ∈ BV(Ω; ℝᴺ)`, the total variation of `distributionalDeriv Ω u` vanishes on every
measurable set constrained to Lebesgue-null sets in two distinct coordinates. -/
theorem MemBVVec.distributionalDeriv_variation_eq_zero_of_two_null_coords
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    (hu : MemBVVec Ω u) {E : Set Ω} (hE : MeasurableSet E)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    {A B : Set ℝ} (hA : volume A = 0) (hB : volume B = 0)
    (hEA : ∀ x ∈ E, x.1 i₀ ∈ A) (hEB : ∀ x ∈ E, x.1 i₁ ∈ B) :
    (distributionalDeriv Ω u).variation E = 0 :=
  hu.hasDistributionalDeriv.variation_eq_zero_of_two_null_coords hE hne hA hB hEA hEB

/-- For `u ∈ BV(Ω; ℝⁿ)`, the total variation of `symmDeriv Ω u` vanishes on every measurable set
constrained to Lebesgue-null sets in two distinct coordinates. -/
theorem MemBVVec.symmDeriv_variation_eq_zero_of_two_null_coords
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : MemBVVec Ω u) {E : Set Ω} (hE : MeasurableSet E)
    {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    {A B : Set ℝ} (hA : volume A = 0) (hB : volume B = 0)
    (hEA : ∀ x ∈ E, x.1 i₀ ∈ A) (hEB : ∀ x ∈ E, x.1 i₁ ∈ B) :
    (symmDeriv Ω u).variation E = 0 :=
  nonpos_iff_eq_zero.1
    ((symmDeriv_variation_le_distributionalDeriv_variation hu E).trans_eq
      (hu.distributionalDeriv_variation_eq_zero_of_two_null_coords hE hne hA hB hEA hEB))

end NullProjection

end MeasureTheory
