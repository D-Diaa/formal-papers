/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RadialNodalSchrodinger.Sobolev

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Orthogonal-Group Haar Averaging and Radial Orthogonality Density on `H^1_{0,rad}(B_ρ)`

This module establishes the radial orthogonality vanishing criterion on the radial Dirichlet
Sobolev space `PaperLib.RadialNodalSchrodinger.H10Radial ρ`: if `u ∈ H^1_{0,rad}(B_ρ)` satisfies
`∫_{B_ρ} f(‖x‖) u(x) dx = 0` for every continuous profile `f : ℝ → ℝ`, then `u = 0`.

## Mathematical overview

Let `G = unitary (ℝ³ →L[ℝ] ℝ³)` be the compact orthogonal group of Euclidean 3-space equipped with
its normalized left-invariant Haar probability measure `μ_G`. Given any smooth compactly supported
test function `ψ ∈ C_c^∞(B_ρ)`, its `O(3)`-average `ψ̄(x) = ∫_G ψ(g⁻¹ x) dμ_G(g)` is continuous,
`O(3)`-invariant, and therefore radial (`ψ̄(x) = f(‖x‖)` for `f(r) = ψ̄(r e₀)` by Householder sphere
transitivity). By Fubini's theorem, Lebesgue invariance under linear isometries, and the
`O(3)`-invariance of `u ∈ H^1_{0,rad}(B_ρ)`,

`∫_{B_ρ} ψ(x) u(x) dx = ∫_G ∫_{B_ρ} ψ(g⁻¹ x) u(x) dx dμ_G(g) = ∫_{B_ρ} f(‖x‖) u(x) dx = 0`,

so distributional vanishing on `B_ρ` implies `u = 0` in `H^1_{0,rad}(B_ρ)`.

## Main results

- `PaperLib.RadialNodalSchrodinger.H10Radial.valueL_comp_linearIsometryEquiv_ae`:
  almost-everywhere invariance of `H10Radial.valueL ρ u` under `O(3)` on `B_ρ`.
- `PaperLib.RadialNodalSchrodinger.H10Radial.setIntegral_mul_valueL_eq_radialAverage`:
  Haar-averaging identity expressing `∫_{B_ρ} ψ(x) u(x) dx` as `∫_{B_ρ} f(‖x‖) u(x) dx` for a
  continuous profile `f : ℝ → ℝ`.
- `PaperLib.RadialNodalSchrodinger.H10Radial.eq_zero_of_setIntegral_radial_mul_eq_zero`: radial
  orthogonality vanishing criterion on `H10Radial ρ`.

## References

* [W. Rudin, *Functional analysis*][rudin1991] (1991), 2nd ed., New York, NY: McGraw-Hill,
  Ch. 5 & Ch. 6, ISBN 0-07-054236-8, Zbl 0867.46001.
* [M. E. Taylor, *Partial differential equations I. Basic theory*][taylorPDE1] (2011), 2nd ed.,
  Springer, New York, Ch. 3 & Ch. 4, doi:10.1007/978-1-4419-7055-8, ISBN 978-1-4419-7054-1,
  MR2744150.

## Tags

Haar measure, orthogonal group, radial symmetry, Sobolev space, density
-/

public section

noncomputable section

open Bornology Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace PaperLib.RadialNodalSchrodinger

section OrthogonalHaarAveraging

private abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)

private abbrev OrthoGroup3 := unitary (Euclid3 →L[ℝ] Euclid3)

private instance instContinuousStarCLMEuclid3 : ContinuousStar (Euclid3 →L[ℝ] Euclid3) :=
  ⟨(ContinuousLinearMap.adjoint :
    (Euclid3 →L[ℝ] Euclid3) ≃ₗᵢ⋆[ℝ] (Euclid3 →L[ℝ] Euclid3)).continuous⟩

private instance instCompactSpaceOrthoGroup3 : CompactSpace OrthoGroup3 := by
  refine isCompact_iff_compactSpace.mp ?_
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_unitary, ?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun u hu ↦ ?_⟩
  exact ContinuousLinearMap.opNorm_le_bound u zero_le_one fun x ↦ by
    rw [u.norm_map_of_mem_unitary hu x, one_mul]

private def orthoGroupPositiveCompacts3 : PositiveCompacts OrthoGroup3 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

private def orthoHaarMeasure3 : Measure OrthoGroup3 :=
  Measure.haarMeasure orthoGroupPositiveCompacts3

private instance instIsMulLeftInvariantOrthoHaar3 : Measure.IsMulLeftInvariant orthoHaarMeasure3 :=
  Measure.isMulLeftInvariant_haarMeasure orthoGroupPositiveCompacts3

private instance instIsProbabilityMeasureOrthoHaar3 : IsProbabilityMeasure orthoHaarMeasure3 :=
  ⟨Measure.haarMeasure_self⟩

private lemma continuous_orthoInvAct3 :
    Continuous (fun p : Euclid3 × OrthoGroup3 ↦
      ((p.2⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) p.1) :=
  isBoundedBilinearMap_apply.continuous.comp
    ((continuous_subtype_val.comp (continuous_inv.comp continuous_snd)).prodMk continuous_fst)

private def orthoAverage3 (ψ : Euclid3 → ℝ) (x : Euclid3) : ℝ :=
  ∫ g : OrthoGroup3, ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x) ∂orthoHaarMeasure3

private lemma continuous_orthoAverage3 {ψ : Euclid3 → ℝ} (hψ : Continuous ψ) :
    Continuous (orthoAverage3 ψ) := by
  have hcomp : Continuous (Function.uncurry fun (x : Euclid3) (g : OrthoGroup3) ↦
      ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x)) :=
    hψ.comp continuous_orthoInvAct3
  have hparam := continuous_parametric_integral_of_continuous (μ := orthoHaarMeasure3) hcomp
    (isCompact_univ : IsCompact (Set.univ : Set OrthoGroup3))
  unfold orthoAverage3
  simpa only [Measure.restrict_univ] using hparam

private lemma orthoAverage3_apply_unitary (ψ : Euclid3 → ℝ) (h : OrthoGroup3) (x : Euclid3) :
    orthoAverage3 ψ ((h : Euclid3 →L[ℝ] Euclid3) x) = orthoAverage3 ψ x := by
  unfold orthoAverage3
  have hcongr : (fun g : OrthoGroup3 ↦
      ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) ((h : Euclid3 →L[ℝ] Euclid3) x))) =
      fun g : OrthoGroup3 ↦
        ψ ((((h⁻¹ * g)⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x) := by
    ext g
    congr 1
    calc ((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) ((h : Euclid3 →L[ℝ] Euclid3) x)
        = (((g⁻¹ * h : OrthoGroup3)) : Euclid3 →L[ℝ] Euclid3) x := rfl
      _ = ((((h⁻¹ * g)⁻¹ : OrthoGroup3)) : Euclid3 →L[ℝ] Euclid3) x := by
          rw [mul_inv_rev, inv_inv]
  rw [hcongr]
  exact integral_mul_left_eq_self
    (fun g : OrthoGroup3 ↦ ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x)) h⁻¹

private lemma orthoAverage3_eq_radialProfile (ψ : Euclid3 → ℝ) (x : Euclid3) :
    orthoAverage3 ψ x = orthoAverage3 ψ (‖x‖ • EuclideanSpace.single 0 (1 : ℝ)) := by
  let e₀ : Euclid3 := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm : ‖x‖ = ‖‖x‖ • e₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₀, mul_one]
  let T : Euclid3 ≃ₗᵢ[ℝ] Euclid3 := Submodule.reflection (ℝ ∙ (x - ‖x‖ • e₀))ᗮ
  have hTx : T x = ‖x‖ • e₀ := Submodule.reflection_sub hnorm
  let h : OrthoGroup3 := Unitary.linearIsometryEquiv.symm T
  have hhx : ((h : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x = ‖x‖ • e₀ := by
    have hcoe :=
      congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L x)
        (Unitary.coe_symm_linearIsometryEquiv_apply T)
    exact hcoe.trans hTx
  rw [← hhx, orthoAverage3_apply_unitary]

/-- Almost-everywhere invariance of `H10Radial.valueL ρ u` on `B_ρ` under any linear isometry of
`ℝ³`. -/
theorem H10Radial.valueL_comp_linearIsometryEquiv_ae {ρ : ℝ} (u : H10Radial ρ)
    (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (fun x ↦ (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) (T x)) =ᵐ[
        volume.restrict (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3)))]
      (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) := by
  have hcomp := value_w1p0CompO3_ae ρ T (H10Radial.toW1p0L ρ u)
  rw [H10Radial.w1p0CompO3_toW1p0L u T, ← H10Radial.valueL_apply] at hcomp
  exact hcomp.symm

/-- For every bounded continuous function `ψ : ℝ³ → ℝ` and every `u ∈ H^1_{0,rad}(B_ρ)`, there
exists a continuous one-dimensional profile `f : ℝ → ℝ` such that
`∫_{B_ρ} ψ(x) u(x) dx = ∫_{B_ρ} f(‖x‖) u(x) dx`. -/
theorem H10Radial.setIntegral_mul_valueL_eq_radialAverage {ρ : ℝ} (u : H10Radial ρ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℝ} (hψ_cont : Continuous ψ)
    {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) :
    ∃ f : ℝ → ℝ, Continuous f ∧
      (∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
          ψ x * (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) x) =
        ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
          f ‖x‖ * (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  let B : Set Euclid3 := (ballOpens3 ρ : Set Euclid3)
  let μB : Measure Euclid3 := volume.restrict B
  let v : Euclid3 → ℝ := H10Radial.valueL ρ u
  have : IsFiniteMeasure μB := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (ballOpens3 ρ : Set Euclid3) < (∞ : ℝ≥0∞)
    rw [coe_ballOpens3]
    exact measure_ball_lt_top⟩
  have hv_int : Integrable v μB :=
    (Lp.memLp (H10Radial.valueL ρ u)).integrable one_le_two
  let e₀ : Euclid3 := EuclideanSpace.single 0 (1 : ℝ)
  let f : ℝ → ℝ := fun r ↦ orthoAverage3 ψ (r • e₀)
  have hf_cont : Continuous f :=
    (continuous_orthoAverage3 hψ_cont).comp (continuous_id.smul continuous_const)
  refine ⟨f, hf_cont, ?_⟩
  let F : Euclid3 → OrthoGroup3 → ℝ := fun x g ↦
    ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x) * v x
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μB.prod orthoHaarMeasure3) :=
    (hψ_cont.comp continuous_orthoInvAct3).aestronglyMeasurable.mul hv_int.1.comp_fst
  have hF_int : Integrable (Function.uncurry F) (μB.prod orthoHaarMeasure3) := by
    refine ((hv_int.norm.const_mul (max M 0)).comp_fst orthoHaarMeasure3).mono' hF_meas ?_
    filter_upwards with p
    rw [Function.uncurry_apply_pair, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left M 0)) (norm_nonneg _)
  have hinner : ∀ g : OrthoGroup3,
      (∫ x, F x g ∂μB) = ∫ y, ψ y * v y ∂μB := by
    intro g
    let T : Euclid3 ≃ₗᵢ[ℝ] Euclid3 := Unitary.linearIsometryEquiv g⁻¹
    have hT_apply : ∀ x : Euclid3, ((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x = T x :=
      fun x ↦ (congrArg (fun L : Euclid3 →L[ℝ] Euclid3 ↦ L x)
        (Unitary.coe_linearIsometryEquiv_apply g⁻¹)).symm
    have hae : (fun x ↦ F x g) =ᵐ[μB] fun x ↦ ψ (T x) * v (T x) := by
      filter_upwards [H10Radial.valueL_comp_linearIsometryEquiv_ae u T] with x hx
      change v (T x) = v x at hx
      change ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x) * v x = ψ (T x) * v (T x)
      rw [hT_apply x, hx]
    have hpre : T ⁻¹' B = B := by
      ext x
      simp [B]
    calc (∫ x, F x g ∂μB)
        = ∫ x in B, (fun y ↦ ψ y * v y) (T x) := integral_congr_ae hae
      _ = ∫ x in T ⁻¹' B, (fun y ↦ ψ y * v y) (T x) := by rw [hpre]
      _ = ∫ y in B, ψ y * v y :=
          T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
            (fun y ↦ ψ y * v y) B
  calc (∫ y, ψ y * v y ∂μB)
      = ∫ _ : OrthoGroup3, (∫ y, ψ y * v y ∂μB) ∂orthoHaarMeasure3 := by
          rw [integral_const, probReal_univ, one_smul]
    _ = ∫ g : OrthoGroup3, (∫ x, F x g ∂μB) ∂orthoHaarMeasure3 :=
          integral_congr_ae (Eventually.of_forall fun g ↦ (hinner g).symm)
    _ = ∫ x, (∫ g : OrthoGroup3, F x g ∂orthoHaarMeasure3) ∂μB :=
          (integral_integral_swap hF_int).symm
    _ = ∫ x, f ‖x‖ * v x ∂μB := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          change (∫ g : OrthoGroup3,
              ψ (((g⁻¹ : OrthoGroup3) : Euclid3 →L[ℝ] Euclid3) x) * v x ∂orthoHaarMeasure3) =
            orthoAverage3 ψ (‖x‖ • e₀) * v x
          rw [integral_mul_const]
          exact congrArg (· * v x) (orthoAverage3_eq_radialProfile ψ x)

/-- **Radial Orthogonality Density Criterion on `H^1_{0,rad}(B_ρ)`**: if `u ∈ H^1_{0,rad}(B_ρ)`
has zero integral on `B_ρ` against `f(‖x‖)` for every continuous function `f : ℝ → ℝ`, then
`u = 0`. -/
theorem H10Radial.eq_zero_of_setIntegral_radial_mul_eq_zero {ρ : ℝ} {u : H10Radial ρ}
    (horth : ∀ f : ℝ → ℝ, Continuous f →
      ∫ x in (ballOpens3 ρ : Set (EuclideanSpace ℝ (Fin 3))),
        f ‖x‖ * (H10Radial.valueL ρ u : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0) :
    u = 0 := by
  let B : Set Euclid3 := (ballOpens3 ρ : Set Euclid3)
  let v : Euclid3 → ℝ := H10Radial.valueL ρ u
  have : IsFiniteMeasure (volume.restrict B) := ⟨by
    rw [Measure.restrict_apply_univ]
    change volume (ballOpens3 ρ : Set Euclid3) < (∞ : ℝ≥0∞)
    rw [coe_ballOpens3]
    exact measure_ball_lt_top⟩
  have hv_int : IntegrableOn v B volume :=
    (Lp.memLp (H10Radial.valueL ρ u)).integrable one_le_two
  have hB_open : IsOpen B := by
    rw [show B = Metric.ball 0 ρ from coe_ballOpens3 ρ]
    exact Metric.isOpen_ball
  have hae : ∀ᵐ x ∂volume, x ∈ B → v x = 0 := by
    refine hB_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hv_int.locallyIntegrableOn
      fun ψ hψ_smooth hψ_supp hψ_sub ↦ ?_
    obtain ⟨M, hM⟩ := hψ_supp.exists_bound_of_continuous hψ_smooth.continuous
    obtain ⟨f, hf_cont, havg⟩ :=
      H10Radial.setIntegral_mul_valueL_eq_radialAverage u hψ_smooth.continuous hM
    have hset : (∫ x, ψ x • v x) = ∫ x in B, ψ x * v x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      have hψ0 : ψ x = 0 := by
        rw [← Function.notMem_support]
        exact fun hxs ↦ hx (hψ_sub (subset_tsupport ψ hxs))
      simp [hψ0]
    rw [hset, havg, horth f hf_cont]
  have hae_B : v =ᵐ[volume.restrict B] 0 := by
    refine (ae_restrict_iff' hB_open.measurableSet).mpr ?_
    filter_upwards [hae] with x hx hmem
    exact hx hmem
  have hval0 : H10Radial.valueL ρ u = 0 :=
    Lp.ext_iff.mpr (hae_B.trans (Lp.coeFn_zero ℝ 2 (volume.restrict B)).symm)
  exact H10Radial.ext_valueL (by rw [hval0, map_zero])

end OrthogonalHaarAveraging

end PaperLib.RadialNodalSchrodinger
