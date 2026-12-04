/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TorusFreqApprox
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.FunctionalSpaces.SobolevInequality
import PaperLib.Analysis.Sobolev.SobolevPoincare
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.RieszTransform.Basic

/-!
# Product-Measure $L^q$ Tonelli Bounds, Schwartz--Sobolev Inequalities, and Weak Derivative Lifts

This module establishes (under standard Lean axioms) general product-measure $L^q$ slice
identities, Euclidean Schwartz-space Riesz, directional-derivative interpolation,
Gagliardo--Nirenberg--Sobolev, and Poincaré--Wirtinger ball inequalities, together with slicewise
weak spatial derivative lifts on $\mathbb{T}_{\mathcal{T}} \times \mathbb{R}^3$:

1. **Product-measure $L^q$ Tonelli identities and mixed Bochner--Lebesgue bounds**:
   `PaperLib.Analysis.StokesOseenExterior.eLpNorm_prod_eq_lintegral_slice`,
   `PaperLib.Analysis.StokesOseenExterior.eLpNorm_prod_restrict_univ_eq_lintegral_slice`,
   `PaperLib.Analysis.StokesOseenExterior.eLpNorm_prod_le_of_slice_le`,
   `PaperLib.Analysis.StokesOseenExterior.eLpNorm_prod_restrict_univ_le_of_slice_le`,
   `PaperLib.Analysis.StokesOseenExterior.aestronglyMeasurable_slice_lpNorm`,
   `PaperLib.Analysis.StokesOseenExterior.memLp_and_lpNorm_slice_eq`,
   `PaperLib.Analysis.StokesOseenExterior.memLp_slice_lpNorm_and_le_of_slice_le`, and
   `PaperLib.Analysis.StokesOseenExterior.memMixedTorusSpaceLp_and_norm_le_of_slice_le`.
2. **Riesz double-transform $L^q$ bound on $\mathcal{S}(E; F)$**:
   `PaperLib.Analysis.StokesOseenExterior.exists_riesz_double_bound_schwartz` via
   `TauCeti.rieszTransform`.
3. **One-dimensional interpolation bound on $\mathcal{S}(E; F)$**:
   `PaperLib.Analysis.StokesOseenExterior.eLpNorm_lineDerivOp_le_schwartz`,
   $\|\partial_e \varphi\|_{L^q(\mu)} \le 2 \|\varphi\|_{L^q(\mu)} +
   \|\partial_e^2 \varphi\|_{L^q(\mu)}$ for $q > 1$.
4. **Gagliardo--Nirenberg--Sobolev inequality on $\mathcal{S}(E; F)$**:
   `PaperLib.Analysis.StokesOseenExterior.exists_gns_schwartz` for $1 \le r < \dim_{\mathbb{R}} E$.
5. **Poincaré--Wirtinger and Hölder ball bounds**:
   `PaperLib.Analysis.StokesOseenExterior.exists_poincare_ball_le` and
   `PaperLib.Analysis.StokesOseenExterior.eLpNorm_restrict_le_of_exponent_le`.
6. **Schwartz and slicewise weak spatial derivative lifts**:
   `PaperLib.Analysis.StokesOseenExterior.hasComplexMultiIndexWeakDeriv_lineDerivOp`,
   `PaperLib.Analysis.StokesOseenExterior.hasComplexMultiIndexWeakDeriv_lineDerivOp_two`,
   `PaperLib.Analysis.StokesOseenExterior.hasComplexMultiIndexWeakDeriv_sub_const`, and
   `PaperLib.Analysis.StokesOseenExterior.hasSpaceTimeSpatialWeakDeriv_of_slicewise`.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer, 2011, DOI: 10.1007/978-0-387-09620-9.
* L. Grafakos, *Modern Fourier Analysis*, Graduate Texts in Mathematics 250, Springer, 2014,
  DOI: 10.1007/978-1-4939-1230-8.
* M. Kyed, *Maximal Regularity of the Time-Periodic Linearized Navier--Stokes System*,
  J. Math. Fluid Mech. 16 (2014), 523--538, DOI: 10.1007/s00021-014-0169-2.
-/

public section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter MeasureTheory Metric Set FourierTransform TauCeti.PDE
open scoped ContDiff ENNReal NNReal Topology SchwartzMap LineDeriv RealInnerProductSpace

/-! ### Slice-to-Product $L^q$ and Mixed Norm Inequalities -/

section SliceToProduct

/-- Product-measure Tonelli identity for `eLpNorm` on `μ.prod ν` for any $0 < q < \infty$. -/
theorem eLpNorm_prod_eq_lintegral_slice {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β)
    [SFinite ν] {q : ℝ} (hq : 0 < q) {f : α × β → E}
    (hf : AEStronglyMeasurable f (μ.prod ν)) :
    eLpNorm f (ENNReal.ofReal q) (μ.prod ν) =
      (∫⁻ t : α, eLpNorm (fun x : β ↦ f (t, x)) (ENNReal.ofReal q) ν ^ q ∂μ) ^ (1 / q) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf, ENNReal.toReal_ofReal hq.le]
  congr 1
  rw [lintegral_prod _ (hf.eNorm.pow_const q)]
  refine lintegral_congr_ae (hf.prodMk_left.mono fun t ht ↦ ?_)
  dsimp only
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop ht, ENNReal.toReal_ofReal hq.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- Product-measure Tonelli identity for `eLpNorm` restricted to `Set.univ ×ˢ s`. -/
theorem eLpNorm_prod_restrict_univ_eq_lintegral_slice {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β)
    [SFinite μ] [SFinite ν] {q : ℝ} (hq : 0 < q) (s : Set β) {f : α × β → E}
    (hf : AEStronglyMeasurable f ((μ.prod ν).restrict (Set.univ ×ˢ s))) :
    eLpNorm f (ENNReal.ofReal q) ((μ.prod ν).restrict (Set.univ ×ˢ s)) =
      (∫⁻ t : α,
        eLpNorm (fun x : β ↦ f (t, x)) (ENNReal.ofReal q) (ν.restrict s) ^ q ∂μ) ^
        (1 / q) := by
  have hprod : (μ.prod ν).restrict (Set.univ ×ˢ s) = μ.prod (ν.restrict s) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod] at hf ⊢
  exact eLpNorm_prod_eq_lintegral_slice μ (ν.restrict s) hq hf

/-- Integrating a uniform slicewise $L^q(\nu_2) \to L^q(\nu_1)$ bound over $\mu$ yields the
corresponding product-measure $L^q$ bound on `μ.prod ν₁`. -/
theorem eLpNorm_prod_le_of_slice_le {α β₁ β₂ E₁ E₂ : Type*} [MeasurableSpace α]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (μ : Measure α) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SFinite ν₁] [SFinite ν₂] {q C : ℝ} (hq : 0 < q)
    {f : α × β₁ → E₁} {g : α × β₂ → E₂}
    (hf : AEStronglyMeasurable f (μ.prod ν₁))
    (hg : AEStronglyMeasurable g (μ.prod ν₂))
    (hslice : ∀ᵐ t : α ∂μ,
      eLpNorm (fun x : β₁ ↦ f (t, x)) (ENNReal.ofReal q) ν₁ ≤
        ENNReal.ofReal C * eLpNorm (fun x : β₂ ↦ g (t, x)) (ENNReal.ofReal q) ν₂) :
    eLpNorm f (ENNReal.ofReal q) (μ.prod ν₁) ≤
      ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) (μ.prod ν₂) := by
  rw [eLpNorm_prod_eq_lintegral_slice μ ν₁ hq hf, eLpNorm_prod_eq_lintegral_slice μ ν₂ hq hg]
  have hlint : ∫⁻ t : α, eLpNorm (fun x : β₁ ↦ f (t, x)) (ENNReal.ofReal q) ν₁ ^ q ∂μ ≤
      ENNReal.ofReal C ^ q *
        ∫⁻ t : α, eLpNorm (fun x : β₂ ↦ g (t, x)) (ENNReal.ofReal q) ν₂ ^ q ∂μ := by
    rw [← lintegral_const_mul']
    · refine lintegral_mono_ae (hslice.mono fun t ht ↦ ?_)
      calc eLpNorm (fun x ↦ f (t, x)) (ENNReal.ofReal q) ν₁ ^ q
          ≤ (ENNReal.ofReal C *
              eLpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) ν₂) ^ q :=
            ENNReal.rpow_le_rpow ht hq.le
        _ = ENNReal.ofReal C ^ q *
              eLpNorm (fun x ↦ g (t, x)) (ENNReal.ofReal q) ν₂ ^ q :=
            ENNReal.mul_rpow_of_nonneg _ _ hq.le
    · exact ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  calc (∫⁻ t : α, eLpNorm (fun x : β₁ ↦ f (t, x)) (ENNReal.ofReal q) ν₁ ^ q ∂μ) ^ (1 / q)
      ≤ (ENNReal.ofReal C ^ q *
          ∫⁻ t : α, eLpNorm (fun x : β₂ ↦ g (t, x)) (ENNReal.ofReal q) ν₂ ^ q ∂μ) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = (ENNReal.ofReal C ^ q) ^ (1 / q) *
          (∫⁻ t : α, eLpNorm (fun x : β₂ ↦ g (t, x)) (ENNReal.ofReal q) ν₂ ^ q ∂μ) ^ (1 / q) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal C *
          (∫⁻ t : α, eLpNorm (fun x : β₂ ↦ g (t, x)) (ENNReal.ofReal q) ν₂ ^ q ∂μ) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- Integrating a uniform slicewise bound on `ν₁.restrict s` against `ν₂` over `μ` yields the
corresponding bound on `(μ.prod ν₁).restrict (Set.univ ×ˢ s)`. -/
theorem eLpNorm_prod_restrict_univ_le_of_slice_le {α β₁ β₂ E₁ E₂ : Type*} [MeasurableSpace α]
    [MeasurableSpace β₁] [MeasurableSpace β₂]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (μ : Measure α) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SFinite μ] [SFinite ν₁] [SFinite ν₂] {q C : ℝ} (hq : 0 < q) (s : Set β₁)
    {f : α × β₁ → E₁} {g : α × β₂ → E₂}
    (hf : AEStronglyMeasurable f ((μ.prod ν₁).restrict (Set.univ ×ˢ s)))
    (hg : AEStronglyMeasurable g (μ.prod ν₂))
    (hslice : ∀ᵐ t : α ∂μ,
      eLpNorm (fun x : β₁ ↦ f (t, x)) (ENNReal.ofReal q) (ν₁.restrict s) ≤
        ENNReal.ofReal C * eLpNorm (fun x : β₂ ↦ g (t, x)) (ENNReal.ofReal q) ν₂) :
    eLpNorm f (ENNReal.ofReal q) ((μ.prod ν₁).restrict (Set.univ ×ˢ s)) ≤
      ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal q) (μ.prod ν₂) := by
  have hprod : (μ.prod ν₁).restrict (Set.univ ×ˢ s) = μ.prod (ν₁.restrict s) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod] at hf ⊢
  exact eLpNorm_prod_le_of_slice_le μ (ν₁.restrict s) ν₂ hq hf hg hslice

/-- For $0 < r < \infty$, the slicewise $L^r(\nu)$ norm of an a.e.-strongly-measurable function on
`μ.prod ν` is a.e.-strongly-measurable with respect to `μ`. -/
theorem aestronglyMeasurable_slice_lpNorm {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β)
    [SFinite ν] {r : ℝ} (hr : 0 < r) {w : α × β → E}
    (hw : AEStronglyMeasurable w (μ.prod ν)) :
    AEStronglyMeasurable (fun t : α ↦ lpNorm (fun x : β ↦ w (t, x)) (ENNReal.ofReal r) ν) μ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hrtop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm : AEMeasurable (fun t : α ↦ ∫⁻ x : β, ‖w (t, x)‖ₑ ^ r ∂ν) μ :=
    (hw.eNorm.pow_const r).lintegral_prod_right'
  have hmeas_rhs : AEStronglyMeasurable (fun t : α ↦
      ((∫⁻ x : β, ‖w (t, x)‖ₑ ^ r ∂ν) ^ (1 / r)).toReal) μ :=
    ((hm.pow_const (1 / r)).ennreal_toReal).aestronglyMeasurable
  refine hmeas_rhs.congr (hw.prodMk_left.mono fun t ht ↦ ?_)
  dsimp only
  rw [← toReal_eLpNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrtop ht,
    ENNReal.toReal_ofReal hr.le]

/-- For $0 < q < \infty$ and $v \in L^q(\mu \otimes \nu)$, the slicewise $L^q(\nu)$ norm belongs
to $L^q(\mu)$ and its $L^q(\mu)$ norm equals $\|v\|_{L^q(\mu \otimes \nu)}$. -/
theorem memLp_and_lpNorm_slice_eq {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {q : ℝ} (hq : 0 < q) {v : α × β → E} (hv : MemLp v (ENNReal.ofReal q) (μ.prod ν)) :
    (∀ᵐ t : α ∂μ, MemLp (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν) ∧
      MemLp (fun t : α ↦ lpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν)
        (ENNReal.ofReal q) μ ∧
      lpNorm (fun t : α ↦ lpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν)
        (ENNReal.ofReal q) μ =
        lpNorm v (ENNReal.ofReal q) (μ.prod ν) := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlt : eLpNorm v (ENNReal.ofReal q) (μ.prod ν) < ⊤ := hv.eLpNorm_lt_top
  have hlint_lt : ∫⁻ t : α, eLpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν ^ q ∂μ < ⊤ := by
    rw [eLpNorm_prod_eq_lintegral_slice μ ν hq hv.aestronglyMeasurable] at hlt
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos (by positivity)] at hlt
    exact lt_irrefl ⊤ hlt
  have hae_meas : ∀ᵐ t : α ∂μ, AEStronglyMeasurable (fun x : β ↦ v (t, x)) ν :=
    hv.aestronglyMeasurable.prodMk_left
  have hlint_eq : ∫⁻ t : α, ∫⁻ y : β, ‖v (t, y)‖ₑ ^ q ∂ν ∂μ =
      ∫⁻ t : α, eLpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν ^ q ∂μ := by
    refine lintegral_congr_ae (hae_meas.mono fun t ht ↦ ?_)
    dsimp only
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop ht, ENNReal.toReal_ofReal hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  have hae_fin : ∀ᵐ t : α ∂μ, eLpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν < ⊤ := by
    have hlt_lint := ae_lt_top' ((hv.aestronglyMeasurable.eNorm.pow_const q).lintegral_prod_right'
      (μ := μ) (ν := ν)) (hlint_eq.trans_lt hlint_lt).ne
    filter_upwards [hae_meas, hlt_lint] with t hm ht
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    have hpow : eLpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν ^ q = ⊤ := by
      rw [htop, ENNReal.top_rpow_of_pos hq]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm, ENNReal.toReal_ofReal hq.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one] at hpow
    exact ht.ne hpow
  have hslice_meas := aestronglyMeasurable_slice_lpNorm μ ν hq hv.aestronglyMeasurable
  have heLp_eq : eLpNorm (fun t : α ↦ lpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν)
        (ENNReal.ofReal q) μ =
      eLpNorm v (ENNReal.ofReal q) (μ.prod ν) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hslice_meas, ENNReal.toReal_ofReal hq.le,
      eLpNorm_prod_eq_lintegral_slice μ ν hq hv.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (hae_fin.mono fun t ht ↦ ?_)
    dsimp only
    rw [← toReal_eLpNorm, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ht.ne]
  have hmem_slice : MemLp (fun t : α ↦ lpNorm (fun x : β ↦ v (t, x)) (ENNReal.ofReal q) ν)
      (ENNReal.ofReal q) μ := by
    change eLpNorm _ _ _ < ⊤
    rw [heLp_eq]
    exact hv.eLpNorm_lt_top
  refine ⟨hae_fin, hmem_slice, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, heLp_eq]

/-- Slicewise $L^r(\nu_1)$ control by a function $v \in L^q(\mu \otimes \nu_2)$ implies mixed
$L^q(\mu; L^r(\nu_1))$ membership and norm bound. -/
theorem memLp_slice_lpNorm_and_le_of_slice_le {α β₁ β₂ E₁ E₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace β₁] [MeasurableSpace β₂]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (μ : Measure α) (ν₁ : Measure β₁) (ν₂ : Measure β₂)
    [SFinite ν₁] [SFinite ν₂]
    {q r C : ℝ} (hq : 0 < q) (hr : 0 < r) (hC : 0 ≤ C)
    {w : α × β₁ → E₁} {v : α × β₂ → E₂}
    (hw : AEStronglyMeasurable w (μ.prod ν₁))
    (hv : MemLp v (ENNReal.ofReal q) (μ.prod ν₂))
    (hslice : ∀ᵐ t : α ∂μ,
      MemLp (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁ ∧
      lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁ ≤
        C * lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) :
    (∀ᵐ t : α ∂μ, MemLp (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁) ∧
      MemLp (fun t : α ↦ lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁)
        (ENNReal.ofReal q) μ ∧
      lpNorm (fun t : α ↦ lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁)
        (ENNReal.ofReal q) μ ≤
        C * lpNorm v (ENNReal.ofReal q) (μ.prod ν₂) := by
  obtain ⟨_, hv_slice_mem, hv_slice_eq⟩ := memLp_and_lpNorm_slice_eq μ ν₂ hq hv
  have hw_slice_meas := aestronglyMeasurable_slice_lpNorm μ ν₁ hr hw
  have hle_ae : ∀ᵐ t : α ∂μ,
      ‖lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁‖ ≤
        ‖C * lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂‖ := by
    filter_upwards [hslice] with t ht
    rw [Real.norm_of_nonneg lpNorm_nonneg,
      Real.norm_of_nonneg (mul_nonneg hC lpNorm_nonneg)]
    exact ht.2
  have hw_mem_t : MemLp (fun t : α ↦
        lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁) (ENNReal.ofReal q) μ :=
    (hv_slice_mem.const_mul C).mono hw_slice_meas hle_ae
  refine ⟨hslice.mono fun _ ht ↦ ht.1, hw_mem_t, ?_⟩
  rw [← hv_slice_eq, ← toReal_eLpNorm, ← toReal_eLpNorm]
  have heLp_le : eLpNorm (fun t : α ↦
        lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁) (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal C * eLpNorm (fun t : α ↦
        lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) (ENNReal.ofReal q) μ := by
    calc eLpNorm (fun t : α ↦
            lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁) (ENNReal.ofReal q) μ
        ≤ eLpNorm (fun t : α ↦
            C * lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) (ENNReal.ofReal q) μ :=
          eLpNorm_mono_ae hw_slice_meas hle_ae
      _ = ENNReal.ofReal C * eLpNorm (fun t : α ↦
            lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) (ENNReal.ofReal q) μ := by
          rw [show (fun t : α ↦ C * lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) =
              C • (fun t : α ↦ lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) from rfl,
            eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]
  have hfin : ENNReal.ofReal C * eLpNorm (fun t : α ↦
      lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) (ENNReal.ofReal q) μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv_slice_mem.eLpNorm_lt_top.ne
  calc (eLpNorm (fun t : α ↦
          lpNorm (fun x : β₁ ↦ w (t, x)) (ENNReal.ofReal r) ν₁) (ENNReal.ofReal q) μ).toReal
      ≤ (ENNReal.ofReal C * eLpNorm (fun t : α ↦
          lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) (ENNReal.ofReal q) μ).toReal :=
        ENNReal.toReal_mono hfin heLp_le
    _ = C * (eLpNorm (fun t : α ↦
          lpNorm (fun x : β₂ ↦ v (t, x)) (ENNReal.ofReal q) ν₂) (ENNReal.ofReal q) μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]

/-- Slicewise $L^r(\mathbb{R}^3)$ control by a function $v \in L^q(\mathbb{T}_{\mathcal{T}} \times
\mathbb{R}^3)$ implies mixed Bochner--Lebesgue membership $w \in L^q(\mathbb{T}_{\mathcal{T}};
L^r(\mathbb{R}^3))$ with the corresponding `mixedTorusSpaceLpNorm` bound. -/
theorem memMixedTorusSpaceLp_and_norm_le_of_slice_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] (T : ℝ) [Fact (0 < T)] {q r C : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hC : 0 ≤ C) {w : AddCircle T × Euclid3 → E₁} {v : AddCircle T × Euclid3 → E₂}
    (hw : AEStronglyMeasurable w (torusSpaceMeasure T))
    (hv : MemLp v (ENNReal.ofReal q) (torusSpaceMeasure T))
    (hslice : ∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
      MemLp (fun x : Euclid3 ↦ w (t, x)) (ENNReal.ofReal r) volume ∧
      lpNorm (fun x : Euclid3 ↦ w (t, x)) (ENNReal.ofReal r) volume ≤
        C * lpNorm (fun x : Euclid3 ↦ v (t, x)) (ENNReal.ofReal q) volume) :
    MemMixedTorusSpaceLp T q r w ∧
      mixedTorusSpaceLpNorm T q r w ≤
        C * lpNorm v (ENNReal.ofReal q) (torusSpaceMeasure T) := by
  rw [torusSpaceMeasure_def] at hw hv
  obtain ⟨hmem_ae, hmem_t, hnorm⟩ :=
    memLp_slice_lpNorm_and_le_of_slice_le (@AddCircle.haarAddCircle T _) volume volume
      hq hr hC hw hv hslice
  rw [← torusSpaceMeasure_def] at hw hnorm
  exact ⟨⟨hw, hmem_ae, hmem_t⟩, by simpa only [mixedTorusSpaceLpNorm_def] using hnorm⟩

end SliceToProduct

/-! ### Riesz Double-Transform $L^q$ Bound on $\mathcal{S}(E; F)$ -/

section RieszDoubleBound

/-- **Riesz double-transform $L^q(E; F)$ bound on Schwartz space**: for $1 < q < \infty$, there
exists $C_R(q) \ge 0$ such that for all $v, w \in E$ with $\|v\| \le 1$, $\|w\| \le 1$ and all
$\varphi, \psi \in \mathcal{S}(E; F)$ satisfying
$\varphi(\xi) = (\langle \xi, v \rangle \langle \xi, w \rangle / \|\xi\|^2) \psi(\xi)$ for all
$\xi \in E \setminus \{0\}$,
$\|\mathcal{F}^{-1} \varphi\|_{L^q} \le C_R(q) \|\mathcal{F}^{-1} \psi\|_{L^q}$. -/
theorem exists_riesz_double_bound_schwartz {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {q : ℝ} (hq : 1 < q) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ (v w : E) (φ ψ : 𝓢(E, F)),
        ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        (∀ ξ : E, ξ ≠ 0 → φ ξ = ((⟪ξ, v⟫ * ⟪ξ, w⟫ / ‖ξ‖ ^ 2 : ℝ) : ℂ) • ψ ξ) →
        eLpNorm (fun x : E ↦ (𝓕⁻ φ : 𝓢(E, F)) x) (ENNReal.ofReal q) volume ≤
          ENNReal.ofReal C_R *
            eLpNorm (fun x : E ↦ (𝓕⁻ ψ : 𝓢(E, F)) x) (ENNReal.ofReal q) volume := by
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hq
  obtain ⟨C, hC⟩ :=
    TauCeti.exists_eLpNorm_rieszTransform_le (E := E) (F := F) hp1 ENNReal.ofReal_ne_top
  refine ⟨(C : ℝ) ^ 2, sq_nonneg _, fun v w φ ψ hv hw hrel ↦ ?_⟩
  have hv_nn : (‖v‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hv
  have hw_nn : (‖w‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hw
  have hsym (ξ : E) :
      TauCeti.hessianSymbol v w ξ = ((⟪ξ, v⟫ * ⟪ξ, w⟫ / ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [TauCeti.hessianSymbol_apply]
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : E)
  let c₀ : ℝ := ⟪u₀, v⟫ * ⟪u₀, w⟫ / ‖u₀‖ ^ 2
  classical
  let m' : E → ℂ := fun ξ ↦ if ξ = 0 then (c₀ : ℂ) else TauCeti.hessianSymbol v w ξ
  have hm'_ae : (TauCeti.hessianSymbolLp v w : E → ℂ) =ᵐ[volume] m' := by
    refine (TauCeti.coeFn_hessianSymbolLp v w).trans ?_
    rw [EventuallyEq, ae_iff]
    have hsub : {ξ : E | ¬ TauCeti.hessianSymbol v w ξ = m' ξ} ⊆ {(0 : E)} := by
      intro ξ hξ
      by_contra hne
      have hξ0 : ξ ≠ 0 := by simpa using hne
      exact hξ <| by
        dsimp only [m']
        split_ifs with h
        · exact absurd h hξ0
        · rfl
    exact measure_mono_null hsub (measure_singleton (0 : E))
  set fφ : Lp F 2 (volume : Measure E) := (𝓕⁻ φ).toLp 2 (volume : Measure E)
  set fψ : Lp F 2 (volume : Measure E) := (𝓕⁻ ψ).toLp 2 (volume : Measure E)
  have htoLp : fφ = Lp.fourierMultiplierCLM F (TauCeti.hessianSymbolLp v w) fψ := by
    refine SchwartzMap.toLp_eq_fourierMultiplierCLM_of_fourier_eq_smul
      (m := TauCeti.hessianSymbolLp v w) hm'_ae (fun ξ ↦ ?_)
    rw [FourierTransform.fourier_fourierInv_eq, FourierTransform.fourier_fourierInv_eq]
    by_cases hξ : ξ = 0
    · subst hξ
      simp only [m', ↓reduceIte]
      let x : ℕ → E := fun n ↦ (1 / ((n : ℝ) + 1)) • u₀
      have hseq (n : ℕ) : φ (x n) = (c₀ : ℂ) • ψ (x n) := by
        have hc_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have hx_ne : x n ≠ 0 := smul_ne_zero hc_pos.ne' hu₀
        refine (hrel (x n) hx_ne).trans ?_
        congr 1
        dsimp only [x, c₀]
        rw [real_inner_smul_left, real_inner_smul_left, norm_smul,
          Real.norm_of_nonneg hc_pos.le, mul_pow]
        have hc_ne : 1 / ((n : ℝ) + 1) ≠ 0 := hc_pos.ne'
        have hu_ne : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
        field_simp [hc_ne, hu_ne]
      have htend_x : Tendsto x atTop (𝓝 (0 : E)) := by
        rw [← zero_smul ℝ u₀]
        exact tendsto_one_div_add_atTop_nhds_zero_nat.smul_const u₀
      exact tendsto_nhds_unique (φ.continuous.tendsto 0 |>.comp htend_x)
        (((continuous_const.smul ψ.continuous).tendsto 0 |>.comp htend_x).congr
          fun n ↦ (hseq n).symm)
    · dsimp only [m']
      split_ifs
      rw [hsym ξ]
      exact hrel ξ hξ
  set g : Lp F 2 (volume : Measure E) := TauCeti.rieszTransform F w fψ
  have hneg : fφ = -(TauCeti.rieszTransform F v g) := by
    rw [TauCeti.rieszTransform_rieszTransform_apply, neg_neg, htoLp]
  have h1 : eLpNorm (TauCeti.rieszTransform F v g) (ENNReal.ofReal q) volume ≤
      (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume := by
    refine (hC v g).trans ?_
    calc (C : ℝ≥0∞) * ‖v‖₊ * eLpNorm g (ENNReal.ofReal q) volume
        ≤ (C : ℝ≥0∞) * 1 * eLpNorm g (ENNReal.ofReal q) volume := by
          gcongr
      _ = (C : ℝ≥0∞) * eLpNorm g (ENNReal.ofReal q) volume := by rw [mul_one]
  have h2 : eLpNorm g (ENNReal.ofReal q) volume ≤
      (C : ℝ≥0∞) * eLpNorm fψ (ENNReal.ofReal q) volume := by
    refine (hC w fψ).trans ?_
    calc (C : ℝ≥0∞) * ‖w‖₊ * eLpNorm fψ (ENNReal.ofReal q) volume
        ≤ (C : ℝ≥0∞) * 1 * eLpNorm fψ (ENNReal.ofReal q) volume := by
          gcongr
      _ = (C : ℝ≥0∞) * eLpNorm fψ (ENNReal.ofReal q) volume := by rw [mul_one]
  have hbound : eLpNorm fφ (ENNReal.ofReal q) volume ≤
      ((C : ℝ≥0∞) * (C : ℝ≥0∞)) * eLpNorm fψ (ENNReal.ofReal q) volume := by
    rw [hneg, eLpNorm_congr_ae (Lp.coeFn_neg _), eLpNorm_neg, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
  have hC_eq : (C : ℝ≥0∞) * (C : ℝ≥0∞) = ENNReal.ofReal ((C : ℝ) ^ 2) := by
    rw [sq, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hφ_ae : (fφ : E → F) =ᵐ[volume] fun x : E ↦ (𝓕⁻ φ : 𝓢(E, F)) x :=
    (𝓕⁻ φ).coeFn_toLp 2 volume
  have hψ_ae : (fψ : E → F) =ᵐ[volume] fun x : E ↦ (𝓕⁻ ψ : 𝓢(E, F)) x :=
    (𝓕⁻ ψ).coeFn_toLp 2 volume
  rw [← eLpNorm_congr_ae hφ_ae, ← eLpNorm_congr_ae hψ_ae, ← hC_eq]
  exact hbound

end RieszDoubleBound

/-! ### One-Dimensional Interpolation Bound on $\mathcal{S}(E; F)$ -/

section OneDimInterpolation

private lemma hasDerivAt_shift_schwartz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : 𝓢(E, F)) (x e : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (x + s • e)) ((∂_{e} φ : 𝓢(E, F)) (x + t • e)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • e) e t := by
    simpa using (hasDerivAt_id t).smul_const e |>.const_add x
  have h2 : HasFDerivAt (φ : E → F) (fderiv ℝ (φ : E → F) (x + t • e)) (x + t • e) :=
    φ.differentiableAt.hasFDerivAt
  have h3 := h2.comp_hasDerivAt t h1
  rwa [← SchwartzMap.lineDerivOp_apply_eq_fderiv e φ (x + t • e)] at h3

/-- Pointwise 1D Taylor/FTC estimate for `∂_e φ` on $\mathcal{S}(E; F)$. -/
private lemma norm_lineDerivOp_le_shift_add_integral {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : 𝓢(E, F)) (x e : E) :
    ‖(∂_{e} φ : 𝓢(E, F)) x‖ ≤
      ‖φ (x + e)‖ + ‖φ x‖ +
        ∫ s in Set.Icc (0 : ℝ) 1, ‖(∂_{e} (∂_{e} φ) : 𝓢(E, F)) (x + s • e)‖ := by
  let g : ℝ → F := fun s ↦ φ (x + s • e)
  let g' : ℝ → F := fun s ↦ (∂_{e} φ : 𝓢(E, F)) (x + s • e)
  let g'' : ℝ → F := fun s ↦ (∂_{e} (∂_{e} φ) : 𝓢(E, F)) (x + s • e)
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := hasDerivAt_shift_schwartz φ x e
  have hg'' : ∀ t : ℝ, HasDerivAt g' (g'' t) t := hasDerivAt_shift_schwartz (∂_{e} φ) x e
  have hg'_cont : Continuous g' := (∂_{e} φ).continuous.comp (by fun_prop)
  have hg''_cont : Continuous g'' := (∂_{e} (∂_{e} φ)).continuous.comp (by fun_prop)
  have hftc1 : ∫ t in (0 : ℝ)..1, g' t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg' t)
      (hg'_cont.intervalIntegrable _ _)
  have hftc2 (t : ℝ) : g' t - g' 0 = ∫ s in (0 : ℝ)..t, g'' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg'' s)
      (hg''_cont.intervalIntegrable _ _)).symm
  have hdiff_id : g' 0 = (g 1 - g 0) - ∫ t in (0 : ℝ)..1, (g' t - g' 0) := by
    rw [intervalIntegral.integral_sub (hg'_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      hftc1, intervalIntegral.integral_const, sub_zero, one_smul]
    abel
  have hnorm_g'0 :
      ‖g' 0‖ ≤ ‖g 1‖ + ‖g 0‖ + ∫ t in (0 : ℝ)..1, ‖g' t - g' 0‖ := by
    calc ‖g' 0‖
        = ‖(g 1 - g 0) - ∫ t in (0 : ℝ)..1, (g' t - g' 0)‖ := congrArg norm hdiff_id
      _ ≤ ‖g 1 - g 0‖ + ‖∫ t in (0 : ℝ)..1, (g' t - g' 0)‖ := norm_sub_le _ _
      _ ≤ (‖g 1‖ + ‖g 0‖) + ∫ t in (0 : ℝ)..1, ‖g' t - g' 0‖ :=
        add_le_add (norm_sub_le _ _)
          (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
  have hsub_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g' t - g' 0‖ ≤ ∫ s in Set.Icc (0 : ℝ) 1, ‖g'' s‖ := by
    intro t ht
    rw [hftc2 t]
    calc ‖∫ s in (0 : ℝ)..t, g'' s‖
        ≤ ∫ s in (0 : ℝ)..t, ‖g'' s‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in Set.Ioc (0 : ℝ) t, ‖g'' s‖ :=
          intervalIntegral.integral_of_le ht.1
      _ ≤ ∫ s in Set.Icc (0 : ℝ) 1, ‖g'' s‖ := by
          refine setIntegral_mono_set
            (hg''_cont.norm.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩)
  have hint_le :
      ∫ t in (0 : ℝ)..1, ‖g' t - g' 0‖ ≤ ∫ s in Set.Icc (0 : ℝ) 1, ‖g'' s‖ := by
    calc ∫ t in (0 : ℝ)..1, ‖g' t - g' 0‖
        ≤ ∫ _t in (0 : ℝ)..1, (∫ s in Set.Icc (0 : ℝ) 1, ‖g'' s‖) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((hg'_cont.sub continuous_const).norm.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) hsub_le
      _ = ∫ s in Set.Icc (0 : ℝ) 1, ‖g'' s‖ := by simp
  have hg1 : g 1 = φ (x + e) := by simp [g]
  have hg0 : g 0 = φ x := by simp [g]
  have hg'0 : g' 0 = (∂_{e} φ : 𝓢(E, F)) x := by simp [g']
  rw [← hg'0, ← hg1, ← hg0]
  exact hnorm_g'0.trans (by gcongr)

/-- **One-dimensional interpolation inequality on Schwartz space**: for $q > 1$, any direction
$e \in E$, and $\varphi \in \mathcal{S}(E; F)$, $\|\partial_e \varphi\|_{L^q(\mu)} \le
2 \|\varphi\|_{L^q(\mu)} + \|\partial_e^2 \varphi\|_{L^q(\mu)}$. -/
theorem eLpNorm_lineDerivOp_le_schwartz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {q : ℝ} (hq : 1 < q) (e : E) (φ : 𝓢(E, F)) :
    eLpNorm (fun x : E ↦ (∂_{e} φ : 𝓢(E, F)) x) (ENNReal.ofReal q) μ ≤
      2 * eLpNorm (fun x : E ↦ φ x) (ENNReal.ofReal q) μ +
        eLpNorm (fun x : E ↦ (∂_{e} (∂_{e} φ) : 𝓢(E, F)) x) (ENNReal.ofReal q) μ := by
  let h : E → F := fun x ↦ (∂_{e} (∂_{e} φ) : 𝓢(E, F)) x
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq.le
  have hp0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hptop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmono := eLpNorm_mono_real (∂_{e} φ).continuous.aestronglyMeasurable
    (fun x ↦ norm_lineDerivOp_le_shift_add_integral φ x e)
    (p := ENNReal.ofReal q) (μ := μ)
  have htri1 : eLpNorm (fun x : E ↦
        ‖φ (x + e)‖ + ‖φ x‖ + ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖)
      (ENNReal.ofReal q) μ ≤
      eLpNorm (fun x : E ↦ ‖φ (x + e)‖) (ENNReal.ofReal q) μ +
        eLpNorm (fun x : E ↦ ‖φ x‖) (ENNReal.ofReal q) μ +
        eLpNorm (fun x : E ↦ ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖)
          (ENNReal.ofReal q) μ := by
    have h1 : (fun x : E ↦
          ‖φ (x + e)‖ + ‖φ x‖ + ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖) =
        ((fun x ↦ ‖φ (x + e)‖) + (fun x ↦ ‖φ x‖)) +
          (fun x ↦ ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖) := rfl
    rw [h1]
    exact (eLpNorm_add_le hp1).trans (by gcongr; exact eLpNorm_add_le hp1)
  have hshift_eq : eLpNorm (fun x : E ↦ ‖φ (x + e)‖) (ENNReal.ofReal q) μ =
      eLpNorm (fun x : E ↦ φ x) (ENNReal.ofReal q) μ := by
    have hm1 : AEStronglyMeasurable (fun x : E ↦ φ (x + e)) μ :=
      (φ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    rw [eLpNorm_norm (fun x : E ↦ φ (x + e)) hm1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hm1,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop φ.continuous.aestronglyMeasurable,
      lintegral_add_right_eq_self (fun x : E ↦ ‖φ x‖ₑ ^ (ENNReal.ofReal q).toReal) e]
  have hself_eq : eLpNorm (fun x : E ↦ ‖φ x‖) (ENNReal.ofReal q) μ =
      eLpNorm (fun x : E ↦ φ x) (ENNReal.ofReal q) μ :=
    eLpNorm_norm _ φ.continuous.aestronglyMeasurable
  have hint_bound :
      eLpNorm (fun x : E ↦ ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖)
      (ENNReal.ofReal q) μ ≤ eLpNorm h (ENNReal.ofReal q) μ := by
    have hh_cont : Continuous h := (∂_{e} (∂_{e} φ)).continuous
    have hint_meas : AEStronglyMeasurable
        (fun x : E ↦ ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖) μ := by
      have h2 : Continuous (fun p : E × ℝ ↦ ‖h (p.1 + p.2 • e)‖) :=
        (hh_cont.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm
      exact h2.measurable.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hint_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hh_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    have hμ₁_univ : μ₁ Set.univ = 1 := by
      simp [μ₁, Real.volume_Icc]
    have hqq' : q.HolderConjugate (Real.conjExponent q) := Real.HolderConjugate.conjExponent hq
    have hpt_rpow (x : E) :
        ‖∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖‖ₑ ^ q ≤
          ∫⁻ s : ℝ, ‖h (x + s • e)‖ₑ ^ q ∂μ₁ := by
      have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      have hcont_s : Continuous (fun s : ℝ ↦ h (x + s • e)) :=
        hh_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hint_eq : ‖∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖‖ₑ =
          ∫⁻ s : ℝ, ‖h (x + s • e)‖ₑ ∂μ₁ := by
        rw [Real.eNorm_eq_ofReal hnn,
          ofReal_integral_eq_lintegral_ofReal
            (hcont_s.norm.continuousOn.integrableOn_compact isCompact_Icc)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
        refine lintegral_congr fun s ↦ ofReal_norm (h (x + s • e))
      rw [hint_eq]
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ₁ hqq'
        (f := fun s : ℝ ↦ ‖h (x + s • e)‖ₑ) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
        hcont_s.aestronglyMeasurable.eNorm aemeasurable_const
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hμ₁_univ] at hhol
      calc (∫⁻ s : ℝ, ‖h (x + s • e)‖ₑ ∂μ₁) ^ q
          ≤ ((∫⁻ s : ℝ, ‖h (x + s • e)‖ₑ ^ q ∂μ₁) ^ (1 / q)) ^ q :=
            ENNReal.rpow_le_rpow hhol hq0.le
        _ = ∫⁻ s : ℝ, ‖h (x + s • e)‖ₑ ^ q ∂μ₁ := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    have hmeas_prod : AEMeasurable (fun p : E × ℝ ↦ ‖h (p.1 + p.2 • e)‖ₑ ^ q) (μ.prod μ₁) :=
      ((hh_cont.comp (continuous_fst.add
        (continuous_snd.smul continuous_const))).aestronglyMeasurable.eNorm.pow_const q)
    calc ∫⁻ x : E, ‖∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖‖ₑ ^ q ∂μ
        ≤ ∫⁻ x : E, ∫⁻ s : ℝ, ‖h (x + s • e)‖ₑ ^ q ∂μ₁ ∂μ :=
          lintegral_mono hpt_rpow
      _ = ∫⁻ s : ℝ, ∫⁻ x : E, ‖h (x + s • e)‖ₑ ^ q ∂μ ∂μ₁ :=
          lintegral_lintegral_swap hmeas_prod
      _ = ∫⁻ _s : ℝ, ∫⁻ x : E, ‖h x‖ₑ ^ q ∂μ ∂μ₁ :=
          lintegral_congr fun s ↦
            lintegral_add_right_eq_self (fun x : E ↦ ‖h x‖ₑ ^ q) (s • e)
      _ = ∫⁻ x : E, ‖h x‖ₑ ^ q ∂μ := by
          rw [lintegral_const, hμ₁_univ, mul_one]
  calc eLpNorm (fun x : E ↦ (∂_{e} φ : 𝓢(E, F)) x) (ENNReal.ofReal q) μ
      ≤ eLpNorm (fun x : E ↦ ‖φ (x + e)‖) (ENNReal.ofReal q) μ +
          eLpNorm (fun x : E ↦ ‖φ x‖) (ENNReal.ofReal q) μ +
          eLpNorm (fun x : E ↦ ∫ s in Set.Icc (0 : ℝ) 1, ‖h (x + s • e)‖)
            (ENNReal.ofReal q) μ := hmono.trans htri1
    _ ≤ eLpNorm (fun x : E ↦ φ x) (ENNReal.ofReal q) μ +
          eLpNorm (fun x : E ↦ φ x) (ENNReal.ofReal q) μ +
          eLpNorm h (ENNReal.ofReal q) μ := by
        rw [hshift_eq, hself_eq]; gcongr
    _ = 2 * eLpNorm (fun x : E ↦ φ x) (ENNReal.ofReal q) μ +
          eLpNorm h (ENNReal.ofReal q) μ := by rw [two_mul]

end OneDimInterpolation

/-! ### Gagliardo--Nirenberg--Sobolev Inequality on Schwartz Functions -/

section SchwartzGNS

/-- Operator norm bound $\|Df(x)\| \le \sum_k \|Df(x)(b_k)\|$ along an orthonormal basis `b`. -/
private lemma norm_fderiv_le_sum_orthonormalBasis {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis ι ℝ E) {f : E → F} (x : E) :
    ‖fderiv ℝ f x‖ ≤ ∑ k : ι, ‖fderiv ℝ f x (b k)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun v ↦ ?_
  have hv : v = ∑ k : ι, ⟪b k, v⟫ • b k := (b.sum_repr' v).symm
  conv_lhs => rw [hv, map_sum]
  calc ‖∑ k : ι, fderiv ℝ f x (⟪b k, v⟫ • b k)‖
      ≤ ∑ k : ι, ‖fderiv ℝ f x (⟪b k, v⟫ • b k)‖ := norm_sum_le _ _
    _ = ∑ k : ι, |⟪b k, v⟫| * ‖fderiv ℝ f x (b k)‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : ι, ‖v‖ * ‖fderiv ℝ f x (b k)‖ :=
        Finset.sum_le_sum fun k _ ↦ by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc |⟪b k, v⟫| = ‖⟪b k, v⟫‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖b k‖ * ‖v‖ := norm_inner_le_norm _ _
            _ = ‖v‖ := by rw [b.orthonormal.1 k, one_mul]
    _ = (∑ k : ι, ‖fderiv ℝ f x (b k)‖) * ‖v‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-- Summing directional derivatives along an orthonormal basis controls `eLpNorm (fderiv ℝ u)` on
Schwartz space. -/
private lemma eLpNorm_fderiv_le_sum_schwartz {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (b : OrthonormalBasis ι ℝ E) {r : ℝ} (hr1 : 1 ≤ r) (u : 𝓢(E, F)) :
    eLpNorm (fderiv ℝ (u : E → F)) (ENNReal.ofReal r) μ ≤
      ∑ k : ι, eLpNorm (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal r) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr1
  have hpt (x : E) :
      ‖fderiv ℝ (u : E → F) x‖ ≤ ∑ k : ι, ‖(∂_{b k} u : 𝓢(E, F)) x‖ := by
    refine (norm_fderiv_le_sum_orthonormalBasis b x).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hmono := eLpNorm_mono_real
    ((u.smooth 1).continuous_fderiv one_ne_zero).aestronglyMeasurable hpt
    (p := ENNReal.ofReal r) (μ := μ)
  refine hmono.trans ?_
  have hsum_fun : (fun x : E ↦ ∑ k : ι, ‖(∂_{b k} u : 𝓢(E, F)) x‖) =
      ∑ k : ι, fun x : E ↦ ‖(∂_{b k} u : 𝓢(E, F)) x‖ := by ext x; simp
  rw [hsum_fun]
  refine (eLpNorm_sum_le hp1).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact eLpNorm_norm _ (∂_{b k} u : 𝓢(E, F)).continuous.aestronglyMeasurable

/-- Sharp `eLpNorm` Gagliardo--Nirenberg--Sobolev inequality on Schwartz functions via the
whole-space GNS theorem `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp`. -/
private lemma eLpNorm_gns_schwartz {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr1 : 1 ≤ r) (hrn : r < Module.finrank ℝ E) (u : 𝓢(E, F)) :
    eLpNorm (u : E → F)
        (ENNReal.ofReal (Module.finrank ℝ E * r / (Module.finrank ℝ E - r))) μ ≤
      (eLpNormLESNormFDerivOfEqInnerConst μ r : ℝ≥0∞) *
        eLpNorm (fderiv ℝ (u : E → F)) (ENNReal.ofReal r) μ := by
  set n : ℕ := Module.finrank ℝ E
  have hr0 : 0 < r := by linarith
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnr : 0 < (n : ℝ) - r := by linarith
  have hrStar_pos : 0 < (n : ℝ) * r / ((n : ℝ) - r) := div_pos (mul_pos hn_pos hr0) hnr
  let p : ℝ≥0 := ⟨r, hr0.le⟩
  let p' : ℝ≥0 := ⟨(n : ℝ) * r / ((n : ℝ) - r), hrStar_pos.le⟩
  have hp_eq : ENNReal.ofReal r = (p : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr0.le]; rfl
  have hp'_eq' : ENNReal.ofReal ((n : ℝ) * r / ((n : ℝ) - r)) = (p' : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hrStar_pos.le]; rfl
  rw [hp'_eq', hp_eq]
  have hp'_eq : (p' : ℝ)⁻¹ = (p : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
    change ((n : ℝ) * r / ((n : ℝ) - r))⁻¹ = r⁻¹ - (n : ℝ)⁻¹
    field_simp [hr0.ne', hnr.ne', hn_pos.ne']
  exact MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq_inner_of_memLp
    μ (u.smooth 1) (u.memLp (p : ℝ≥0∞) μ) hr1 hrn hp'_eq

/-- **Gagliardo--Nirenberg--Sobolev inequality on $\mathcal{S}(E; F)$**: for every $1 \le r <
\dim_{\mathbb{R}} E$ with Sobolev conjugate $r^* = n r / (n - r)$, there exists $C_S > 0$ such
that $\|u\|_{L^{r^*}(\mu)} \le C_S \sum_k \|\partial_{b_k} u\|_{L^r(\mu)}$ for every
$u \in \mathcal{S}(E; F)$. -/
theorem exists_gns_schwartz {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    {r : ℝ} (hr1 : 1 ≤ r) (hrn : r < Module.finrank ℝ E) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ u : 𝓢(E, F),
        lpNorm (fun x : E ↦ u x)
            (ENNReal.ofReal (Module.finrank ℝ E * r / (Module.finrank ℝ E - r))) μ ≤
          C_S * ∑ k : ι,
            lpNorm (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal r) μ := by
  have hr0 : 0 < r := by linarith
  let p : ℝ≥0 := ⟨r, hr0.le⟩
  set Cgns : ℝ≥0 := eLpNormLESNormFDerivOfEqInnerConst μ p
  have hCgns_pos : 0 < Cgns := eLpNormLESNormFDerivOfEqInnerConst_pos μ (by exact_mod_cast hr1) hrn
  refine ⟨(Cgns : ℝ), hCgns_pos, fun u ↦ ?_⟩
  have heLp_u_le := eLpNorm_gns_schwartz μ hr1 hrn u
  have hfderiv_sum := eLpNorm_fderiv_le_sum_schwartz μ b hr1 u
  have hsum_fin : (∑ k : ι, eLpNorm
        (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal r) μ) ≠ ⊤ :=
    ne_of_lt (ENNReal.sum_lt_top.mpr fun k _ ↦
      ((∂_{b k} u : 𝓢(E, F)).memLp (ENNReal.ofReal r) μ).eLpNorm_lt_top)
  rw [← toReal_eLpNorm]
  simp_rw [← toReal_eLpNorm]
  calc (eLpNorm (u : E → F)
          (ENNReal.ofReal (Module.finrank ℝ E * r / (Module.finrank ℝ E - r))) μ).toReal
      ≤ ((Cgns : ℝ≥0∞) * ∑ k : ι, eLpNorm
          (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal r) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hsum_fin)
          (heLp_u_le.trans (mul_le_mul_of_nonneg_left hfderiv_sum zero_le))
    _ = (Cgns : ℝ) * ∑ k : ι, (eLpNorm
          (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal r) μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_sum fun k _ ↦
          ((∂_{b k} u : 𝓢(E, F)).memLp (ENNReal.ofReal r) μ).eLpNorm_lt_top.ne]

end SchwartzGNS

/-! ### Poincaré--Wirtinger and Hölder Ball Bounds -/

section BallBounds

/-- **Poincaré--Wirtinger ball bound on $\mathcal{S}(E; F)$**: for $q \ge 1$ and $R > 0$,
subtracting the mean over $B(0, 1)$ gives a local $L^q(B_R)$ bound controlled by the global
$L^q(\mu)$ norms of $\partial_{b_k} u$. -/
theorem exists_poincare_ball_le {E F ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    {q : ℝ} (hq : 1 ≤ q) {R : ℝ} (hR : 0 < R) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ u : 𝓢(E, F),
        eLpNorm (fun x : E ↦ u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂μ)
            (ENNReal.ofReal q) (μ.restrict (Metric.ball (0 : E) R)) ≤
          ENNReal.ofReal C_P * ∑ k : ι,
            eLpNorm (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal q) μ := by
  have hB1_pos : μ (Metric.ball (0 : E) 1) ≠ 0 :=
    (Metric.measure_ball_pos μ (0 : E) zero_lt_one).ne'
  have hB1_fin : μ (Metric.ball (0 : E) 1) < ⊤ := measure_ball_lt_top
  have hB1_real_pos : 0 < μ.real (Metric.ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hB1_pos hB1_fin.ne
  let η : E → ℝ :=
    fun y ↦ (Metric.ball (0 : E) 1).indicator (fun _ ↦ (μ.real (Metric.ball (0 : E) 1))⁻¹) y
  have hη_meas : Measurable η := measurable_const.indicator measurableSet_ball
  have hη_nn : ∀ y, 0 ≤ η y :=
    fun y ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hB1_real_pos.le) y
  have hη_supp : ∀ y, y ∉ Metric.ball (0 : E) 1 → η y = 0 :=
    fun y hy ↦ Set.indicator_of_notMem hy _
  have hη_le : ∀ y, η y ≤ (μ.real (Metric.ball (0 : E) 1))⁻¹ :=
    fun y ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ inv_nonneg.mpr hB1_real_pos.le)
  have hη_int : ∫ y, η y ∂μ = 1 := by
    change ∫ y, (Metric.ball (0 : E) 1).indicator
      (fun _ ↦ (μ.real (Metric.ball (0 : E) 1))⁻¹) y ∂μ = 1
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hB1_real_pos.ne'
  obtain ⟨C, hC_pos, hC⟩ :=
    PaperLib.Analysis.Sobolev.exists_ball_poincare_weighted (F := F) μ
      (x₀ := (0 : E)) (r₀ := 1) zero_lt_one hR hq hη_meas hη_nn hη_supp hη_le hη_int
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hc_eq : ∫ y : E, η y • u y ∂μ = ⨍ y in Metric.ball (0 : E) 1, u y ∂μ := by
    have hsmul : (fun y : E ↦ η y • u y) =
        (Metric.ball (0 : E) 1).indicator
          (fun y ↦ (μ.real (Metric.ball (0 : E) 1))⁻¹ • u y) := by
      ext y
      by_cases hy : y ∈ Metric.ball (0 : E) 1 <;> simp [η, hy]
    rw [hsmul, integral_indicator measurableSet_ball, integral_smul, ← setAverage_eq]
  have hC_u := hC (u : E → F) (u.smooth 1)
  dsimp only at hC_u
  rw [hc_eq] at hC_u
  have hfin_ball : IsFiniteMeasure (μ.restrict (Metric.ball (0 : E) R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hlhs_mem :
      MemLp (fun x : E ↦ u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂μ) (ENNReal.ofReal q)
        (μ.restrict (Metric.ball (0 : E) R)) :=
    ((u.memLp (ENNReal.ofReal q) μ).restrict (Metric.ball (0 : E) R)).sub (memLp_const _)
  have hfderiv_sum :
      eLpNorm (fderiv ℝ (u : E → F)) (ENNReal.ofReal q)
          (μ.restrict (Metric.ball (0 : E) (max R 1))) ≤
        ∑ k : ι, eLpNorm (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal q) μ :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_fderiv_le_sum_schwartz μ b hq u)
  have hsum_lt_top :
      (∑ k : ι, eLpNorm (fun x : E ↦ (∂_{b k} u : 𝓢(E, F)) x) (ENNReal.ofReal q) μ) < ⊤ :=
    ENNReal.sum_lt_top.mpr fun k _ ↦
      ((∂_{b k} u : 𝓢(E, F)).memLp (ENNReal.ofReal q) μ).eLpNorm_lt_top
  have hrhs_ne_top :
      eLpNorm (fderiv ℝ (u : E → F)) (ENNReal.ofReal q)
        (μ.restrict (Metric.ball (0 : E) (max R 1))) ≠ ⊤ :=
    (hfderiv_sum.trans_lt hsum_lt_top).ne
  have heLp_le :
      eLpNorm (fun x : E ↦ u x - ⨍ y in Metric.ball (0 : E) 1, u y ∂μ) (ENNReal.ofReal q)
          (μ.restrict (Metric.ball (0 : E) R)) ≤
        ENNReal.ofReal C *
          eLpNorm (fderiv ℝ (u : E → F)) (ENNReal.ofReal q)
            (μ.restrict (Metric.ball (0 : E) (max R 1))) := by
    rw [← ENNReal.ofReal_toReal hlhs_mem.eLpNorm_lt_top.ne,
      ← ENNReal.ofReal_toReal hrhs_ne_top, ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal hC_u
  exact heLp_le.trans (mul_le_mul_of_nonneg_left hfderiv_sum zero_le)

/-- Hölder exponent reduction on a measurable restriction `μ.restrict S`: for $0 < q \le r$,
$\|u\|_{L^q(\mu|_S)} \le \mu(S)^{1/q - 1/r} \|u\|_{L^r(\mu)}$. -/
theorem eLpNorm_restrict_le_of_exponent_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    (S : Set α) {u : α → E} (hu : AEStronglyMeasurable u μ) :
    eLpNorm u (ENNReal.ofReal q) (μ.restrict S) ≤
      (μ S) ^ (1 / q - 1 / r) * eLpNorm u (ENNReal.ofReal r) μ := by
  have hr : 0 < r := lt_of_lt_of_le hq hqr
  have hle : ENNReal.ofReal q ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hqr
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := u) (μ := μ.restrict S) hle hu.restrict
  have hexp : 1 / (ENNReal.ofReal q).toReal - 1 / (ENNReal.ofReal r).toReal = 1 / q - 1 / r := by
    rw [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hr.le]
  rw [hexp, Measure.restrict_apply_univ, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (eLpNorm_mono_measure u Measure.restrict_le_self) zero_le)

end BallBounds

/-! ### Schwartz and Slicewise Weak Spatial Derivative Lifts -/

section SchwartzWeakDerivatives

/-- Every Schwartz function $u \in \mathcal{S}(\mathbb{R}^3; \mathbb{C})$ has weak $k$-th spatial
derivative equal to $\partial_{e_k} u$ on $\mathbb{R}^3$. -/
theorem hasComplexMultiIndexWeakDeriv_lineDerivOp (k : Fin 3) (u : 𝓢(Euclid3, ℂ)) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k)
      (fun x : Euclid3 ↦ u x)
      (fun x : Euclid3 ↦ (∂_{EuclideanSpace.single k (1 : ℝ)} u : 𝓢(Euclid3, ℂ)) x) := by
  have hcd : ContDiffOn ℝ (multiIndexAbs (unitMultiIndex k)) (fun x : Euclid3 ↦ u x) Set.univ :=
    (u.smooth _).contDiffOn
  have hw := hasComplexMultiIndexWeakDeriv_of_contDiffOn isOpen_univ (unitMultiIndex k) hcd
  refine hw.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ ?_))
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    ← partialDerivComplex_eq_re_add_I_im (u.smooth (⊤ : ℕ∞)) k x, partialDerivComplex_apply,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Every Schwartz function $u \in \mathcal{S}(\mathbb{R}^3; \mathbb{C})$ has second weak spatial
derivative $\partial^{\epsilon_k + \epsilon_\ell} u = \partial_{e_k} (\partial_{e_\ell} u)$ on
$\mathbb{R}^3$. -/
theorem hasComplexMultiIndexWeakDeriv_lineDerivOp_two (k l : Fin 3) (u : 𝓢(Euclid3, ℂ)) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k + unitMultiIndex l)
      (fun x : Euclid3 ↦ u x)
      (fun x : Euclid3 ↦
        (∂_{EuclideanSpace.single k (1 : ℝ)} (∂_{EuclideanSpace.single l (1 : ℝ)} u) :
          𝓢(Euclid3, ℂ)) x) := by
  have hcd : ContDiffOn ℝ (multiIndexAbs (unitMultiIndex k + unitMultiIndex l))
      (fun x : Euclid3 ↦ u x) Set.univ := (u.smooth _).contDiffOn
  have hw := hasComplexMultiIndexWeakDeriv_of_contDiffOn isOpen_univ
    (unitMultiIndex k + unitMultiIndex l) hcd
  have hre_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euclid3 ↦ (u y).re) :=
    Complex.reCLM.contDiff.comp (u.smooth (⊤ : ℕ∞))
  have him_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y : Euclid3 ↦ (u y).im) :=
    Complex.imCLM.contDiff.comp (u.smooth (⊤ : ℕ∞))
  have hl_re : partialDerivReal l (fun y : Euclid3 ↦ (u y).re) =
      fun y : Euclid3 ↦
        ((∂_{EuclideanSpace.single l (1 : ℝ)} u : 𝓢(Euclid3, ℂ)) y).re := by
    ext y
    have h1 := partialDerivComplex_eq_re_add_I_im (u.smooth (⊤ : ℕ∞)) l y
    rw [partialDerivComplex_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv] at h1
    have := congrArg Complex.re h1
    simpa using this.symm
  have hl_im : partialDerivReal l (fun y : Euclid3 ↦ (u y).im) =
      fun y : Euclid3 ↦
        ((∂_{EuclideanSpace.single l (1 : ℝ)} u : 𝓢(Euclid3, ℂ)) y).im := by
    ext y
    have h1 := partialDerivComplex_eq_re_add_I_im (u.smooth (⊤ : ℕ∞)) l y
    rw [partialDerivComplex_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv] at h1
    have := congrArg Complex.im h1
    simpa using this.symm
  refine hw.congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun x ↦ ?_))
  rw [multiIndexPartialDeriv_add (unitMultiIndex k) (unitMultiIndex l) hre_cd,
    multiIndexPartialDeriv_add (unitMultiIndex k) (unitMultiIndex l) him_cd,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
    hl_re, hl_im,
    ← partialDerivComplex_eq_re_add_I_im
      ((∂_{EuclideanSpace.single l (1 : ℝ)} u : 𝓢(Euclid3, ℂ)).smooth (⊤ : ℕ∞)) k x,
    partialDerivComplex_apply, ← SchwartzMap.lineDerivOp_apply_eq_fderiv]

/-- Subtracting a spatial constant preserves first-order complex weak spatial derivatives. -/
theorem hasComplexMultiIndexWeakDeriv_sub_const (k : Fin 3) {u w : Euclid3 → ℂ}
    (h : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k) u w) (c : ℂ) :
    HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k) (fun x ↦ u x - c) w := by
  have hne : unitMultiIndex k ≠ 0 := by
    intro h0
    have h1 : (unitMultiIndex k) k = 1 := by
      change (if k = k then 1 else 0) = 1; simp
    have h0' : (unitMultiIndex k) k = 0 := congrArg (fun f : Fin 3 → ℕ ↦ f k) h0
    omega
  have hc : HasComplexMultiIndexWeakDeriv Set.univ (unitMultiIndex k)
      (fun _ : Euclid3 ↦ c) (fun _ : Euclid3 ↦ (0 : ℂ)) :=
    ⟨hasMultiIndexWeakDeriv_const_zero_of_ne hne c.re,
      hasMultiIndexWeakDeriv_const_zero_of_ne hne c.im⟩
  exact (h.sub hc).congr_ae EventuallyEq.rfl (EventuallyEq.of_eq (funext fun _ ↦ sub_zero _))

private lemma integrable_loc_mul_periodicTest {T : ℝ} [Fact (0 < T)]
    {u : AddCircle T × Euclid3 → ℂ} (hu : LocallyIntegrable u (torusSpaceMeasure T))
    {φ : ℝ × Euclid3 → ℝ} (hφ : IsPeriodicSpaceTimeTest T φ) :
    Integrable (fun p : AddCircle T × Euclid3 ↦
      u p * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ)) (torusSpaceMeasure T) := by
  obtain ⟨_, _, hR⟩ := hφ.2.2
  simpa only [smul_eq_mul, Function.comp_def] using
    hu.integrable_smul_right_of_hasCompactSupport
      (Complex.continuous_ofReal.comp (continuous_liftPeriodicSpaceTime T hφ.1.continuous hφ.2.1))
      ((hasCompactSupport_liftPeriodicSpaceTime hφ.2.1 hR).comp_left Complex.ofReal_zero)

/-- Lifting a slicewise weak spatial derivative on $\mathbb{R}^3$ (for Haar-almost every
$t \in \mathbb{T}_{\mathcal{T}}$) together with space-time local integrability to a space-time weak
spatial derivative `HasSpaceTimeSpatialWeakDeriv`. -/
theorem hasSpaceTimeSpatialWeakDeriv_of_slicewise (T : ℝ) [Fact (0 < T)] (α : Fin 3 → ℕ)
    {u w : AddCircle T × Euclid3 → ℂ}
    (hu : LocallyIntegrable u (torusSpaceMeasure T))
    (hw : LocallyIntegrable w (torusSpaceMeasure T))
    (hslice : ∀ᵐ t : AddCircle T ∂(@AddCircle.haarAddCircle T _),
      HasComplexMultiIndexWeakDeriv Set.univ α (fun x ↦ u (t, x)) (fun x ↦ w (t, x))) :
    HasSpaceTimeSpatialWeakDeriv T α u w := by
  refine ⟨hu, hw, fun φ hφ ↦ ?_⟩
  have hi_u : Integrable (fun p : AddCircle T × Euclid3 ↦
      u p * (liftPeriodicSpaceTime T (spaceMultiPartialSpaceTime α φ)
        (spaceMultiPartialSpaceTime_periodic α hφ.2.1) p : ℂ))
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    rw [← torusSpaceMeasure_def]
    exact integrable_loc_mul_periodicTest hu (hφ.spaceMultiPartial α)
  have hi_w : Integrable (fun p : AddCircle T × Euclid3 ↦
      w p * (liftPeriodicSpaceTime T φ hφ.2.1 p : ℂ))
      ((@AddCircle.haarAddCircle T _).prod volume) := by
    rw [← torusSpaceMeasure_def]
    exact integrable_loc_mul_periodicTest hw hφ
  rw [torusSpaceMeasure_def, integral_prod _ hi_u, integral_prod _ hi_w, ← integral_const_mul]
  refine integral_congr_ae (hslice.mono fun t ht ↦ ?_)
  obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp_rw [liftPeriodicSpaceTime_coe, spaceMultiPartialSpaceTime_apply]
  simpa [Measure.restrict_univ] using
    ht.setIntegral_mul_eq (isSmoothCompactSupportedOn_univ_slice hφ τ)

end SchwartzWeakDerivatives

end PaperLib.Analysis.StokesOseenExterior
