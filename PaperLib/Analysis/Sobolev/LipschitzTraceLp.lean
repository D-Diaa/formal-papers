/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Morrey
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multiplicative `L^p` Sobolev Trace Bounds, Compactness, Truncation, and Mixed-Dirichlet Theory

This module develops general-exponent (`1 ≤ p < ∞` and `1 < p < ∞`) boundary trace inequalities,
Rellich--Kondrachov trace compactness, truncation commutation, and mixed-Dirichlet variational
foundations on bounded Lipschitz domains, both in the product model space `WithLp 2 (ℝ × E)` and on
Euclidean domains `Ω : Opens (EuclideanSpace ℝ (Fin d))` (`0 < d`):

1. **Multiplicative Gagliardo--Ne\v{c}as `L^p` trace bounds and trace compactness**: establishes
   scale-invariant multiplicative `L^p` trace bounds on half-spaces, Lipschitz epigraphs, and
   bounded Lipschitz domains `Ω ⊂ ℝ × E`, deducing compactness of
   `W1p.frontierTrace : W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, μ_{∂Ω})` for `1 < p < ∞` by Rellich--Kondrachov
   operator interpolation, together with almost-everywhere commutation of `W1p.frontierTrace` with
   positive-part truncations `W1p.posPartAbove` and `W1p.posPart`.
2. **Euclidean `L^p` boundary traces, partial traces, and mixed-Dirichlet subspaces**: transports
   `W1p.frontierTrace` via `euclideanSplitEquiv` to `frontierTraceEuclidLp`, defines
   `partialBoundaryTraceLp` and the closed Banach subspace `mixedDirichletSubmoduleLp`, and proves
   kernel characterizations, compactness, and stability under positive-part truncations.
3. **Euclidean Rellich--Kondrachov, Morrey boundary continuity, mixed-Dirichlet `p`-Poincaré, and
   smooth disjoint-closure lifts**: proves compactness of `W1p.valueL` and subcritical `L^q`
   embeddings on Euclidean bounded Lipschitz domains, boundary trace agreement with continuous
   Morrey representatives when `d < p`, the mixed-Dirichlet `p`-Poincaré inequality when
   `0 < σ_∂(Γ)`, smooth constant lifts across disjoint boundary closures, and a concrete `p = 3`
   compactness witness on the planar unit disk.

## Main declarations

* `MeasureTheory.norm_halfSpaceTrace_le_mul_rpow_lp`,
  `MeasureTheory.norm_normalEpigraphTrace_le_mul_rpow_lp`,
  `MeasureTheory.exists_norm_frontierTrace_le_mul_rpow_lp`,
  `MeasureTheory.isCompactOperator_frontierTrace_lp`: multiplicative `L^p` Sobolev trace bounds and
  compactness of `W1p.frontierTrace` for `1 < p < ∞`.
* `MeasureTheory.frontierTrace_posPartAbove_ae`, `MeasureTheory.frontierTrace_posPart_ae`:
  commutation of `W1p.frontierTrace` with positive-part truncations.
* `MeasureTheory.frontierTraceEuclidLp`, `MeasureTheory.partialBoundaryTraceLp`,
  `MeasureTheory.mixedDirichletSubmoduleLp`: Euclidean `L^p` boundary trace, partial trace, and
  mixed-Dirichlet subspace on bounded Lipschitz domains, with kernel, compactness, and truncation
  stability theorems.
* `MeasureTheory.isCompactOperator_w1pValueL_euclid`,
  `MeasureTheory.exists_isCompactOperator_lp_euclid`,
  `MeasureTheory.exists_continuousOn_frontierTraceEuclidLp_ae_eq`: Euclidean Rellich--Kondrachov
  compactness and supercritical boundary continuity.
* `MeasureTheory.exists_poincare_mixedDirichletSubmoduleLp`,
  `MeasureTheory.exists_w1p_boundary_const_of_disjoint_closure`,
  `MeasureTheory.isCompactOperator_frontierTraceEuclidLp_unitBall`: mixed-Dirichlet `p`-Poincaré
  inequality, smooth boundary lifts on disjoint closures, and planar unit-disk witness.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Metric Module Set TauCeti TauCeti.PDE TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Part 1: Model-Space Multiplicative `L^p` Trace Bounds, Compactness, and Truncation -/

section ModelSpaceTrace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma rpow_mul_young_bound {r ε A B : ℝ} (hr1 : 1 < r) (hε : 0 < ε)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    r * A ^ (r - 1) * B ≤ (r - 1) * ε⁻¹ * A ^ r + ε ^ (r - 1) * B ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hw1 : 0 ≤ (r - 1) / r := div_nonneg (sub_nonneg.2 hr1.le) hr0.le
  have hw2 : 0 ≤ 1 / r := one_div_nonneg.2 hr0.le
  have hx1 : 0 ≤ ε⁻¹ * A ^ r := mul_nonneg (inv_nonneg.2 hε.le) (Real.rpow_nonneg hA r)
  have hx2 : 0 ≤ ε ^ (r - 1) * B ^ r :=
    mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hB r)
  have hw := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hx1 hx2 (by field_simp; ring)
  have hε_cancel : (ε⁻¹) ^ ((r - 1) / r) * (ε ^ (r - 1)) ^ (1 / r) = 1 := by
    rw [Real.inv_rpow hε.le, ← Real.rpow_mul hε.le, mul_one_div,
      inv_mul_cancel₀ (Real.rpow_pos_of_pos hε _).ne']
  have hAr : (A ^ r) ^ ((r - 1) / r) = A ^ (r - 1) := by
    rw [← Real.rpow_mul hA, mul_div_cancel₀ _ hr0.ne']
  have hBr : (B ^ r) ^ (1 / r) = B := by
    rw [← Real.rpow_mul hB, mul_one_div_cancel hr0.ne', Real.rpow_one]
  have hlhs : (ε⁻¹ * A ^ r) ^ ((r - 1) / r) * (ε ^ (r - 1) * B ^ r) ^ (1 / r) =
      A ^ (r - 1) * B := by
    rw [Real.mul_rpow (inv_nonneg.2 hε.le) (Real.rpow_nonneg hA r),
      Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hB r), hAr, hBr]
    calc (ε⁻¹) ^ ((r - 1) / r) * A ^ (r - 1) * ((ε ^ (r - 1)) ^ (1 / r) * B)
        = ((ε⁻¹) ^ ((r - 1) / r) * (ε ^ (r - 1)) ^ (1 / r)) * (A ^ (r - 1) * B) := by ring
      _ = A ^ (r - 1) * B := by rw [hε_cancel, one_mul]
  rw [hlhs] at hw
  calc r * A ^ (r - 1) * B = r * (A ^ (r - 1) * B) := by ring
    _ ≤ r * ((r - 1) / r * (ε⁻¹ * A ^ r) + 1 / r * (ε ^ (r - 1) * B ^ r)) :=
        mul_le_mul_of_nonneg_left hw hr0.le
    _ = (r - 1) * ε⁻¹ * A ^ r + ε ^ (r - 1) * B ^ r := by field_simp

private lemma integral_hyperplane_rpow_le_young
    {u : WithLp 2 (ℝ × E) → ℝ} (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u)
    (a : ℝ) {r ε : ℝ} (hr1 : 1 < r) (hε : 0 < ε) :
    (∫ y : E, |u (WithLp.toLp 2 (a, y))| ^ r) ≤
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1},
        (r - 1) * ε⁻¹ * |u x| ^ r + ε ^ (r - 1) * ‖fderiv ℝ u x‖ ^ r := by
  have hr0 : 0 < r := zero_lt_one.trans hr1
  set F : WithLp 2 (ℝ × E) → ℝ :=
    fun x ↦ (r - 1) * ε⁻¹ * |u x| ^ r + ε ^ (r - 1) * ‖fderiv ℝ u x‖ ^ r
  have hFc : Continuous F :=
    (continuous_const.mul (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hr0.le)).add
      (continuous_const.mul
        ((hu.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hr0.le))
  have hs : HasCompactSupport F :=
    (hsupp.mono fun x hx hz ↦ hx (by simp [hz, hr0.ne'])).add
      ((hsupp.fderiv ℝ).mono fun x hx hz ↦ hx (by
        simp only [hz, norm_zero (E := WithLp 2 (ℝ × E) →L[ℝ] ℝ),
          Real.zero_rpow hr0.ne', mul_zero]))
  have hint : Integrable F volume := hFc.integrable_of_hasCompactSupport hs
  have hprod : Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z)) (volume.prod volume) :=
    (WithLp.volume_preserving_toLp ℝ E).integrable_comp hint.aestronglyMeasurable |>.mpr hint
  have hprodR : Integrable (fun z : ℝ × E ↦ F (WithLp.toLp 2 z))
      ((volume.restrict (Ioi a)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]; exact hprod.integrableOn
  have hline (y : E) : |u (WithLp.toLp 2 (a, y))| ^ r ≤
      ∫ t : ℝ in Ioi a, F (WithLp.toLp 2 (t, y)) := by
    have he : IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp
        (.of_isEmbedding_isClosedMap (isEmbedding_prodMkLeft y) (isClosedMap_prodMk_right y))
    have hpath : ContDiff ℝ 1 (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
        (contDiff_id.prodMk contDiff_const)
    set g : ℝ → ℝ := fun t ↦ u (WithLp.toLp 2 (t, y))
    have hg : ContDiff ℝ 1 g := hu.comp hpath
    have hgs : HasCompactSupport g := hsupp.comp_isClosedEmbedding he
    have hv : ContDiff ℝ 1 (fun t ↦ ‖g t‖ ^ r) := hg.norm_rpow hr1
    have hvs : HasCompactSupport (fun t ↦ ‖g t‖ ^ r) :=
      hgs.mono fun t ht hzero ↦ ht (by simp [hzero, hr0.ne'])
    have hi := hvs.integral_Ioi_deriv_eq hv a
    have hdv : Integrable (fun t ↦ deriv (fun s ↦ ‖g s‖ ^ r) t) volume :=
      (hv.continuous_deriv le_rfl).integrable_of_hasCompactSupport hvs.deriv
    have hd_chain (t : ℝ) : deriv g t =
        fderiv ℝ u (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 (1, (0 : E))) := by
      have hp : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, (0 : E))) t :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
      exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hp).deriv
    calc |g a| ^ r = ∫ t in Ioi a, -deriv (fun s ↦ ‖g s‖ ^ r) t := by
          rw [integral_neg, hi, neg_neg, Real.norm_eq_abs]
      _ ≤ ∫ t in Ioi a, F (WithLp.toLp 2 (t, y)) := by
          refine integral_mono hdv.neg.integrableOn
            ((hFc.comp he.continuous).integrable_of_hasCompactSupport
              (hs.comp_isClosedEmbedding he)).integrableOn fun t ↦ ?_
          have hd := norm_fderiv_norm_rpow_le (hg.differentiable one_ne_zero) (x := t) hr1
          rw [← norm_deriv_eq_norm_fderiv, ← norm_deriv_eq_norm_fderiv] at hd
          simp only [Real.norm_eq_abs] at hd
          have hb := (fderiv ℝ u (WithLp.toLp 2 (t, y))).le_opNorm (WithLp.toLp 2 (1, (0 : E)))
          simp only [WithLp.norm_toLp_fst, norm_one, mul_one, Real.norm_eq_abs, ← hd_chain t] at hb
          exact (neg_le_abs _).trans <| hd.trans <|
            (mul_le_mul_of_nonneg_left hb
              (mul_nonneg hr0.le (Real.rpow_nonneg (abs_nonneg _) _))).trans
              (rpow_mul_young_bound hr1 hε (abs_nonneg _) (norm_nonneg _))
  calc (∫ y : E, |u (WithLp.toLp 2 (a, y))| ^ r)
      ≤ ∫ y : E, ∫ t : ℝ in Ioi a, F (WithLp.toLp 2 (t, y)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hprodR.integral_prod_right (Eventually.of_forall hline)
    _ = ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1}, F x := by
        rw [← integral_prod_symm _ hprodR, Measure.restrict_prod_eq_prod_univ, Set.prod_univ]
        simpa only [Measure.volume_eq_prod, Set.preimage_ofPred_eq, WithLp.ofLp_toLp, Set.Ioi]
          using (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb
            (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding F {x | a < (WithLp.ofLp x).1}

private lemma norm_hyperplaneTrace_ofTestFunction_rpow_le_young
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    ‖W1p.hyperplaneTrace hp a (W1p.ofTestFunctionₗ volume ⊤ p φ)‖ ^ p.toReal ≤
      (p.toReal - 1) * ε⁻¹ * ‖W1p.value (W1p.restrictL (le_top (a := normalHalfSpace (E := E) a))
        (W1p.ofTestFunctionₗ volume ⊤ p φ))‖ ^ p.toReal +
      ε ^ (p.toReal - 1) * ‖W1p.gradient (W1p.restrictL (le_top (a := normalHalfSpace (E := E) a))
        (W1p.ofTestFunctionₗ volume ⊤ p φ))‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp1
  let v := W1p.restrictL (le_top (a := normalHalfSpace (E := E) a))
    (W1p.ofTestFunctionₗ volume ⊤ p φ)
  have hu : ContDiff ℝ 1 (φ : WithLp 2 (ℝ × E) → ℝ) := φ.contDiff.of_le (by simp)
  have hv : W1p.value v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (p := p) le_top φ
  have hg : W1p.gradient v =ᵐ[volume.restrict (normalHalfSpace (E := E) a)] ∇ φ := by
    refine (W1p.gradient_restrictL_ae le_top _).trans ?_
    rw [W1p.gradient_ofTestFunctionₗ]
    have hφ := gradientTestFunctionLp_apply_ae (mu := volume) p φ
    simp only [Opens.coe_top, Measure.restrict_univ] at hφ
    exact hφ.filter_mono (ae_mono Measure.restrict_le_self)
  have htr : ‖W1p.hyperplaneTrace hp a (W1p.ofTestFunctionₗ volume ⊤ p φ)‖ ^ p.toReal =
      ∫ y : E, |φ (WithLp.toLp 2 (a, y))| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    exact integral_congr_ae <| (W1p.hyperplaneTrace_ofTestFunction_apply_ae hp a φ).mono
      fun _ hy ↦ by dsimp only; rw [hy, Real.norm_eq_abs]
  have hv_rpow : (fun x ↦ ‖W1p.value v x‖ ^ p.toReal) =ᵐ[
      volume.restrict (normalHalfSpace (E := E) a)] fun x ↦ |φ x| ^ p.toReal :=
    hv.mono fun _ hx ↦ by dsimp only; rw [hx, Real.norm_eq_abs]
  have hg_rpow : (fun x ↦ ‖W1p.gradient v x‖ ^ p.toReal) =ᵐ[
      volume.restrict (normalHalfSpace (E := E) a)]
      fun x ↦ ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ p.toReal :=
    hg.mono fun _ hx ↦ by dsimp only; rw [hx, norm_gradient_eq_norm_fderiv]
  have hval_eq : ‖W1p.value v‖ ^ p.toReal =
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1}, |φ x| ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    exact (integral_congr_ae hv_rpow).trans (by rw [coe_normalHalfSpace]; rfl)
  have hgrad_eq : ‖W1p.gradient v‖ ^ p.toReal =
      ∫ x : WithLp 2 (ℝ × E) in {x | a < (WithLp.ofLp x).1},
        ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    exact (integral_congr_ae hg_rpow).trans (by rw [coe_normalHalfSpace]; rfl)
  have hint1 : IntegrableOn (fun x : WithLp 2 (ℝ × E) ↦ |φ x| ^ p.toReal)
      {x | a < (WithLp.ofLp x).1} volume := by
    change Integrable _ (volume.restrict {x : WithLp 2 (ℝ × E) | a < x.fst})
    rw [← coe_normalHalfSpace]
    exact ((Lp.memLp (W1p.value v)).integrable_norm_rpow hp0 hp).congr hv_rpow
  have hint2 : IntegrableOn
      (fun x : WithLp 2 (ℝ × E) ↦ ‖fderiv ℝ (φ : WithLp 2 (ℝ × E) → ℝ) x‖ ^ p.toReal)
      {x | a < (WithLp.ofLp x).1} volume := by
    change Integrable _ (volume.restrict {x : WithLp 2 (ℝ × E) | a < x.fst})
    rw [← coe_normalHalfSpace]
    exact ((Lp.memLp (W1p.gradient v)).integrable_norm_rpow hp0 hp).congr hg_rpow
  have key := integral_hyperplane_rpow_le_young hu φ.hasCompactSupport a hr1 hε
  rwa [integral_add (hint1.const_mul _) (hint2.const_mul _),
    integral_const_mul, integral_const_mul, ← hval_eq, ← hgrad_eq, ← htr] at key

private lemma norm_halfSpaceTrace_rpow_le_young
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    (u : W1p volume (normalHalfSpace (E := E) a) p) :
    ‖W1p.halfSpaceTrace hp a u‖ ^ p.toReal ≤
      (p.toReal - 1) * ε⁻¹ * ‖W1p.value u‖ ^ p.toReal +
        ε ^ (p.toReal - 1) * ‖W1p.gradient u‖ ^ p.toReal := by
  have hr0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  let R := W1p.restrictL (mu := volume) (p := p) (le_top (a := normalHalfSpace (E := E) a))
  have hc0 : Continuous fun w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p ↦
      ‖W1p.hyperplaneTrace hp a w‖ ^ p.toReal :=
    ((W1p.hyperplaneTrace hp a).continuous.norm).rpow_const fun _ ↦ Or.inr hr0
  have hc1 : Continuous fun w ↦ ‖W1p.value (R w)‖ ^ p.toReal := by
    simpa only [ContinuousLinearMap.comp_apply, W1p.valueL_apply] using
      ((W1p.valueL.comp R).continuous.norm).rpow_const fun _ ↦ Or.inr hr0
  have hc2 : Continuous fun w ↦ ‖W1p.gradient (R w)‖ ^ p.toReal := by
    simpa only [ContinuousLinearMap.comp_apply, W1p.gradientL_apply] using
      ((W1p.gradientL.comp R).continuous.norm).rpow_const fun _ ↦ Or.inr hr0
  have hwhole : ∀ w : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ p,
      ‖W1p.hyperplaneTrace hp a w‖ ^ p.toReal ≤
        (p.toReal - 1) * ε⁻¹ * ‖W1p.value (R w)‖ ^ p.toReal +
          ε ^ (p.toReal - 1) * ‖W1p.gradient (R w)‖ ^ p.toReal := fun w ↦
    (W1p.denseRange_ofTestFunctionₗ_top
      (mu := (volume : Measure (WithLp 2 (ℝ × E)))) (p := p) hp).induction_on w
      (isClosed_le hc0 ((continuous_const.mul hc1).add (continuous_const.mul hc2)))
      (norm_hyperplaneTrace_ofTestFunction_rpow_le_young hp1 hp a hε)
  simpa only [R, W1p.restrictL_extendByReflectionL, ← W1p.halfSpaceTrace_apply] using
    hwhole (W1p.extendByReflectionL a u)

private lemma norm_halfSpaceTrace_rpow_le_mul_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ)
    (u : W1p volume (normalHalfSpace (E := E) a) p) :
    ‖W1p.halfSpaceTrace hp a u‖ ^ p.toReal ≤
      p.toReal * ‖W1p.value u‖ ^ (p.toReal - 1) * ‖W1p.gradient u‖ := by
  rcases (Fact.out : 1 ≤ p).eq_or_lt with hp1_eq | hp1
  · have hr1 : p.toReal = 1 := by rw [← hp1_eq, ENNReal.toReal_one]
    have h := W1p.norm_halfSpaceTrace_rpow_le hp a u
    rw [hr1] at h ⊢
    simpa [sub_self, Real.rpow_zero, Real.rpow_one] using h
  · have hr1 : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono hp hp1
    have hr0 : 0 < p.toReal := zero_lt_one.trans hr1
    rcases eq_or_lt_of_le (norm_nonneg (W1p.value u)) with hv0 | hvpos
    · have hu0 : u = 0 := W1p.ext_value <| by
        rw [norm_eq_zero.mp hv0.symm, ← W1p.valueL_apply, map_zero]
      rw [hu0, map_zero, norm_zero, Real.zero_rpow hr0.ne', ← W1p.gradientL_apply,
        map_zero, norm_zero, mul_zero]
    · rcases eq_or_lt_of_le (norm_nonneg (W1p.gradient u)) with hg0 | hgpos
      · rw [← hg0, mul_zero]
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        rw [zero_add]
        have hεpos : 0 < (p.toReal - 1) * ‖W1p.value u‖ ^ p.toReal / δ :=
          div_pos (mul_pos (sub_pos.2 hr1) (Real.rpow_pos_of_pos hvpos _)) hδ
        have hy := norm_halfSpaceTrace_rpow_le_young hp1 hp a hεpos u
        rw [← hg0, Real.zero_rpow hr0.ne', mul_zero, add_zero] at hy
        exact hy.trans_eq <| by
          have hne1 : p.toReal - 1 ≠ 0 := (sub_pos.2 hr1).ne'
          have hne2 : ‖W1p.value u‖ ^ p.toReal ≠ 0 := (Real.rpow_pos_of_pos hvpos _).ne'
          field_simp [hne1, hne2, hδ.ne']
      · refine (norm_halfSpaceTrace_rpow_le_young hp1 hp a (div_pos hvpos hgpos) u).trans_eq ?_
        have hVr : ‖W1p.value u‖ ^ p.toReal =
            ‖W1p.value u‖ ^ (p.toReal - 1) * ‖W1p.value u‖ := by
          conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
          rw [Real.rpow_add hvpos, Real.rpow_one]
        have hGr : ‖W1p.gradient u‖ ^ p.toReal =
            ‖W1p.gradient u‖ ^ (p.toReal - 1) * ‖W1p.gradient u‖ := by
          conv_lhs => rw [show p.toReal = (p.toReal - 1) + 1 by ring]
          rw [Real.rpow_add hgpos, Real.rpow_one]
        rw [Real.div_rpow hvpos.le hgpos.le, hVr, hGr]
        have hGne : ‖W1p.gradient u‖ ^ (p.toReal - 1) ≠ 0 :=
          (Real.rpow_pos_of_pos hgpos _).ne'
        field_simp [hvpos.ne', hgpos.ne', hGne]
        ring

/-- **Multiplicative Gagliardo--Nečas `L^p` trace inequality on a half-space**: for `1 ≤ p < ∞` and
every `u ∈ W^{1,p}(ℝ_+^a)`,
`‖γ_a u‖_{L^p(E)} ≤ p^{1/p} ‖u‖_{L^p(ℝ_+^a)}^{1 - 1/p} ‖u‖_{W^{1,p}(ℝ_+^a)}^{1/p}`. -/
theorem norm_halfSpaceTrace_le_mul_rpow_lp
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (a : ℝ)
    (u : W1p volume (normalHalfSpace (E := E) a) p) :
    ‖W1p.halfSpaceTrace hp a u‖ ≤
      p.toReal ^ (1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) *
        ‖u‖ ^ (1 / p.toReal) := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  have hbase : ‖W1p.halfSpaceTrace hp a u‖ ^ p.toReal ≤
      p.toReal * ‖W1p.value u‖ ^ (p.toReal - 1) * ‖u‖ :=
    (norm_halfSpaceTrace_rpow_le_mul_lp hp a u).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u)
        (mul_nonneg hr0.le (Real.rpow_nonneg (norm_nonneg _) _)))
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hbase
    (one_div_nonneg.2 hr0.le)
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one,
    Real.mul_rpow (mul_nonneg hr0.le (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _),
    Real.mul_rpow hr0.le (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg _), show (p.toReal - 1) * (1 / p.toReal) = 1 - 1 / p.toReal by
      field_simp] at hpow
  exact hpow

/-- **Multiplicative Gagliardo--Nečas `L^p` trace inequality on a `K`-Lipschitz epigraph**: for
`1 ≤ p < ∞` and every `u ∈ W^{1,p}(Ω_φ)`,
`‖γ_φ u‖_{L^p(E)} ≤ (p (1 + K))^{1/p} ‖u‖_{L^p(Ω_φ)}^{1 - 1/p} ‖u‖_{W^{1,p}(Ω_φ)}^{1/p}`. -/
theorem norm_normalEpigraphTrace_le_mul_rpow_lp
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (u : W1p volume (normalEpigraph φ) p) :
    ‖W1p.normalEpigraphTrace hp hφ u‖ ≤
      (p.toReal * (1 + K)) ^ (1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) *
        ‖u‖ ^ (1 / p.toReal) := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  let v := W1p.normalEpigraphEquivL hφ u
  have hmp : MeasurePreserving (graphFlattening φ φ.continuous).symm
      (volume.restrict (normalHalfSpace (E := E) 0)) (volume.restrict (normalEpigraph φ)) := by
    have hpre : ((normalHalfSpace (E := E) 0 : Opens _) : Set (WithLp 2 (ℝ × E))) =
        (graphFlattening φ φ.continuous).symm ⁻¹' (normalEpigraph φ : Set _) := by
      rw [← Homeomorph.image_eq_preimage_symm, coe_normalEpigraph, graphFlattening_image_lt]
      ext x; exact mem_normalHalfSpace 0 x
    exact hpre ▸ (measurePreserving_graphFlattening_symm φ φ.continuous).restrict_preimage
      (normalEpigraph φ).isOpen.measurableSet
  have hv_val : ‖W1p.value v‖ = ‖W1p.value u‖ := by
    rw [← Lp.norm_compMeasurePreserving (W1p.value u) hmp]
    exact congrArg norm <| Lp.ext <| (W1p.value_normalEpigraphEquivL_ae hφ u).trans
      (Lp.coeFn_compMeasurePreserving (W1p.value u) hmp).symm
  have hv_norm : ‖v‖ ^ (1 / p.toReal) ≤ (1 + K : ℝ) ^ (1 / p.toReal) * ‖u‖ ^ (1 / p.toReal) := by
    rw [← Real.mul_rpow (by positivity) (norm_nonneg u)]
    exact Real.rpow_le_rpow (norm_nonneg v) (W1p.norm_normalEpigraphEquivL_le hφ u)
      (one_div_nonneg.2 hr0.le)
  rw [W1p.normalEpigraphTrace_apply]
  calc ‖W1p.halfSpaceTrace hp 0 v‖
      ≤ p.toReal ^ (1 / p.toReal) * ‖W1p.value v‖ ^ (1 - 1 / p.toReal) *
          ‖v‖ ^ (1 / p.toReal) := norm_halfSpaceTrace_le_mul_rpow_lp hp 0 v
    _ ≤ p.toReal ^ (1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) *
          ((1 + K : ℝ) ^ (1 / p.toReal) * ‖u‖ ^ (1 / p.toReal)) := by
        rw [hv_val]
        exact mul_le_mul_of_nonneg_left hv_norm
          (mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg (norm_nonneg _) _))
    _ = (p.toReal * (1 + K)) ^ (1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) *
          ‖u‖ ^ (1 / p.toReal) := by
        rw [Real.mul_rpow hr0.le (by positivity)]
        ring

open scoped ContDiff in
private lemma norm_value_lipschitzChartLocalizeL_le_lp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖W1p.value (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u)‖ ≤ M * ‖W1p.value u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  let G := normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩
  let loc := W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u
  let F := (Ω : Set (WithLp 2 (ℝ × E))).indicator (fun x ↦ ‖W1p.value u x‖ ^ p.toReal)
  have hFi : Integrable F volume :=
    (integrable_indicator_iff Ω.isOpen.measurableSet).2
      ((Lp.memLp (W1p.value u)).integrable_norm_rpow hp0 hp)
  have hme : MeasurableEmbedding e.symm := e.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
  have hrpow : ‖W1p.value loc‖ ^ p.toReal ≤ (M * ‖W1p.value u‖) ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp, Real.mul_rpow hM (norm_nonneg _),
      ← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp]
    have hcongr : ∫ z in (G : Set _), ‖W1p.value loc z‖ ^ p.toReal =
        ∫ z in (G : Set _),
          ‖(Ω : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm z)‖ ^ p.toReal :=
      integral_congr_ae <| (W1p.value_lipschitzChartLocalizeL_ae h hψ hM hψM hgM hs u).mono
        fun _ hz ↦ by dsimp only [loc]; rw [hz]
    rw [hcongr]
    have hFcomp : Integrable (fun z ↦ M ^ p.toReal * F (e.symm z)) volume :=
      (e.symm.measurePreserving.integrable_comp_emb hme).2 hFi |>.const_mul _
    calc ∫ z in (G : Set _),
          ‖(Ω : Set _).indicator (fun x ↦ ψ x • W1p.value u x) (e.symm z)‖ ^ p.toReal
        ≤ ∫ z in (G : Set _), M ^ p.toReal * F (e.symm z) := by
          refine integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hFcomp.integrableOn
            (ae_of_all _ fun z ↦ ?_)
          by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
          · simp only [F, indicator_of_mem hzΩ, norm_smul, Real.norm_eq_abs]
            rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) (hψM _ hzΩ) hr0.le)
              (Real.rpow_nonneg (abs_nonneg _) _)
          · simp only [F, indicator_of_notMem hzΩ, norm_zero (E := ℝ), Real.zero_rpow hr0.ne',
              mul_zero, le_rfl]
      _ ≤ ∫ z, M ^ p.toReal * F (e.symm z) := setIntegral_le_integral hFcomp
            (ae_of_all _ fun _ ↦ mul_nonneg (Real.rpow_nonneg hM _)
              (indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))
      _ = M ^ p.toReal * ∫ x in (Ω : Set _), ‖W1p.value u x‖ ^ p.toReal := by
          rw [integral_const_mul, e.symm.measurePreserving.integral_comp hme,
            integral_indicator Ω.isOpen.measurableSet]
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hM (norm_nonneg _)) hr0).mp hrpow

open scoped ContDiff in
private lemma norm_lipschitzChartFrontierTrace_le_chartTrace_lp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L' : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L' e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u‖ ≤
      (((L' + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ (1 / p).toReal *
        ‖W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u‖ := by
  have hpatch := measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  have hm := e.measurable_snd_apply
  set g := W1p.lipschitzChartTrace hp h ψ hψ hM hψM hgM hs u
  set g' := Lp.LpToLpOfMeasureLeSMul (p := p) (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g
  set g'' := extendByZeroLpₗᵢ ℝ (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
    hpatch.nullMeasurableSet inter_subset_left
    (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ (e x).snd) (hm.measurePreserving _) g')
  have heq : W1p.lipschitzChartFrontierTrace hp h ψ hψ hM hψM hgM hs u = g'' := by
    apply Lp.ext
    have hcomp : (Lp.compMeasurePreservingₗᵢ ℝ (fun x ↦ (e x).snd) (hm.measurePreserving _) g' :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b)]
          fun x ↦ g (e x).snd := by
      filter_upwards [Lp.coeFn_compMeasurePreserving g' (hm.measurePreserving _),
        ae_of_ae_map hm.aemeasurable (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp)
          h.map_snd_euclideanHausdorffMeasure_frontier_inter_le g)] with x hx hx'
      rw [Lp.compMeasurePreservingₗᵢ_apply]; exact hx.trans hx'
    exact (W1p.lipschitzChartFrontierTrace_ae_eq hp h hψ hM hψM hgM hs u).trans
      ((coeFn_extendByZeroLpₗᵢ ℝ hpatch.nullMeasurableSet inter_subset_left _).trans
        (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq hpatch).1 hcomp))).symm
  have h1 : ‖g''‖ = ‖g'‖ := by
    dsimp only [g'']; rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  rw [heq, h1]
  have hop := Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p) (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  exact (Lp.LpToLpOfMeasureLeSMul (by simp)
    h.map_snd_euclideanHausdorffMeasure_frontier_inter_le).le_opNorm g |>.trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg g))

/-- **Global multiplicative `L^p` Sobolev trace inequality on bounded Lipschitz domains**: for
`1 ≤ p < ∞` and any bounded Lipschitz domain `Ω ⊂ ℝ × E`, there exists `C ≥ 0` such that
`‖γ_Ω u‖_{L^p(∂Ω, μ_{∂Ω})} ≤ C ‖u‖_{L^p(Ω)}^{1 - 1/p} ‖u‖_{W^{1,p}(Ω)}^{1/p}` for all
`u ∈ W^{1,p}(Ω)`. -/
theorem exists_norm_frontierTrace_le_mul_rpow_lp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C ≥ 0, ∀ u : W1p volume Ω p,
      ‖W1p.frontierTrace hp hΩ hb u‖ ≤
        C * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) * ‖u‖ ^ (1 / p.toReal) := by
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
  have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr
  have hexp1 : 0 ≤ 1 - 1 / p.toReal := sub_nonneg.2 (div_le_one hr0 |>.2 hr)
  have hexp2 : 0 ≤ 1 / p.toReal := one_div_nonneg.2 hr0.le
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨-, -, hψ₀Ω⟩, hψ_data, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_data
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i, ψ i x = 1 := fun x hx ↦ by
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  let Ti := fun i ↦ W1p.lipschitzChartFrontierTrace hp (hchart i)
    (ψ i) (hψ i) (hM i) (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i)
  have hTeq : ∑ i, Ti i = W1p.frontierTrace hp hΩ hb :=
    W1p.eq_frontierTrace hp hΩ hb (∑ i, Ti i) fun χ ↦
      W1p.sum_lipschitzChartFrontierTrace_ae_eq_of_continuousOn hp hchart hψ hM
        (fun i x _ ↦ hψM i x) (fun i x _ ↦ hgM i x) hs hsumF χ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ)
  let Ksurf : ℝ := (((L + 1 : ℝ≥0) ^ finrank ℝ E : ℝ≥0∞)).toReal ^ (1 / p).toReal
  have hKsurf : 0 ≤ Ksurf := by positivity
  let Kepi : ℝ := (p.toReal * (1 + L)) ^ (1 / p.toReal)
  have hKepi : 0 ≤ Kepi := Real.rpow_nonneg (by positivity) _
  let Ci : t → ℝ := fun i ↦
    Ksurf * Kepi * (M i) ^ (1 - 1 / p.toReal) * (2 * M i) ^ (1 / p.toReal)
  have hCi_nonneg (i : t) : 0 ≤ Ci i := mul_nonneg
    (mul_nonneg (mul_nonneg hKsurf hKepi) (Real.rpow_nonneg (hM i) _))
    (Real.rpow_nonneg (by linarith [hM i]) _)
  refine ⟨∑ i, Ci i, Finset.sum_nonneg fun i _ ↦ hCi_nonneg i, fun u ↦ ?_⟩
  rw [← hTeq, sum_apply]
  refine (norm_sum_le Finset.univ fun i ↦ Ti i u).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let loc := W1p.lipschitzChartLocalizeL (hchart i) (ψ i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h1 := norm_lipschitzChartFrontierTrace_le_chartTrace_lp hp (hchart i) (hψ i) (hM i)
    (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u
  have h2 : ‖W1p.lipschitzChartTrace hp (hchart i) (ψ i) (hψ i) (hM i)
      (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u‖ ≤
      Kepi * ‖W1p.value loc‖ ^ (1 - 1 / p.toReal) * ‖loc‖ ^ (1 / p.toReal) := by
    rw [W1p.lipschitzChartTrace_apply]
    exact norm_normalEpigraphTrace_le_mul_rpow_lp (hchart i).lipschitzWith hp loc
  have h3 : ‖W1p.value loc‖ ^ (1 - 1 / p.toReal) ≤
      (M i) ^ (1 - 1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) := by
    rw [← Real.mul_rpow (hM i) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (norm_value_lipschitzChartLocalizeL_le_lp hp (hchart i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u) hexp1
  have h4 : ‖loc‖ ^ (1 / p.toReal) ≤ (2 * M i) ^ (1 / p.toReal) * ‖u‖ ^ (1 / p.toReal) := by
    rw [← Real.mul_rpow (by linarith [hM i]) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      (W1p.norm_lipschitzChartLocalizeL_le (hchart i) (hψ i) (hM i)
        (fun x _ ↦ hψM i x) (fun x _ ↦ hgM i x) (hs i) u) hexp2
  have hMi_rpow : 0 ≤ (M i) ^ (1 - 1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) :=
    mul_nonneg (Real.rpow_nonneg (hM i) _) (Real.rpow_nonneg (norm_nonneg _) _)
  calc ‖Ti i u‖
      ≤ Ksurf * (Kepi * ‖W1p.value loc‖ ^ (1 - 1 / p.toReal) * ‖loc‖ ^ (1 / p.toReal)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hKsurf)
    _ ≤ Ksurf * (Kepi * ((M i) ^ (1 - 1 / p.toReal) * ‖W1p.value u‖ ^ (1 - 1 / p.toReal)) *
          ((2 * M i) ^ (1 / p.toReal) * ‖u‖ ^ (1 / p.toReal))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left h3 hKepi) h4
          (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hKepi hMi_rpow)) hKsurf
    _ = Ci i * ‖W1p.value u‖ ^ (1 - 1 / p.toReal) * ‖u‖ ^ (1 / p.toReal) := by
        dsimp only [Ci]; ring

/-- **Compactness of the `L^p` Sobolev boundary trace operator**
`W1p.frontierTrace : W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, μ_{∂Ω})` for `1 < p < ∞` on any bounded Lipschitz
domain `Ω ⊂ ℝ × E`. -/
theorem isCompactOperator_frontierTrace_lp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCompactOperator (W1p.frontierTrace hp hΩ hb) := by
  have hr1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hp hp1
  have hr0 : 0 < p.toReal := zero_lt_one.trans hr1
  obtain ⟨C, _, hC⟩ := exists_norm_frontierTrace_le_mul_rpow_lp hp hΩ hb
  have hK := W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (p := p) hΩ hb
  refine hK.of_norm_le_mul_rpow_mul_rpow
    (T₀ := (W1p.valueL (mu := volume) (Omega := Ω) (p := p)).toLinearMap)
    (ContinuousLinearMap.id ℝ (W1p volume Ω p))
    (T := (W1p.frontierTrace hp hΩ hb).toLinearMap)
    (C := C) (θ := 1 / p.toReal) (one_div_nonneg.2 hr0.le) ((div_lt_one hr0).2 hr1) fun u ↦ ?_
  simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, W1p.valueL_apply]
    using hC u

/-! ### Commutation of `frontierTrace` with Positive-Part Truncations -/

private lemma memLp_max_sub_zero {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ p ν) :
    MemLp (fun x ↦ max (f x - k) 0) p ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ max (f x - k) 0) ν :=
    ((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)
  refine (Lp.memLp f).norm.mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  simp only [Real.norm_eq_abs]
  rcases le_or_gt (f x - k) 0 with hxk | hxk
  · rw [max_eq_right hxk, abs_zero]
    exact abs_nonneg _
  · have hfx : 0 < f x := by linarith
    rw [max_eq_left hxk.le, abs_of_pos hxk, abs_of_pos hfx]
    linarith

private def truncAboveLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} {k : ℝ} (hk : 0 ≤ k) (f : Lp ℝ p ν) : Lp ℝ p ν :=
  (memLp_max_sub_zero hk f).toLp (fun x ↦ max (f x - k) 0)

private lemma continuous_truncAboveLp {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} (hk : 0 ≤ k) :
    Continuous (truncAboveLp (ν := ν) (p := p) hk) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (truncAboveLp hk f) (truncAboveLp hk g),
    (memLp_max_sub_zero hk f).coeFn_toLp, (memLp_max_sub_zero hk g).coeFn_toLp,
    Lp.coeFn_sub f g] with x hsub1 hf hg hsub2
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply]
  dsimp only [truncAboveLp]
  rw [hf, hg, Real.norm_eq_abs, Real.norm_eq_abs]
  simpa only [sub_sub_sub_cancel_right] using abs_max_sub_max_le_abs (f x - k) (g x - k) 0

/-- **Commutation of `frontierTrace` with positive truncation above `k ≥ 0`**: for `1 ≤ p < ∞` and
every `u ∈ W^{1,p}(Ω)` on a bounded Lipschitz domain `Ω ⊂ ℝ × E`,
`γ_Ω((u - k)^+) = (γ_Ω u - k)^+` almost everywhere for frontier Hausdorff surface measure. -/
theorem frontierTrace_posPartAbove_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω p) :
    W1p.frontierTrace hp hΩ hb (W1p.posPartAbove hp hk u) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ max (W1p.frontierTrace hp hΩ hb u x - k) 0 := by
  let σ := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have heq : W1p.frontierTrace hp hΩ hb (W1p.posPartAbove hp hk u) =
      truncAboveLp (ν := σ) hk (W1p.frontierTrace hp hΩ hb u) := by
    refine (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb).induction_on u
      (isClosed_eq
        ((W1p.frontierTrace hp hΩ hb).continuous.comp (W1p.continuous_posPartAbove hp hk))
        ((continuous_truncAboveLp hk).comp (W1p.frontierTrace hp hΩ hb).continuous))
      fun φ ↦ Lp.ext ?_
    let uφ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
    have hvalφ : W1p.value uφ =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] φ :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
    have hval_pos : W1p.value (W1p.posPartAbove hp hk uφ) =ᵐ[
        volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] fun x ↦ max (φ x - k) 0 :=
      (W1p.value_posPartAbove_ae hp hk uφ).trans (hvalφ.mono fun _ hx ↦ by dsimp only; rw [hx])
    have hcont_pos : ContinuousOn (fun x : WithLp 2 (ℝ × E) ↦ max (φ x - k) 0)
        (closure (Ω : Set (WithLp 2 (ℝ × E)))) :=
      ((φ.continuous.sub continuous_const).max continuous_const).continuousOn
    have htr_lhs := W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb hcont_pos hval_pos
    have htr_φ := W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb φ.continuous.continuousOn hvalφ
    filter_upwards [htr_lhs, (memLp_max_sub_zero hk (W1p.frontierTrace hp hΩ hb uφ)).coeFn_toLp,
      htr_φ] with x hx1 hx2 hx3
    change W1p.frontierTrace hp hΩ hb (W1p.posPartAbove hp hk uφ) x =
      truncAboveLp hk (W1p.frontierTrace hp hΩ hb uφ) x
    rw [hx1, truncAboveLp, hx2, hx3]
  exact (EventuallyEq.of_eq (congrArg (fun f : Lp ℝ p σ ↦ (f : WithLp 2 (ℝ × E) → ℝ)) heq)).trans
    (memLp_max_sub_zero hk _).coeFn_toLp

/-- **Commutation of `frontierTrace` with positive part `u^+`**: for `1 ≤ p < ∞` and every
`u ∈ W^{1,p}(Ω)` on a bounded Lipschitz domain `Ω ⊂ ℝ × E`, `γ_Ω(u^+) = (γ_Ω u)^+` almost
everywhere for frontier Hausdorff surface measure. -/
theorem frontierTrace_posPart_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω p) :
    W1p.frontierTrace hp hΩ hb (W1p.posPart hp u) =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ max (W1p.frontierTrace hp hΩ hb u x) 0 := by
  rw [← W1p.posPartAbove_zero hp u]
  simpa only [sub_zero] using frontierTrace_posPartAbove_ae hp hΩ hb (le_refl (0 : ℝ)) u

end ModelSpaceTrace

/-! ### Part 2: Euclidean `L^p` Boundary Traces, Partial Traces, and Mixed-Dirichlet Theory -/

section EuclidHelpers

private def lpMeasureRestrictCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Γ : Set α) :
    Lp ℝ p μ →L[ℝ] Lp ℝ p (μ.restrict Γ) :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))

private theorem coeFn_lpMeasureRestrictCLM {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Γ : Set α) (f : Lp ℝ p μ) :
    lpMeasureRestrictCLM μ Γ f =ᵐ[μ.restrict Γ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := p) (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ)) f

private theorem norm_lpMeasureRestrictCLM_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (Γ : Set α) (f : Lp ℝ p μ) :
    ‖lpMeasureRestrictCLM μ Γ f‖ ≤ ‖f‖ := by
  have hop : ‖lpMeasureRestrictCLM (p := p) μ Γ‖ ≤ 1 := by
    simpa [lpMeasureRestrictCLM] using Lp.norm_LpToLpOfMeasureLeSMul_le (E := ℝ) (p := p)
      (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using (Measure.restrict_le_self : μ.restrict Γ ≤ μ))
  exact ((lpMeasureRestrictCLM μ Γ).le_opNorm f).trans
    ((mul_le_mul_of_nonneg_right hop (norm_nonneg f)).trans_eq (one_mul _))

private abbrev splitOpensEuclid {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d))),
    (euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private theorem splitOpensEuclid_eq_preimage {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpensEuclid hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹'
        (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private theorem measurePreserving_euclideanSplitEquiv_surface_lp {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (euclideanSplitEquiv hd)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpensEuclid hd Ω :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))) := by
  have hmp_all : MeasurePreserving (euclideanSplitEquiv hd)
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
      (μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
        Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
    refine ⟨(euclideanSplitEquiv hd).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (euclideanSplitEquiv hd).continuous.measurable hs,
      finrank_euclideanSpace_fin]
    have hpre : euclideanSplitEquiv hd ⁻¹' s = (euclideanSplitEquiv hd).symm '' s := by
      ext x
      exact ⟨fun hx ↦ ⟨euclideanSplitEquiv hd x, hx, (euclideanSplitEquiv hd).symm_apply_apply x⟩,
        fun ⟨y, hy, hyx⟩ ↦ by
          rw [← hyx, Set.mem_preimage, (euclideanSplitEquiv hd).apply_symm_apply]; exact hy⟩
    rw [hpre]; exact (euclideanSplitEquiv hd).symm.isometry.euclideanHausdorffMeasure_image s
  have hfr : (euclideanSplitEquiv hd) ⁻¹'
      frontier (splitOpensEuclid hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    change (euclideanSplitEquiv hd) ⁻¹'
        frontier ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set (EuclideanSpace ℝ (Fin d)))) =
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_frontier]
    exact (euclideanSplitEquiv hd).injective.preimage_image _
  rw [euclideanSurfaceMeasure_def, ← hfr]
  exact hmp_all.restrict_preimage isClosed_frontier.measurableSet

private theorem measurePreserving_euclideanSplitEquiv_volume_restrict {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (euclideanSplitEquiv hd)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict
        (splitOpensEuclid hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := by
  have hpre : (euclideanSplitEquiv hd) ⁻¹'
      (splitOpensEuclid hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) =
      (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (euclideanSplitEquiv hd).injective.preimage_image _
  rw [← hpre]
  exact (measurePreserving_euclideanSplitEquiv hd).restrict_preimage
    (splitOpensEuclid hd Ω).isOpen.measurableSet

private theorem compAffineIsometryEquivL_posPartAbove
    {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
    [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F'] {U : Opens F} {V : Opens F'}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k)
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (u : W1p volume V p) :
    W1p.compAffineIsometryEquivL g hUV (W1p.posPartAbove hp hk u) =
      W1p.posPartAbove hp hk (W1p.compAffineIsometryEquivL g hUV u) := by
  refine W1p.ext_value (Lp.ext ?_)
  have hmp : MeasurePreserving g (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have h1 := g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    rwa [← hUV] at h1
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hUV (W1p.posPartAbove hp hk u),
    hmp.quasiMeasurePreserving.ae (W1p.value_posPartAbove_ae hp hk u),
    W1p.value_posPartAbove_ae hp hk (W1p.compAffineIsometryEquivL g hUV u),
    W1p.value_compAffineIsometryEquivL_ae g hUV u] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4]

end EuclidHelpers

section EuclidTraceAndMixedDirichlet

variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical Euclidean `L^p` boundary trace
`W^{1,p}(Ω) →L[ℝ] L^p(∂Ω, σ_∂)` (`1 ≤ p < ∞`) on a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`),
conjugating `TauCeti.W1p.frontierTrace` by `euclideanSplitEquiv`. -/
def frontierTraceEuclidLp (hp : p ≠ ∞) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ p (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let pullL := W1p.compAffineIsometryEquivL (p := p)
    (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (splitOpensEuclid_eq_preimage hd Ω)
  let tr' := W1p.frontierTrace (Ω := splitOpensEuclid hd Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface_lp hd Ω)).toContinuousLinearMap
  backL.comp (tr'.comp pullL)

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`), if `u ∈ W^{1,p}(Ω)` (`1 ≤ p < ∞`) agrees
almost everywhere on `Ω` with `f` continuous on `closure Ω`, then
`frontierTraceEuclidLp hd hΩ hp u =ᵐ[σ_∂] f`. -/
theorem frontierTraceEuclidLp_ae_eq_of_continuousOn (hp : p ≠ ∞) {u : W1p volume Ω p}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    frontierTraceEuclidLp hd hΩ hp u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_surface_lp hd Ω
  let u' := W1p.compAffineIsometryEquivL e.symm (splitOpensEuclid_eq_preimage hd Ω) u
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  have hcl : MapsTo e.symm
      (closure (splitOpensEuclid hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun y hy ↦ by
    change y ∈ closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure] at hy
    rcases hy with ⟨x, hx, rfl⟩
    change e.symm (euclideanSplitEquiv hd x) ∈ _
    rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict
        (splitOpensEuclid hd Ω : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have h1 := e.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
    rwa [(splitOpensEuclid_eq_preimage hd Ω).symm] at h1
  have hu' : W1p.value u' =ᵐ[volume.restrict (splitOpensEuclid hd Ω : Set _)]
      fun y ↦ f (e.symm y) :=
    (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpensEuclid_eq_preimage hd Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu)
  have htr' := W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitOpensEuclid hd Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2 (hf.comp e.symm.continuous.continuousOn hcl) hu'
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (W1p.frontierTrace (Ω := splitOpensEuclid hd Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2 u') hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp
    (W1p.frontierTrace (Ω := splitOpensEuclid hd Ω) (p := p) hp
      hLD.choose_spec.1 hLD.choose_spec.2 u')) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hsymm x]

/-- Kernel characterization: for `1 ≤ p < ∞`, `u ∈ W^{1,p}_0(Ω)` if and only if
`frontierTraceEuclidLp hd hΩ hp u = 0`. -/
theorem mem_w1p0Submodule_iff_frontierTraceEuclidLp_eq_zero (hp : p ≠ ∞)
    (u : W1p volume Ω p) :
    u ∈ w1p0Submodule volume Ω p ↔ frontierTraceEuclidLp hd hΩ hp u = 0 := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface_lp hd Ω)
  have hdef : frontierTraceEuclidLp hd hΩ hp u =
      backLI (W1p.frontierTrace (Ω := splitOpensEuclid hd Ω) (p := p) hp
        hLD.choose_spec.1 hLD.choose_spec.2
        (W1p.compAffineIsometryEquivL e.symm (splitOpensEuclid_eq_preimage hd Ω) u)) := rfl
  rw [W1p.mem_w1p0Submodule_iff_frontierTrace_compAffineIsometryEquivL_eq_zero
    (Ω := splitOpensEuclid hd Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2 e (splitOpensEuclid_eq_preimage hd Ω) u, hdef]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ backLI.injective (by simpa using h)⟩

/-- The kernel of `frontierTraceEuclidLp hd hΩ hp` equals `(w1p0Submodule volume Ω p).toSubmodule`.
-/
theorem ker_frontierTraceEuclidLp (hp : p ≠ ∞) :
    (frontierTraceEuclidLp hd hΩ hp).ker = (w1p0Submodule volume Ω p).toSubmodule := by
  ext u
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ClosedSubmodule.mem_toSubmodule_iff,
    mem_w1p0Submodule_iff_frontierTraceEuclidLp_eq_zero hd hΩ hp]

/-- **Compactness of `frontierTraceEuclidLp`** for `1 < p < ∞` on bounded Lipschitz domains. -/
theorem isCompactOperator_frontierTraceEuclidLp (hp1 : 1 < p) (hp : p ≠ ∞) :
    IsCompactOperator (frontierTraceEuclidLp hd hΩ hp) := by
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let pullL := W1p.compAffineIsometryEquivL (p := p)
    (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm (splitOpensEuclid_eq_preimage hd Ω)
  let backL := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
    (measurePreserving_euclideanSplitEquiv_surface_lp hd Ω)).toContinuousLinearMap
  exact ((isCompactOperator_frontierTrace_lp hp1 hp hLD.choose_spec.1 hLD.choose_spec.2).comp_clm
    pullL).clm_comp backL

/-- `frontierTraceEuclidLp` commutes almost everywhere with positive truncation above `k ≥ 0`. -/
theorem frontierTraceEuclidLp_posPartAbove_ae (hp : p ≠ ∞) {k : ℝ} (hk : 0 ≤ k)
    (u : W1p volume Ω p) :
    frontierTraceEuclidLp hd hΩ hp (W1p.posPartAbove hp hk u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max (frontierTraceEuclidLp hd hΩ hp u x - k) 0 := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_surface_lp hd Ω
  let pullL := W1p.compAffineIsometryEquivL (p := p) e.symm (splitOpensEuclid_eq_preimage hd Ω)
  let tr' := W1p.frontierTrace (Ω := splitOpensEuclid hd Ω) (p := p) hp
    hLD.choose_spec.1 hLD.choose_spec.2
  let backLI := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd) hmp
  let v := pullL u
  have hcomm : pullL (W1p.posPartAbove hp hk u) = W1p.posPartAbove hp hk v :=
    compAffineIsometryEquivL_posPartAbove hp hk e.symm (splitOpensEuclid_eq_preimage hd Ω) u
  have heq_lhs : frontierTraceEuclidLp hd hΩ hp (W1p.posPartAbove hp hk u) =
      Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp (tr' (W1p.posPartAbove hp hk v)) := by
    have h1 : frontierTraceEuclidLp hd hΩ hp (W1p.posPartAbove hp hk u) =
        backLI (tr' (pullL (W1p.posPartAbove hp hk u))) := rfl
    exact (h1.trans (congrArg (fun w ↦ backLI (tr' w)) hcomm)).trans
      (Lp.compMeasurePreservingₗᵢ_apply ℝ hmp _)
  have heq_rhs : frontierTraceEuclidLp hd hΩ hp u =
      Lp.compMeasurePreserving (euclideanSplitEquiv hd) hmp (tr' v) :=
    Lp.compMeasurePreservingₗᵢ_apply ℝ hmp (tr' v)
  rw [heq_lhs, heq_rhs]
  filter_upwards [Lp.coeFn_compMeasurePreserving (tr' (W1p.posPartAbove hp hk v)) hmp,
    Lp.coeFn_compMeasurePreserving (tr' v) hmp,
    hmp.quasiMeasurePreserving.ae
      (frontierTrace_posPartAbove_ae hp hLD.choose_spec.1 hLD.choose_spec.2 hk v)]
    with x hx1 hx2 hx3
  exact hx1.trans (hx3.trans (congrArg (fun s ↦ max (s - k) 0) hx2.symm))

/-- `frontierTraceEuclidLp` commutes almost everywhere with positive part `W1p.posPart`. -/
theorem frontierTraceEuclidLp_posPart_ae (hp : p ≠ ∞) (u : W1p volume Ω p) :
    frontierTraceEuclidLp hd hΩ hp (W1p.posPart hp u) =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ max (frontierTraceEuclidLp hd hΩ hp u x) 0 := by
  rw [← W1p.posPartAbove_zero hp u]
  simpa only [sub_zero] using frontierTraceEuclidLp_posPartAbove_ae hd hΩ hp (le_refl (0 : ℝ)) u

/-- Scalar partial `L^p` boundary trace
`γ_Γ : W^{1,p}(Ω) →L[ℝ] L^p(Γ, σ_∂ ⌞ Γ)` (`1 ≤ p < ∞`) onto an arbitrary subset `Γ ⊆ ℝ^d`. -/
def partialBoundaryTraceLp (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    W1p volume Ω p →L[ℝ]
      Lp ℝ p ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ) :=
  (lpMeasureRestrictCLM (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) Γ).comp
    (frontierTraceEuclidLp hd hΩ hp)

/-- Almost everywhere with respect to `σ_∂ ⌞ Γ`, `partialBoundaryTraceLp` agrees with
`frontierTraceEuclidLp`. -/
theorem partialBoundaryTraceLp_ae_eq (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω p) :
    partialBoundaryTraceLp hd hΩ hp Γ u =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      frontierTraceEuclidLp hd hΩ hp u :=
  coeFn_lpMeasureRestrictCLM _ Γ (frontierTraceEuclidLp hd hΩ hp u)

/-- Restricting the Euclidean `L^p` frontier trace to `Γ` does not increase the `L^p` norm. -/
theorem norm_partialBoundaryTraceLp_le (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω p) :
    ‖partialBoundaryTraceLp hd hΩ hp Γ u‖ ≤ ‖frontierTraceEuclidLp hd hΩ hp u‖ :=
  norm_lpMeasureRestrictCLM_le _ Γ (frontierTraceEuclidLp hd hΩ hp u)

/-- **Compactness of `partialBoundaryTraceLp`** for `1 < p < ∞` on bounded Lipschitz domains. -/
theorem isCompactOperator_partialBoundaryTraceLp (hp1 : 1 < p) (hp : p ≠ ∞)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompactOperator (partialBoundaryTraceLp hd hΩ hp Γ) :=
  (isCompactOperator_frontierTraceEuclidLp hd hΩ hp1 hp).clm_comp
    (lpMeasureRestrictCLM (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) Γ)

/-- `partialBoundaryTraceLp` commutes almost everywhere with positive truncation above `k ≥ 0`. -/
theorem partialBoundaryTraceLp_posPartAbove_ae (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    {k : ℝ} (hk : 0 ≤ k) (u : W1p volume Ω p) :
    partialBoundaryTraceLp hd hΩ hp Γ (W1p.posPartAbove hp hk u) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ max (partialBoundaryTraceLp hd hΩ hp Γ u x - k) 0 := by
  filter_upwards [partialBoundaryTraceLp_ae_eq hd hΩ hp Γ (W1p.posPartAbove hp hk u),
    ae_restrict_of_ae (frontierTraceEuclidLp_posPartAbove_ae hd hΩ hp hk u),
    partialBoundaryTraceLp_ae_eq hd hΩ hp Γ u] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]

/-- `partialBoundaryTraceLp` commutes almost everywhere with positive part `W1p.posPart`. -/
theorem partialBoundaryTraceLp_posPart_ae (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω p) :
    partialBoundaryTraceLp hd hΩ hp Γ (W1p.posPart hp u) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ]
      fun x ↦ max (partialBoundaryTraceLp hd hΩ hp Γ u x) 0 := by
  rw [← W1p.posPartAbove_zero hp u]
  simpa only [sub_zero] using partialBoundaryTraceLp_posPartAbove_ae hd hΩ hp Γ (le_refl (0 : ℝ)) u

/-- Scalar mixed-Dirichlet Sobolev subspace
`W^{1,p}_Γ(Ω) := ker (partialBoundaryTraceLp hd hΩ hp Γ)` of functions in `W^{1,p}(Ω)` (`1 ≤ p < ∞`)
whose boundary trace vanishes `σ_∂`-almost everywhere on `Γ`. -/
def mixedDirichletSubmoduleLp (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (W1p volume Ω p) :=
  (partialBoundaryTraceLp hd hΩ hp Γ).ker

/-- Definitional unfolding of `mixedDirichletSubmoduleLp`. -/
theorem mixedDirichletSubmoduleLp_def (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    mixedDirichletSubmoduleLp hd hΩ hp Γ = (partialBoundaryTraceLp hd hΩ hp Γ).ker := by rfl

@[simp, grind =]
theorem mem_mixedDirichletSubmoduleLp_iff (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d)))
    (u : W1p volume Ω p) :
    u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ ↔ partialBoundaryTraceLp hd hΩ hp Γ u = 0 := by rfl

/-- `mixedDirichletSubmoduleLp hd hΩ hp Γ` is norm-closed in `W^{1,p}(Ω)`. -/
instance isClosed_mixedDirichletSubmoduleLp (hp : p ≠ ∞) (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    IsClosed (mixedDirichletSubmoduleLp hd hΩ hp Γ : Set (W1p volume Ω p)) :=
  (partialBoundaryTraceLp hd hΩ hp Γ).isClosed_ker

/-- `mixedDirichletSubmoduleLp hd hΩ hp Γ` is a complete real Banach space. -/
instance completeSpace_mixedDirichletSubmoduleLp (hp : p ≠ ∞)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (mixedDirichletSubmoduleLp hd hΩ hp Γ) :=
  (isClosed_mixedDirichletSubmoduleLp hd hΩ hp Γ).completeSpace_coe

/-- Every homogeneous Dirichlet Sobolev function `u ∈ W^{1,p}_0(Ω)` lies in
`mixedDirichletSubmoduleLp hd hΩ hp Γ` for every boundary subset `Γ`. -/
theorem w1p0Submodule_le_mixedDirichletSubmoduleLp (hp : p ≠ ∞)
    (Γ : Set (EuclideanSpace ℝ (Fin d))) :
    (w1p0Submodule volume Ω p).toSubmodule ≤ mixedDirichletSubmoduleLp hd hΩ hp Γ := by
  intro u hu
  rw [ClosedSubmodule.mem_toSubmodule_iff,
    mem_w1p0Submodule_iff_frontierTraceEuclidLp_eq_zero hd hΩ hp] at hu
  rw [mem_mixedDirichletSubmoduleLp_iff]
  exact norm_le_zero_iff.mp <| by
    simpa [hu] using norm_partialBoundaryTraceLp_le hd hΩ hp Γ u

/-- Truncation above `k ≥ 0` preserves membership in `mixedDirichletSubmoduleLp`. -/
theorem posPartAbove_mem_mixedDirichletSubmoduleLp (hp : p ≠ ∞)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {k : ℝ} (hk : 0 ≤ k) {u : W1p volume Ω p}
    (hu : u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ) :
    W1p.posPartAbove hp hk u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ := by
  rw [mem_mixedDirichletSubmoduleLp_iff] at hu ⊢
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [partialBoundaryTraceLp_posPartAbove_ae hd hΩ hp Γ hk u,
    Lp.eq_zero_iff_ae_eq_zero.mp hu] with x hx hx0
  rw [hx, hx0, Pi.zero_apply, zero_sub, max_eq_right (neg_nonpos.mpr hk)]

/-- Positive-part truncation preserves membership in `mixedDirichletSubmoduleLp`. -/
theorem posPart_mem_mixedDirichletSubmoduleLp (hp : p ≠ ∞)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {u : W1p volume Ω p}
    (hu : u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ) :
    W1p.posPart hp u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ := by
  rw [← W1p.posPartAbove_zero hp u]
  exact posPartAbove_mem_mixedDirichletSubmoduleLp hd hΩ hp (le_refl (0 : ℝ)) hu

end EuclidTraceAndMixedDirichlet

/-! ### Part 3: Euclidean Rellich--Kondrachov, Morrey Continuity, `p`-Poincaré, and Smooth Lifts -/

section EuclidEmbeddingsAndPoincare

private lemma finrank_withLp_prod_euclid {d : ℕ} (hd : 0 < d) :
    finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) = d := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (d - 1)))).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  omega

/-- **Euclidean Rellich--Kondrachov compactness**: on any bounded Lipschitz domain `Ω ⊆ ℝ^d`
(`0 < d`) and for every `1 ≤ p ≤ ∞`, `W1p.valueL : W^{1,p}(Ω) →L[ℝ] L^p(Ω)` is compact. -/
theorem isCompactOperator_w1pValueL_euclid {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := p)) := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp_vol := measurePreserving_euclideanSplitEquiv_volume_restrict hd Ω
  let pullL := W1p.compAffineIsometryEquivL (p := p) e.symm (splitOpensEuclid_eq_preimage hd Ω)
  let val' := W1p.valueL (mu := volume) (Omega := splitOpensEuclid hd Ω) (p := p)
  let backLp := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := p) ℝ (euclideanSplitEquiv hd)
    hmp_vol).toContinuousLinearMap
  have hK' : IsCompactOperator val' :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith (Ω := splitOpensEuclid hd Ω) (p := p)
      hLD.choose_spec.1 hLD.choose_spec.2
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  have heq : W1p.valueL (mu := volume) (Omega := Ω) (p := p) = backLp.comp (val'.comp pullL) := by
    ext1 u
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (val' (pullL u)) hmp_vol,
      hmp_vol.quasiMeasurePreserving.ae
        (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpensEuclid_eq_preimage hd Ω) u)]
      with x hx1 hx2
    simp only [ContinuousLinearMap.comp_apply, val', W1p.valueL_apply, backLp,
      LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] at hx1 ⊢
    rw [hx1, Function.comp_apply, hx2, hsymm x]
  rw [heq]
  exact (hK'.comp_clm pullL).clm_comp backLp

/-- **Subcritical Euclidean Rellich--Kondrachov compactness**: on a bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), if `1 ≤ p ≤ ∞` and `1 ≤ q < ∞` satisfy `p⁻¹ < q⁻¹ + d⁻¹`, then there exists
a compact continuous linear embedding `S : W^{1,p}(Ω) →L[ℝ] L^q(Ω)` representing `W1p.value`. -/
theorem exists_isCompactOperator_lp_euclid {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hpq : p⁻¹ < q⁻¹ + (d : ℝ≥0∞)⁻¹) :
    ∃ S : W1p volume Ω p →L[ℝ] Lp ℝ q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      IsCompactOperator S ∧
        ∀ u, S u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] W1p.value u := by
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp_vol := measurePreserving_euclideanSplitEquiv_volume_restrict hd Ω
  let pullL := W1p.compAffineIsometryEquivL (p := p) e.symm (splitOpensEuclid_eq_preimage hd Ω)
  let backLq := (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := q) ℝ (euclideanSplitEquiv hd)
    hmp_vol).toContinuousLinearMap
  have hpq' : p⁻¹ < q⁻¹ + (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0∞)⁻¹ := by
    rwa [finrank_withLp_prod_euclid hd]
  obtain ⟨S', hK', hS'⟩ := W1p.exists_isCompactOperator_of_isLipschitzDomainWith
    (Ω := splitOpensEuclid hd Ω) (p := p) hq hpq' hLD.choose_spec.1 hLD.choose_spec.2
  refine ⟨backLq.comp (S'.comp pullL), (hK'.comp_clm pullL).clm_comp backLq, fun u ↦ ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (S' (pullL u)) hmp_vol,
    hmp_vol.quasiMeasurePreserving.ae (hS' (pullL u)),
    hmp_vol.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpensEuclid_eq_preimage hd Ω) u)]
    with x hx1 hx2 hx3
  simp only [ContinuousLinearMap.comp_apply, backLq, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply]
  dsimp only [Function.comp_apply, pullL] at hx1 hx2 hx3 ⊢
  rw [hx1, hx2, hx3, hsymm x]

/-- **Morrey boundary continuity on Euclidean Lipschitz domains**: when `d < p < ∞`, every
`u ∈ W^{1,p}(Ω)` agrees `volume`-almost everywhere on `Ω` with a function `f` continuous on
`closure Ω` whose restriction agrees `σ_∂`-almost everywhere with `frontierTraceEuclidLp`. -/
theorem exists_continuousOn_frontierTraceEuclidLp_ae_eq {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hdp : (d : ℝ) < p.toReal) (u : W1p volume Ω p) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
        W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f ∧
        frontierTraceEuclidLp hd hΩ hp u =ᵐ[
          euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  lift p to ℝ≥0 using hp
  have hdp' : (finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) : ℝ≥0) < p := by
    rw [finrank_withLp_prod_euclid hd]
    exact_mod_cast hdp
  let e := (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hsymm : ∀ x, e.symm (euclideanSplitEquiv hd x) = x := fun x ↦ e.symm_apply_apply x
  let hLD := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp_vol := measurePreserving_euclideanSplitEquiv_volume_restrict hd Ω
  let pullL := W1p.compAffineIsometryEquivL (p := (p : ℝ≥0∞)) e.symm
    (splitOpensEuclid_eq_preimage hd Ω)
  obtain ⟨f', hf', hu'⟩ := W1p.exists_continuousOn_closure_ae_eq_of_isLipschitzDomainWith
    (Ω := splitOpensEuclid hd Ω) hdp' hLD.choose_spec.1 hLD.choose_spec.2 (pullL u)
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ f' (euclideanSplitEquiv hd x)
  have hmaps : MapsTo (euclideanSplitEquiv hd)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (closure (splitOpensEuclid hd Ω :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))) := fun x hx ↦ by
    change euclideanSplitEquiv hd x ∈
      closure ((euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _))
    rw [← (euclideanSplitEquiv hd).toHomeomorph.image_closure]
    exact mem_image_of_mem _ hx
  have hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    hf'.comp (euclideanSplitEquiv hd).continuous.continuousOn hmaps
  have hu : W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
    filter_upwards [hmp_vol.quasiMeasurePreserving.ae
      (W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpensEuclid_eq_preimage hd Ω) u),
      hmp_vol.quasiMeasurePreserving.ae hu'] with x hx1 hx2
    dsimp only [Function.comp_apply, pullL] at hx1 hx2
    rw [hsymm x] at hx1
    exact hx1.symm.trans hx2
  exact ⟨f, hf, hu, frontierTraceEuclidLp_ae_eq_of_continuousOn hd hΩ hp hf hu⟩

private theorem disjoint_ker_gradientL_mixedDirichletSubmoduleLp {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    Disjoint (W1p.gradientL (mu := volume) (Omega := Ω) (p := p)).ker
      (mixedDirichletSubmoduleLp hd hΩ hp Γ) := by
  rw [Submodule.disjoint_def]
  intro u hu_grad hu_dir
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, W1p.gradientL_apply] at hu_grad
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hu_grad
  have htr : frontierTraceEuclidLp hd hΩ hp u =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c :=
    frontierTraceEuclidLp_ae_eq_of_continuousOn hd hΩ hp continuousOn_const hc
  have hpart : partialBoundaryTraceLp hd hΩ hp Γ u = 0 :=
    (mem_mixedDirichletSubmoduleLp_iff hd hΩ hp Γ u).mp hu_dir
  have hzero : (partialBoundaryTraceLp hd hΩ hp Γ u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ] 0 := by
    rw [hpart]
    exact Lp.coeFn_zero ℝ p _
  have hne :
      (ae ((euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ)).NeBot :=
    ae_neBot.mpr (by rw [ne_eq, Measure.restrict_eq_zero]; exact hΓ.ne')
  have hc_ae : ∀ᵐ _x ∂(euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ,
      c = 0 := by
    filter_upwards [partialBoundaryTraceLp_ae_eq hd hΩ hp Γ u, ae_restrict_of_ae htr, hzero]
      with x hx1 hx2 hx3
    rw [← hx2, ← hx1, hx3, Pi.zero_apply]
  have hc0 : c = 0 := hc_ae.exists.choose_spec
  refine W1p.ext_value ?_
  rw [← W1p.valueL_apply, ← W1p.valueL_apply, map_zero, W1p.valueL_apply]
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
  filter_upwards [hc] with x hx
  rw [hx, hc0]
  rfl

/-- **Mixed-Dirichlet `p`-Poincaré inequality**: on any preconnected bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), for `1 ≤ p < ∞` and any boundary subset `Γ` with `0 < σ_∂(Γ)`, there exists
`C > 0` such that `C * ‖u‖ ≤ ‖W1p.gradient u‖` for all `u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ`.
-/
theorem exists_poincare_mixedDirichletSubmoduleLp {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓ : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ,
      C * ‖u‖ ≤ ‖W1p.gradient u‖ := by
  have hK : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := p)) :=
    isCompactOperator_w1pValueL_euclid hd hΩ
  have hbound : ∀ u : W1p volume Ω p,
      ‖u‖ ≤ 1 * ‖W1p.gradientL (mu := volume) (Omega := Ω) (p := p) u‖ +
        ‖W1p.valueL (mu := volume) (Omega := Ω) (p := p) u‖ := fun u ↦ by
    rw [one_mul, add_comm, W1p.gradientL_apply, W1p.valueL_apply]
    exact W1p.norm_le_norm_value_add_norm_gradient u
  obtain ⟨c, hc, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (W1p.gradientL (mu := volume) (Omega := Ω) (p := p)) hK hbound
    (isClosed_mixedDirichletSubmoduleLp hd hΩ hp Γ)
    (disjoint_ker_gradientL_mixedDirichletSubmoduleLp hd hΩ hconn hp hΓ)
  refine ⟨c, hc, fun u hu ↦ ?_⟩
  simpa only [W1p.gradientL_apply] using hlin u hu

/-- **Smooth constant boundary lift across disjoint boundary closures**: if `closure Γ₁` and
`closure Γ₃` are disjoint, then for every `b ∈ ℝ` and `1 ≤ p < ∞` on a bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), there exists `u₀ ∈ W^{1,p}(Ω)` vanishing in trace on `Γ₁` whose partial trace
on `Γ₃` equals the constant `b` almost everywhere. -/
theorem exists_w1p_boundary_const_of_disjoint_closure {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {Γ₁ Γ₃ : Set (EuclideanSpace ℝ (Fin d))}
    (hdisj : Disjoint (closure Γ₁) (closure Γ₃)) (b : ℝ) :
    ∃ u₀ : W1p volume Ω p,
      u₀ ∈ mixedDirichletSubmoduleLp hd hΩ hp Γ₁ ∧
        partialBoundaryTraceLp hd hΩ hp Γ₃ u₀ =ᵐ[
          (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃]
          fun _ ↦ b := by
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  let K₃ : Set (EuclideanSpace ℝ (Fin d)) :=
    closure Γ₃ ∩ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hK₃ : IsCompact K₃ :=
    hbdd.isCompact_closure.of_isClosed_subset (isClosed_closure.inter isClosed_closure)
      inter_subset_right
  have hK₃_sub : K₃ ⊆ (closure Γ₁)ᶜ := fun x hx hx₁ ↦
    Set.disjoint_left.mp hdisj hx₁ hx.1
  obtain ⟨ψ, hψ, -, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
    hK₃.exists_contDiff_cutoff isClosed_closure.isOpen_compl hK₃_sub
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    TestFunction.mk (fun x ↦ b * ψ x) (contDiff_const.mul hψ) hψ_cpt.mul_left (subset_univ _)
  let u₀ : W1p volume Ω p := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p φ)
  have hval : W1p.value u₀ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ b * ψ x :=
    W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ
  have htr : frontierTraceEuclidLp hd hΩ hp u₀ =ᵐ[
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ b * ψ x :=
    frontierTraceEuclidLp_ae_eq_of_continuousOn hd hΩ hp
      (continuous_const.mul hψ.continuous).continuousOn hval
  have hae_cl₁ : ∀ᵐ x ∂(euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₁, x ∈ closure Γ₁ :=
    (ae_restrict_mem isClosed_closure.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono subset_closure le_rfl))
  have hae_cl₃ : ∀ᵐ x ∂(euclideanSurfaceMeasure
      (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict Γ₃, x ∈ closure Γ₃ :=
    (ae_restrict_mem isClosed_closure.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono subset_closure le_rfl))
  have hae_fr : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [euclideanSurfaceMeasure_def]
    exact (ae_restrict_mem isClosed_frontier.measurableSet).mono fun _ hx ↦
      frontier_subset_closure hx
  refine ⟨u₀, ?_, ?_⟩
  · rw [mem_mixedDirichletSubmoduleLp_iff]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    filter_upwards [partialBoundaryTraceLp_ae_eq hd hΩ hp Γ₁ u₀, ae_restrict_of_ae htr, hae_cl₁]
      with x hx1 hx2 hxcl
    have hnot : x ∉ tsupport ψ := fun hxs ↦ hψ_tsupp hxs hxcl
    rw [hx1, hx2, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rfl
  · filter_upwards [partialBoundaryTraceLp_ae_eq hd hΩ hp Γ₃ u₀, ae_restrict_of_ae htr, hae_cl₃,
      ae_restrict_of_ae hae_fr] with x hx1 hx2 hxcl₃ hxclΩ
    have hx1_one : ψ x = 1 := interior_subset (hψ_one ⟨hxcl₃, hxclΩ⟩)
    rw [hx1, hx2, hx1_one, mul_one]

local instance instFactOneLeThreeLipschitzTraceLp : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **Concrete non-vacuity witness on the planar unit disk**: for `p = 3` on
`Ω = B(0, 1) ⊆ ℝ²`, `frontierTraceEuclidLp` is a compact operator and every `u ∈ W^{1,3}(B(0, 1))`
admits a continuous representative on `closure (B(0, 1))` matching its frontier trace almost
everywhere. -/
theorem isCompactOperator_frontierTraceEuclidLp_unitBall :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    IsCompactOperator
        (frontierTraceEuclidLp (Ω := Ω) zero_lt_two isBoundedLipschitzDomain_ball_fin_two
          (p := 3) (by norm_num)) ∧
      ∀ u : W1p volume Ω 3, ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f ∧
          frontierTraceEuclidLp (Ω := Ω) zero_lt_two isBoundedLipschitzDomain_ball_fin_two
            (p := 3) (by norm_num) u =ᵐ[
              euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f := by
  intro Ω
  exact ⟨isCompactOperator_frontierTraceEuclidLp (Ω := Ω) zero_lt_two
      isBoundedLipschitzDomain_ball_fin_two (by norm_num) (by norm_num),
    exists_continuousOn_frontierTraceEuclidLp_ae_eq (Ω := Ω) zero_lt_two
      isBoundedLipschitzDomain_ball_fin_two (by norm_num) (by norm_num)⟩

end EuclidEmbeddingsAndPoincare

end MeasureTheory

end
