/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Factorization

import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Martingale and Quadratic-Variation Properties of Whole-Line Walsh Integrals

For any whole-line Walsh stochastic integral `IsLineWalshIntegralFor μ ℱ T W J` and any
predictable Walsh integrand `H` on $(0, T] \times \mathbb{R} \times \Omega$, the time-truncated
process $X_t := J(H \mathbf{1}_{s \le t})$ is an $L^2$-bounded $(\mathcal{F}_t, \mu)$-martingale
on $[0, T]$, and its compensated quadratic process
$$Q_t(\omega) := X_t(\omega)^2 -
  \int_{(0,\infty) \times \mathbb{R}} \mathbf{1}_{s \le t} H(s, y, \omega)^2\,
  \mathrm{d}s\,\mathrm{d}y$$
is an $(\mathcal{F}_t, \mu)$-martingale on $[0, T]$.

## Main declarations

* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.integral_eq_zero`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.setIntegral_eq_zero_of_support_gt`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.condExp_eq_zero_of_support_gt`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.isAeMartingaleOn`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.setIntegral_sq_of_support_gt`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.integral_mul_eq_zero_of_support`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub`
* `ProbabilityTheory.SheCore.IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub_iterated`
* `ProbabilityTheory.SheCore.exists_canonical_isAeMartingaleOn_sq_sub_pos_var`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.SheCore

section MartingaleHelpers

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private noncomputable def truncPastFun (t : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    ℝ × ℝ → Ω → ℝ :=
  fun z ω ↦ if z.1 ≤ t then H z ω else 0

private noncomputable def truncSlabFun (s t : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    ℝ × ℝ → Ω → ℝ :=
  fun z ω ↦ if s < z.1 ∧ z.1 ≤ t then H z ω else 0

private noncomputable def quadVarFun (t : ℝ) (H : ℝ × ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ z, (if z.1 ≤ t then H z ω ^ 2 else 0) ∂posHalfLineSpaceTimeMeasure

private lemma toLp_zero_eq' {α : Type*} [MeasurableSpace α] {ν : Measure α} :
    (MemLp.zero : MemLp (0 : α → ℝ) 2 ν).toLp 0 = 0 :=
  Lp.ext ((MemLp.zero : MemLp (0 : α → ℝ) 2 ν).coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 ν).symm)

private noncomputable def lineRectKernelM (a b : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0

private lemma memLp_lineRectKernelM (a b : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp φ 2 (volume : Measure ℝ)) :
    MemLp (lineRectKernelM a b φ) 2 posHalfLineSpaceTimeMeasure := by
  have hind : MemLp ((Ioc a b).indicator fun _ : ℝ ↦ (1 : ℝ)) 2
      ((volume : Measure ℝ).restrict (Ioi 0)) :=
    memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet 1
      (Or.inr (Measure.restrict_apply_le _ _ |>.trans_lt
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne)
  have hprod : MemLp (fun z : ℝ × ℝ ↦
      (Ioc a b).indicator (fun _ : ℝ ↦ (1 : ℝ)) z.1 * φ z.2) 2
      posHalfLineSpaceTimeMeasure := by
    rw [posHalfLineSpaceTimeMeasure_def]
    exact (memLp_two_iff_integrable_sq
      ((hind.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hφ.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))).mpr
      ((hind.integrable_sq.mul_prod hφ.integrable_sq).congr
        (.of_forall fun _ ↦ (mul_pow _ _ 2).symm))
  exact hprod.ae_eq (.of_forall fun z ↦ by
    by_cases hz : a < z.1 ∧ z.1 ≤ b <;> simp [lineRectKernelM, hz, Set.mem_Ioc])

private noncomputable def indicatorCLMM {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).indicator hS.nullMeasurableSet).toLp (S.indicator u)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (u + v)).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp v).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _)
            (((Lp.memLp v).indicator hS.nullMeasurableSet).toLp _),
          Lp.coeFn_add u v] with q h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        by_cases hq : q ∈ S
        · simp only [Set.indicator_of_mem hq]; exact h5
        · simp [hq]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • u)).indicator hS.nullMeasurableSet).coeFn_toLp,
          ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp,
          Lp.coeFn_smul c (((Lp.memLp u).indicator hS.nullMeasurableSet).toLp _),
          Lp.coeFn_smul c u] with q h1 h2 h3 h4
        simp only [RingHom.id_apply]; rw [h1, h3, Pi.smul_apply, h2]
        by_cases hq : q ∈ S
        · simp only [Set.indicator_of_mem hq]; exact h4
        · simp [hq] } 1 fun u ↦ by
    rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top ?_
    rw [eLpNorm_congr_ae ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp]
    exact eLpNorm_mono_ae ((Lp.aestronglyMeasurable u).indicator hS)
      (.of_forall fun q ↦ by by_cases hq : q ∈ S <;> simp [hq])

private lemma indicatorCLMM_coeFn {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) (u : Lp ℝ 2 ν) :
    (indicatorCLMM S hS u : α → ℝ) =ᵐ[ν] S.indicator u :=
  ((Lp.memLp u).indicator hS.nullMeasurableSet).coeFn_toLp

private lemma indicatorCLMM_toLp_ae {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Set α) (hS : MeasurableSet S) {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hae : S.indicator f =ᵐ[ν] g) : indicatorCLMM S hS (hf.toLp f) = hg.toLp g := Lp.ext <| by
  filter_upwards [indicatorCLMM_coeFn S hS (hf.toLp f), hf.coeFn_toLp, hg.coeFn_toLp, hae]
    with q h1 h2 h3 h4
  rw [h1, h3, ← h4]; by_cases hq : q ∈ S <;> simp [hq, h2]

private lemma truncPast_mem_sub_min {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T t₀ : ℝ}
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ))
    (hu : u ∈ lineWalshPredictableSubspace μ ℱ T) :
    indicatorCLMM {q : (ℝ × ℝ) × Ω | q.1.1 ≤ t₀}
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const) u ∈
      lineWalshPredictableSubspace μ ℱ (min T t₀) := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.1.1 ≤ t₀}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  let L := indicatorCLMM (ν := ν) S hS
  have hle : lineWalshPredictableSubspace μ ℱ T ≤
      (lineWalshPredictableSubspace μ ℱ (min T t₀)).comap L.toLinearMap := by
    rw [lineWalshPredictableSubspace_def μ ℱ T]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
    rintro _ (⟨ψ, hψ, hlp, hsupp, rfl⟩ |
      ⟨a, b, φ, Y, hlp, ha, hab, hbT, hφ, hYm, hYb, rfl⟩)
    · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ t₀ then ψ z else 0
      have hψ' : MemLp ψ' 2 posHalfLineSpaceTimeMeasure :=
        (hψ.indicator (measurableSet_le measurable_fst
          (measurable_const (a := t₀))).nullMeasurableSet).ae_eq
          (.of_forall fun z ↦ by by_cases hz : z.1 ≤ t₀ <;> simp [ψ', hz])
      have hlp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ' p.1) 2 ν :=
        (hlp.indicator hS.nullMeasurableSet).ae_eq
          (.of_forall fun p ↦ by by_cases hp : p.1.1 ≤ t₀ <;> simp [ψ', S, hp])
      change L (hlp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ (min T t₀)
      rw [show L (hlp.toLp _) = hlp'.toLp _ from indicatorCLMM_toLp_ae S hS hlp hlp'
        (.of_forall fun p ↦ by by_cases hp : p.1.1 ≤ t₀ <;> simp [S, ψ', hp])]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl ⟨ψ', hψ', hlp',
        fun z hz ↦ by
          by_cases hzt : z.1 ≤ t₀
          · simp only [ψ', hzt, ↓reduceIte]
            exact hsupp z fun hm ↦ hz ⟨hm.1, le_min hm.2 hzt⟩
          · simp [ψ', hzt], rfl⟩))
    · change L (hlp.toLp _) ∈ lineWalshPredictableSubspace μ ℱ (min T t₀)
      by_cases hat : a < t₀
      · have hlp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ min b t₀ then φ p.1.2 * Y p.2 else 0) 2 ν :=
          (hlp.indicator hS.nullMeasurableSet).ae_eq (.of_forall fun p ↦ by
            by_cases h1 : p.1.1 ≤ t₀ <;> by_cases h2 : a < p.1.1 <;>
              by_cases h3 : p.1.1 ≤ b <;> simp [S, h1, h2, h3])
        rw [show L (hlp.toLp _) = hlp'.toLp _ from indicatorCLMM_toLp_ae S hS hlp hlp'
          (.of_forall fun p ↦ by
            by_cases h1 : p.1.1 ≤ t₀ <;> by_cases h2 : a < p.1.1 <;>
              by_cases h3 : p.1.1 ≤ b <;> simp [S, h1, h2, h3])]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr
          ⟨a, min b t₀, φ, Y, hlp', ha, le_min hab hat.le,
            le_min ((min_le_left _ _).trans hbT) (min_le_right _ _), hφ, hYm, hYb, rfl⟩))
      · rw [show L (hlp.toLp _) = 0 from (indicatorCLMM_toLp_ae S hS hlp MemLp.zero
          (.of_forall fun p ↦ by
            by_cases h1 : p.1.1 ≤ t₀
            · simp [S, h1, show ¬ a < p.1.1 by linarith]
            · simp [S, h1])).trans toLp_zero_eq']
        exact (lineWalshPredictableSubspace μ ℱ (min T t₀)).zero_mem
  exact hle hu

private noncomputable def qFun {μ : Measure Ω}
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) (ω : Ω) : ℝ :=
  ∫ z, (u (z, ω)) ^ 2 ∂posHalfLineSpaceTimeMeasure

private lemma qFun_swap_integrable {μ : Measure Ω} [SFinite μ]
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    Integrable (fun p : Ω × (ℝ × ℝ) ↦ (u (p.2, p.1)) ^ 2)
      (μ.prod posHalfLineSpaceTimeMeasure) :=
  ((Measure.measurePreserving_swap).integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mp (Lp.memLp u).integrable_sq

private lemma qFun_integrable {μ : Measure Ω} [SFinite μ]
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) : Integrable (qFun u) μ :=
  (qFun_swap_integrable u).integral_prod_left

private lemma qFun_memLp_one {μ : Measure Ω} [SFinite μ]
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) : MemLp (qFun u) 1 μ :=
  memLp_one_iff_integrable.mpr (qFun_integrable u)

private noncomputable def quadMap {μ : Measure Ω} [SFinite μ]
    (u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) : Lp ℝ 1 μ :=
  (qFun_memLp_one u).toLp (qFun u)

private lemma quadMap_sub_norm_le {μ : Measure Ω} [SFinite μ]
    (u v : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) :
    ‖quadMap u - quadMap v‖ ≤ ‖u - v‖ * ‖u + v‖ := by
  rw [L1.norm_eq_integral_norm]
  have hL : (∫ ω, ‖(quadMap u - quadMap v : Lp ℝ 1 μ) ω‖ ∂μ) =
      ∫ ω, |qFun u ω - qFun v ω| ∂μ := integral_congr_ae <| by
    filter_upwards [Lp.coeFn_sub (quadMap u) (quadMap v), (qFun_memLp_one u).coeFn_toLp,
      (qFun_memLp_one v).coeFn_toLp] with ω hsub hu hv
    have hu' : (quadMap u : Ω → ℝ) ω = qFun u ω := hu
    have hv' : (quadMap v : Ω → ℝ) ω = qFun v ω := hv
    rw [hsub, Pi.sub_apply, hu', hv', Real.norm_eq_abs]
  have hsub_prod : ∀ᵐ p ∂(μ.prod posHalfLineSpaceTimeMeasure),
      (u - v : _ → ℝ) p.swap = (u : _ → ℝ) p.swap - (v : _ → ℝ) p.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Lp.coeFn_sub u v)
  have hadd_prod : ∀ᵐ p ∂(μ.prod posHalfLineSpaceTimeMeasure),
      (u + v : _ → ℝ) p.swap = (u : _ → ℝ) p.swap + (v : _ → ℝ) p.swap :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (Lp.coeFn_add u v)
  have h_prod_int : Integrable
      (fun p : Ω × (ℝ × ℝ) ↦ |(u - v : _ → ℝ) p.swap| * |(u + v : _ → ℝ) p.swap|)
      (μ.prod posHalfLineSpaceTimeMeasure) :=
    ((Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp
      (((Lp.memLp (u - v)).norm).integrable_mul ((Lp.memLp (u + v)).norm))
  have h_mono : (∫ ω, |qFun u ω - qFun v ω| ∂μ) ≤
      ∫ ω, ∫ z, |(u - v : _ → ℝ) (z, ω)| * |(u + v : _ → ℝ) (z, ω)|
        ∂posHalfLineSpaceTimeMeasure ∂μ := by
    refine integral_mono_ae ((qFun_integrable u).sub (qFun_integrable v)).abs
      h_prod_int.integral_prod_left ?_
    filter_upwards [(qFun_swap_integrable u).prod_right_ae,
      (qFun_swap_integrable v).prod_right_ae, Measure.ae_ae_of_ae_prod hsub_prod,
      Measure.ae_ae_of_ae_prod hadd_prod, h_prod_int.prod_right_ae] with ω hu hv hs ha hint
    rw [qFun, qFun, ← integral_sub hu hv]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hu.sub hv).abs hint ?_)
    filter_upwards [hs, ha] with z hsz haz
    change |(u : _ → ℝ) (z, ω) ^ 2 - (v : _ → ℝ) (z, ω) ^ 2| ≤
      |(u - v : _ → ℝ) (z, ω)| * |(u + v : _ → ℝ) (z, ω)|
    have hsz' : (u - v : _ → ℝ) (z, ω) =
        (u : _ → ℝ) (z, ω) - (v : _ → ℝ) (z, ω) := hsz
    have haz' : (u + v : _ → ℝ) (z, ω) =
        (u : _ → ℝ) (z, ω) + (v : _ → ℝ) (z, ω) := haz
    rw [show (u : _ → ℝ) (z, ω) ^ 2 - (v : _ → ℝ) (z, ω) ^ 2 =
        ((u : _ → ℝ) (z, ω) - (v : _ → ℝ) (z, ω)) *
          ((u : _ → ℝ) (z, ω) + (v : _ → ℝ) (z, ω)) by ring,
      abs_mul, hsz', haz']
  let a : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    (Lp.memLp (u - v)).norm.toLp (fun p ↦ |(u - v : _ → ℝ) p|)
  let b : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) :=
    (Lp.memLp (u + v)).norm.toLp (fun p ↦ |(u + v : _ → ℝ) p|)
  have ha_norm : ‖a‖ = ‖u - v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have ha_ae : (a : _ → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
        fun p ↦ |(u - v : _ → ℝ) p| :=
      (Lp.memLp (u - v)).norm.coeFn_toLp
    rw [eLpNorm_congr_ae ha_ae]
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (u - v : _ → ℝ) (Lp.aestronglyMeasurable _)
  have hb_norm : ‖b‖ = ‖u + v‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hb_ae : (b : _ → ℝ) =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
        fun p ↦ |(u + v : _ → ℝ) p| :=
      (Lp.memLp (u + v)).norm.coeFn_toLp
    rw [eLpNorm_congr_ae hb_ae]
    simpa only [Real.norm_eq_abs] using eLpNorm_norm (u + v : _ → ℝ) (Lp.aestronglyMeasurable _)
  have h_inner : (∫ ω, ∫ z, |(u - v : _ → ℝ) (z, ω)| * |(u + v : _ → ℝ) (z, ω)|
      ∂posHalfLineSpaceTimeMeasure ∂μ) = inner ℝ a b := by
    have heq : (∫ ω, ∫ z, |(u - v : _ → ℝ) (z, ω)| * |(u + v : _ → ℝ) (z, ω)|
        ∂posHalfLineSpaceTimeMeasure ∂μ) =
        ∫ p : Ω × (ℝ × ℝ), |(u - v : _ → ℝ) p.swap| * |(u + v : _ → ℝ) p.swap|
          ∂(μ.prod posHalfLineSpaceTimeMeasure) := (integral_prod _ h_prod_int).symm
    rw [heq, integral_prod_swap
        (f := fun p : (ℝ × ℝ) × Ω ↦ |(u - v : _ → ℝ) p| * |(u + v : _ → ℝ) p|),
      L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp (u - v)).norm.coeFn_toLp,
      (Lp.memLp (u + v)).norm.coeFn_toLp] with p h1 h2
    have h1' : (a : _ → ℝ) p = |(u - v : _ → ℝ) p| := h1
    have h2' : (b : _ → ℝ) p = |(u + v : _ → ℝ) p| := h2
    rw [RCLike.inner_apply, conj_trivial, h1', h2', mul_comm]
  rw [hL]
  exact h_mono.trans ((h_inner.le).trans
    ((real_inner_le_norm a b).trans (by rw [ha_norm, hb_norm])))

private lemma quadMap_continuous {μ : Measure Ω} [SFinite μ] :
    Continuous (quadMap (μ := μ)) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨min 1 (ε / (2 * (‖v‖ + 1))), lt_min zero_lt_one (div_pos hε (by positivity)),
    fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have h1 : ‖u - v‖ < 1 := hu.trans_le (min_le_left _ _)
  have h2 : ‖u - v‖ < ε / (2 * (‖v‖ + 1)) := hu.trans_le (min_le_right _ _)
  have hadd : ‖u + v‖ ≤ 2 * (‖v‖ + 1) := by
    have heq : u + v = (u - v) + (v + v) := by abel
    rw [heq]
    calc ‖(u - v) + (v + v)‖ ≤ ‖u - v‖ + ‖v + v‖ := norm_add_le _ _
      _ ≤ ‖u - v‖ + (‖v‖ + ‖v‖) := add_le_add_right (norm_add_le v v) _
      _ ≤ 2 * (‖v‖ + 1) := by linarith
  calc ‖quadMap u - quadMap v‖ ≤ ‖u - v‖ * ‖u + v‖ := quadMap_sub_norm_le u v
    _ ≤ ‖u - v‖ * (2 * (‖v‖ + 1)) := mul_le_mul_of_nonneg_left hadd (norm_nonneg _)
    _ < (ε / (2 * (‖v‖ + 1))) * (2 * (‖v‖ + 1)) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma aesm_ite_fst_le_of_predictable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T t : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    AEStronglyMeasurable[ℱ t] (quadVarFun t H) μ := by
  let ν := posHalfLineSpaceTimeMeasure.prod μ
  let t' := min T t
  have ht't : t' ≤ t := min_le_right T t
  let C : Set (Lp ℝ 2 ν) := {u | AEStronglyMeasurable[ℱ t] (quadMap u : Ω → ℝ) μ}
  have hC_closed : IsClosed C := by
    change IsClosed (quadMap ⁻¹' {f : Lp ℝ 1 μ | AEStronglyMeasurable[ℱ t] f μ})
    exact (isClosed_aestronglyMeasurable (ℱ.le t)).preimage quadMap_continuous
  let P : Lp ℝ 2 ν → Prop := fun u ↦
    ∃ (n : ℕ) (K : Fin n → ℝ × ℝ → ℝ) (Y : Fin n → Ω → ℝ),
      (∀ i, MemLp (K i) 2 posHalfLineSpaceTimeMeasure) ∧
      (∀ i, Measurable[ℱ t] (Y i)) ∧
      (u : (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν] fun p ↦ ∑ i : Fin n, K i p.1 * Y i p.2
  let G : Set (Lp ℝ 2 ν) := {u |
    (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 ν),
      (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 t' → ψ z = 0) ∧ u = h_lp.toLp _) ∨
    ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (h_lp : MemLp
        (fun p : (ℝ × ℝ) × Ω ↦
          if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 ν),
      0 ≤ a ∧ a ≤ b ∧ b ≤ t' ∧ MemLp φ 2 (volume : Measure ℝ) ∧
        Measurable[ℱ a] Y ∧ MemLp Y ⊤ μ ∧ u = h_lp.toLp _}
  have hspan_P : ∀ u ∈ Submodule.span ℝ G, P u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with
          ⟨ψ, hψ, hlp, _, rfl⟩ | ⟨a, b, φ, Y, hlp, _, hab, hb, hφ, hYm, _, rfl⟩
      · refine ⟨1, fun _ ↦ ψ, fun _ _ ↦ 1, fun _ ↦ hψ, fun _ ↦ measurable_const, ?_⟩
        filter_upwards [hlp.coeFn_toLp] with p hp; simp [hp]
      · refine ⟨1, fun _ ↦ lineRectKernelM a b φ, fun _ ↦ Y,
          fun _ ↦ memLp_lineRectKernelM a b hφ,
          fun _ ↦ hYm.mono (ℱ.mono (hab.trans (hb.trans ht't))) le_rfl, ?_⟩
        filter_upwards [hlp.coeFn_toLp] with p hp
        rw [hp]; simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        by_cases h : a < p.1.1 ∧ p.1.1 ≤ b <;> simp [lineRectKernelM, h]
    | zero =>
      refine ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with p hp; exact hp
    | add x y _ _ hx hy =>
      rcases hx with ⟨n, K₁, Y₁, hK₁, hY₁, hae₁⟩
      rcases hy with ⟨m, K₂, Y₂, hK₂, hY₂, hae₂⟩
      refine ⟨n + m, Fin.addCases K₁ K₂, Fin.addCases Y₁ Y₂,
        Fin.addCases (motive := fun i ↦ MemLp (Fin.addCases K₁ K₂ i) 2
          posHalfLineSpaceTimeMeasure) (fun j ↦ by simpa using hK₁ j)
          (fun j ↦ by simpa using hK₂ j),
        Fin.addCases (motive := fun i ↦ Measurable[ℱ t] (Fin.addCases Y₁ Y₂ i))
          (fun j ↦ by simpa using hY₁ j) (fun j ↦ by simpa using hY₂ j), ?_⟩
      filter_upwards [Lp.coeFn_add x y, hae₁, hae₂] with p hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2, Fin.sum_univ_add]
      simp [Fin.addCases]
    | smul c x _ hx =>
      rcases hx with ⟨n, K, Y, hK, hY, hae⟩
      refine ⟨n, fun i z ↦ c * K i z, Y, fun i ↦ (hK i).const_mul c, hY, ?_⟩
      filter_upwards [Lp.coeFn_smul c x, hae] with p hsm h1
      rw [hsm, Pi.smul_apply, smul_eq_mul, h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hspan_C : (Submodule.span ℝ G : Set (Lp ℝ 2 ν)) ⊆ C := by
    intro u hu
    rcases hspan_P u hu with ⟨n, K, Y, hK, hY, hae⟩
    have hae_swap : ∀ᵐ p ∂(μ.prod posHalfLineSpaceTimeMeasure),
        (u : (ℝ × ℝ) × Ω → ℝ) p.swap = ∑ i : Fin n, K i p.swap.1 * Y i p.swap.2 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae
    let g : Ω → ℝ := fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
      (∫ z, K i z * K j z ∂posHalfLineSpaceTimeMeasure) * (Y i ω * Y j ω)
    have hg_meas : Measurable[ℱ t] g :=
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul ((hY i).mul (hY j))
    have hq_ae : (quadMap u : Ω → ℝ) =ᵐ[μ] g := by
      filter_upwards [(qFun_memLp_one u).coeFn_toLp, Measure.ae_ae_of_ae_prod hae_swap]
        with ω hq hω
      have hq' : (quadMap u : Ω → ℝ) ω = qFun u ω := hq
      rw [hq', qFun]
      have hsq_ae : (fun z ↦ (u : _ → ℝ) (z, ω) ^ 2) =ᵐ[posHalfLineSpaceTimeMeasure]
          fun z ↦ ∑ i : Fin n, ∑ j : Fin n, (K i z * K j z) * (Y i ω * Y j ω) :=
        hω.mono fun z hz ↦ by
          have hz' : (u : _ → ℝ) (z, ω) = ∑ i : Fin n, K i z * Y i ω := hz
          dsimp only; rw [hz', sq, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hint_ij : ∀ i j : Fin n,
          Integrable (fun z ↦ (K i z * K j z) * (Y i ω * Y j ω)) posHalfLineSpaceTimeMeasure :=
        fun i j ↦ ((hK i).integrable_mul (hK j)).mul_const (Y i ω * Y j ω)
      rw [integral_congr_ae hsq_ae,
        integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    exact hg_meas.stronglyMeasurable.aestronglyMeasurable.congr hq_ae.symm
  have hsub_C : (lineWalshPredictableSubspace μ ℱ t' : Set (Lp ℝ 2 ν)) ⊆ C := by
    rw [lineWalshPredictableSubspace_def μ ℱ t', Submodule.topologicalClosure_coe]
    exact hC_closed.closure_subset_iff.mpr hspan_C
  let S : Set ((ℝ × ℝ) × Ω) := {q | q.1.1 ≤ t}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_fst.comp measurable_fst) measurable_const
  let u_t : Lp ℝ 2 ν := indicatorCLMM S hS (hH.1.toLp (Function.uncurry H))
  have hu_t_C : AEStronglyMeasurable[ℱ t] (quadMap u_t : Ω → ℝ) μ :=
    hsub_C (truncPast_mem_sub_min _ hH.2)
  have hu_t_ae :
      (u_t : (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν] Function.uncurry (truncPastFun t H) := by
    filter_upwards [indicatorCLMM_coeFn S hS (hH.1.toLp (Function.uncurry H)),
      hH.1.coeFn_toLp] with p h1 h2
    rw [h1]
    by_cases hp : p.1.1 ≤ t
    · simp only [S, mem_ofPred_eq, hp, indicator_of_mem]
      rw [h2]; simp [Function.uncurry, truncPastFun, hp]
    · simp only [S, mem_ofPred_eq, hp, not_false_eq_true, indicator_of_notMem]
      simp [Function.uncurry, truncPastFun, hp]
  have hae_swap : ∀ᵐ p ∂(μ.prod posHalfLineSpaceTimeMeasure),
      (u_t : (ℝ × ℝ) × Ω → ℝ) p.swap = truncPastFun t H p.swap.1 p.swap.2 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hu_t_ae
  have hquad_ae : (quadMap u_t : Ω → ℝ) =ᵐ[μ] quadVarFun t H := by
    filter_upwards [(qFun_memLp_one u_t).coeFn_toLp, Measure.ae_ae_of_ae_prod hae_swap]
      with ω hq hω
    have hq' : (quadMap u_t : Ω → ℝ) ω = qFun u_t ω := hq
    rw [hq', qFun, quadVarFun]
    refine integral_congr_ae (hω.mono fun z hz ↦ ?_)
    have hz' : (u_t : _ → ℝ) (z, ω) = truncPastFun t H z ω := hz
    dsimp only; rw [hz']
    by_cases hzt : z.1 ≤ t <;> simp [truncPastFun, hzt]
  exact hu_t_C.congr hquad_ae

private lemma quadVarFun_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) (t : ℝ) :
    Integrable (quadVarFun t H) μ := by
  have hle := isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t) hH
  have hsq : Integrable (fun p : (ℝ × ℝ) × Ω ↦ (truncPastFun t H p.1 p.2) ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) := hle.1.integrable_sq
  have hsymm : Integrable (fun p : Ω × (ℝ × ℝ) ↦ (truncPastFun t H p.2 p.1) ^ 2)
      (μ.prod posHalfLineSpaceTimeMeasure) :=
    ((Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp hsq
  refine hsymm.integral_prod_left.congr
    (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun z ↦ ?_))
  by_cases hz : z.1 ≤ t <;> simp [truncPastFun, hz]

private lemma quadVarFun_diff_ae {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) {s t : ℝ} (hst : s ≤ t) :
    (fun ω ↦ quadVarFun t H ω - quadVarFun s H ω) =ᵐ[μ]
      fun ω ↦ ∫ z, (truncSlabFun s t H z ω) ^ 2 ∂posHalfLineSpaceTimeMeasure := by
  have ht_sq := (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t) hH).1.integrable_sq
  have hs_sq := (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := s) hH).1.integrable_sq
  have ht_symm : Integrable
      (fun p : Ω × (ℝ × ℝ) ↦ if p.2.1 ≤ t then H p.2 p.1 ^ 2 else 0)
      (μ.prod posHalfLineSpaceTimeMeasure) := by
    refine ((Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp ?_
    refine ht_sq.congr (.of_forall fun p ↦ ?_)
    by_cases hp : p.1.1 ≤ t <;> simp [Function.uncurry, hp]
  have hs_symm : Integrable
      (fun p : Ω × (ℝ × ℝ) ↦ if p.2.1 ≤ s then H p.2 p.1 ^ 2 else 0)
      (μ.prod posHalfLineSpaceTimeMeasure) := by
    refine ((Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp ?_
    refine hs_sq.congr (.of_forall fun p ↦ ?_)
    by_cases hp : p.1.1 ≤ s <;> simp [Function.uncurry, hp]
  filter_upwards [ht_symm.prod_right_ae, hs_symm.prod_right_ae] with ω hωt hωs
  dsimp only [quadVarFun]
  rw [← integral_sub hωt hωs]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases h1 : z.1 ≤ s <;> by_cases h2 : z.1 ≤ t
  · simp [truncSlabFun, h1, h2, not_lt.mpr h1]
  · exact False.elim (h2 (h1.trans hst))
  · simp [truncSlabFun, h1, h2, not_le.mp h1]
  · simp [truncSlabFun, h1, h2]

private lemma isAeMartingaleOn_congr_ae {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {a b : ℝ}
    {X Y : ℝ → Ω → ℝ} (hX : IsAeMartingaleOn μ ℱ a b X)
    (hXY : ∀ t ∈ Icc a b, X t =ᵐ[μ] Y t) : IsAeMartingaleOn μ ℱ a b Y :=
  ⟨fun t ht ↦ (hX.1 t ht).congr (hXY t ht),
    fun t ht ↦ let ⟨Z, hZm, hXZ⟩ := hX.2.1 t ht; ⟨Z, hZm, (hXY t ht).symm.trans hXZ⟩,
    fun s hs t ht hst ↦
      (condExp_congr_ae (hXY t ht).symm).trans ((hX.2.2 s hs t ht hst).trans (hXY s hs))⟩

end MartingaleHelpers

section MartingaleTheorems

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Every whole-line Walsh stochastic integral has mean zero. -/
theorem IsLineWalshIntegralFor.integral_eq_zero {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    ∫ ω, J H ω ∂μ = 0 :=
  (hJ.isometry H hH).2.1

/-- For $s \ge 0$, any $\mathcal{F}_s$-measurable event $A$, and any predictable Walsh integrand
$H$ vanishing on $\{r \le s\}$, the set integral $\int_A J(H)\,\mathrm{d}\mu$ vanishes. -/
theorem IsLineWalshIntegralFor.setIntegral_eq_zero_of_support_gt {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, H z ω = 0) :
    ∫ ω in A, J H ω ∂μ = 0 := by
  rw [← integral_indicator (ℱ.le s A hA)]
  have hind : A.indicator (J H) = fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * J H ω := by
    ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  rw [hind, ← integral_congr_ae (IsLineWalshIntegralFor.mul_indicator_ae_eq hs0 hJ hA hH hsupp)]
  exact IsLineWalshIntegralFor.integral_eq_zero hJ
    (IsLineWalshIntegralFor.mul_indicator_mem_predictable hs0 hJ hA hH hsupp)

/-- For $s \ge 0$ and any predictable Walsh integrand $H$ vanishing on $\{r \le s\}$, the
conditional expectation $\mathbb{E}[J(H) \mid \mathcal{F}_s]$ vanishes almost surely. -/
theorem IsLineWalshIntegralFor.condExp_eq_zero_of_support_gt {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, H z ω = 0) :
    μ[J H | ℱ s] =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s)
    ((hJ.isometry H hH).1.integrable one_le_two)
    (fun A _ _ ↦ (integrableOn_zero : IntegrableOn (0 : Ω → ℝ) A μ))
    (fun A hA _ ↦ by
      simp only [integral_zero]
      exact (IsLineWalshIntegralFor.setIntegral_eq_zero_of_support_gt hs0 hJ hA hH hsupp).symm)
    aestronglyMeasurable_zero).symm

/-- Time-truncation $t \mapsto J(H \mathbf{1}_{r \le t})$ of any predictable Walsh integrand is an
$(\mathcal{F}_t, \mu)$-martingale on $[0, T]$. -/
theorem IsLineWalshIntegralFor.isAeMartingaleOn {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsAeMartingaleOn μ ℱ 0 T
      (fun t ω ↦ J (fun z ω ↦ if z.1 ≤ t then H z ω else 0) ω) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let X : ℝ → Ω → ℝ := fun t ω ↦ J (truncPastFun t H) ω
  have hX_pred : ∀ t, IsLinePredictableWalshIntegrand μ ℱ T (truncPastFun t H) := fun t ↦
    isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t) hH
  have hX_int : ∀ t, Integrable (X t) μ := fun t ↦
    (hJ.isometry _ (hX_pred t)).1.integrable one_le_two
  refine ⟨fun t _ ↦ hX_int t, fun t ht ↦
    IsLineWalshIntegralFor.adapted_of_support ht.1 hJ (hX_pred t)
      (fun z hz ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)),
    fun s hs t ht hst ↦ ?_⟩
  have hXs_asm : AEStronglyMeasurable[ℱ s] (X s) μ :=
    IsLineWalshIntegralFor.aestronglyMeasurable_of_support_le hs.1 hJ (hX_pred s)
      (fun z hz ω ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hX_int t)
    (fun A _ _ ↦ (hX_int s).integrableOn) (fun A hA _ ↦ ?_) hXs_asm).symm
  let Δ : ℝ × ℝ → Ω → ℝ := truncSlabFun s t H
  have hΔ_pred : IsLinePredictableWalshIntegrand μ ℱ T Δ :=
    isLinePredictableWalshIntegrand_ite_fst_Ioc (a := s) (b := t) hH
  have hΔ_supp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, Δ z ω = 0 :=
    fun z hz ω ↦ by simp [Δ, truncSlabFun, not_lt.mpr hz]
  have hdiff_fn : truncPastFun t H - truncPastFun s H = Δ := by
    ext z ω
    by_cases h1 : z.1 ≤ s <;> by_cases h2 : z.1 ≤ t
    · simp [truncPastFun, Δ, truncSlabFun, h1, h2, not_lt.mpr h1]
    · exact False.elim (h2 (h1.trans hst))
    · simp [truncPastFun, Δ, truncSlabFun, h1, h2, not_le.mp h1]
    · simp [truncPastFun, Δ, truncSlabFun, h1, h2]
  have hX_diff : (fun ω ↦ X t ω - X s ω) =ᵐ[μ] J Δ := by
    have hsub := (IsLineWalshIntegralFor.map_sub hJ (hX_pred t) (hX_pred s)).symm
    rwa [hdiff_fn] at hsub
  have hzero : ∫ ω in A, (X t ω - X s ω) ∂μ = 0 :=
    (setIntegral_congr_ae (ℱ.le s A hA) (hX_diff.mono fun ω hω _ ↦ hω)).trans
      (IsLineWalshIntegralFor.setIntegral_eq_zero_of_support_gt hs.1 hJ hA hΔ_pred hΔ_supp)
  rw [integral_sub (hX_int t).integrableOn (hX_int s).integrableOn] at hzero
  linarith

/-- Conditional Itô–Walsh $L^2$-isometry: for $s \ge 0$, any $\mathcal{F}_s$-measurable event
$A$, and any predictable Walsh integrand $H$ vanishing on $\{r \le s\}$,
$\int_A J(H)^2\,\mathrm{d}\mu = \int_A \int_{(0, \infty) \times \mathbb{R}} H(z)^2\,
\mathrm{d}z\,\mathrm{d}\mu$. -/
theorem IsLineWalshIntegralFor.setIntegral_sq_of_support_gt {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, H z ω = 0) :
    ∫ ω in A, (J H ω) ^ 2 ∂μ =
      ∫ ω in A, ∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure ∂μ := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let indA : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  let AH : ℝ × ℝ → Ω → ℝ := fun z ω ↦ indA ω * H z ω
  have hAH_pred := IsLineWalshIntegralFor.mul_indicator_mem_predictable hs0 hJ hA hH hsupp
  have hLHS : ∫ ω in A, (J H ω) ^ 2 ∂μ = ∫ ω, (J AH ω) ^ 2 ∂μ := by
    rw [← integral_indicator (ℱ.le s A hA)]
    refine integral_congr_ae
      ((IsLineWalshIntegralFor.mul_indicator_ae_eq hs0 hJ hA hH hsupp).symm.mono fun ω hω ↦ ?_)
    change A.indicator (fun ω ↦ J H ω ^ 2) ω = J AH ω ^ 2
    rw [show J AH ω = indA ω * J H ω from hω.symm]
    by_cases hωA : ω ∈ A <;> simp [indA, hωA]
  have hswap_int : Integrable (fun p : Ω × (ℝ × ℝ) ↦ (indA p.1 * H p.2 p.1) ^ 2)
      (μ.prod posHalfLineSpaceTimeMeasure) :=
    ((Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp hAH_pred.1.integrable_sq
  have hRHS :
      (∫ p : (ℝ × ℝ) × Ω, (AH p.1 p.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)) =
        ∫ ω in A, ∫ z, H z ω ^ 2 ∂posHalfLineSpaceTimeMeasure ∂μ := by
    rw [← integral_prod_swap
      (f := fun p : (ℝ × ℝ) × Ω ↦ (indA p.2 * H p.1 p.2) ^ 2)]
    dsimp only [Prod.swap]
    rw [integral_prod _ hswap_int, ← integral_indicator (ℱ.le s A hA)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hωA : ω ∈ A <;> simp [indA, hωA]
  exact hLHS.trans ((hJ.isometry AH hAH_pred).2.2.trans hRHS)

/-- Orthogonality of future Walsh increments to past square-integrable $\mathcal{F}_s$-measurable
random variables: $\int_\Omega Y \cdot J(H)\,\mathrm{d}\mu = 0$ whenever $Y \in L^2(\mathcal{F}_s)$
and $H$ vanishes on $\{r \le s\}$. -/
theorem IsLineWalshIntegralFor.integral_mul_eq_zero_of_support {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T s : ℝ} (hs0 : 0 ≤ s)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {Y : Ω → ℝ}
    (hYm : AEStronglyMeasurable[ℱ s] Y μ) (hY2 : MemLp Y 2 μ)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand μ ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, H z ω = 0) :
    ∫ ω, Y ω * J H ω ∂μ = 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hJ2 : MemLp (J H) 2 μ := (hJ.isometry H hH).1
  let jLp : Lp ℝ 2 μ := hJ2.toLp (J H)
  let Φ : lpMeas ℝ ℝ (ℱ s) 2 μ →L[ℝ] ℝ :=
    (innerSL ℝ jLp).comp (lpMeas ℝ ℝ (ℱ s) 2 μ).subtypeL
  have hΦ_eq : ∀ f : lpMeas ℝ ℝ (ℱ s) 2 μ,
      Φ f = ∫ ω, (f : Ω → ℝ) ω * J H ω ∂μ := fun f ↦ by
    change inner ℝ jLp (f : Lp ℝ 2 μ) = _
    rw [L2.inner_def]
    refine integral_congr_ae (hJ2.coeFn_toLp.mono fun ω hω ↦ ?_)
    change inner ℝ ((jLp : Ω → ℝ) ω) ((f : Ω → ℝ) ω) = (f : Ω → ℝ) ω * J H ω
    rw [RCLike.inner_apply, conj_trivial, show (jLp : Ω → ℝ) ω = J H ω from hω, mul_comm]
  refine MemLp.induction_stronglyMeasurable (ℱ.le s) (by norm_num)
    (fun Z : Ω → ℝ ↦ ∫ ω, Z ω * J H ω ∂μ = 0) ?_ ?_ ?_ ?_ hY2 hYm
  · intro c A hA _
    have hmul : (fun ω ↦ A.indicator (fun _ ↦ c) ω * J H ω) =
        A.indicator (fun ω ↦ c * J H ω) := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    rw [hmul, integral_indicator (ℱ.le s A hA), integral_const_mul,
      IsLineWalshIntegralFor.setIntegral_eq_zero_of_support_gt hs0 hJ hA hH hsupp, mul_zero]
  · intro f g _ hf hg _ _ hf0 hg0
    have hadd := integral_add (hf.integrable_mul hJ2) (hg.integrable_mul hJ2)
    simp only [Pi.add_apply, Pi.mul_apply] at hadd ⊢
    simp_rw [add_mul]
    rw [hadd, hf0, hg0, add_zero]
  · have heq : {f : lpMeas ℝ ℝ (ℱ s) 2 μ | ∫ ω, (f : Ω → ℝ) ω * J H ω ∂μ = 0} =
        Φ ⁻¹' {0} := by
      ext f; simp [hΦ_eq f]
    rw [heq]; exact isClosed_singleton.preimage Φ.continuous
  · intro f g hfg _ hf0
    rw [← hf0]
    exact integral_congr_ae (hfg.mono fun ω hω ↦ by dsimp only; rw [hω])

/-- Compensated quadratic variation martingale: for any predictable Walsh integrand $H$, the
process $X_t^2 - \int_{(0, \infty) \times \mathbb{R}} \mathbf{1}_{r \le t} H(r, y)^2\,
\mathrm{d}r\,\mathrm{d}y$ is an $(\mathcal{F}_t, \mu)$-martingale on $[0, T]$. -/
theorem IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsAeMartingaleOn μ ℱ 0 T (fun t ω ↦
      (J (fun z ω ↦ if z.1 ≤ t then H z ω else 0) ω) ^ 2 -
        ∫ z, (if z.1 ≤ t then H z ω ^ 2 else 0) ∂posHalfLineSpaceTimeMeasure) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let X : ℝ → Ω → ℝ := fun t ω ↦ J (truncPastFun t H) ω
  let Q : ℝ → Ω → ℝ := fun t ω ↦ quadVarFun t H ω
  let M : ℝ → Ω → ℝ := fun t ω ↦ X t ω ^ 2 - Q t ω
  have hX_pred : ∀ t, IsLinePredictableWalshIntegrand μ ℱ T (truncPastFun t H) := fun t ↦
    isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t) hH
  have hX_mem2 : ∀ t, MemLp (X t) 2 μ := fun t ↦ (hJ.isometry _ (hX_pred t)).1
  have hM_int : ∀ t, Integrable (M t) μ := fun t ↦
    (hX_mem2 t).integrable_sq.sub (quadVarFun_integrable hH t)
  have hM_asm : ∀ t ∈ Icc (0 : ℝ) T, AEStronglyMeasurable[ℱ t] (M t) μ := fun t ht ↦
    ((IsLineWalshIntegralFor.aestronglyMeasurable_of_support_le ht.1 hJ (hX_pred t)
      (fun z hz ω ↦ by simp [truncPastFun, not_le.mpr hz])).pow 2).sub
      (aesm_ite_fst_le_of_predictable hH)
  refine ⟨fun t _ ↦ hM_int t, fun t ht ↦ let hasm := hM_asm t ht
    ⟨hasm.mk (M t), hasm.stronglyMeasurable_mk.measurable, hasm.ae_eq_mk⟩,
    fun s hs t _ hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
    (fun A _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_) (hM_asm s hs)).symm
  let Δ : ℝ × ℝ → Ω → ℝ := truncSlabFun s t H
  have hΔ_pred : IsLinePredictableWalshIntegrand μ ℱ T Δ :=
    isLinePredictableWalshIntegrand_ite_fst_Ioc (a := s) (b := t) hH
  have hΔ_supp : ∀ z : ℝ × ℝ, z.1 ≤ s → ∀ ω : Ω, Δ z ω = 0 :=
    fun z hz ω ↦ by simp [Δ, truncSlabFun, not_lt.mpr hz]
  have hdiff_fn : truncPastFun t H - truncPastFun s H = Δ := by
    ext z ω
    by_cases h1 : z.1 ≤ s <;> by_cases h2 : z.1 ≤ t
    · simp [truncPastFun, Δ, truncSlabFun, h1, h2, not_lt.mpr h1]
    · exact False.elim (h2 (h1.trans hst))
    · simp [truncPastFun, Δ, truncSlabFun, h1, h2, not_le.mp h1]
    · simp [truncPastFun, Δ, truncSlabFun, h1, h2]
  have hX_diff : (fun ω ↦ X t ω - X s ω) =ᵐ[μ] J Δ := by
    have hsub := (IsLineWalshIntegralFor.map_sub hJ (hX_pred t) (hX_pred s)).symm
    rwa [hdiff_fn] at hsub
  have h_sq_1 : ∫ ω in A, (X t ω - X s ω) ^ 2 ∂μ = ∫ ω in A, (J Δ ω) ^ 2 ∂μ :=
    setIntegral_congr_ae (ℱ.le s A hA)
      (hX_diff.mono fun ω hω _ ↦ by dsimp only at hω ⊢; rw [hω])
  have h_sq_2 : ∫ ω in A, ∫ z, Δ z ω ^ 2 ∂posHalfLineSpaceTimeMeasure ∂μ =
      ∫ ω in A, (Q t ω - Q s ω) ∂μ :=
    setIntegral_congr_ae (ℱ.le s A hA)
      ((quadVarFun_diff_ae hH hst).symm.mono fun ω hω _ ↦ hω)
  have h_sq_eq : ∫ ω in A, (X t ω - X s ω) ^ 2 ∂μ = ∫ ω in A, (Q t ω - Q s ω) ∂μ :=
    h_sq_1.trans
      ((IsLineWalshIntegralFor.setIntegral_sq_of_support_gt hs.1 hJ hA hΔ_pred hΔ_supp).trans
        h_sq_2)
  have h_cross : ∫ ω in A, X s ω * (X t ω - X s ω) ∂μ = 0 := by
    let indA : Ω → ℝ := A.indicator fun _ ↦ (1 : ℝ)
    have hindA_m : Measurable[ℱ s] indA := measurable_const.indicator hA
    have hindA_asm : AEStronglyMeasurable[ℱ s] indA μ :=
      hindA_m.stronglyMeasurable.aestronglyMeasurable
    have hXs_asm : AEStronglyMeasurable[ℱ s] (X s) μ :=
      IsLineWalshIntegralFor.aestronglyMeasurable_of_support_le hs.1 hJ (hX_pred s)
        (fun z hz ω ↦ by simp [truncPastFun, not_le.mpr hz])
    have hY_mem2 : MemLp (fun ω ↦ indA ω * X s ω) 2 μ :=
      (memLp_top_of_bound (hindA_m.mono (ℱ.le s) le_rfl).aestronglyMeasurable 1
        (.of_forall fun ω ↦ by by_cases hω : ω ∈ A <;> simp [indA, hω])).fun_mul (hX_mem2 s)
    have h_ind_eq : ∫ ω in A, X s ω * (X t ω - X s ω) ∂μ =
        ∫ ω, (indA ω * X s ω) * J Δ ω ∂μ := by
      rw [← integral_indicator (ℱ.le s A hA)]
      refine integral_congr_ae (hX_diff.mono fun ω hω ↦ ?_)
      dsimp only at hω
      by_cases hωA : ω ∈ A
      · simp [indA, hωA, hω]
      · simp [indA, hωA]
    rw [h_ind_eq]
    exact IsLineWalshIntegralFor.integral_mul_eq_zero_of_support hs.1 hJ
      (hindA_asm.mul hXs_asm) hY_mem2 hΔ_pred hΔ_supp
  have h_decomp : (fun ω ↦ M t ω - M s ω) =
      fun ω ↦ (X t ω - X s ω) ^ 2 + 2 * (X s ω * (X t ω - X s ω)) - (Q t ω - Q s ω) := by
    ext ω; dsimp only [M]; ring
  have hint_sq : IntegrableOn (fun ω ↦ (X t ω - X s ω) ^ 2) A μ :=
    ((hX_mem2 t).sub (hX_mem2 s)).integrable_sq.integrableOn
  have hint_cross : IntegrableOn (fun ω ↦ 2 * (X s ω * (X t ω - X s ω))) A μ :=
    (((hX_mem2 s).integrable_mul ((hX_mem2 t).sub (hX_mem2 s))).const_mul 2).integrableOn
  have hint_Q : IntegrableOn (fun ω ↦ Q t ω - Q s ω) A μ :=
    ((quadVarFun_integrable hH t).sub (quadVarFun_integrable hH s)).integrableOn
  have h_tot : ∫ ω in A, M t ω ∂μ - ∫ ω in A, M s ω ∂μ = 0 := by
    have h1 := integral_sub ((hM_int t).integrableOn (s := A)) ((hM_int s).integrableOn (s := A))
    have h2 := integral_sub (hint_sq.add hint_cross) hint_Q
    have h3 := integral_add hint_sq hint_cross
    simp only [Pi.add_apply] at h1 h2 h3
    rw [← h1, h_decomp, h2, h3, integral_const_mul, h_sq_eq, h_cross]
    ring
  linarith

/-- Iterated space-time integral form of `IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub`. -/
theorem IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub_iterated {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand μ ℱ T H) :
    IsAeMartingaleOn μ ℱ 0 T (fun t ω ↦
      (J (fun z ω ↦ if z.1 ≤ t then H z ω else 0) ω) ^ 2 -
        ∫ s in Ioc (0 : ℝ) t, ∫ y, H (s, y) ω ^ 2) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine isAeMartingaleOn_congr_ae
    (IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub hJ hH) fun t _ ↦ ?_
  have ht_sq := (isLinePredictableWalshIntegrand_ite_fst_le (t₀ := t) hH).1.integrable_sq
  have ht_symm : Integrable
      (fun p : Ω × (ℝ × ℝ) ↦ if p.2.1 ≤ t then H p.2 p.1 ^ 2 else 0)
      (μ.prod posHalfLineSpaceTimeMeasure) := by
    refine ((Measure.measurePreserving_swap).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp ?_
    refine ht_sq.congr (.of_forall fun p ↦ ?_)
    by_cases hp : p.1.1 ≤ t <;> simp [Function.uncurry, hp]
  filter_upwards [ht_symm.prod_right_ae] with ω hω
  have hprod : (∫ z, (if z.1 ≤ t then H z ω ^ 2 else 0) ∂posHalfLineSpaceTimeMeasure) =
      ∫ s in Ioc (0 : ℝ) t, ∫ y, H (s, y) ω ^ 2 := by
    rw [posHalfLineSpaceTimeMeasure_def] at hω ⊢
    rw [integral_prod _ hω]
    have hind : (fun s ↦ ∫ y, if s ≤ t then H (s, y) ω ^ 2 else 0) =
        (Iic t).indicator (fun s ↦ ∫ y, H (s, y) ω ^ 2) := by
      ext s; by_cases hs : s ≤ t <;> simp [hs]
    rw [hind, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
  rw [hprod]

/-- **Positive non-vacuity witness**: for every $T > 0$, there exist a `[Nontrivial]` probability
space, a filtration, a space-time white noise, a whole-line Walsh integral, and a predictable
integrand $H$ whose truncated Walsh integral process $X_t = J(H \mathbf{1}_{r \le t})$ is an
$(\mathcal{F}_t, \mu)$-martingale on $[0, T]$, whose compensated quadratic process is an
$(\mathcal{F}_t, \mu)$-martingale on $[0, T]$, and which satisfies $0 < \mathbb{E}[X_T^2]$. -/
theorem exists_canonical_isAeMartingaleOn_sq_sub_pos_var {T : ℝ} (hT : 0 < T) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ)
      (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (H : ℝ × ℝ → Ω → ℝ),
      IsLineWalshIntegralFor μ ℱ T W J ∧
        IsLinePredictableWalshIntegrand μ ℱ T H ∧
        IsAeMartingaleOn μ ℱ 0 T
          (fun t ω ↦ J (fun z ω' ↦ if z.1 ≤ t then H z ω' else 0) ω) ∧
        IsAeMartingaleOn μ ℱ 0 T (fun t ω ↦
          (J (fun z ω' ↦ if z.1 ≤ t then H z ω' else 0) ω) ^ 2 -
            ∫ z, (if z.1 ≤ t then H z ω ^ 2 else 0) ∂posHalfLineSpaceTimeMeasure) ∧
        0 < ∫ ω, (J (fun z ω' ↦ if z.1 ≤ T then H z ω' else 0) ω) ^ 2 ∂μ := by
  obtain ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, H, hJ, hH, hpos⟩ :=
    exists_canonical_isLineWalshIntegralFor_pos_var hT
  have hae : Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod μ]
      Function.uncurry (fun z ω' ↦ if z.1 ≤ T then H z ω' else 0) := by
    filter_upwards [isLinePredictableWalshIntegrand_ae_zero_of_not_mem_Ioc hH] with p hp
    change H p.1 p.2 = if p.1.1 ≤ T then H p.1 p.2 else 0
    by_cases hpT : p.1.1 ≤ T
    · simp [hpT]
    · simp [hpT, hp fun hm ↦ hpT hm.2]
  have hJ_eq : J H =ᵐ[μ] J (fun z ω' ↦ if z.1 ≤ T then H z ω' else 0) :=
    IsLineWalshIntegralFor.congr_ae hJ hH hae
  have hvar_eq : ∫ ω, (J H ω) ^ 2 ∂μ =
      ∫ ω, (J (fun z ω' ↦ if z.1 ≤ T then H z ω' else 0) ω) ^ 2 ∂μ :=
    integral_congr_ae (hJ_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
  exact ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, H, hJ, hH, IsLineWalshIntegralFor.isAeMartingaleOn hJ hH,
    IsLineWalshIntegralFor.isAeMartingaleOn_sq_sub hJ hH, hvar_eq ▸ hpos⟩

end MartingaleTheorems

end ProbabilityTheory.SheCore
