/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StableSemilinear.Basic
public import PaperLib.Analysis.PDE.StableSemilinear.BoundedRegularity
public import PaperLib.Analysis.PDE.StableSemilinear.MovingPlanes
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Smooth Stable Approximation of Weak Stable Semilinear Solutions

This module establishes Dupaigne's smooth stable approximation theorem for weak stable solutions
`u ∈ W^{1,2}_0(Ω)` of `-Δ u = f(u)` on bounded smooth convex domains `Ω ⊆ ℝⁿ` (`n ≥ 2`), where
`f : ℝ → ℝ` is locally Lipschitz, nonnegative, nondecreasing, convex, and superlinear at `+∞`.

## Main declarations

* `TauCeti.PDE.exists_smooth_stable_approx_of_isWeakStableSolution`: Dupaigne's smooth stable
  approximation theorem producing `C²(Ω) ∩ C⁰(closure Ω)` classical stable solutions `u_k` to
  `-Δ u_k = f_k(u_k)` with `0 ≤ u_k ≤ u` a.e., `u_k → u` a.e. and in `L¹(Ω)`.
* `TauCeti.PDE.exists_smooth_stable_approx_witness_ball_fin_two`: non-vacuity witness on the unit
  ball in `ℝ²` with `f(t) = max t 0 ^ 2` and `u = 0`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal Topology

namespace TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

section LocalHelpers

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma tsupport_sq_subset {E : Type*} [TopologicalSpace E] (f : E → ℝ) :
    tsupport (fun x ↦ f x ^ 2) ⊆ tsupport f :=
  closure_mono (Function.support_subset_iff.mpr fun _ hne h0 ↦ hne (by simp [h0]))

private lemma tsupport_abs_subset {E : Type*} [TopologicalSpace E] (f : E → ℝ) :
    tsupport (fun x ↦ |f x|) ⊆ tsupport f :=
  closure_mono (Function.support_subset_iff.mpr fun _ hne h0 ↦ hne (by simp [h0]))

private lemma aesm_comp_val {g : ℝ → ℝ} (hg : Continuous g) (v : W1p volume Ω 2) :
    AEStronglyMeasurable (fun x ↦ g (W1p.value v x)) (volume.restrict (Ω : Set _)) :=
  hg.comp_aestronglyMeasurable (Lp.memLp (W1p.value v)).aestronglyMeasurable

private lemma memLp_comp_of_bounds
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G)
    (p : ℝ≥0∞) (v : W1p volume Ω 2) :
    MemLp (fun x ↦ g (W1p.value v x)) p (volume.restrict (Ω : Set _)) :=
  MemLp.of_bound (aesm_comp_val hg_cont v) G
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]; exact hg_bdd _)

private lemma integrableOn_mul_of_locallyIntegrableOn
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LocallyIntegrableOn g (Ω : Set _) volume)
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) (hh_sub : tsupport h ⊆ (Ω : Set _)) :
    IntegrableOn (fun x ↦ g x * h x) (Ω : Set _) volume := by
  have hloc := hg.integrableOn_compact_subset hh_sub hh_supp.isCompact
  obtain ⟨S, hS⟩ := hh_cont.bounded_above_of_compact_support hh_supp
  have hts : IntegrableOn (fun x ↦ g x * h x) (tsupport h) volume :=
    (hloc.norm.mul_const (max S 0)).mono'
      (hloc.aestronglyMeasurable.mul hh_cont.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hS x).trans (le_max_left _ _)) (norm_nonneg _))
  have heq : (fun x ↦ g x * h x) = (tsupport h).indicator (fun x ↦ g x * h x) := by
    ext x; by_cases hx : x ∈ tsupport h
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [IntegrableOn, heq, integrable_indicator_iff (isClosed_tsupport _).measurableSet,
    IntegrableOn, Measure.restrict_restrict (isClosed_tsupport _).measurableSet,
    inter_eq_self_of_subset_left hh_sub]
  exact hts

private lemma tendsto_subseq_weak_normed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {x : ℕ → E} {R : ℝ} (hx : ∀ k, ‖x k‖ ≤ R) :
    ∃ (y : E) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ ℓ : StrongDual ℝ E, Tendsto (fun j ↦ ℓ (x (φ j))) atTop (𝓝 (ℓ y)) := by
  have hK : IsCompact (toWeakSpace ℝ E '' Metric.closedBall 0 R) :=
    isCompact_toWeakSpace_closedBall surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R
  obtain ⟨_, ⟨y, -, rfl⟩, φ, hφ, ht⟩ := isSeqCompact_toWeakSpace_of_isCompact hK
    (x := fun k ↦ toWeakSpace ℝ E (x k))
    (fun k ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (hx k)))
  exact ⟨y, φ, hφ, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp ht⟩

private lemma exists_w1p0_coe_sub (a b : W1p0 volume Ω 2) :
    ∃ c : W1p0 volume Ω 2, c = a - b ∧
      (c : W1p volume Ω 2) = (a : W1p volume Ω 2) - (b : W1p volume Ω 2) :=
  ⟨a - b, rfl, Submodule.coe_sub (p := (w1p0Submodule volume Ω 2).toSubmodule) a b⟩

end LocalHelpers

/-! ### 1. Stability Inequality and Uniqueness-Stability Rigidity -/

section UniquenessStability

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma lintegral_lowerDeriv_mul_sq_le_of_isWeakStableSolution {f : ℝ → ℝ}
    (hf_lip : LocallyLipschitz f) (hf_mono : Monotone f)
    {u : W1p volume Ω 2} (hu : IsWeakStableSolution Ω f u) (w : W1p0 volume Ω 2) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2) ≤
      ENNReal.ofReal (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2) := by
  have hw_mem : (w : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]; exact w.2
  obtain ⟨uSeq, huSeq_mem, huSeq_tend⟩ := mem_closure_iff_seq_limit.mp hw_mem
  choose φSeq hφSeq using fun j ↦ huSeq_mem j
  have hφ_tend : Tendsto (fun j ↦ W1p.ofTestFunctionₗ volume Ω 2 (φSeq j)) atTop
      (𝓝 (w : W1p volume Ω 2)) := by simpa only [hφSeq] using huSeq_tend
  have hgrad_tend := (W1p.gradientL.continuous.tendsto _).comp hφ_tend
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.valueL.continuous.tendsto _).comp hφ_tend)).exists_seq_tendsto_ae
  have hld_meas : AEMeasurable (fun x ↦ lowerDeriv f (W1p.value u x))
      (volume.restrict (Ω : Set _)) :=
    (measurable_lowerDeriv_of_locallyLipschitz hf_lip).comp_aemeasurable
      (Lp.stronglyMeasurable (W1p.value u)).aemeasurable
  have hfatou := lintegral_liminf_le' (u := (atTop : Filter ℕ)) (μ := volume.restrict (Ω : Set _))
    (f := fun j x ↦ ENNReal.ofReal (lowerDeriv f (W1p.value u x) * (φSeq (ns j) x) ^ 2))
    fun j ↦ (hld_meas.mul ((φSeq (ns j)).continuous.pow 2).aemeasurable).ennreal_ofReal
  have hlim_ae : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      ENNReal.ofReal (lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2) =
        liminf (fun j ↦ ENNReal.ofReal (lowerDeriv f (W1p.value u x) *
          (φSeq (ns j) x) ^ 2)) atTop := by
    filter_upwards [hns_ae, ae_all_iff.2 fun j ↦
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (φSeq (ns j))] with x hx hφx
    have hx' : Tendsto (fun j ↦ φSeq (ns j) x) atTop (𝓝 (W1p.value (w : W1p volume Ω 2) x)) := by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        hx.congr fun j ↦ by rw [Function.comp_apply, W1p.valueL_apply, hφx j]
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hx'.pow 2).const_mul _)).liminf_eq.symm
  rw [lintegral_congr_ae hlim_ae]
  have hstep : ∀ j, ∫⁻ x in (Ω : Set _),
      ENNReal.ofReal (lowerDeriv f (W1p.value u x) * (φSeq (ns j) x) ^ 2) ≤
      ENNReal.ofReal (∫ x in (Ω : Set _),
        ‖∇ (φSeq (ns j) : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2) := fun j ↦ by
    have hint : IntegrableOn (fun x ↦ lowerDeriv f (W1p.value u x) * (φSeq (ns j) x) ^ 2)
        (Ω : Set _) volume :=
      integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn_lowerDeriv
        ((φSeq (ns j)).continuous.pow 2)
        ((φSeq (ns j)).hasCompactSupport.comp_left (zero_pow two_ne_zero))
        ((tsupport_sq_subset _).trans (φSeq (ns j)).tsupport_subset)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ mul_nonneg (lowerDeriv_nonneg_of_monotone hf_mono _) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hu.stability (φSeq (ns j)))
  have hrhs_tend : Tendsto (fun j ↦ ENNReal.ofReal (∫ x in (Ω : Set _),
      ‖∇ (φSeq (ns j) : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (∫ x in (Ω : Set _), ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hnorm_tend : Tendsto (fun j ↦ ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2
        (φSeq (ns j)))‖ ^ 2) atTop (𝓝 (‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2)) := by
      simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((hgrad_tend.comp hns.tendsto_atTop).norm).pow 2
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hnorm_tend
    refine hnorm_tend.congr fun j ↦ ?_
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact integral_congr_ae
      ((gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 (φSeq (ns j))).mono
        fun x hx ↦ by dsimp only; rw [W1p.gradient_ofTestFunctionₗ, hx])
  exact hfatou.trans ((liminf_le_liminf (Eventually.of_forall hstep)).trans_eq hrhs_tend.liminf_eq)

private lemma exists_pos_strict_secant_of_convex_superlinear {f : ℝ → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_super : Tendsto (fun t ↦ f t / t) atTop atTop) :
    ∃ M : ℝ, 0 < M ∧ ∀ a b : ℝ, a < M → M < b → f b - f a < lowerDeriv f b * (b - a) := by
  set L : ℝ := max (lowerDeriv f 1) 0 + 1
  have h1_mem : (1 : ℝ) ∈ {t : ℝ | lowerDeriv f t ≤ L} := by
    simp only [mem_ofPred_eq, L]; linarith [le_max_left (lowerDeriv f 1) 0]
  have hbdd : BddAbove {t : ℝ | lowerDeriv f t ≤ L} := by
    obtain ⟨T, hT⟩ := (tendsto_atTop_atTop.mp hf_super) (L + |f 0| + 1)
    refine ⟨max T 1, fun t ht ↦ ?_⟩
    by_contra hgt; push Not at hgt
    have ht1 : 1 < t := (le_max_right T 1).trans_lt hgt
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have h1 : f t - f 0 ≤ L * t :=
      (sub_le_lowerDeriv_mul_of_convex hf_conv ht0.le).trans
        ((mul_le_mul_of_nonneg_right ht (by linarith)).trans_eq (by ring))
    have h2 : (L + |f 0| + 1) * t ≤ f t :=
      (le_div_iff₀ ht0).mp (hT t ((le_max_left T 1).trans hgt.le))
    have h3 : f 0 ≤ |f 0| * t :=
      (le_abs_self (f 0)).trans ((mul_one |f 0|).symm.trans_le
        (mul_le_mul_of_nonneg_left ht1.le (abs_nonneg _)))
    have h4 : (L + |f 0| + 1) * t = L * t + |f 0| * t + t := by ring
    linarith
  set M : ℝ := sSup {t : ℝ | lowerDeriv f t ≤ L}
  refine ⟨M, zero_lt_one.trans_le (le_csSup hbdd h1_mem), fun a b ha hb ↦ ?_⟩
  have hb_gt : L < lowerDeriv f b := by
    by_contra hle; exact hb.not_ge (le_csSup hbdd (not_lt.mp hle))
  have hMa : f M - f a ≤ L * (M - a) := by
    have hf_cont : Continuous f := by simpa [interior_univ] using hf_conv.continuousOn_interior
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := M)) ε hε
    obtain ⟨c, hc_mem, hc_gt⟩ := exists_lt_of_lt_csSup ⟨1, h1_mem⟩ (max_lt ha (sub_lt_self M hδ))
    have hc_le : c ≤ M := le_csSup hbdd hc_mem
    have hca : a < c := (le_max_left _ _).trans_lt hc_gt
    have hfc : |f c - f M| < ε := by
      simpa [Real.dist_eq] using hδ_cont (by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hc_le), neg_sub]
        linarith [(le_max_right a (M - δ)).trans_lt hc_gt])
    have hL_nn : 0 ≤ L := by dsimp only [L]; linarith [le_max_right (lowerDeriv f 1) 0]
    have hsec_ac := sub_le_lowerDeriv_mul_of_convex hf_conv hca.le
    have h1 := mul_le_mul_of_nonneg_right hc_mem (sub_pos.mpr hca).le
    have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hc_le a) hL_nn
    linarith [(abs_lt.mp hfc).1]
  linarith [sub_le_lowerDeriv_mul_of_convex hf_conv hb.le,
    mul_lt_mul_of_pos_right hb_gt (sub_pos.mpr ha)]

private lemma energyFormH1_eq_diff_of_compact_bdd
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t) (hf_mono : Monotone f)
    {u ubar vj : W1p volume Ω 2} {w : W1p0 volume Ω 2}
    (hvj_mem : vj ∈ w1p0Submodule volume Ω 2) (hu : IsWeakStableSolution Ω f u)
    (hubar_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value ubar x ≤ W1p.value u x)
    (hw_weak : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (w : W1p volume Ω 2) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) * ψ x)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set _))
    (hvj_supp : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∉ K → W1p.value vj x = 0)
    {Mψ : ℝ} (hMψ : 0 ≤ Mψ)
    (hvj_bd : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value vj x ∧ W1p.value vj x ≤ Mψ) :
    energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) vj =
      ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value vj x := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  obtain ⟨L, χ, hL, hLΩ, hχ_supp, hχ_bd, hχ_tend_W1p⟩ :=
    exists_testFunction_approx_of_compact_bdd (v := ⟨vj, hvj_mem⟩) hK hKΩ hvj_supp hMψ hvj_bd
  obtain ⟨ms, hms, hms_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W1p.valueL.continuous.tendsto _).comp hχ_tend_W1p)).exists_seq_tendsto_ae
  have hlhs_m : Tendsto (fun m ↦ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2)
      (W1p.ofTestFunctionₗ volume Ω 2 (χ (ms m)))) atTop
      (𝓝 (energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) vj)) := by
    simpa only [Function.comp_def, energyFormH1L_apply hcoeff] using
      ((energyFormH1L hcoeff _).continuous.tendsto _).comp (hχ_tend_W1p.comp hms.tendsto_atTop)
  have hrhs_m : Tendsto (fun m ↦ ∫ x in (Ω : Set _),
      (f (W1p.value u x) - f (W1p.value ubar x)) * χ (ms m) x) atTop
      (𝓝 (∫ x in (Ω : Set _),
        (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value vj x)) := by
    have hdomL : IntegrableOn (L.indicator fun x ↦ f (W1p.value u x) * Mψ) (Ω : Set _) volume := by
      rw [IntegrableOn, integrable_indicator_iff hL.measurableSet, IntegrableOn,
        Measure.restrict_restrict hL.measurableSet, inter_eq_self_of_subset_left hLΩ]
      exact (hu.locallyIntegrableOn_comp.integrableOn_compact_subset hLΩ hL).mul_const Mψ
    refine tendsto_integral_of_dominated_convergence
      (L.indicator fun x ↦ f (W1p.value u x) * Mψ)
      (fun m ↦ (((aesm_comp_val hf_lip.continuous u).sub
        (aesm_comp_val hf_lip.continuous ubar)).mul (χ (ms m)).continuous.aestronglyMeasurable))
      hdomL (fun m ↦ hubar_le_u.mono fun x hx ↦ by
        by_cases hxL : x ∈ L
        · rw [indicator_of_mem hxL, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (sub_nonneg.mpr (hf_mono hx)), abs_of_nonneg (hχ_bd (ms m) x).1]
          exact mul_le_mul (by linarith [hf_nonneg (W1p.value ubar x)])
            (hχ_bd (ms m) x).2 (hχ_bd (ms m) x).1 (hf_nonneg _)
        · rw [indicator_of_notMem hxL,
            image_eq_zero_of_notMem_tsupport fun h ↦ hxL (hχ_supp (ms m) h)]; simp) ?_
    filter_upwards [hms_ae, ae_all_iff.2 fun m ↦
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (χ (ms m))]
      with x hx hval_m
    exact tendsto_const_nhds.mul (by
      simpa only [Function.comp_def, W1p.valueL_apply] using
        hx.congr fun m ↦ by rw [Function.comp_apply, W1p.valueL_apply, hval_m m])
  exact tendsto_nhds_unique hlhs_m (hrhs_m.congr fun m ↦ by
    rw [← hw_weak (χ (ms m)), ← energyFormH1_one_zero_zero_ofTestFunctionₗ])

private lemma trunc_w1p_tendsto_and_val {w : W1p volume Ω 2}
    (hw_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value w x)
    (ψSeq : ℕ → 𝓓(Ω, ℝ))
    (hψ_tend : Tendsto (fun j ↦ W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j)) atTop (𝓝 w)) :
    Tendsto (fun j ↦ w - W1p.posPart (by norm_num)
      (w - W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j)))) atTop (𝓝 w) ∧
    ∀ j, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (w - W1p.posPart (by norm_num)
        (w - W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j)))) x =
        min (max (ψSeq j x) 0) (W1p.value w x) := by
  have h1 : Tendsto (fun j ↦ W1p.posPart (by norm_num)
      (W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j))) atTop (𝓝 w) := by
    rw [← W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hw_nn]
    exact ((W1p.continuous_posPart (mu := volume) (Omega := Ω) (by norm_num)).tendsto _).comp
      hψ_tend
  have hpos0 : W1p.posPart (mu := volume) (Omega := Ω) (p := 2) (by norm_num) 0 = 0 :=
    W1p.posPart_eq_self_of_ae_nonneg (by norm_num) (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
        with x hx
      rw [← W1p.valueL_apply, map_zero, hx, Pi.zero_apply])
  have h2 : Tendsto (fun j ↦ W1p.posPart (by norm_num)
      (w - W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j)))) atTop (𝓝 0) := by
    rw [← hpos0]
    exact ((W1p.continuous_posPart (mu := volume) (Omega := Ω) (by norm_num)).tendsto 0).comp
      (by simpa only [sub_self] using (tendsto_const_nhds (x := w)).sub h1)
  refine ⟨by simpa only [sub_zero] using (tendsto_const_nhds (x := w)).sub h2, fun j ↦ ?_⟩
  set ψ := ψSeq j
  filter_upwards [W1p.value_sub_ae w (W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 ψ)),
    W1p.value_sub_ae w (W1p.posPart (by norm_num)
      (w - W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 ψ))),
    Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ)),
    Lp.coeFn_posPart (W1p.value (w - W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 ψ))),
    W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ]
    with x hs1 hs2 hp1 hp2 hψx
  rw [hs2, Pi.sub_apply, W1p.value_posPart, hp2, hs1, Pi.sub_apply, W1p.value_posPart, hp1, hψx]
  rcases le_total (max (ψ x) 0) (W1p.value w x) with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
  · rw [min_eq_right hle, max_eq_right (sub_nonpos.mpr hle)]; ring

private lemma energyFormH1_le_diff_of_stable_sandwich
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t) (hf_mono : Monotone f)
    {u ubar : W1p volume Ω 2} {w : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f u)
    (hubar_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value ubar x ≤ W1p.value u x)
    (hw_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (w : W1p volume Ω 2) x)
    (hw_weak : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (w : W1p volume Ω 2) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) * ψ x)
    (hdiff_w_int : IntegrableOn
      (fun x ↦ (f (W1p.value u x) - f (W1p.value ubar x)) *
        W1p.value (w : W1p volume Ω 2) x) (Ω : Set _) volume) :
    ∫ x in (Ω : Set _), ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 ≤
      ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) *
        W1p.value (w : W1p volume Ω 2) x := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hw_mem : (w : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]; exact w.2
  obtain ⟨uSeq, huSeq_mem, huSeq_tend⟩ := mem_closure_iff_seq_limit.mp hw_mem
  choose ψSeq hψSeq using fun j ↦ huSeq_mem j
  have hψ_tend : Tendsto (fun j ↦ W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j)) atTop
      (𝓝 (w : W1p volume Ω 2)) := by simpa only [hψSeq] using huSeq_tend
  obtain ⟨hw_sub_tend, hw_sub_val⟩ := trunc_w1p_tendsto_and_val hw_nn ψSeq hψ_tend
  let vSeq : ℕ → W1p volume Ω 2 := fun j ↦ (w : W1p volume Ω 2) - W1p.posPart (by norm_num)
    ((w : W1p volume Ω 2) - W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 (ψSeq j)))
  have hvSeq_mem : ∀ j, vSeq j ∈ w1p0Submodule volume Ω 2 := fun j ↦
    (w1p0Submodule volume Ω 2).sub_mem w.2
      (W1p.posPart_mem_w1p0Submodule (by norm_num) ((w1p0Submodule volume Ω 2).sub_mem w.2
        (W1p.posPart_mem_w1p0Submodule (by norm_num)
          (W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψSeq j)))))
  have hv_bound : ∀ j, energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (vSeq j) ≤
      ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) *
        W1p.value (w : W1p volume Ω 2) x := fun j ↦ by
    obtain ⟨S₀, hS₀⟩ := (ψSeq j).continuous.bounded_above_of_compact_support
      (ψSeq j).hasCompactSupport
    have heq_vj := energyFormH1_eq_diff_of_compact_bdd hf_lip hf_nonneg hf_mono (hvSeq_mem j) hu
      hubar_le_u hw_weak (ψSeq j).hasCompactSupport.isCompact (ψSeq j).tsupport_subset
      (by filter_upwards [hw_sub_val j, hw_nn] with x hval hwnn hxK
          rw [hval, image_eq_zero_of_notMem_tsupport hxK, max_self, min_eq_left hwnn])
      (le_max_right S₀ 0)
      (by filter_upwards [hw_sub_val j, hw_nn] with x hval hwnn
          rw [hval]
          have hxS : |ψSeq j x| ≤ max S₀ 0 :=
            (show |ψSeq j x| ≤ S₀ by simpa [Real.norm_eq_abs] using hS₀ x).trans (le_max_left _ _)
          exact ⟨le_min (le_max_right _ _) hwnn,
            (min_le_left _ _).trans (max_le ((le_abs_self _).trans hxS) (le_max_right _ _))⟩)
    rw [heq_vj]
    refine integral_mono_ae ?_ hdiff_w_int ?_
    · refine hdiff_w_int.mono' (((aesm_comp_val hf_lip.continuous u).sub
        (aesm_comp_val hf_lip.continuous ubar)).mul
        (Lp.memLp (W1p.value (vSeq j))).aestronglyMeasurable) ?_
      filter_upwards [hubar_le_u, hw_sub_val j, hw_nn] with x hle hv h0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)), hv,
        abs_of_nonneg (le_min (le_max_right _ _) h0)]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (hf_mono hle))
    · filter_upwards [hubar_le_u, hw_sub_val j] with x hle hv
      rw [hv]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr (hf_mono hle))
  have hlhs_v : Tendsto (fun j ↦ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2)
      (vSeq j)) atTop
      (𝓝 (energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2))) := by
    simpa only [Function.comp_def, energyFormH1L_apply hcoeff] using
      ((energyFormH1L hcoeff (w : W1p volume Ω 2)).continuous.tendsto _).comp hw_sub_tend
  have hself_eq : energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2) =
      ∫ x in (Ω : Set _), ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 := by
    rw [energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)
  rw [← hself_eq]; exact le_of_tendsto hlhs_v (Eventually.of_forall hv_bound)

private lemma sandwich_eq_lowerDeriv_mul_sq_ae
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    {u ubar : W1p volume Ω 2} {w : W1p0 volume Ω 2} (hw_coe : (w : W1p volume Ω 2) = u - ubar)
    (hu : IsWeakStableSolution Ω f u)
    (hubar_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value ubar x ≤ W1p.value u x)
    (hubar_weak : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient ubar x, ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), f (W1p.value ubar x) * ψ x) :
    (∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (w : W1p volume Ω 2) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) * ψ x) ∧
    (∀ᵐ x ∂volume.restrict (Ω : Set _),
      (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value (w : W1p volume Ω 2) x =
      lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2) := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hw_val : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (w : W1p volume Ω 2) x = W1p.value u x - W1p.value ubar x := by
    filter_upwards [W1p.value_sub_ae u ubar] with x hx; rw [hw_coe, hx, Pi.sub_apply]
  have hw_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (w : W1p volume Ω 2) x := by
    filter_upwards [hw_val, hubar_le_u] with x hv hle; linarith
  have hw_weak : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (w : W1p volume Ω 2) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), (f (W1p.value u x) - f (W1p.value ubar x)) * ψ x := fun ψ ↦ by
    have h1 := energyFormH1_one_zero_zero_ofTestFunctionₗ (w : W1p volume Ω 2) ψ
    have h2 := (energyFormH1_one_zero_zero_ofTestFunctionₗ u ψ).trans (hu.weak_eq ψ)
    have h3 := (energyFormH1_one_zero_zero_ofTestFunctionₗ ubar ψ).trans (hubar_weak ψ)
    rw [← h1, hw_coe, energyFormH1_sub_left hcoeff, h2, h3]
    have hfubar_loc : LocallyIntegrableOn
        (fun x ↦ f (W1p.value ubar x)) (Ω : Set _) volume := fun x hx ↦ by
      obtain ⟨s, hs, hsu⟩ := hu.locallyIntegrableOn_comp x hx
      refine ⟨s ∩ (Ω : Set _), inter_mem hs self_mem_nhdsWithin,
        (hsu.mono_set inter_subset_left).mono' ((aesm_comp_val hf_lip.continuous ubar).mono_measure
          (Measure.restrict_mono_set _ inter_subset_right)) ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hubar_le_u] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]
      exact hf_mono hy
    rw [← integral_sub
      (integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn_comp
        ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset)
      (integrableOn_mul_of_locallyIntegrableOn hfubar_loc
        ψ.continuous ψ.hasCompactSupport ψ.tsupport_subset)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hsand_stab := lintegral_lowerDeriv_mul_sq_le_of_isWeakStableSolution hf_lip hf_mono hu w
  have hdiff_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      0 ≤ (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value (w : W1p volume Ω 2) x :=
    hubar_le_u.mp (hw_nn.mono fun x h0 hle ↦ mul_nonneg (sub_nonneg.mpr (hf_mono hle)) h0)
  have hdiff_le_ld : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value (w : W1p volume Ω 2) x ≤
      lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2 := by
    filter_upwards [hubar_le_u, hw_val, hw_nn] with x hle hval h0
    calc (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value (w : W1p volume Ω 2) x
        ≤ (lowerDeriv f (W1p.value u x) * (W1p.value u x - W1p.value ubar x)) *
            W1p.value (w : W1p volume Ω 2) x :=
          mul_le_mul_of_nonneg_right (sub_le_lowerDeriv_mul_of_convex hf_conv hle) h0
      _ = lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2 := by
          rw [← hval]; ring
  have hld_w2_int : IntegrableOn
      (fun x ↦ lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2)
      (Ω : Set _) volume :=
    ⟨(((measurable_lowerDeriv_of_locallyLipschitz hf_lip).comp_aemeasurable
      (Lp.stronglyMeasurable (W1p.value u)).aemeasurable).aestronglyMeasurable).mul
      ((Lp.memLp (W1p.value (w : W1p volume Ω 2))).aestronglyMeasurable.pow 2),
      lt_of_le_of_lt (le_of_eq (lintegral_congr_ae (ae_of_all _ fun x ↦
        Real.eNorm_eq_ofReal (mul_nonneg (lowerDeriv_nonneg_of_monotone hf_mono _) (sq_nonneg _)))))
        (hsand_stab.trans_lt ENNReal.ofReal_lt_top)⟩
  have hdiff_meas := ((aesm_comp_val hf_lip.continuous u).sub
    (aesm_comp_val hf_lip.continuous ubar)).mul
    (Lp.memLp (W1p.value (w : W1p volume Ω 2))).aestronglyMeasurable
  have hdiff_w_int : IntegrableOn
      (fun x ↦ (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value (w : W1p volume Ω 2) x)
      (Ω : Set _) volume :=
    hld_w2_int.mono' hdiff_meas (by
      filter_upwards [hdiff_nn, hdiff_le_ld] with x h0 hle
      rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  have hgrad_le_diff := energyFormH1_le_diff_of_stable_sandwich hf_lip hf_nonneg hf_mono hu
    hubar_le_u hw_nn hw_weak hdiff_w_int
  have hstab_real : ∫ x in (Ω : Set _),
      lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2 ≤
      ∫ x in (Ω : Set _), ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2 := by
    have h1 := hsand_stab
    rw [← ofReal_integral_eq_lintegral_ofReal hld_w2_int
      (ae_of_all _ fun x ↦ mul_nonneg (lowerDeriv_nonneg_of_monotone hf_mono _) (sq_nonneg _))]
      at h1
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp h1
  have hint_eq : ∫ x in (Ω : Set _),
      (lowerDeriv f (W1p.value u x) * (W1p.value (w : W1p volume Ω 2) x) ^ 2 -
      (f (W1p.value u x) - f (W1p.value ubar x)) * W1p.value (w : W1p volume Ω 2) x) = 0 := by
    rw [integral_sub hld_w2_int hdiff_w_int]
    linarith [integral_mono_ae hdiff_w_int hld_w2_int hdiff_le_ld]
  exact ⟨hw_weak,
    ((integral_eq_zero_iff_of_nonneg_ae (hdiff_le_ld.mono fun x hx ↦ sub_nonneg.mpr hx)
      (hld_w2_int.sub hdiff_w_int)).mp hint_eq).mono fun x hx ↦ (sub_eq_zero.mp hx).symm⟩

private lemma ball_dichotomy_of_sandwich [Nonempty (Fin n)]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u ubar w : W1p volume Ω 2} (hw_val : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value w x = W1p.value u x - W1p.value ubar x)
    (M : ℝ) (hM_pos : 0 < M)
    (hubar_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value ubar x ≤ W1p.value u x)
    (hw_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value w x)
    (hw_nz : ¬ ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value w x = 0)
    (hw_super : ∀ v : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p volume Ω 2) x) →
        0 ≤ energyFormH1 (fun _ ↦ 1) 0 0 w (v : W1p volume Ω 2))
    (hno_cross : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      0 < W1p.value w x → W1p.value u x ≤ M ∨ M ≤ W1p.value ubar x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (hr : 0 < r) (hcbΩ : closedBall x₀ r ⊆ (Ω : Set _)) :
    (∀ᵐ x ∂volume.restrict (ball x₀ r), W1p.value u x ≤ M) ∨
    (∀ᵐ x ∂volume.restrict (ball x₀ r), M < W1p.value u x) := by
  have ⟨c, hc_pos, hc_bd⟩ : ∃ c > 0, ∀ᵐ x ∂volume.restrict (closedBall x₀ r),
      c ≤ W1p.value w x := by
    by_contra hno; push Not at hno
    refine hw_nz ((uniformlyEllipticOn_const_one_one (n := Fin n)
      (Ω : Set (EuclideanSpace ℝ (Fin n)))).ae_value_eq_of_frequently_lt_add_of_isCompact
      (mu := volume) (Omega := Ω) (u := w) aestronglyMeasurable_const
      hΩ.isPreconnected hw_super hw_nn (isCompact_closedBall x₀ r) hcbΩ fun ε hε ↦ ?_)
    intro hev
    refine (hno ε hε ?_).elim
    filter_upwards [hev] with x hx
    rw [zero_add] at hx; exact hx
  set w1 : W1p volume Ω 2 :=
    W1p.posPartAbove (by norm_num) hM_pos.le u - W1p.posPartAbove (by norm_num) hM_pos.le ubar
  have hw1_val : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value w1 x = max (W1p.value u x - M) 0 - max (W1p.value ubar x - M) 0 := by
    filter_upwards [W1p.value_sub_ae (W1p.posPartAbove (by norm_num) hM_pos.le u)
        (W1p.posPartAbove (by norm_num) hM_pos.le ubar),
      W1p.value_posPartAbove_ae (by norm_num) hM_pos.le u,
      W1p.value_posPartAbove_ae (by norm_num) hM_pos.le ubar] with x hsub huM hubarM
    rw [hsub, Pi.sub_apply, huM, hubarM]
  set B : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x₀ r, isOpen_ball⟩
  have hBΩ : B ≤ Ω := ball_subset_closedBall.trans hcbΩ
  set w1B : W1p volume B 2 := W1p.restrictL hBΩ w1
  set hB : W1p volume B 2 := w1B - W1p.posPartAbove (by norm_num) hc_pos.le w1B
  have hhB_val : ∀ᵐ x ∂volume.restrict (ball x₀ r),
      W1p.value hB x = if W1p.value u x ≤ M then 0 else c := by
    filter_upwards [W1p.value_sub_ae w1B (W1p.posPartAbove (by norm_num) hc_pos.le w1B),
      W1p.value_posPartAbove_ae (by norm_num) hc_pos.le w1B, W1p.value_restrictL_ae hBΩ w1,
      ae_restrict_of_ae_restrict_of_subset hBΩ hw1_val,
      ae_restrict_of_ae_restrict_of_subset hBΩ hw_val,
      ae_restrict_of_ae_restrict_of_subset hBΩ hubar_le_u,
      ae_restrict_of_ae_restrict_of_subset hBΩ hno_cross,
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall hc_bd]
      with x hsub hpos hres hw1x hwx hle hnc hc
    rw [hsub, Pi.sub_apply, hpos, hres, hw1x]
    split_ifs with huM
    · rw [max_eq_right (sub_nonpos.mpr huM), max_eq_right (sub_nonpos.mpr (hle.trans huM)),
        sub_self, zero_sub, zero_sub, max_eq_right (neg_nonpos.mpr hc_pos.le), neg_zero]
    · have hubarM := (hnc (hc_pos.trans_le hc)).resolve_left huM
      rw [max_eq_left (sub_nonneg.mpr (not_le.mp huM).le), max_eq_left (sub_nonneg.mpr hubarM),
        show (W1p.value u x - M) - (W1p.value ubar x - M) = W1p.value w x from by rw [hwx]; ring,
        max_eq_left (sub_nonneg.mpr hc)]; ring
  have hhB_grad0 : W1p.gradient hB = 0 := by
    refine Lp.ext ?_
    filter_upwards [W1p.gradient_ae_eq_zero_on_level_set (by norm_num) hB 0,
      W1p.gradient_ae_eq_zero_on_level_set (by norm_num) hB c,
      hhB_val, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (ball x₀ r))]
      with x hz0 hzc hv h0
    rw [h0]; split_ifs at hv <;> [exact hz0 hv; exact hzc hv]
  obtain ⟨k_val, hk_ae⟩ :=
    W1p.exists_value_ae_eq_const_of_gradient_eq_zero (convex_ball x₀ r).isPreconnected hhB_grad0
  have : (ae (volume.restrict (ball x₀ r))).NeBot :=
    ae_restrict_neBot.mpr (measure_ball_pos volume x₀ hr).ne'
  obtain ⟨y, hy1, hy2⟩ := (hk_ae.and hhB_val).exists
  by_cases hyM : W1p.value u y ≤ M
  · left
    have hk0 : k_val = 0 := by simp only [hyM, ↓reduceIte] at hy2; linarith
    filter_upwards [hk_ae, hhB_val] with x hx1 hx2
    by_contra hnot; simp only [hnot, ↓reduceIte] at hx2; linarith
  · right
    have hkc : k_val = c := by simp only [hyM, ↓reduceIte] at hy2; linarith
    filter_upwards [hk_ae, hhB_val] with x hx1 hx2
    by_contra hnot; simp only [not_lt.mp hnot, ↓reduceIte] at hx2; linarith

private lemma ae_le_of_ball_dichotomy [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 volume Ω 2} {M : ℝ} (hM_pos : 0 < M)
    (hball_dich : ∀ x₀ r, 0 < r → closedBall x₀ r ⊆ (Ω : Set _) →
      (∀ᵐ x ∂volume.restrict (ball x₀ r), W1p.value (u : W1p volume Ω 2) x ≤ M) ∨
      (∀ᵐ x ∂volume.restrict (ball x₀ r), M < W1p.value (u : W1p volume Ω 2) x)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value (u : W1p volume Ω 2) x ≤ M := by
  obtain ⟨_, _, hpoin⟩ := norm_value_le_poincare_of_isBounded (Ω := Ω) hΩ.isBounded
  set S₀ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ (Ω : Set _) | ∃ r > 0,
    ∀ᵐ y ∂volume.restrict (ball x r), W1p.value (u : W1p volume Ω 2) y ≤ M}
  set S₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ (Ω : Set _) | ∃ r > 0,
    ∀ᵐ y ∂volume.restrict (ball x r), M < W1p.value (u : W1p volume Ω 2) y}
  have hS_open : ∀ (P : ℝ → Prop), IsOpen {x ∈ (Ω : Set _) | ∃ r > 0,
      ∀ᵐ y ∂volume.restrict (ball x r), P (W1p.value (u : W1p volume Ω 2) y)} := fun P ↦ by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hxΩ, r, hr, hball⟩
    obtain ⟨r', hr', hr'Ω⟩ := Metric.isOpen_iff.mp Ω.isOpen x hxΩ
    refine Filter.mem_of_superset (ball_mem_nhds x (lt_min hr hr')) fun z hz ↦ ?_
    have hdist : dist z x < min r r' := mem_ball.mp hz
    exact ⟨hr'Ω (mem_ball.mpr (hdist.trans_le (min_le_right _ _))),
      r - dist z x, sub_pos.mpr (hdist.trans_le (min_le_left _ _)),
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by linarith)) hball⟩
  have hcover : (Ω : Set _) ⊆ S₀ ∪ S₁ := fun x hx ↦ by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    rcases hball_dich x (r / 2) (half_pos hr)
        ((closedBall_subset_ball (half_lt_self hr)).trans hrΩ) with h0 | h1
    · exact Or.inl ⟨hx, r / 2, half_pos hr, h0⟩
    · exact Or.inr ⟨hx, r / 2, half_pos hr, h1⟩
  have hdisj : (Ω : Set _) ∩ (S₀ ∩ S₁) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro _ ⟨_, r₀, hr₀, h0⟩ ⟨_, r₁, hr₁, h1⟩
    have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
    have : (ae (volume.restrict (ball x (min r₀ r₁)))).NeBot :=
      ae_restrict_neBot.mpr (measure_ball_pos volume x hr).ne'
    obtain ⟨y, hy0, hy1⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_left r₀ r₁)) h0).and
        (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (min_le_right r₀ r₁)) h1)).exists
    linarith
  have hloc_ae : ∀ (P : ℝ → Prop), ((Ω : Set _) ⊆ {x ∈ (Ω : Set _) | ∃ r > 0,
      ∀ᵐ y ∂volume.restrict (ball x r), P (W1p.value (u : W1p volume Ω 2) y)}) →
      ∀ᵐ x ∂volume.restrict (Ω : Set _), P (W1p.value (u : W1p volume Ω 2) x) := fun P hsub ↦ by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet, ae_iff]
    refine measure_null_of_locally_null _ fun x hx ↦ ?_
    obtain ⟨_, r, hr, hball⟩ := hsub (not_imp.mp hx).1
    rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hball
    exact ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds x hr),
      measure_mono_null (fun y hy ↦ not_imp.mpr ⟨hy.2, (not_imp.mp hy.1).2⟩) hball⟩
  rcases (isPreconnected_iff_subset_of_disjoint.mp hΩ.isPreconnected) S₀ S₁
      (hS_open (· ≤ M)) (hS_open (M < ·)) hcover hdisj with hΩ0 | hΩ1
  · exact hloc_ae (· ≤ M) hΩ0
  · exfalso
    have hu_gt_M := hloc_ae (M < ·) hΩ1
    obtain ⟨uM, _, huM_coe⟩ := exists_w1p0_coe_sub u
      ⟨W1p.posPartAbove (by norm_num) hM_pos.le (u : W1p volume Ω 2),
        W1p.posPartAbove_mem_w1p0Submodule (by norm_num) hM_pos.le u.2⟩
    have huM_val : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value (uM : W1p volume Ω 2) x = M := by
      filter_upwards [W1p.value_sub_ae (u : W1p volume Ω 2)
          (W1p.posPartAbove (by norm_num) hM_pos.le (u : W1p volume Ω 2)),
        W1p.value_posPartAbove_ae (by norm_num) hM_pos.le (u : W1p volume Ω 2),
        hu_gt_M] with x hsub hpos hgt
      rw [huM_coe, hsub, Pi.sub_apply, hpos, max_eq_left (sub_nonneg.mpr hgt.le)]; ring
    have huM_grad0 : W1p.gradient (uM : W1p volume Ω 2) = 0 := by
      refine Lp.ext ?_
      filter_upwards [W1p.gradient_ae_eq_zero_on_level_set (by norm_num) (uM : W1p volume Ω 2) M,
        huM_val, Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hz hv h0
      rw [h0]; exact hz hv
    have hpoin_uM := hpoin uM; rw [huM_grad0, norm_zero, mul_zero] at hpoin_uM
    have huM0 : W1p.value (uM : W1p volume Ω 2) = 0 :=
      norm_eq_zero.mp (le_antisymm hpoin_uM (norm_nonneg _))
    have : (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).NeBot :=
      ae_restrict_neBot.mpr (Ω.isOpen.measure_pos volume hΩ.nonempty).ne'
    obtain ⟨x, hx1, hx2⟩ := (huM_val.and ((Lp.ext_iff.mp huM0).trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))).exists
    rw [Pi.zero_apply] at hx2; linarith

private theorem ae_eq_of_le_weak_solution_of_unbounded [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_super : Tendsto (fun t ↦ f t / t) atTop atTop)
    {u ubar : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    (hubdd : ¬ ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (u : W1p volume Ω 2) x| ≤ M)
    (hubar_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (ubar : W1p volume Ω 2) x)
    (hubar_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (ubar : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x)
    (hubar_weak : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (ubar : W1p volume Ω 2) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), f (W1p.value (ubar : W1p volume Ω 2) x) * ψ x) :
    W1p.value (ubar : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
      W1p.value (u : W1p volume Ω 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  obtain ⟨w, _, hw_coe⟩ := exists_w1p0_coe_sub u ubar
  have hw_val : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (w : W1p volume Ω 2) x =
        W1p.value (u : W1p volume Ω 2) x - W1p.value (ubar : W1p volume Ω 2) x := by
    filter_upwards [W1p.value_sub_ae (u : W1p volume Ω 2) (ubar : W1p volume Ω 2)] with x hx
    rw [hw_coe, hx, Pi.sub_apply]
  have hw_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (w : W1p volume Ω 2) x := by
    filter_upwards [hw_val, hubar_le_u] with x hv hle; linarith
  obtain ⟨hw_weak, hsand_eq⟩ := sandwich_eq_lowerDeriv_mul_sq_ae hf_lip hf_nonneg hf_mono hf_conv
    hw_coe hu hubar_le_u hubar_weak
  have hw_zero : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value (w : W1p volume Ω 2) x = 0 := by
    by_contra hw_nz
    obtain ⟨M, hM_pos, hM_strict⟩ := exists_pos_strict_secant_of_convex_superlinear hf_conv hf_super
    have hw_super : ∀ v : W1p0 volume Ω 2,
        (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p volume Ω 2) x) →
          0 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (v : W1p volume Ω 2) := fun v hv ↦
      energyFormH1_nonneg_of_forall_testFunction_nonneg (fun ψ hψ ↦ by
        rw [hw_weak ψ]
        exact integral_nonneg_of_ae (hubar_le_u.mono fun x hx ↦
          mul_nonneg (sub_nonneg.mpr (hf_mono hx)) (hψ x))) hv
    have hno_cross : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        0 < W1p.value (w : W1p volume Ω 2) x →
          W1p.value (u : W1p volume Ω 2) x ≤ M ∨ M ≤ W1p.value (ubar : W1p volume Ω 2) x := by
      filter_upwards [hsand_eq, hw_val] with x heq hval hwpos
      by_contra hcross; push Not at hcross
      have hstr := hM_strict _ _ hcross.2 hcross.1
      rw [← hval] at hstr
      have hmul := mul_lt_mul_of_pos_right hstr hwpos
      have : lowerDeriv f (W1p.value (u : W1p volume Ω 2) x) * W1p.value (w : W1p volume Ω 2) x *
          W1p.value (w : W1p volume Ω 2) x =
          lowerDeriv f (W1p.value (u : W1p volume Ω 2) x) *
            (W1p.value (w : W1p volume Ω 2) x) ^ 2 := by ring
      linarith
    have hu_le_M := ae_le_of_ball_dichotomy hΩ hM_pos
      (ball_dichotomy_of_sandwich hΩ hw_val M hM_pos hubar_le_u hw_nn hw_nz hw_super hno_cross)
    exact hubdd ⟨M, by
      filter_upwards [hubar_nn, hubar_le_u, hu_le_M] with x h1 h2 hle
      rw [abs_of_nonneg (h1.trans h2)]; exact hle⟩
  filter_upwards [hw_val, hw_zero] with x hval hz; linarith

end UniquenessStability

/-! ### 3. Smooth Stable Approximation Theorem -/

section SmoothApproximation

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma approx_grad_norm_le
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {f g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) (hglef : ∀ t, g t ≤ f t)
    {u ukW : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    (hukW_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (ukW : W1p volume Ω 2) x)
    (hukW_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (ukW : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x)
    (hukW_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (ukW : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set _), g (W1p.value (ukW : W1p volume Ω 2) x) *
          W1p.value (v : W1p volume Ω 2) x) :
    ‖W1p.gradient (ukW : W1p volume Ω 2)‖ ≤ ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hge0 : 0 ≤ energyFormH1 (fun _ ↦ 1) 0 0
      ((u : W1p volume Ω 2) - (ukW : W1p volume Ω 2)) (ukW : W1p volume Ω 2) := by
    refine energyFormH1_nonneg_of_forall_testFunction_nonneg (fun φ hφ ↦ ?_) hukW_nn
    let φ0 : W1p0 volume Ω 2 :=
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hφ_ae := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ
    have heq_uk : energyFormH1 (fun _ ↦ 1) 0 0 (ukW : W1p volume Ω 2) (φ0 : W1p volume Ω 2) =
        ∫ x in (Ω : Set _), g (W1p.value (ukW : W1p volume Ω 2) x) * φ x :=
      (hukW_eq φ0).trans (integral_congr_ae (hφ_ae.mono fun x hx ↦ by
        change g (W1p.value (ukW : W1p volume Ω 2) x) *
          W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) x = _
        rw [hx]))
    rw [← energyFormH1_one_zero_zero_ofTestFunctionₗ, energyFormH1_sub_left hcoeff,
      energyFormH1_one_zero_zero_ofTestFunctionₗ, hu.weak_eq φ,
      show W1p.ofTestFunctionₗ volume Ω 2 φ = (φ0 : W1p volume Ω 2) from rfl, heq_uk]
    have hg_int : IntegrableOn (fun x ↦ g (W1p.value (ukW : W1p volume Ω 2) x))
        (Ω : Set _) volume :=
      (memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2 (ukW : W1p volume Ω 2)).integrable one_le_two
    exact sub_nonneg.mpr (integral_mono_ae
      (integrableOn_mul_of_locallyIntegrableOn hg_int.locallyIntegrableOn
        φ.continuous φ.hasCompactSupport φ.tsupport_subset)
      (integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn_comp
        φ.continuous φ.hasCompactSupport φ.tsupport_subset)
      (hukW_le_u.mono fun x hx ↦
        mul_le_mul_of_nonneg_right ((hg_mono hx).trans (hglef _)) (hφ x)))
  rw [energyFormH1_sub_left hcoeff, energyFormH1_one_zero_zero_eq_inner,
    energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq, sub_nonneg] at hge0
  have hcs := hge0.trans (real_inner_le_norm _ _)
  by_cases h0 : ‖W1p.gradient (ukW : W1p volume Ω 2)‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖W1p.gradient (ukW : W1p volume Ω 2)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private lemma inner_tendsto_of_weak_tendsto
    {ukW : ℕ → W1p0 volume Ω 2} {ubar : W1p0 volume Ω 2} {ψ : ℕ → ℕ}
    (hw : ∀ ℓ : StrongDual ℝ (W1p0 volume Ω 2),
      Tendsto (fun j ↦ ℓ (ukW (ψ j))) atTop (𝓝 (ℓ ubar)))
    (y : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun j ↦ ⟪W1p.value (ukW (ψ j) : W1p volume Ω 2), y⟫_ℝ) atTop
      (𝓝 ⟪W1p.value (ubar : W1p volume Ω 2), y⟫_ℝ) := by
  let ℓ : StrongDual ℝ (W1p0 volume Ω 2) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟪W1p.value (v : W1p volume Ω 2), y⟫_ℝ
        map_add' := fun u v ↦ by
          rw [Submodule.coe_add (p := (w1p0Submodule volume Ω 2).toSubmodule),
            ← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply, inner_add_left]
        map_smul' := fun c v ↦ by
          rw [Submodule.coe_smul_of_tower (p := (w1p0Submodule volume Ω 2).toSubmodule),
            ← W1p.valueL_apply, map_smul, W1p.valueL_apply, real_inner_smul_left, RingHom.id_apply,
            smul_eq_mul] }
      ‖y‖ fun v ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm (W1p.value (v : W1p volume Ω 2)) y).trans ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (W1p.norm_value_le (v : W1p volume Ω 2))
          (norm_nonneg y)
  exact hw ℓ

private lemma extract_L2_ae_subseq
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {ukW : ℕ → W1p0 volume Ω 2} {R_bd : ℝ}
    (hukW_norm_le : ∀ k, ‖(ukW k : W1p volume Ω 2)‖ ≤ R_bd)
    {ubar : W1p0 volume Ω 2} {φ₁ : ℕ → ℕ}
    (hweak_tend : ∀ ℓ : StrongDual ℝ (W1p0 volume Ω 2),
      Tendsto (fun j ↦ ℓ (ukW (φ₁ j))) atTop (𝓝 (ℓ ubar))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ x ∂volume.restrict (Ω : Set _),
        Tendsto (fun j ↦ W1p.value (ukW (φ₁ (ψ j)) : W1p volume Ω 2) x) atTop
          (𝓝 (W1p.value (ubar : W1p volume Ω 2) x)) := by
  have hcomp_val : IsCompactOperator
      (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).toLinearMap :=
    W1p0.isCompactOperator_valueL ENNReal.ofNat_ne_top hΩ.isBounded
  have hL2_bdd : Bornology.IsBounded (range fun j ↦ ukW (φ₁ j)) :=
    isBounded_iff_forall_norm_le.mpr ⟨R_bd, by rintro _ ⟨j, rfl⟩; exact hukW_norm_le (φ₁ j)⟩
  obtain ⟨vL2, _, φ₂, hφ₂, hvL2_tend⟩ :=
    (hcomp_val.isCompact_closure_image_of_bounded hL2_bdd).isSeqCompact
      (fun j ↦ subset_closure (mem_image_of_mem _ (mem_range_self j)))
  have hvL2_tend' : Tendsto (fun j ↦ W1p.value (ukW (φ₁ (φ₂ j)) : W1p volume Ω 2)) atTop (𝓝 vL2) :=
    by simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, W1p0.valueL_apply] using
      hvL2_tend
  have hvL2_eq : vL2 = W1p.value (ubar : W1p volume Ω 2) :=
    ext_inner_right ℝ fun y ↦ tendsto_nhds_unique (hvL2_tend'.inner (tendsto_const_nhds (x := y)))
      (inner_tendsto_of_weak_tendsto (fun ℓ ↦ (hweak_tend ℓ).comp hφ₂.tendsto_atTop) y)
  rw [hvL2_eq] at hvL2_tend'
  obtain ⟨φ₃, hφ₃, hae_tend⟩ := (tendstoInMeasure_of_tendsto_Lp hvL2_tend').exists_seq_tendsto_ae
  exact ⟨fun j ↦ φ₂ (φ₃ j), hφ₂.comp hφ₃, hae_tend⟩

private lemma exists_norm_bound_of_grad_bound [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 volume Ω 2} (ukW : ℕ → W1p0 volume Ω 2)
    (hukW_grad_le : ∀ k, ‖W1p.gradient (ukW k : W1p volume Ω 2)‖ ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖) :
    ∃ R_bd : ℝ, ∀ k, ‖(ukW k : W1p volume Ω 2)‖ ≤ R_bd := by
  obtain ⟨P, _, hpoin⟩ := norm_value_le_poincare_of_isBounded (Ω := Ω) hΩ.isBounded
  refine ⟨(P + 1) * ‖W1p.gradient (u : W1p volume Ω 2)‖, fun k ↦ ?_⟩
  have h1 := W1p.norm_le_norm_value_add_norm_gradient (ukW k : W1p volume Ω 2)
  have h2 := hpoin (ukW k); have h3 := hukW_grad_le k
  nlinarith

private lemma tendsto_subseq_weak_w1p0 {ukW : ℕ → W1p0 volume Ω 2} {R_bd : ℝ}
    (hukW_norm_le : ∀ k, ‖(ukW k : W1p volume Ω 2)‖ ≤ R_bd) :
    ∃ (ubar : W1p0 volume Ω 2) (φ₁ : ℕ → ℕ), StrictMono φ₁ ∧
      ∀ ℓ : StrongDual ℝ (W1p0 volume Ω 2),
        Tendsto (fun j ↦ ℓ (ukW (φ₁ j))) atTop (𝓝 (ℓ ubar)) :=
  tendsto_subseq_weak_normed (x := ukW) (R := R_bd) (fun k ↦ hukW_norm_le k)

private lemma weak_eq_of_subseq_ae
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) {u ubar : W1p0 volume Ω 2}
    (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    (fk : ℕ → ℝ → ℝ) (hfk_cont : ∀ k, Continuous (fk k)) (hfk_nn : ∀ k t, 0 ≤ fk k t)
    (hfk_mono : ∀ k, Monotone (fk k)) (hfk_le_f : ∀ k t, fk k t ≤ f t)
    (hfk_tend : ∀ t, Tendsto (fun k ↦ fk k t) atTop (𝓝 (f t)))
    (ukW : ℕ → W1p0 volume Ω 2)
    (hukW_le_u : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (ukW k : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x)
    (hukW_eq : ∀ k (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (ukW k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set _), fk k (W1p.value (ukW k : W1p volume Ω 2) x) *
          W1p.value (v : W1p volume Ω 2) x)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hweak_φ : ∀ ℓ : StrongDual ℝ (W1p0 volume Ω 2),
      Tendsto (fun j ↦ ℓ (ukW (φ j))) atTop (𝓝 (ℓ ubar)))
    (hae_tend : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun j ↦ W1p.value (ukW (φ j) : W1p volume Ω 2) x) atTop
        (𝓝 (W1p.value (ubar : W1p volume Ω 2) x))) :
    ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set _), ⟪W1p.gradient (ubar : W1p volume Ω 2) x,
          ∇ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ =
        ∫ x in (Ω : Set _), f (W1p.value (ubar : W1p volume Ω 2) x) * ψ x := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hfk_comp_tend : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun j ↦ fk (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x)) atTop
        (𝓝 (f (W1p.value (ubar : W1p volume Ω 2) x))) := by
    filter_upwards [hae_tend] with x hx
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδ_f⟩ := Metric.continuousAt_iff.mp
      (hf_lip.continuous.continuousAt (x := W1p.value (ubar : W1p volume Ω 2) x)) (ε / 2)
      (half_pos hε)
    obtain ⟨J₁, hJ₁⟩ := (Metric.tendsto_atTop.mp hx) (δ / 2) (half_pos hδ)
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp
      (hfk_tend (W1p.value (ubar : W1p volume Ω 2) x - δ / 2))) (ε / 2) (half_pos hε)
    obtain ⟨J₂, hJ₂⟩ := (tendsto_atTop_atTop.mp hφ_mono.tendsto_atTop) K₀
    refine ⟨max J₁ J₂, fun j hj ↦ ?_⟩
    have hdist_u := hJ₁ j ((le_max_left J₁ J₂).trans hj)
    have hupper : fk (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x) ≤
        f (W1p.value (ubar : W1p volume Ω 2) x) + ε / 2 := by
      have h1 := hfk_le_f (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x)
      have h2 := hδ_f (hdist_u.trans (half_lt_self hδ)); rw [Real.dist_eq] at h2
      linarith [(abs_lt.mp h2).2]
    have hlower : f (W1p.value (ubar : W1p volume Ω 2) x) - ε <
        fk (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x) := by
      have h1 : W1p.value (ubar : W1p volume Ω 2) x - δ / 2 ≤
          W1p.value (ukW (φ j) : W1p volume Ω 2) x := by
        rw [Real.dist_eq] at hdist_u; linarith [(abs_lt.mp hdist_u).1]
      have h2 := hfk_mono (φ j) h1
      have h3 := hK₀ (φ j) (hJ₂ j ((le_max_right J₁ J₂).trans hj))
      have h4 := hδ_f (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)
      rw [Real.dist_eq] at h3 h4; linarith [(abs_lt.mp h3).1, (abs_lt.mp h4).1]
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  intro ψ
  let ψ0 : W1p0 volume Ω 2 :=
    ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have hlhs : Tendsto (fun j ↦ energyFormH1 (fun _ ↦ 1) 0 0
      (ukW (φ j) : W1p volume Ω 2) (ψ0 : W1p volume Ω 2)) atTop
      (𝓝 (energyFormH1 (fun _ ↦ 1) 0 0 (ubar : W1p volume Ω 2) (ψ0 : W1p volume Ω 2))) := by
    let ℓ : StrongDual ℝ (W1p0 volume Ω 2) := (energyFormH1L0 hcoeff).flip ψ0
    have h := hweak_φ ℓ
    have heq_goal : energyFormH1 (fun _ ↦ 1) 0 0 (ubar : W1p volume Ω 2) (ψ0 : W1p volume Ω 2) =
        ℓ ubar := by
      dsimp only [ℓ, ContinuousLinearMap.flip_apply]
      exact (energyFormH1L0_apply hcoeff ubar ψ0).symm
    rw [heq_goal]
    exact h.congr fun j ↦ by
      dsimp only [ℓ, ContinuousLinearMap.flip_apply]
      exact energyFormH1L0_apply hcoeff _ _
  have hrhs : Tendsto (fun j ↦ ∫ x in (Ω : Set _),
      fk (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x) * ψ x) atTop
      (𝓝 (∫ x in (Ω : Set _), f (W1p.value (ubar : W1p volume Ω 2) x) * ψ x)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ f (W1p.value (u : W1p volume Ω 2) x) * |ψ x|)
      (fun j ↦ (aesm_comp_val (hfk_cont (φ j)) _).mul ψ.continuous.aestronglyMeasurable)
      (integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn_comp ψ.continuous.abs
        (ψ.hasCompactSupport.comp_left abs_zero) ((tsupport_abs_subset _).trans ψ.tsupport_subset))
      (fun j ↦ (hukW_le_u (φ j)).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfk_nn (φ j) _)]
        exact mul_le_mul_of_nonneg_right ((hfk_mono (φ j) hx).trans (hfk_le_f (φ j) _))
          (abs_nonneg _))
      (hfk_comp_tend.mono fun x hx ↦ hx.mul tendsto_const_nhds)
  have heq_j : ∀ j, energyFormH1 (fun _ ↦ 1) 0 0 (ukW (φ j) : W1p volume Ω 2)
      (ψ0 : W1p volume Ω 2) =
      ∫ x in (Ω : Set _), fk (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x) * ψ x := fun j ↦
    (hukW_eq (φ j) ψ0).trans (integral_congr_ae
      ((W1p.value_ofTestFunctionₗ_ae (p := 2) ψ).mono fun x hx ↦ by
        change fk (φ j) (W1p.value (ukW (φ j) : W1p volume Ω 2) x) *
          W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x = _
        rw [hx]))
  rw [← energyFormH1_one_zero_zero_ofTestFunctionₗ]
  exact tendsto_nhds_unique hlhs (hrhs.congr fun j ↦ (heq_j j).symm)

private lemma classical_stable_approx_of_weak (hn : 2 ≤ n)
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_mono : Monotone f)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_nonneg : ∀ t, 0 ≤ f t)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    (k : ℕ) {wk : W1p0 volume Ω 2}
    (hwk_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wk : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x)
    {Mk : ℝ} (hwk_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (wk : W1p volume Ω 2) x| ≤ Mk)
    (hwk_eq : ∀ v : W1p0 volume Ω 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (wk : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set _), smoothTruncSeq f k (W1p.value (wk : W1p volume Ω 2) x) *
          W1p.value (v : W1p volume Ω 2) x) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      W1p.value (wk : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] v ∧
      ContDiffOn ℝ 2 v (Ω : Set _) ∧ ContinuousOn v (closure (Ω : Set _)) ∧
      (∀ x ∈ frontier (Ω : Set _), v x = 0) ∧ (∀ x ∈ (Ω : Set _), 0 ≤ v x) ∧
      ((∀ x ∈ (Ω : Set _), v x = 0) ∨ (∀ x ∈ (Ω : Set _), 0 < v x)) ∧
      IsClassicalStableSolution Ω (smoothTruncSeq f k) v := by
  have hfk_cd : ContDiff ℝ ∞ (smoothTruncSeq f k) := smoothTruncSeq_contDiff hf_lip.continuous k
  have hfk_lip : LocallyLipschitz (smoothTruncSeq f k) :=
    (hfk_cd.of_le (by simp)).locallyLipschitz
  have hfk_nn := smoothTruncSeq_nonneg hf_lip.continuous hf_nonneg k
  have hfk_bd := smoothTruncSeq_le_add_one hf_lip.continuous hf_nonneg k
  have hld_cont : Continuous (lowerDeriv (smoothTruncSeq f k)) := by
    rw [show lowerDeriv (smoothTruncSeq f k) = deriv (smoothTruncSeq f k) from funext fun t ↦
      lowerDeriv_eq_deriv (hfk_cd.differentiable (by simp) t)]
    exact hfk_cd.continuous_deriv (by simp)
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc (a := -Mk) (b := Mk)).exists_bound_of_continuousOn
    hld_cont.continuousOn
  have hld_int : IntegrableOn
      (fun x ↦ lowerDeriv (smoothTruncSeq f k) (W1p.value (wk : W1p volume Ω 2) x))
      (Ω : Set _) volume :=
    (MemLp.of_bound (aesm_comp_val hld_cont (wk : W1p volume Ω 2)) (max L₀ 0)
      (hwk_bdd.mono fun x hx ↦ (hL₀ _ (abs_le.mp hx)).trans (le_max_left _ _))).integrable
      one_le_two
  have hfk_int : IntegrableOn
      (fun x ↦ smoothTruncSeq f k (W1p.value (wk : W1p volume Ω 2) x)) (Ω : Set _) volume :=
    (memLp_comp_of_bounds hfk_cd.continuous hfk_nn hfk_bd 2
      (wk : W1p volume Ω 2)).integrable one_le_two
  have hweak_k : IsWeakStableSolution Ω (smoothTruncSeq f k) (wk : W1p volume Ω 2) := by
    refine ⟨hfk_int.locallyIntegrableOn, hld_int.locallyIntegrableOn, fun ψ ↦ ?_, fun ψ ↦ ?_⟩
    · rw [← energyFormH1_one_zero_zero_ofTestFunctionₗ]
      exact (hwk_eq ⟨W1p.ofTestFunctionₗ volume Ω 2 ψ,
        W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩).trans
        (integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (p := 2) ψ).mono fun x hx ↦ by
          change smoothTruncSeq f k (W1p.value (wk : W1p volume Ω 2) x) *
            W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ) x = _
          rw [hx]))
    · have hle_ld := hwk_le_u.mono fun x hle ↦ mul_le_mul_of_nonneg_right
        ((lowerDeriv_smoothTruncSeq_le hf_lip.continuous hf_mono hf_conv k _).trans
          (lowerDeriv_mono_of_convex hf_conv hle)) (sq_nonneg (ψ x))
      have hψ2_supp := ψ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
      have hψ2_sub := (tsupport_sq_subset _).trans ψ.tsupport_subset
      exact (integral_mono_ae
        (integrableOn_mul_of_locallyIntegrableOn hld_int.locallyIntegrableOn
          (ψ.continuous.pow 2) hψ2_supp hψ2_sub)
        (integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn_lowerDeriv
          (ψ.continuous.pow 2) hψ2_supp hψ2_sub) hle_ld).trans (hu.stability ψ)
  exact exists_classical_eq_ae_of_isWeakStableSolution_bounded hn hΩ hfk_lip hfk_nn
    (u := wk) hweak_k hwk_bdd

private lemma exists_subseq_ae_of_grad_bound [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {u : W1p0 volume Ω 2} (ukW : ℕ → W1p0 volume Ω 2)
    (hukW_grad_le : ∀ k, ‖W1p.gradient (ukW k : W1p volume Ω 2)‖ ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖)
    {P : Prop}
    (hP : ∀ (ubar : W1p0 volume Ω 2) (φ : ℕ → ℕ), StrictMono φ →
      (∀ ℓ : StrongDual ℝ (W1p0 volume Ω 2),
        Tendsto (fun j ↦ ℓ (ukW (φ j))) atTop (𝓝 (ℓ ubar))) →
      (∀ᵐ x ∂volume.restrict (Ω : Set _),
        Tendsto (fun j ↦ W1p.value (ukW (φ j) : W1p volume Ω 2) x) atTop
          (𝓝 (W1p.value (ubar : W1p volume Ω 2) x))) → P) : P := by
  obtain ⟨_, hukW_norm_le⟩ := exists_norm_bound_of_grad_bound hΩ ukW hukW_grad_le
  obtain ⟨ubar, φ₁, hφ₁, hweak_tend⟩ := tendsto_subseq_weak_w1p0 hukW_norm_le
  obtain ⟨ψ, hψ, hae_tend⟩ := extract_L2_ae_subseq hΩ hukW_norm_le hweak_tend
  exact hP ubar (fun j ↦ φ₁ (ψ j)) (hφ₁.comp hψ)
    (fun ℓ ↦ (hweak_tend ℓ).comp hψ.tendsto_atTop) hae_tend

private lemma exists_subseq_ae_tendsto_u [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_super : Tendsto (fun t ↦ f t / t) atTop atTop)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    (hbdd : ¬ ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (u : W1p volume Ω 2) x| ≤ M)
    (fk : ℕ → ℝ → ℝ) (hfk_cont : ∀ k, Continuous (fk k)) (hfk_nn : ∀ k t, 0 ≤ fk k t)
    (hfk_mono : ∀ k, Monotone (fk k)) (hfk_le_f : ∀ k t, fk k t ≤ f t)
    (hfk_tend : ∀ t, Tendsto (fun k ↦ fk k t) atTop (𝓝 (f t)))
    (ukW : ℕ → W1p0 volume Ω 2)
    (hukW_nn : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (ukW k : W1p volume Ω 2) x)
    (hukW_le_u : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (ukW k : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x)
    (hukW_grad_le : ∀ k, ‖W1p.gradient (ukW k : W1p volume Ω 2)‖ ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖)
    (hukW_eq : ∀ k (v : W1p0 volume Ω 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (ukW k : W1p volume Ω 2) (v : W1p volume Ω 2) =
        ∫ x in (Ω : Set _), fk k (W1p.value (ukW k : W1p volume Ω 2) x) *
          W1p.value (v : W1p volume Ω 2) x) :
    ∃ φ : ℕ → ℕ,
      ∀ᵐ x ∂volume.restrict (Ω : Set _),
        Tendsto (fun j ↦ W1p.value (ukW (φ j) : W1p volume Ω 2) x) atTop
          (𝓝 (W1p.value (u : W1p volume Ω 2) x)) := by
  refine exists_subseq_ae_of_grad_bound hΩ ukW hukW_grad_le
    fun ubar φ hφ_mono hweak_φ hae_tend ↦ ?_
  have hubar_nn : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (ubar : W1p volume Ω 2) x := by
    filter_upwards [hae_tend, ae_all_iff.2 hukW_nn] with x hx h0
    exact ge_of_tendsto hx (Eventually.of_forall fun j ↦ h0 (φ j))
  have hubar_le_u : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (ubar : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x := by
    filter_upwards [hae_tend, ae_all_iff.2 hukW_le_u] with x hx hle
    exact le_of_tendsto hx (Eventually.of_forall fun j ↦ hle (φ j))
  have hubar_weak := weak_eq_of_subseq_ae hf_lip hu fk hfk_cont hfk_nn hfk_mono hfk_le_f hfk_tend
    ukW hukW_le_u hukW_eq hφ_mono hweak_φ hae_tend
  have hubar_eq_u := ae_eq_of_le_weak_solution_of_unbounded hΩ hf_lip hf_nonneg hf_mono hf_conv
    hf_super hu hbdd hubar_nn hubar_le_u hubar_weak
  refine ⟨φ, ?_⟩
  filter_upwards [hae_tend, hubar_eq_u] with x hx heq
  rwa [← heq]

private theorem exists_smooth_stable_approx_aux (hn : 2 ≤ n)
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_super : Tendsto (fun t ↦ f t / t) atTop atTop)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2)) :
    ∃ (f_k : ℕ → ℝ → ℝ) (u_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, LocallyLipschitz (f_k k) ∧ (∀ t, 0 ≤ f_k k t) ∧ Monotone (f_k k)) ∧
      (∀ k, ContDiffOn ℝ 2 (u_k k) (Ω : Set _) ∧ ContinuousOn (u_k k) (closure (Ω : Set _)) ∧
        (∀ x ∈ frontier (Ω : Set _), u_k k x = 0) ∧ (∀ x ∈ (Ω : Set _), 0 ≤ u_k k x) ∧
        ((∀ x ∈ (Ω : Set _), u_k k x = 0) ∨ (∀ x ∈ (Ω : Set _), 0 < u_k k x)) ∧
        IsClassicalStableSolution Ω (f_k k) (u_k k)) ∧
      (∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set _),
        0 ≤ u_k k x ∧ u_k k x ≤ W1p.value (u : W1p volume Ω 2) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _),
        Tendsto (fun k ↦ u_k k x) atTop (𝓝 (W1p.value (u : W1p volume Ω 2) x))) ∧
      Tendsto (fun k ↦ ∫ x in (Ω : Set _), |u_k k x - W1p.value (u : W1p volume Ω 2) x|)
        atTop (𝓝 0) := by
  have : NeZero n := ⟨by omega⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  by_cases hbdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (u : W1p volume Ω 2) x| ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨v, huv, hv_c2, hv_cont, hv_fr, hv_nn, hv_dich, hv_stab⟩ :=
      exists_classical_eq_ae_of_isWeakStableSolution_bounded hn hΩ hf_lip hf_nonneg hu hM
    refine ⟨fun _ ↦ f, fun _ ↦ v, fun _ ↦ ⟨hf_lip, hf_nonneg, hf_mono⟩,
      fun _ ↦ ⟨hv_c2, hv_cont, hv_fr, hv_nn, hv_dich, hv_stab⟩, fun _ ↦ ?_, ?_, ?_⟩
    · filter_upwards [huv, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
      exact ⟨hv_nn x hxΩ, hx.ge⟩
    · filter_upwards [huv] with x hx; rw [hx]; exact tendsto_const_nhds
    · have h0 : ∀ k : ℕ, ∫ x in (Ω : Set _), |v x - W1p.value (u : W1p volume Ω 2) x| = 0 :=
        fun _ ↦ integral_eq_zero_of_ae (huv.mono fun x hx ↦ by simp [hx])
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦ (h0 k).symm
  let fk : ℕ → ℝ → ℝ := smoothTruncSeq f
  have hfk_cont : ∀ k, Continuous (fk k) := fun k ↦
    (smoothTruncSeq_contDiff hf_lip.continuous k).continuous
  have hfk_lip : ∀ k, LocallyLipschitz (fk k) := fun k ↦
    ((smoothTruncSeq_contDiff hf_lip.continuous k).of_le (by simp)).locallyLipschitz
  have hfk_nn : ∀ k t, 0 ≤ fk k t := fun k t ↦ smoothTruncSeq_nonneg hf_lip.continuous hf_nonneg k t
  have hfk_bd : ∀ k t, fk k t ≤ (k : ℝ) + 1 := fun k t ↦
    smoothTruncSeq_le_add_one hf_lip.continuous hf_nonneg k t
  have hfk_mono : ∀ k, Monotone (fk k) := fun k ↦
    smoothTruncSeq_monotone hf_lip.continuous hf_mono k
  have hfk_le_f : ∀ k t, fk k t ≤ f t := fun k t ↦ smoothTruncSeq_le hf_lip.continuous hf_mono k t
  have hfk_tend : ∀ t, Tendsto (fun k ↦ fk k t) atTop (𝓝 (f t)) := fun t ↦
    smoothTruncSeq_tendsto hf_lip.continuous hf_mono t
  choose ukW hukW_nn hukW_le_u hukW_bdd hukW_eq using fun k : ℕ ↦
    exists_weak_monotone_solution hΩ (hfk_cont k) (hfk_mono k) (hfk_nn k) (hfk_bd k) (hfk_le_f k) hu
  have hukW_grad_le : ∀ k, ‖W1p.gradient (ukW k : W1p volume Ω 2)‖ ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ := fun k ↦
    approx_grad_norm_le (hfk_cont k) (hfk_mono k) (hfk_nn k) (hfk_bd k) (hfk_le_f k) hu
      (hukW_nn k) (hukW_le_u k) (hukW_eq k)
  obtain ⟨φ, hae_tend_u⟩ := exists_subseq_ae_tendsto_u hΩ hf_lip hf_nonneg hf_mono hf_conv hf_super
    hu hbdd fk hfk_cont hfk_nn hfk_mono hfk_le_f hfk_tend ukW hukW_nn hukW_le_u hukW_grad_le hukW_eq
  have hclassic : ∀ j : ℕ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      W1p.value (ukW (φ j) : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] v ∧
      ContDiffOn ℝ 2 v (Ω : Set _) ∧ ContinuousOn v (closure (Ω : Set _)) ∧
      (∀ x ∈ frontier (Ω : Set _), v x = 0) ∧ (∀ x ∈ (Ω : Set _), 0 ≤ v x) ∧
      ((∀ x ∈ (Ω : Set _), v x = 0) ∨ (∀ x ∈ (Ω : Set _), 0 < v x)) ∧
      IsClassicalStableSolution Ω (fk (φ j)) v := fun j ↦ by
    obtain ⟨Mj, hMj⟩ := hukW_bdd (φ j)
    exact classical_stable_approx_of_weak hn hΩ hf_lip hf_mono hf_conv hf_nonneg hu (φ j)
      (hukW_le_u (φ j)) hMj (hukW_eq (φ j))
  choose uk huk_ae huk_c2 huk_cont huk_fr huk_nn huk_dich huk_stab using hclassic
  refine ⟨fun j ↦ fk (φ j), uk, fun j ↦ ⟨hfk_lip (φ j), hfk_nn (φ j), hfk_mono (φ j)⟩,
    fun j ↦ ⟨huk_c2 j, huk_cont j, huk_fr j, huk_nn j, huk_dich j, huk_stab j⟩, fun j ↦ ?_, ?_, ?_⟩
  · filter_upwards [huk_ae j, hukW_nn (φ j), hukW_le_u (φ j)] with x hae h0 hle
    rw [← hae]; exact ⟨h0, hle⟩
  · filter_upwards [hae_tend_u, ae_all_iff.2 huk_ae] with x hx hae
    exact hx.congr fun j ↦ hae j
  · rw [show (0 : ℝ) = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ |W1p.value (u : W1p volume Ω 2) x|)
      (fun j ↦ (((huk_c2 j).continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet).sub
        (Lp.memLp (W1p.value (u : W1p volume Ω 2))).aestronglyMeasurable).norm)
      (((Lp.memLp (W1p.value (u : W1p volume Ω 2))).integrable one_le_two).abs)
      (fun j ↦ ?_) ?_
    · filter_upwards [huk_ae j, hukW_nn (φ j), hukW_le_u (φ j)] with x hae h0 hle
      rw [← hae, Real.norm_eq_abs, abs_abs, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
        abs_of_nonneg (h0.trans hle)]; linarith
    · filter_upwards [hae_tend_u, ae_all_iff.2 huk_ae] with x hx hae
      have h1 : Tendsto (fun j ↦ uk j x) atTop (𝓝 (W1p.value (u : W1p volume Ω 2) x)) :=
        hx.congr fun j ↦ hae j
      simpa only [sub_self, abs_zero] using (h1.sub_const (W1p.value (u : W1p volume Ω 2) x)).abs

/-- **Smooth stable approximation theorem.**
Let `Ω ⊆ ℝⁿ` (`n ≥ 2`) be a bounded smooth convex domain, `f : ℝ → ℝ` locally Lipschitz,
nonnegative, nondecreasing, convex, and superlinear (`f(t) / t → +∞` as `t → +∞`), and
`u ∈ W^{1,2}_0(Ω)` a weak stable solution of `-Δ u = f(u)` in `Ω`. Then there exist smooth
nonnegative nondecreasing nonlinearities `f_k : ℝ → ℝ` and classical stable solutions
`u_k ∈ C²(Ω) ∩ C⁰(closure Ω)` vanishing on `frontier Ω` such that:
1. For every `k`, `0 ≤ u_k` on `Ω` with `(∀ x ∈ Ω, u_k x = 0) ∨ (∀ x ∈ Ω, 0 < u_k x)`, and
   `IsClassicalStableSolution ⟨Ω, hΩ.isOpen⟩ (f_k k) (u_k k)`.
2. For every `k`, `0 ≤ u_k k ≤ u` a.e. on `Ω`.
3. `u_k k x → u x` for a.e. `x ∈ Ω` and `∫ x in Ω, |u_k k x - u x| → 0`. -/
theorem exists_smooth_stable_approx_of_isWeakStableSolution (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω)
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    (hf_mono : Monotone f) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_super : Tendsto (fun t ↦ f t / t) atTop atTop)
    {u : W1p0 volume ⟨Ω, hΩ.isOpen⟩ 2}
    (hu : IsWeakStableSolution ⟨Ω, hΩ.isOpen⟩ f (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2)) :
    ∃ (f_k : ℕ → ℝ → ℝ) (u_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, LocallyLipschitz (f_k k) ∧ (∀ t, 0 ≤ f_k k t) ∧ Monotone (f_k k)) ∧
      (∀ k, ContDiffOn ℝ 2 (u_k k) Ω ∧ ContinuousOn (u_k k) (closure Ω) ∧
        (∀ x ∈ frontier Ω, u_k k x = 0) ∧ (∀ x ∈ Ω, 0 ≤ u_k k x) ∧
        ((∀ x ∈ Ω, u_k k x = 0) ∨ (∀ x ∈ Ω, 0 < u_k k x)) ∧
        IsClassicalStableSolution ⟨Ω, hΩ.isOpen⟩ (f_k k) (u_k k)) ∧
      (∀ k, ∀ᵐ x ∂volume.restrict Ω,
        0 ≤ u_k k x ∧ u_k k x ≤ W1p.value (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2) x) ∧
      (∀ᵐ x ∂volume.restrict Ω,
        Tendsto (fun k ↦ u_k k x) atTop (𝓝 (W1p.value (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2) x))) ∧
      Tendsto (fun k ↦ ∫ x in Ω, |u_k k x - W1p.value (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2) x|)
        atTop (𝓝 0) :=
  exists_smooth_stable_approx_aux (Ω := ⟨Ω, hΩ.isOpen⟩) hn hΩ hf_lip hf_nonneg hf_mono hf_conv
    hf_super hu

end SmoothApproximation

/-! ### 4. Non-Vacuity Witness -/

section Witnesses

private lemma witness_max_sq_props :
    let f : ℝ → ℝ := fun t ↦ (max t 0) ^ 2
    LocallyLipschitz f ∧ (∀ t, 0 ≤ f t) ∧ Monotone f ∧ ConvexOn ℝ Set.univ f ∧
      Tendsto (fun t ↦ f t / t) atTop atTop ∧ f 0 = 0 ∧ lowerDeriv f 0 = 0 := by
  intro f
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ sq_nonneg _
  have hf_mono : Monotone f := fun a b hab ↦
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right 0 hab) 2
  have hf_lip : LocallyLipschitz f := fun t ↦ by
    refine ⟨⟨2 * (|t| + 1), by positivity⟩, ball t 1, ball_mem_nhds t zero_lt_one,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have hbd : ∀ x ∈ ball t 1, |max x 0| ≤ |t| + 1 := fun x hx ↦ by
      have h1 := mem_ball.mp hx; rw [Real.dist_eq] at h1
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [(abs_lt.mp h1).2, le_abs_self t]) (by positivity)
    rw [show (max a 0) ^ 2 - (max b 0) ^ 2 = (max a 0 + max b 0) * (max a 0 - max b 0) by ring,
      abs_mul]
    have hsum : |max a 0 + max b 0| ≤ (⟨2 * (|t| + 1), by positivity⟩ : ℝ≥0) :=
      (abs_add_le _ _).trans (by linarith [hbd a ha, hbd b hb])
    exact mul_le_mul hsum (abs_max_sub_max_le_abs a b 0) (abs_nonneg _) (NNReal.coe_nonneg _)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [f, smul_eq_mul]
    have h1 : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
      max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    have hsq : 0 ≤ a * b * (max x 0 - max y 0) ^ 2 := by positivity
    have hid : a * (max x 0) ^ 2 + b * (max y 0) ^ 2 - (a * max x 0 + b * max y 0) ^ 2 =
        a * b * (max x 0 - max y 0) ^ 2 := by rw [show a = 1 - b by linarith]; ring
    exact (pow_le_pow_left₀ (le_max_right _ _) h1 2).trans (by linarith)
  have hf_super : Tendsto (fun t ↦ f t / t) atTop atTop := by
    refine tendsto_atTop.mpr fun C ↦ ?_
    filter_upwards [eventually_ge_atTop (max C 1)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right C 1).trans ht)
    dsimp only [f]
    rw [max_eq_left ht0.le, sq, mul_div_cancel_right₀ t ht0.ne']
    exact (le_max_left C 1).trans ht
  have hf0 : f 0 = 0 := by simp [f]
  have hld0 : lowerDeriv f 0 = 0 := by
    have hdiff : HasDerivAt f 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      have hh' : |h| < c := by simpa [Real.norm_eq_abs] using hh
      simp only [zero_add, hf0, sub_zero, smul_zero, Real.norm_eq_abs]
      rw [show f h = (max h 0) ^ 2 from rfl, abs_of_nonneg (sq_nonneg _)]
      calc (max h 0) ^ 2 ≤ |h| ^ 2 := by
            rw [← sq_abs (max h 0)]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by rw [abs_of_nonneg (le_max_right _ _)]
                  exact max_le (le_abs_self h) (abs_nonneg h)) 2
        _ = |h| * |h| := sq |h|
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh'.le (abs_nonneg h)
    rw [lowerDeriv_eq_deriv hdiff.differentiableAt, hdiff.deriv]
  exact ⟨hf_lip, hf_nn, hf_mono, hf_conv, hf_super, hf0, hld0⟩

private lemma witness_zero_isWeakStableSolution
    {Ωo : Opens (EuclideanSpace ℝ (Fin 2))} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hld0 : lowerDeriv f 0 = 0) :
    IsWeakStableSolution Ωo f ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) := by
  have h0_coe : ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) = 0 :=
    Submodule.coe_zero (p := (w1p0Submodule volume Ωo 2).toSubmodule)
  have hval0 : W1p.value ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) =ᵐ[volume.restrict
      (Ωo : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    rw [h0_coe, ← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ωo : Set (EuclideanSpace ℝ (Fin 2))))
  have hgrad0 : W1p.gradient ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) =ᵐ[volume.restrict
      (Ωo : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    rw [h0_coe, ← W1p.gradientL_apply, map_zero]
    exact Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
      (volume.restrict (Ωo : Set (EuclideanSpace ℝ (Fin 2))))
  refine ⟨(locallyIntegrableOn_const (0 : ℝ)).congr
      (hval0.symm.mono fun x hx ↦ by dsimp only; rw [← hx, Pi.zero_apply, hf0]),
    (locallyIntegrableOn_const (0 : ℝ)).congr
      (hval0.symm.mono fun x hx ↦ by dsimp only; rw [← hx, Pi.zero_apply, hld0]),
    fun φ ↦ ?_, fun φ ↦ ?_⟩
  · have hl : ∫ x in (Ωo : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪W1p.gradient ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) x,
          ∇ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ =
        ∫ _ in (Ωo : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) :=
      integral_congr_ae (hgrad0.mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, inner_zero_left])
    have hr : ∫ x in (Ωo : Set (EuclideanSpace ℝ (Fin 2))),
        f (W1p.value ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) x) * φ x =
        ∫ _ in (Ωo : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) :=
      integral_congr_ae (hval0.mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, hf0, zero_mul])
    exact hl.trans hr.symm
  · have hl : ∫ x in (Ωo : Set (EuclideanSpace ℝ (Fin 2))),
        lowerDeriv f (W1p.value ((0 : W1p0 volume Ωo 2) : W1p volume Ωo 2) x) * (φ x) ^ 2 =
        ∫ _ in (Ωo : Set (EuclideanSpace ℝ (Fin 2))), (0 : ℝ) :=
      integral_congr_ae (hval0.mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.zero_apply, hld0, zero_mul])
    change ∫ x in (Ωo : Set (EuclideanSpace ℝ (Fin 2))), _ ≤
      ∫ x in (Ωo : Set (EuclideanSpace ℝ (Fin 2))), _
    rw [hl, integral_zero]
    exact setIntegral_nonneg Ωo.isOpen.measurableSet fun _ _ ↦ sq_nonneg _

/-- Non-vacuity witness on the unit ball `ball 0 1 ⊂ ℝ²` with superlinear convex nonlinearity
`f(t) = max t 0 ^ 2` and zero weak stable solution `u = 0`, confirming all hypotheses of
`exists_smooth_stable_approx_of_isWeakStableSolution` are simultaneously satisfiable. -/
theorem exists_smooth_stable_approx_witness_ball_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let hΩ : IsSmoothConvexDomain Ω := isSmoothConvexDomain_ball 0 zero_lt_one
    let f : ℝ → ℝ := fun t ↦ (max t 0) ^ 2
    LocallyLipschitz f ∧ (∀ t, 0 ≤ f t) ∧ Monotone f ∧ ConvexOn ℝ Set.univ f ∧
      Tendsto (fun t ↦ f t / t) atTop atTop ∧
      IsWeakStableSolution ⟨Ω, hΩ.isOpen⟩ f ((0 : W1p0 volume ⟨Ω, hΩ.isOpen⟩ 2) :
        W1p volume ⟨Ω, hΩ.isOpen⟩ 2) := by
  obtain ⟨hf_lip, hf_nn, hf_mono, hf_conv, hf_super, hf0, hld0⟩ := witness_max_sq_props
  exact ⟨hf_lip, hf_nn, hf_mono, hf_conv, hf_super,
    witness_zero_isWeakStableSolution
      (Ωo := ⟨ball 0 1, (isSmoothConvexDomain_ball 0 zero_lt_one).isOpen⟩) hf0 hld0⟩

end Witnesses

end TauCeti.PDE
