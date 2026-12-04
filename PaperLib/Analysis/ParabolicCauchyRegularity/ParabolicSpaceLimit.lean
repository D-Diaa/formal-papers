/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.ParabolicSpaceDensity
public import PaperLib.Analysis.ParabolicCauchyRegularity.WeakParabolicUniqueness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Completeness of `X_d`-continuous curves and weak parabolic limits

This module establishes uniform Cauchy completeness for $X_d$-continuous curves on compact time
intervals $[t_0, t_1]$ and passage to the limit in the weak divergence-form parabolic identity on
open time intervals $(a, b)$.

## Main declarations

- `TauCeti.PDE.exists_parabolicInitialSpace_limit`: uniform Cauchy completeness for
  $X_d$-continuous curves on $[t_0, t_1]$, preserving membership, $X_d$-continuity, uniform
  convergence, and almost-everywhere nonnegativity.
- `TauCeti.PDE.norm_toEuclideanLin_le_of_entry_le`: Euclidean operator-norm bound for a $d \times d$
  real matrix in terms of a uniform entrywise bound.
- `TauCeti.PDE.isWeakParabolicDivSolutionOnIoo_of_tendsto`: passage to the limit in the weak
  divergence-form parabolic equation on $(a, b)$ under uniform $X_d$ convergence of solutions and
  uniform entrywise convergence of bounded diffusion matrices.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal NNReal Topology InnerProductSpace

private lemma ae_restrict_top_of_ae' {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    {μ : Measure α} {p : α → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ x ∂(μ.restrict ((⊤ : Opens α) : Set α)), p x := by
  rwa [Opens.coe_top, Measure.restrict_univ]

private lemma lpNorm_two_eq_sqrt_integral_sq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : MemLp f 2 volume) :
    lpNorm f 2 volume = Real.sqrt (∫ v, (f v) ^ 2) := by
  rw [← lpNorm_two_sq_eq_integral_sq hf, Real.sqrt_sq lpNorm_nonneg]

/-! ### 3. Uniform Cauchy completeness for `X_d`-continuous curves -/

private lemma norm_w1p_sub_le_parabolicNorm {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {wf wg : W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2}
    (hf : MemParabolicInitialSpace f) (hg : MemParabolicInitialSpace g)
    (hwf_v : (W1p.value wf : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] f)
    (hwf_g : (W1p.gradient wf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      wholeSpaceWeakGradient f)
    (hwg_v : (W1p.value wg : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g)
    (hwg_g : (W1p.gradient wg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      wholeSpaceWeakGradient g) :
    ‖wf - wg‖ ≤ parabolicInitialSpaceNorm (f - g) := by
  have hval : ‖W1p.value (wf - wg)‖ = lpNorm (f - g) 2 volume := by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, Lp.norm_def, lpNorm]
    congr 1
    have h1 : eLpNorm (⇑(W1p.value wf - W1p.value wg)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
        eLpNorm (f - g) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.value wf) (W1p.value wg),
        ae_restrict_top_of_ae' hwf_v, ae_restrict_top_of_ae' hwg_v] with x hsub h1 h2
      rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]
    rw [h1, Opens.coe_top, Measure.restrict_univ]
  have hgrad : ‖W1p.gradient (wf - wg)‖ = lpNorm (wholeSpaceWeakGradient (f - g)) 2 volume := by
    rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
      Lp.norm_def, lpNorm]
    congr 1
    have h1 : eLpNorm (⇑(W1p.gradient wf - W1p.gradient wg)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
        eLpNorm (wholeSpaceWeakGradient (f - g)) 2
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient wf) (W1p.gradient wg),
        ae_restrict_top_of_ae' hwf_g, ae_restrict_top_of_ae' hwg_g,
        ae_restrict_top_of_ae' (wholeSpaceWeakGradient_sub_ae hf.2 hg.2)] with x hsub h1 h2 hdiff
      rw [hsub, hdiff, Pi.sub_apply, Pi.sub_apply, h1, h2]
    rw [h1, Opens.coe_top, Measure.restrict_univ]
  have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (wf - wg)
  have hle1 : ‖wf - wg‖ ≤ ‖W1p.value (wf - wg)‖ + ‖W1p.gradient (wf - wg)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (by nlinarith [hsq, norm_nonneg (W1p.value (wf - wg)), norm_nonneg (W1p.gradient (wf - wg))])
  rw [hval, hgrad] at hle1
  rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply]
  have h0 : 0 ≤ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (f - g) v) 1 volume :=
    ENNReal.toReal_nonneg
  linarith

/-- Uniform Cauchy completeness of `X_d`-continuous curves on `[t₀, t₁]`, preserving membership,
`X_d`-continuity, uniform convergence, and almost-everywhere nonnegativity. -/
theorem exists_parabolicInitialSpace_limit {d : ℕ} {t₀ t₁ : ℝ}
    {u : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_mem : ∀ n, ∀ t ∈ Icc t₀ t₁, MemParabolicInitialSpace (u n t))
    (hu_cont : ∀ n, ∀ t₀' ∈ Icc t₀ t₁,
      Tendsto (fun t ↦ parabolicInitialSpaceNorm (u n t - u n t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0))
    (hu_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
      parabolicInitialSpaceNorm (u m t - u n t) < ε) :
    ∃ U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Icc t₀ t₁, MemParabolicInitialSpace (U t)) ∧
      (∀ t₀' ∈ Icc t₀ t₁,
        Tendsto (fun t ↦ parabolicInitialSpaceNorm (U t - U t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0)) ∧
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
        parabolicInitialSpaceNorm (u n t - U t) ≤ ε) ∧
      ((∀ n, ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ u n t v) →
        ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ U t v) := by
  -- Pointwise limit at each `t ∈ [t₀, t₁]`.
  have hpt : ∀ t ∈ Icc t₀ t₁, ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      MemParabolicInitialSpace f ∧
      Tendsto (fun n ↦ parabolicInitialSpaceNorm (u n t - f)) atTop (𝓝 0) ∧
      ((∀ n, ∀ᵐ v ∂volume, 0 ≤ u n t v) → ∀ᵐ v ∂volume, 0 ≤ f v) := fun t ht ↦ by
    choose w hw_v hw_g using fun n ↦ (hu_mem n t ht).2.exists_w1p
    let z : ℕ → Lp ℝ 1 volume := fun n ↦
      (memLp_one_iff_integrable.mpr (hu_mem n t ht).1.1).toLp
        (fun v ↦ japaneseBracket v ^ (1 : ℝ) * u n t v)
    have hz_ae : ∀ n, (z n : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun v ↦ japaneseBracket v ^ (1 : ℝ) * u n t v := fun n ↦
      MemLp.coeFn_toLp _
    have hw_cauchy : CauchySeq w := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu_cauchy ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [dist_eq_norm]
        exact (norm_w1p_sub_le_parabolicNorm (hu_mem m t ht) (hu_mem n t ht)
          (hw_v m) (hw_g m) (hw_v n) (hw_g n)).trans_lt (hN m hm n hn t ht)⟩
    have hz_cauchy : CauchySeq z := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu_cauchy ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm, Lp.norm_def]
      have heq : eLpNorm (⇑(z m - z n)) 1 volume =
          eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (u m t - u n t) v) 1 volume := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (z m) (z n), hz_ae m, hz_ae n] with v hsub h1 h2
        rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]
        ring
      rw [heq]
      have hle : (eLpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (u m t - u n t) v) 1 volume).toReal
          ≤ parabolicInitialSpaceNorm (u m t - u n t) := by
        rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply, lpNorm]
        have h1 : 0 ≤ lpNorm (u m t - u n t) 2 volume := ENNReal.toReal_nonneg
        have h2 : 0 ≤ lpNorm (wholeSpaceWeakGradient (u m t - u n t)) 2 volume :=
          ENNReal.toReal_nonneg
        linarith
      exact hle.trans_lt (hN m hm n hn t ht)
    obtain ⟨W, hW_tend⟩ := cauchySeq_tendsto_of_complete hw_cauchy
    obtain ⟨Z, hZ_tend⟩ := cauchySeq_tendsto_of_complete hz_cauchy
    set f : EuclideanSpace ℝ (Fin d) → ℝ := ⇑(W1p.value W)
    have hf_H1 : MemWholeSpaceSobolevH1 f := memWholeSpaceSobolevH1_w1p_value W
    have hf_grad : wholeSpaceWeakGradient f =ᵐ[volume]
        (W1p.gradient W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
      wholeSpaceWeakGradient_ae_eq_of_hasWeakFDerivOn (W1p.hasWeakFDerivOn W)
    have hval_tend : Tendsto (fun n ↦ lpNorm (u n t - f) 2 volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖W1p.value (w n) - W1p.value W‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (by
          simpa only [Function.comp_def, W1p.valueL_apply] using
            (W1p.valueL.continuous.tendsto W).comp hW_tend)
      refine h1.congr fun n ↦ ?_
      rw [Lp.norm_def, lpNorm]
      congr 1
      have heq : eLpNorm (⇑(W1p.value (w n) - W1p.value W)) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
          eLpNorm (u n t - f) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.value (w n)) (W1p.value W),
          ae_restrict_top_of_ae' (hw_v n)] with v hsub hv
        rw [hsub, Pi.sub_apply, Pi.sub_apply, hv]
      rw [heq, Opens.coe_top, Measure.restrict_univ]
    have hgrad_tend : Tendsto (fun n ↦ lpNorm (wholeSpaceWeakGradient (u n t - f)) 2 volume)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖W1p.gradient (w n) - W1p.gradient W‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (by
          simpa only [Function.comp_def, W1p.gradientL_apply] using
            (W1p.gradientL.continuous.tendsto W).comp hW_tend)
      refine h1.congr fun n ↦ ?_
      rw [Lp.norm_def, lpNorm]
      congr 1
      have heq : eLpNorm (⇑(W1p.gradient (w n) - W1p.gradient W)) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) =
          eLpNorm (wholeSpaceWeakGradient (u n t - f)) 2
            ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
              ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (W1p.gradient (w n)) (W1p.gradient W),
          ae_restrict_top_of_ae' (hw_g n), ae_restrict_top_of_ae' hf_grad,
          ae_restrict_top_of_ae' (wholeSpaceWeakGradient_sub_ae (hu_mem n t ht).2 hf_H1)]
          with v hsub h1 h2 hdiff
        rw [hsub, hdiff, Pi.sub_apply, Pi.sub_apply, h1, h2]
      rw [heq, Opens.coe_top, Measure.restrict_univ]
    -- Identify `Z =ᵐ japaneseBracket * f` via a.e.-convergent subsequences.
    have hval_tim : TendstoInMeasure volume (fun n ↦ u n t) atTop f := by
      refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
      have hfin : ∀ n, eLpNorm (u n t - f) 2 volume < ⊤ := fun n ↦
        ((hu_mem n t ht).1.2.sub hf_H1.memLp_two).eLpNorm_lt_top
      exact (ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
        by_cases htop : ε = ⊤
        · subst htop; exact Eventually.of_forall fun n ↦ (hfin n).le
        · filter_upwards [hval_tend.eventually (gt_mem_nhds (ENNReal.toReal_pos hε.ne' htop))]
            with n hn
          exact ((ENNReal.toReal_lt_toReal (hfin n).ne htop).mp hn).le)
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := hval_tim.exists_seq_tendsto_ae
    have hz_tim : TendstoInMeasure volume
        (fun k ↦ (fun v ↦ japaneseBracket v ^ (1 : ℝ) * u (φ k) t v)) atTop (Z : _ → ℝ) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
      have hz_norm : Tendsto (fun k ↦ ‖z (φ k) - Z‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hZ_tend).comp hφ_mono.tendsto_atTop
      have heq_e : ∀ k, eLpNorm ((fun v ↦ japaneseBracket v ^ (1 : ℝ) * u (φ k) t v) - ⇑Z) 1 volume
          = eLpNorm (⇑(z (φ k) - Z)) 1 volume := fun k ↦ by
        refine eLpNorm_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (z (φ k)) Z, hz_ae (φ k)] with v hsub h1
        rw [hsub, Pi.sub_apply, Pi.sub_apply, h1]
      simp_rw [heq_e]
      have hfin : ∀ k, eLpNorm (⇑(z (φ k) - Z)) 1 volume < ⊤ := fun k ↦
        (Lp.memLp (z (φ k) - Z)).eLpNorm_lt_top
      exact ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ by
        by_cases htop : ε = ⊤
        · subst htop; exact Eventually.of_forall fun k ↦ (hfin k).le
        · filter_upwards [hz_norm.eventually (gt_mem_nhds (ENNReal.toReal_pos hε.ne' htop))]
            with k hk
          rw [Lp.norm_def] at hk
          exact ((ENNReal.toReal_lt_toReal (hfin k).ne htop).mp hk).le
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hz_tim.exists_seq_tendsto_ae
    have hZ_eq : (Z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
        fun v ↦ japaneseBracket v ^ (1 : ℝ) * f v := by
      filter_upwards [hφ_ae, hψ_ae] with v hv1 hv2
      have h1 : Tendsto (fun j ↦ japaneseBracket v ^ (1 : ℝ) * u (φ (ψ j)) t v) atTop
          (𝓝 (japaneseBracket v ^ (1 : ℝ) * f v)) :=
        (hv1.comp hψ_mono.tendsto_atTop).const_mul (japaneseBracket v ^ (1 : ℝ))
      exact tendsto_nhds_unique hv2 h1
    have hf_L1 : MemWeightedL1 1 f :=
      (memLp_one_iff_integrable.mp (Lp.memLp Z)).congr hZ_eq
    have hf_mem : MemParabolicInitialSpace f := ⟨⟨hf_L1, hf_H1.memLp_two⟩, hf_H1⟩
    have hL1_tend : Tendsto (fun n ↦ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (u n t - f) v)
        1 volume) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ‖z n - Z‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hZ_tend
      refine h1.congr fun n ↦ ?_
      rw [Lp.norm_def, lpNorm]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (z n) Z, hz_ae n, hZ_eq] with v hsub h1 h2
      rw [hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]
      ring
    have hX_tend : Tendsto (fun n ↦ parabolicInitialSpaceNorm (u n t - f)) atTop (𝓝 0) := by
      have hsum := (hL1_tend.add hval_tend).add hgrad_tend
      simpa [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply] using hsum
    have hf_nn : (∀ n, ∀ᵐ v ∂volume, 0 ≤ u n t v) → ∀ᵐ v ∂volume, 0 ≤ f v := fun hnn ↦ by
      have hall : ∀ᵐ v ∂volume, ∀ k, 0 ≤ u (φ k) t v := ae_all_iff.mpr fun k ↦ hnn (φ k)
      filter_upwards [hall, hφ_ae] with v hv1 hv2
      exact ge_of_tendsto' hv2 hv1
    exact ⟨f, hf_mem, hX_tend, hf_nn⟩
  classical
  let U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    if ht : t ∈ Icc t₀ t₁ then (hpt t ht).choose else 0
  have hU_mem : ∀ t ∈ Icc t₀ t₁, MemParabolicInitialSpace (U t) := fun t ht ↦ by
    simp only [U, ht, ↓reduceDIte]
    exact (hpt t ht).choose_spec.1
  have hU_pt_tend : ∀ t ∈ Icc t₀ t₁,
      Tendsto (fun n ↦ parabolicInitialSpaceNorm (u n t - U t)) atTop (𝓝 0) := fun t ht ↦ by
    simp only [U, ht, ↓reduceDIte]
    exact (hpt t ht).choose_spec.2.1
  have hU_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc t₀ t₁,
      parabolicInitialSpaceNorm (u n t - U t) ≤ ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu_cauchy ε hε
    refine ⟨N, fun n hn t ht ↦ ?_⟩
    have hle_ev : ∀ᶠ m in atTop, parabolicInitialSpaceNorm (u n t - U t) ≤
        ε + parabolicInitialSpaceNorm (u m t - U t) := by
      filter_upwards [eventually_ge_atTop N] with m hm
      have hsplit : u n t - U t = (u n t - u m t) + (u m t - U t) := by ext v; simp
      rw [hsplit]
      have h1 := parabolicInitialSpaceNorm_add_le
        ((hu_mem n t ht).sub (hu_mem m t ht)) ((hu_mem m t ht).sub (hU_mem t ht))
      have h2 := (hN n hn m hm t ht).le
      linarith
    have hrhs : Tendsto (fun m ↦ ε + parabolicInitialSpaceNorm (u m t - U t)) atTop (𝓝 ε) := by
      simpa using tendsto_const_nhds.add (hU_pt_tend t ht)
    exact ge_of_tendsto hrhs hle_ev
  have hU_cont : ∀ t₀' ∈ Icc t₀ t₁,
      Tendsto (fun t ↦ parabolicInitialSpaceNorm (U t - U t₀')) (𝓝[Icc t₀ t₁] t₀') (𝓝 0) := by
    intro t₀' ht₀'
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hU_unif (ε / 3) (by linarith)
    have hcontN := Metric.tendsto_nhds.mp (hu_cont N t₀' ht₀') (ε / 3) (by linarith)
    filter_upwards [hcontN, self_mem_nhdsWithin] with t ht_dist ht_mem
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)]
    have hsplit : U t - U t₀' = (U t - u N t) + ((u N t - u N t₀') + (u N t₀' - U t₀')) := by
      ext v; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [hsplit]
    have h1 := parabolicInitialSpaceNorm_add_le
      ((hU_mem t ht_mem).sub (hu_mem N t ht_mem))
      (((hu_mem N t ht_mem).sub (hu_mem N t₀' ht₀')).add
        ((hu_mem N t₀' ht₀').sub (hU_mem t₀' ht₀')))
    have h2 := parabolicInitialSpaceNorm_add_le
      ((hu_mem N t ht_mem).sub (hu_mem N t₀' ht₀')) ((hu_mem N t₀' ht₀').sub (hU_mem t₀' ht₀'))
    have hneg : parabolicInitialSpaceNorm (U t - u N t) =
        parabolicInitialSpaceNorm (u N t - U t) := by
      have : U t - u N t = -(u N t - U t) := by ext v; simp
      rw [this, parabolicInitialSpaceNorm_neg ((hu_mem N t ht_mem).2.sub (hU_mem t ht_mem).2)]
    have h3 : parabolicInitialSpaceNorm (u N t - u N t₀') < ε / 3 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (parabolicInitialSpaceNorm_nonneg _)] at ht_dist
      exact ht_dist
    linarith [hN N le_rfl t ht_mem, hN N le_rfl t₀' ht₀']
  have hU_nn : (∀ n, ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ u n t v) →
      ∀ t ∈ Icc t₀ t₁, ∀ᵐ v ∂volume, 0 ≤ U t v := fun hnn t ht ↦ by
    simp only [U, ht, ↓reduceDIte]
    exact (hpt t ht).choose_spec.2.2 (fun n ↦ hnn n t ht)
  exact ⟨U, hU_mem, hU_cont, hU_unif, hU_nn⟩

/-! ### 4. Passage to the limit in the weak divergence-form parabolic equation -/

private lemma integrable_inner_of_memLp_two {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun v ↦ inner ℝ (f v) (g v)) volume :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ by
      simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f v) (g v))

private lemma integral_inner_test_le_lpNorm {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ v, f v * g v| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  calc |∫ v, f v * g v|
      ≤ ∫ v, |f v * g v| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun v ↦ f v * g v)
    _ = ∫ v, |f v| * |g v| := by simp_rw [abs_mul]
    _ ≤ (∫ v, |f v| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ v, |g v| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using hf.norm)
          (by simpa [Real.norm_eq_abs] using hg.norm)
    _ = lpNorm f 2 volume * lpNorm g 2 volume := by
        simp_rw [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
          ← lpNorm_two_eq_sqrt_integral_sq hf, ← lpNorm_two_eq_sqrt_integral_sq hg]

private lemma integral_inner_vec_le_lpNorm {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ v, inner ℝ (f v) (g v)| ≤ lpNorm f 2 volume * lpNorm g 2 volume := by
  calc |∫ v, inner ℝ (f v) (g v)|
      ≤ ∫ v, |inner ℝ (f v) (g v)| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun v ↦ inner ℝ (f v) (g v))
    _ ≤ ∫ v, ‖f v‖ * ‖g v‖ :=
        integral_mono (integrable_inner_of_memLp_two hf hg).norm
          (hf.norm.integrable_mul hg.norm) fun v ↦ abs_real_inner_le_norm (f v) (g v)
    _ ≤ (∫ v, ‖f v‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * (∫ v, ‖g v‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (by simpa using hf.norm) (by simpa using hg.norm)
    _ = lpNorm f 2 volume * lpNorm g 2 volume := by
        simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow,
          ← lpNorm_two_sq_eq_integral_norm_sq hf, ← lpNorm_two_sq_eq_integral_norm_sq hg,
          Real.sqrt_sq lpNorm_nonneg]

/-- Bounds the Euclidean norm of `M.toEuclideanLin ξ` by `d * c * ‖ξ‖` when every entry of the
`d × d` real matrix `M` has absolute value at most `c ≥ 0`. -/
theorem norm_toEuclideanLin_le_of_entry_le {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 ≤ c) (hM : ∀ i j, |M i j| ≤ c)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin ξ‖ ≤ (d : ℝ) * c * ‖ξ‖ := by
  have hsq : ‖M.toEuclideanLin ξ‖ ^ 2 ≤ ((d : ℝ) * c * ‖ξ‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin d, ‖(M.toEuclideanLin ξ) i‖ ^ 2 ≤ (d : ℝ) * c ^ 2 * ‖ξ‖ ^ 2 := by
      intro i
      rw [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun j : Fin d ↦ M i j) (g := fun j : Fin d ↦ ξ j)
      have h1 : ∑ j : Fin d, (M i j) ^ 2 ≤ (d : ℝ) * c ^ 2 := by
        calc ∑ j : Fin d, (M i j) ^ 2
            ≤ ∑ _j : Fin d, c ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM i j) 2
          _ = (d : ℝ) * c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ j : Fin d, (ξ j) ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [h2] at hcs
      simpa [Matrix.mulVec, dotProduct] using
        hcs.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ξ‖))
    calc ∑ i : Fin d, ‖(M.toEuclideanLin ξ) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((d : ℝ) * c ^ 2 * ‖ξ‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = ((d : ℝ) * c * ‖ξ‖) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hc)
    (norm_nonneg _))).mp hsq

private structure TestFuncBounds {d : ℕ} (a b : ℝ) (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) where
  K_t : Set ℝ
  K_v : Set (EuclideanSpace ℝ (Fin d))
  hKt_comp : IsCompact K_t
  hKv_comp : IsCompact K_v
  hKt_sub : K_t ⊆ Ioo a b
  B_t : ℝ
  B_g : ℝ
  hBt_nn : 0 ≤ B_t
  hBg_nn : 0 ≤ B_g
  C_v : ℝ
  hCv_nn : 0 ≤ C_v
  hψt_zero_Kt : ∀ t, t ∉ K_t → ∀ v, deriv (fun s ↦ ψ (s, v)) t = 0
  hψg_zero_Kt : ∀ t, t ∉ K_t → ∀ v, gradient (fun w ↦ ψ (t, w)) v = 0
  hψt_memLp : ∀ t, MemLp (fun v ↦ deriv (fun s ↦ ψ (s, v)) t) 2 volume
  hψg_memLp : ∀ t, MemLp (fun v ↦ gradient (fun w ↦ ψ (t, w)) v) 2 volume
  hψt_lp_le : ∀ t, lpNorm (fun v ↦ deriv (fun s ↦ ψ (s, v)) t) 2 volume ≤ B_t * C_v
  hψg_lp_le : ∀ t, lpNorm (fun v ↦ gradient (fun w ↦ ψ (t, w)) v) 2 volume ≤ B_g * C_v
  hψt_lp_cont : ∀ t₀, Tendsto (fun t ↦ lpNorm ((fun v ↦ deriv (fun s ↦ ψ (s, v)) t) -
    (fun v ↦ deriv (fun s ↦ ψ (s, v)) t₀)) 2 volume) (𝓝 t₀) (𝓝 0)
  hψg_lp_cont : ∀ t₀, Tendsto (fun t ↦ lpNorm ((fun v ↦ gradient (fun w ↦ ψ (t, w)) v) -
    (fun v ↦ gradient (fun w ↦ ψ (t₀, w)) v)) 2 volume) (𝓝 t₀) (𝓝 0)

private lemma exists_testFuncBounds {d : ℕ} {a b : ℝ} {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ Ioo a b ×ˢ univ) :
    Nonempty (TestFuncBounds a b ψ) := by
  let K_t : Set ℝ := Prod.fst '' tsupport ψ
  let K_v : Set (EuclideanSpace ℝ (Fin d)) := Prod.snd '' tsupport ψ
  have hKt_comp : IsCompact K_t := hψ_cs.image continuous_fst
  have hKv_comp : IsCompact K_v := hψ_cs.image continuous_snd
  have hKt_sub : K_t ⊆ Ioo a b := by
    rintro _ ⟨p, hp, rfl⟩; exact (hψ_ts hp).1
  let ψ_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t v ↦ deriv (fun s ↦ ψ (s, v)) t
  let ψ_g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t v ↦ gradient (fun w ↦ ψ (t, w)) v
  have hψt_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_t p.1 p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_t p.1 p.2) =
        fun p ↦ fderiv ℝ ψ p (1, 0) := by
      ext ⟨t, v⟩
      have h1 : HasDerivAt (fun s ↦ (s, v)) (1, (0 : EuclideanSpace ℝ (Fin d))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
      have h2 := ((hψ_cd.differentiable (by simp)) (t, v)).hasFDerivAt.comp_hasDerivAt t h1
      exact h2.deriv
    rw [heq]
    exact (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψg_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_g p.1 p.2) := by
    have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_g p.1 p.2) =
        fun p ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          ((fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
      funext ⟨t, v⟩
      dsimp only [ψ_g]
      apply ext_inner_right ℝ
      intro w
      have h1 : HasFDerivAt (fun x ↦ (t, x))
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) v :=
        (hasFDerivAt_const t v).prodMk (hasFDerivAt_id v)
      have h2 : HasFDerivAt (fun w ↦ ψ (t, w))
          ((fderiv ℝ ψ (t, v)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) v :=
        ((hψ_cd.differentiable (by simp)) (t, v)).hasFDerivAt.comp v h1
      rw [gradient_inner_eq_fderiv h2.differentiableAt, h2.fderiv,
        InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
    rw [heq]
    have hcomp : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (fderiv ℝ ψ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) := by
      have h := (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))).continuous).comp
            (hψ_cd.continuous_fderiv (by simp))
      simpa only [Function.comp_def, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply] using h
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp hcomp
  have hψt_zero : ∀ t v, (t, v) ∉ tsupport ψ → ψ_t t v = 0 := fun t v htv ↦ by
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hnhds : (fun s ↦ ψ (s, v)) =ᶠ[𝓝 t] 0 := by
      have hpre : (fun s ↦ (s, v)) ⁻¹' (tsupport ψ)ᶜ ∈ 𝓝 t :=
        (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds htv)
      filter_upwards [hpre] with s hs
      exact image_eq_zero_of_notMem_tsupport hs
    simpa [ψ_t, deriv_const] using hnhds.deriv_eq
  have hψg_zero : ∀ t v, (t, v) ∉ tsupport ψ → ψ_g t v = 0 := fun t v htv ↦ by
    have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hnhds : (fun w ↦ ψ (t, w)) =ᶠ[𝓝 v] 0 := by
      have hpre : (fun w ↦ (t, w)) ⁻¹' (tsupport ψ)ᶜ ∈ 𝓝 v :=
        (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds htv)
      filter_upwards [hpre] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hfd : fderiv ℝ (fun w ↦ ψ (t, w)) v = 0 := by
      simpa [fderiv_const] using hnhds.fderiv_eq
    dsimp only [ψ_g]
    rw [gradient, hfd, map_zero]
  have hψt_zero_Kt : ∀ t, t ∉ K_t → ∀ v, ψ_t t v = 0 := fun t ht v ↦
    hψt_zero t v fun h ↦ ht ⟨(t, v), h, rfl⟩
  have hψg_zero_Kt : ∀ t, t ∉ K_t → ∀ v, ψ_g t v = 0 := fun t ht v ↦
    hψg_zero t v fun h ↦ ht ⟨(t, v), h, rfl⟩
  have hψt_zero_Kv : ∀ t v, v ∉ K_v → ψ_t t v = 0 := fun t v hv ↦
    hψt_zero t v fun h ↦ hv ⟨(t, v), h, rfl⟩
  have hψg_zero_Kv : ∀ t v, v ∉ K_v → ψ_g t v = 0 := fun t v hv ↦
    hψg_zero t v fun h ↦ hv ⟨(t, v), h, rfl⟩
  obtain ⟨M_t, hMt⟩ := hψ_cs.exists_bound_of_continuousOn hψt_cont.continuousOn
  obtain ⟨M_g, hMg⟩ := hψ_cs.exists_bound_of_continuousOn hψg_cont.continuousOn
  set B_t : ℝ := max M_t 0
  set B_g : ℝ := max M_g 0
  have hBt_nn : 0 ≤ B_t := le_max_right _ _
  have hBg_nn : 0 ≤ B_g := le_max_right _ _
  have hψt_bd : ∀ t v, |ψ_t t v| ≤ B_t := fun t v ↦ by
    by_cases htv : (t, v) ∈ tsupport ψ
    · exact (by simpa [Real.norm_eq_abs] using hMt (t, v) htv : |ψ_t t v| ≤ M_t).trans
        (le_max_left _ _)
    · rw [hψt_zero t v htv, abs_zero]; exact hBt_nn
  have hψg_bd : ∀ t v, ‖ψ_g t v‖ ≤ B_g := fun t v ↦ by
    by_cases htv : (t, v) ∈ tsupport ψ
    · exact (hMg (t, v) htv).trans (le_max_left _ _)
    · rw [hψg_zero t v htv, norm_zero]; exact hBg_nn
  have hKv_fin : volume K_v < ⊤ := hKv_comp.measure_lt_top
  set C_v : ℝ := Real.sqrt (volume K_v).toReal
  have hCv_nn : 0 ≤ C_v := Real.sqrt_nonneg _
  have hψt_memLp : ∀ t, MemLp (ψ_t t) 2 volume := fun t ↦
    (hψt_cont.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hKv_comp fun v hv ↦ hψt_zero_Kv t v hv)
  have hψg_memLp : ∀ t, MemLp (ψ_g t) 2 volume := fun t ↦
    (hψg_cont.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
      (HasCompactSupport.intro hKv_comp fun v hv ↦ hψg_zero_Kv t v hv)
  have hψt_lp_le : ∀ t, lpNorm (ψ_t t) 2 volume ≤ B_t * C_v := fun t ↦ by
    rw [lpNorm_two_eq_sqrt_integral_sq (hψt_memLp t)]
    have hle : ∫ v, (ψ_t t v) ^ 2 ≤ B_t ^ 2 * (volume K_v).toReal := by
      have hind : (fun v ↦ (ψ_t t v) ^ 2) = K_v.indicator (fun v ↦ (ψ_t t v) ^ 2) := by
        ext v; by_cases hv : v ∈ K_v <;> simp [hv, hψt_zero_Kv t v]
      rw [hind, integral_indicator hKv_comp.measurableSet]
      have h1 : ∫ v in K_v, (ψ_t t v) ^ 2 ≤ ∫ _ in K_v, B_t ^ 2 :=
        setIntegral_mono_on
          ((memLp_two_iff_integrable_sq_norm (hψt_memLp t).aestronglyMeasurable).mp
            (hψt_memLp t) |>.congr (Eventually.of_forall fun v ↦ by simp [Real.norm_eq_abs, sq_abs])
            |>.integrableOn)
          (integrableOn_const hKv_fin.ne) hKv_comp.measurableSet fun v _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψt_bd t v) 2
      simpa [smul_eq_mul, mul_comm, Measure.real] using h1
    calc Real.sqrt (∫ v, (ψ_t t v) ^ 2)
        ≤ Real.sqrt (B_t ^ 2 * (volume K_v).toReal) := Real.sqrt_le_sqrt hle
      _ = B_t * C_v := by
          rw [Real.sqrt_mul (sq_nonneg B_t), Real.sqrt_sq hBt_nn]
  have hψg_lp_le : ∀ t, lpNorm (ψ_g t) 2 volume ≤ B_g * C_v := fun t ↦ by
    have hsq := lpNorm_two_sq_eq_integral_norm_sq (hψg_memLp t)
    have hle : ∫ v, ‖ψ_g t v‖ ^ 2 ≤ B_g ^ 2 * (volume K_v).toReal := by
      have hind : (fun v ↦ ‖ψ_g t v‖ ^ 2) = K_v.indicator (fun v ↦ ‖ψ_g t v‖ ^ 2) := by
        ext v; by_cases hv : v ∈ K_v <;> simp [hv, hψg_zero_Kv t v]
      rw [hind, integral_indicator hKv_comp.measurableSet]
      have h1 : ∫ v in K_v, ‖ψ_g t v‖ ^ 2 ≤ ∫ _ in K_v, B_g ^ 2 :=
        setIntegral_mono_on
          ((memLp_two_iff_integrable_sq_norm (hψg_memLp t).aestronglyMeasurable).mp
            (hψg_memLp t) |>.integrableOn)
          (integrableOn_const hKv_fin.ne) hKv_comp.measurableSet fun v _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hψg_bd t v) 2
      simpa [smul_eq_mul, mul_comm, Measure.real] using h1
    rw [← Real.sqrt_sq (lpNorm_nonneg (f := ψ_g t)), hsq]
    calc Real.sqrt (∫ v, ‖ψ_g t v‖ ^ 2)
        ≤ Real.sqrt (B_g ^ 2 * (volume K_v).toReal) := Real.sqrt_le_sqrt hle
      _ = B_g * C_v := by
          rw [Real.sqrt_mul (sq_nonneg B_g), Real.sqrt_sq hBg_nn]
  have hψt_lp_cont : ∀ t₀, Tendsto (fun t ↦ lpNorm (ψ_t t - ψ_t t₀) 2 volume) (𝓝 t₀) (𝓝 0) := by
    intro t₀
    have hsq_tend : Tendsto (fun t ↦ ∫ v, (ψ_t t v - ψ_t t₀ v) ^ 2) (𝓝 t₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v ↦ K_v.indicator (fun _ ↦ (2 * B_t) ^ 2) v) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun t ↦
          ((hψt_memLp t).aestronglyMeasurable.sub (hψt_memLp t₀).aestronglyMeasurable).pow 2
      · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases hv : v ∈ K_v
          · rw [indicator_of_mem hv, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sub _ _).trans (by linarith [hψt_bd t v, hψt_bd t₀ v])) 2
          · simp [hv, hψt_zero_Kv t v hv, hψt_zero_Kv t₀ v hv]
      · exact (integrableOn_const hKv_fin.ne).integrable_indicator hKv_comp.measurableSet
      · refine Eventually.of_forall fun v ↦ ?_
        have hc : Continuous (fun t ↦ (ψ_t t v - ψ_t t₀ v) ^ 2) :=
          ((hψt_cont.comp (continuous_id.prodMk continuous_const)).sub continuous_const).pow 2
        simpa using hc.tendsto t₀
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    refine (by simpa [Function.comp_def] using h :
      Tendsto (fun t ↦ Real.sqrt (∫ v, (ψ_t t v - ψ_t t₀ v) ^ 2)) (𝓝 t₀) (𝓝 0)).congr fun t ↦ ?_
    exact (lpNorm_two_eq_sqrt_integral_sq ((hψt_memLp t).sub (hψt_memLp t₀))).symm
  have hψg_lp_cont : ∀ t₀, Tendsto (fun t ↦ lpNorm (ψ_g t - ψ_g t₀) 2 volume) (𝓝 t₀) (𝓝 0) := by
    intro t₀
    have hsq_tend : Tendsto (fun t ↦ ∫ v, ‖ψ_g t v - ψ_g t₀ v‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun v ↦ K_v.indicator (fun _ ↦ (2 * B_g) ^ 2) v) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun t ↦
          ((hψg_memLp t).aestronglyMeasurable.sub (hψg_memLp t₀).aestronglyMeasurable).norm.pow 2
      · exact Eventually.of_forall fun t ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          by_cases hv : v ∈ K_v
          · rw [indicator_of_mem hv]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (by linarith [hψg_bd t v, hψg_bd t₀ v])) 2
          · simp [hv, hψg_zero_Kv t v hv, hψg_zero_Kv t₀ v hv]
      · exact (integrableOn_const hKv_fin.ne).integrable_indicator hKv_comp.measurableSet
      · refine Eventually.of_forall fun v ↦ ?_
        have hc : Continuous (fun t ↦ ‖ψ_g t v - ψ_g t₀ v‖ ^ 2) :=
          (((hψg_cont.comp (continuous_id.prodMk continuous_const)).sub
            continuous_const).norm).pow 2
        simpa using hc.tendsto t₀
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    refine (by simpa [Function.comp_def] using h :
      Tendsto (fun t ↦ Real.sqrt (∫ v, ‖ψ_g t v - ψ_g t₀ v‖ ^ 2)) (𝓝 t₀) (𝓝 0)).congr fun t ↦ ?_
    simp_rw [← Pi.sub_apply]
    rw [← lpNorm_two_sq_eq_integral_norm_sq ((hψg_memLp t).sub (hψg_memLp t₀)),
      Real.sqrt_sq lpNorm_nonneg]
  exact ⟨⟨K_t, K_v, hKt_comp, hKv_comp, hKt_sub, B_t, B_g, hBt_nn, hBg_nn, C_v, hCv_nn,
    hψt_zero_Kt, hψg_zero_Kt, hψt_memLp, hψg_memLp, hψt_lp_le, hψg_lp_le,
    hψt_lp_cont, hψg_lp_cont⟩⟩

private lemma memLp_toEuclideanLin_comp {d : ℕ} {M_A : ℝ}
    {B_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hBc : ∀ i j, Continuous (fun v ↦ B_mat v i j))
    (hBb : ∀ v ξ, ‖(B_mat v).toEuclideanLin ξ‖ ≤ M_A * ‖ξ‖)
    (hG : MemLp G 2 volume) :
    MemLp (fun v ↦ (B_mat v).toEuclideanLin (G v)) 2 volume := by
  refine MemLp.mono' (hG.norm.const_mul M_A) ?_ (Eventually.of_forall fun v ↦ hBb v (G v))
  rw [aestronglyMeasurable_iff_aemeasurable]
  have h1 : ∀ i : Fin d, AEMeasurable (fun v ↦ ∑ j : Fin d, B_mat v i j * G v j) volume :=
    fun i ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      (hBc i j).measurable.aemeasurable.mul
        ((EuclideanSpace.proj j).continuous.measurable.comp_aemeasurable hG.aemeasurable)
  have hpi : AEMeasurable (fun v (i : Fin d) ↦ ∑ j : Fin d, B_mat v i j * G v j) volume :=
    aemeasurable_pi_iff.mpr h1
  have heq : (fun v ↦ (B_mat v).toEuclideanLin (G v)) =
      (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun v (i : Fin d) ↦ ∑ j : Fin d, B_mat v i j * G v j := by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp_aemeasurable hpi

/-- Passage to the limit in the weak divergence-form parabolic equation on `(a, b)` under uniform
`X_d` convergence of solutions and uniform entrywise convergence of bounded diffusion matrices. -/
theorem isWeakParabolicDivSolutionOnIoo_of_tendsto {d : ℕ} {a b : ℝ}
    {A_n : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u_n : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {M_A : ℝ} (hMA_nn : 0 ≤ M_A)
    (hMA_n : ∀ n, ∀ t ∈ Ioo a b, ∀ v ξ, ‖(A_n n t v).toEuclideanLin ξ‖ ≤ M_A * ‖ξ‖)
    (hMA : ∀ t ∈ Ioo a b, ∀ v ξ, ‖(A t v).toEuclideanLin ξ‖ ≤ M_A * ‖ξ‖)
    (hA_n_cont : ∀ n, ∀ t ∈ Ioo a b, ∀ i j, Continuous (fun v ↦ A_n n t v i j))
    (hA_cont : ∀ t ∈ Ioo a b, ∀ i j, Continuous (fun v ↦ A t v i j))
    (hA_tcont : ∀ t₀ ∈ Ioo a b, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀,
      ∀ i j v, |A t v i j - A t₀ v i j| ≤ ε)
    (hA_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Ioo a b, ∀ i j v,
      |A_n n t v i j - A t v i j| ≤ ε)
    (hu_mem : ∀ n, ∀ t ∈ Ioo a b, MemParabolicInitialSpace (u_n n t))
    (hU_mem : ∀ t ∈ Ioo a b, MemParabolicInitialSpace (U t))
    (hU_cont : ∀ t₀ ∈ Ioo a b,
      Tendsto (fun t ↦ parabolicInitialSpaceNorm (U t - U t₀)) (𝓝[Ioo a b] t₀) (𝓝 0))
    (hu_conv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Ioo a b,
      parabolicInitialSpaceNorm (u_n n t - U t) ≤ ε)
    (hu_weak : ∀ n, IsWeakParabolicDivSolutionOnIoo a b (A_n n) (u_n n)) :
    IsWeakParabolicDivSolutionOnIoo a b A U := by
  rw [isWeakParabolicDivSolutionOnIoo_iff]
  refine ⟨fun t ht ↦ (hU_mem t ht).2, fun ψ hψ_cd hψ_cs hψ_ts ↦ ?_⟩
  obtain ⟨⟨K_t, K_v, hKt_comp, hKv_comp, hKt_sub, B_t, B_g, hBt_nn, hBg_nn, C_v, hCv_nn,
    hψt_zero_Kt, hψg_zero_Kt, hψt_memLp, hψg_memLp, hψt_lp_le, hψg_lp_le,
    hψt_lp_cont, hψg_lp_cont⟩⟩ := exists_testFuncBounds hψ_cd hψ_cs hψ_ts
  let ψ_t : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t v ↦ deriv (fun s ↦ ψ (s, v)) t
  let ψ_g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t v ↦ gradient (fun w ↦ ψ (t, w)) v
  have hmemLp_mul_A : ∀ {B_mat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
      {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      (∀ i j, Continuous (fun v ↦ B_mat v i j)) →
      (∀ v ξ, ‖(B_mat v).toEuclideanLin ξ‖ ≤ M_A * ‖ξ‖) →
      MemLp G 2 volume → MemLp (fun v ↦ (B_mat v).toEuclideanLin (G v)) 2 volume :=
    fun hBc hBb hG ↦ memLp_toEuclideanLin_comp hBc hBb hG
  -- Define the two time-integrands for `U` and `u_n`.
  let F₁ : ℝ → ℝ := fun t ↦ ∫ v, U t v * ψ_t t v
  let F₂ : ℝ → ℝ := fun t ↦ ∫ v, inner ℝ (ψ_g t v)
    ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))
  let F₁_n : ℕ → ℝ → ℝ := fun n t ↦ ∫ v, u_n n t v * ψ_t t v
  let F₂_n : ℕ → ℝ → ℝ := fun n t ↦ ∫ v, inner ℝ (ψ_g t v)
    ((A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (u_n n t) v))
  -- Continuity of `F₁` and `F₂` on `Ioo a b` (hence integrability via compact support `K_t`).
  have hF₁_cont : ContinuousOn F₁ (Ioo a b) := fun t₀ ht₀ ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hU_l2_tend : Tendsto (fun t ↦ lpNorm (U t - U t₀) 2 volume) (𝓝[Ioo a b] t₀) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ lpNorm_nonneg)
        (Eventually.of_forall fun t ↦ by
          rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply]
          have h1 : 0 ≤ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (U t - U t₀) v) 1 volume :=
            lpNorm_nonneg
          have h2 : 0 ≤ lpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume := lpNorm_nonneg
          linarith)
        (hU_cont t₀ ht₀)
    have hprod : Tendsto (fun t ↦ lpNorm (U t - U t₀) 2 volume * (B_t * C_v) +
        lpNorm (U t₀) 2 volume * lpNorm (ψ_t t - ψ_t t₀) 2 volume) (𝓝[Ioo a b] t₀) (𝓝 0) := by
      have h1 := hU_l2_tend.mul_const (B_t * C_v)
      have h2 := ((hψt_lp_cont t₀).mono_left (nhdsWithin_le_nhds (s := Ioo a b))).const_mul
        (lpNorm (U t₀) 2 volume)
      simpa [zero_mul, mul_zero, add_zero] using h1.add h2
    filter_upwards [hprod.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t hlt ht
    rw [Real.dist_eq]
    have hsplit : F₁ t - F₁ t₀ =
        (∫ v, (U t v - U t₀ v) * ψ_t t v) + (∫ v, U t₀ v * (ψ_t t v - ψ_t t₀ v)) := by
      have hi1 : Integrable (fun v ↦ U t v * ψ_t t v) volume :=
        (hU_mem t ht).1.2.integrable_mul (hψt_memLp t)
      have hi2 : Integrable (fun v ↦ U t₀ v * ψ_t t v) volume :=
        (hU_mem t₀ ht₀).1.2.integrable_mul (hψt_memLp t)
      have hi3 : Integrable (fun v ↦ U t₀ v * ψ_t t₀ v) volume :=
        (hU_mem t₀ ht₀).1.2.integrable_mul (hψt_memLp t₀)
      have htel : F₁ t - F₁ t₀ =
          (F₁ t - ∫ v, U t₀ v * ψ_t t v) + ((∫ v, U t₀ v * ψ_t t v) - F₁ t₀) := by ring
      rw [htel]
      dsimp only [F₁]
      rw [← integral_sub hi1 hi2, ← integral_sub hi2 hi3]
      have ha : (fun v ↦ U t v * ψ_t t v - U t₀ v * ψ_t t v) =
          fun v ↦ (U t v - U t₀ v) * ψ_t t v := by ext v; ring
      have hb : (fun v ↦ U t₀ v * ψ_t t v - U t₀ v * ψ_t t₀ v) =
          fun v ↦ U t₀ v * (ψ_t t v - ψ_t t₀ v) := by ext v; ring
      rw [ha, hb]
    rw [hsplit]
    have h1 := integral_inner_test_le_lpNorm ((hU_mem t ht).1.2.sub (hU_mem t₀ ht₀).1.2)
      (hψt_memLp t)
    have h2 := integral_inner_test_le_lpNorm (hU_mem t₀ ht₀).1.2 ((hψt_memLp t).sub (hψt_memLp t₀))
    have h3 : lpNorm (U t - U t₀) 2 volume * lpNorm (ψ_t t) 2 volume ≤
        lpNorm (U t - U t₀) 2 volume * (B_t * C_v) :=
      mul_le_mul_of_nonneg_left (hψt_lp_le t) lpNorm_nonneg
    exact ((abs_add_le _ _).trans (add_le_add (h1.trans h3) h2)).trans_lt hlt
  have hF₂_cont : ContinuousOn F₂ (Ioo a b) := fun t₀ ht₀ ↦ by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    have hU_gr_tend : Tendsto (fun t ↦ lpNorm (wholeSpaceWeakGradient (U t) -
        wholeSpaceWeakGradient (U t₀)) 2 volume) (𝓝[Ioo a b] t₀) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ lpNorm_nonneg)
        (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hgr : lpNorm (wholeSpaceWeakGradient (U t) - wholeSpaceWeakGradient (U t₀)) 2 volume
              = lpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume := by
            rw [lpNorm, lpNorm, eLpNorm_congr_ae
              (wholeSpaceWeakGradient_sub_ae (hU_mem t ht).2 (hU_mem t₀ ht₀).2).symm]
          rw [hgr, parabolicInitialSpaceNorm_apply]
          linarith [weightedSpaceLNorm_nonneg 1 (U t - U t₀)])
        (hU_cont t₀ ht₀)
    set g₀ := wholeSpaceWeakGradient (U t₀)
    set Cg₀ := lpNorm g₀ 2 volume
    have hC1_nn : 0 ≤ B_g * C_v * M_A := mul_nonneg (mul_nonneg hBg_nn hCv_nn) hMA_nn
    have hC2_nn : 0 ≤ B_g * C_v * (d : ℝ) * Cg₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg hBg_nn hCv_nn) (Nat.cast_nonneg d)) lpNorm_nonneg
    have hC3_nn : 0 ≤ M_A * Cg₀ := mul_nonneg hMA_nn lpNorm_nonneg
    have hδ_pos : 0 < ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1)) := by positivity
    have hA_ev := (hA_tcont t₀ ht₀ _ hδ_pos).filter_mono (nhdsWithin_le_nhds (s := Ioo a b))
    have h1_ev : ∀ᶠ t in 𝓝[Ioo a b] t₀,
        B_g * C_v * M_A * lpNorm (wholeSpaceWeakGradient (U t) - g₀) 2 volume < ε / 3 :=
      (by simpa [mul_zero] using hU_gr_tend.const_mul (B_g * C_v * M_A) :
        Tendsto (fun t ↦ B_g * C_v * M_A * lpNorm (wholeSpaceWeakGradient (U t) - g₀) 2 volume)
          (𝓝[Ioo a b] t₀) (𝓝 0)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
    have h3_ev : ∀ᶠ t in 𝓝[Ioo a b] t₀,
        M_A * Cg₀ * lpNorm (ψ_g t - ψ_g t₀) 2 volume < ε / 3 :=
      (by simpa [mul_zero] using
        ((hψg_lp_cont t₀).mono_left (nhdsWithin_le_nhds (s := Ioo a b))).const_mul (M_A * Cg₀) :
        Tendsto (fun t ↦ M_A * Cg₀ * lpNorm (ψ_g t - ψ_g t₀) 2 volume)
          (𝓝[Ioo a b] t₀) (𝓝 0)).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
    filter_upwards [self_mem_nhdsWithin, hA_ev, h1_ev, h3_ev] with t ht hAt h1lt h3lt
    rw [Real.dist_eq]
    have hAg_t := hmemLp_mul_A (hA_cont t ht) (hMA t ht)
      (hU_mem t ht).2.memLp_wholeSpaceWeakGradient
    have hAg_t0 := hmemLp_mul_A (hA_cont t ht) (hMA t ht)
      (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient
    have hA0g_t0 := hmemLp_mul_A (hA_cont t₀ ht₀) (hMA t₀ ht₀)
      (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient
    have hi1 := integrable_inner_of_memLp_two (hψg_memLp t) hAg_t
    have hi2 := integrable_inner_of_memLp_two (hψg_memLp t) hAg_t0
    have hi3 := integrable_inner_of_memLp_two (hψg_memLp t) hA0g_t0
    have hi4 := integrable_inner_of_memLp_two (hψg_memLp t₀) hA0g_t0
    have hsplit : F₂ t - F₂ t₀ =
        (∫ v, inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v - g₀ v))) +
        (∫ v, inner ℝ (ψ_g t v) ((A t v - A t₀ v).toEuclideanLin (g₀ v))) +
        (∫ v, inner ℝ (ψ_g t v - ψ_g t₀ v) ((A t₀ v).toEuclideanLin (g₀ v))) := by
      have htel : F₂ t - F₂ t₀ =
          (F₂ t - ∫ v, inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (g₀ v))) +
          ((∫ v, inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (g₀ v))) -
            (∫ v, inner ℝ (ψ_g t v) ((A t₀ v).toEuclideanLin (g₀ v)))) +
          ((∫ v, inner ℝ (ψ_g t v) ((A t₀ v).toEuclideanLin (g₀ v))) - F₂ t₀) := by ring
      rw [htel]
      dsimp only [F₂]
      rw [← integral_sub hi1 hi2, ← integral_sub hi2 hi3, ← integral_sub hi3 hi4]
      have ha : (fun v ↦ inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))
          - inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (g₀ v))) =
          fun v ↦ inner ℝ (ψ_g t v)
            ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v - g₀ v)) := by
        ext v; rw [← inner_sub_right, ← map_sub]
      have hb : (fun v ↦ inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (g₀ v))
          - inner ℝ (ψ_g t v) ((A t₀ v).toEuclideanLin (g₀ v))) =
          fun v ↦ inner ℝ (ψ_g t v) ((A t v - A t₀ v).toEuclideanLin (g₀ v)) := by
        ext v; rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
      have hc : (fun v ↦ inner ℝ (ψ_g t v) ((A t₀ v).toEuclideanLin (g₀ v))
          - inner ℝ (ψ_g t₀ v) ((A t₀ v).toEuclideanLin (g₀ v))) =
          fun v ↦ inner ℝ (ψ_g t v - ψ_g t₀ v) ((A t₀ v).toEuclideanLin (g₀ v)) := by
        ext v; rw [← inner_sub_left]
      rw [ha, hb, hc]
    rw [hsplit]
    have ht1 : |∫ v, inner ℝ (ψ_g t v)
        ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v - g₀ v))| ≤
        B_g * C_v * M_A * lpNorm (wholeSpaceWeakGradient (U t) - g₀) 2 volume := by
      have hm := hmemLp_mul_A (hA_cont t ht) (hMA t ht)
        ((hU_mem t ht).2.memLp_wholeSpaceWeakGradient.sub
          (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient)
      have hcs := integral_inner_vec_le_lpNorm (hψg_memLp t) hm
      have hlp : lpNorm (fun v ↦ (A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v - g₀ v))
          2 volume ≤ M_A * lpNorm (wholeSpaceWeakGradient (U t) - g₀) 2 volume := by
        have hsq1 := lpNorm_two_sq_eq_integral_norm_sq hm
        have hsq2 := lpNorm_two_sq_eq_integral_norm_sq
          ((hU_mem t ht).2.memLp_wholeSpaceWeakGradient.sub
            (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient)
        refine (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hMA_nn lpNorm_nonneg)).mp ?_
        simp_rw [← Pi.sub_apply]
        rw [hsq1, mul_pow, hsq2, ← integral_const_mul]
        refine integral_mono
          ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
          (((memLp_two_iff_integrable_sq_norm
            ((hU_mem t ht).2.memLp_wholeSpaceWeakGradient.sub
              (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient).aestronglyMeasurable).mp
              ((hU_mem t ht).2.memLp_wholeSpaceWeakGradient.sub
                (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient)).const_mul (M_A ^ 2))
          fun v ↦ by
            have := pow_le_pow_left₀ (norm_nonneg _)
              (hMA t ht v ((wholeSpaceWeakGradient (U t) - g₀) v)) 2
            rwa [mul_pow] at this
      calc |∫ v, inner ℝ (ψ_g t v)
              ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v - g₀ v))|
          ≤ lpNorm (ψ_g t) 2 volume *
            lpNorm (fun v ↦ (A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v - g₀ v)) 2 volume
            := hcs
        _ ≤ (B_g * C_v) * (M_A * lpNorm (wholeSpaceWeakGradient (U t) - g₀) 2 volume) :=
            mul_le_mul (hψg_lp_le t) hlp lpNorm_nonneg (mul_nonneg hBg_nn hCv_nn)
        _ = B_g * C_v * M_A * lpNorm (wholeSpaceWeakGradient (U t) - g₀) 2 volume := by ring
    have ht2 : |∫ v, inner ℝ (ψ_g t v) ((A t v - A t₀ v).toEuclideanLin (g₀ v))| ≤
        B_g * C_v * (d : ℝ) * (ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1))) * Cg₀ := by
      have hm : MemLp (fun v ↦ (A t v - A t₀ v).toEuclideanLin (g₀ v)) 2 volume := by
        have heq : (fun v ↦ (A t v - A t₀ v).toEuclideanLin (g₀ v)) =
            (fun v ↦ (A t v).toEuclideanLin (g₀ v)) - (fun v ↦ (A t₀ v).toEuclideanLin (g₀ v)) := by
          ext v; simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply]
        rw [heq]; exact hAg_t0.sub hA0g_t0
      have hcs := integral_inner_vec_le_lpNorm (hψg_memLp t) hm
      have hlp : lpNorm (fun v ↦ (A t v - A t₀ v).toEuclideanLin (g₀ v)) 2 volume ≤
          (d : ℝ) * (ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1))) * Cg₀ := by
        have hsq1 := lpNorm_two_sq_eq_integral_norm_sq hm
        have hsq2 := lpNorm_two_sq_eq_integral_norm_sq
          (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient
        refine (sq_le_sq₀ lpNorm_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hδ_pos.le) lpNorm_nonneg)).mp ?_
        rw [hsq1, mul_pow, hsq2, ← integral_const_mul]
        refine integral_mono
          ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
          (((memLp_two_iff_integrable_sq_norm
            (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable).mp
            (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient).const_mul _)
          fun v ↦ by
            have := pow_le_pow_left₀ (norm_nonneg _)
              (norm_toEuclideanLin_le_of_entry_le hδ_pos.le (fun i j ↦ hAt i j v) (g₀ v)) 2
            rwa [mul_pow] at this
      calc |∫ v, inner ℝ (ψ_g t v) ((A t v - A t₀ v).toEuclideanLin (g₀ v))|
          ≤ lpNorm (ψ_g t) 2 volume *
            lpNorm (fun v ↦ (A t v - A t₀ v).toEuclideanLin (g₀ v)) 2 volume := hcs
        _ ≤ (B_g * C_v) * ((d : ℝ) * (ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1))) * Cg₀) :=
            mul_le_mul (hψg_lp_le t) hlp lpNorm_nonneg (mul_nonneg hBg_nn hCv_nn)
        _ = B_g * C_v * (d : ℝ) * (ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1))) * Cg₀ := by ring
    have ht2_lt : B_g * C_v * (d : ℝ) * (ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1))) * Cg₀ <
        ε / 3 := by
      have hden : 0 < B_g * C_v * (d : ℝ) * Cg₀ + 1 := by positivity
      have heq : B_g * C_v * (d : ℝ) * (ε / (3 * (B_g * C_v * (d : ℝ) * Cg₀ + 1))) * Cg₀ =
          (ε / 3) * ((B_g * C_v * (d : ℝ) * Cg₀) / (B_g * C_v * (d : ℝ) * Cg₀ + 1)) := by
        field_simp
      rw [heq]
      have hfrac : (B_g * C_v * (d : ℝ) * Cg₀) / (B_g * C_v * (d : ℝ) * Cg₀ + 1) < 1 :=
        (div_lt_one hden).mpr (by linarith)
      nlinarith
    have ht3 : |∫ v, inner ℝ (ψ_g t v - ψ_g t₀ v) ((A t₀ v).toEuclideanLin (g₀ v))| ≤
        M_A * Cg₀ * lpNorm (ψ_g t - ψ_g t₀) 2 volume := by
      have hcs := integral_inner_vec_le_lpNorm ((hψg_memLp t).sub (hψg_memLp t₀)) hA0g_t0
      have hlp : lpNorm (fun v ↦ (A t₀ v).toEuclideanLin (g₀ v)) 2 volume ≤ M_A * Cg₀ := by
        have hsq1 := lpNorm_two_sq_eq_integral_norm_sq hA0g_t0
        have hsq2 := lpNorm_two_sq_eq_integral_norm_sq
          (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient
        refine (sq_le_sq₀ lpNorm_nonneg hC3_nn).mp ?_
        rw [hsq1, mul_pow, hsq2, ← integral_const_mul]
        refine integral_mono
          ((memLp_two_iff_integrable_sq_norm hA0g_t0.aestronglyMeasurable).mp hA0g_t0)
          (((memLp_two_iff_integrable_sq_norm
            (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable).mp
            (hU_mem t₀ ht₀).2.memLp_wholeSpaceWeakGradient).const_mul _)
          fun v ↦ by
            have := pow_le_pow_left₀ (norm_nonneg _) (hMA t₀ ht₀ v (g₀ v)) 2
            rwa [mul_pow] at this
      calc |∫ v, inner ℝ (ψ_g t v - ψ_g t₀ v) ((A t₀ v).toEuclideanLin (g₀ v))|
          ≤ lpNorm (ψ_g t - ψ_g t₀) 2 volume *
            lpNorm (fun v ↦ (A t₀ v).toEuclideanLin (g₀ v)) 2 volume := hcs
        _ ≤ lpNorm (ψ_g t - ψ_g t₀) 2 volume * (M_A * Cg₀) :=
            mul_le_mul_of_nonneg_left hlp lpNorm_nonneg
        _ = M_A * Cg₀ * lpNorm (ψ_g t - ψ_g t₀) 2 volume := by ring
    calc |((_ : ℝ) + _) + _|
        ≤ |(_ : ℝ) + _| + |_| := abs_add_le _ _
      _ ≤ (|(_ : ℝ)| + |_|) + |_| := add_le_add (abs_add_le _ _) le_rfl
      _ < ε := by linarith
  have hF₁_zero : ∀ t, t ∉ K_t → F₁ t = 0 := fun t ht ↦ by
    simp [F₁, ψ_t, hψt_zero_Kt t ht]
  have hF₂_zero : ∀ t, t ∉ K_t → F₂ t = 0 := fun t ht ↦ by
    dsimp only [F₂, ψ_g]; simp_rw [hψg_zero_Kt t ht]; simp
  have hF₁_int : IntegrableOn F₁ (Ioo a b) volume := by
    have h1 : IntegrableOn F₁ K_t volume :=
      (hF₁_cont.mono hKt_sub).integrableOn_compact hKt_comp
    have h2 : IntegrableOn F₁ (Ioo a b \ K_t) volume :=
      (integrableOn_zero (μ := volume) (s := Ioo a b \ K_t)).congr_fun
        (fun t ht ↦ (hF₁_zero t ht.2).symm) (measurableSet_Ioo.diff hKt_comp.measurableSet)
    have hunion : K_t ∪ (Ioo a b \ K_t) = Ioo a b := union_sdiff_cancel hKt_sub
    rw [← hunion, integrableOn_union]
    exact ⟨h1, h2⟩
  have hF₂_int : IntegrableOn F₂ (Ioo a b) volume := by
    have h1 : IntegrableOn F₂ K_t volume :=
      (hF₂_cont.mono hKt_sub).integrableOn_compact hKt_comp
    have h2 : IntegrableOn F₂ (Ioo a b \ K_t) volume :=
      (integrableOn_zero (μ := volume) (s := Ioo a b \ K_t)).congr_fun
        (fun t ht ↦ (hF₂_zero t ht.2).symm) (measurableSet_Ioo.diff hKt_comp.measurableSet)
    have hunion : K_t ∪ (Ioo a b \ K_t) = Ioo a b := union_sdiff_cancel hKt_sub
    rw [← hunion, integrableOn_union]
    exact ⟨h1, h2⟩
  refine ⟨hF₁_int, hF₂_int, ?_⟩
  -- Uniform bound on `lpNorm (wholeSpaceWeakGradient (U t)) 2` for `t ∈ K_t`.
  have hU_gr_cont : ContinuousOn (fun t ↦ lpNorm (wholeSpaceWeakGradient (U t)) 2 volume) K_t := by
    intro t₀ ht₀
    have h1 : Tendsto (fun t ↦ lpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume)
        (𝓝[K_t] t₀) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ lpNorm_nonneg)
        (Eventually.of_forall fun t ↦ by
          rw [parabolicInitialSpaceNorm_apply]; linarith [weightedSpaceLNorm_nonneg 1 (U t - U t₀)])
        ((hU_cont t₀ (hKt_sub ht₀)).mono_left (nhdsWithin_mono t₀ hKt_sub))
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h1.eventually (Iio_mem_nhds hε), self_mem_nhdsWithin] with t hlt ht
    rw [Real.dist_eq, abs_lt]
    have htri1 : lpNorm (wholeSpaceWeakGradient (U t)) 2 volume ≤
        lpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume +
        lpNorm (wholeSpaceWeakGradient (U t₀)) 2 volume := by
      have hm1 :=
        ((hU_mem t (hKt_sub ht)).2.sub (hU_mem t₀ (hKt_sub ht₀)).2).memLp_wholeSpaceWeakGradient
      have hm2 := (hU_mem t₀ (hKt_sub ht₀)).2.memLp_wholeSpaceWeakGradient
      have hae : wholeSpaceWeakGradient (U t) =ᵐ[volume]
          wholeSpaceWeakGradient (U t - U t₀) + wholeSpaceWeakGradient (U t₀) :=
        (wholeSpaceWeakGradient_sub_ae (hU_mem t (hKt_sub ht)).2 (hU_mem t₀ (hKt_sub ht₀)).2).mono
          fun v hv ↦ by simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢; rw [hv]; abel
      have he : eLpNorm (wholeSpaceWeakGradient (U t)) 2 volume ≤
          eLpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (U t₀)) 2 volume := by
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_add_le one_le_two
      rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hm1.eLpNorm_lt_top.ne, hm2.eLpNorm_lt_top.ne⟩) he
    have htri2 : lpNorm (wholeSpaceWeakGradient (U t₀)) 2 volume ≤
        lpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume +
        lpNorm (wholeSpaceWeakGradient (U t)) 2 volume := by
      have hm1 :=
        ((hU_mem t (hKt_sub ht)).2.sub (hU_mem t₀ (hKt_sub ht₀)).2).memLp_wholeSpaceWeakGradient
      have hm2 := (hU_mem t (hKt_sub ht)).2.memLp_wholeSpaceWeakGradient
      have hae : wholeSpaceWeakGradient (U t₀) =ᵐ[volume]
          wholeSpaceWeakGradient (U t) - wholeSpaceWeakGradient (U t - U t₀) :=
        (wholeSpaceWeakGradient_sub_ae (hU_mem t (hKt_sub ht)).2 (hU_mem t₀ (hKt_sub ht₀)).2).mono
          fun v hv ↦ by simp only [Pi.sub_apply] at hv ⊢; rw [hv]; abel
      have he : eLpNorm (wholeSpaceWeakGradient (U t₀)) 2 volume ≤
          eLpNorm (wholeSpaceWeakGradient (U t)) 2 volume +
          eLpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume := by
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_sub_le one_le_two
      rw [lpNorm, lpNorm, lpNorm, ← ENNReal.toReal_add hm1.eLpNorm_lt_top.ne hm2.eLpNorm_lt_top.ne,
        add_comm (eLpNorm (wholeSpaceWeakGradient (U t - U t₀)) 2 volume)]
      exact ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hm2.eLpNorm_lt_top.ne, hm1.eLpNorm_lt_top.ne⟩) he
    constructor <;> linarith
  obtain ⟨M_U, hMU⟩ := hKt_comp.exists_bound_of_continuousOn hU_gr_cont
  set B_U : ℝ := max M_U 0
  have hBU_nn : 0 ≤ B_U := le_max_right _ _
  have hU_gr_bd : ∀ t ∈ K_t, lpNorm (wholeSpaceWeakGradient (U t)) 2 volume ≤ B_U := fun t ht ↦ by
    have h := hMU t ht
    rw [Real.norm_eq_abs, abs_of_nonneg lpNorm_nonneg] at h
    exact h.trans (le_max_left _ _)
  -- Pass `n → ∞` in the weak identity.
  have hKt_fin : volume K_t < ⊤ := hKt_comp.measure_lt_top
  have hlim1 : Tendsto (fun n ↦ ∫ t in Ioo a b, F₁_n n t) atTop (𝓝 (∫ t in Ioo a b, F₁ t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C1 : ℝ := (volume K_t).toReal * (B_t * C_v) + 1
    have hC1_pos : 0 < C1 := by positivity
    obtain ⟨N, hN⟩ := hu_conv (ε / (2 * C1)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hi1_n, _, _⟩ := (isWeakParabolicDivSolutionOnIoo_iff.mp (hu_weak n)).2
      ψ hψ_cd hψ_cs hψ_ts
    rw [Real.dist_eq, ← integral_sub hi1_n hF₁_int]
    have hzero : ∀ t, t ∉ K_t → F₁_n n t - F₁ t = 0 := fun t ht ↦ by
      simp [F₁_n, F₁, ψ_t, hψt_zero_Kt t ht]
    have hsub_eq : ∫ t in Ioo a b, (F₁_n n t - F₁ t) = ∫ t in K_t, (F₁_n n t - F₁ t) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hKt_comp.measurableSet]
      congr 1; ext t
      by_cases ht : t ∈ K_t
      · simp [ht, hKt_sub ht]
      · by_cases hto : t ∈ Ioo a b <;> simp [ht, hto, hzero t ht]
    rw [hsub_eq]
    have hpt_bd : ∀ t ∈ K_t, |F₁_n n t - F₁ t| ≤ (B_t * C_v) * (ε / (2 * C1)) := fun t ht ↦ by
      have ht_oo := hKt_sub ht
      have hi_un : Integrable (fun v ↦ u_n n t v * ψ_t t v) volume :=
        (hu_mem n t ht_oo).1.2.integrable_mul (hψt_memLp t)
      have hi_U : Integrable (fun v ↦ U t v * ψ_t t v) volume :=
        (hU_mem t ht_oo).1.2.integrable_mul (hψt_memLp t)
      have hdiff : F₁_n n t - F₁ t = ∫ v, (u_n n t v - U t v) * ψ_t t v := by
        dsimp only [F₁_n, F₁]
        rw [← integral_sub hi_un hi_U]
        congr 1; ext v; ring
      rw [hdiff]
      have hcs := integral_inner_test_le_lpNorm
        ((hu_mem n t ht_oo).1.2.sub (hU_mem t ht_oo).1.2) (hψt_memLp t)
      have hlp_le : lpNorm (u_n n t - U t) 2 volume ≤ ε / (2 * C1) := by
        have h := hN n hn t ht_oo
        rw [parabolicInitialSpaceNorm_apply, weightedSpaceLNorm_apply] at h
        have h1 : 0 ≤ lpNorm (fun v ↦ japaneseBracket v ^ (1 : ℝ) * (u_n n t - U t) v) 1 volume :=
          lpNorm_nonneg
        have h2 : 0 ≤ lpNorm (wholeSpaceWeakGradient (u_n n t - U t)) 2 volume := lpNorm_nonneg
        linarith
      calc |∫ v, (u_n n t v - U t v) * ψ_t t v|
          ≤ lpNorm (u_n n t - U t) 2 volume * lpNorm (ψ_t t) 2 volume := hcs
        _ ≤ (ε / (2 * C1)) * (B_t * C_v) :=
            mul_le_mul hlp_le (hψt_lp_le t) lpNorm_nonneg (by positivity)
        _ = (B_t * C_v) * (ε / (2 * C1)) := mul_comm _ _
    have hint_diff : IntegrableOn (fun t ↦ F₁_n n t - F₁ t) K_t volume :=
      (hi1_n.sub hF₁_int).mono_set hKt_sub
    calc |∫ t in K_t, (F₁_n n t - F₁ t)|
        ≤ ∫ t in K_t, |F₁_n n t - F₁ t| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ F₁_n n t - F₁ t)
      _ ≤ ∫ _ in K_t, (B_t * C_v) * (ε / (2 * C1)) :=
          setIntegral_mono_on hint_diff.norm (integrableOn_const hKt_fin.ne)
            hKt_comp.measurableSet hpt_bd
      _ = (volume K_t).toReal * ((B_t * C_v) * (ε / (2 * C1))) := by
          simp [smul_eq_mul, Measure.real]
      _ < ε := by
          have h1 : (volume K_t).toReal * (B_t * C_v) < C1 := by linarith
          have h2 : (volume K_t).toReal * ((B_t * C_v) * (ε / (2 * C1))) =
              ((volume K_t).toReal * (B_t * C_v)) * (ε / (2 * C1)) := by ring
          rw [h2]
          have h3 : ((volume K_t).toReal * (B_t * C_v)) * (ε / (2 * C1)) ≤ C1 * (ε / (2 * C1)) :=
            mul_le_mul_of_nonneg_right h1.le (by positivity)
          have h4 : C1 * (ε / (2 * C1)) = ε / 2 := by field_simp
          linarith
  have hlim2 : Tendsto (fun n ↦ ∫ t in Ioo a b, F₂_n n t) atTop (𝓝 (∫ t in Ioo a b, F₂ t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C2 : ℝ := (volume K_t).toReal * (B_g * C_v * (M_A + (d : ℝ) * B_U)) + 1
    have hC2_pos : 0 < C2 := by positivity
    obtain ⟨N₁, hN₁⟩ := hu_conv (ε / (2 * C2)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := hA_conv (ε / (2 * C2)) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨_, hi2_n, _⟩ := (isWeakParabolicDivSolutionOnIoo_iff.mp (hu_weak n)).2
      ψ hψ_cd hψ_cs hψ_ts
    rw [Real.dist_eq, ← integral_sub hi2_n hF₂_int]
    have hzero : ∀ t, t ∉ K_t → F₂_n n t - F₂ t = 0 := fun t ht ↦ by
      dsimp only [F₂_n, F₂, ψ_g]; simp_rw [hψg_zero_Kt t ht]; simp
    have hsub_eq : ∫ t in Ioo a b, (F₂_n n t - F₂ t) = ∫ t in K_t, (F₂_n n t - F₂ t) := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator hKt_comp.measurableSet]
      congr 1; ext t
      by_cases ht : t ∈ K_t
      · simp [ht, hKt_sub ht]
      · by_cases hto : t ∈ Ioo a b <;> simp [ht, hto, hzero t ht]
    rw [hsub_eq]
    have hpt_bd : ∀ t ∈ K_t, |F₂_n n t - F₂ t| ≤
        (B_g * C_v * (M_A + (d : ℝ) * B_U)) * (ε / (2 * C2)) := fun t ht ↦ by
      have ht_oo := hKt_sub ht
      have hAn_un := hmemLp_mul_A (hA_n_cont n t ht_oo) (hMA_n n t ht_oo)
        (hu_mem n t ht_oo).2.memLp_wholeSpaceWeakGradient
      have hAn_U := hmemLp_mul_A (hA_n_cont n t ht_oo) (hMA_n n t ht_oo)
        (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient
      have hA_U := hmemLp_mul_A (hA_cont t ht_oo) (hMA t ht_oo)
        (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient
      have hdiff : F₂_n n t - F₂ t =
          (∫ v, inner ℝ (ψ_g t v) ((A_n n t v).toEuclideanLin
            (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v))) +
          (∫ v, inner ℝ (ψ_g t v)
            ((A_n n t v - A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))) := by
        have htel : F₂_n n t - F₂ t =
            (F₂_n n t - ∫ v, inner ℝ (ψ_g t v)
              ((A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))) +
            ((∫ v, inner ℝ (ψ_g t v)
              ((A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))) - F₂ t) := by ring
        rw [htel]
        dsimp only [F₂_n, F₂]
        rw [← integral_sub (integrable_inner_of_memLp_two (hψg_memLp t) hAn_un)
            (integrable_inner_of_memLp_two (hψg_memLp t) hAn_U),
          ← integral_sub (integrable_inner_of_memLp_two (hψg_memLp t) hAn_U)
            (integrable_inner_of_memLp_two (hψg_memLp t) hA_U)]
        have ha : (fun v ↦ inner ℝ (ψ_g t v)
              ((A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (u_n n t) v)) -
            inner ℝ (ψ_g t v) ((A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))) =
            fun v ↦ inner ℝ (ψ_g t v) ((A_n n t v).toEuclideanLin
              (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v)) := by
          ext v; rw [← inner_sub_right, ← map_sub]
        have hb : (fun v ↦ inner ℝ (ψ_g t v)
              ((A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v)) -
            inner ℝ (ψ_g t v) ((A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))) =
            fun v ↦ inner ℝ (ψ_g t v)
              ((A_n n t v - A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v)) := by
          ext v; rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub]
        rw [ha, hb]
      rw [hdiff]
      have hgr_le : lpNorm (wholeSpaceWeakGradient (u_n n t) - wholeSpaceWeakGradient (U t))
          2 volume ≤ ε / (2 * C2) := by
        have h := hN₁ n (le_of_max_le_left hn) t ht_oo
        have heq : lpNorm (wholeSpaceWeakGradient (u_n n t) - wholeSpaceWeakGradient (U t)) 2 volume
            = lpNorm (wholeSpaceWeakGradient (u_n n t - U t)) 2 volume := by
          rw [lpNorm, lpNorm,
            eLpNorm_congr_ae (wholeSpaceWeakGradient_sub_ae (hu_mem n t ht_oo).2
              (hU_mem t ht_oo).2).symm]
        rw [heq]
        rw [parabolicInitialSpaceNorm_apply] at h
        linarith [weightedSpaceLNorm_nonneg 1 (u_n n t - U t)]
      have hm1 := hmemLp_mul_A (hA_n_cont n t ht_oo) (hMA_n n t ht_oo)
        ((hu_mem n t ht_oo).2.memLp_wholeSpaceWeakGradient.sub
          (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient)
      have ht1 : |∫ v, inner ℝ (ψ_g t v) ((A_n n t v).toEuclideanLin
          (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v))| ≤
          B_g * C_v * M_A * (ε / (2 * C2)) := by
        have hcs := integral_inner_vec_le_lpNorm (hψg_memLp t) hm1
        have hlp : lpNorm (fun v ↦ (A_n n t v).toEuclideanLin
            (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v)) 2 volume ≤
            M_A * (ε / (2 * C2)) := by
          have hsq1 := lpNorm_two_sq_eq_integral_norm_sq hm1
          have hsq2 := lpNorm_two_sq_eq_integral_norm_sq
            ((hu_mem n t ht_oo).2.memLp_wholeSpaceWeakGradient.sub
              (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient)
          have hle1 : lpNorm (fun v ↦ (A_n n t v).toEuclideanLin
              (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v)) 2 volume ≤
              M_A * lpNorm (wholeSpaceWeakGradient (u_n n t) - wholeSpaceWeakGradient (U t))
                2 volume := by
            refine (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hMA_nn lpNorm_nonneg)).mp ?_
            simp_rw [← Pi.sub_apply]
            rw [hsq1, mul_pow, hsq2, ← integral_const_mul]
            refine integral_mono
              ((memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mp hm1)
              (((memLp_two_iff_integrable_sq_norm
                ((hu_mem n t ht_oo).2.memLp_wholeSpaceWeakGradient.sub
                  (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient).aestronglyMeasurable).mp
                ((hu_mem n t ht_oo).2.memLp_wholeSpaceWeakGradient.sub
                  (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient)).const_mul _)
              fun v ↦ by
                have := pow_le_pow_left₀ (norm_nonneg _)
                  (hMA_n n t ht_oo v ((wholeSpaceWeakGradient (u_n n t) -
                    wholeSpaceWeakGradient (U t)) v)) 2
                rwa [mul_pow] at this
          exact hle1.trans (mul_le_mul_of_nonneg_left hgr_le hMA_nn)
        calc |∫ v, inner ℝ (ψ_g t v) ((A_n n t v).toEuclideanLin
                (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v))|
            ≤ lpNorm (ψ_g t) 2 volume * lpNorm (fun v ↦ (A_n n t v).toEuclideanLin
                (wholeSpaceWeakGradient (u_n n t) v - wholeSpaceWeakGradient (U t) v)) 2 volume :=
              hcs
          _ ≤ (B_g * C_v) * (M_A * (ε / (2 * C2))) :=
              mul_le_mul (hψg_lp_le t) hlp lpNorm_nonneg (mul_nonneg hBg_nn hCv_nn)
          _ = B_g * C_v * M_A * (ε / (2 * C2)) := by ring
      have hm2 : MemLp (fun v ↦ (A_n n t v - A t v).toEuclideanLin
          (wholeSpaceWeakGradient (U t) v)) 2 volume := by
        have heq : (fun v ↦ (A_n n t v - A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v)) =
            (fun v ↦ (A_n n t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v)) -
            (fun v ↦ (A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v)) := by
          ext v; simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply]
        rw [heq]; exact hAn_U.sub hA_U
      have ht2 : |∫ v, inner ℝ (ψ_g t v)
          ((A_n n t v - A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))| ≤
          B_g * C_v * ((d : ℝ) * B_U) * (ε / (2 * C2)) := by
        have hcs := integral_inner_vec_le_lpNorm (hψg_memLp t) hm2
        have hlp : lpNorm (fun v ↦ (A_n n t v - A t v).toEuclideanLin
            (wholeSpaceWeakGradient (U t) v)) 2 volume ≤
            (d : ℝ) * (ε / (2 * C2)) * B_U := by
          have hsq1 := lpNorm_two_sq_eq_integral_norm_sq hm2
          have hsq2 := lpNorm_two_sq_eq_integral_norm_sq
            (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient
          have hle1 : lpNorm (fun v ↦ (A_n n t v - A t v).toEuclideanLin
              (wholeSpaceWeakGradient (U t) v)) 2 volume ≤
              (d : ℝ) * (ε / (2 * C2)) * lpNorm (wholeSpaceWeakGradient (U t)) 2 volume := by
            refine (sq_le_sq₀ lpNorm_nonneg
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (by positivity))
                lpNorm_nonneg)).mp ?_
            rw [hsq1, mul_pow, hsq2, ← integral_const_mul]
            refine integral_mono
              ((memLp_two_iff_integrable_sq_norm hm2.aestronglyMeasurable).mp hm2)
              (((memLp_two_iff_integrable_sq_norm
                (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient.aestronglyMeasurable).mp
                (hU_mem t ht_oo).2.memLp_wholeSpaceWeakGradient).const_mul _)
              fun v ↦ by
                have := pow_le_pow_left₀ (norm_nonneg _)
                  (norm_toEuclideanLin_le_of_entry_le (by positivity)
                    (fun i j ↦ hN₂ n (le_of_max_le_right hn) t ht_oo i j v)
                    (wholeSpaceWeakGradient (U t) v)) 2
                rwa [mul_pow] at this
          exact hle1.trans (mul_le_mul_of_nonneg_left (hU_gr_bd t ht)
            (mul_nonneg (Nat.cast_nonneg d) (by positivity)))
        calc |∫ v, inner ℝ (ψ_g t v)
                ((A_n n t v - A t v).toEuclideanLin (wholeSpaceWeakGradient (U t) v))|
            ≤ lpNorm (ψ_g t) 2 volume * lpNorm (fun v ↦ (A_n n t v - A t v).toEuclideanLin
                (wholeSpaceWeakGradient (U t) v)) 2 volume := hcs
          _ ≤ (B_g * C_v) * ((d : ℝ) * (ε / (2 * C2)) * B_U) :=
              mul_le_mul (hψg_lp_le t) hlp lpNorm_nonneg (mul_nonneg hBg_nn hCv_nn)
          _ = B_g * C_v * ((d : ℝ) * B_U) * (ε / (2 * C2)) := by ring
      calc |(_ : ℝ) + _|
          ≤ B_g * C_v * M_A * (ε / (2 * C2)) + B_g * C_v * ((d : ℝ) * B_U) * (ε / (2 * C2)) :=
            (abs_add_le _ _).trans (add_le_add ht1 ht2)
        _ = (B_g * C_v * (M_A + (d : ℝ) * B_U)) * (ε / (2 * C2)) := by ring
    have hint_diff : IntegrableOn (fun t ↦ F₂_n n t - F₂ t) K_t volume :=
      (hi2_n.sub hF₂_int).mono_set hKt_sub
    calc |∫ t in K_t, (F₂_n n t - F₂ t)|
        ≤ ∫ t in K_t, |F₂_n n t - F₂ t| := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun t ↦ F₂_n n t - F₂ t)
      _ ≤ ∫ _ in K_t, (B_g * C_v * (M_A + (d : ℝ) * B_U)) * (ε / (2 * C2)) :=
          setIntegral_mono_on hint_diff.norm (integrableOn_const hKt_fin.ne)
            hKt_comp.measurableSet hpt_bd
      _ = (volume K_t).toReal * ((B_g * C_v * (M_A + (d : ℝ) * B_U)) * (ε / (2 * C2))) := by
          simp [smul_eq_mul, Measure.real]
      _ < ε := by
          have h1 : (volume K_t).toReal * (B_g * C_v * (M_A + (d : ℝ) * B_U)) < C2 := by linarith
          have h2 : (volume K_t).toReal * ((B_g * C_v * (M_A + (d : ℝ) * B_U)) * (ε / (2 * C2))) =
              ((volume K_t).toReal * (B_g * C_v * (M_A + (d : ℝ) * B_U))) * (ε / (2 * C2)) := by
            ring
          rw [h2]
          have h3 : ((volume K_t).toReal * (B_g * C_v * (M_A + (d : ℝ) * B_U))) * (ε / (2 * C2)) ≤
              C2 * (ε / (2 * C2)) := mul_le_mul_of_nonneg_right h1.le (by positivity)
          have h4 : C2 * (ε / (2 * C2)) = ε / 2 := by field_simp
          linarith
  have hsum_tend : Tendsto
      (fun n ↦ -(∫ t in Ioo a b, F₁_n n t) + (∫ t in Ioo a b, F₂_n n t))
      atTop (𝓝 (-(∫ t in Ioo a b, F₁ t) + (∫ t in Ioo a b, F₂ t))) :=
    hlim1.neg.add hlim2
  have hzero_n : ∀ n, -(∫ t in Ioo a b, F₁_n n t) + (∫ t in Ioo a b, F₂_n n t) = 0 := fun n ↦
    ((isWeakParabolicDivSolutionOnIoo_iff.mp (hu_weak n)).2 ψ hψ_cd hψ_cs hψ_ts).2.2
  simp_rw [hzero_n] at hsum_tend
  exact tendsto_nhds_unique hsum_tend tendsto_const_nhds

end TauCeti.PDE
