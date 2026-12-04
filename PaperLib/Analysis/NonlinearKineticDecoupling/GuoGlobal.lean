/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoApprox
public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoLimit

/-!
# Global Classical Limit Solution for the Periodic Boltzmann Equation

Extracts a global classical limit `hLim` from `exists_approx_boltzmann_seq` via the diagonal
Arzelà–Ascoli subsequence (`exists_unif_cauchy_subseq_phaseDerivs`) and `GuoLimit`:
1. Passes pointwise limits bounded uniformly by `M` through `guoLinearL` and `guoGammaWith`
   as `R → ∞`.
2. Transfers the `H^N` exponential decay to `hLim` via Fatou's lemma and converts `phaseNormSq`
   decay to `phaseSobolevENorm` and `phaseSobolevNorm` decay.
3. Proves joint `DifferentiableOn ℝ` on `[0, ∞) × ℝ^d × ℝ^d`, `ContDiff ℝ N` in
   `(u, v)`, uniform boundedness, and the periodic Boltzmann PDE with
   symmetrized cutoff kernel.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section LimitPassingOperators

private lemma ae_prod_sphere_integrable_kernel_sqrt {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          Real.sqrt (standardMaxwellian d p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
  simpa only [gradCutoffKernel_apply] using
    integrable_gradCutoffKernel_mul_sqrt_maxwellian hd hγ₀ hγ₁ hb v

private lemma measurable_base_kernel {d : ℕ} {γ : ℝ} (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        Real.sqrt (standardMaxwellian d p.1)) := by
  have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ) :=
    (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
    (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
      ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
  exact (hm1.mul hm2).mul
    ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_fst).measurable

private lemma measurable_elasticPostVel_pair {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) := by
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) := by simp only [elasticPostVel_apply]; fun_prop
  exact hc.measurable

private lemma measurable_elasticPostVelStar_pair {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) := by
  have hc : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) := by simp only [elasticPostVelStar_apply]; fun_prop
  exact hc.measurable

private lemma tendsto_guoLinearK1_of_pointwise {d : ℕ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (b : ℝ → ℝ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {gLim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ i, Measurable (g i))
    {M : ℝ} (hg_bd : ∀ i w, |g i w| ≤ M)
    (hg_tend : ∀ w, Tendsto (fun i ↦ g i w) l (𝓝 (gLim w)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ guoLinearK1 d γ b (g i) v) l (𝓝 (guoLinearK1 d γ b gLim v)) := by
  simp only [guoLinearK1_def]
  refine tendsto_const_nhds.mul ?_
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := fun vStar ↦
    ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * max M 0
  have hbd_int : Integrable bound volume :=
    integrable_guoLinearK1_inner_of_bounded hγ₀ (h := fun _ ↦ max M 0)
      measurable_const (fun _ ↦ le_of_eq (abs_of_nonneg (le_max_right M 0))) v
  refine tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun i ↦ ?_) (.of_forall fun i ↦ .of_forall fun vStar ↦ ?_) hbd_int
    (.of_forall fun vStar ↦ ?_)
  · have hm1 : Measurable (fun vStar : EuclideanSpace ℝ (Fin d) ↦ ‖v - vStar‖ ^ γ) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.pow_const γ
    have hm2 : Measurable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (standardMaxwellian d vStar)) :=
      (contDiff_sqrt_standardMaxwellian d).continuous.measurable
    exact ((hm1.mul hm2).mul (hg_meas i)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (sqrt_standardMaxwellian_pos vStar).le]
    exact mul_le_mul_of_nonneg_left ((hg_bd i vStar).trans (le_max_left M 0))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (sqrt_standardMaxwellian_pos vStar).le)
  · exact tendsto_const_nhds.mul (hg_tend vStar)

private lemma tendsto_of_neBot_filter {ι α : Type*} {l : Filter ι} {f : ι → α} {a : α}
    [TopologicalSpace α] (h : l.NeBot → Tendsto f l (𝓝 a)) : Tendsto f l (𝓝 a) := by
  by_cases hl : l = ⊥
  · subst hl; exact tendsto_bot
  · exact h (neBot_iff.mpr hl)

private noncomputable def guoProdBase (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
    Real.sqrt (standardMaxwellian d p.1)

private lemma guoProdBase_props {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (guoProdBase d γ b v) (volume.prod (sphereSurfaceMeasure d)) ∧
      Measurable (guoProdBase d γ b v) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVel v p.1 p.2) ∧
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        elasticPostVelStar v p.1 p.2) :=
  ⟨ae_prod_sphere_integrable_kernel_sqrt hd hγ₀ hγ₁ hb v,
    measurable_base_kernel (γ := γ) b v,
    measurable_elasticPostVel_pair v,
    measurable_elasticPostVelStar_pair v⟩

private lemma tendsto_guoLinearK2Gain_of_pointwise {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {gLim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ i, Measurable (g i)) (hgLim_meas : Measurable gLim)
    {M : ℝ} (hg_bd : ∀ i w, |g i w| ≤ M)
    (hg_tend : ∀ w, Tendsto (fun i ↦ g i w) l (𝓝 (gLim w)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ guoLinearK2Gain d γ b (g i) v) l
      (𝓝 (guoLinearK2Gain d γ b gLim v)) := by
  refine tendsto_of_neBot_filter fun _ ↦ ?_
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (sphereSurfaceMeasure d)
  let base := guoProdBase d γ b v
  obtain ⟨hbase_int, hm_base, hm_p1, hm_p2⟩ := guoProdBase_props hd hγ₀ hγ₁ hb v
  let F : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun f p ↦
    base p * Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
      f (elasticPostVel v p.1 p.2)
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ max M 0 * base p
  have hbd_int : Integrable bound μ := hbase_int.const_mul (max M 0)
  have hF_int : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable f → (∀ w, |f w| ≤ max M 0) → Integrable (F f) μ :=
    fun {f} hf_m hf_b ↦ by
    have hFm : Measurable (F f) :=
      (hm_base.mul ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
        hm_p2)).mul (hf_m.comp hm_p1)
    refine hbd_int.mono' hFm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hb_nn : 0 ≤ base p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (sqrt_standardMaxwellian_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb_nn,
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
    calc base p * Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
          |f (elasticPostVel v p.1 p.2)|
        ≤ base p * 1 * max M 0 := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hf_b _
      _ = max M 0 * base p := by ring
  have hgLim_bd : ∀ w, |gLim w| ≤ max M 0 := fun w ↦
    le_of_tendsto (hg_tend w).abs (.of_forall fun i ↦ (hg_bd i w).trans (le_max_left M 0))
  have ht_prod : Tendsto (fun i ↦ ∫ p, F (g i) p ∂μ) l (𝓝 (∫ p, F gLim p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (.of_forall fun i ↦ (hF_int (hg_meas i)
        (fun w ↦ (hg_bd i w).trans (le_max_left M 0))).aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall fun p ↦ ?_) hbd_int
      (.of_forall fun p ↦ tendsto_const_nhds.mul (hg_tend _))
    have hb_nn : 0 ≤ base p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (sqrt_standardMaxwellian_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb_nn,
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
    calc base p * Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
          |g i (elasticPostVel v p.1 p.2)|
        ≤ base p * 1 * max M 0 := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact (hg_bd i _).trans (le_max_left M 0)
      _ = max M 0 * base p := by ring
  have heq_i : ∀ i, guoLinearK2Gain d γ b (g i) v = ∫ p, F (g i) p ∂μ := fun i ↦ by
    rw [guoLinearK2Gain_def, guoLinearK2GainProf_def]
    symm
    simpa [F, base, guoProdBase, mul_assoc] using
      integral_prod (fun p ↦ F (g i) p)
        (hF_int (hg_meas i) (fun w ↦ (hg_bd i w).trans (le_max_left M 0)))
  have heq_lim : guoLinearK2Gain d γ b gLim v = ∫ p, F gLim p ∂μ := by
    rw [guoLinearK2Gain_def, guoLinearK2GainProf_def]
    symm
    simpa [F, base, guoProdBase, mul_assoc] using
      integral_prod (fun p ↦ F gLim p) (hF_int hgLim_meas hgLim_bd)
  simp_rw [heq_i, heq_lim]
  exact ht_prod

private lemma tendsto_guoLinearK2Star_of_pointwise {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {gLim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ i, Measurable (g i)) (hgLim_meas : Measurable gLim)
    {M : ℝ} (hg_bd : ∀ i w, |g i w| ≤ M)
    (hg_tend : ∀ w, Tendsto (fun i ↦ g i w) l (𝓝 (gLim w)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ guoLinearK2Star d γ b (g i) v) l
      (𝓝 (guoLinearK2Star d γ b gLim v)) := by
  refine tendsto_of_neBot_filter fun _ ↦ ?_
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (sphereSurfaceMeasure d)
  let base := guoProdBase d γ b v
  obtain ⟨hbase_int, hm_base, hm_p1, hm_p2⟩ := guoProdBase_props hd hγ₀ hγ₁ hb v
  let F : (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun f p ↦
    base p * Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      f (elasticPostVelStar v p.1 p.2)
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ max M 0 * base p
  have hbd_int : Integrable bound μ := hbase_int.const_mul (max M 0)
  have hF_int : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable f → (∀ w, |f w| ≤ max M 0) → Integrable (F f) μ :=
    fun {f} hf_m hf_b ↦ by
    have hFm : Measurable (F f) :=
      (hm_base.mul ((contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp
        hm_p1)).mul (hf_m.comp hm_p2)
    refine hbd_int.mono' hFm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hb_nn : 0 ≤ base p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (sqrt_standardMaxwellian_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb_nn,
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
    calc base p * Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
          |f (elasticPostVelStar v p.1 p.2)|
        ≤ base p * 1 * max M 0 := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact hf_b _
      _ = max M 0 * base p := by ring
  have hgLim_bd : ∀ w, |gLim w| ≤ max M 0 := fun w ↦
    le_of_tendsto (hg_tend w).abs (.of_forall fun i ↦ (hg_bd i w).trans (le_max_left M 0))
  have ht_prod : Tendsto (fun i ↦ ∫ p, F (g i) p ∂μ) l (𝓝 (∫ p, F gLim p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (.of_forall fun i ↦ (hF_int (hg_meas i)
        (fun w ↦ (hg_bd i w).trans (le_max_left M 0))).aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall fun p ↦ ?_) hbd_int
      (.of_forall fun p ↦ tendsto_const_nhds.mul (hg_tend _))
    have hb_nn : 0 ≤ base p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (sqrt_standardMaxwellian_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb_nn,
      abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
    calc base p * Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
          |g i (elasticPostVelStar v p.1 p.2)|
        ≤ base p * 1 * max M 0 := by
          gcongr
          · exact sqrt_standardMaxwellian_le_one _
          · exact (hg_bd i _).trans (le_max_left M 0)
      _ = max M 0 * base p := by ring
  have heq_i : ∀ i, guoLinearK2Star d γ b (g i) v = ∫ p, F (g i) p ∂μ := fun i ↦ by
    rw [guoLinearK2Star_def, guoLinearK2StarProf_def]
    symm
    simpa [F, base, guoProdBase, mul_assoc] using
      integral_prod (fun p ↦ F (g i) p)
        (hF_int (hg_meas i) (fun w ↦ (hg_bd i w).trans (le_max_left M 0)))
  have heq_lim : guoLinearK2Star d γ b gLim v = ∫ p, F gLim p ∂μ := by
    rw [guoLinearK2Star_def, guoLinearK2StarProf_def]
    symm
    simpa [F, base, guoProdBase, mul_assoc] using
      integral_prod (fun p ↦ F gLim p) (hF_int hgLim_meas hgLim_bd)
  simp_rw [heq_i, heq_lim]
  exact ht_prod

private lemma tendsto_guoLinearL_of_pointwise {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {gLim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ i, Measurable (g i)) (hgLim_meas : Measurable gLim)
    {M : ℝ} (hg_bd : ∀ i w, |g i w| ≤ M)
    (hg_tend : ∀ w, Tendsto (fun i ↦ g i w) l (𝓝 (gLim w)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ guoLinearL d γ b (g i) v) l (𝓝 (guoLinearL d γ b gLim v)) := by
  simp only [guoLinearL_def, guoLinearK_def]
  exact (tendsto_const_nhds.mul (hg_tend v)).sub
    (((tendsto_guoLinearK2Gain_of_pointwise hd hγ₀ hγ₁ hb
        hg_meas hgLim_meas hg_bd hg_tend v).add
      (tendsto_guoLinearK2Star_of_pointwise hd hγ₀ hγ₁ hb
        hg_meas hgLim_meas hg_bd hg_tend v)).sub
      (tendsto_guoLinearK1_of_pointwise hγ₀ b hg_meas hg_bd hg_tend v))

private lemma tendsto_guoGammaWith_of_pointwise {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {θ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hθ_meas : ∀ i, Measurable (θ i)) (hθ_bd : ∀ i z, |θ i z| ≤ 1)
    (hθ_tend : ∀ z, Tendsto (fun i ↦ θ i z) l (𝓝 1))
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {gLim : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : ∀ i, Measurable (g i)) (hgLim_meas : Measurable gLim)
    {M : ℝ} (hg_bd : ∀ i w, |g i w| ≤ M)
    (hg_tend : ∀ w, Tendsto (fun i ↦ g i w) l (𝓝 (gLim w)))
    (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun i ↦ guoGammaWith d γ b (θ i) (g i) (g i) v) l
      (𝓝 (guoGamma d γ b gLim gLim v)) := by
  refine tendsto_of_neBot_filter fun _ ↦ ?_
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).prod (sphereSurfaceMeasure d)
  let base := guoProdBase d γ b v
  obtain ⟨hbase_int, hm_base, hm_p1, hm_p2⟩ := guoProdBase_props hd hγ₀ hγ₁ hb v
  let M₀ : ℝ := max M 0
  let F : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun th f p ↦
    base p * th (v - p.1) *
      (f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2) - f v * f p.1)
  let bound : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ (2 * M₀ ^ 2) * base p
  have hbd_int : Integrable bound μ := hbase_int.const_mul (2 * M₀ ^ 2)
  have hF_int : ∀ {th f : EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable th → (∀ z, |th z| ≤ 1) →
      Measurable f → (∀ w, |f w| ≤ M₀) → Integrable (F th f) μ :=
    fun {th f} hthm hthb hfm hfb ↦ by
    have hFm : Measurable (F th f) :=
      (hm_base.mul (hthm.comp (continuous_const.sub continuous_fst).measurable)).mul
        (((hfm.comp hm_p1).mul (hfm.comp hm_p2)).sub
          (measurable_const.mul (hfm.comp measurable_fst)))
    refine hbd_int.mono' hFm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have hb_nn : 0 ≤ base p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (sqrt_standardMaxwellian_pos _).le
    have hdiff_le : |f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2) -
        f v * f p.1| ≤ 2 * M₀ ^ 2 := by
      calc |f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2) - f v * f p.1|
          ≤ |f (elasticPostVel v p.1 p.2)| * |f (elasticPostVelStar v p.1 p.2)| +
              |f v| * |f p.1| :=
            (abs_sub _ _).trans_eq (by simp only [abs_mul])
        _ ≤ M₀ * M₀ + M₀ * M₀ := by
            gcongr <;> exact hfb _
        _ = 2 * M₀ ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb_nn]
    calc base p * |th (v - p.1)| *
          |f (elasticPostVel v p.1 p.2) * f (elasticPostVelStar v p.1 p.2) - f v * f p.1|
        ≤ base p * 1 * (2 * M₀ ^ 2) := by gcongr; exact hthb _
      _ = 2 * M₀ ^ 2 * base p := by ring
  have hgLim_bd : ∀ w, |gLim w| ≤ M₀ := fun w ↦
    le_of_tendsto (hg_tend w).abs (.of_forall fun i ↦ (hg_bd i w).trans (le_max_left M 0))
  have ht_prod : Tendsto (fun i ↦ ∫ p, F (θ i) (g i) p ∂μ) l
      (𝓝 (∫ p, F (fun _ ↦ 1) gLim p ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (.of_forall fun i ↦ (hF_int (hθ_meas i) (hθ_bd i) (hg_meas i)
        (fun w ↦ (hg_bd i w).trans (le_max_left M 0))).aestronglyMeasurable)
      (.of_forall fun i ↦ .of_forall fun p ↦ ?_) hbd_int
      (.of_forall fun p ↦ ?_)
    · have hb_nn : 0 ≤ base p := mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (sqrt_standardMaxwellian_pos _).le
      have hdiff_le : |g i (elasticPostVel v p.1 p.2) * g i (elasticPostVelStar v p.1 p.2) -
          g i v * g i p.1| ≤ 2 * M₀ ^ 2 := by
        calc |g i (elasticPostVel v p.1 p.2) * g i (elasticPostVelStar v p.1 p.2) -
              g i v * g i p.1|
            ≤ |g i (elasticPostVel v p.1 p.2)| * |g i (elasticPostVelStar v p.1 p.2)| +
                |g i v| * |g i p.1| :=
              (abs_sub _ _).trans_eq (by simp only [abs_mul])
          _ ≤ M₀ * M₀ + M₀ * M₀ := by gcongr <;> exact (hg_bd i _).trans (le_max_left M 0)
          _ = 2 * M₀ ^ 2 := by ring
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb_nn]
      calc base p * |θ i (v - p.1)| *
            |g i (elasticPostVel v p.1 p.2) * g i (elasticPostVelStar v p.1 p.2) -
              g i v * g i p.1|
          ≤ base p * 1 * (2 * M₀ ^ 2) := by gcongr; exact hθ_bd i _
        _ = 2 * M₀ ^ 2 * base p := by ring
    · refine (tendsto_const_nhds.mul (hθ_tend (v - p.1))).mul ?_
      exact ((hg_tend _).mul (hg_tend _)).sub ((hg_tend v).mul (hg_tend p.1))
  have heq_i : ∀ i, guoGammaWith d γ b (θ i) (g i) (g i) v = ∫ p, F (θ i) (g i) p ∂μ := by
    intro i
    rw [guoGammaWith_self, guoGammaRawWith_def]
    symm
    rw [integral_prod (fun p ↦ F (θ i) (g i) p)
      (hF_int (hθ_meas i) (hθ_bd i) (hg_meas i) (fun w ↦ (hg_bd i w).trans (le_max_left M 0)))]
    refine integral_congr_ae (.of_forall fun vStar ↦
      integral_congr_ae (.of_forall fun uω ↦ ?_))
    simp only [F, base, guoProdBase, gradCutoffKernel_apply]
    ring
  have heq_lim : guoGamma d γ b gLim gLim v = ∫ p, F (fun _ ↦ 1) gLim p ∂μ := by
    rw [← guoGammaWith_one, guoGammaWith_self, guoGammaRawWith_def]
    symm
    rw [integral_prod (fun p ↦ F (fun _ ↦ 1) gLim p)
      (hF_int measurable_const (fun _ ↦ by norm_num) hgLim_meas hgLim_bd)]
    refine integral_congr_ae (.of_forall fun vStar ↦
      integral_congr_ae (.of_forall fun uω ↦ ?_))
    simp only [F, base, guoProdBase, gradCutoffKernel_apply]
    ring
  simp_rw [heq_i, heq_lim]
  exact ht_prod

end LimitPassingOperators

section GlobalSymCandidate

private lemma tendsto_finset_sum_add {ι α M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {l : Filter α}
    (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousWithinAt_finset_sum_add {ι α M : Type*} [AddCommMonoid M]
    [TopologicalSpace α] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} {t : Set α} {x : α}
    (hf : ∀ i ∈ s, ContinuousWithinAt (f i) t x) :
    ContinuousWithinAt (fun y ↦ ∑ i ∈ s, f i y) t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousWithinAt_const]
  | @insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_add {ι α M : Type*} [AddCommMonoid M]
    [TopologicalSpace α] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun y ↦ ∑ i ∈ s, f i y) t :=
  fun x hx ↦ continuousWithinAt_finset_sum_add s fun i hi ↦ hf i hi x hx

private lemma phaseNormSq_lim_le_and_l2 {d N : ℕ}
    {hSeq : ℕ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {hLim : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hseq_sm : ∀ n, IsPhaseSmooth d (N : ℕ) (hSeq n))
    (hseq_l2 : ∀ n, ∀ p ∈ phaseMultiIndices d N, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2) (volume.prod volume))
    (hlim_sm : IsPhaseSmooth d (N : ℕ) hLim)
    (htend : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ N →
      ∀ x v, Tendsto (fun n ↦ phasePartialDeriv α β (hSeq n) x v) atTop
        (𝓝 (phasePartialDeriv α β hLim x v)))
    {B_n : ℕ → ℝ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hB_bd : ∀ n, phaseNormSq d N (hSeq n) ≤ B_n n)
    (hB_lim : Tendsto B_n atTop (𝓝 B)) :
    (∀ p ∈ phaseMultiIndices d N, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) (volume.prod volume)) ∧
    phaseNormSq d N hLim ≤ B := by
  let μ := (volume.prod volume :
    Measure (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
  have hcont_lim : ∀ p ∈ phaseMultiIndices d N,
      Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) := fun p hp ↦
    ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      (hlim_sm.of_le (by exact_mod_cast (by
        have := mem_phaseMultiIndices.mp hp; omega :
        0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ N)))).continuous).pow 2
  have hcont_seq : ∀ n, ∀ p ∈ phaseMultiIndices d N,
      Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2) := fun n p hp ↦
    ((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) p.1 p.2
      ((hseq_sm n).of_le (by exact_mod_cast (by
        have := mem_phaseMultiIndices.mp hp; omega :
        0 + ∑ i, p.1 i + ∑ i, p.2 i ≤ N)))).continuous).pow 2
  have hlint_eq : ∀ n, ∀ p ∈ phaseMultiIndices d N,
      ∫⁻ q, ENNReal.ofReal ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2) ∂μ =
        ENNReal.ofReal (∫ q, (phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2 ∂μ) := by
    intro n p hp
    exact (ofReal_integral_eq_lintegral_ofReal (hseq_l2 n p hp)
      (.of_forall fun q ↦ sq_nonneg _)).symm
  have hB_ev : ∃ N₀ : ℕ, ∀ n ≥ N₀, B_n n ≤ B + 1 := by
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hB_lim) 1 zero_lt_one
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have hlt := hN₀ n hn
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  obtain ⟨N₀, hN₀⟩ := hB_ev
  have hl2 : ∀ p ∈ phaseMultiIndices d N, Integrable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) μ := by
    intro p hp
    have hord := mem_phaseMultiIndices.mp hp
    have hlim_pt : ∀ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal ((phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) =
          liminf (fun n ↦ ENNReal.ofReal
            ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2)) atTop := fun q ↦ by
      have ht : Tendsto (fun n ↦ ENNReal.ofReal
          ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal ((phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((htend p.1 p.2 hord q.1 q.2).pow 2)
      exact ht.liminf_eq.symm
    have hfat : ∫⁻ q, liminf (fun n ↦ ENNReal.ofReal
          ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2)) atTop ∂μ ≤
        liminf (fun n ↦ ∫⁻ q, ENNReal.ofReal
          ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2) ∂μ) atTop :=
      lintegral_liminf_le (μ := μ)
        (fun n ↦ ((hcont_seq n p hp).measurable.ennreal_ofReal))
    have hlim_le : ∫⁻ q, ENNReal.ofReal
        ((phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) ∂μ ≤ ENNReal.ofReal (B + 1) := by
      calc ∫⁻ q, ENNReal.ofReal ((phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) ∂μ
          = ∫⁻ q, liminf (fun n ↦ ENNReal.ofReal
              ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2)) atTop ∂μ :=
            lintegral_congr hlim_pt
        _ ≤ liminf (fun n ↦ ∫⁻ q, ENNReal.ofReal
              ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2) ∂μ) atTop := hfat
        _ ≤ ENNReal.ofReal (B + 1) := by
            refine liminf_le_of_frequently_le (Filter.Eventually.frequently ?_)
            rw [eventually_atTop]
            refine ⟨N₀, fun n hn ↦ ?_⟩
            rw [hlint_eq n p hp]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle_sum : ∫ q, (phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2 ∂μ ≤
                phaseNormSq d N (hSeq n) := by
              rw [phaseNormSq_def]
              exact Finset.single_le_sum
                (f := fun p' : (Fin d → ℕ) × (Fin d → ℕ) ↦
                  ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    (phasePartialDeriv p'.1 p'.2 (hSeq n) q.1 q.2) ^ 2)
                (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hp
            exact hle_sum.trans ((hB_bd n).trans (hN₀ n hn))
    refine ⟨(hcont_lim p hp).aestronglyMeasurable, ?_⟩
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖(phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2‖ₑ) =
        fun q ↦ ENNReal.ofReal ((phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2) := by
      ext q; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [HasFiniteIntegral, heq]
    exact hlim_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hl2, ?_⟩
  let g_seq : ℕ → UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun n q ↦ ∑ p ∈ phaseMultiIndices d N,
      ENNReal.ofReal ((phasePartialDeriv p.1 p.2 (hSeq n) q.1 q.2) ^ 2)
  let g_lim : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun q ↦
    ∑ p ∈ phaseMultiIndices d N, ENNReal.ofReal ((phasePartialDeriv p.1 p.2 hLim q.1 q.2) ^ 2)
  have hg_pt : ∀ q, g_lim q = liminf (fun n ↦ g_seq n q) atTop := fun q ↦ by
    have ht : Tendsto (fun n ↦ g_seq n q) atTop (𝓝 (g_lim q)) := by
      refine tendsto_finset_sum_add _ fun p hp ↦ ?_
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((htend p.1 p.2 (mem_phaseMultiIndices.mp hp) q.1 q.2).pow 2)
    exact ht.liminf_eq.symm
  have hg_meas : ∀ n, Measurable (g_seq n) := fun n ↦
    Finset.measurable_sum _ fun p hp ↦ (hcont_seq n p hp).measurable.ennreal_ofReal
  have hfat_sum := lintegral_liminf_le (μ := μ) (ι := ℕ) (u := atTop) hg_meas
  have hlim_sum_eq : ∫⁻ q, g_lim q ∂μ = ENNReal.ofReal (phaseNormSq d N hLim) := by
    rw [lintegral_finsetSum _ fun p hp ↦
      (hcont_lim p hp).measurable.ennreal_ofReal]
    rw [phaseNormSq_def, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hl2 p hp) (.of_forall fun _ ↦ sq_nonneg _)).symm
  have hseq_sum_eq : ∀ n,
      ∫⁻ q, g_seq n q ∂μ = ENNReal.ofReal (phaseNormSq d N (hSeq n)) := by
    intro n
    rw [lintegral_finsetSum _ fun p hp ↦
      (hcont_seq n p hp).measurable.ennreal_ofReal]
    rw [phaseNormSq_def, ENNReal.ofReal_sum_of_nonneg (fun p _ ↦
      integral_nonneg fun _ ↦ sq_nonneg _)]
    refine Finset.sum_congr rfl fun p hp ↦ hlint_eq n p hp
  have hofReal_le : ENNReal.ofReal (phaseNormSq d N hLim) ≤ ENNReal.ofReal B := by
    calc ENNReal.ofReal (phaseNormSq d N hLim)
        = ∫⁻ q, g_lim q ∂μ := hlim_sum_eq.symm
      _ = ∫⁻ q, liminf (fun n ↦ g_seq n q) atTop ∂μ := lintegral_congr hg_pt
      _ ≤ liminf (fun n ↦ ∫⁻ q, g_seq n q ∂μ) atTop := hfat_sum
      _ = liminf (fun n ↦ ENNReal.ofReal (phaseNormSq d N (hSeq n))) atTop := by
          simp_rw [hseq_sum_eq]
      _ ≤ liminf (fun n ↦ ENNReal.ofReal (B_n n)) atTop :=
          liminf_le_liminf (.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (hB_bd n))
            (by isBoundedDefault) (by isBoundedDefault)
      _ = ENNReal.ofReal B := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB_lim).liminf_eq
  simpa only [ENNReal.toReal_ofReal (phaseNormSq_nonneg d N hLim), ENNReal.toReal_ofReal hB_nn]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top hofReal_le

private lemma tendsto_thetaR_atTop_one {d : ℕ} {γ : ℝ}
    {R : ℕ → ℝ} (hR_tend : Tendsto R atTop atTop)
    (z : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ thetaR γ (R n) z) atTop (𝓝 1) := by
  simp only [thetaR_def]
  have hdiv : Tendsto (fun n ↦ ‖z‖ ^ 2 / (R n) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp hR_tend)
  have hadd : Tendsto (fun n ↦ 1 + ‖z‖ ^ 2 / (R n) ^ 2) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  have hrpow := (Real.continuousAt_rpow_const 1 (-γ / 2) (Or.inl one_ne_zero)).tendsto.comp hadd
  simpa only [Function.comp_def, Real.one_rpow] using hrpow

private lemma continuousWithinAt_guoPdeRhs_of_joint {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {hLim : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm : 1 ≤ m)
    (hlim_sm : ∀ t ≥ 0, IsPhaseSmooth d (m : ℕ) (hLim t))
    {M_inf : ℝ} (h_bd : ∀ t ≥ 0, ∀ x w, |hLim t x w| ≤ M_inf)
    (hjoint : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ x₀ : UnitAddTorus (Fin d),
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv α β (hLim q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ))
    {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousWithinAt (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v) (Set.Ici 0) t := by
  have hcont_t : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ m →
      ∀ y w, ContinuousWithinAt (fun s ↦ phasePartialDeriv α β (hLim s) y w)
        (Set.Ici 0) t := by
    intro α β hord y w
    have hc := hjoint α β hord y (t, (0, w)) ⟨ht, Set.mem_univ _⟩
    have hmap : ContinuousWithinAt (fun s : ℝ ↦ (s, ((0 : EuclideanSpace ℝ (Fin d)), w)))
        (Set.Ici 0) t :=
      continuousWithinAt_id.prodMk continuousWithinAt_const
    have hmaps : MapsTo (fun s : ℝ ↦ (s, ((0 : EuclideanSpace ℝ (Fin d)), w)))
        (Set.Ici 0) (Set.Ici 0 ×ˢ Set.univ) := fun s hs ↦ ⟨hs, Set.mem_univ _⟩
    have hc' : ContinuousWithinAt
        ((fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            phasePartialDeriv α β (hLim q.1) (y + toUnitAddTorus q.2.1) q.2.2) ∘
          (fun s : ℝ ↦ (s, ((0 : EuclideanSpace ℝ (Fin d)), w))))
        (Set.Ici 0) t :=
      ContinuousWithinAt.comp hc hmap hmaps
    simpa only [Function.comp_def, toUnitAddTorus_zero, add_zero] using hc'
  have htr : ContinuousWithinAt (fun s ↦ transportOp (hLim s) x v) (Set.Ici 0) t := by
    simp only [transportOp_def]
    refine continuousWithinAt_finset_sum_add _ fun i _ ↦ continuousWithinAt_const.mul ?_
    simpa only [← phasePartialDeriv_single_left] using
      hcont_t (Pi.single i 1) 0 (by simp [hm]) x v
  let hs_fun : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s w ↦ if 0 ≤ s then hLim s x w else hLim t x w
  have hmeas_s : ∀ s : ℝ, Measurable (hs_fun s) := fun s ↦ by
    by_cases hs : 0 ≤ s
    · simp only [hs_fun, hs, ↓reduceIte]
      exact ((hlim_sm s hs).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    · simp only [hs_fun, hs, ↓reduceIte]
      exact ((hlim_sm t ht).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hmeas_t : Measurable (hLim t x) :=
    ((hlim_sm t ht).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hbd_s : ∀ s w, |hs_fun s w| ≤ M_inf := fun s w ↦ by
    by_cases hs : 0 ≤ s
    · simpa [hs_fun, hs] using h_bd s hs x w
    · simpa [hs_fun, hs] using h_bd t ht x w
  have htend_pt : ∀ w, Tendsto (fun s : ℝ ↦ hs_fun s w)
      (𝓝[Set.Ici 0] t) (𝓝 (hLim t x w)) := fun w ↦ by
    have hc := hcont_t 0 0 (by simp) x w
    simp only [phasePartialDeriv_zero_zero] at hc
    refine hc.tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    simp [hs_fun, Set.mem_Ici.mp hs]
  have hL : ContinuousWithinAt (fun s ↦ guoLinearL d γ b (hLim s x) v) (Set.Ici 0) t := by
    have htL := tendsto_guoLinearL_of_pointwise hd hγ₀ hγ₁ hb hmeas_s hmeas_t hbd_s htend_pt v
    rw [ContinuousWithinAt]
    exact htL.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      simp only [hs_fun, Set.mem_Ici.mp hs, ↓reduceIte])
  have hG : ContinuousWithinAt (fun s ↦ guoGamma d γ b (hLim s x) (hLim s x) v)
      (Set.Ici 0) t := by
    have htG := tendsto_guoGammaWith_of_pointwise hd hγ₀ hγ₁ hb
      (fun _ ↦ measurable_const) (fun _ _ ↦ by norm_num) (fun _ ↦ tendsto_const_nhds)
      hmeas_s hmeas_t hbd_s htend_pt v
    rw [ContinuousWithinAt]
    exact htG.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
      simp only [hs_fun, Set.mem_Ici.mp hs, ↓reduceIte, guoGammaWith_one])
  simp only [guoPdeRhs_apply, guoGammaWith_one]
  exact ((htr.neg).sub hL).add hG

theorem exists_global_sym_boltzmann_candidate {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ δN CN lamStar : ℝ, 0 < δN ∧ 1 ≤ CN ∧ 0 < lamStar ∧
      ∀ {h₀ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsVillaniGuoInitialPerturbation N δN h₀ →
        ∃ h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ,
          h 0 = h₀ ∧
          (∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v, |h t x v| ≤ M) ∧
          (∀ x₀, DifferentiableOn ℝ
            (fun (⟨t, u, v⟩ :
                ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
              h t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ)) ∧
          (∀ t ≥ 0, ∀ x₀, ContDiff ℝ N
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              h t (x₀ + toUnitAddTorus p.1) p.2)) ∧
          (∀ t ≥ 0, ∀ x v,
            Integrable (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b))
              (maxwellianPerturbation (h t) x) v) (volume.prod (sphereSurfaceMeasure d)) ∧
            Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b))
              (maxwellianPerturbation (h t) x) v) volume) ∧
          (∀ t ≥ 0, ∀ x v,
            derivWithin (fun s ↦ maxwellianPerturbation (h s) x v) (Set.Ici 0) t +
              torusFDeriv (fun y ↦ maxwellianPerturbation (h t) y v) x v =
            boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b))
              (maxwellianPerturbation (h t) x) v) ∧
          (∀ t ≥ 0,
            phaseSobolevENorm N (h t) ≤
              ENNReal.ofReal (CN * Real.exp (-lamStar * t)) * phaseSobolevENorm N h₀ ∧
            phaseSobolevNorm N (h t) ≤
              CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀) := by
  let m : ℕ := N + d + 5
  obtain ⟨δN, C₀, C₁, lam₀, hδN, hC₀, _hC₁, hlam₀, hseq_ex⟩ :=
    exists_approx_boltzmann_seq hd hN hγ₀ hγ₁ hb (m := m) (by omega)
  let CN : ℝ := max 1 (Real.sqrt (((phaseMultiIndices d N).card : ℝ) * C₀))
  let lamStar : ℝ := lam₀ / 2
  refine ⟨δN, CN, lamStar, hδN, le_max_left _ _, half_pos hlam₀, fun {h₀} hh₀ ↦ ?_⟩
  obtain ⟨B_m, h0S, hSeq, hBm_nn, hSeq0, h_sol, h_decay, _h_nu, h_bm,
    _h0_diff, h0_norm, h0_pt⟩ := hseq_ex hh₀
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR : ∀ n, 0 < R n := fun n ↦ by positivity
  obtain ⟨M_inf, hM_nn, hM_bd⟩ := exists_unif_phasePartialDeriv_bound (m := N + 3)
    (fun n t ht ↦ (h_sol n t ht).smooth t ⟨ht, le_rfl⟩)
    (fun n t ht k ↦ (h_sol n t ht).enorm_fin t ⟨ht, le_rfl⟩ k)
    hBm_nn (fun n t ht ↦ by
      simpa [show N + 3 + (d + 2) = m by omega] using h_bm n t ht)
  obtain ⟨φ, hφ_sm, hφ_cauchy⟩ := exists_unif_cauchy_subseq_phaseDerivs (m := N + 2) hd
    hγ₀ hγ₁ hb hR h_sol hBm_nn (fun n t ht ↦ by
      simpa [show N + 2 + 1 + (d + 2) = m by omega] using h_bm n t ht)
  let hLim : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x v ↦ limUnder atTop (fun n ↦ hSeq (φ n) t x v)
  have hlim_spec : ∀ t ≥ 0,
      IsPhaseSmooth d ((N + 2 : ℕ) : ℕ∞) (hLim t) ∧
      ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ N + 2 →
        ∀ K : ℝ, 0 ≤ K → ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∀ x : UnitAddTorus (Fin d),
            ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (hSeq (φ n) t) x v -
             phasePartialDeriv α β (hLim t) x v| ≤ ε := by
    intro t ht
    obtain ⟨u_lim, hu_sm, hu_tend, hu_unif⟩ :=
      isPhaseSmooth_of_unif_cauchy_on_balls (m := N + 2)
      (fun n ↦ (h_sol (φ n) t ht).smooth t ⟨ht, le_rfl⟩) (by
        intro K α β hord ε hε
        have htK : t ∈ Set.Icc (0 : ℝ) ((Nat.ceil t + K : ℕ) : ℝ) := by
          refine ⟨ht, ?_⟩
          have := Nat.le_ceil t
          have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
          push_cast; linarith
        obtain ⟨N₀, hN₀⟩ := hφ_cauchy (Nat.ceil t + K) α β hord ε hε
        refine ⟨N₀, fun p q hp hq x v hv ↦ ?_⟩
        have hvK : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            ((Nat.ceil t + K : ℕ) : ℝ) :=
          Metric.closedBall_subset_closedBall (by
            have : (0 : ℝ) ≤ Nat.ceil t := Nat.cast_nonneg _
            push_cast; linarith) hv
        exact hN₀ p q hp hq t htK x v hvK)
    have hu_eq : hLim t = u_lim := funext fun x ↦ funext fun v ↦ (hu_tend x v).limUnder_eq
    rw [hu_eq]
    refine ⟨hu_sm, fun α β hord K hK ε hε ↦ ?_⟩
    let K' : ℕ := Nat.ceil K
    obtain ⟨N₀, hN₀⟩ := hu_unif K' α β hord ε hε
    refine ⟨N₀, fun n hn x v hv ↦ hN₀ n hn x v (Metric.closedBall_subset_closedBall
      (Nat.le_ceil K) hv)⟩
  have hlim_sm : ∀ t ≥ 0, IsPhaseSmooth d ((N + 2 : ℕ) : ℕ∞) (hLim t) :=
    fun t ht ↦ (hlim_spec t ht).1
  have hlim_tend : ∀ t ≥ 0, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ N + 2 →
      ∀ x v, Tendsto (fun n ↦ phasePartialDeriv α β (hSeq (φ n) t) x v) atTop
        (𝓝 (phasePartialDeriv α β (hLim t) x v)) := by
    intro t ht α β hord x v
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ :=
      (hlim_spec t ht).2 α β hord ‖v‖ (norm_nonneg v) (ε / 2) (by linarith)
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hN₀ n hn x v (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))).trans_lt
      (by linarith)
  have hlim_bd : ∀ t ≥ 0, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ N + 2 →
      ∀ x v, |phasePartialDeriv α β (hLim t) x v| ≤ M_inf := by
    intro t ht α β hord x v
    exact le_of_tendsto (hlim_tend t ht α β hord x v).abs
      (.of_forall fun n ↦ hM_bd (φ n) t ht α β (by omega) x v)
  have hlim_zero : hLim 0 = h₀ := by
    ext x v
    have ht1 : Tendsto (fun n ↦ hSeq (φ n) 0 x v) atTop (𝓝 (hLim 0 x v)) := by
      simpa only [phasePartialDeriv_zero_zero] using hlim_tend 0 le_rfl 0 0 (by simp) x v
    have ht2 : Tendsto (fun n ↦ hSeq (φ n) 0 x v) atTop (𝓝 (h₀ x v)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₀, hN₀⟩ := h0_pt 0 0 (ε / 2) (by linarith)
      refine ⟨N₀, fun n hn ↦ ?_⟩
      rw [hSeq0 (φ n), Real.dist_eq]
      have hle := hN₀ (φ n) (hn.trans (hφ_sm.id_le n)) x v
      simpa only [phasePartialDeriv_zero_zero] using hle.trans_lt (by linarith)
    exact tendsto_nhds_unique ht1 ht2
  have hconv_joint : ∀ K : ℕ, ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ N + 2 →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ t ∈ Set.Icc (0 : ℝ) K, ∀ x : UnitAddTorus (Fin d),
          ∀ v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K,
            |phasePartialDeriv α β (hSeq (φ n) t) x v -
             phasePartialDeriv α β (hLim t) x v| ≤ ε := by
    intro K α β hord ε hε
    obtain ⟨N₀, hN₀⟩ := hφ_cauchy K α β hord ε hε
    refine ⟨N₀, fun n hn t ht x v hv ↦ ?_⟩
    have htend_q : Tendsto (fun q ↦ |phasePartialDeriv α β (hSeq (φ n) t) x v -
        phasePartialDeriv α β (hSeq (φ q) t) x v|) atTop
        (𝓝 |phasePartialDeriv α β (hSeq (φ n) t) x v -
          phasePartialDeriv α β (hLim t) x v|) :=
      (tendsto_const_nhds.sub (hlim_tend t ht.1 α β hord x v)).abs
    refine le_of_tendsto htend_q ?_
    rw [eventually_atTop]
    exact ⟨N₀, fun q hq ↦ (hN₀ n q hn hq t ht x v hv).le⟩
  have hjoint : ∀ α β : Fin d → ℕ, ∑ i, α i + ∑ i, β i ≤ N + 2 →
      ∀ x₀ : UnitAddTorus (Fin d),
      ContinuousOn
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          phasePartialDeriv α β (hLim q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    joint_continuousOn_of_unif_lim (m := N + 2) hd hγ₀ hγ₁ hb
      (fun n ↦ hR (φ n)) (fun n T hT ↦ h_sol (φ n) T hT) hM_nn
      (fun n t ht α' β' hord' ↦ hM_bd (φ n) t ht α' β' hord') hconv_joint
  have hlim_unif_bd : ∀ t ≥ 0, ∀ x v, |hLim t x v| ≤ M_inf := fun t ht x v ↦ by
    simpa only [phasePartialDeriv_zero_zero] using hlim_bd t ht 0 0 (by simp) x v
  have hint_eq : ∀ t ≥ 0, ∀ x v,
      hLim t x v - h₀ x v =
        ∫ s in (0 : ℝ)..t, guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v := by
    intro t ht x v
    let K : ℕ := Nat.ceil t + Nat.ceil ‖v‖ + 1
    have htK : t ≤ (K : ℝ) := by
      have := Nat.le_ceil t
      have : (0 : ℝ) ≤ Nat.ceil ‖v‖ := Nat.cast_nonneg _
      push_cast [K]; linarith
    have hvK : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have := Nat.le_ceil ‖v‖
      have : (0 : ℝ) ≤ Nat.ceil t := Nat.cast_nonneg _
      push_cast [K]; linarith
    obtain ⟨C_K, hCK_nn, hC_K⟩ := exists_unif_guoPdeRhs_bound_on_ball (m := 0)
      hd hγ₀ hγ₁ hb K M_inf (Nat.cast_nonneg K) hM_nn
    have hrhs_bd : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) t,
        |guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v| ≤ C_K := by
      intro n s hs
      have hsol := h_sol (φ n) t ht
      simpa only [phasePartialDeriv_zero_zero] using hC_K (hR (φ n))
        (hsol.smooth s hs) (hsol.enorm_fin s hs)
        (fun α' β' hord' x' w' ↦ hM_bd (φ n) s hs.1 α' β' (by omega) x' w')
        0 0 (by simp) x v hvK
    have hint_n : ∀ n, ∫ s in (0 : ℝ)..t,
        guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v =
          hSeq (φ n) t x v - hSeq (φ n) 0 x v := by
      intro n
      have hsol := h_sol (φ n) t ht
      have hder : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivWithinAt (fun τ ↦ hSeq (φ n) τ x v)
            (guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v)
            (Set.Icc (0 : ℝ) t) s := by
        intro s hs
        simpa only [phasePartialDeriv_zero_zero] using (hsol.deriv_and_dom 0 0).1 s hs x v
      have hcont_f : ContinuousOn (fun τ ↦ hSeq (φ n) τ x v) (Set.Icc (0 : ℝ) t) :=
        fun s hs ↦ (hder s hs).continuousWithinAt
      have hder_oo : ∀ s ∈ Set.Ioo (0 : ℝ) t,
          HasDerivAt (fun τ ↦ hSeq (φ n) τ x v)
            (guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v) s := fun s hs ↦
        (hder s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have hae_deriv : EqOn (deriv (fun τ ↦ hSeq (φ n) τ x v))
          (fun s ↦ guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v)
          (Set.Ioo (0 : ℝ) t) := fun s hs ↦ (hder_oo s hs).deriv
      have haesm_oo : AEStronglyMeasurable
          (fun s ↦ guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v)
          (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
        refine (measurable_deriv (fun τ ↦ hSeq (φ n) τ x v)).aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hae_deriv hs
      have hint_cc : IntegrableOn
          (fun s ↦ guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v)
          (Set.Icc (0 : ℝ) t) volume := by
        rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
        refine Integrable.of_bound haesm_oo C_K ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs]
        exact hrhs_bd n s (Ioo_subset_Icc_self hs)
      have hint_iv : IntervalIntegrable
          (fun s ↦ guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hint_cc
      rw [← uIcc_of_le ht] at hcont_f
      exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_f
        (fun s hs ↦ (hder_oo s
          (by simpa [min_eq_left ht, max_eq_right ht] using hs)).hasDerivWithinAt)
        hint_iv
    have hR_tend : Tendsto (fun n ↦ R (φ n)) atTop atTop := by
      have hφ_tend : Tendsto (fun n ↦ (φ n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_sm.tendsto_atTop
      exact hφ_tend.atTop_add tendsto_const_nhds
    have htend_rhs : ∀ s ∈ Set.Icc (0 : ℝ) t,
        Tendsto (fun n ↦ guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v) atTop
          (𝓝 (guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v)) := by
      intro s hs
      have htr : Tendsto (fun n ↦ transportOp (hSeq (φ n) s) x v) atTop
          (𝓝 (transportOp (hLim s) x v)) := by
        simp only [transportOp_def]
        refine tendsto_finset_sum_add _ fun i _ ↦ tendsto_const_nhds.mul ?_
        simpa only [← phasePartialDeriv_single_left] using
          hlim_tend s hs.1 (Pi.single i 1) 0 (by simp) x v
      have hmeas_n : ∀ n, Measurable (hSeq (φ n) s x) := fun n ↦
        (((h_sol (φ n) s hs.1).smooth s ⟨hs.1, le_rfl⟩).continuous.comp
          (continuous_const.prodMk continuous_id)).measurable
      have hmeas_lim : Measurable (hLim s x) :=
        ((hlim_sm s hs.1).continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hbd_n : ∀ n w, |hSeq (φ n) s x w| ≤ M_inf := fun n w ↦ by
        simpa only [phasePartialDeriv_zero_zero] using hM_bd (φ n) s hs.1 0 0 (by simp) x w
      have htend_n : ∀ w, Tendsto (fun n ↦ hSeq (φ n) s x w) atTop (𝓝 (hLim s x w)) :=
        fun w ↦ by
          simpa only [phasePartialDeriv_zero_zero] using hlim_tend s hs.1 0 0 (by simp) x w
      have hL := tendsto_guoLinearL_of_pointwise hd hγ₀ hγ₁ hb
        hmeas_n hmeas_lim hbd_n htend_n v
      have hG := tendsto_guoGammaWith_of_pointwise hd hγ₀ hγ₁ hb
        (fun n ↦ measurable_thetaR γ (R (φ n)))
        (fun n z ↦ by
          rw [abs_of_nonneg (thetaR_nonneg γ (R (φ n)) z)]
          exact thetaR_le_one hγ₀ (R (φ n)) z)
        (tendsto_thetaR_atTop_one hR_tend) hmeas_n hmeas_lim hbd_n htend_n v
      simp only [guoPdeRhs_apply, guoGammaWith_one]
      exact ((htr.neg).sub hL).add hG
    have hint_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t,
        guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C_K)
        (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_) intervalIntegrable_const ?_
      · have hsol := h_sol (φ n) t ht
        have hder_oo : ∀ s ∈ Set.Ioo (0 : ℝ) t,
            HasDerivAt (fun τ ↦ hSeq (φ n) τ x v)
              (guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v) s := fun s hs ↦
          ((by simpa only [phasePartialDeriv_zero_zero] using
            (hsol.deriv_and_dom 0 0).1 s (Ioo_subset_Icc_self hs) x v :
            HasDerivWithinAt _ _ (Set.Icc 0 t) s)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
        have haesm_oo : AEStronglyMeasurable
            (fun s ↦ guoPdeRhs d γ b (thetaR γ (R (φ n))) (hSeq (φ n) s) x v)
            (volume.restrict (Set.Ioo (0 : ℝ) t)) := by
          refine (measurable_deriv (fun τ ↦ hSeq (φ n) τ x v)).aestronglyMeasurable.congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (hder_oo s hs).deriv
        rw [uIoc_of_le ht, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        exact haesm_oo
      · rw [uIoc_of_le ht]
        refine .of_forall fun s hs ↦ ?_
        rw [Real.norm_eq_abs]
        exact hrhs_bd n s (Ioc_subset_Icc_self hs)
      · rw [uIoc_of_le ht]
        refine .of_forall fun s hs ↦ ?_
        exact htend_rhs s (Ioc_subset_Icc_self hs)
    have hdiff_tend : Tendsto (fun n ↦ hSeq (φ n) t x v - hSeq (φ n) 0 x v) atTop
        (𝓝 (hLim t x v - h₀ x v)) := by
      have ht1 : Tendsto (fun n ↦ hSeq (φ n) t x v) atTop (𝓝 (hLim t x v)) := by
        simpa only [phasePartialDeriv_zero_zero] using hlim_tend t ht 0 0 (by simp) x v
      have ht0 : Tendsto (fun n ↦ hSeq (φ n) 0 x v) atTop (𝓝 (h₀ x v)) := by
        rw [← hlim_zero]
        simpa only [phasePartialDeriv_zero_zero] using hlim_tend 0 le_rfl 0 0 (by simp) x v
      exact ht1.sub ht0
    simp_rw [hint_n] at hint_lim
    exact tendsto_nhds_unique hdiff_tend hint_lim
  have hdt_lim : ∀ t ≥ 0, ∀ x v,
      HasDerivWithinAt (fun s ↦ hLim s x v)
        (guoPdeRhs d γ b (fun _ ↦ 1) (hLim t) x v) (Set.Ici 0) t := by
    intro t ht x v
    have hcont_rhs : ContinuousOn (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v)
        (Set.Ici 0) := fun s hs ↦
      continuousWithinAt_guoPdeRhs_of_joint hd hγ₀ hγ₁ hb (by omega)
        hlim_sm hlim_unif_bd hjoint hs x v
    have hftc_int : HasDerivWithinAt
        (fun s ↦ h₀ x v + ∫ τ in (0 : ℝ)..s, guoPdeRhs d γ b (fun _ ↦ 1) (hLim τ) x v)
        (guoPdeRhs d γ b (fun _ ↦ 1) (hLim t) x v) (Set.Ici 0) t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · have hi0 : IntervalIntegrable (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v)
            volume 0 0 := IntervalIntegrable.refl
        have hsm : StronglyMeasurableAtFilter
            (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v) (𝓝[>] 0) volume :=
          (hcont_rhs.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
            (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
        have hcw : ContinuousWithinAt
            (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v) (Set.Ioi 0) 0 :=
          (hcont_rhs 0 le_rfl).mono Set.Ioi_subset_Ici_self
        exact (intervalIntegral.integral_hasDerivWithinAt_right hi0 hsm hcw).const_add (h₀ x v)
      · have hi : IntervalIntegrable (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v)
            volume 0 t :=
          (hcont_rhs.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
        have hsm : StronglyMeasurableAtFilter
            (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v) (𝓝 t) volume :=
          (hcont_rhs.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter
            isOpen_Ioi t ht_pos
        have hca : ContinuousAt (fun s ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim s) x v) t :=
          (hcont_rhs t ht).continuousAt (Ici_mem_nhds ht_pos)
        exact ((intervalIntegral.integral_hasDerivAt_right hi hsm hca).const_add
          (h₀ x v)).hasDerivWithinAt
    refine hftc_int.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun s hs ↦ ?_) ?_
    · dsimp only
      rw [← hint_eq s hs x v]; ring
    · rw [← hint_eq t ht x v]; ring
  have hdiff_joint : ∀ x₀, DifferentiableOn ℝ
      (fun (⟨t, u, v⟩ : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        hLim t (x₀ + toUnitAddTorus u) v) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    intro x₀
    let F : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q ↦ hLim q.1 (x₀ + toUnitAddTorus q.2.1) q.2.2
    let Dp : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
        ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) :=
      fun q ↦ fderiv ℝ (fun p ↦ hLim q.1 (x₀ + toUnitAddTorus p.1) p.2) q.2
    let Dt : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun q ↦ guoPdeRhs d γ b (fun _ ↦ 1) (hLim q.1) (x₀ + toUnitAddTorus q.2.1) q.2.2
    have hp : ∀ t ≥ 0, ∀ p, HasFDerivAt (fun q ↦ F (t, q)) (Dp (t, p)) p := fun t ht p ↦
      ((hlim_sm t ht x₀).differentiable (by simp) p).hasFDerivAt
    have hp_cont : ContinuousOn Dp (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
      have heq : EqOn Dp (fun q ↦
          ∑ i : Fin d, phasePartialDeriv (Pi.single i 1) 0 (hLim q.1)
              (x₀ + toUnitAddTorus q.2.1) q.2.2 • phaseLiftTorusProj d i +
          ∑ j : Fin d, phasePartialDeriv 0 (Pi.single j 1) (hLim q.1)
              (x₀ + toUnitAddTorus q.2.1) q.2.2 • phaseLiftVelProj d j)
          (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
        rintro ⟨t, p⟩ ⟨ht, _⟩
        have hf := fderiv_phaseLift_eq_sum
          ((hlim_sm t ht).of_le (by exact_mod_cast (by omega : 1 ≤ N + 2))) x₀ p
        simp only [phasePartialDeriv_single_left, phasePartialDeriv_single_right]
        exact hf
      refine ContinuousOn.congr ?_ heq
      refine ContinuousOn.add
        (continuousOn_finset_sum_add _ fun i _ ↦
          (hjoint (Pi.single i 1) 0 (by simp) x₀).smul continuousOn_const)
        (continuousOn_finset_sum_add _ fun j _ ↦
          (hjoint 0 (Pi.single j 1) (by simp) x₀).smul continuousOn_const)
    exact differentiableOn_Ici_prod_of_partial (F := F) (Dt := Dt) hp hp_cont
      fun t ht ⟨u, v⟩ ↦ hdt_lim t ht (x₀ + toUnitAddTorus u) v
  have hcol : ∀ t ≥ 0, ∀ x v,
      Integrable (boltzmannGainInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b))
        (maxwellianPerturbation (hLim t) x) v) (volume.prod (sphereSurfaceMeasure d)) ∧
      Integrable (boltzmannLossInnerIntegrand (gradCutoffKernel γ (symCutoffProfile b))
        (maxwellianPerturbation (hLim t) x) v) volume ∧
      boltzmannCollisionOp (gradCutoffKernel γ (symCutoffProfile b))
        (maxwellianPerturbation (hLim t) x) v =
        Real.sqrt (standardMaxwellian d v) *
          (-guoLinearL d γ b (hLim t x) v + guoGamma d γ b (hLim t x) (hLim t x) v) := by
    intro t ht x v
    have hm : Measurable (hLim t x) :=
      ((hlim_sm t ht).continuous.comp (continuous_const.prodMk continuous_id)).measurable
    exact boltzmannCollisionOp_maxwellianPerturbation_eq hd hγ₀ hγ₁ hb hm
      (fun w ↦ hlim_unif_bd t ht x w) v
  refine ⟨hLim, hlim_zero, fun T _ ↦ ⟨M_inf, fun t ht x v ↦ hlim_unif_bd t ht.1 x v⟩,
    hdiff_joint,
    fun t ht x₀ ↦ ((hlim_sm t ht).of_le (by exact_mod_cast (by omega : N ≤ N + 2))) x₀,
    fun t ht x v ↦ ⟨(hcol t ht x v).1, (hcol t ht x v).2.1⟩,
    fun t ht x v ↦ ?_, fun t ht ↦ ?_⟩
  · have hdt_f : HasDerivWithinAt (fun s ↦ maxwellianPerturbation (hLim s) x v)
        (Real.sqrt (standardMaxwellian d v) *
          guoPdeRhs d γ b (fun _ ↦ 1) (hLim t) x v) (Set.Ici 0) t := by
      have heq_f : (fun s ↦ maxwellianPerturbation (hLim s) x v) =
          fun s ↦ standardMaxwellian d v + Real.sqrt (standardMaxwellian d v) * hLim s x v :=
        rfl
      rw [heq_f]
      exact ((hdt_lim t ht x v).const_mul _).const_add _
    have hdt_val : derivWithin (fun s ↦ maxwellianPerturbation (hLim s) x v) (Set.Ici 0) t =
        Real.sqrt (standardMaxwellian d v) * guoPdeRhs d γ b (fun _ ↦ 1) (hLim t) x v :=
      hdt_f.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have htor : torusFDeriv (fun y ↦ maxwellianPerturbation (hLim t) y v) x v =
        Real.sqrt (standardMaxwellian d v) * transportOp (hLim t) x v := by
      have hfd : HasFDerivAt
          (fun u : EuclideanSpace ℝ (Fin d) ↦ maxwellianPerturbation (hLim t)
            (x + toUnitAddTorus u) v)
          ((Real.sqrt (standardMaxwellian d v)) •
            (fderiv ℝ (fun u ↦ hLim t (x + toUnitAddTorus u) v) 0)) 0 := by
        have hc : HasFDerivAt
            (fun u : EuclideanSpace ℝ (Fin d) ↦ hLim t (x + toUnitAddTorus u) v)
            (fderiv ℝ (fun u ↦ hLim t (x + toUnitAddTorus u) v) 0) 0 :=
          (((hlim_sm t ht x).comp (contDiff_id.prodMk contDiff_const)).differentiable
            (by simp) (0 : EuclideanSpace ℝ (Fin d))).hasFDerivAt
        simp_rw [maxwellianPerturbation_apply]
        exact (hc.const_mul (Real.sqrt (standardMaxwellian d v))).const_add (standardMaxwellian d v)
      have htor_h := torusFDeriv_eq_transportOp
        ((hlim_sm t ht).of_le (by exact_mod_cast (by omega : 1 ≤ N + 2))) x v
      rw [torusFDeriv_def] at htor_h ⊢
      rw [hfd.fderiv]
      simp only [smul_apply, smul_eq_mul, htor_h]
    rw [hdt_val, htor, (hcol t ht x v).2.2, guoPdeRhs_apply, guoGammaWith_one]
    ring
  · have hh₀_sm : IsPhaseSmooth d ∞ h₀ := hh₀.2.1
    have hh₀_fin : ∀ k : ℕ, phaseSobolevENorm k h₀ < ⊤ := hh₀.2.2.2.2.2.2.2.2.1
    have hh₀_l2 : ∀ p ∈ phaseMultiIndices d N, Integrable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (phasePartialDeriv p.1 p.2 h₀ q.1 q.2) ^ 2) (volume.prod volume) := fun p hp ↦
      integrable_sq_phasePartialDeriv_of_phaseSobolevENorm_lt_top hh₀_sm.of_infty (hh₀_fin N)
        (mem_phaseMultiIndices.mp hp)
    have hfat := phaseNormSq_lim_le_and_l2 (N := N)
      (fun n ↦ ((h_sol (φ n) t ht).smooth t ⟨ht, le_rfl⟩).of_infty)
      (fun n p _ ↦ (h_sol (φ n) t ht).integrable_sq ⟨ht, le_rfl⟩ p.1 p.2)
      ((hlim_sm t ht).of_le (by exact_mod_cast (by omega : N ≤ N + 2)))
      (fun α β hord x v ↦ hlim_tend t ht α β (by omega) x v)
      (B_n := fun n ↦ C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N (h0S (φ n)))
      (B := C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N h₀)
      (mul_nonneg (by positivity) (phaseNormSq_nonneg d N h₀))
      (fun n ↦ h_decay (φ n) t ht)
      (tendsto_const_nhds.mul ((h0_norm N).comp hφ_sm.tendsto_atTop))
    have hsm_N : IsPhaseSmooth d N (hLim t) :=
      (hlim_sm t ht).of_le (by exact_mod_cast (by omega : N ≤ N + 2))
    have hsob_lim := (phaseNormSq_le_phaseSobolevNorm_sq hsm_N hfat.1).2
    have hsob_init := (phaseNormSq_le_phaseSobolevNorm_sq hh₀_sm.of_infty hh₀_l2).1
    have hsqrt_le : phaseSobolevNorm N (hLim t) ≤
        CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀ := by
      have hexp_sq : Real.exp (-lam₀ * t) = (Real.exp (-lamStar * t)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1; dsimp [lamStar]; ring
      calc phaseSobolevNorm N (hLim t)
          ≤ Real.sqrt (((phaseMultiIndices d N).card : ℝ) * phaseNormSq d N (hLim t)) :=
            hsob_lim
        _ ≤ Real.sqrt (((phaseMultiIndices d N).card : ℝ) *
              (C₀ * Real.exp (-lam₀ * t) * phaseNormSq d N h₀)) := by
            gcongr; exact hfat.2
        _ ≤ Real.sqrt (((phaseMultiIndices d N).card : ℝ) *
              (C₀ * (Real.exp (-lamStar * t)) ^ 2 * (phaseSobolevNorm N h₀) ^ 2)) := by
            rw [hexp_sq]
            gcongr
        _ = Real.sqrt (((phaseMultiIndices d N).card : ℝ) * C₀) *
              Real.exp (-lamStar * t) * phaseSobolevNorm N h₀ := by
            have h1 : ((phaseMultiIndices d N).card : ℝ) *
                (C₀ * (Real.exp (-lamStar * t)) ^ 2 * (phaseSobolevNorm N h₀) ^ 2) =
                (((phaseMultiIndices d N).card : ℝ) * C₀) *
                  (Real.exp (-lamStar * t) * phaseSobolevNorm N h₀) ^ 2 := by ring
            rw [h1, Real.sqrt_mul (by positivity),
              Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (phaseSobolevNorm_nonneg N h₀))]
            ring
        _ ≤ CN * Real.exp (-lamStar * t) * phaseSobolevNorm N h₀ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
              (phaseSobolevNorm_nonneg N h₀)
    refine ⟨?_, hsqrt_le⟩
    have hfin_lim : phaseSobolevENorm N (hLim t) < ⊤ :=
      phaseSobolevENorm_lt_top_of_l2 hsm_N hfat.1
    rw [← ENNReal.ofReal_toReal hfin_lim.ne, ← ENNReal.ofReal_toReal (hh₀_fin N).ne,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hsqrt_le

end GlobalSymCandidate

end MeasureTheory
