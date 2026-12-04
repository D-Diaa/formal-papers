module

public import PaperLib.Analysis.FractionalEvolution.SubdiffusionKernel

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Temporal Regularity Dichotomy for Scalar Weak Caputo Subdiffusion Solutions

Develops the sharp $\gamma = 1 / 2$ temporal continuity and $L^\infty$ regularity dichotomy for the
scalar subdiffusion Duhamel solution `FractionalEvolution.scalarSubdiffusionSol` with $L^2(0, T)$
or $L^\infty(0, T)$ forcing.

## Main results

- `PaperLib.FractionalEvolution.continuousOn_scalarSubdiffusionSol_of_memLp_top`: continuity on
  $[0, T]$ for every $0 < \gamma < 1$, $\lambda \ge 0$, and $f \in L^\infty(0, T)$.
- `PaperLib.FractionalEvolution.scalarSubdiffusionSol_sq_le_of_half_lt`: uniform
  $\lambda$-independent $L^\infty(0, T)$ quadratic estimate for $1 / 2 < \gamma < 1$ and
  $f \in L^2(0, T)$.
- `PaperLib.FractionalEvolution.continuousOn_scalarSubdiffusionSol_of_half_lt`: continuity upgrade
  on $[0, T]$ for $1 / 2 < \gamma < 1$ and $f \in L^2(0, T)$.
- `PaperLib.FractionalEvolution.exists_memLp_two_not_memLp_top_scalarSubdiffusionSol`: sharp
  failure of $L^\infty(0, T)$ regularity for $0 < \gamma \le 1 / 2$ via an explicit log-power
  $L^2(0, T)$ forcing witness.

## References

- B. Jin, *Fractional Differential Equations: An Approach via Fractional Derivatives*,
  Applied Mathematical Sciences, vol. 206, Springer, 2021, ISBN 978-3-030-76042-7.
- K. Sakamoto and M. Yamamoto, *Initial value/boundary value problems for fractional
  diffusion-wave equations and applications to some inverse problems*, J. Math. Anal. Appl.
  382 (2011), 426--447, DOI 10.1016/j.jmaa.2011.04.058.
-/

public section

open Filter FractionalEvolution MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.FractionalEvolution

private noncomputable def cutoffSourceKernel (γ lam δ u : ℝ) : ℝ :=
  if u ≤ δ then
    δ⁻¹ * max u 0 ^ γ * Real.mittagLeffler γ γ (-lam * max u 0 ^ γ)
  else
    max u δ ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * max u δ ^ γ)

private lemma continuous_cutoffSourceKernel {γ lam δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Continuous (cutoffSourceKernel γ lam δ) := by
  unfold cutoffSourceKernel
  have hc1 : Continuous (fun u : ℝ ↦
      δ⁻¹ * max u 0 ^ γ * Real.mittagLeffler γ γ (-lam * max u 0 ^ γ)) :=
    (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr hγ.le)).mul ((Real.contDiff_mittagLeffler hγ γ).continuous.comp
        (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
          fun _ ↦ Or.inr hγ.le)))
  have hc2 : Continuous (fun u : ℝ ↦
      max u δ ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * max u δ ^ γ)) :=
    ((continuous_id.max continuous_const).rpow_const
      fun u ↦ Or.inl (lt_of_lt_of_le hδ (le_max_right u δ)).ne').mul
      ((Real.contDiff_mittagLeffler hγ γ).continuous.comp
        (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
          fun u ↦ Or.inl (lt_of_lt_of_le hδ (le_max_right u δ)).ne')))
  refine Continuous.if_le hc1 hc2 continuous_id continuous_const fun u hu ↦ ?_
  subst hu
  rw [max_eq_left hδ.le, max_self,
    show u⁻¹ * u ^ γ = u ^ (γ - 1) by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hδ, show -1 + γ = γ - 1 by ring]]

private lemma cutoffSourceKernel_props {γ lam δ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hδ : 0 < δ) :
    (∀ u ≤ 0, cutoffSourceKernel γ lam δ u = 0) ∧
    (∀ u ≥ δ, cutoffSourceKernel γ lam δ u = subdiffusionSourceKernel γ lam u) ∧
    (∀ u : ℝ, |cutoffSourceKernel γ lam δ u| ≤ δ ^ (γ - 1) / Real.Gamma γ) ∧
    (∀ u : ℝ, 0 ≤ subdiffusionSourceKernel γ lam u - cutoffSourceKernel γ lam δ u) ∧
    (∀ u ∈ Ioo 0 δ,
      subdiffusionSourceKernel γ lam u - cutoffSourceKernel γ lam δ u ≤
        u ^ (γ - 1) / Real.Gamma γ) := by
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun u ↦ ?_, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · unfold cutoffSourceKernel
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hu.trans hδ.le) h, max_eq_right hu,
      Real.zero_rpow hγ0.ne', mul_zero, zero_mul]
  · unfold cutoffSourceKernel
    by_cases heq : u ≤ δ
    · have hu_eq : u = δ := le_antisymm heq hu
      subst hu_eq
      rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, max_eq_left hδ.le,
        subdiffusionSourceKernel_of_pos hδ,
        show u⁻¹ * u ^ γ = u ^ (γ - 1) by
          rw [← Real.rpow_neg_one u, ← Real.rpow_add hδ, show -1 + γ = γ - 1 by ring]]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h heq, max_eq_left hu,
        subdiffusionSourceKernel_of_pos (hδ.trans_le hu)]
  · unfold cutoffSourceKernel
    by_cases huδ : u ≤ δ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd huδ h]
      by_cases hu0 : u ≤ 0
      · rw [max_eq_right hu0, Real.zero_rpow hγ0.ne', mul_zero, zero_mul, abs_zero]
        positivity
      · push Not at hu0
        rw [max_eq_left hu0.le]
        have hnn : 0 ≤ δ⁻¹ * u ^ γ * Real.mittagLeffler γ γ (-lam * u ^ γ) :=
          mul_nonneg (by positivity)
            (mittagLeffler_same_nonneg_of_nonpos hγ0 hγ1
              (by nlinarith [Real.rpow_pos_of_pos hu0 γ]))
        rw [abs_of_nonneg hnn]
        calc δ⁻¹ * u ^ γ * Real.mittagLeffler γ γ (-lam * u ^ γ)
            ≤ δ⁻¹ * δ ^ γ * (Real.Gamma γ)⁻¹ := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hu0.le huδ hγ0.le) (inv_nonneg.mpr hδ.le))
                (mittagLeffler_same_le_inv_gamma_of_nonpos hγ0 hγ1
                  (by nlinarith [Real.rpow_pos_of_pos hu0 γ]))
                (mittagLeffler_same_nonneg_of_nonpos hγ0 hγ1
                  (by nlinarith [Real.rpow_pos_of_pos hu0 γ])) (by positivity)
          _ = δ ^ (γ - 1) / Real.Gamma γ := by
              rw [← Real.rpow_neg_one δ, ← Real.rpow_add hδ, show -1 + γ = γ - 1 by ring,
                div_eq_mul_inv]
    · push Not at huδ
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huδ.not_ge, max_eq_left huδ.le]
      have hnn := subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam u
      rw [← subdiffusionSourceKernel_of_pos (hδ.trans huδ), abs_of_nonneg hnn]
      calc subdiffusionSourceKernel γ lam u
          ≤ u ^ (γ - 1) / Real.Gamma γ :=
            subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam (hδ.trans huδ)
        _ ≤ δ ^ (γ - 1) / Real.Gamma γ := by
            refine div_le_div_of_nonneg_right ?_ hGγ.le
            exact Real.rpow_le_rpow_of_nonpos hδ huδ.le (by linarith)
  · by_cases hu0 : u ≤ 0
    · unfold cutoffSourceKernel
      rw [subdiffusionSourceKernel_of_nonpos hu0,
        ite_eq_left_iff.mpr fun h ↦ absurd (hu0.trans hδ.le) h, max_eq_right hu0,
        Real.zero_rpow hγ0.ne', mul_zero, zero_mul, sub_self]
    · push Not at hu0
      by_cases huδ : u ≤ δ
      · unfold cutoffSourceKernel
        rw [ite_eq_left_iff.mpr fun h ↦ absurd huδ h, max_eq_left hu0.le,
          subdiffusionSourceKernel_of_pos hu0]
        have hpow : δ⁻¹ * u ^ γ = (u / δ) * u ^ (γ - 1) := by
          rw [div_eq_mul_inv, mul_comm u δ⁻¹, mul_assoc, ← Real.rpow_one_add' hu0.le (by linarith),
            show 1 + (γ - 1) = γ by ring]
        rw [hpow, show u ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * u ^ γ) -
          u / δ * u ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * u ^ γ) =
          (1 - u / δ) * (u ^ (γ - 1) * Real.mittagLeffler γ γ (-lam * u ^ γ)) by ring]
        exact mul_nonneg (sub_nonneg.mpr ((div_le_one hδ).mpr huδ))
          (by simpa [subdiffusionSourceKernel_of_pos hu0] using
            subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam u)
      · push Not at huδ
        unfold cutoffSourceKernel
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h huδ.not_ge, max_eq_left huδ.le,
          subdiffusionSourceKernel_of_pos hu0, sub_self]
  · unfold cutoffSourceKernel
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu.2.le h, max_eq_left hu.1.le]
    have hnn : 0 ≤ δ⁻¹ * u ^ γ * Real.mittagLeffler γ γ (-lam * u ^ γ) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (Real.rpow_nonneg hu.1.le _))
        (mittagLeffler_same_nonneg_of_nonpos hγ0 hγ1
          (by nlinarith [Real.rpow_pos_of_pos hu.1 γ]))
    exact (sub_le_self _ hnn).trans (subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam hu.1)

private lemma continuous_integral_cutoffSourceKernel {γ lam δ T : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hf_L1 : IntegrableOn f (Ioo 0 T)) :
    Continuous (fun t : ℝ ↦ ∫ s in Ioo 0 T, cutoffSourceKernel γ lam δ (t - s) * f s) := by
  let C : ℝ := δ ^ (γ - 1) / Real.Gamma γ
  have hbdd := (cutoffSourceKernel_props hγ0 hγ1 hlam hδ).2.2.1
  refine continuous_of_dominated (bound := fun s ↦ C * ‖f s‖) ?_ ?_ (hf_L1.norm.const_mul C) ?_
  · intro t
    exact (((continuous_cutoffSourceKernel hγ0 hδ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf_L1.aestronglyMeasurable)
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (f s)]
    exact mul_le_mul_of_nonneg_right (hbdd (t - s)) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
    exact ((continuous_cutoffSourceKernel hγ0 hδ).comp
      (continuous_id.sub continuous_const)).mul continuous_const

private lemma cutoff_integral_eq_Ioo {γ lam δ T t : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hδ : 0 < δ)
    (hf_L1 : IntegrableOn f (Ioo 0 T)) (ht : t ∈ Icc 0 T) :
    ∫ s in Ioo 0 T, cutoffSourceKernel γ lam δ (t - s) * f s =
      ∫ s in Ioo 0 t, cutoffSourceKernel γ lam δ (t - s) * f s := by
  have h0 := (cutoffSourceKernel_props hγ0 hγ1 hlam hδ).1
  have hbdd := (cutoffSourceKernel_props hγ0 hγ1 hlam hδ).2.2.1
  rcases eq_or_lt_of_le ht.1 with rfl | _
  · simp only [Ioo_self, setIntegral_empty]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [h0 (0 - s) (by linarith [hs.1]), zero_mul]
  · have hsplit : Ioo 0 T = Ioo 0 t ∪ (Icc t T ∩ Ioo 0 T) := by
      ext s; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Icc]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_or_ge s t with hst | hst
        · exact Or.inl ⟨h1, hst⟩
        · exact Or.inr ⟨⟨hst, h2.le⟩, ⟨h1, h2⟩⟩
      · rintro (⟨h1, hst⟩ | ⟨_, h1, h2⟩)
        · exact ⟨h1, hst.trans_le ht.2⟩
        · exact ⟨h1, h2⟩
    have hdisj : Disjoint (Ioo 0 t) (Icc t T ∩ Ioo 0 T) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs1.2.not_ge hs2.1.1
    have hint_all : IntegrableOn (fun s ↦ cutoffSourceKernel γ lam δ (t - s) * f s) (Ioo 0 T) := by
      refine (hf_L1.norm.const_mul (δ ^ (γ - 1) / Real.Gamma γ)).mono'
        (((continuous_cutoffSourceKernel hγ0 hδ).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hf_L1.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (f s)]
      exact mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _)
    rw [hsplit, setIntegral_union hdisj (measurableSet_Icc.inter measurableSet_Ioo)
      (hint_all.mono_set (Ioo_subset_Ioo_right ht.2)) (hint_all.mono_set inter_subset_right)]
    have hzero : ∫ s in Icc t T ∩ Ioo 0 T, cutoffSourceKernel γ lam δ (t - s) * f s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [h0 (t - s) (by linarith [hs.1.1]), zero_mul]
    rw [hzero, add_zero]

private lemma integrableOn_subLeft_Ioo {t : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 t)) :
    IntegrableOn (fun s ↦ g (t - s)) (Ioo 0 t) := by
  have hemb := (Homeomorph.subLeft t).isClosedEmbedding.measurableEmbedding
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  have hmp := (volume.measurePreserving_sub_left t).restrict_preimage_emb hemb (Ioo 0 t)
  rw [hpre] at hmp
  exact (hmp.integrable_comp_emb hemb).mpr hg

private lemma setIntegral_subLeft_Ioo {t : ℝ} (g : ℝ → ℝ) :
    ∫ s in Ioo 0 t, g (t - s) = ∫ u in Ioo 0 t, g u := by
  have hemb := (Homeomorph.subLeft t).isClosedEmbedding.measurableEmbedding
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
      constructor <;> linarith
  have hcov := (volume.measurePreserving_sub_left t).setIntegral_preimage_emb hemb g (Ioo 0 t)
  rw [hpre] at hcov
  exact hcov

private lemma memLp_two_kernel_subLeft {γ t : ℝ} (hγ_half : 1 / 2 < γ) (ht : 0 ≤ t) :
    MemLp (fun s ↦ (t - s) ^ (γ - 1) / Real.Gamma γ) 2 (volume.restrict (Ioo 0 t)) := by
  have hivl : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * (γ - 1))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_u : IntegrableOn (fun u : ℝ ↦ (u ^ (γ - 1) / Real.Gamma γ) ^ 2) (Ioo 0 t) := by
    refine IntegrableOn.congr_fun
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hivl).div_const
        (Real.Gamma γ ^ 2)) (fun u hu ↦ ?_) measurableSet_Ioo
    rw [div_pow, ← Real.rpow_two (u ^ (γ - 1)), ← Real.rpow_mul hu.1.le, mul_comm]
  have hint_s : IntegrableOn (fun s ↦ ‖(t - s) ^ (γ - 1) / Real.Gamma γ‖ ^ 2) (Ioo 0 t) := by
    have heq : (fun s ↦ ‖(t - s) ^ (γ - 1) / Real.Gamma γ‖ ^ 2) =
        fun s ↦ ((t - s) ^ (γ - 1) / Real.Gamma γ) ^ 2 := by
      ext s; simp only [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact integrableOn_subLeft_Ioo hint_u
  exact (memLp_two_iff_integrable_sq_norm
    ((((measurable_const.sub measurable_id).pow_const _).div_const _).aestronglyMeasurable)).mpr
    hint_s

/-- **Continuity under $L^\infty(0, T)$ forcing**: for every $0 < \gamma < 1$, $\lambda \ge 0$,
$T \ge 0$, $w_0 \in \mathbb{R}$, and $f \in L^\infty(0, T)$, `scalarSubdiffusionSol γ lam w₀ f` is
continuous on $[0, T]$. -/
theorem continuousOn_scalarSubdiffusionSol_of_memLp_top {γ lam w₀ T : ℝ} {f : ℝ → ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    ContinuousOn (scalarSubdiffusionSol γ lam w₀ f) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | _
  · rw [Icc_self]; exact continuousOn_singleton _ _
  have hG1 : 0 < Real.Gamma (γ + 1) := Real.Gamma_pos_of_pos (by linarith)
  refine ((continuous_const.mul (continuous_subdiffusionHomKernel hγ0 lam)).continuousOn).add ?_
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  have hf_L1 : IntegrableOn f (Ioo 0 T) := by
    have : Fact (μT univ < ⊤) := ⟨by simp [μT, Real.volume_Ioo]⟩
    exact (hf.mono_exponent le_top).integrable le_rfl
  let M : ℝ := (eLpNorm f ⊤ μT).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hae_M : ∀ᵐ s ∂μT, |f s| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μT)] with s hs
    have hfin : eLpNorm f ⊤ μT ≠ ⊤ := hf.ne
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at hfin
    have hM_eq : M = (eLpNormEssSup f μT).toReal := by
      dsimp only [M]; rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    rw [hM_eq]
    simpa [Real.eNorm_eq_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin hs
  let u_s : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let δ : ℝ := (ε / 4 * Real.Gamma (γ + 1) / (M + 1)) ^ (1 / γ)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ_pow : δ ^ γ = ε / 4 * Real.Gamma (γ + 1) / (M + 1) := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ0.ne', Real.rpow_one]
  let u_δ : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 T, cutoffSourceKernel γ lam δ (t - s) * f s
  have herr : ∀ t ∈ Icc 0 T, |u_s t - u_δ t| ≤ ε / 4 := by
    intro t ht
    obtain ⟨_, hge, hbdd, hdiff_nn, hdiff_le⟩ := cutoffSourceKernel_props hγ0 hγ1 hlam hδ
    have huδ_eq := cutoff_integral_eq_Ioo hγ0 hγ1 hlam hδ hf_L1 ht
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · dsimp only [u_s, u_δ]
      rw [huδ_eq]; simp; linarith
    · have hsub_t : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
      have hsrc_int : IntegrableOn (fun s ↦ subdiffusionSourceKernel γ lam (t - s) * f s)
          (Ioo 0 t) := by
        have hivl : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 t :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hker_int : IntegrableOn (fun s ↦ (t - s) ^ (γ - 1) / Real.Gamma γ * M)
            (Ioo 0 t) := by
          have h1 : IntegrableOn (fun u ↦ u ^ (γ - 1) / Real.Gamma γ * M) (Ioo 0 t) :=
            (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mp hivl).div_const _).mul_const
              M
          exact integrableOn_subLeft_Ioo h1
        refine hker_int.mono' (((measurable_subdiffusionSourceKernel hγ0 lam).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (hf_L1.aestronglyMeasurable.mono_set hsub_t)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset hsub_t hae_M] with s hs hsM
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _)]
        exact mul_le_mul (subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam
          (sub_pos.mpr hs.2)) hsM (abs_nonneg _)
          (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) (Real.Gamma_pos_of_pos hγ0).le)
      have hcut_int : IntegrableOn (fun s ↦ cutoffSourceKernel γ lam δ (t - s) * f s)
          (Ioo 0 t) := by
        refine ((hf_L1.mono_set hsub_t).norm.const_mul (δ ^ (γ - 1) / Real.Gamma γ)).mono'
          (((continuous_cutoffSourceKernel hγ0 hδ).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (hf_L1.aestronglyMeasurable.mono_set hsub_t)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (f s)]
        exact mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _)
      dsimp only [u_s, u_δ]
      rw [huδ_eq, ← integral_sub hsrc_int hcut_int]
      let r : ℝ → ℝ := fun u ↦ if u ∈ Ioo 0 δ then (u ^ (γ - 1) / Real.Gamma γ) * M else 0
      have hr_int : IntegrableOn r (Ioo 0 (max t δ)) := by
        have hivl : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume 0 δ :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have h1 : IntegrableOn (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) * M) (Ioo 0 δ) :=
          (((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp hivl).div_const _).mul_const M
        have h1_ind : Integrable
            ((Ioo 0 δ).indicator fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) * M) volume :=
          (integrable_indicator_iff measurableSet_Ioo).mpr h1
        exact (h1_ind.integrableOn (s := Ioo 0 (max t δ))).congr_fun
          (fun u _ ↦ by simp [r, indicator]) measurableSet_Ioo
      have hdiff_int : IntegrableOn (fun s ↦ |(subdiffusionSourceKernel γ lam (t - s) -
          cutoffSourceKernel γ lam δ (t - s)) * f s|) (Ioo 0 t) :=
        IntegrableOn.congr_fun (hsrc_int.sub hcut_int).norm (fun s _ ↦ by
          simp only [Pi.sub_apply, Real.norm_eq_abs, sub_mul]) measurableSet_Ioo
      calc |∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
              cutoffSourceKernel γ lam δ (t - s) * f s)|
          ≤ ∫ s in Ioo 0 t, |(subdiffusionSourceKernel γ lam (t - s) -
              cutoffSourceKernel γ lam δ (t - s)) * f s| := by
            simpa only [Real.norm_eq_abs, sub_mul] using
              norm_integral_le_integral_norm (fun s ↦
                subdiffusionSourceKernel γ lam (t - s) * f s -
                  cutoffSourceKernel γ lam δ (t - s) * f s)
        _ ≤ ∫ s in Ioo 0 t, r (t - s) := by
            have hr_comp : IntegrableOn (fun s ↦ r (t - s)) (Ioo 0 t) :=
              integrableOn_subLeft_Ioo (hr_int.mono_set (Ioo_subset_Ioo_right (le_max_left t δ)))
            refine setIntegral_mono_ae_restrict hdiff_int hr_comp ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo,
              ae_restrict_of_ae_restrict_of_subset hsub_t hae_M] with s hs hsM
            dsimp only [r]
            rw [abs_mul, abs_of_nonneg (hdiff_nn (t - s))]
            by_cases hlt : t - s < δ
            · have hm : t - s ∈ Ioo 0 δ := ⟨sub_pos.mpr hs.2, hlt⟩
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
              exact mul_le_mul (hdiff_le (t - s) hm) hsM (abs_nonneg _)
                (div_nonneg (Real.rpow_nonneg hm.1.le _) (Real.Gamma_pos_of_pos hγ0).le)
            · push Not at hlt
              rw [hge (t - s) hlt, sub_self, zero_mul,
                ite_eq_right_iff.mpr fun h ↦ absurd h.2 hlt.not_gt]
        _ ≤ ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) * M := by
            rw [setIntegral_subLeft_Ioo r]
            have hle_max : ∫ u in Ioo 0 t, r u ≤ ∫ u in Ioo 0 (max t δ), r u :=
              setIntegral_mono_set hr_int (Eventually.of_forall fun u ↦ by
                dsimp only [r]; split_ifs with h
                · exact mul_nonneg (div_nonneg (Real.rpow_nonneg h.1.le _)
                    (Real.Gamma_pos_of_pos hγ0).le) hM_nn
                · exact le_rfl)
                (Eventually.of_forall (Ioo_subset_Ioo_right (le_max_left t δ)))
            have heq_δ : ∫ u in Ioo 0 (max t δ), r u =
                ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) * M := by
              have hsub_δ : Ioo 0 δ ⊆ Ioo 0 (max t δ) := Ioo_subset_Ioo_right (le_max_right t δ)
              calc ∫ u in Ioo 0 (max t δ), r u
                  = ∫ u in Ioo 0 (max t δ),
                      (Ioo 0 δ).indicator (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) * M) u :=
                    setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
                      simp only [r, indicator]
                _ = ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) * M := by
                    rw [setIntegral_indicator measurableSet_Ioo,
                      inter_eq_self_of_subset_right hsub_δ]
            exact hle_max.trans_eq heq_δ
        _ = M * δ ^ γ / Real.Gamma (γ + 1) := by
            rw [integral_mul_const, integral_div, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hδ.le, integral_rpow (Or.inl (by linarith)),
              sub_add_cancel, Real.zero_rpow hγ0.ne', sub_zero, Real.Gamma_add_one hγ0.ne']
            field_simp [hγ0.ne', (Real.Gamma_pos_of_pos hγ0).ne']
        _ ≤ ε / 4 := by
            rw [hδ_pow]
            calc M * (ε / 4 * Real.Gamma (γ + 1) / (M + 1)) / Real.Gamma (γ + 1)
                = (M / (M + 1)) * (ε / 4) := by
                  field_simp [hG1.ne', (by positivity : 0 < M + 1).ne']
              _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
                  ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
              _ = ε / 4 := one_mul _
  obtain ⟨η, hη, hcont_δ⟩ := Metric.continuousAt_iff.mp
    ((continuous_integral_cutoffSourceKernel hγ0 hγ1 hlam hδ hf_L1).continuousAt (x := t₀))
    (ε / 4) (by positivity)
  refine ⟨η, hη, fun t ht hdist ↦ ?_⟩
  have hmid : |u_δ t - u_δ t₀| < ε / 4 := by simpa [Real.dist_eq, u_δ] using hcont_δ hdist
  have h1 := herr t ht
  have h2 := herr t₀ ht₀
  rw [Real.dist_eq]
  change |u_s t - u_s t₀| < ε
  rw [show u_s t - u_s t₀ = (u_s t - u_δ t + (u_δ t - u_δ t₀)) - (u_s t₀ - u_δ t₀) by ring]
  linarith [abs_sub (u_s t - u_δ t + (u_δ t - u_δ t₀)) (u_s t₀ - u_δ t₀),
    abs_add_le (u_s t - u_δ t) (u_δ t - u_δ t₀)]

/-- Elementary $L^2$ Cauchy–Schwarz inequality on a measure space via AM–GM scaling. -/
private lemma sq_integral_mul_le_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g h : α → ℝ} (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
    (∫ x, g x * h x ∂μ) ^ 2 ≤ (∫ x, g x ^ 2 ∂μ) * ∫ x, h x ^ 2 ∂μ := by
  have hgh : Integrable (fun x ↦ g x * h x) μ := hg.integrable_mul hh
  have hg2 : Integrable (fun x ↦ g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have hh2 : Integrable (fun x ↦ h x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hh.integrable_sq
  let A : ℝ := ∫ x, g x ^ 2 ∂μ
  let B : ℝ := ∫ x, h x ^ 2 ∂μ
  let C : ℝ := ∫ x, g x * h x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := fun r ↦ by
    have hnn : 0 ≤ ∫ x, (r * g x - h x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ x, (r * g x - h x) ^ 2 = (r ^ 2 * g x ^ 2 - 2 * r * (g x * h x)) + h x ^ 2 :=
      fun x ↦ by ring
    simp_rw [hexp] at hnn
    have h1 : ∫ x, (r ^ 2 * g x ^ 2 - 2 * r * (g x * h x)) ∂μ = r ^ 2 * A - 2 * r * C := by
      rw [integral_sub (hg2.const_mul (r ^ 2)) (hgh.const_mul (2 * r)),
        integral_const_mul, integral_const_mul]
    have h2 : ∫ x, ((r ^ 2 * g x ^ 2 - 2 * r * (g x * h x)) + h x ^ 2) ∂μ =
        (∫ x, (r ^ 2 * g x ^ 2 - 2 * r * (g x * h x)) ∂μ) + B :=
      integral_add ((hg2.const_mul (r ^ 2)).sub (hgh.const_mul (2 * r))) hh2
    rw [h2, h1] at hnn
    exact hnn
  change C ^ 2 ≤ A * B
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hC0 : C = 0 := by
      by_contra hne
      have h1 := hquad (C⁻¹ * (B + 1) / 2)
      rw [← hA0, mul_zero, zero_sub] at h1
      have h2 : 2 * (C⁻¹ * (B + 1) / 2) * C = B + 1 := by field_simp [hne]
      linarith
    rw [hC0, ← hA0]; norm_num
  · have hmin := hquad (C / A)
    have h1 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [h1, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Uniform $\lambda$-independent $L^\infty(0, T)$ bound above $\gamma = 1 / 2$**: for
$1 / 2 < \gamma < 1$, $\lambda \ge 0$, $T > 0$, $w_0 \in \mathbb{R}$, $f \in L^2(0, T)$, and every
$t \in [0, T]$,
$\mathcal{S}_{\gamma, \lambda}(w_0, f)(t)^2 \le 2 w_0^2 +
\frac{2 T^{2\gamma - 1}}{(2\gamma - 1)\Gamma(\gamma)^2} \int_{(0, T)} f(s)^2\,\mathrm{d}s$. -/
theorem scalarSubdiffusionSol_sq_le_of_half_lt {γ lam w₀ T : ℝ} {f : ℝ → ℝ}
    (hγ_half : 1 / 2 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hT : 0 < T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    scalarSubdiffusionSol γ lam w₀ f t ^ 2 ≤
      2 * w₀ ^ 2 +
        2 * T ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) *
          ∫ s in Ioo 0 T, f s ^ 2 := by
  have hγ0 : 0 < γ := by linarith
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have hf_sq : IntegrableOn (fun s ↦ f s ^ 2) (Ioo 0 T) := by
    change Integrable (fun s ↦ f s ^ 2) (volume.restrict (Ioo 0 T))
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hf_nn : 0 ≤ ∫ s in Ioo 0 T, f s ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    sq_nonneg _
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [scalarSubdiffusionSol_zero hγ0]
    have hrhs_nn : 0 ≤ 2 * T ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) *
        ∫ s in Ioo 0 T, f s ^ 2 := mul_nonneg (by positivity) hf_nn
    nlinarith [sq_nonneg w₀]
  · have hsub_t : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hker_L2 := memLp_two_kernel_subLeft hγ_half ht.1
    have hf_t : MemLp f 2 (volume.restrict (Ioo 0 t)) :=
      hf.mono_measure (Measure.restrict_mono hsub_t le_rfl)
    have hprod_int : IntegrableOn (fun s ↦ subdiffusionSourceKernel γ lam (t - s) * f s)
        (Ioo 0 t) := by
      refine (hker_L2.integrable_mul hf_t.abs).mono'
        (((measurable_subdiffusionSourceKernel hγ0 lam).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          hf_t.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _)]
      exact mul_le_mul_of_nonneg_right
        (subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam (sub_pos.mpr hs.2))
        (abs_nonneg _)
    have hker_sq_val : ∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) ^ 2 =
        t ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) := by
      rw [setIntegral_subLeft_Ioo (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) ^ 2)]
      have hpow_congr : ∫ u in Ioo 0 t, (u ^ (γ - 1) / Real.Gamma γ) ^ 2 =
          (Real.Gamma γ ^ 2)⁻¹ * ∫ u in Ioo 0 t, u ^ (2 * γ - 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
        rw [div_pow, ← Real.rpow_two (u ^ (γ - 1)), ← Real.rpow_mul hu.1.le,
          show (γ - 1) * 2 = 2 * γ - 2 by ring, div_eq_inv_mul]
      rw [hpow_congr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
        integral_rpow (Or.inl (by linarith)),
        show 2 * γ - 2 + 1 = 2 * γ - 1 by ring, Real.zero_rpow h2γ1.ne', sub_zero]
      field_simp [h2γ1.ne', hGγ.ne']
    have hcs : (∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s) ^ 2 ≤
        (t ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2)) * ∫ s in Ioo 0 T, f s ^ 2 := by
      have hmono : |∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s| ≤
          ∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) * |f s| := by
        calc |∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s|
            ≤ ∫ s in Ioo 0 t, |subdiffusionSourceKernel γ lam (t - s) * f s| := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun s ↦ subdiffusionSourceKernel γ lam (t - s) * f s)
          _ ≤ ∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) * |f s| := by
              refine setIntegral_mono_ae_restrict hprod_int.norm
                (IntegrableOn.congr_fun (hker_L2.integrable_mul hf_t.abs)
                  (fun _ _ ↦ rfl) measurableSet_Ioo) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [abs_mul, abs_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _)]
              exact mul_le_mul_of_nonneg_right
                (subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam (sub_pos.mpr hs.2))
                (abs_nonneg _)
      have hsq1 : (∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s) ^ 2 ≤
          (∫ s in Ioo 0 t, ((t - s) ^ (γ - 1) / Real.Gamma γ) * |f s|) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmono 2
      have hsq2 := sq_integral_mul_le_of_memLp hker_L2 hf_t.abs
      have hf_t_le : ∫ s in Ioo 0 t, |f s| ^ 2 ≤ ∫ s in Ioo 0 T, f s ^ 2 := by
        simp_rw [sq_abs]
        exact setIntegral_mono_set hf_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall hsub_t)
      rw [hker_sq_val] at hsq2
      exact hsq1.trans (hsq2.trans (mul_le_mul_of_nonneg_left hf_t_le (by positivity)))
    have ht_pow : t ^ (2 * γ - 1) ≤ T ^ (2 * γ - 1) :=
      Real.rpow_le_rpow ht.1 ht.2 h2γ1.le
    have hker_mono : t ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) *
        (∫ s in Ioo 0 T, f s ^ 2) ≤
        T ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) * ∫ s in Ioo 0 T, f s ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht_pow (by positivity)) hf_nn
    have hE_le1 : (w₀ * subdiffusionHomKernel γ lam t) ^ 2 ≤ w₀ ^ 2 := by
      rw [mul_pow]
      have h1 : subdiffusionHomKernel γ lam t ^ 2 ≤ 1 := by
        have h := pow_le_pow_left₀ (subdiffusionHomKernel_nonneg hγ0 hγ1 hlam ht.1)
          (subdiffusionHomKernel_le_one hγ0 hγ1 hlam ht.1) 2
        simpa using h
      exact mul_le_of_le_one_right (sq_nonneg _) h1
    have hquad : scalarSubdiffusionSol γ lam w₀ f t ^ 2 ≤
        2 * (w₀ * subdiffusionHomKernel γ lam t) ^ 2 +
          2 * (∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s) ^ 2 := by
      dsimp only [scalarSubdiffusionSol_apply]
      nlinarith [sq_nonneg (w₀ * subdiffusionHomKernel γ lam t -
        ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s)]
    have h2cs : 2 * (∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s) ^ 2 ≤
        2 * T ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) * ∫ s in Ioo 0 T, f s ^ 2 := by
      calc 2 * (∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s) ^ 2
          ≤ 2 * (T ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) *
              ∫ s in Ioo 0 T, f s ^ 2) :=
            mul_le_mul_of_nonneg_left (hcs.trans hker_mono) zero_le_two
        _ = 2 * T ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) *
              ∫ s in Ioo 0 T, f s ^ 2 := by ring
    nlinarith [hquad, hE_le1, h2cs]

/-- **Continuity upgrade above $\gamma = 1 / 2$**: for $1 / 2 < \gamma < 1$, $\lambda \ge 0$,
$T \ge 0$, $w_0 \in \mathbb{R}$, and $f \in L^2(0, T)$, `scalarSubdiffusionSol γ lam w₀ f` is
continuous on $[0, T]$. -/
theorem continuousOn_scalarSubdiffusionSol_of_half_lt {γ lam w₀ T : ℝ} {f : ℝ → ℝ}
    (hγ_half : 1 / 2 < γ) (hγ1 : γ < 1) (hlam : 0 ≤ lam) (hT : 0 ≤ T)
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    ContinuousOn (scalarSubdiffusionSol γ lam w₀ f) (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | _
  · rw [Icc_self]; exact continuousOn_singleton _ _
  have hγ0 : 0 < γ := by linarith
  have h2γ1 : 0 < 2 * γ - 1 := by linarith
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  refine ((continuous_const.mul (continuous_subdiffusionHomKernel hγ0 lam)).continuousOn).add ?_
  have hf_L1 : IntegrableOn f (Ioo 0 T) := hf.integrable one_le_two
  have hf_sq : IntegrableOn (fun s ↦ f s ^ 2) (Ioo 0 T) := by
    change Integrable (fun s ↦ f s ^ 2) (volume.restrict (Ioo 0 T))
    simpa only [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  let Fnorm2 : ℝ := ∫ s in Ioo 0 T, f s ^ 2
  have hFnorm2_nn : 0 ≤ Fnorm2 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  let u_s : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 t, subdiffusionSourceKernel γ lam (t - s) * f s
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let δ : ℝ := (((ε / 4) ^ 2 * ((2 * γ - 1) * Real.Gamma γ ^ 2)) / (Fnorm2 + 1)) ^
    (1 / (2 * γ - 1))
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδ_pow : δ ^ (2 * γ - 1) =
      ((ε / 4) ^ 2 * ((2 * γ - 1) * Real.Gamma γ ^ 2)) / (Fnorm2 + 1) := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2γ1.ne', Real.rpow_one]
  let u_δ : ℝ → ℝ := fun t ↦ ∫ s in Ioo 0 T, cutoffSourceKernel γ lam δ (t - s) * f s
  have herr : ∀ t ∈ Icc 0 T, |u_s t - u_δ t| ≤ ε / 4 := by
    intro t ht
    obtain ⟨_, hge, hbdd, hdiff_nn, hdiff_le⟩ := cutoffSourceKernel_props hγ0 hγ1 hlam hδ
    have huδ_eq := cutoff_integral_eq_Ioo hγ0 hγ1 hlam hδ hf_L1 ht
    rcases eq_or_lt_of_le ht.1 with rfl | _
    · dsimp only [u_s, u_δ]
      rw [huδ_eq]; simp; linarith
    · have hsub_t : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
      have hf_t : MemLp f 2 (volume.restrict (Ioo 0 t)) :=
        hf.mono_measure (Measure.restrict_mono hsub_t le_rfl)
      have hker_L2 := memLp_two_kernel_subLeft hγ_half ht.1
      have hsrc_int : IntegrableOn (fun s ↦ subdiffusionSourceKernel γ lam (t - s) * f s)
          (Ioo 0 t) := by
        refine (hker_L2.integrable_mul hf_t.abs).mono'
          (((measurable_subdiffusionSourceKernel hγ0 lam).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
            hf_t.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _)]
        exact mul_le_mul_of_nonneg_right
          (subdiffusionSourceKernel_le_rpow_div_gamma hγ0 hγ1 hlam (sub_pos.mpr hs.2))
          (abs_nonneg _)
      have hcut_int : IntegrableOn (fun s ↦ cutoffSourceKernel γ lam δ (t - s) * f s)
          (Ioo 0 t) := by
        refine ((hf_L1.mono_set hsub_t).norm.const_mul (δ ^ (γ - 1) / Real.Gamma γ)).mono'
          (((continuous_cutoffSourceKernel hγ0 hδ).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hf_t.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (f s)]
        exact mul_le_mul_of_nonneg_right (hbdd _) (norm_nonneg _)
      dsimp only [u_s, u_δ]
      rw [huδ_eq, ← integral_sub hsrc_int hcut_int]
      let g_δ : ℝ → ℝ := fun s ↦
        if t - s ∈ Ioo 0 δ then (t - s) ^ (γ - 1) / Real.Gamma γ else 0
      have hg_δ_L2 : MemLp g_δ 2 (volume.restrict (Ioo 0 t)) := by
        refine hker_L2.mono (Measurable.ite ((measurable_const.sub measurable_id) measurableSet_Ioo)
          (((measurable_const.sub measurable_id).pow_const _).div_const _)
          measurable_const).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _
        dsimp only [g_δ]; rw [Real.norm_eq_abs, Real.norm_eq_abs]
        split_ifs
        · exact le_rfl
        · rw [abs_zero]; exact abs_nonneg _
      have hdiff_int : IntegrableOn (fun s ↦ |(subdiffusionSourceKernel γ lam (t - s) -
            cutoffSourceKernel γ lam δ (t - s)) * f s|) (Ioo 0 t) :=
        IntegrableOn.congr_fun (hsrc_int.sub hcut_int).norm (fun s _ ↦ by
          simp only [Pi.sub_apply, Real.norm_eq_abs, sub_mul]) measurableSet_Ioo
      have hcs_err : (∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
            cutoffSourceKernel γ lam δ (t - s) * f s)) ^ 2 ≤
          (∫ s in Ioo 0 t, g_δ s ^ 2) * Fnorm2 := by
        have hmono : |∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
              cutoffSourceKernel γ lam δ (t - s) * f s)| ≤
            ∫ s in Ioo 0 t, g_δ s * |f s| := by
          calc |∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
                  cutoffSourceKernel γ lam δ (t - s) * f s)|
              ≤ ∫ s in Ioo 0 t, |(subdiffusionSourceKernel γ lam (t - s) -
                  cutoffSourceKernel γ lam δ (t - s)) * f s| := by
                simpa only [Real.norm_eq_abs, sub_mul] using
                  norm_integral_le_integral_norm (fun s ↦
                    subdiffusionSourceKernel γ lam (t - s) * f s -
                      cutoffSourceKernel γ lam δ (t - s) * f s)
            _ ≤ ∫ s in Ioo 0 t, g_δ s * |f s| := by
                refine setIntegral_mono_ae_restrict hdiff_int
                  (IntegrableOn.congr_fun (hg_δ_L2.integrable_mul hf_t.abs)
                    (fun _ _ ↦ rfl) measurableSet_Ioo) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
                dsimp only [g_δ]
                rw [abs_mul, abs_of_nonneg (hdiff_nn (t - s))]
                by_cases hlt : t - s < δ
                · have hm : t - s ∈ Ioo 0 δ := ⟨sub_pos.mpr hs.2, hlt⟩
                  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
                  exact mul_le_mul_of_nonneg_right (hdiff_le (t - s) hm) (abs_nonneg _)
                · push Not at hlt
                  rw [hge (t - s) hlt, sub_self, zero_mul,
                    ite_eq_right_iff.mpr fun h ↦ absurd h.2 hlt.not_gt, zero_mul]
        have hsq1 : (∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
              cutoffSourceKernel γ lam δ (t - s) * f s)) ^ 2 ≤
            (∫ s in Ioo 0 t, g_δ s * |f s|) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmono 2
        have hsq2 := sq_integral_mul_le_of_memLp hg_δ_L2 hf_t.abs
        have hf_t_le : ∫ s in Ioo 0 t, |f s| ^ 2 ≤ Fnorm2 := by
          simp_rw [sq_abs]
          exact setIntegral_mono_set hf_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Eventually.of_forall hsub_t)
        exact hsq1.trans (hsq2.trans (mul_le_mul_of_nonneg_left hf_t_le
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)))
      have hg_sq_le : ∫ s in Ioo 0 t, g_δ s ^ 2 ≤
          δ ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) := by
        let r₂ : ℝ → ℝ := fun u ↦ if u ∈ Ioo 0 δ then (u ^ (γ - 1) / Real.Gamma γ) ^ 2 else 0
        have hr₂_int : IntegrableOn r₂ (Ioo 0 (max t δ)) := by
          have hivl : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * (γ - 1))) volume 0 δ :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have h1 : IntegrableOn (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) ^ 2) (Ioo 0 δ) := by
            refine IntegrableOn.congr_fun
              (((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp hivl).div_const
                (Real.Gamma γ ^ 2)) (fun u hu ↦ ?_) measurableSet_Ioo
            rw [div_pow, ← Real.rpow_two (u ^ (γ - 1)), ← Real.rpow_mul hu.1.le, mul_comm]
          have h1_ind : Integrable
              ((Ioo 0 δ).indicator fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) ^ 2) volume :=
            (integrable_indicator_iff measurableSet_Ioo).mpr h1
          exact (h1_ind.integrableOn (s := Ioo 0 (max t δ))).congr_fun
            (fun u _ ↦ by simp [r₂, indicator]) measurableSet_Ioo
        have hcongr_g : ∫ s in Ioo 0 t, g_δ s ^ 2 = ∫ u in Ioo 0 t, r₂ u := by
          rw [← setIntegral_subLeft_Ioo r₂]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          dsimp only [g_δ, r₂]; split_ifs <;> simp
        have hle_max : ∫ u in Ioo 0 t, r₂ u ≤ ∫ u in Ioo 0 (max t δ), r₂ u :=
          setIntegral_mono_set hr₂_int (Eventually.of_forall fun u ↦ by
            dsimp only [r₂]; split_ifs <;> positivity)
            (Eventually.of_forall (Ioo_subset_Ioo_right (le_max_left t δ)))
        have heq_δ : ∫ u in Ioo 0 (max t δ), r₂ u =
            ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) ^ 2 := by
          have hsub_δ : Ioo 0 δ ⊆ Ioo 0 (max t δ) := Ioo_subset_Ioo_right (le_max_right t δ)
          calc ∫ u in Ioo 0 (max t δ), r₂ u
              = ∫ u in Ioo 0 (max t δ),
                  (Ioo 0 δ).indicator (fun u ↦ (u ^ (γ - 1) / Real.Gamma γ) ^ 2) u :=
                setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
                  simp only [r₂, indicator]
            _ = ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) ^ 2 := by
                rw [setIntegral_indicator measurableSet_Ioo,
                  inter_eq_self_of_subset_right hsub_δ]
        have hval_δ : ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) ^ 2 =
            δ ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2) := by
          have hpow : ∫ u in Ioo 0 δ, (u ^ (γ - 1) / Real.Gamma γ) ^ 2 =
              (Real.Gamma γ ^ 2)⁻¹ * ∫ u in Ioo 0 δ, u ^ (2 * γ - 2) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
            rw [div_pow, ← Real.rpow_two (u ^ (γ - 1)), ← Real.rpow_mul hu.1.le,
              show (γ - 1) * 2 = 2 * γ - 2 by ring, div_eq_inv_mul]
          rw [hpow, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
            integral_rpow (Or.inl (by linarith)),
            show 2 * γ - 2 + 1 = 2 * γ - 1 by ring, Real.zero_rpow h2γ1.ne', sub_zero]
          field_simp [h2γ1.ne', hGγ.ne']
        exact (hcongr_g ▸ hle_max).trans_eq (heq_δ.trans hval_δ)
      have hbound_sq : (∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
            cutoffSourceKernel γ lam δ (t - s) * f s)) ^ 2 ≤ (ε / 4) ^ 2 := by
        calc (∫ s in Ioo 0 t, (subdiffusionSourceKernel γ lam (t - s) * f s -
                cutoffSourceKernel γ lam δ (t - s) * f s)) ^ 2
            ≤ (∫ s in Ioo 0 t, g_δ s ^ 2) * Fnorm2 := hcs_err
          _ ≤ (δ ^ (2 * γ - 1) / ((2 * γ - 1) * Real.Gamma γ ^ 2)) * Fnorm2 :=
              mul_le_mul_of_nonneg_right hg_sq_le hFnorm2_nn
          _ = (ε / 4) ^ 2 * (Fnorm2 / (Fnorm2 + 1)) := by
              rw [hδ_pow]; field_simp [h2γ1.ne', hGγ.ne', (by positivity : 0 < Fnorm2 + 1).ne']
          _ ≤ (ε / 4) ^ 2 * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by positivity)).mpr (by linarith)) (sq_nonneg _)
          _ = (ε / 4) ^ 2 := mul_one _
      exact (abs_le_of_sq_le_sq' (by simpa [sq_abs] using hbound_sq) (by positivity)).2
  obtain ⟨η, hη, hcont_δ⟩ := Metric.continuousAt_iff.mp
    ((continuous_integral_cutoffSourceKernel hγ0 hγ1 hlam hδ hf_L1).continuousAt (x := t₀))
    (ε / 4) (by positivity)
  refine ⟨η, hη, fun t ht hdist ↦ ?_⟩
  have hmid : |u_δ t - u_δ t₀| < ε / 4 := by simpa [Real.dist_eq, u_δ] using hcont_δ hdist
  have h1 := herr t ht
  have h2 := herr t₀ ht₀
  rw [Real.dist_eq]
  change |u_s t - u_s t₀| < ε
  rw [show u_s t - u_s t₀ = (u_s t - u_δ t + (u_δ t - u_δ t₀)) - (u_s t₀ - u_δ t₀) by ring]
  linarith [abs_sub (u_s t - u_δ t + (u_δ t - u_δ t₀)) (u_s t₀ - u_δ t₀),
    abs_add_le (u_s t - u_δ t) (u_δ t - u_δ t₀)]

/-- **Sharp $\gamma = 1 / 2$ regularity dichotomy (failure of $L^\infty(0, T)$ below and at
$\gamma = 1 / 2$)**: for every $0 < \gamma \le 1 / 2$, $\lambda \ge 0$, and $T > 0$, there exists
$f \in L^2(0, T)$ such that $\mathcal{S}_{\gamma, \lambda}(0, f) \notin L^\infty(0, T)$. -/
theorem exists_memLp_two_not_memLp_top_scalarSubdiffusionSol {γ lam T : ℝ}
    (hγ0 : 0 < γ) (hγ_half : γ ≤ 1 / 2) (hlam : 0 ≤ lam) (hT : 0 < T) :
    ∃ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Ioo 0 T)) ∧
      ¬ MemLp (scalarSubdiffusionSol γ lam 0 f) ⊤ (volume.restrict (Ioo 0 T)) := by
  have hγ1 : γ < 1 := by linarith
  have hGγ : 0 < Real.Gamma γ := Real.Gamma_pos_of_pos hγ0
  have hc₀_pos : 0 < (2 * Real.Gamma γ)⁻¹ := by positivity
  let a : ℝ := min (Real.exp (-1)) (T / 2)
  have ha_pos : 0 < a := lt_min (Real.exp_pos _) (by positivity)
  have ha_le_exp : a ≤ Real.exp (-1) := min_le_left _ _
  have ha_le_T2 : a ≤ T / 2 := min_le_right _ _
  have hcont_ml : ContinuousAt (fun v : ℝ ↦ Real.mittagLeffler γ γ (-lam * v ^ γ)) 0 :=
    ((Real.contDiff_mittagLeffler hγ0 γ).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hγ0.le))).continuousAt
  have hml0 : Real.mittagLeffler γ γ (-lam * (0 : ℝ) ^ γ) = (Real.Gamma γ)⁻¹ := by
    simp [Real.zero_rpow hγ0.ne']
  have hgt0 : (2 * Real.Gamma γ)⁻¹ < Real.mittagLeffler γ γ (-lam * (0 : ℝ) ^ γ) := by
    rw [hml0]; exact inv_strictAnti₀ hGγ (by linarith)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont_ml
    ((Real.Gamma γ)⁻¹ - (2 * Real.Gamma γ)⁻¹) (sub_pos.mpr (by rw [← hml0]; exact hgt0))
  let δ₀ : ℝ := min a (r / 2)
  have hδ₀_le_a : δ₀ ≤ a := min_le_left _ _
  have hml_lb : ∀ v ∈ Icc 0 δ₀, (2 * Real.Gamma γ)⁻¹ ≤ Real.mittagLeffler γ γ (-lam * v ^ γ) := by
    intro v hv
    have hdist : dist v 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      exact hv.2.trans_lt (lt_of_le_of_lt (min_le_right a (r / 2)) (by linarith))
    have hval := hr hdist
    rw [Real.dist_eq, hml0] at hval
    linarith [abs_lt.mp hval]
  let f : ℝ → ℝ := fun s ↦
    if s ∈ Ioo 0 a then (a - s) ^ (-(1 / 2 : ℝ)) * (-Real.log (a - s)) ^ (-(3 / 4 : ℝ)) else 0
  have hf_meas : Measurable f :=
    Measurable.ite measurableSet_Ioo
      (((measurable_const.sub measurable_id).pow_const _).mul
        (((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).pow_const _))
      measurable_const
  have ha_lt_one : a < 1 := ha_le_exp.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlog_ge1 : ∀ u ∈ Ioo 0 a, 1 ≤ -Real.log u := fun u hu ↦ by
    have hlog := Real.log_le_log hu.1 (hu.2.le.trans ha_le_exp)
    rw [Real.log_exp] at hlog
    linarith
  have hf_L2 : MemLp f 2 (volume.restrict (Ioo 0 T)) := by
    refine (memLp_two_iff_integrable_sq_norm hf_meas.aestronglyMeasurable).mpr ?_
    have hsq_a : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ioo 0 a) := by
      have hemb := (Homeomorph.subLeft a).isClosedEmbedding.measurableEmbedding
      have hpre : (fun s : ℝ ↦ a - s) ⁻¹' Ioo 0 a = Ioo 0 a := by
        ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have hmp := (volume.measurePreserving_sub_left a).restrict_preimage_emb hemb (Ioo 0 a)
      rw [hpre] at hmp
      let G : ℝ → ℝ := fun u ↦ u ^ (-1 : ℝ) * (-Real.log u) ^ (-(3 / 2 : ℝ))
      have hG_int : IntegrableOn G (Ioo 0 a) := by
        let Fprim : ℝ → ℝ := fun u ↦ 2 * (-Real.log u) ^ (-(1 / 2 : ℝ))
        have hFderiv : ∀ u ∈ Ioo 0 a, HasDerivAt Fprim (G u) u := fun u hu ↦ by
          have hlu_pos : 0 < -Real.log u := by linarith [hlog_ge1 u hu]
          have h1 : HasDerivAt (fun u ↦ -Real.log u) (-u⁻¹) u := (Real.hasDerivAt_log hu.1.ne').neg
          have h2 := (@Real.hasDerivAt_rpow_const (-Real.log u) (-(1 / 2 : ℝ))
            (Or.inl hlu_pos.ne')).comp u h1
          have h3 := h2.const_mul (2 : ℝ)
          have h4 : 2 * (-(1 / 2 : ℝ) * (-Real.log u) ^ (-(1 / 2 : ℝ) - 1) * -u⁻¹) = G u := by
            dsimp only [G]
            rw [Real.rpow_neg_one, show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
            ring
          exact h4 ▸ h3
        have hbd : ∀ ε : ℝ, ε ∈ Ioo 0 a → IntegrableOn G (Ioc ε a) := fun ε hε ↦ by
          have h1 : ContinuousOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Icc ε a) :=
            continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le hε.1 hu.1).ne'
          have hlog_c : ContinuousOn (fun u : ℝ ↦ -Real.log u) (Icc ε a) :=
            ContinuousOn.neg (Real.continuousOn_log.mono fun u (hu : u ∈ Icc ε a) ↦
              (lt_of_lt_of_le hε.1 hu.1).ne')
          have h2 : ContinuousOn (fun u : ℝ ↦ (-Real.log u) ^ (-(3 / 2 : ℝ))) (Icc ε a) := by
            refine hlog_c.rpow_const fun u hu ↦ Or.inl ?_
            have hlog := Real.log_le_log (lt_of_lt_of_le hε.1 hu.1) (hu.2.trans ha_le_exp)
            rw [Real.log_exp] at hlog
            exact ne_of_gt (by linarith)
          exact (h1.mul h2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        have hIoc_sub : IntegrableOn G (Ioc 0 a) := by
          let gSeq : ℕ → ℝ := fun n ↦ a / (n + 2 : ℝ)
          have hg_pos : ∀ n : ℕ, 0 < gSeq n := fun n ↦ by dsimp [gSeq]; positivity
          have hg_lt : ∀ n : ℕ, gSeq n < a := fun n ↦ by
            dsimp [gSeq]
            exact div_lt_self ha_pos (by norm_cast; omega)
          have hg_tend : Tendsto gSeq atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
            (I := 2 * (-Real.log a) ^ (-(1 / 2 : ℝ))) (l := atTop) (a := gSeq)
            (fun n ↦ hbd (gSeq n) ⟨hg_pos n, hg_lt n⟩) hg_tend ?_
          filter_upwards with n
          have hεn : gSeq n ∈ Ioo 0 a := ⟨hg_pos n, hg_lt n⟩
          have hnorm_eq : ∫ u in Ioc (gSeq n) a, ‖G u‖ = ∫ u in gSeq n..a, G u := by
            rw [intervalIntegral.integral_of_le (hg_lt n).le]
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
            have hlu' : 1 ≤ -Real.log u := by
              have hlog := Real.log_le_log ((hg_pos n).trans hu.1) (hu.2.trans ha_le_exp)
              rw [Real.log_exp] at hlog; linarith
            have hG_nn : 0 ≤ G u := mul_nonneg (Real.rpow_nonneg ((hg_pos n).trans hu.1).le _)
              (Real.rpow_nonneg (by linarith) _)
            rw [Real.norm_of_nonneg hG_nn]
          have hftc : ∫ u in gSeq n..a, G u = Fprim a - Fprim (gSeq n) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hg_lt n).le ?_
              (fun u hu ↦ hFderiv u ⟨(hg_pos n).trans hu.1, hu.2⟩)
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hg_lt n).le).mpr
                (hbd (gSeq n) hεn))
            have hlog_c : ContinuousOn (fun u : ℝ ↦ -Real.log u) (Icc (gSeq n) a) :=
              ContinuousOn.neg (Real.continuousOn_log.mono fun u (hu : u ∈ Icc (gSeq n) a) ↦
                (lt_of_lt_of_le (hg_pos n) hu.1).ne')
            have h1 : ContinuousOn (fun u : ℝ ↦ (-Real.log u) ^ (-(1 / 2 : ℝ)))
                (Icc (gSeq n) a) := by
              refine hlog_c.rpow_const fun u hu ↦ Or.inl ?_
              have hlog := Real.log_le_log (lt_of_lt_of_le (hg_pos n) hu.1) (hu.2.trans ha_le_exp)
              rw [Real.log_exp] at hlog
              exact ne_of_gt (by linarith)
            exact continuousOn_const.mul h1
          have hFp_nn : 0 ≤ Fprim (gSeq n) := by
            have hlu : 1 ≤ -Real.log (gSeq n) := hlog_ge1 (gSeq n) hεn
            dsimp only [Fprim]
            exact mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _)
          rw [hnorm_eq, hftc]
          linarith
        exact hIoc_sub.mono_set Ioo_subset_Ioc_self
      have hsq_congr : EqOn (fun s ↦ ‖f s‖ ^ 2) (fun s ↦ G (a - s)) (Ioo 0 a) := fun s hs ↦ by
        have hlu : 0 ≤ -Real.log (a - s) := by
          linarith [hlog_ge1 (a - s) ⟨sub_pos.mpr hs.2, sub_lt_self a hs.1⟩]
        dsimp only [f, G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, Real.norm_eq_abs, sq_abs, mul_pow,
          ← Real.rpow_two ((a - s) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (sub_pos.mpr hs.2).le,
          ← Real.rpow_two ((-Real.log (a - s)) ^ (-(3 / 4 : ℝ))), ← Real.rpow_mul hlu]
        norm_num
      exact IntegrableOn.congr_fun ((hmp.integrable_comp_emb hemb).mpr hG_int)
        (fun s hs ↦ (hsq_congr hs).symm) measurableSet_Ioo
    have hsplit : Ioo 0 T = Ioo 0 a ∪ (Ici a ∩ Ioo 0 T) := by
      ext s; simp only [mem_Ioo, mem_union, mem_inter_iff, mem_Ici]
      constructor
      · intro ⟨h1, h2⟩
        rcases lt_or_ge s a with hsa | hsa
        · exact Or.inl ⟨h1, hsa⟩
        · exact Or.inr ⟨hsa, ⟨h1, h2⟩⟩
      · rintro (⟨h1, hsa⟩ | ⟨_, h1, h2⟩)
        · exact ⟨h1, hsa.trans (by linarith)⟩
        · exact ⟨h1, h2⟩
    have hzero_rest : IntegrableOn (fun s ↦ ‖f s‖ ^ 2) (Ici a ∩ Ioo 0 T) :=
      (integrableOn_zero.congr_fun (fun s hs ↦ by
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hs.1.not_gt]; norm_num)
        (measurableSet_Ici.inter measurableSet_Ioo))
    rw [hsplit]
    exact hsq_a.union hzero_rest
  refine ⟨f, hf_L2, fun htop ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let M : ℝ := (eLpNorm (scalarSubdiffusionSol γ lam 0 f) ⊤ μ).toReal
  have hae_top : ∀ᵐ t ∂μ, |scalarSubdiffusionSol γ lam 0 f t| ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := scalarSubdiffusionSol γ lam 0 f) (μ := μ)]
      with t ht
    have hfin : eLpNorm (scalarSubdiffusionSol γ lam 0 f) ⊤ μ ≠ ⊤ := htop.ne
    rw [eLpNorm_exponent_top htop.aestronglyMeasurable] at hfin
    have hM_eq : M = (eLpNormEssSup (scalarSubdiffusionSol γ lam 0 f) μ).toReal := by
      dsimp only [M]; rw [eLpNorm_exponent_top htop.aestronglyMeasurable]
    rw [hM_eq]
    simpa [Real.eNorm_eq_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin ht
  have hlog_tend : Tendsto (fun ε : ℝ ↦ (-Real.log (2 * ε)) ^ (1 / 4 : ℝ)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun ε : ℝ ↦ -Real.log (2 * ε)) (𝓝[>] 0) atTop := by
      have h2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).trans_eq (by simp),
            eventually_of_mem self_mem_nhdsWithin fun x hx ↦ mul_pos two_pos hx⟩
      exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h2)
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp h1
  let B : ℝ := (-Real.log δ₀) ^ (1 / 4 : ℝ) + (M + 1) / (4 * (2 * Real.Gamma γ)⁻¹) + 1
  have hev1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), B < (-Real.log (2 * ε)) ^ (1 / 4 : ℝ) :=
    hlog_tend.eventually_gt_atTop B
  have hev2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (δ₀ / 4) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨ε₀, hε₀_B, hε₀_Ioo⟩ := (hev1.and hev2).exists
  have hε₀_pos : 0 < ε₀ := hε₀_Ioo.1
  have h2ε₀_lt_δ₀ : 2 * ε₀ < δ₀ := by linarith [hε₀_Ioo.2]
  have hset_sub : Ioo (a - ε₀) a ⊆ Ioo 0 T := fun t ht ↦
    ⟨by linarith [ht.1, hε₀_Ioo.2, hδ₀_le_a], ht.2.trans (by linarith)⟩
  have hvol_pos : volume (Ioo (a - ε₀) a) ≠ 0 := by
    rw [Real.volume_Ioo]; simp; linarith
  have hnot_empty :
      (Ioo (a - ε₀) a ∩ {t | |scalarSubdiffusionSol γ lam 0 f t| ≤ M}).Nonempty := by
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hnull : μ {t | ¬ |scalarSubdiffusionSol γ lam 0 f t| ≤ M} = 0 :=
      ae_iff.mp hae_top
    have hsub_null : Ioo (a - ε₀) a ⊆ {t | ¬ |scalarSubdiffusionSol γ lam 0 f t| ≤ M} := by
      intro t ht hle
      have : t ∈ Ioo (a - ε₀) a ∩ {t | |scalarSubdiffusionSol γ lam 0 f t| ≤ M} := ⟨ht, hle⟩
      rw [hdisj] at this; exact this
    have hμ0 : μ (Ioo (a - ε₀) a) = 0 := measure_mono_null hsub_null hnull
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hset_sub] at hμ0
    exact hvol_pos hμ0
  obtain ⟨t, ht_Ioo, ht_le_M⟩ := hnot_empty
  have hεt_pos : 0 < a - t := sub_pos.mpr ht_Ioo.2
  have h2εt_lt : 2 * (a - t) < δ₀ := by linarith [ht_Ioo.1, h2ε₀_lt_δ₀]
  have hta_pos : 0 < t := by linarith [ht_Ioo.1, hε₀_Ioo.2, hδ₀_le_a]
  have hsub_t : Ioo (a - δ₀) (a - 2 * (a - t)) ⊆ Ioo 0 t := fun s hs ↦
    ⟨by linarith [hs.1, hδ₀_le_a], by linarith [hs.2]⟩
  have hprod_int : IntegrableOn (fun s ↦ subdiffusionSourceKernel γ lam (t - s) * f s)
      (Ioo 0 t) := by
    let C₀ : ℝ := (a - t) ^ (-(1 / 2 : ℝ))
    have hf_bdd_t : ∀ s ∈ Ioo 0 t, |f s| ≤ C₀ := fun s hs ↦ by
      have hsa : s ∈ Ioo 0 a := ⟨hs.1, hs.2.trans ht_Ioo.2⟩
      have h1 : (a - s) ^ (-(1 / 2 : ℝ)) ≤ C₀ :=
        Real.rpow_le_rpow_of_nonpos hεt_pos (by linarith [hs.2]) (by norm_num)
      have hlu_ge1 : 1 ≤ -Real.log (a - s) :=
        hlog_ge1 (a - s) ⟨sub_pos.mpr hsa.2, sub_lt_self a hsa.1⟩
      have h2 : (-Real.log (a - s)) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlu_ge1 (by norm_num)
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hsa h, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hsa.2).le _),
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      exact (mul_le_of_le_one_right (Real.rpow_nonneg (sub_pos.mpr hsa.2).le _) h2).trans h1
    have hker_int : IntegrableOn (fun s ↦ subdiffusionSourceKernel γ lam (t - s)) (Ioo 0 t) :=
      integrableOn_subLeft_Ioo (integrableOn_subdiffusionSourceKernel hγ0 hγ1 hlam hta_pos.le)
    refine (hker_int.const_mul C₀).mono'
      (((measurable_subdiffusionSourceKernel hγ0 lam).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        hf_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _),
      mul_comm C₀]
    exact mul_le_mul_of_nonneg_left (hf_bdd_t s hs)
      (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _)
  have hnonneg_t : ∀ s ∈ Ioo 0 t, 0 ≤ subdiffusionSourceKernel γ lam (t - s) * f s := fun s _ ↦ by
    have hf_nn : 0 ≤ f s := by
      dsimp only [f]; split_ifs with h
      · have hlu : 0 ≤ -Real.log (a - s) := by
          linarith [hlog_ge1 (a - s) ⟨sub_pos.mpr h.2, sub_lt_self a h.1⟩]
        exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr h.2).le _)
          (Real.rpow_nonneg hlu _)
      · exact le_rfl
    exact mul_nonneg (subdiffusionSourceKernel_nonneg hγ0 hγ1 hlam _) hf_nn
  let L_sub : ℝ := 4 * (2 * Real.Gamma γ)⁻¹ *
    ((-Real.log (2 * (a - t))) ^ (1 / 4 : ℝ) - (-Real.log δ₀) ^ (1 / 4 : ℝ))
  have hlower_sub : L_sub ≤ ∫ s in Ioo (a - δ₀) (a - 2 * (a - t)),
      subdiffusionSourceKernel γ lam (t - s) * f s := by
    let F2 : ℝ → ℝ := fun u ↦ -4 * (-Real.log u) ^ (1 / 4 : ℝ)
    let G2 : ℝ → ℝ := fun u ↦ u ^ (-1 : ℝ) * (-Real.log u) ^ (-(3 / 4 : ℝ))
    have hlog_c2 : ContinuousOn (fun u : ℝ ↦ -Real.log u) (Icc (2 * (a - t)) δ₀) :=
      ContinuousOn.neg (Real.continuousOn_log.mono fun u (hu : u ∈ Icc (2 * (a - t)) δ₀) ↦
        (lt_of_lt_of_le (by linarith) hu.1).ne')
    have hG2_cont : ContinuousOn G2 (Icc (2 * (a - t)) δ₀) := by
      have h1 : ContinuousOn (fun u : ℝ ↦ u ^ (-1 : ℝ)) (Icc (2 * (a - t)) δ₀) :=
        continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le (by linarith) hu.1).ne'
      have h2 : ContinuousOn (fun u : ℝ ↦ (-Real.log u) ^ (-(3 / 4 : ℝ)))
          (Icc (2 * (a - t)) δ₀) := by
        refine hlog_c2.rpow_const fun u hu ↦ Or.inl ?_
        have hlog := Real.log_le_log (lt_of_lt_of_le (by linarith) hu.1)
          ((hu.2.trans hδ₀_le_a).trans ha_le_exp)
        rw [Real.log_exp] at hlog
        exact ne_of_gt (by linarith)
      exact h1.mul h2
    have hF2_cont : ContinuousOn F2 (Icc (2 * (a - t)) δ₀) := by
      have h1 : ContinuousOn (fun u : ℝ ↦ (-Real.log u) ^ (1 / 4 : ℝ))
          (Icc (2 * (a - t)) δ₀) := by
        refine hlog_c2.rpow_const fun u hu ↦ Or.inl ?_
        have hlog := Real.log_le_log (lt_of_lt_of_le (by linarith) hu.1)
          ((hu.2.trans hδ₀_le_a).trans ha_le_exp)
        rw [Real.log_exp] at hlog
        exact ne_of_gt (by linarith)
      exact continuousOn_const.mul h1
    have hF2_deriv : ∀ u ∈ Ioo (2 * (a - t)) δ₀, HasDerivAt F2 (G2 u) u := fun u hu ↦ by
      have hu0 : 0 < u := lt_trans (by linarith) hu.1
      have hua : u ∈ Ioo 0 a := ⟨hu0, hu.2.trans_le hδ₀_le_a⟩
      have hlu_pos : 0 < -Real.log u := by linarith [hlog_ge1 u hua]
      have h1 : HasDerivAt (fun u ↦ -Real.log u) (-u⁻¹) u := (Real.hasDerivAt_log hu0.ne').neg
      have h2 := (@Real.hasDerivAt_rpow_const (-Real.log u) (1 / 4 : ℝ)
        (Or.inl hlu_pos.ne')).comp u h1
      have h3 := h2.const_mul (-4 : ℝ)
      have h4 : -4 * ((1 / 4 : ℝ) * (-Real.log u) ^ ((1 / 4 : ℝ) - 1) * -u⁻¹) = G2 u := by
        dsimp only [G2]
        rw [Real.rpow_neg_one, show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]
        ring
      exact h4 ▸ h3
    have hftc2 : ∫ u in Ioo (2 * (a - t)) δ₀, (2 * Real.Gamma γ)⁻¹ * G2 u = L_sub := by
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h2εt_lt.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2εt_lt.le hF2_cont hF2_deriv
          (hG2_cont.intervalIntegrable_of_Icc h2εt_lt.le)]
      dsimp only [F2, L_sub]; ring
    have hemb := (Homeomorph.subLeft a).isClosedEmbedding.measurableEmbedding
    have hpre : (fun s : ℝ ↦ a - s) ⁻¹' Ioo (2 * (a - t)) δ₀ =
        Ioo (a - δ₀) (a - 2 * (a - t)) := by
      ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;>
        constructor <;> linarith
    have hcov := (volume.measurePreserving_sub_left a).setIntegral_preimage_emb hemb
      (fun u ↦ (2 * Real.Gamma γ)⁻¹ * G2 u) (Ioo (2 * (a - t)) δ₀)
    rw [hpre] at hcov
    have hdom_sub : IntegrableOn (fun s ↦ (2 * Real.Gamma γ)⁻¹ * G2 (a - s))
        (Ioo (a - δ₀) (a - 2 * (a - t))) := by
      have hmp := (volume.measurePreserving_sub_left a).restrict_preimage_emb hemb
        (Ioo (2 * (a - t)) δ₀)
      rw [hpre] at hmp
      have hG2_Ioo : IntegrableOn G2 (Ioo (2 * (a - t)) δ₀) :=
        (hG2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      exact (hmp.integrable_comp_emb hemb).mpr (hG2_Ioo.const_mul _)
    rw [← hftc2, ← hcov]
    refine setIntegral_mono_on hdom_sub (hprod_int.mono_set hsub_t) measurableSet_Ioo fun s hs ↦ ?_
    have hs_pos : 0 < s := by linarith [hs.1, hδ₀_le_a]
    have hs_a : s < a := by linarith [hs.2]
    have hts_pos : 0 < t - s := by linarith [hs.2]
    have hts_le_as : t - s ≤ a - s := by linarith [ht_Ioo.2]
    have has_le_δ₀ : a - s ≤ δ₀ := by linarith [hs.1]
    have hts_le_δ₀ : t - s ≤ δ₀ := hts_le_as.trans has_le_δ₀
    have has_lt_1 : a - s ≤ 1 := has_le_δ₀.trans (hδ₀_le_a.trans ha_lt_one.le)
    have hpow_ts : (a - s) ^ (γ - 1) ≤ (t - s) ^ (γ - 1) :=
      Real.rpow_le_rpow_of_nonpos hts_pos hts_le_as (by linarith)
    have hpow_half : (a - s) ^ (-(1 / 2 : ℝ)) ≤ (a - s) ^ (γ - 1) :=
      Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hs_a) has_lt_1 (by linarith)
    have hker_lb : (2 * Real.Gamma γ)⁻¹ * (a - s) ^ (-(1 / 2 : ℝ)) ≤
        subdiffusionSourceKernel γ lam (t - s) := by
      rw [subdiffusionSourceKernel_of_pos hts_pos, mul_comm (2 * Real.Gamma γ)⁻¹]
      exact mul_le_mul (hpow_half.trans hpow_ts)
        (hml_lb (t - s) ⟨hts_pos.le, hts_le_δ₀⟩) hc₀_pos.le
        (Real.rpow_nonneg hts_pos.le _)
    have hf_val : f s = (a - s) ^ (-(1 / 2 : ℝ)) * (-Real.log (a - s)) ^ (-(3 / 4 : ℝ)) :=
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs_pos, hs_a⟩ h
    have hprod_pow : (a - s) ^ (-(1 / 2 : ℝ)) * (a - s) ^ (-(1 / 2 : ℝ)) = (a - s) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add (sub_pos.mpr hs_a)]; norm_num
    have hlu_as : 0 ≤ -Real.log (a - s) := by
      linarith [hlog_ge1 (a - s) ⟨sub_pos.mpr hs_a, sub_lt_self a hs_pos⟩]
    rw [hf_val]
    calc (2 * Real.Gamma γ)⁻¹ * G2 (a - s)
        = ((2 * Real.Gamma γ)⁻¹ * (a - s) ^ (-(1 / 2 : ℝ))) *
            ((a - s) ^ (-(1 / 2 : ℝ)) * (-Real.log (a - s)) ^ (-(3 / 4 : ℝ))) := by
          dsimp only [G2]
          rw [← hprod_pow]; ring
      _ ≤ subdiffusionSourceKernel γ lam (t - s) *
            ((a - s) ^ (-(1 / 2 : ℝ)) * (-Real.log (a - s)) ^ (-(3 / 4 : ℝ))) := by
          refine mul_le_mul_of_nonneg_right hker_lb ?_
          exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hs_a).le _)
            (Real.rpow_nonneg hlu_as _)
  have hlog_mono : (-Real.log (2 * ε₀)) ^ (1 / 4 : ℝ) ≤
      (-Real.log (2 * (a - t))) ^ (1 / 4 : ℝ) := by
    refine Real.rpow_le_rpow ?_ ?_ (by norm_num)
    · have h2ε₀_lt_1 : 2 * ε₀ ≤ 1 := h2ε₀_lt_δ₀.le.trans (hδ₀_le_a.trans ha_lt_one.le)
      linarith [Real.log_nonpos (by positivity) h2ε₀_lt_1]
    · exact neg_le_neg (Real.log_le_log (by positivity) (by linarith [ht_Ioo.1]))
  have hL_gt : M < L_sub := by
    have h1 : B < (-Real.log (2 * (a - t))) ^ (1 / 4 : ℝ) := hε₀_B.trans_le hlog_mono
    have hpos4 : 0 < 4 * (2 * Real.Gamma γ)⁻¹ := by positivity
    dsimp only [B, L_sub] at h1 ⊢
    nlinarith [mul_lt_mul_of_pos_left h1 hpos4,
      mul_div_cancel₀ (M + 1) hpos4.ne']
  have hsol_ge : L_sub ≤ scalarSubdiffusionSol γ lam 0 f t := by
    dsimp only [scalarSubdiffusionSol_apply]
    rw [zero_mul, zero_add]
    exact hlower_sub.trans (setIntegral_mono_set hprod_int
      ((ae_restrict_mem measurableSet_Ioo).mono hnonneg_t) (Eventually.of_forall hsub_t))
  have ht_M : |scalarSubdiffusionSol γ lam 0 f t| ≤ M := ht_le_M
  linarith [abs_le.mp ht_M]

end PaperLib.FractionalEvolution
