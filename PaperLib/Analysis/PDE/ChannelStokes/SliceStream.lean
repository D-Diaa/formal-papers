module

public import PaperLib.Analysis.PDE.ChannelStokes.SliceFlux

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Translation

/-!
# Local Slice Stream Function on Finite Channel Slices `S_{a, b}`

This module constructs the vertical stream potential
$$
  \psi(x, y) = \int_{-1}^y w_0(x, s)\,ds
$$
on any finite rectangular channel slice $S_{a, b} = (a, b) \times (-1, 1)$ ($a < b$) for any
divergence-free velocity field $w \in W^{1,2}(S_{a, b}; \mathbb{R}^2)$ with zero wall trace on
$y = \pm 1$ and zero cross-sectional flux at a base cross-section $x_0 \in (a, b)$.

## Main declarations

* `PaperLib.Analysis.PDE.ChannelStokes.exists_sliceStreamFn`: proves that
  $\psi \in W^{1,2}(S_{a, b})$ satisfies $\psi(p) = \int_{-1}^{p_1} w_0(p_0, s)\,ds$ almost
  everywhere, $\partial_y \psi = w_0$, $\partial_x \psi = -w_1$,
  $\|\psi\|_{L^2(S_{a, b})} \le 2 \|w_0\|_{L^2(S_{a, b})}$, and `HasZeroWallTraceSlice a b ψ`.
-/

public section

noncomputable section

open MeasureTheory Topology TopologicalSpace Filter Set Function
open scoped ContDiff Distributions ENNReal InnerProductSpace

open TauCeti TauCeti.PDE.ChannelStokes

namespace PaperLib.Analysis.PDE.ChannelStokes

section SliceStreamPotential

private abbrev sliceRef3 : Opens (EuclideanSpace ℝ (Fin 2)) := channelSlice (-1 : ℝ) 2

private abbrev μYSlice : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)

private lemma prodToStripEquiv_symm_fst_loc (p : EuclideanSpace ℝ (Fin 2)) :
    (prodToStripEquiv.symm p).1 = p 0 := by
  simpa only [prodToStripEquiv_apply, pt2D_zero] using
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (prodToStripEquiv.apply_symm_apply p)

private lemma prodToStripEquiv_symm_snd_loc (p : EuclideanSpace ℝ (Fin 2)) :
    (prodToStripEquiv.symm p).2 = p 1 := by
  simpa only [prodToStripEquiv_apply, pt2D_one] using
    congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (prodToStripEquiv.apply_symm_apply p)

private lemma ae_prod_fst_loc {μ ν : Measure ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ q : ℝ × ℝ ∂(μ.prod ν), P q.1 :=
  Measure.quasiMeasurePreserving_fst.ae hP

private lemma ae_prod_snd_loc {μ ν : Measure ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ q : ℝ × ℝ ∂(μ.prod ν), P q.2 :=
  Measure.quasiMeasurePreserving_snd.ae hP

private lemma isFiniteMeasure_channelSlice_loc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isFiniteMeasure_restrict.2 ((isBounded_channelSlice a b).measure_lt_top.ne)

private lemma continuous_pt2D_snd_stream (x : ℝ) : Continuous (fun t : ℝ ↦ pt2D x t) := by
  have h : (fun t : ℝ ↦ pt2D x t) = fun t ↦ x • eX + t • eY := by
    ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
  rw [h]; fun_prop

private lemma proj0_contDiff_stream : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma memLp_indicator_top (a b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp ((channelSlice a b : Set _).indicator f) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)) := by
  rw [Opens.coe_top, Measure.restrict_univ]
  exact (memLp_indicator_iff_restrict
    (measurableSet_channelSlice a b).nullMeasurableSet).2 hf

private lemma locallyIntegrableOn_top_of_memLp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _))) :
    LocallyIntegrableOn f ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _) volume := by
  have h1 : MemLp f 2 volume := by simpa only [Opens.coe_top, Measure.restrict_univ] using hf
  exact (h1.locallyIntegrable one_le_two).locallyIntegrableOn _

private lemma hasDerivAt_pt2D_snd_stream {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x y : ℝ) :
    HasDerivAt (fun t ↦ f (pt2D x t)) (fderiv ℝ f (pt2D x y) eY) y := by
  have hpt : HasDerivAt (fun t ↦ pt2D x t) eY y := by
    have h : (fun t ↦ pt2D x t) = fun t ↦ x • eX + t • eY := by
      ext t i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
    rw [h]; simpa using ((hasDerivAt_id y).smul_const eY).const_add (x • eX)
  exact (hf.differentiable (by simp) (pt2D x y)).hasFDerivAt.comp_hasDerivAt y hpt

private lemma memLp_pt2D_of_memLp {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun p ↦ pt2D (f p) (g p)) 2 μ := by
  have hsm : AEStronglyMeasurable (fun p ↦ pt2D (f p) (g p)) μ := by
    have h : (fun p ↦ pt2D (f p) (g p)) = fun p ↦ f p • eX + g p • eY := by
      ext p i; fin_cases i <;> simp [pt2D_def, eX_def, eY_def]
    rw [h]
    exact (hf.aestronglyMeasurable.smul_const eX).add (hg.aestronglyMeasurable.smul_const eY)
  refine (memLp_two_iff_integrable_sq_norm hsm).2 ?_
  have hsq : (fun p ↦ ‖pt2D (f p) (g p)‖ ^ 2) = fun p ↦ ‖f p‖ ^ 2 + ‖g p‖ ^ 2 := by
    ext p; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [pt2D_zero, pt2D_one]
  rw [hsq]; exact (hf.integrable_norm_pow two_ne_zero).add (hg.integrable_norm_pow two_ne_zero)

private lemma memLp_of_continuous_slice (a b : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f) :
    MemLp f 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_channelSlice_loc a b
  obtain ⟨M, hM⟩ :=
    (isBounded_channelSlice a b).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable (max M 0) ?_
  filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
  exact (hM p (subset_closure hp)).trans (le_max_left _ _)

private lemma memLp_mul_continuous_slice (a b : ℝ) {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (fun p ↦ f p * g p) 2
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  obtain ⟨M, hM⟩ :=
    (isBounded_channelSlice a b).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine hg.of_le_mul (c := max M 0) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hM p (subset_closure hp)).trans (le_max_left _ _))
    (norm_nonneg _)

private lemma integrable_mul_continuous_slice_stream (a b : ℝ)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    Integrable (fun p ↦ f p * g p)
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure
      (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_channelSlice_loc a b
  obtain ⟨M, hM⟩ :=
    (isBounded_channelSlice a b).isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine (hg.integrable one_le_two).bdd_mul (c := max M 0) hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_channelSlice a b)] with p hp
  exact (hM p (subset_closure hp)).trans (le_max_left _ _)

private lemma sliceStream_memLp_and_bound {a b : ℝ} (hab : a ≤ b)
    (g₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg₀_mem : MemLp g₀ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))))) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 2) ↦ ∫ s in (-1 : ℝ)..p 1, g₀ (pt2D (p 0) s))
        2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ∫ p in (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))),
          (∫ s in (-1 : ℝ)..p 1, g₀ (pt2D (p 0) s)) ^ 2 ≤
        4 * ∫ p in (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2))), (g₀ p) ^ 2 := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μYSlice := isFiniteMeasure_restrict_Ioo (-1) 1
  have : IsFiniteMeasure μΩ := isFiniteMeasure_channelSlice_loc a b
  have hg₀_fib : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      MemLp (fun y ↦ g₀ (pt2D x y)) 2 μYSlice := fiber_memLp_channelSlice a b hg₀_mem
  let ψFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..p 1, g₀ (pt2D (p 0) s)
  have hg₀_prod_sm : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ g₀ (pt2D q.1 q.2))
      ((volume.restrict (Ioo a b)).prod μYSlice) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply] using
      hg₀_mem.aestronglyMeasurable.comp_measurePreserving (mpProdSlice a b)
  let g₀_sm : ℝ × ℝ → ℝ := hg₀_prod_sm.mk _
  have hg₀_sm_meas : StronglyMeasurable g₀_sm := hg₀_prod_sm.stronglyMeasurable_mk
  have hg₀_sm_fib : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      (fun s ↦ g₀ (pt2D x s)) =ᵐ[μYSlice] fun s ↦ g₀_sm (x, s) :=
    Measure.ae_ae_of_ae_prod hg₀_prod_sm.ae_eq_mk
  have hψ_prod_sm : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦ ∫ s in (-1 : ℝ)..q.2, g₀ (pt2D q.1 s))
      ((volume.restrict (Ioo a b)).prod μYSlice) := by
    let F : (ℝ × ℝ) × ℝ → ℝ :=
      fun ⟨q, s⟩ ↦ if s ≤ q.2 then g₀_sm (q.1, s) else 0
    have hF_meas : StronglyMeasurable F := by
      have hs : MeasurableSet {p : (ℝ × ℝ) × ℝ | p.2 ≤ p.1.2} :=
        measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
      exact StronglyMeasurable.ite hs
        (hg₀_sm_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        stronglyMeasurable_const
    refine (hF_meas.integral_prod_right' (ν := μYSlice)).aestronglyMeasurable.congr ?_
    filter_upwards [ae_prod_fst_loc hg₀_sm_fib,
      ae_prod_snd_loc (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with q hq hy
    rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo]
    have hsub : Ioo (-1 : ℝ) q.2 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_right hy.2.le
    have heq_int : ∫ s, F (q, s) ∂μYSlice = ∫ s in Ioo (-1 : ℝ) q.2, g₀_sm (q.1, s) := by
      rw [← Measure.restrict_restrict_of_subset hsub]
      have hRHS : ∫ s in Ioo (-1 : ℝ) q.2, g₀_sm (q.1, s) ∂μYSlice =
          ∫ s, (Ioo (-1 : ℝ) q.2).indicator (fun s ↦ g₀_sm (q.1, s)) s ∂μYSlice :=
        (MeasureTheory.integral_indicator (measurableSet_Ioo (a := (-1 : ℝ)) (b := q.2))).symm
      rw [hRHS]
      refine integral_congr_ae ?_
      have hne_ae : ∀ᵐ s : ℝ ∂volume, s ≠ q.2 := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
        ae_restrict_of_ae hne_ae] with s hss hne
      dsimp only [F]
      by_cases hlt : s < q.2
      · have hmem : s ∈ Ioo (-1 : ℝ) q.2 := ⟨hss.1, hlt⟩
        rw [indicator_of_mem hmem]; simp only [hlt.le, ↓reduceIte]
      · have hnmem : s ∉ Ioo (-1 : ℝ) q.2 := fun hm ↦ hlt hm.2
        rw [indicator_of_notMem hnmem]
        split_ifs with hle
        · exact absurd (lt_of_le_of_ne hle hne) hlt
        · rfl
    rw [heq_int]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub hq.symm)
  have hψ_sm : AEStronglyMeasurable ψFun μΩ := by
    refine (hψ_prod_sm.comp_measurePreserving (mpProdSlice a b).symm).congr
      (.of_forall fun p ↦ ?_)
    simp only [Function.comp_def, prodToStripEquiv_symm_fst_loc, prodToStripEquiv_symm_snd_loc,
      ψFun]
  have hg₀_prod_sq : Integrable (fun q : ℝ × ℝ ↦ (g₀ (pt2D q.1 q.2)) ^ 2)
      ((volume.restrict (Ioo a b)).prod μYSlice) := by
    simpa only [Function.comp_def, prodToStripEquiv_apply, Real.norm_eq_abs, sq_abs] using
      (mpProdSlice a b).integrable_comp_of_integrable (hg₀_mem.integrable_norm_pow two_ne_zero)
  have hψ_sq_bound :
      Integrable (fun p ↦ (ψFun p) ^ 2) μΩ ∧
        ∫ p in (Ω : Set _), (ψFun p) ^ 2 ≤ 4 * ∫ p in (Ω : Set _), (g₀ p) ^ 2 := by
    have hdom_int : Integrable
        (fun q : ℝ × ℝ ↦ 2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D q.1 s)) ^ 2)
        ((volume.restrict (Ioo a b)).prod μYSlice) := by
      have h1d : Integrable (fun x : ℝ ↦ 2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D x s)) ^ 2)
          (volume.restrict (Ioo a b)) := by
        refine (hg₀_prod_sq.integral_prod_left.const_mul (2 : ℝ)).congr
          (.of_forall fun x ↦ ?_)
        dsimp only
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
          integral_Ioc_eq_integral_Ioo]
      simpa only [mul_one] using h1d.mul_prod (integrable_const (1 : ℝ) (μ := μYSlice))
    have hle_prod : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μYSlice),
        ‖(ψFun (pt2D q.1 q.2)) ^ 2‖ ≤ 2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D q.1 s)) ^ 2 := by
      filter_upwards [ae_prod_fst_loc hg₀_fib,
        ae_prod_snd_loc (ae_restrict_mem (μ := volume) measurableSet_Ioo)] with q hq hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hsub : Ioo (-1 : ℝ) q.2 ⊆ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_right hy.2.le
      have habs : |ψFun (pt2D q.1 q.2)| ≤ ∫ s in (-1 : ℝ)..1, |g₀ (pt2D q.1 s)| := by
        dsimp only [ψFun]; rw [pt2D_zero, pt2D_one]
        calc |∫ s in (-1 : ℝ)..q.2, g₀ (pt2D q.1 s)|
            ≤ ∫ s in (-1 : ℝ)..q.2, |g₀ (pt2D q.1 s)| :=
              intervalIntegral.abs_integral_le_integral_abs hy.1.le
          _ ≤ ∫ s in (-1 : ℝ)..1, |g₀ (pt2D q.1 s)| := by
              rw [intervalIntegral.integral_of_le hy.1.le, integral_Ioc_eq_integral_Ioo,
                intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
                integral_Ioc_eq_integral_Ioo]
              exact setIntegral_mono_set (hq.integrable one_le_two).abs
                (.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall hsub)
      calc (ψFun (pt2D q.1 q.2)) ^ 2 = |ψFun (pt2D q.1 q.2)| ^ 2 := (sq_abs _).symm
        _ ≤ (∫ s in (-1 : ℝ)..1, |g₀ (pt2D q.1 s)|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D q.1 s)) ^ 2 :=
            (by simpa only [sub_neg_eq_add, one_add_one_eq_two] using
              sq_intervalIntegral_abs_le (by norm_num : (-1 : ℝ) ≤ 1) hq)
    have hψ_prod_sq_int : Integrable (fun q : ℝ × ℝ ↦ (ψFun (pt2D q.1 q.2)) ^ 2)
        ((volume.restrict (Ioo a b)).prod μYSlice) :=
      hdom_int.mono' ((hψ_prod_sm.pow 2).congr
        (.of_forall fun ⟨x, y⟩ ↦ by simp [ψFun, pt2D_zero, pt2D_one])) hle_prod
    have hψ_sq_int : Integrable (fun p ↦ (ψFun p) ^ 2) μΩ := by
      refine ((mpProdSlice a b).symm.integrable_comp_of_integrable hψ_prod_sq_int).congr
        (.of_forall fun p ↦ ?_)
      simp only [Function.comp_def, prodToStripEquiv_symm_fst_loc, prodToStripEquiv_symm_snd_loc,
        pt2D_coords]
    refine ⟨hψ_sq_int, ?_⟩
    have hle_prod' : ∀ᵐ q : ℝ × ℝ ∂((volume.restrict (Ioo a b)).prod μYSlice),
        (ψFun (pt2D q.1 q.2)) ^ 2 ≤ 2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D q.1 s)) ^ 2 :=
      hle_prod.mono fun q hq ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hq
        exact hq
    have hI_le : ∫ q, (ψFun (pt2D q.1 q.2)) ^ 2
          ∂((volume.restrict (Ioo a b)).prod μYSlice) ≤
        ∫ q, (2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D q.1 s)) ^ 2)
          ∂((volume.restrict (Ioo a b)).prod μYSlice) :=
      integral_mono_ae hψ_prod_sq_int hdom_int hle_prod'
    have hL : ∫ p in (Ω : Set _), (ψFun p) ^ 2 =
        ∫ q, (ψFun (pt2D q.1 q.2)) ^ 2 ∂((volume.restrict (Ioo a b)).prod μYSlice) := by
      rw [← (mpProdSlice a b).integral_comp']
      exact integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [prodToStripEquiv_apply])
    have hR : ∫ q, (2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D q.1 s)) ^ 2)
          ∂((volume.restrict (Ioo a b)).prod μYSlice) =
        4 * ∫ p in (Ω : Set _), (g₀ p) ^ 2 := by
      rw [integral_prod _ hdom_int]
      have hconst (x : ℝ) :
          ∫ _ : ℝ, (2 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D x s)) ^ 2) ∂μYSlice =
          4 * ∫ s in (-1 : ℝ)..1, (g₀ (pt2D x s)) ^ 2 := by
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ,
          Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
        ring
      simp_rw [hconst, integral_const_mul]
      rw [integral_slice_eq_iterated hab (by
        simpa only [Real.norm_eq_abs, sq_abs] using hg₀_mem.integrable_norm_pow two_ne_zero),
        intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    rw [hL, ← hR]; exact hI_le
  have hψ_mem : MemLp ψFun 2 μΩ := memLp_two_iff_integrable_sq hψ_sm |>.2 hψ_sq_bound.1
  exact ⟨hψ_mem, hψ_sq_bound.2⟩

private lemma sliceStream_ibp_x_horiz {a b : ℝ} (hab : a ≤ b)
    (w : Fin 2 → Wkp volume (channelSlice a b) 2 1)
    (hw_wall : ∀ i : Fin 2, HasZeroWallTraceSlice a b (w i))
    (hw_div : weakDivL w = 0)
    (hψ_mem : MemLp
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∫ s in (-1 : ℝ)..p 1,
          (Wkp.value 1 (w 0) : EuclideanSpace ℝ (Fin 2) → ℝ) (pt2D (p 0) s))
      2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hfib_Ioc : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b →
      MemLp (fun y ↦ (Wkp.value 1 (w 0) : EuclideanSpace ℝ (Fin 2) → ℝ) (pt2D x y))
        2 μYSlice ∧
        ∫ y in (-1 : ℝ)..1,
          (Wkp.value 1 (w 0) : EuclideanSpace ℝ (Fin 2) → ℝ) (pt2D x y) = 0)
    (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hΦ : ContDiff ℝ ∞ Φ)
    {c d : ℝ} (hc : a < c) (hd : d < b)
    (hΦ_supp : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0 < c ∨ d < p 0) → Φ p = 0) :
    ∫ p in (channelSlice a b : Set _),
        fderiv ℝ Φ p eX *
          (∫ s in (-1 : ℝ)..p 1,
            (Wkp.value 1 (w 0) : EuclideanSpace ℝ (Fin 2) → ℝ) (pt2D (p 0) s)) =
      ∫ p in (channelSlice a b : Set _),
        Φ p * (Wkp.value 1 (w 1) : EuclideanSpace ℝ (Fin 2) → ℝ) p := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μYSlice := isFiniteMeasure_restrict_Ioo (-1) 1
  have : IsFiniteMeasure μΩ := isFiniteMeasure_channelSlice_loc a b
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := Wkp.value 1 (w 0)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := Wkp.value 1 (w 1)
  have hg₀_mem : MemLp g₀ 2 μΩ := Lp.memLp (Wkp.value 1 (w 0))
  let ψFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..p 1, g₀ (pt2D (p 0) s)
  obtain ⟨hH_cont, hHx_cont, hweak_Hy, hweak_Hx⟩ := hasWeakLineDerivOn_vertPrim_smooth hab hΦ
  let H : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..p 1, Φ (pt2D (p 0) s)
  let Hx : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦
    ∫ s in (-1 : ℝ)..p 1, fderiv ℝ Φ (pt2D (p 0) s) eX
  have hH_mem : MemLp H 2 μΩ := memLp_of_continuous_slice a b hH_cont
  have hHx_mem : MemLp Hx 2 μΩ := memLp_of_continuous_slice a b hHx_cont
  have hΦ_mem : MemLp Φ 2 μΩ := memLp_of_continuous_slice a b hΦ.continuous
  let δ : ℝ := min ((c - a) / 2) ((b - d) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let β : ℝ → ℝ := fun x ↦
    Real.smoothTransition (2 * (x - (c - δ)) / δ) *
      Real.smoothTransition (2 * ((d + δ) - x) / δ)
  have hβ_cd : ContDiff ℝ ∞ β := by unfold β; fun_prop
  have hβ_supp : Function.support β ⊆ Icc (c - δ) (d + δ) := fun x hx ↦
    ⟨by by_contra h
        exact hx (mul_eq_zero_of_left
          (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)) _),
     by by_contra h
        exact hx (mul_eq_zero_of_right _
          (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)))⟩
  have hβ_cs : HasCompactSupport β :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hβ_supp
  have hβ_tsupp : tsupport β ⊆ Ioo a b :=
    (closure_minimal hβ_supp isClosed_Icc).trans fun x hx ↦
      ⟨by linarith [hx.1, min_le_left ((c - a) / 2) ((b - d) / 2)],
       by linarith [hx.2, min_le_right ((c - a) / 2) ((b - d) / 2)]⟩
  have hβ_one {x : ℝ} (h1 : c - δ / 2 ≤ x) (h2 : x ≤ d + δ / 2) : β x = 1 := by
    dsimp only [β]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ_pos]; linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ_pos]; linarith), one_mul]
  have hβ'_zero {x : ℝ} (h1 : c ≤ x) (h2 : x ≤ d) : deriv β x = 0 := by
    have hev : β =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by linarith : c - δ / 2 < x) (by linarith : x < d + δ / 2)]
        with t ht
      exact hβ_one ht.1.le ht.2.le
    rw [hev.deriv_eq, deriv_const]
  have hH_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 < c ∨ d < p 0) : H p = 0 := by
    dsimp only [H]
    have hz (s : ℝ) : Φ (pt2D (p 0) s) = 0 :=
      hΦ_supp (pt2D (p 0) s) (by simpa [pt2D_zero] using hp)
    simp [hz]
  have hΦx_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 < c ∨ d < p 0) :
      fderiv ℝ Φ p eX = 0 := by
    have hev : Φ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 0 < c ∨ d < q 0} :=
        (isOpen_Iio.preimage proj0_contDiff_stream.continuous).union
          (isOpen_Ioi.preimage proj0_contDiff_stream.continuous)
      filter_upwards [hopen.mem_nhds hp] with q hq
      exact hΦ_supp q hq
    rw [hev.fderiv_eq]; simp
  have hHx_zero {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 < c ∨ d < p 0) : Hx p = 0 := by
    dsimp only [Hx]
    have hz (s : ℝ) : fderiv ℝ Φ (pt2D (p 0) s) eX = 0 :=
      hΦx_zero (by simpa [pt2D_zero] using hp)
    simp [hz]
  have hstep1 : ∫ p in (Ω : Set _), Φ p * g₁ p =
      -∫ p in (Ω : Set _), H p * (partYL 0 (w 1) : _ → ℝ) p := by
    have hibp := integral_hasWeakLineDerivOn_mul_wkp0_slice a b hH_mem hΦ_mem hweak_Hy
      ((hasZeroWallTraceSlice_def a b (w 1)).1 (hw_wall 1) β hβ_cd hβ_cs hβ_tsupp)
    have hprod1 := (partX_partY_mul_sep hβ_cd (contDiff_const (c := (1 : ℝ)))
      ((value_horizCutoffSliceL_ae 1 β hβ_cd (w 1)).mono fun p hp ↦ by
        simpa only [mul_one] using hp)).2
    have hL : ∫ p in (Ω : Set _),
        H p * (wkpLineDerivL eY 0 (horizCutoffSliceL 1 β hβ_cd (w 1)) : _ → ℝ) p =
        ∫ p in (Ω : Set _), H p * (partYL 0 (w 1) : _ → ℝ) p := by
      refine integral_congr_ae ?_
      filter_upwards [hprod1] with p hp
      rw [← partYL_def, hp]; simp only [deriv_const', mul_zero, zero_mul, add_zero, mul_one]
      by_cases hbad : p 0 < c ∨ d < p 0
      · rw [hH_zero hbad, zero_mul, zero_mul]
      · push Not at hbad
        rw [hβ_one (by linarith [hbad.1]) (by linarith [hbad.2]), one_mul]
    have hR : ∫ p in (Ω : Set _),
        Φ p * (Wkp.value 1 (horizCutoffSliceL 1 β hβ_cd (w 1)) : _ → ℝ) p =
        ∫ p in (Ω : Set _), Φ p * g₁ p := by
      refine integral_congr_ae ?_
      filter_upwards [value_horizCutoffSliceL_ae 1 β hβ_cd (w 1)] with p hp
      rw [hp]
      by_cases hbad : p 0 < c ∨ d < p 0
      · rw [hΦ_supp p hbad, zero_mul, zero_mul]
      · push Not at hbad
        rw [hβ_one (by linarith [hbad.1]) (by linarith [hbad.2]), one_mul]
    rw [hL, hR] at hibp; linarith
  have hstep2 : -∫ p in (Ω : Set _), H p * (partYL 0 (w 1) : _ → ℝ) p =
      ∫ p in (Ω : Set _), H p * (partXL 0 (w 0) : _ → ℝ) p := by
    have hdiv_ae : (weakDivL w : _ → ℝ) =ᵐ[μΩ] 0 := by
      rw [hw_div]; exact Lp.coeFn_zero _ _ _
    rw [weakDivL_def] at hdiv_ae
    have heq : (fun p ↦ -(H p * (partYL 0 (w 1) : _ → ℝ) p)) =ᵐ[μΩ]
        fun p ↦ H p * (partXL 0 (w 0) : _ → ℝ) p := by
      filter_upwards [hdiv_ae, Lp.coeFn_add (partXL 0 (w 0)) (partYL 0 (w 1))] with p hd hadd
      have hsum0 : partXL 0 (w 0) p + partYL 0 (w 1) p = 0 := by
        have h0' : (partXL 0 (w 0) + partYL 0 (w 1)) p = 0 := hd
        rwa [hadd, Pi.add_apply] at h0'
      linear_combination -H p * hsum0
    rw [← integral_neg]; exact integral_congr_ae heq
  have hstep3 : ∫ p in (Ω : Set _), H p * (partXL 0 (w 0) : _ → ℝ) p =
      -∫ p in (Ω : Set _), Hx p * g₀ p := by
    have hibp := integral_hasWeakLineDerivOn_mul_wkp0_slice a b hH_mem hHx_mem hweak_Hx
      ((hasZeroWallTraceSlice_def a b (w 0)).1 (hw_wall 0) β hβ_cd hβ_cs hβ_tsupp)
    have hprod0 := (partX_partY_mul_sep hβ_cd (contDiff_const (c := (1 : ℝ)))
      ((value_horizCutoffSliceL_ae 1 β hβ_cd (w 0)).mono fun p hp ↦ by
        simpa only [mul_one] using hp)).1
    have hL : ∫ p in (Ω : Set _),
        H p * (wkpLineDerivL eX 0 (horizCutoffSliceL 1 β hβ_cd (w 0)) : _ → ℝ) p =
        ∫ p in (Ω : Set _), H p * (partXL 0 (w 0) : _ → ℝ) p := by
      refine integral_congr_ae ?_
      filter_upwards [hprod0] with p hp
      rw [← partXL_def, hp]; simp only [mul_one]
      by_cases hbad : p 0 < c ∨ d < p 0
      · rw [hH_zero hbad, zero_mul, zero_mul]
      · push Not at hbad
        rw [hβ_one (by linarith [hbad.1]) (by linarith [hbad.2]),
          hβ'_zero hbad.1 hbad.2, one_mul, zero_mul, add_zero]
    have hR : ∫ p in (Ω : Set _),
        Hx p * (Wkp.value 1 (horizCutoffSliceL 1 β hβ_cd (w 0)) : _ → ℝ) p =
        ∫ p in (Ω : Set _), Hx p * g₀ p := by
      refine integral_congr_ae ?_
      filter_upwards [value_horizCutoffSliceL_ae 1 β hβ_cd (w 0)] with p hp
      rw [hp]
      by_cases hbad : p 0 < c ∨ d < p 0
      · rw [hHx_zero hbad, zero_mul, zero_mul]
      · push Not at hbad
        rw [hβ_one (by linarith [hbad.1]) (by linarith [hbad.2]), one_mul]
    rw [hL, hR] at hibp; exact hibp
  have hstep4 : ∫ p in (Ω : Set _), fderiv ℝ Φ p eX * ψFun p =
      -∫ p in (Ω : Set _), Hx p * g₀ p := by
    have hΦx_cont : Continuous (fun p ↦ fderiv ℝ Φ p eX) :=
      (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [integral_slice_eq_iterated hab
          (integrable_mul_continuous_slice_stream a b hΦx_cont hψ_mem),
      integral_slice_eq_iterated hab
          (integrable_mul_continuous_slice_stream a b hHx_cont hg₀_mem),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfib_Ioc] with x hx_in hxI
    obtain ⟨hx_mem, hx_zero⟩ := hx_in hxI
    have hd_Hx (y : ℝ) :
        HasDerivAt (fun t ↦ Hx (pt2D x t)) (fderiv ℝ Φ (pt2D x y) eX) y := by
      have h1 : (fun t ↦ Hx (pt2D x t)) =
          fun t ↦ ∫ s in (-1 : ℝ)..t, fderiv ℝ Φ (pt2D x s) eX := by
        ext t; simp [Hx, pt2D_zero, pt2D_one]
      rw [h1]
      exact intervalIntegral.integral_hasDerivAt_right
        ((hΦx_cont.comp (continuous_pt2D_snd_stream x)).intervalIntegrable _ _)
        ((hΦx_cont.comp (continuous_pt2D_snd_stream x)).stronglyMeasurableAtFilter _ _)
        (hΦx_cont.comp (continuous_pt2D_snd_stream x)).continuousAt
    simpa only [ψFun, Hx, pt2D_zero, pt2D_one, Function.comp_apply] using
      intervalIntegral_deriv_mul_zeroFlux_primitive (by norm_num : (-1 : ℝ) ≤ 1)
        (hΦx_cont.comp (continuous_pt2D_snd_stream x)).continuousOn
        (fun y _ ↦ hd_Hx y) (hx_mem.integrable one_le_two) hx_zero
  rw [hstep4, ← hstep3, ← hstep2, ← hstep1]

private lemma wkpTranslateLIE_mem_wkp0 {U V : Opens (EuclideanSpace ℝ (Fin 2))} {s : ℝ}
    (hUV : (U : Set _) = (fun p ↦ p + horizShift s) ⁻¹' (V : Set _))
    {z : Wkp volume V 2 1} (hz : z ∈ wkp0Submodule volume V 2 1) :
    wkpTranslateLIE hUV 1 z ∈ wkp0Submodule volume U 2 1 := by
  have hmaps : MapsTo (· + horizShift (-s)) (V : Set _) (U : Set _) := fun p hp ↦ by
    dsimp only
    rwa [hUV, mem_preimage, horizShift_neg, ← sub_eq_add_neg, sub_add_cancel]
  have hsub : (wkp0Submodule volume V 2 1 : Set (Wkp volume V 2 1)) ⊆
      (wkpTranslateLIE hUV 1) ⁻¹' (wkp0Submodule volume U 2 1 : Set (Wkp volume U 2 1)) := by
    refine wkp0Submodule_subset_of_isClosed 1
      ((wkp0Submodule volume U 2 1).isClosed.preimage (wkpTranslateLIE hUV 1).continuous) fun φ ↦ ?_
    change wkpTranslateLIE hUV 1 (Wkp.ofTestFunctionₗ 1 φ) ∈ wkp0Submodule volume U 2 1
    have heq : wkpTranslateLIE hUV 1 (Wkp.ofTestFunctionₗ 1 φ) =
        Wkp.ofTestFunctionₗ 1 (translateTestFunction hmaps φ) := by
      apply Wkp.ext 1; apply Lp.ext
      have hmp : MeasurePreserving (fun p ↦ p + horizShift s)
          (volume.restrict (U : Set _)) (volume.restrict (V : Set _)) := by
        have h5 := (measurePreserving_add_right volume (horizShift s)).restrict_preimage
          V.isOpen.measurableSet
        rwa [← hUV] at h5
      filter_upwards [value_wkpTranslateLIE_ae hUV 1 (Wkp.ofTestFunctionₗ 1 φ),
        hmp.quasiMeasurePreserving.ae (testFunctionLp_apply_ae (mu := volume) 2 φ),
        testFunctionLp_apply_ae (mu := volume) 2 (translateTestFunction hmaps φ)]
        with p hpa hpb hpc
      rw [Wkp.value_ofTestFunctionₗ] at hpa ⊢
      rw [hpa, hpb, hpc, translateTestFunction_apply, horizShift_neg, sub_neg_eq_add]
    rw [heq]; exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 _
  exact hsub hz

private lemma mem_wkp0_channelSlice_of_extend_top_small {a b c d : ℝ}
    (hc : a < c) (hd : d < b) (hdc : d - c ≤ 1)
    {u : Wkp volume (channelSlice a b) 2 1} {uTop : Wkp volume ⊤ 2 1}
    (hres : Wkp.restrictL (le_top : channelSlice a b ≤ ⊤) 1 uTop = u)
    (hsupp : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
      (p 0 < c ∨ d < p 0 ∨ p 1 ≤ -1 ∨ 1 ≤ p 1) → Wkp.value 1 uTop p = 0) :
    u ∈ wkp0Submodule volume (channelSlice a b) 2 1 := by
  let μTop : Measure (EuclideanSpace ℝ (Fin 2)) :=
    volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)))
  have hμTop_eq : μTop = volume := by simp only [μTop, Opens.coe_top, Measure.restrict_univ]
  let s : ℝ := c - 1 / 2
  let uTopS : Wkp volume ⊤ 2 1 := Wkp.translate (horizShift s) 1 uTop
  have htr_ae : (Wkp.value 1 uTopS : _ → ℝ) =ᵐ[volume]
      fun p ↦ Wkp.value 1 uTop (p + horizShift s) := by
    have h0 : (Wkp.value 1 uTopS : _ → ℝ) =ᵐ[μTop]
        fun p ↦ Wkp.value 1 uTop (p + horizShift s) := by
      dsimp only [uTopS]; rw [Wkp.value_translate]
      exact Measure.coeFn_translateLp (horizShift s) (Wkp.value 1 uTop)
    exact Filter.EventuallyEq.filter_mono h0 (by rw [hμTop_eq])
  have hsuppS : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
      (p 0 < (1 / 2 : ℝ) ∨ (3 / 2 : ℝ) < p 0 ∨ p 1 ≤ -1 ∨ 1 ≤ p 1) →
        Wkp.value 1 uTopS p = 0 := by
    have hmp : MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ p + horizShift s)
        volume volume := measurePreserving_add_right volume (horizShift s)
    filter_upwards [htr_ae, hmp.quasiMeasurePreserving.ae hsupp] with p h1 h2 hbad
    rw [h1]
    apply h2
    have hx0 : (p + horizShift s) 0 = p 0 + s := by
      simp only [PiLp.add_apply, horizShift_apply_zero]
    have hx1 : (p + horizShift s) 1 = p 1 := by
      simp only [PiLp.add_apply, horizShift_apply_one, add_zero]
    rcases hbad with h | h | h | h
    · exact Or.inl (by dsimp only [s] at hx0; linarith)
    · exact Or.inr (Or.inl (by dsimp only [s] at hx0; linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have huS_mem : Wkp.restrictL (le_top : sliceRef3 ≤ ⊤) 1 uTopS ∈
      wkp0Submodule volume sliceRef3 2 1 :=
    mem_wkp0_channelSlice_of_extend_top (by norm_num) (by norm_num) rfl hsuppS
  have hUV : (channelSlice (s - 1) (s + 2) : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun p ↦ p + horizShift (-s)) ⁻¹' (sliceRef3 : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp only [SetLike.mem_coe, mem_channelSlice_iff, mem_preimage, PiLp.add_apply,
      horizShift_apply_zero, horizShift_apply_one, add_zero]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩
  let uShift : Wkp volume (channelSlice (s - 1) (s + 2)) 2 1 :=
    wkpTranslateLIE hUV 1 (Wkp.restrictL (le_top : sliceRef3 ≤ ⊤) 1 uTopS)
  have huShift_mem : uShift ∈ wkp0Submodule volume (channelSlice (s - 1) (s + 2)) 2 1 :=
    wkpTranslateLIE_mem_wkp0 hUV huS_mem
  let a' : ℝ := max a (s - 1)
  let b' : ℝ := min b (s + 2)
  have ha'c : a' < c := max_lt hc (by dsimp only [s]; linarith)
  have hdb' : d < b' := lt_min hd (by dsimp only [s]; linarith)
  let δ : ℝ := min ((c - a') / 2) ((b' - d) / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  let β : ℝ → ℝ := fun x ↦
    Real.smoothTransition (2 * (x - (c - δ)) / δ) *
      Real.smoothTransition (2 * ((d + δ) - x) / δ)
  have hβ_cd : ContDiff ℝ ∞ β := by unfold β; fun_prop
  have hβ_supp : Function.support β ⊆ Icc (c - δ) (d + δ) := fun x hx ↦
    ⟨by by_contra h
        exact hx (mul_eq_zero_of_left
          (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)) _),
     by by_contra h
        exact hx (mul_eq_zero_of_right _
          (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)))⟩
  have hβ_tsupp : tsupport β ⊆ Ioo a' b' :=
    (closure_minimal hβ_supp isClosed_Icc).trans fun x hx ↦
      ⟨by linarith [hx.1, min_le_left ((c - a') / 2) ((b' - d) / 2)],
       by linarith [hx.2, min_le_right ((c - a') / 2) ((b' - d) / 2)]⟩
  have hβ_one {x : ℝ} (h1 : c ≤ x) (h2 : x ≤ d) : β x = 1 := by
    dsimp only [β]
    rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ_pos]; linarith),
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ_pos]; linarith), one_mul]
  let hsub_shift : channelSlice a' b' ≤ channelSlice (s - 1) (s + 2) :=
    channelSlice_mono (le_max_right _ _) (min_le_right _ _)
  let hsub_ab : channelSlice a' b' ≤ channelSlice a b :=
    channelSlice_mono (le_max_left _ _) (min_le_left _ _)
  let T : Wkp volume (channelSlice (s - 1) (s + 2)) 2 1 →L[ℝ] Wkp volume (channelSlice a' b') 2 1 :=
    (Wkp.restrictL hsub_shift 1).comp (horizCutoffSliceL 1 β hβ_cd)
  have hT_mem : T uShift ∈ wkp0Submodule volume (channelSlice a' b') 2 1 := by
    have hsub : (wkp0Submodule volume (channelSlice (s - 1) (s + 2)) 2 1 :
          Set (Wkp volume (channelSlice (s - 1) (s + 2)) 2 1)) ⊆
        T ⁻¹' (wkp0Submodule volume (channelSlice a' b') 2 1 :
          Set (Wkp volume (channelSlice a' b') 2 1)) := by
      refine wkp0Submodule_subset_of_isClosed 1
        ((wkp0Submodule volume (channelSlice a' b') 2 1).isClosed.preimage T.continuous) fun φ ↦ ?_
      let ψ : 𝓓(channelSlice a' b', ℝ) :=
        { toFun := fun p ↦ β (p 0) * (φ : _ → ℝ) p
          contDiff' := (hβ_cd.comp proj0_contDiff_stream).mul φ.contDiff
          hasCompactSupport' := φ.hasCompactSupport.mul_left
          tsupport_subset' := fun p hp ↦ by
            have hpβ := hβ_tsupp
              ((tsupport_comp_subset_preimage β proj0_contDiff_stream.continuous)
                (tsupport_mul_subset_left hp))
            have hpφ := φ.tsupport_subset (tsupport_mul_subset_right hp)
            rw [SetLike.mem_coe, mem_channelSlice_iff] at hpφ ⊢
            exact ⟨hpβ.1, hpβ.2, hpφ.2.2.1, hpφ.2.2.2⟩ }
      have heq : T (Wkp.ofTestFunctionₗ 1 φ) = Wkp.ofTestFunctionₗ 1 ψ := by
        apply Wkp.ext 1; apply Lp.ext
        filter_upwards [Wkp.value_restrictL_ae hsub_shift 1
            (horizCutoffSliceL 1 β hβ_cd (Wkp.ofTestFunctionₗ 1 φ)),
          ae_restrict_of_ae_restrict_of_subset hsub_shift
            (value_horizCutoffSliceL_ae 1 β hβ_cd (Wkp.ofTestFunctionₗ 1 φ)),
          ae_restrict_of_ae_restrict_of_subset hsub_shift
            (Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 φ ▸
              testFunctionLp_apply_ae (mu := volume) 2 φ),
          Wkp.value_ofTestFunctionₗ (mu := volume) (p := 2) 1 ψ ▸
            testFunctionLp_apply_ae (mu := volume) 2 ψ] with p h1 h2 h3 h4
        exact h1.trans (h2.trans (by rw [h3]; exact h4.symm))
      change T (Wkp.ofTestFunctionₗ 1 φ) ∈ wkp0Submodule volume (channelSlice a' b') 2 1
      rw [heq]; exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule 1 ψ
    exact hsub huShift_mem
  let uExt : Wkp0 volume (channelSlice a b) 2 1 :=
    Wkp0.extendByZeroₗᵢ hsub_ab 1 ⟨T uShift, hT_mem⟩
  have hu_eq : u = (uExt : Wkp volume (channelSlice a b) 2 1) := by
    apply Wkp.ext 1; apply Lp.ext
    have hmp : MeasurePreserving (fun p ↦ p + horizShift (-s))
        (volume.restrict (channelSlice (s - 1) (s + 2) : Set _))
        (volume.restrict (sliceRef3 : Set _)) := by
      have h5 := (measurePreserving_add_right volume (horizShift (-s))).restrict_preimage
        sliceRef3.isOpen.measurableSet
      rwa [← hUV] at h5
    have hShift_ae : (Wkp.value 1 uShift : _ → ℝ)
        =ᵐ[volume.restrict (channelSlice (s - 1) (s + 2) : Set _)]
        (Wkp.value 1 uTop : _ → ℝ) := by
      filter_upwards [value_wkpTranslateLIE_ae hUV 1
          (Wkp.restrictL (le_top : sliceRef3 ≤ ⊤) 1 uTopS),
        hmp.quasiMeasurePreserving.ae (Wkp.value_restrictL_ae (le_top : sliceRef3 ≤ ⊤) 1 uTopS),
        hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae htr_ae)] with p h1 h2 h3
      rw [h1, h2, h3, horizShift_neg, neg_add_cancel_right]
    have hT_ae : (Wkp.value 1 (T uShift) : _ → ℝ)
        =ᵐ[volume.restrict (channelSlice a' b' : Set _)]
        fun p ↦ β (p 0) * Wkp.value 1 uTop p := by
      filter_upwards [Wkp.value_restrictL_ae hsub_shift 1 (horizCutoffSliceL 1 β hβ_cd uShift),
        ae_restrict_of_ae_restrict_of_subset hsub_shift
          (value_horizCutoffSliceL_ae 1 β hβ_cd uShift),
        ae_restrict_of_ae_restrict_of_subset hsub_shift hShift_ae] with p h1 h2 h3
      dsimp only [T, ContinuousLinearMap.comp_apply]
      rw [h1, h2, h3]
    have hExt_ae := Wkp0.value_extendByZeroₗᵢ hsub_ab 1 ⟨T uShift, hT_mem⟩
    have hCoe_ae := coeFn_extendByZeroLpₗᵢ ℝ (μ := volume)
      (measurableSet_channelSlice a' b').nullMeasurableSet hsub_ab (Wkp.value 1 (T uShift))
    have hT_ind : ((channelSlice a' b' : Set _).indicator (Wkp.value 1 (T uShift) : _ → ℝ))
        =ᵐ[volume.restrict (channelSlice a b : Set _)] (Wkp.value 1 uTop : _ → ℝ) := by
      have hT_ae' : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
          p ∈ (channelSlice a' b' : Set _) →
            Wkp.value 1 (T uShift) p = β (p 0) * Wkp.value 1 uTop p :=
        (ae_restrict_iff' (measurableSet_channelSlice a' b')).1 hT_ae
      filter_upwards [ae_restrict_of_ae hT_ae', ae_restrict_of_ae hsupp,
        ae_restrict_mem (measurableSet_channelSlice a b)] with p hpT hps hpab
      by_cases hpa' : p ∈ (channelSlice a' b' : Set _)
      · rw [indicator_of_mem hpa', hpT hpa']
        by_cases hbad : p 0 < c ∨ d < p 0
        · rw [hps (Or.elim hbad Or.inl (fun h ↦ Or.inr (Or.inl h))), mul_zero]
        · push Not at hbad
          rw [hβ_one hbad.1 hbad.2, one_mul]
      · rw [indicator_of_notMem hpa']
        rw [SetLike.mem_coe, mem_channelSlice_iff] at hpa' hpab
        have hxbad : p 0 < c ∨ d < p 0 := by
          by_contra h
          push Not at h
          exact hpa' ⟨lt_of_lt_of_le ha'c h.1, lt_of_le_of_lt h.2 hdb', hpab.2.2⟩
        exact (hps (Or.elim hxbad Or.inl (fun h ↦ Or.inr (Or.inl h)))).symm
    filter_upwards [Wkp.value_restrictL_ae (le_top : channelSlice a b ≤ ⊤) 1 uTop,
      hCoe_ae, hT_ind] with p h1 h3 h4
    rw [← hres, h1, hExt_ae, h3, h4]
  rw [hu_eq]; exact uExt.2

private lemma sliceStream_zeroWallTrace {a b : ℝ}
    (g₀ g₁ ψFun : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hg₀_mem : MemLp g₀ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hg₁_mem : MemLp g₁ 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hψ_mem : MemLp ψFun 2 (volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hIBP_y_all : ∀ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ∞ Φ →
      ∫ p in (channelSlice a b : Set _), fderiv ℝ Φ p eY * ψFun p =
        -∫ p in (channelSlice a b : Set _), Φ p * g₀ p)
    (hIBP_x_horiz : ∀ (Φ : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ∞ Φ →
      ∀ {c d : ℝ}, a < c → d < b →
        (∀ p : EuclideanSpace ℝ (Fin 2), (p 0 < c ∨ d < p 0) → Φ p = 0) →
        ∫ p in (channelSlice a b : Set _), fderiv ℝ Φ p eX * ψFun p =
          ∫ p in (channelSlice a b : Set _), Φ p * g₁ p)
    (ψ : Wkp volume (channelSlice a b) 2 1)
    (hψ_val_ae : (Wkp.value 1 ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))] ψFun) :
    HasZeroWallTraceSlice a b ψ := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have : IsFiniteMeasure μΩ := isFiniteMeasure_channelSlice_loc a b
  have hpiece : ∀ {c d : ℝ} (hc : a < c) (hd : d < b) (_ : d - c ≤ 1)
      (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ), tsupport ζ ⊆ Icc c d →
      horizCutoffSliceL 1 ζ hζ ψ ∈ wkp0Submodule volume Ω 2 1 := by
    intro c d hc hd hdc ζ hζ hcd_sub
    let uFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Ω : Set _).indicator (fun p ↦ ζ (p 0) * ψFun p)
    let uxFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Ω : Set _).indicator (fun p ↦ ζ (p 0) * (-g₁ p) + deriv ζ (p 0) * ψFun p)
    let uyFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Ω : Set _).indicator (fun p ↦ ζ (p 0) * g₀ p)
    have hζ_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ζ (p 0)) :=
      hζ.continuous.comp proj0_contDiff_stream.continuous
    have hζ'_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ deriv ζ (p 0)) :=
      (contDiff_infty_iff_deriv.1 hζ).2.continuous.comp proj0_contDiff_stream.continuous
    have hu_mem_S := memLp_mul_continuous_slice a b hζ_cont hψ_mem
    have hux_mem_S := (memLp_mul_continuous_slice a b hζ_cont hg₁_mem.neg).add
      (memLp_mul_continuous_slice a b hζ'_cont hψ_mem)
    have huy_mem_S := memLp_mul_continuous_slice a b hζ_cont hg₀_mem
    let topSet : Set (EuclideanSpace ℝ (Fin 2)) :=
      ((⊤ : Opens (EuclideanSpace ℝ (Fin 2))) : Set _)
    have hu_top_mem : MemLp uFun 2 (volume.restrict topSet) := memLp_indicator_top a b hu_mem_S
    have hux_top_mem : MemLp uxFun 2 (volume.restrict topSet) := memLp_indicator_top a b hux_mem_S
    have huy_top_mem : MemLp uyFun 2 (volume.restrict topSet) := memLp_indicator_top a b huy_mem_S
    have hweak_top_y : HasWeakLineDerivOn volume ⊤ uFun uyFun eY := by
      refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
        locallyIntegrableOn_top_of_memLp hu_top_mem, locallyIntegrableOn_top_of_memLp huy_top_mem,
        fun φ ↦ ?_⟩
      let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (φ : _ → ℝ) p * ζ (p 0)
      have hΦ : ContDiff ℝ ∞ Φ := φ.contDiff.mul (hζ.comp proj0_contDiff_stream)
      have hΦy (p : EuclideanSpace ℝ (Fin 2)) :
          fderiv ℝ Φ p eY = lineDeriv ℝ (φ : _ → ℝ) p eY * ζ (p 0) := by
        have hd1 := (φ.contDiff.differentiable (by simp) p).hasFDerivAt
        have hd2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0))
            (deriv ζ (p 0) • (EuclideanSpace.proj (0 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
          (hζ.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        have hmul : Φ = (φ : _ → ℝ) * fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0) := rfl
        rw [hmul, (hd1.mul hd2).fderiv]
        have hproj : (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) eY = 0 := eY_zero
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hproj, ← (φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv]
        ring
      have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eY • uFun p =
          ∫ p in (Ω : Set _), fderiv ℝ Φ p eY * ψFun p := by
        rw [← MeasureTheory.integral_indicator Ω.isOpen.measurableSet]
        congr 1; ext p
        by_cases hp : p ∈ (Ω : Set _)
        · simp only [uFun, indicator_of_mem hp, smul_eq_mul]; rw [hΦy p]; ring
        · simp only [uFun, indicator_of_notMem hp, smul_zero]
      have hR : ∫ p, (φ : _ → ℝ) p • uyFun p = ∫ p in (Ω : Set _), Φ p * g₀ p := by
        rw [← MeasureTheory.integral_indicator Ω.isOpen.measurableSet]
        congr 1; ext p
        by_cases hp : p ∈ (Ω : Set _)
        · simp only [uyFun, Φ, indicator_of_mem hp, smul_eq_mul]; ring
        · simp only [uyFun, indicator_of_notMem hp, smul_zero]
      rw [hL, hR, hIBP_y_all Φ hΦ]
    have hweak_top_x : HasWeakLineDerivOn volume ⊤ uFun uxFun eX := by
      refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
        locallyIntegrableOn_top_of_memLp hu_top_mem, locallyIntegrableOn_top_of_memLp hux_top_mem,
        fun φ ↦ ?_⟩
      let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ (φ : _ → ℝ) p * ζ (p 0)
      have hΦ : ContDiff ℝ ∞ Φ := φ.contDiff.mul (hζ.comp proj0_contDiff_stream)
      have hΦ_supp : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0 < c ∨ d < p 0) → Φ p = 0 := by
        intro p hp
        have hz : ζ (p 0) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := hcd_sub hm; rcases hp with h | h <;> linarith [this.1, this.2]
        simp [Φ, hz]
      have hΦx (p : EuclideanSpace ℝ (Fin 2)) :
          fderiv ℝ Φ p eX =
            lineDeriv ℝ (φ : _ → ℝ) p eX * ζ (p 0) + (φ : _ → ℝ) p * deriv ζ (p 0) := by
        have hd1 := (φ.contDiff.differentiable (by simp) p).hasFDerivAt
        have hd2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0))
            (deriv ζ (p 0) • (EuclideanSpace.proj (0 : Fin 2) :
              EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p :=
          (hζ.differentiable (by simp) (p 0)).hasDerivAt.comp_hasFDerivAt p
            (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
        have hmul : Φ = (φ : _ → ℝ) * fun q : EuclideanSpace ℝ (Fin 2) ↦ ζ (q 0) := rfl
        rw [hmul, (hd1.mul hd2).fderiv]
        have hproj : (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) eX = 1 := eX_zero
        simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hproj, mul_one, ← (φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv]
        ring
      have hid := hIBP_x_horiz Φ hΦ hc hd hΦ_supp
      have hInt1 : Integrable (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p eX * (ζ (p 0) * ψFun p)) μΩ := by
        have hcont : Continuous (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p eX) :=
          (TestFunction.lineDerivCLM ℝ eX φ : 𝓓(⊤, ℝ)).contDiff.continuous.congr
            fun p ↦ by simp
        exact integrable_mul_continuous_slice_stream a b hcont hu_mem_S
      have hInt2 : Integrable (fun p ↦ (φ : _ → ℝ) p * (deriv ζ (p 0) * ψFun p)) μΩ :=
        integrable_mul_continuous_slice_stream a b φ.contDiff.continuous
          (memLp_mul_continuous_slice a b hζ'_cont hψ_mem)
      have hInt3 : Integrable (fun p ↦ (φ : _ → ℝ) p * (ζ (p 0) * (-g₁ p))) μΩ :=
        integrable_mul_continuous_slice_stream a b φ.contDiff.continuous
          (memLp_mul_continuous_slice a b hζ_cont hg₁_mem.neg)
      have hL : ∫ p, lineDeriv ℝ (φ : _ → ℝ) p eX • uFun p =
          ∫ p in (Ω : Set _), lineDeriv ℝ (φ : _ → ℝ) p eX * (ζ (p 0) * ψFun p) := by
        rw [← MeasureTheory.integral_indicator Ω.isOpen.measurableSet]
        congr 1; ext p
        by_cases hp : p ∈ (Ω : Set _)
        · simp only [uFun, indicator_of_mem hp, smul_eq_mul]
        · simp only [uFun, indicator_of_notMem hp, smul_zero]
      have hR : ∫ p, (φ : _ → ℝ) p • uxFun p =
          (∫ p in (Ω : Set _), (φ : _ → ℝ) p * (ζ (p 0) * (-g₁ p))) +
            (∫ p in (Ω : Set _), (φ : _ → ℝ) p * (deriv ζ (p 0) * ψFun p)) := by
        rw [← integral_add hInt3 hInt2,
          ← MeasureTheory.integral_indicator Ω.isOpen.measurableSet]
        congr 1; ext p
        by_cases hp : p ∈ (Ω : Set _)
        · simp only [uxFun, indicator_of_mem hp, smul_eq_mul]; ring
        · simp only [uxFun, indicator_of_notMem hp, smul_zero]
      have hsplit : ∫ p in (Ω : Set _), fderiv ℝ Φ p eX * ψFun p =
          (∫ p in (Ω : Set _), lineDeriv ℝ (φ : _ → ℝ) p eX * (ζ (p 0) * ψFun p)) +
            (∫ p in (Ω : Set _), (φ : _ → ℝ) p * (deriv ζ (p 0) * ψFun p)) := by
        rw [← integral_add hInt1 hInt2]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        dsimp only; rw [hΦx p]; ring
      have hneg3 : ∫ p in (Ω : Set _), (φ : _ → ℝ) p * (ζ (p 0) * (-g₁ p)) =
          -∫ p in (Ω : Set _), Φ p * g₁ p := by
        rw [← integral_neg]
        refine integral_congr_ae (.of_forall fun p ↦ ?_)
        simp [Φ]; ring
      rw [hL, hR, hneg3]; linarith
    let gradTop : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ pt2D (uxFun p) (uyFun p)
    have hgradTop_mem : MemLp gradTop 2 (volume.restrict topSet) :=
      memLp_pt2D_of_memLp hux_top_mem huy_top_mem
    have hweak_top_f : HasWeakFDerivOn volume ⊤ (hu_top_mem.toLp uFun)
        (fun p ↦ innerSL ℝ (hgradTop_mem.toLp gradTop p)) :=
      ((hasWeakFDerivOn_of_coords_open hweak_top_x hweak_top_y).congr_ae
        hu_top_mem.coeFn_toLp.symm).congr_ae_deriv
        (hgradTop_mem.coeFn_toLp.symm.mono fun p hp ↦ congrArg (innerSL ℝ) hp)
    let uTop : Wkp volume ⊤ 2 1 :=
      W1p.mk (hu_top_mem.toLp uFun) (hgradTop_mem.toLp gradTop) hweak_top_f
    have hres_u : Wkp.restrictL (le_top : Ω ≤ ⊤) 1 uTop = horizCutoffSliceL 1 ζ hζ ψ := by
      apply Wkp.ext 1; apply Lp.ext
      have hval_top : (Wkp.value 1 uTop : _ → ℝ) =ᵐ[volume.restrict topSet] uFun := by
        rw [Wkp.value_one, W1p.value_mk]; exact hu_top_mem.coeFn_toLp
      filter_upwards [Wkp.value_restrictL_ae (le_top : Ω ≤ ⊤) 1 uTop,
        ae_restrict_of_ae_restrict_of_subset (le_top : Ω ≤ ⊤) hval_top,
        value_horizCutoffSliceL_ae 1 ζ hζ ψ, hψ_val_ae,
        ae_restrict_mem (measurableSet_channelSlice a b)] with p h1 h2 h3 h4 hp
      rw [h1, h2, h3, h4]; simp [uFun, indicator_of_mem hp]
    have hsupp_u : ∀ᵐ p : EuclideanSpace ℝ (Fin 2) ∂volume,
        (p 0 < c ∨ d < p 0 ∨ p 1 ≤ -1 ∨ 1 ≤ p 1) → Wkp.value 1 uTop p = 0 := by
      have hval_top : (Wkp.value 1 uTop : _ → ℝ) =ᵐ[volume] uFun := by
        have h : (Wkp.value 1 uTop : _ → ℝ) =ᵐ[volume.restrict topSet] uFun := by
          rw [Wkp.value_one, W1p.value_mk]; exact hu_top_mem.coeFn_toLp
        have hμ : ae (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
            ae (volume.restrict topSet) := by
          congr 1; dsimp only [topSet]; rw [Opens.coe_top, Measure.restrict_univ]
        exact h.filter_mono hμ.le
      filter_upwards [hval_top] with p hp hbad
      rw [hp]
      by_cases hpS : p ∈ (Ω : Set _)
      · have hpS_iff := (mem_channelSlice_iff (a := a) (b := b) (p := p)).1 hpS
        have hxbad : p 0 < c ∨ d < p 0 := by
          rcases hbad with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · linarith [hpS_iff.2.2.1]
          · linarith [hpS_iff.2.2.2]
        have hz : ζ (p 0) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := hcd_sub hm; rcases hxbad with h | h <;> linarith [this.1, this.2]
        simp [uFun, indicator_of_mem hpS, hz]
      · simp [uFun, indicator_of_notMem hpS]
    exact mem_wkp0_channelSlice_of_extend_top_small hc hd hdc hres_u hsupp_u
  have hind : ∀ (n : ℕ) {c d : ℝ}, a < c → d < b → d - c ≤ (n : ℝ) / 2 →
      ∀ (ζ : ℝ → ℝ) (hζ : ContDiff ℝ ∞ ζ), tsupport ζ ⊆ Icc c d →
      horizCutoffSliceL 1 ζ hζ ψ ∈ wkp0Submodule volume Ω 2 1 := by
    intro n
    induction n with
    | zero =>
        intro c d hc hd hdc ζ hζ hsub
        exact hpiece hc hd (by linarith) ζ hζ hsub
    | succ k ih =>
        intro c d hc hd hdc ζ hζ hsub
        by_cases hle1 : d - c ≤ 1
        · exact hpiece hc hd hle1 ζ hζ hsub
        · push Not at hle1
          let θ : ℝ → ℝ := fun x ↦ Real.smoothTransition (4 * (c + 3 / 4 - x))
          have hθ : ContDiff ℝ ∞ θ := by unfold θ; fun_prop
          have hθ_one : ContDiff ℝ ∞ (fun x ↦ (1 - θ x) * ζ x) := (contDiff_const.sub hθ).mul hζ
          have hθ_zero : ContDiff ℝ ∞ (fun x ↦ θ x * ζ x) := hθ.mul hζ
          have hsupp1 : tsupport (fun x ↦ θ x * ζ x) ⊆ Icc c (c + 3 / 4) := by
            intro x hx
            refine ⟨(hsub (tsupport_mul_subset_right hx)).1, ?_⟩
            exact closure_minimal (fun t ht ↦ by
              by_contra h
              rw [mem_Iic, not_le] at h
              exact ht (Real.smoothTransition.zero_of_nonpos (by linarith)))
              isClosed_Iic (tsupport_mul_subset_left hx)
          have hsupp2 : tsupport (fun x ↦ (1 - θ x) * ζ x) ⊆ Icc (c + 1 / 2) d := by
            intro x hx
            refine ⟨?_, (hsub (tsupport_mul_subset_right hx)).2⟩
            exact closure_minimal (fun t ht ↦ by
              by_contra h
              rw [mem_Ici, not_le] at h
              have h1 : θ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
              exact ht (by simp [h1]))
              isClosed_Ici (tsupport_mul_subset_left hx)
          have hm1 : horizCutoffSliceL 1 (fun x ↦ θ x * ζ x) hθ_zero ψ ∈
              wkp0Submodule volume Ω 2 1 :=
            hpiece hc (by linarith) (by norm_num) _ hθ_zero hsupp1
          have hm2 : horizCutoffSliceL 1 (fun x ↦ (1 - θ x) * ζ x) hθ_one ψ ∈
              wkp0Submodule volume Ω 2 1 :=
            ih (by linarith) hd (by push_cast at hdc ⊢; linarith) _ hθ_one hsupp2
          have heq : horizCutoffSliceL 1 ζ hζ ψ =
              horizCutoffSliceL 1 (fun x ↦ θ x * ζ x) hθ_zero ψ +
                horizCutoffSliceL 1 (fun x ↦ (1 - θ x) * ζ x) hθ_one ψ := by
            apply Wkp.ext 1; apply Lp.ext
            rw [Wkp.value_add 1]
            filter_upwards [value_horizCutoffSliceL_ae 1 ζ hζ ψ,
              value_horizCutoffSliceL_ae 1 _ hθ_zero ψ,
              value_horizCutoffSliceL_ae 1 _ hθ_one ψ,
              Lp.coeFn_add (Wkp.value 1 (horizCutoffSliceL 1 _ hθ_zero ψ))
                (Wkp.value 1 (horizCutoffSliceL 1 _ hθ_one ψ))] with p h1 h2 h3 h4
            rw [h4, Pi.add_apply, h1, h2, h3]; ring
          rw [heq]; exact add_mem hm1 hm2
  refine (hasZeroWallTraceSlice_def a b ψ).2 fun ζ hζ hζ_cs hζ_tsupp ↦ ?_
  by_cases hne : (tsupport ζ).Nonempty
  · obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := hζ_cs.exists_isMinOn hne continuous_id.continuousOn
    obtain ⟨x₂, hx₂_mem, hx₂_max⟩ := hζ_cs.exists_isMaxOn hne continuous_id.continuousOn
    have hc : a < x₁ := (hζ_tsupp hx₁_mem).1
    have hd : x₂ < b := (hζ_tsupp hx₂_mem).2
    have hcd : tsupport ζ ⊆ Icc x₁ x₂ := fun x hx ↦ ⟨hx₁_min hx, hx₂_max hx⟩
    exact hind (Nat.ceil (2 * (x₂ - x₁))) hc hd (by linarith [Nat.le_ceil (2 * (x₂ - x₁))])
      ζ hζ hcd
  · rw [not_nonempty_iff_eq_empty] at hne
    have hζ0 : ∀ x : ℝ, ζ x = 0 := fun x ↦
      image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty x)
    have heq : horizCutoffSliceL 1 ζ hζ ψ = 0 := by
      apply Wkp.ext 1; apply Lp.ext
      have hz0 : (Wkp.value 1 (0 : Wkp volume Ω 2 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μΩ] 0 := by
        rw [← Wkp.valueL_apply, map_zero]
        exact Lp.coeFn_zero ℝ 2 μΩ
      filter_upwards [value_horizCutoffSliceL_ae 1 ζ hζ ψ, hz0] with p h1 h2
      rw [h1, h2, hζ0 (p 0), zero_mul]; rfl
    rw [heq]; exact zero_mem _

/-- **Vertical stream potential on `S_{a, b}`**: given `x₀ ∈ (a, b)` and a solenoidal
`w ∈ W^{1,2}(S_{a, b}; ℝ²)` with zero wall trace on `y = ±1` and zero cross-sectional flux at
`x₀`, its vertical integral `ψ(x, y) = ∫_{-1}^y w₀(x, s) ds` defines `ψ ∈ W^{1,2}(S_{a, b})`
with `∂_y ψ = w₀`, `∂_x ψ = -w₁`, `‖ψ‖_{L²} ≤ 2 ‖w₀‖_{L²}`, `HasZeroWallTraceSlice a b ψ`,
and `ψ(p) = ∫_{-1}^{p 1} w₀(p 0, s) ds` almost everywhere on `S_{a, b}`. -/
theorem exists_sliceStreamFn {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    (w : Fin 2 → Wkp volume (channelSlice a b) 2 1)
    (hw_wall : ∀ i : Fin 2, HasZeroWallTraceSlice a b (w i))
    (hw_div : weakDivL w = 0)
    (hw_flux0 : crossSectionFluxOnSliceL x₀ hx₀ (w 0) = 0) :
    ∃ ψ : Wkp volume (channelSlice a b) 2 1,
      (Wkp.value 1 ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (channelSlice a b : Set (EuclideanSpace ℝ (Fin 2)))]
        (fun p ↦ ∫ s in (-1 : ℝ)..p 1, Wkp.value 1 (w 0) (pt2D (p 0) s)) ∧
      partYL 0 ψ = Wkp.value 1 (w 0) ∧
      partXL 0 ψ = -Wkp.value 1 (w 1) ∧
      ‖Wkp.value 1 ψ‖ ≤ 2 * ‖Wkp.value 1 (w 0)‖ ∧
      HasZeroWallTraceSlice a b ψ := by
  let Ω := channelSlice a b
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  have hab : a < b := hx₀.1.trans hx₀.2
  have : IsFiniteMeasure μYSlice := isFiniteMeasure_restrict_Ioo (-1) 1
  have : IsFiniteMeasure μΩ := isFiniteMeasure_channelSlice_loc a b
  let g₀ : EuclideanSpace ℝ (Fin 2) → ℝ := Wkp.value 1 (w 0)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := Wkp.value 1 (w 1)
  have hg₀_mem : MemLp g₀ 2 μΩ := Lp.memLp (Wkp.value 1 (w 0))
  have hg₁_mem : MemLp g₁ 2 μΩ := Lp.memLp (Wkp.value 1 (w 1))
  have hg₀_fib : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      MemLp (fun y ↦ g₀ (pt2D x y)) 2 μYSlice := fiber_memLp_channelSlice a b hg₀_mem
  let ψFun : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ ∫ s in (-1 : ℝ)..p 1, g₀ (pt2D (p 0) s)
  have hflux_ae_zero : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      ∫ y in (-1 : ℝ)..1, g₀ (pt2D x y) = 0 :=
    sliceStream_flux_ae_zero hx₀ w hw_wall hw_div hw_flux0
  obtain ⟨hψ_mem, hψ_sq_le⟩ := sliceStream_memLp_and_bound hab.le g₀ hg₀_mem
  have hfib_Ioc : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b →
      MemLp (fun y ↦ g₀ (pt2D x y)) 2 μYSlice ∧
        ∫ y in (-1 : ℝ)..1, g₀ (pt2D x y) = 0 := by
    have h1 := (ae_restrict_iff' measurableSet_Ioo).1 (hg₀_fib.and hflux_ae_zero)
    have hneb : ∀ᵐ x : ℝ ∂volume, x ≠ b := by rw [ae_iff]; simp
    filter_upwards [h1, hneb] with x hx hne
    intro hxI; rw [uIoc_of_le hab.le] at hxI
    exact hx ⟨hxI.1, lt_of_le_of_ne hxI.2 hne⟩
  have hIBP_y_all (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hΦ : ContDiff ℝ ∞ Φ) :
      ∫ p in (Ω : Set _), fderiv ℝ Φ p eY * ψFun p =
        -∫ p in (Ω : Set _), Φ p * g₀ p := by
    have hΦy_cont : Continuous (fun p ↦ fderiv ℝ Φ p eY) :=
      (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
    rw [integral_slice_eq_iterated hab.le
        (integrable_mul_continuous_slice_stream a b hΦy_cont hψ_mem),
      integral_slice_eq_iterated hab.le
        (integrable_mul_continuous_slice_stream a b hΦ.continuous hg₀_mem),
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hfib_Ioc] with x hx_in hxI
    obtain ⟨hx_mem, hx_zero⟩ := hx_in hxI
    simpa only [ψFun, pt2D_zero, pt2D_one, Function.comp_apply] using
      intervalIntegral_deriv_mul_zeroFlux_primitive (by norm_num : (-1 : ℝ) ≤ 1)
        (hΦy_cont.comp (continuous_pt2D_snd_stream x)).continuousOn
        (fun y _ ↦ hasDerivAt_pt2D_snd_stream hΦ x y) (hx_mem.integrable one_le_two) hx_zero
  have hIBP_x_horiz (Φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hΦ : ContDiff ℝ ∞ Φ)
      {c d : ℝ} (hc : a < c) (hd : d < b)
      (hΦ_supp : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0 < c ∨ d < p 0) → Φ p = 0) :
      ∫ p in (Ω : Set _), fderiv ℝ Φ p eX * ψFun p =
        ∫ p in (Ω : Set _), Φ p * g₁ p :=
    sliceStream_ibp_x_horiz hab.le w hw_wall hw_div hψ_mem hfib_Ioc Φ hΦ hc hd hΦ_supp
  have hL_set (ξ : EuclideanSpace ℝ (Fin 2)) (φ : 𝓓(Ω, ℝ)) :
      ∫ p, lineDeriv ℝ (φ : _ → ℝ) p ξ • ψFun p =
        ∫ p in (Ω : Set _), fderiv ℝ (φ : _ → ℝ) p ξ * ψFun p := by
    have h1 : (fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p ξ • ψFun p) =
        fun p ↦ fderiv ℝ (φ : _ → ℝ) p ξ * ψFun p := by
      ext p; rw [(φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv, smul_eq_mul]
    rw [h1]; symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
    let φξ : 𝓓(Ω, ℝ) := TestFunction.lineDerivCLM ℝ ξ φ
    have hz : (φξ : _ → ℝ) p = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φξ.tsupport_subset hm)
    have hfd : fderiv ℝ (φ : _ → ℝ) p ξ = 0 := by
      rw [← (φ.contDiff.differentiable (by simp) p).lineDeriv_eq_fderiv]
      simpa only [φξ, TestFunction.coe_lineDerivCLM] using hz
    rw [hfd, zero_mul]
  have hweak_y : HasWeakLineDerivOn volume Ω ψFun g₀ eY := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      IntegrableOn.locallyIntegrableOn (hψ_mem.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hg₀_mem.integrable one_le_two), fun φ ↦ ?_⟩
    have hR : ∫ p, (φ : _ → ℝ) p • g₀ p = ∫ p in (Ω : Set _), (φ : _ → ℝ) p * g₀ p := by
      simp_rw [smul_eq_mul]; symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_mul]
    rw [hL_set eY φ, hR, hIBP_y_all φ φ.contDiff]
  have hweak_x : HasWeakLineDerivOn volume Ω ψFun (fun p ↦ -g₁ p) eX := by
    refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      IntegrableOn.locallyIntegrableOn (hψ_mem.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (hg₁_mem.neg.integrable one_le_two),
      fun φ ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ p ∈ tsupport (φ : _ → ℝ),
        a + δ ≤ p 0 ∧ p 0 ≤ b - δ := by
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ min (p 0 - a) (b - p 0)) :=
        (proj0_contDiff_stream.continuous.sub continuous_const).min
          (continuous_const.sub proj0_contDiff_stream.continuous)
      by_cases hne : (tsupport (φ : _ → ℝ)).Nonempty
      · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
          φ.hasCompactSupport.exists_isMinOn hne hcont.continuousOn
        have hp₀ := φ.tsupport_subset hp₀_mem
        rw [SetLike.mem_coe, mem_channelSlice_iff] at hp₀
        refine ⟨min (p₀ 0 - a) (b - p₀ 0), lt_min (by linarith) (by linarith), fun p hp ↦ ?_⟩
        have hle : min (p₀ 0 - a) (b - p₀ 0) ≤ min (p 0 - a) (b - p 0) := hp₀_min hp
        exact ⟨by linarith [min_le_left (p 0 - a) (b - p 0)],
          by linarith [min_le_right (p 0 - a) (b - p 0)]⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        exact ⟨(b - a) / 2, by linarith, fun p hp ↦ by rw [hne] at hp; exact False.elim hp⟩
    have hΦ_supp : ∀ p : EuclideanSpace ℝ (Fin 2),
        (p 0 < a + δ ∨ b - δ < p 0) → (φ : _ → ℝ) p = 0 := fun p hp ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hδ p hm; rcases hp with h | h <;> linarith
    have hid := hIBP_x_horiz φ φ.contDiff (by linarith : a < a + δ) (by linarith : b - δ < b)
      hΦ_supp
    have hR : -∫ p, (φ : _ → ℝ) p • (-g₁ p) = ∫ p in (Ω : Set _), (φ : _ → ℝ) p * g₁ p := by
      have h1 : (fun p ↦ (φ : _ → ℝ) p • (-g₁ p)) = fun p ↦ -((φ : _ → ℝ) p * g₁ p) := by
        ext p; simp [smul_eq_mul]
      rw [h1, integral_neg, neg_neg]; symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
        rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hp (φ.tsupport_subset hm), zero_mul]
    rw [hL_set eX φ, hR, hid]
  let gradVec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ pt2D (-g₁ p) (g₀ p)
  have hgrad_mem : MemLp gradVec 2 μΩ := memLp_pt2D_of_memLp hg₁_mem.neg hg₀_mem
  have hweak_f : HasWeakFDerivOn volume Ω (hψ_mem.toLp ψFun)
      (fun p ↦ innerSL ℝ (hgrad_mem.toLp gradVec p)) :=
    ((hasWeakFDerivOn_of_coords_open hweak_x hweak_y).congr_ae
      hψ_mem.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_mem.coeFn_toLp.symm.mono fun p hp ↦ congrArg (innerSL ℝ) hp)
  let ψ : Wkp volume Ω 2 1 := W1p.mk (hψ_mem.toLp ψFun) (hgrad_mem.toLp gradVec) hweak_f
  have hψ_val_ae : (Wkp.value 1 ψ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μΩ] ψFun := by
    rw [Wkp.value_one, W1p.value_mk]; exact hψ_mem.coeFn_toLp
  have hψ_py : partYL 0 ψ = Wkp.value 1 (w 0) := by
    apply Lp.ext
    filter_upwards [(wkp_gradient_coords_ae_open ψ).2, hgrad_mem.coeFn_toLp] with p h1 h2
    rw [h1]
    have hg : W1p.gradient ψ = hgrad_mem.toLp gradVec := W1p.gradient_mk _ _ _
    rw [hg, h2]; simp [gradVec, pt2D_one, g₀]
  have hψ_px : partXL 0 ψ = -Wkp.value 1 (w 1) := by
    apply Lp.ext
    filter_upwards [(wkp_gradient_coords_ae_open ψ).1, hgrad_mem.coeFn_toLp,
      Lp.coeFn_neg (Wkp.value 1 (w 1))] with p h1 h2 h3
    rw [h1, h3, Pi.neg_apply]
    have hg : W1p.gradient ψ = hgrad_mem.toLp gradVec := W1p.gradient_mk _ _ _
    rw [hg, h2]; simp [gradVec, pt2D_zero, g₁]
  have hψ_norm : ‖Wkp.value 1 ψ‖ ≤ 2 * ‖Wkp.value 1 (w 0)‖ := by
    have hL : ‖Wkp.value 1 ψ‖ ^ 2 = ∫ p in (Ω : Set _), (ψFun p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (hψ_val_ae.mono fun p hp ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hp, sq]
    have hR : ‖Wkp.value 1 (w 0)‖ ^ 2 = ∫ p in (Ω : Set _), (g₀ p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, sq]
    have hsq : ‖Wkp.value 1 ψ‖ ^ 2 ≤ (2 * ‖Wkp.value 1 (w 0)‖) ^ 2 := by
      rw [hL, mul_pow, hR]; norm_num; exact hψ_sq_le
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hψ_wall : HasZeroWallTraceSlice a b ψ :=
    sliceStream_zeroWallTrace g₀ g₁ ψFun hg₀_mem hg₁_mem hψ_mem hIBP_y_all
      (fun Φ hΦ c d hc hd hsupp ↦ hIBP_x_horiz Φ hΦ hc hd hsupp) ψ hψ_val_ae
  exact ⟨ψ, hψ_val_ae, hψ_py, hψ_px, hψ_norm, hψ_wall⟩

end SliceStreamPotential

end PaperLib.Analysis.PDE.ChannelStokes
