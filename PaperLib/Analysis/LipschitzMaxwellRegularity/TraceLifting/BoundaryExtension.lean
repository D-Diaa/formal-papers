/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.TraceLifting.HalfSpaceExtension
public import TauCeti.Geometry.Euclidean.Volume.Measure

import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
import PaperLib.Analysis.LipschitzMaxwellRegularity.TraceLifting.ChartLocalization
import PaperLib.Analysis.LipschitzMaxwellRegularity.TraceLifting.MeasureDomination
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Extension
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Scalar Boundary Trace Right-Inverse on Bounded Lipschitz Domains

This module lifts the half-space Gagliardo $H^{1/2}(\mathbb{R}^2) \to W^{1,2}(\mathbb{R}^3_+)$
extension operator from `HalfSpaceExtension` to any bounded Lipschitz domain $\Omega \subset
\mathbb{R}^3$ via Lipschitz boundary charts, smooth partitions of unity, and graph unflattening.

## Main declarations

* `MeasureTheory.exists_lipschitz_scalar_trace_rightInverse`: for every bounded Lipschitz domain
  $\Omega \subset \mathbb{R}^3$, there exists a uniform constant $C \ge 0$ such that every scalar
  boundary datum $g \in H^{1/2}(\partial\Omega; \mathbb{R})$ admits a $W^{1,2}(\Omega)$ lifting $U$
  with $\|U\|_{W^{1,2}(\Omega)} \le C \|g\|_{H^{1/2}(\partial\Omega)}$ and a sequence of global
  smooth functions $\varphi_n \in C^\infty(\mathbb{R}^3; \mathbb{R})$ converging to $U$ in
  $W^{1,2}(\Omega)$ and to $g$ in $L^2(\partial\Omega, \mu_{\mathrm{HE}}^2)$.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace MeasureTheory

private abbrev Plane2B := EuclideanSpace ℝ (Fin 2)

private abbrev Space3B := WithLp 2 (ℝ × Plane2B)

private abbrev euclid3Split := TauCeti.PDE.euclideanSplitEquiv (by decide : 0 < 3)

/-! ### Single-chart lifting and frontier trace identification -/

private theorem single_chart_eLpNorm_tendsto {Ω' : Opens Space3B} {L : ℝ≥0}
    {e : Space3B ≃ᵃⁱ[ℝ] Space3B} {φ : Plane2B → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set Space3B).IsLipschitzChartWith L e φ a b)
    {ψ η : Space3B → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    (hη_one : tsupport ψ ⊆ interior {x | η x = 1})
    (hη_sub : tsupport η ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {M Mη : ℝ} (hψM : ∀ x, |ψ x| ≤ M) (hηM : ∀ x, |η x| ≤ Mη)
    {g' : Space3B → ℝ}
    (hg'_lp : MemLp g' 2 ((μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))))
    (hf_lp : MemLp (fun y : Plane2B => ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
      g' (e.symm (TauCeti.normalGraphEmbedding φ y))) 2 (volume : Measure Plane2B))
    {χ : ℕ → 𝓓((⊤ : Opens Space3B), ℝ)}
    (hL2_epi_tend : Tendsto (fun n => eLpNorm
      (fun y : Plane2B => χ n (TauCeti.normalGraphEmbedding φ y) -
        ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
          g' (e.symm (TauCeti.normalGraphEmbedding φ y)))
      2 (volume : Measure Plane2B)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => η z * χ n (e z) - ψ z * g' z) 2
      ((μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B)))) atTop (𝓝 0) := by
  let σ' : Measure Space3B :=
    (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  let p : Plane2B → Space3B := fun y => e.symm (TauCeti.normalGraphEmbedding φ y)
  let f : Plane2B → ℝ := fun y => ψ (p y) * g' (p y)
  have hψg'_lp : MemLp (fun z => ψ z * g' z) 2 σ' := by
    refine (hg'_lp.norm.const_mul M).mono'
      (hψ.continuous.aestronglyMeasurable.mul hg'_lp.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψM z) (norm_nonneg _)
  let P : Set Space3B := frontier (Ω' : Set Space3B) ∩ e ⁻¹' TauCeti.normalCylinder a b
  have hP_meas : MeasurableSet P :=
    TauCeti.measurableSet_frontier_inter_preimage_normalCylinder (Ω' : Set Space3B) e a b
  have hfinrank : Module.finrank ℝ Plane2B = 2 := finrank_euclideanSpace_fin
  have hmap_le : ((μHE[2] : Measure Space3B).restrict P).map (fun z => (e z).snd) ≤
      ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 • (volume : Measure Plane2B) := by
    simpa only [hfinrank] using hchart.map_snd_euclideanHausdorffMeasure_frontier_inter_le
  let f₀ : Plane2B → ℝ := hf_lp.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[volume] f₀ := hf_lp.aestronglyMeasurable.ae_eq_mk
  have hf₀_P_ae : ∀ᵐ z ∂(μHE[2] : Measure Space3B).restrict P,
      f (e z).snd = f₀ (e z).snd := by
    refine ae_of_ae_map (p := fun y => f y = f₀ y) e.measurable_snd_apply.aemeasurable ?_
    exact (Measure.absolutelyContinuous_of_le hmap_le)
      (Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _ hf₀_ae)
  have hbound : ∀ n, eLpNorm (fun z => η z * χ n (e z) - ψ z * g' z) 2 σ' ≤
      ENNReal.ofReal Mη * ((L + 1 : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fun y => χ n (TauCeti.normalGraphEmbedding φ y) - f y) 2
          (volume : Measure Plane2B) := by
    intro n
    have hsq : eLpNorm (fun z => η z * χ n (e z) - ψ z * g' z) 2 σ' ^ 2 ≤
        (ENNReal.ofReal Mη * ((L + 1 : ℝ≥0) : ℝ≥0∞) *
          eLpNorm (fun y => χ n (TauCeti.normalGraphEmbedding φ y) - f y) 2
            (volume : Measure Plane2B)) ^ 2 := by
      have hm_lhs : AEStronglyMeasurable (fun z => η z * χ n (e z) - ψ z * g' z) σ' :=
        (hη.continuous.mul ((χ n).continuous.comp e.continuous)).aestronglyMeasurable.sub
          hψg'_lp.aestronglyMeasurable
      have hm_rhs : AEStronglyMeasurable
          (fun y => χ n (TauCeti.normalGraphEmbedding φ y) - f y) (volume : Measure Plane2B) :=
        ((χ n).continuous.comp
          hchart.lipschitzWith.normalGraphEmbedding.continuous).aestronglyMeasurable.sub
          hf_lp.aestronglyMeasurable
      rw [eLpNorm_two_sq hm_lhs, mul_pow, mul_pow, eLpNorm_two_sq hm_rhs]
      have hzero_off : ∫⁻ z, ‖η z * χ n (e z) - ψ z * g' z‖ₑ ^ 2 ∂σ' =
          ∫⁻ z in P, ‖η z * χ n (e z) - ψ z * g' z‖ₑ ^ 2 ∂μHE[2] := by
        have hP_sub : P ⊆ frontier (Ω' : Set Space3B) := inter_subset_left
        rw [← Measure.restrict_restrict_of_subset hP_sub, ← lintegral_indicator hP_meas]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with z hzF
        by_cases hzP : z ∈ P
        · rw [indicator_of_mem hzP]
        · rw [indicator_of_notMem hzP]
          have hz_not : z ∉ e ⁻¹' TauCeti.normalCylinder a b := fun hc => hzP ⟨hzF, hc⟩
          have hη0 : η z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz_not (hη_sub hm)
          have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz_not (hψ_sub hm)
          simp [hη0, hψ0]
      rw [hzero_off]
      have hae_le : ∀ᵐ z ∂(μHE[2] : Measure Space3B).restrict P,
          ‖η z * χ n (e z) - ψ z * g' z‖ₑ ^ 2 ≤
            ENNReal.ofReal Mη ^ 2 *
              ‖χ n (TauCeti.normalGraphEmbedding φ (e z).snd) - f₀ (e z).snd‖ₑ ^ 2 := by
        filter_upwards [ae_restrict_mem hP_meas, hf₀_P_ae] with z hzP hf0z
        have hmem_im : z ∈ p ''
            (TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b) := by
          rw [hchart.image_boundaryParametrization]; exact hzP
        obtain ⟨y, _, rfl⟩ := hmem_im
        have hsnd : (e (p y)).snd = y := by
          dsimp only [p]; rw [e.apply_symm_apply, TauCeti.normalGraphEmbedding_snd]
        have hgraph : e (p y) = TauCeti.normalGraphEmbedding φ (e (p y)).snd := by
          dsimp only [p]; rw [e.apply_symm_apply, TauCeti.normalGraphEmbedding_snd]
        have hηψ : η (p y) * ψ (p y) = ψ (p y) := by
          by_cases hm : p y ∈ tsupport ψ
          · have h1 : η (p y) = 1 := interior_subset (hη_one hm)
            rw [h1, one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hm, mul_zero]
        have hfactor : η (p y) * χ n (e (p y)) - ψ (p y) * g' (p y) =
            η (p y) *
              (χ n (TauCeti.normalGraphEmbedding φ (e (p y)).snd) - f₀ (e (p y)).snd) := by
          rw [← hf0z, hsnd, hgraph]
          dsimp only [f]
          rw [mul_sub, ← mul_assoc, hηψ, hsnd]
        rw [hfactor, eNorm_mul, mul_pow]
        gcongr
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hηM (p y))
      have hmeas_g : Measurable (fun y : Plane2B =>
          ‖χ n (TauCeti.normalGraphEmbedding φ y) - f₀ y‖ₑ ^ 2) :=
        ((((χ n).continuous.measurable.comp
          hchart.lipschitzWith.normalGraphEmbedding.continuous.measurable).sub
          hf₀_meas).eNorm).pow_const 2
      calc ∫⁻ z in P, ‖η z * χ n (e z) - ψ z * g' z‖ₑ ^ 2 ∂μHE[2]
          ≤ ∫⁻ z in P, ENNReal.ofReal Mη ^ 2 *
              ‖χ n (TauCeti.normalGraphEmbedding φ (e z).snd) - f₀ (e z).snd‖ₑ ^ 2 ∂μHE[2] :=
            lintegral_mono_ae hae_le
        _ = ENNReal.ofReal Mη ^ 2 *
              ∫⁻ z in P, ‖χ n (TauCeti.normalGraphEmbedding φ (e z).snd) -
                f₀ (e z).snd‖ₑ ^ 2 ∂μHE[2] :=
            lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
        _ = ENNReal.ofReal Mη ^ 2 *
              ∫⁻ y, ‖χ n (TauCeti.normalGraphEmbedding φ y) - f₀ y‖ₑ ^ 2
                ∂(((μHE[2] : Measure Space3B).restrict P).map (fun z => (e z).snd)) := by
            rw [lintegral_map hmeas_g e.measurable_snd_apply]
        _ ≤ ENNReal.ofReal Mη ^ 2 *
              ∫⁻ y, ‖χ n (TauCeti.normalGraphEmbedding φ y) - f₀ y‖ₑ ^ 2
                ∂(((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 • (volume : Measure Plane2B)) := by
            gcongr
        _ = ENNReal.ofReal Mη ^ 2 * ((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 *
              ∫⁻ y, ‖χ n (TauCeti.normalGraphEmbedding φ y) - f y‖ₑ ^ 2 := by
            rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
            congr 1
            refine lintegral_congr_ae ?_
            filter_upwards [hf₀_ae] with y hy
            rw [hy]
    have hroot := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hroot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hbound
  have hmul : Tendsto (fun n => ENNReal.ofReal Mη * ((L + 1 : ℝ≥0) : ℝ≥0∞) *
      eLpNorm (fun y => χ n (TauCeti.normalGraphEmbedding φ y) - f y) 2
        (volume : Measure Plane2B)) atTop (𝓝 (ENNReal.ofReal Mη * ((L + 1 : ℝ≥0) : ℝ≥0∞) * 0)) :=
    ENNReal.Tendsto.const_mul hL2_epi_tend
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)))
  simpa only [mul_zero] using hmul

private theorem exists_testFunction_tendsto_w1p_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (W : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (⊤ : Opens (WithLp 2 (ℝ × E))) 2) :
    ∃ χ : ℕ → 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      Tendsto (fun n => TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ n)) atTop (𝓝 W) := by
  have hdense : ∀ n : ℕ, ∃ χ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
      dist (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 χ) W < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hmem : W ∈ closure (range (TauCeti.W1p.ofTestFunctionₗ
        (volume : Measure (WithLp 2 (ℝ × E))) (⊤ : Opens (WithLp 2 (ℝ × E))) 2)) :=
      TauCeti.W1p.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top W
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨χ, rfl⟩, hdist⟩ := hmem ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨χ, by rw [dist_comm]; exact hdist⟩
  choose χ hχ_dist using hdense
  refine ⟨χ, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => (hχ_dist n).trans ?_⟩
  calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
    _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
    _ < ε := hN

private theorem frontierTrace_chart_testFunction_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hpre_top : (⊤ : Opens (WithLp 2 (ℝ × E))).1 = e ⁻¹' (⊤ : Opens (WithLp 2 (ℝ × E))).1)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {Mη : ℝ} (hMη : 0 ≤ Mη) (hηM : ∀ x, |η x| ≤ Mη) (hgηM : ∀ x, ‖∇ η x‖ ≤ Mη)
    (χ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb'
      (TauCeti.W1p.contDiffSMulL η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x)
        (TauCeti.W1p.restrictL le_top
          (TauCeti.W1p.compAffineIsometryEquivL e hpre_top
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 χ))))
      =ᵐ[(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × E))))]
      fun z => η z * χ (e z) := by
  let w1 : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e hpre_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 χ)
  let w2 : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω' 2 :=
    TauCeti.W1p.restrictL (U := Ω') le_top w1
  have hval1 : TauCeti.W1p.value w1 =ᵐ[volume.restrict (⊤ : Opens (WithLp 2 (ℝ × E)))]
      fun z => χ (e z) := by
    have h1 := TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2) e hpre_top
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 χ)
    have h2 := e.measurePreserving.quasiMeasurePreserving.ae
      (TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) χ)
    filter_upwards [h1, ae_restrict_of_ae h2] with z hz1 hz2
    exact hz1.trans hz2
  have hval2 : TauCeti.W1p.value w2 =ᵐ[volume.restrict Ω'] fun z => χ (e z) := by
    filter_upwards [TauCeti.W1p.value_restrictL_ae (U := Ω') le_top w1,
      ae_restrict_of_ae_restrict_of_subset (subset_univ _) hval1] with z hz1 hz2
    exact hz1.trans hz2
  have hval3 : TauCeti.W1p.value (TauCeti.W1p.contDiffSMulL η hη hMη (fun x _ => hηM x)
      (fun x _ => hgηM x) w2) =ᵐ[volume.restrict Ω'] fun z => η z * χ (e z) := by
    rw [TauCeti.W1p.contDiffSMulL_apply]
    filter_upwards [TauCeti.W1p.value_contDiffSMul_ae hη hMη (fun x _ => hηM x)
      (fun x _ => hgηM x) w2, hval2] with z hz1 hz2
    simpa only [hz2, smul_eq_mul] using hz1
  have hcont : ContinuousOn (fun z => η z * χ (e z)) (closure (Ω' : Set (WithLp 2 (ℝ × E)))) :=
    (hη.continuous.mul (χ.continuous.comp e.continuous)).continuousOn
  exact TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ' hb'
    hcont hval3

private theorem frontierTrace_single_chart_ae_of_approx {Ω' : Opens Space3B} {L : ℝ≥0}
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    {e : Space3B ≃ᵃⁱ[ℝ] Space3B} {φ : C(Plane2B, ℝ)} {a b : ℝ}
    (hchart : (Ω' : Set Space3B).IsLipschitzChartWith L e φ a b)
    {ψ η : Space3B → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    (hη_one : tsupport ψ ⊆ interior {x | η x = 1})
    (hη_sub : tsupport η ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {M Mη : ℝ} (hψM : ∀ x, |ψ x| ≤ M) (hMη : 0 ≤ Mη)
    (hηM : ∀ x, |η x| ≤ Mη) (hgηM : ∀ x, ‖∇ η x‖ ≤ Mη)
    {g' : Space3B → ℝ}
    (hg'_lp : MemLp g' 2 ((μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))))
    (hf_lp : MemLp (fun y : Plane2B => ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
      g' (e.symm (TauCeti.normalGraphEmbedding φ y))) 2 (volume : Measure Plane2B))
    (v : TauCeti.W1p (volume : Measure Space3B) (TauCeti.normalHalfSpace (E := Plane2B) 0) 2)
    (hv_tr : (TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v : Plane2B → ℝ) =ᵐ[volume]
      fun y : Plane2B => ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
        g' (e.symm (TauCeti.normalGraphEmbedding φ y)))
    (χ : ℕ → 𝓓((⊤ : Opens Space3B), ℝ))
    (hχ_tend : Tendsto (fun n => TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ n)) atTop
      (𝓝 (TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hchart.lipschitzWith
        ((TauCeti.W1p.normalEpigraphEquivL (φ := φ) hchart.lipschitzWith).symm v)))) :
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb'
      (TauCeti.W1p.contDiffSMul η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x)
        (TauCeti.W1p.restrictL le_top
          (TauCeti.W1p.compAffineIsometryEquivL e (by simp)
            (TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hchart.lipschitzWith
              ((TauCeti.W1p.normalEpigraphEquivL (φ := φ) hchart.lipschitzWith).symm v)))))
      =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))]
      fun z => ψ z * g' z := by
  let σ' : Measure Space3B :=
    (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  let σ_fr : Measure Space3B :=
    (μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  have hσ_eq : σ_fr = σ' := by
    dsimp only [σ_fr, σ']
    rw [finrank_euclideanSpace_fin]
  have hpre_top : (⊤ : Opens Space3B).1 = e ⁻¹' (⊤ : Opens Space3B).1 := by simp
  let p : Plane2B → Space3B := fun y => e.symm (TauCeti.normalGraphEmbedding φ y)
  let f : Plane2B → ℝ := fun y => ψ (p y) * g' (p y)
  let w : TauCeti.W1p (volume : Measure Space3B) (TauCeti.normalEpigraph φ) 2 :=
    (TauCeti.W1p.normalEpigraphEquivL (φ := φ) hchart.lipschitzWith).symm v
  let W : TauCeti.W1p (volume : Measure Space3B) (⊤ : Opens Space3B) 2 :=
    TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hchart.lipschitzWith w
  let u : TauCeti.W1p (volume : Measure Space3B) Ω' 2 :=
    TauCeti.W1p.contDiffSMul η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x)
      (TauCeti.W1p.restrictL le_top (TauCeti.W1p.compAffineIsometryEquivL e hpre_top W))
  let T_epi : TauCeti.W1p (volume : Measure Space3B) (⊤ : Opens Space3B) 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure Plane2B) :=
    (TauCeti.W1p.normalEpigraphTrace (p := 2) (φ := φ) ENNReal.ofNat_ne_top
      hchart.lipschitzWith).comp (TauCeti.W1p.restrictL le_top)
  have hT_epi_W : (T_epi W : Plane2B → ℝ) =ᵐ[volume] f := by
    have hres : TauCeti.W1p.restrictL le_top W = w :=
      TauCeti.W1p.restrictL_normalEpigraphExtensionL (φ := φ) hchart.lipschitzWith w
    have htr : TauCeti.W1p.normalEpigraphTrace (p := 2) (φ := φ) ENNReal.ofNat_ne_top
        hchart.lipschitzWith w = TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v := by
      rw [TauCeti.W1p.normalEpigraphTrace_apply]
      simp [w]
    have hEq : T_epi W = TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v := by
      simp only [T_epi, ContinuousLinearMap.comp_apply, hres, htr]
    exact (EventuallyEq.of_eq (congrArg
      (fun x : Lp ℝ 2 (volume : Measure Plane2B) => (x : Plane2B → ℝ)) hEq)).trans hv_tr
  have hT_epi_χ : ∀ n,
      (T_epi (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ n)) : Plane2B → ℝ) =ᵐ[volume]
      fun y => χ n (TauCeti.normalGraphEmbedding φ y) := fun n =>
    TauCeti.W1p.normalEpigraphTrace_apply_ae_of_continuousOn (p := 2)
      ENNReal.ofNat_ne_top hchart.lipschitzWith
      (χ n).continuous.continuousOn (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top (χ n))
  have hL2_epi_tend : Tendsto (fun n => eLpNorm
      (fun y => χ n (TauCeti.normalGraphEmbedding φ y) - f y) 2 (volume : Measure Plane2B))
      atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_zero_of_tendsto_Lp ((T_epi.continuous.tendsto W).comp hχ_tend)
      hT_epi_χ hT_epi_W
  let T_fr : TauCeti.W1p (volume : Measure Space3B) (⊤ : Opens Space3B) 2 →L[ℝ]
      Lp ℝ 2 σ_fr :=
    (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb').comp
      ((TauCeti.W1p.contDiffSMulL η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x)).comp
        ((TauCeti.W1p.restrictL le_top).comp (TauCeti.W1p.compAffineIsometryEquivL e hpre_top)))
  have hT_fr_W : T_fr W = TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u := by
    simp only [T_fr, ContinuousLinearMap.comp_apply, u, TauCeti.W1p.contDiffSMulL_apply]
  have hT_fr_tend : Tendsto (fun n => T_fr (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ n)))
      atTop (𝓝 (TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u)) := by
    rw [← hT_fr_W]
    exact (T_fr.continuous.tendsto W).comp hχ_tend
  have hT_fr_χ : ∀ n,
      (T_fr (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ n)) : Space3B → ℝ) =ᵐ[σ_fr]
        fun z => η z * χ n (e z) := fun n =>
    frontierTrace_chart_testFunction_ae (E := Plane2B) hΩ' hb' e hpre_top hη hMη hηM hgηM (χ n)
  have hψg'_lp : MemLp (fun z => ψ z * g' z) 2 σ' := by
    refine (hg'_lp.norm.const_mul M).mono'
      (hψ.continuous.aestronglyMeasurable.mul hg'_lp.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hψM z) (norm_nonneg _)
  have hψg'_lp_fr : MemLp (fun z => ψ z * g' z) 2 σ_fr := by
    rw [hσ_eq]; exact hψg'_lp
  have hdiff_tend := single_chart_eLpNorm_tendsto hchart hψ hη hψ_sub hη_one hη_sub
    hψM hηM hg'_lp hf_lp hL2_epi_tend
  have hdiff_tend_fr : Tendsto (fun n => eLpNorm (fun z => η z * χ n (e z) - ψ z * g' z) 2 σ_fr)
      atTop (𝓝 0) := by
    simpa only [hσ_eq] using hdiff_tend
  have hT_fr_tend_target : Tendsto (fun n => T_fr (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ n)))
      atTop (𝓝 (hψg'_lp_fr.toLp (fun z => ψ z * g' z))) :=
    tendsto_Lp_of_tendsto_eLpNorm_sub_zero hT_fr_χ hψg'_lp_fr.coeFn_toLp hdiff_tend_fr
  have heq_Lp : TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u =
      hψg'_lp_fr.toLp (fun z => ψ z * g' z) :=
    tendsto_nhds_unique hT_fr_tend hT_fr_tend_target
  change TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u =ᵐ[σ_fr]
    fun z => ψ z * g' z
  rw [heq_Lp]
  exact hψg'_lp_fr.coeFn_toLp

private theorem frontierTrace_single_chart_ae {Ω' : Opens Space3B} {L : ℝ≥0}
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    {e : Space3B ≃ᵃⁱ[ℝ] Space3B} {φ : C(Plane2B, ℝ)} {a b : ℝ}
    (hchart : (Ω' : Set Space3B).IsLipschitzChartWith L e φ a b)
    {ψ η : Space3B → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    (hη_one : tsupport ψ ⊆ interior {x | η x = 1})
    (hη_sub : tsupport η ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {M Mη : ℝ} (hψM : ∀ x, |ψ x| ≤ M) (hMη : 0 ≤ Mη)
    (hηM : ∀ x, |η x| ≤ Mη) (hgηM : ∀ x, ‖∇ η x‖ ≤ Mη)
    {g' : Space3B → ℝ}
    (hg'_lp : MemLp g' 2 ((μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))))
    (hf_lp : MemLp (fun y : Plane2B => ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
      g' (e.symm (TauCeti.normalGraphEmbedding φ y))) 2 (volume : Measure Plane2B))
    (v : TauCeti.W1p (volume : Measure Space3B) (TauCeti.normalHalfSpace (E := Plane2B) 0) 2)
    (hv_tr : (TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v : Plane2B → ℝ) =ᵐ[volume]
      fun y : Plane2B => ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
        g' (e.symm (TauCeti.normalGraphEmbedding φ y))) :
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb'
      (TauCeti.W1p.contDiffSMul η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x)
        (TauCeti.W1p.restrictL le_top
          (TauCeti.W1p.compAffineIsometryEquivL e (by simp)
            (TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hchart.lipschitzWith
              ((TauCeti.W1p.normalEpigraphEquivL (φ := φ) hchart.lipschitzWith).symm v)))))
      =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))]
      fun z => ψ z * g' z := by
  exact (exists_testFunction_tendsto_w1p_top (E := Plane2B)
    (TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hchart.lipschitzWith
      ((TauCeti.W1p.normalEpigraphEquivL (φ := φ) hchart.lipschitzWith).symm v))).elim
    (frontierTrace_single_chart_ae_of_approx hΩ' hb' hchart hψ hη hψ_sub hη_one hη_sub
      hψM hMη hηM hgηM hg'_lp hf_lp v hv_tr)

private theorem single_chart_extension_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (hpre_top : (⊤ : Opens (WithLp 2 (ℝ × E))).1 = e ⁻¹' (⊤ : Opens (WithLp 2 (ℝ × E))).1)
    {φ : C(E, ℝ)} (hφ : LipschitzWith L φ)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    {Mη : ℝ} (hMη : 0 ≤ Mη) (hηM : ∀ x, |η x| ≤ Mη) (hgηM : ∀ x, ‖∇ η x‖ ≤ Mη)
    {C_hs C_loc A : ℝ}
    (v : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (TauCeti.normalHalfSpace (E := E) 0) 2)
    (hv_norm : ‖v‖ ≤ C_hs * (C_loc * A)) :
    ‖TauCeti.W1p.contDiffSMul η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x)
        (TauCeti.W1p.restrictL (U := Ω') le_top
          (TauCeti.W1p.compAffineIsometryEquivL e hpre_top
            (TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hφ
              ((TauCeti.W1p.normalEpigraphEquivL (φ := φ) hφ).symm v))))‖ ≤
      2 * Mη * (2 * (1 + (L : ℝ)) ^ 2) * (1 + (L : ℝ)) * C_hs * C_loc * A := by
  let w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (TauCeti.normalEpigraph φ) 2 :=
    (TauCeti.W1p.normalEpigraphEquivL (φ := φ) hφ).symm v
  let W : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    TauCeti.W1p.normalEpigraphExtensionL (φ := φ) hφ w
  let W' : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) (⊤ : Opens (WithLp 2 (ℝ × E))) 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e hpre_top W
  let W_Ω : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω' 2 :=
    TauCeti.W1p.restrictL le_top W'
  let u : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω' 2 :=
    TauCeti.W1p.contDiffSMul η hη hMη (fun x _ => hηM x) (fun x _ => hgηM x) W_Ω
  have h1 : ‖u‖ ≤ 2 * Mη * ‖W_Ω‖ :=
    TauCeti.W1p.norm_contDiffSMul_le hη hMη (fun x _ => hηM x) (fun x _ => hgηM x) W_Ω
  have h2 : ‖W_Ω‖ ≤ ‖W'‖ := TauCeti.W1p.norm_restrictL_le le_top W'
  have h3 : ‖W'‖ ≤ ‖W‖ := TauCeti.W1p.norm_compAffineIsometryEquivL_le e hpre_top W
  have h4 : ‖W‖ ≤ 2 * (1 + (L : ℝ)) ^ 2 * ‖w‖ :=
    TauCeti.W1p.norm_normalEpigraphExtensionL_le (φ := φ) hφ w
  have h5 : ‖w‖ ≤ (1 + (L : ℝ)) * ‖v‖ :=
    TauCeti.W1p.norm_normalEpigraphEquivL_symm_le (φ := φ) hφ v
  have hstep1 : ‖u‖ ≤ 2 * Mη * ‖W‖ :=
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
  have hstep2 : ‖W‖ ≤ (2 * (1 + (L : ℝ)) ^ 2) * ((1 + (L : ℝ)) * ‖v‖) :=
    h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  calc ‖u‖ ≤ 2 * Mη * ((2 * (1 + (L : ℝ)) ^ 2) * ((1 + (L : ℝ)) * ‖v‖)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
    _ ≤ 2 * Mη * ((2 * (1 + (L : ℝ)) ^ 2) * ((1 + (L : ℝ)) * (C_hs * (C_loc * A)))) := by
        gcongr
    _ = 2 * Mη * (2 * (1 + (L : ℝ)) ^ 2) * (1 + (L : ℝ)) * C_hs * C_loc * A := by ring

private theorem single_chart_extension_for_g {Ω' : Opens Space3B} {L : ℝ≥0}
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    {e : Space3B ≃ᵃⁱ[ℝ] Space3B} {φ : Plane2B → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set Space3B).IsLipschitzChartWith L e φ a b)
    {ψ η : Space3B → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hη : ContDiff ℝ ∞ η)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    (hη_one : tsupport ψ ⊆ interior {x | η x = 1})
    (hη_sub : tsupport η ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {M Mη C_hs C_loc : ℝ} (hψM : ∀ x, |ψ x| ≤ M) (hMη : 0 ≤ Mη)
    (hηM : ∀ x, |η x| ≤ Mη) (hgηM : ∀ x, ‖∇ η x‖ ≤ Mη) (hC_hs : 0 ≤ C_hs)
    (hhs : ∀ f : Plane2B → ℝ,
      MemLp f 2 (volume : Measure Plane2B) →
      gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f < ⊤ →
      ∃ v : TauCeti.W1p (volume : Measure Space3B)
        (TauCeti.normalHalfSpace (E := Plane2B) 0) 2,
        (TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v : Plane2B → ℝ) =ᵐ[volume] f ∧
        ‖v‖ ≤ C_hs * (eLpNorm f 2 (volume : Measure Plane2B) +
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f).toReal)
    {g' : Space3B → ℝ}
    (hg'_lp : MemLp g' 2 ((μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))))
    (hloc_g :
      let σ' := (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
      let f : Plane2B → ℝ := fun y =>
        ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) *
          g' (e.symm (TauCeti.normalGraphEmbedding φ y))
      MemLp f 2 (volume : Measure Plane2B) ∧
      gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f < ⊤ ∧
      (eLpNorm f 2 (volume : Measure Plane2B) +
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f).toReal ≤
        C_loc * ((eLpNorm g' 2 σ').toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal)) :
    ∃ u : TauCeti.W1p (volume : Measure Space3B) Ω' 2,
      let σ' := (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
      ‖u‖ ≤ 2 * Mη * (2 * (1 + (L : ℝ)) ^ 2) * (1 + (L : ℝ)) * C_hs * C_loc *
        ((eLpNorm g' 2 σ').toReal + (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) ∧
      TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u
        =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))]
        fun z => ψ z * g' z := by
  obtain ⟨hf_lp, hf_gag_lt, hf_bd⟩ := hloc_g
  obtain ⟨v, hv_tr, hv_norm⟩ := hhs _ hf_lp hf_gag_lt
  let φC : C(Plane2B, ℝ) := ⟨φ, hchart.lipschitzWith.continuous⟩
  have hpre_top : (⊤ : Opens Space3B).1 = e ⁻¹' (⊤ : Opens Space3B).1 := by simp
  refine ⟨_, single_chart_extension_norm_le (E := Plane2B) e hpre_top (φ := φC)
    hchart.lipschitzWith hη hMη hηM hgηM v
    (hv_norm.trans (mul_le_mul_of_nonneg_left hf_bd hC_hs)),
    frontierTrace_single_chart_ae hΩ' hb' (φ := φC) hchart hψ hη hψ_sub hη_one hη_sub
      hψM hMη hηM hgηM hg'_lp hf_lp v hv_tr⟩

private theorem exists_single_chart_extension {Ω' : Opens Space3B} {L : ℝ≥0}
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    (hfin_fr : (μHE[2] : Measure Space3B) (frontier (Ω' : Set Space3B)) < ⊤)
    {C_hs : ℝ} (hC_hs : 0 ≤ C_hs)
    (hhs : ∀ f : Plane2B → ℝ,
      MemLp f 2 (volume : Measure Plane2B) →
      gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f < ⊤ →
      ∃ v : TauCeti.W1p (volume : Measure Space3B)
        (TauCeti.normalHalfSpace (E := Plane2B) 0) 2,
        (TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v : Plane2B → ℝ) =ᵐ[volume] f ∧
        ‖v‖ ≤ C_hs * (eLpNorm f 2 (volume : Measure Plane2B) +
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f).toReal)
    {e : Space3B ≃ᵃⁱ[ℝ] Space3B} {φ : Plane2B → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set Space3B).IsLipschitzChartWith L e φ a b)
    {ψ : Space3B → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {M : ℝ} (hM : 0 ≤ M) (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g' : Space3B → ℝ,
        let σ' := (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
        MemLp g' 2 σ' →
        gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ →
        ∃ u : TauCeti.W1p (volume : Measure Space3B) Ω' 2,
          ‖u‖ ≤ C * ((eLpNorm g' 2 σ').toReal +
            (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) ∧
          TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u
            =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict
              (frontier (Ω' : Set Space3B))]
            fun z => ψ z * g' z := by
  obtain ⟨C_loc, hC_loc, hloc⟩ :=
    chart_localized_gagliardo_bound hchart hfin_fr hψ hψ_cpt hψ_sub hM hψM hgM
  obtain ⟨η, Mη, hη, -, hη_one, -, hη_sub, hMη, hηM, hgηM⟩ :=
    hψ_cpt.exists_contDiff_cutoff_with_bounds
      ((TauCeti.isOpen_normalCylinder a b).preimage e.continuous) hψ_sub
  refine ⟨2 * Mη * (2 * (1 + (L : ℝ)) ^ 2) * (1 + (L : ℝ)) * C_hs * C_loc, by positivity,
    fun g' hg'_lp hg'_gag => single_chart_extension_for_g hΩ' hb' hchart hψ hη hψ_sub hη_one
      hη_sub hψM hMη hηM hgηM hC_hs hhs hg'_lp (hloc g' hg'_lp hg'_gag)⟩

private theorem exists_single_chart_extension_of_contDiff {Ω' : Opens Space3B} {L : ℝ≥0}
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    (hfin_fr : (μHE[2] : Measure Space3B) (frontier (Ω' : Set Space3B)) < ⊤)
    {C_hs : ℝ} (hC_hs : 0 ≤ C_hs)
    (hhs : ∀ f : Plane2B → ℝ,
      MemLp f 2 (volume : Measure Plane2B) →
      gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f < ⊤ →
      ∃ v : TauCeti.W1p (volume : Measure Space3B)
        (TauCeti.normalHalfSpace (E := Plane2B) 0) 2,
        (TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v : Plane2B → ℝ) =ᵐ[volume] f ∧
        ‖v‖ ≤ C_hs * (eLpNorm f 2 (volume : Measure Plane2B) +
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f).toReal)
    {e : Space3B ≃ᵃⁱ[ℝ] Space3B} {φ : Plane2B → ℝ} {a b : ℝ}
    (hchart : (Ω' : Set Space3B).IsLipschitzChartWith L e φ a b)
    {ψ : Space3B → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g' : Space3B → ℝ,
        let σ' := (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
        MemLp g' 2 σ' →
        gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ →
        ∃ u : TauCeti.W1p (volume : Measure Space3B) Ω' 2,
          ‖u‖ ≤ C * ((eLpNorm g' 2 σ').toReal +
            (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) ∧
          TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u
            =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict
              (frontier (Ω' : Set Space3B))]
            fun z => ψ z * g' z := by
  obtain ⟨M, hM, hψM, hgM⟩ :=
    (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  exact exists_single_chart_extension hΩ' hb' hfin_fr hC_hs hhs hchart hψ hψ_cpt hψ_sub
    hM hψM hgM

/-! ### Global scalar lifting and smooth approximation on bounded Lipschitz domains -/

private theorem gradient_comp_euclid3Split {Φ : Space3B → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (x : Euclid3) :
    ∇ (fun y => Φ (euclid3Split y)) x = euclid3Split.symm (∇ Φ (euclid3Split x)) := by
  refine ext_inner_right ℝ fun v => ?_
  have hd : HasFDerivAt (fun y => Φ (euclid3Split y))
      ((fderiv ℝ Φ (euclid3Split x)).comp euclid3Split.toContinuousLinearMap) x :=
    ((hΦ.differentiable (by simp)) (euclid3Split x)).hasFDerivAt.comp x
      euclid3Split.toContinuousLinearMap.hasFDerivAt
  have hv : euclid3Split.toContinuousLinearMap v = euclid3Split v := rfl
  rw [inner_gradient_left, hd.fderiv, ContinuousLinearMap.comp_apply, hv, ← inner_gradient_left,
    ← euclid3Split.inner_map_map (euclid3Split.symm (∇ Φ (euclid3Split x))) v,
    euclid3Split.apply_symm_apply]

private theorem transfer_boundary_slobodeckij_to_split {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) {c : ℝ≥0} (hc_ne : c ≠ 0)
    (hc_eq : frontierSurfaceMeasure Ω =
      (c : ℝ≥0∞) • ((μHE[2] : Measure Euclid3).restrict (frontier Ω)))
    {g : Euclid3 → ℝ} (hg : MemBoundarySlobodeckij (1 / 2) 2 Ω g) :
    let σ' : Measure Space3B :=
      (μHE[2] : Measure Space3B).restrict (frontier (euclid3Split '' Ω))
    let g' : Space3B → ℝ := fun z => g (euclid3Split.symm z)
    MemLp g' 2 σ' ∧
    gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ ∧
    (eLpNorm g' 2 σ').toReal + (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal ≤
      max (Real.sqrt (c : ℝ)⁻¹) (c : ℝ)⁻¹ * Real.sqrt 2 *
        boundarySlobodeckijNorm (1 / 2) 2 Ω g := by
  intro σ' g'
  let σ_E : Measure Euclid3 := (μHE[2] : Measure Euclid3).restrict (frontier Ω)
  have hfin_fr_E : (μHE[2] : Measure Euclid3) (frontier Ω) < ⊤ :=
    PaperLib.MeasureTheory.euclideanHausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
  have hfin_fr : (μHE[2] : Measure Space3B) (frontier (euclid3Split '' Ω)) < ⊤ := by
    have himg : frontier (euclid3Split '' Ω) = euclid3Split '' frontier Ω :=
      (euclid3Split.toHomeomorph.image_frontier Ω).symm
    rw [himg, euclid3Split.isometry.euclideanHausdorffMeasure_image]
    exact hfin_fr_E
  have hmp_fr : MeasurePreserving euclid3Split σ_E σ' :=
    measurePreserving_euclid3Split_frontier Ω
  have hmp_fr_symm : MeasurePreserving euclid3Split.symm σ' σ_E := by
    refine ⟨euclid3Split.symm.continuous.measurable, ?_⟩
    rw [← hmp_fr.map_eq, Measure.map_map euclid3Split.symm.continuous.measurable
      euclid3Split.continuous.measurable]
    have hcomp : euclid3Split.symm ∘ euclid3Split = id := funext euclid3Split.symm_apply_apply
    rw [hcomp, Measure.map_id]
  rcases (memSlobodeckij_iff.mp (memBoundarySlobodeckij_iff.mp hg)) with ⟨hg_lp0, hg_gag0⟩
  rw [Measure.restrict_univ, ENNReal.ofReal_ofNat] at hg_lp0
  have hac_σ : σ_E ≪ frontierSurfaceMeasure Ω := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => ?_
    rw [hc_eq, smul_apply, smul_eq_mul, mul_eq_zero] at hs
    exact hs.resolve_left (ENNReal.coe_ne_zero.mpr hc_ne)
  have hg_asm_σE : AEStronglyMeasurable g σ_E := hg_lp0.aestronglyMeasurable.mono_ac hac_σ
  have hg_L2_σE : eLpNorm g 2 σ_E = ((c : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) *
      eLpNorm g 2 (frontierSurfaceMeasure Ω) := by
    have hsq : eLpNorm g 2 σ_E ^ 2 =
        (((c : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * eLpNorm g 2 (frontierSurfaceMeasure Ω)) ^ 2 := by
      rw [eLpNorm_two_sq hg_asm_σE, mul_pow, eLpNorm_two_sq hg_lp0.aestronglyMeasurable,
        hc_eq, lintegral_smul_measure, smul_eq_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top, one_mul]
    have hroot := congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) hsq
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hroot
  have hg'_L2_eq : eLpNorm g' 2 σ' = eLpNorm g 2 σ_E :=
    eLpNorm_comp_measurePreserving hg_asm_σE hmp_fr_symm
  have hg'_lp : MemLp g' 2 σ' := by
    rw [memLp_iff, hg'_L2_eq, hg_L2_σE]
    refine ENNReal.mul_lt_top ?_ hg_lp0.eLpNorm_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hc_ne))
  have hg'_gag_eq : gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' =
      (c : ℝ≥0∞)⁻¹ * gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g := by
    have hfin_σ' : IsFiniteMeasure σ' := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr⟩
    have hfin_σE : IsFiniteMeasure σ_E := ⟨by rw [Measure.restrict_apply_univ]; exact hfin_fr_E⟩
    have hmp_prod : MeasurePreserving (Prod.map euclid3Split.symm euclid3Split.symm)
        (σ'.prod σ') (σ_E.prod σ_E) := hmp_fr_symm.prod hmp_fr_symm
    have hsq : gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' ^ 2 =
        ((c : ℝ≥0∞)⁻¹ * gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g) ^ 2 := by
      rw [gagliardoSeminorm_half_sq, mul_pow, gagliardoSeminorm_half_sq, hc_eq,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, lintegral_smul_measure,
        smul_eq_mul, ← mul_assoc]
      have hcancel : (c : ℝ≥0∞)⁻¹ ^ 2 * ((c : ℝ≥0∞) * (c : ℝ≥0∞)) = 1 := by
        rw [sq, mul_assoc, ← mul_assoc (c : ℝ≥0∞)⁻¹ (c : ℝ≥0∞),
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top, one_mul,
          ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.mpr hc_ne) ENNReal.coe_ne_top]
      rw [hcancel, one_mul]
      let g₀ : Euclid3 → ℝ := hg_lp0.aestronglyMeasurable.mk g
      have hmeas_g : Measurable (fun w : Euclid3 × Euclid3 =>
          ‖g₀ w.1 - g₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3) := by
        have hm : Measurable g₀ := hg_lp0.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        exact (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).eNorm.pow_const 2).div
          ((measurable_fst.sub measurable_snd).eNorm.pow_const 3)
      have hae_gE : g =ᵐ[σ_E] g₀ := hac_σ.ae_eq hg_lp0.aestronglyMeasurable.ae_eq_mk
      have hae_g' : g' =ᵐ[σ'] fun z => g₀ (euclid3Split.symm z) :=
        hmp_fr_symm.quasiMeasurePreserving.ae hae_gE
      have hae_l : (fun w : Space3B × Space3B =>
            ‖g' w.1 - g' w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3) =ᵐ[σ'.prod σ']
          fun w => ‖g₀ (euclid3Split.symm w.1) - g₀ (euclid3Split.symm w.2)‖ₑ ^ 2 /
            ‖euclid3Split.symm w.1 - euclid3Split.symm w.2‖ₑ ^ 3 := by
        have h1 := Measure.quasiMeasurePreserving_fst (μ := σ') (ν := σ') |>.ae hae_g'
        have h2 := Measure.quasiMeasurePreserving_snd (μ := σ') (ν := σ') |>.ae hae_g'
        filter_upwards [h1, h2] with w hw1 hw2
        have hden : ‖euclid3Split.symm w.1 - euclid3Split.symm w.2‖ₑ = ‖w.1 - w.2‖ₑ := by
          rw [← map_sub, ← ofReal_norm, ← ofReal_norm, euclid3Split.symm.norm_map]
        rw [hw1, hw2, hden]
      have hae_r : (fun w : Euclid3 × Euclid3 => ‖g w.1 - g w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3)
          =ᵐ[σ_E.prod σ_E]
          fun w => ‖g₀ w.1 - g₀ w.2‖ₑ ^ 2 / ‖w.1 - w.2‖ₑ ^ 3 := by
        have h1 := Measure.quasiMeasurePreserving_fst (μ := σ_E) (ν := σ_E) |>.ae hae_gE
        have h2 := Measure.quasiMeasurePreserving_snd (μ := σ_E) (ν := σ_E) |>.ae hae_gE
        filter_upwards [h1, h2] with w hw1 hw2
        rw [hw1, hw2]
      rw [lintegral_congr_ae hae_l, lintegral_congr_ae hae_r]
      exact hmp_prod.lintegral_comp hmeas_g
    have hroot := congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) hsq
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] using hroot
  have hg'_gag_lt : gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ := by
    rw [hg'_gag_eq]
    exact ENNReal.mul_lt_top
      (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (ENNReal.coe_ne_zero.mpr hc_ne)))
      hg_gag0
  refine ⟨hg'_lp, hg'_gag_lt, ?_⟩
  let C_scale : ℝ := max (Real.sqrt (c : ℝ)⁻¹) (c : ℝ)⁻¹
  have hC_scale0 : 0 ≤ C_scale := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hL2_real : (eLpNorm g' 2 σ').toReal =
      Real.sqrt (c : ℝ)⁻¹ * (eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal := by
    rw [hg'_L2_eq, hg_L2_σE, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_inv,
      ENNReal.coe_toReal, ← Real.sqrt_eq_rpow]
  have hgag_real : (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal =
      (c : ℝ)⁻¹ * (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal := by
    rw [hg'_gag_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]
  have hcs : (eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal +
      (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal ≤
      Real.sqrt 2 * boundarySlobodeckijNorm (1 / 2) 2 Ω g := by
    rw [boundarySlobodeckijNorm_apply, ENNReal.ofReal_ofNat]
    set a₁ := (eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal
    set a₂ := (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal
    have hsq : (a₁ + a₂) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a₁ ^ 2 + a₂ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (a₁ - a₂)]
    exact le_of_sq_le_sq hsq (by positivity)
  rw [hL2_real, hgag_real]
  have h1 : Real.sqrt (c : ℝ)⁻¹ * (eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal +
      (c : ℝ)⁻¹ * (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal ≤
      C_scale * ((eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal) := by
    rw [mul_add]
    gcongr
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc Real.sqrt (c : ℝ)⁻¹ * (eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal +
        (c : ℝ)⁻¹ * (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal
      ≤ C_scale * ((eLpNorm g 2 (frontierSurfaceMeasure Ω)).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ (frontierSurfaceMeasure Ω) g).toReal) := h1
    _ ≤ C_scale * (Real.sqrt 2 * boundarySlobodeckijNorm (1 / 2) 2 Ω g) :=
        mul_le_mul_of_nonneg_left hcs hC_scale0
    _ = C_scale * Real.sqrt 2 * boundarySlobodeckijNorm (1 / 2) 2 Ω g := by ring

private theorem pullback_smooth_approx_euclid3 {Ω : Set Euclid3} (hΩ : IsBoundedLipschitzDomain Ω)
    {L : ℝ≥0} {Ω' : Opens Space3B} (hΩ'_eq : (Ω' : Set Space3B) = euclid3Split '' Ω)
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    {g : Euclid3 → ℝ}
    (hg'_lp : MemLp (fun z => g (euclid3Split.symm z)) 2
      ((μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))))
    (U' : TauCeti.W1p (volume : Measure Space3B) Ω' 2)
    (hU'_tr : TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' U'
      =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))]
      fun z => g (euclid3Split.symm z))
    {B : ℝ} (hU'_le : ‖U'‖ ≤ B) :
    ∃ (U : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ.isOpen⟩ 2)
      (φ : ℕ → Euclid3 → ℝ),
      ‖U‖ ≤ B ∧
      (∀ n, ContDiff ℝ ∞ (φ n)) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - TauCeti.W1p.value U x) 2
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - TauCeti.W1p.gradient U x) 2
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2
        ((μHE[2] : Measure Euclid3).restrict (frontier Ω))) atTop (𝓝 0) := by
  let σ_E : Measure Euclid3 := (μHE[2] : Measure Euclid3).restrict (frontier Ω)
  let σ' : Measure Space3B :=
    (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  let σ_fr : Measure Space3B :=
    (μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  have hσ_eq : σ_fr = σ' := by
    dsimp only [σ_fr, σ']
    rw [finrank_euclideanSpace_fin]
  let g' : Space3B → ℝ := fun z => g (euclid3Split.symm z)
  have hmp_fr : MeasurePreserving euclid3Split σ_E σ' := by
    simpa only [σ', hΩ'_eq] using measurePreserving_euclid3Split_frontier Ω
  have hdense' : ∀ n : ℕ, ∃ Φ : 𝓓((⊤ : Opens Space3B), ℝ),
      dist (TauCeti.W1p.restrictL le_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 Φ)) U' <
        ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hmem : U' ∈ closure (range fun Φ : 𝓓((⊤ : Opens Space3B), ℝ) =>
        TauCeti.W1p.restrictL (le_top : Ω' ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 Φ)) :=
      TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top ENNReal.ofNat_ne_top hΩ' hb' U'
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨_, ⟨Φ, rfl⟩, hdist⟩ := hmem ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨Φ, by rw [dist_comm]; exact hdist⟩
  choose Φ hΦ_dist using hdense'
  let uΦ : ℕ → TauCeti.W1p (volume : Measure Space3B) Ω' 2 := fun n =>
    TauCeti.W1p.restrictL le_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (Φ n))
  have huΦ_tend : Tendsto uΦ atTop (𝓝 U') := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => (hΦ_dist n).trans ?_⟩
    calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ := by gcongr
      _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
      _ < ε := hN
  have hval_tend' : Tendsto (fun n => eLpNorm (fun z => Φ n z - TauCeti.W1p.value U' z) 2
      (volume.restrict (Ω' : Set Space3B))) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_zero_of_tendsto_Lp
      (by simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
        (TauCeti.W1p.valueL.continuous.tendsto U').comp huΦ_tend)
      (fun n => TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top (Φ n)) EventuallyEq.rfl
  have hgrad_tend' : Tendsto (fun n => eLpNorm (fun z => ∇ (Φ n) z - TauCeti.W1p.gradient U' z) 2
      (volume.restrict (Ω' : Set Space3B))) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_zero_of_tendsto_Lp
      (by simpa only [Function.comp_def, TauCeti.W1p.gradientL_apply] using
        (TauCeti.W1p.gradientL.continuous.tendsto U').comp huΦ_tend)
      (fun n => (TauCeti.W1p.gradient_restrictL_ae le_top _).trans
        (ae_restrict_of_ae
          (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (Φ n)))) EventuallyEq.rfl
  have htr_tend_fr : Tendsto (fun n => eLpNorm (fun z => Φ n z - g' z) 2 σ_fr) atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_zero_of_tendsto_Lp
      (((TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb').continuous.tendsto
        U').comp huΦ_tend)
      (fun n => TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
        hΩ' hb' (Φ n).continuous.continuousOn
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae le_top (Φ n)))
      hU'_tr
  have htr_tend' : Tendsto (fun n => eLpNorm (fun z => Φ n z - g' z) 2 σ') atTop (𝓝 0) := by
    simpa only [hσ_eq] using htr_tend_fr
  have hΩ_pre : (⟨Ω, hΩ.isOpen⟩ : Opens Euclid3).1 =
      euclid3Split.toAffineIsometryEquiv ⁻¹' (Ω' : Set Space3B) := by
    change Ω = euclid3Split ⁻¹' (Ω' : Set Space3B)
    rw [hΩ'_eq]
    exact (euclid3Split.injective.preimage_image Ω).symm
  let U : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ.isOpen⟩ 2 :=
    TauCeti.W1p.compAffineIsometryEquivL euclid3Split.toAffineIsometryEquiv hΩ_pre U'
  let φ : ℕ → Euclid3 → ℝ := fun n x => Φ n (euclid3Split x)
  have hmp_open : MeasurePreserving euclid3Split (volume.restrict Ω)
      (volume.restrict (Ω' : Set Space3B)) := by
    simpa only [hΩ'_eq] using measurePreserving_euclid3Split_restrict_open hΩ.isOpen
  refine ⟨U, φ, (TauCeti.W1p.norm_compAffineIsometryEquivL_le _ _ U').trans hU'_le,
    fun n => (Φ n).contDiff.comp euclid3Split.contDiff, ?_, ?_, ?_⟩
  · refine hval_tend'.congr fun n => ?_
    have hae : (fun x => φ n x - TauCeti.W1p.value U x) =ᵐ[volume.restrict Ω]
        fun x => Φ n (euclid3Split x) - TauCeti.W1p.value U' (euclid3Split x) := by
      filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae
        euclid3Split.toAffineIsometryEquiv hΩ_pre U'] with x hx
      dsimp only [φ]
      rw [hx]
      rfl
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_comp_measurePreserving
      ((Φ n).continuous.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)) hmp_open).symm
  · refine hgrad_tend'.congr fun n => ?_
    have hae : (fun x => ‖∇ (φ n) x - TauCeti.W1p.gradient U x‖) =ᵐ[volume.restrict Ω]
        fun x => ‖∇ (Φ n) (euclid3Split x) - TauCeti.W1p.gradient U' (euclid3Split x)‖ := by
      filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
        euclid3Split.toAffineIsometryEquiv hΩ_pre U'] with x hx
      rw [gradient_comp_euclid3Split (Φ n).contDiff x, hx]
      change ‖euclid3Split.symm (∇ (Φ n) (euclid3Split x)) -
          euclid3Split.symm (TauCeti.W1p.gradient U' (euclid3Split x))‖ = _
      rw [← map_sub, euclid3Split.symm.norm_map]
    have hmeas_z : AEStronglyMeasurable
        (fun z => ∇ (Φ n) z - TauCeti.W1p.gradient U' z)
        (volume.restrict (Ω' : Set Space3B)) := by
      have hcont_g : Continuous (fun z => ∇ (Φ n) z) :=
        (InnerProductSpace.toDual ℝ Space3B).symm.continuous.comp
          ((Φ n).contDiff.continuous_fderiv (by simp))
      exact hcont_g.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
    have hmeas_x : AEStronglyMeasurable
        (fun x => ∇ (φ n) x - TauCeti.W1p.gradient U x) (volume.restrict Ω) := by
      have hcont_g : Continuous (fun x => ∇ (φ n) x) :=
        (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp
          (((Φ n).contDiff.comp euclid3Split.contDiff).continuous_fderiv (by simp))
      exact hcont_g.aestronglyMeasurable.sub (Lp.aestronglyMeasurable _)
    have h1 := eLpNorm_comp_measurePreserving (p := 2) hmeas_z.norm hmp_open
    rw [← eLpNorm_norm (fun z => ∇ (Φ n) z - TauCeti.W1p.gradient U' z) hmeas_z,
      ← eLpNorm_norm (fun x => ∇ (φ n) x - TauCeti.W1p.gradient U x) hmeas_x,
      eLpNorm_congr_ae hae]
    exact h1.symm
  · refine htr_tend'.congr fun n => ?_
    have hcomp_eq : (fun x => φ n x - g x) = (fun z => Φ n z - g' z) ∘ euclid3Split := by
      funext x
      dsimp only [Function.comp_apply, φ, g']
      rw [euclid3Split.symm_apply_apply]
    rw [hcomp_eq]
    exact (eLpNorm_comp_measurePreserving
      ((Φ n).continuous.aestronglyMeasurable.sub hg'_lp.aestronglyMeasurable) hmp_fr).symm

private theorem frontierTrace_finset_sum_partition_ae {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ' : (Ω' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × E))))
    {ι : Type*} {t : Finset ι} {ψ₀ : WithLp 2 (ℝ × E) → ℝ} {ψ : ι → WithLp 2 (ℝ × E) → ℝ}
    (hψ₀_sub : tsupport ψ₀ ⊆ (Ω' : Set (WithLp 2 (ℝ × E))))
    (hsum_cl : ∀ x ∈ closure (Ω' : Set (WithLp 2 (ℝ × E))), ψ₀ x + ∑ i ∈ t, ψ i x = 1)
    {g' : WithLp 2 (ℝ × E) → ℝ}
    (u_i : t → TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω' 2)
    (hu_tr : ∀ i : t,
      TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' (u_i i)
        =ᵐ[(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω' : Set (WithLp 2 (ℝ × E))))]
        fun z => ψ i z * g' z) :
    TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' (∑ i : t, u_i i)
      =ᵐ[(μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω' : Set (WithLp 2 (ℝ × E))))] g' := by
  let σ_fr : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[Module.finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω' : Set (WithLp 2 (ℝ × E))))
  have hmap : TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' (∑ i : t, u_i i) =
      ∑ i : t, TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' (u_i i) :=
    map_sum _ _ _
  rw [hmap]
  filter_upwards [Lp.coeFn_finsetSum (μ := σ_fr) Finset.univ
      (fun i : t => TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' (u_i i)),
    ae_all_iff.mpr hu_tr, ae_restrict_mem isClosed_frontier.measurableSet] with z hz hi hzF
  rw [hz, Finset.sum_apply]
  simp only [hi, ← Finset.sum_mul]
  have hψ₀0 : ψ₀ z = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
    (Ω'.isOpen.frontier_eq ▸ hzF).2 (hψ₀_sub hm)
  have hsum1 : ∑ i : t, ψ i z = 1 := by
    have h1 := hsum_cl z (frontier_subset_closure hzF)
    rw [hψ₀0, zero_add] at h1
    simpa only [Finset.sum_coe_sort t (fun x => ψ x z)] using h1
  rw [hsum1, one_mul]

private theorem exists_global_split_extension {Ω' : Opens Space3B} {L : ℝ≥0}
    (hΩ' : (Ω' : Set Space3B).IsLipschitzDomainWith L)
    (hb' : Bornology.IsBounded (Ω' : Set Space3B))
    (hfin_fr : (μHE[2] : Measure Space3B) (frontier (Ω' : Set Space3B)) < ⊤)
    {C_hs : ℝ} (hC_hs : 0 ≤ C_hs)
    (hhs : ∀ f : Plane2B → ℝ,
      MemLp f 2 (volume : Measure Plane2B) →
      gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f < ⊤ →
      ∃ v : TauCeti.W1p (volume : Measure Space3B)
        (TauCeti.normalHalfSpace (E := Plane2B) 0) 2,
        (TauCeti.W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 v : Plane2B → ℝ) =ᵐ[volume] f ∧
        ‖v‖ ≤ C_hs * (eLpNorm f 2 (volume : Measure Plane2B) +
          gagliardoSeminorm 2 (1 / 2) 2 univ (volume : Measure Plane2B) f).toReal) :
    ∃ C_sum : ℝ, 0 ≤ C_sum ∧
      ∀ g' : Space3B → ℝ,
        let σ' := (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
        MemLp g' 2 σ' →
        gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ →
        ∃ U' : TauCeti.W1p (volume : Measure Space3B) Ω' 2,
          ‖U'‖ ≤ C_sum * ((eLpNorm g' 2 σ').toReal +
            (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) ∧
          TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' U'
            =ᵐ[(μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict
              (frontier (Ω' : Set Space3B))] g' := by
  obtain ⟨t, e, φc, a, b, ψ₀, ψ, hcharts, ⟨-, -, -, hψ₀_sub⟩, hψ_props, hsum_cl⟩ :=
    hΩ'.exists_contDiff_partitionOfUnity hb'
  let σ' : Measure Space3B :=
    (μHE[2] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  let σ_fr : Measure Space3B :=
    (μHE[Module.finrank ℝ Plane2B] : Measure Space3B).restrict (frontier (Ω' : Set Space3B))
  have hchart_ext : ∀ i : t,
      ∃ C_i : ℝ, 0 ≤ C_i ∧
        ∀ g' : Space3B → ℝ, MemLp g' 2 σ' →
          gagliardoSeminorm 2 (1 / 2) 2 univ σ' g' < ⊤ →
          ∃ u : TauCeti.W1p (volume : Measure Space3B) Ω' 2,
            ‖u‖ ≤ C_i * ((eLpNorm g' 2 σ').toReal +
              (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) ∧
            TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u =ᵐ[σ_fr]
              fun z => ψ i z * g' z := by
    intro i
    obtain ⟨-, -, hch, -⟩ := hcharts i i.2
    obtain ⟨hψi, -, hψi_cpt, hψi_sub⟩ := hψ_props i i.2
    have hsub_full : tsupport (ψ i) ⊆ e i ⁻¹' TauCeti.normalCylinder (a i) (b i) := by
      refine hψi_sub.trans (preimage_mono ?_)
      have hnonneg : 0 ≤ 2 * (L : ℝ) * b i := by
        have hbpos : 0 < b i := ((Set.isLipschitzChartWith_iff ..).mp hch).2.1
        positivity
      exact TauCeti.normalCylinder_mono (E := Plane2B) (by linarith) le_rfl
    exact exists_single_chart_extension_of_contDiff hΩ' hb' hfin_fr hC_hs hhs hch hψi hψi_cpt
      hsub_full
  choose C_i hC_i0 hC_i using hchart_ext
  let C_sum : ℝ := ∑ i : t, C_i i
  refine ⟨C_sum, Finset.sum_nonneg fun i _ => hC_i0 i, fun g' hg'_lp hg'_gag => ?_⟩
  have hex_u : ∀ i : t, ∃ u : TauCeti.W1p (volume : Measure Space3B) Ω' 2,
      ‖u‖ ≤ C_i i * ((eLpNorm g' 2 σ').toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) ∧
      TauCeti.W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ' hb' u =ᵐ[σ_fr]
        fun z => ψ i z * g' z := fun i => hC_i i g' hg'_lp hg'_gag
  choose u_i hu_norm hu_tr using hex_u
  refine ⟨∑ i : t, u_i i, ?_,
    frontierTrace_finset_sum_partition_ae (E := Plane2B) hΩ' hb' hψ₀_sub hsum_cl u_i hu_tr⟩
  calc ‖∑ i : t, u_i i‖ ≤ ∑ i : t, ‖u_i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : t, C_i i * ((eLpNorm g' 2 σ').toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) :=
        Finset.sum_le_sum fun i _ => hu_norm i
    _ = C_sum * ((eLpNorm g' 2 σ').toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ σ' g').toReal) :=
        (Finset.sum_mul _ _ _).symm

/-- **Global scalar trace right-inverse with smooth approximation on a bounded Lipschitz domain**:
for every bounded Lipschitz domain $\Omega \subset \mathbb{R}^3$, there exists $C \ge 0$ such that
every scalar boundary datum $g \in H^{1/2}(\partial\Omega; \mathbb{R})$ admits a lifting
$U \in W^{1,2}(\Omega)$ with $\|U\|_{W^{1,2}(\Omega)} \le C \|g\|_{H^{1/2}(\partial\Omega)}$
together with a sequence of smooth functions $\varphi_n \in C^\infty(\mathbb{R}^3; \mathbb{R})$
converging to $U$ in $W^{1,2}(\Omega)$ and to $g$ in $L^2(\partial\Omega, \mu_{\mathrm{HE}}^2)$. -/
theorem exists_lipschitz_scalar_trace_rightInverse {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : Euclid3 → ℝ, MemBoundarySlobodeckij (1 / 2) 2 Ω g →
        ∃ (U : TauCeti.W1p (volume : Measure Euclid3) ⟨Ω, hΩ.isOpen⟩ 2)
          (φ : ℕ → Euclid3 → ℝ),
          ‖U‖ ≤ C * boundarySlobodeckijNorm (1 / 2) 2 Ω g ∧
          (∀ n, ContDiff ℝ ∞ (φ n)) ∧
          Tendsto (fun n => eLpNorm (fun x => φ n x - TauCeti.W1p.value U x) 2
            (volume.restrict Ω)) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (fun x => ∇ (φ n) x - TauCeti.W1p.gradient U x) 2
            (volume.restrict Ω)) atTop (𝓝 0) ∧
          Tendsto (fun n => eLpNorm (fun x => φ n x - g x) 2
            ((μHE[2] : Measure Euclid3).restrict (frontier Ω))) atTop (𝓝 0) := by
  let Ω' : Opens Space3B :=
    ⟨euclid3Split '' Ω, euclid3Split.toHomeomorph.isOpenMap _ hΩ.isOpen⟩
  obtain ⟨L, hΩ', hb'⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ (by decide : 0 < 3)
  have hfin_fr : (μHE[2] : Measure Space3B) (frontier (Ω' : Set Space3B)) < ⊤ := by
    have himg : frontier (Ω' : Set Space3B) = euclid3Split '' frontier Ω :=
      (euclid3Split.toHomeomorph.image_frontier Ω).symm
    rw [himg, euclid3Split.isometry.euclideanHausdorffMeasure_image]
    exact
      PaperLib.MeasureTheory.euclideanHausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
        hΩ
  let c : ℝ≥0 :=
    (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)
  have hc_eq : frontierSurfaceMeasure Ω =
      (c : ℝ≥0∞) • ((μHE[2] : Measure Euclid3).restrict (frontier Ω)) :=
    PaperLib.MeasureTheory.frontierSurfaceMeasure_eq_smul_euclideanHausdorffMeasure Ω
  obtain ⟨C_hs, hC_hs, hhs⟩ := exists_halfSpace_gagliardo_extension
  obtain ⟨C_sum, hC_sum0, hglob⟩ := exists_global_split_extension hΩ' hb' hfin_fr hC_hs hhs
  let C_scale : ℝ := max (Real.sqrt (c : ℝ)⁻¹) (c : ℝ)⁻¹
  have hC_scale0 : 0 ≤ C_scale := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  let C : ℝ := C_sum * C_scale * Real.sqrt 2
  refine ⟨C, by positivity, fun g hg => ?_⟩
  obtain ⟨hg'_lp, hg'_gag_lt, hcomb⟩ :=
    transfer_boundary_slobodeckij_to_split hΩ hc_ne hc_eq hg
  obtain ⟨U', hU'_norm, hU'_tr⟩ := hglob (fun z => g (euclid3Split.symm z)) hg'_lp hg'_gag_lt
  refine pullback_smooth_approx_euclid3 (Ω' := Ω') hΩ rfl hΩ' hb' hg'_lp U' hU'_tr ?_
  calc ‖U'‖ ≤ C_sum * (C_scale * Real.sqrt 2 * boundarySlobodeckijNorm (1 / 2) 2 Ω g) :=
        hU'_norm.trans (mul_le_mul_of_nonneg_left hcomb hC_sum0)
    _ = C * boundarySlobodeckijNorm (1 / 2) 2 Ω g := by dsimp only [C]; ring

end MeasureTheory
