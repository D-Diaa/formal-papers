/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import PaperLib.Statistics.Dependence.DistanceCovariance.Continuity

import Mathlib.Probability.StrongLaw

/-!
# Strong and Perturbed Consistency of Sample Distance Covariance

This module proves the Székely–Rizzo–Bakirov strong consistency theorem for sample distance
covariance on Euclidean spaces (`p ≥ 1`, `q ≥ 1`) under pairwise independence and finite first
moments, together with almost-sure and in-probability consistency under $L^1$-vanishing triangular
sample perturbations.

## Main results

* `ProbabilityTheory.tendsto_empiricalDistCovSq_ae`: Székely–Rizzo–Bakirov almost-sure consistency
  of `empiricalDistCovSq` for pairwise independent, identically distributed Euclidean random
  vectors with finite first moments.
* `ProbabilityTheory.tendsto_empiricalDistCovSq_perturbed_ae`: almost-sure consistency of
  `empiricalDistCovSq` under empirical $L^1$-vanishing triangular sample perturbations.
* `ProbabilityTheory.tendstoInMeasure_empiricalDistCovSq_perturbed`,
  `ProbabilityTheory.tendsto_empiricalDistCovSq_perturbed_prob`: convergence in measure and in
  probability of `empiricalDistCovSq` under empirical $L^1$-vanishing triangular perturbations.

## Implementation notes

The proof combines the measure-sequence and coupled $L^1$-perturbation continuity criteria from
`PaperLib.Statistics.Dependence.DistanceCovariance.Continuity` with Etemadi's strong law of large
numbers (`ProbabilityTheory.strong_law_ae_real`):

1. Countable SLLN on rational frequencies $\mathbb{Q}^p \times \mathbb{Q}^q$ together with uniform
   equicontinuity yields simultaneous almost-sure pointwise convergence of the empirical joint
   characteristic function across all $(t, s) \in \mathbb{R}^p \times \mathbb{R}^q$.
2. A half-open cube and finite grid discretization reduces almost-sure convergence of the marginal
   pairwise distance $V$-statistics to countable one-sample SLLNs and dominated convergence.
3. Coupled empirical measures and the Riesz subsequence characterization of convergence in measure
   yield the almost-sure and in-probability perturbation consistency theorems.

## References

* Gábor J. Székely, Maria L. Rizzo, and Nail K. Bakirov, *Measuring and testing dependence by
  correlation of distances*, The Annals of Statistics **35** (2007), no. 6, 2769–2794,
  doi:10.1214/009053607000000505.
* Nasrollah Etemadi, *An elementary proof of the strong law of large numbers*, Zeitschrift für
  Wahrscheinlichkeitstheorie und verwandte Gebiete **55** (1981), 119–122,
  doi:10.1007/BF01013465.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1.
* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, New York, 1999,
  doi:10.1002/9780470316962.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Empirical measure helpers -/

private lemma empiricalMeasure_eq_ofFintype {α : Type*} [MeasurableSpace α] (x : ℕ → α) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

private lemma map_empiricalMeasureOfFintype_toMeasure {α β κ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Fintype κ] [Nonempty κ] {f : α → β} (hf : Measurable f) (x : κ → α) :
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α).map f =
      (TauCeti.Probability.empiricalMeasureOfFintype (f ∘ x) : Measure β) := by
  rw [← ProbabilityMeasure.toMeasure_map, TauCeti.Probability.map_empiricalMeasureOfFintype hf]

private lemma integrable_of_empiricalMeasureOfFintype {κ α E : Type*} [Fintype κ] [Nonempty κ]
    [MeasurableSpace α] [NormedAddCommGroup E]
    (x : κ → α) (f : α → E) (hf : StronglyMeasurable f) :
    Integrable f (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  exact integrable_finsetSum_measure.mpr fun _ _ ↦
    (integrable_dirac' hf (by simp)).smul_measure (by simp)

private lemma integrable_of_empiricalMeasure {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (x : ℕ → α) (n : ℕ) (f : α → E) (hf : StronglyMeasurable f) :
    Integrable f (TauCeti.Probability.empiricalMeasure x n : Measure α) := by
  rw [empiricalMeasure_eq_ofFintype]
  exact integrable_of_empiricalMeasureOfFintype _ f hf

private lemma integral_norm_sub_empiricalMeasureOfFintype_prod {κ : Type*} [Fintype κ] [Nonempty κ]
    {p : ℕ} (x : κ → EuclideanSpace ℝ (Fin p)) :
    ∫ z, ‖z.1 - z.2‖
      ∂((TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin p))).prod
        (TauCeti.Probability.empiricalMeasureOfFintype x :
          Measure (EuclideanSpace ℝ (Fin p)))) =
      ((Fintype.card κ : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, ‖x i - x j‖ := by
  let ν : Measure (EuclideanSpace ℝ (Fin p)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype x : Measure (EuclideanSpace ℝ (Fin p)))
  have h_id : Integrable (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) ν :=
    integrable_of_empiricalMeasureOfFintype x id stronglyMeasurable_id
  have hprod : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      ‖z.1 - z.2‖) (ν.prod ν) := ((h_id.comp_fst ν).sub (h_id.comp_snd ν)).norm
  rw [integral_prod _ hprod]
  have hinner : ∀ u : EuclideanSpace ℝ (Fin p), ∫ v, ‖u - v‖ ∂ν =
      (Fintype.card κ : ℝ)⁻¹ * ∑ j, ‖u - x j‖ := fun u ↦ by
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (by fun_prop)]
    simp [smul_eq_mul]
  simp_rw [hinner]
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
    (Continuous.stronglyMeasurable (by fun_prop))]
  simp only [smul_eq_mul, ← Finset.mul_sum, ← mul_assoc, sq, mul_inv_rev]

/-! ### Empirical characteristic function strong law -/

private lemma ae_tendsto_empirical_integral_real {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {Z : ℕ → Ω → α}
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {φ : α → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable (fun ω ↦ φ (Z 0 ω)) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ ∫ z, φ z ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure α))
      atTop (𝓝 (∫ ω, φ (Z 0 ω) ∂μ)) := by
  have hslln := ProbabilityTheory.strong_law_ae_real (fun i ω ↦ φ (Z i ω)) hφ_int
    (fun _ _ hij ↦ (hZ_indep hij).comp hφ_meas hφ_meas)
    (fun i ↦ (hZ_ident i).comp hφ_meas)
  filter_upwards [hslln] with ω hω
  refine (hω.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
  rw [TauCeti.Probability.integral_empiricalMeasure hφ_meas.stronglyMeasurable]
  simp [div_eq_inv_mul, smul_eq_mul]

private lemma ae_tendsto_empirical_indicator_real {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {Z : ℕ → Ω → α}
    (hZ0_meas : Measurable (Z 0))
    (hZ_indep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ)
    {S : Set α} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ ∫ z, S.indicator (1 : α → ℝ) z
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n : Measure α))
      atTop (𝓝 (∫ ω, S.indicator (1 : α → ℝ) (Z 0 ω) ∂μ)) := by
  have hm : Measurable (S.indicator (1 : α → ℝ)) := measurable_const.indicator hS
  exact ae_tendsto_empirical_integral_real hZ_indep hZ_ident hm
    ((integrable_const (1 : ℝ)).mono' (hm.comp hZ0_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by by_cases h : Z 0 ω ∈ S <;> simp [h]))

private lemma norm_euclidean_le_sum_abs {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ‖u‖ ≤ ∑ j : Fin p, |u j| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) (Finset.mem_univ j)) (abs_nonneg _)

private lemma exists_rat_euclidean_approx {p : ℕ} (t : EuclideanSpace ℝ (Fin p)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ r : Fin p → ℚ,
      ‖(WithLp.toLp 2 (fun j ↦ (r j : ℝ)) : EuclideanSpace ℝ (Fin p)) - t‖ < δ := by
  have hε : 0 < δ / ((p : ℝ) + 1) := div_pos hδ (by positivity)
  have hex : ∀ j : Fin p, ∃ q : ℚ, |(q : ℝ) - t j| < δ / ((p : ℝ) + 1) := fun j ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show t j - δ / ((p : ℝ) + 1) < t j + δ / ((p : ℝ) + 1) by linarith)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose r hr using hex
  refine ⟨r, (norm_euclidean_le_sum_abs _).trans_lt ?_⟩
  calc
    ∑ j : Fin p, |((WithLp.toLp 2 fun k ↦ (r k : ℝ) : EuclideanSpace ℝ (Fin p)) - t) j|
        = ∑ j : Fin p, |(r j : ℝ) - t j| := rfl
    _ ≤ ∑ _j : Fin p, δ / ((p : ℝ) + 1) := Finset.sum_le_sum fun j _ ↦ (hr j).le
    _ = (p : ℝ) * (δ / ((p : ℝ) + 1)) := by simp
    _ < ((p : ℝ) + 1) * (δ / ((p : ℝ) + 1)) := mul_lt_mul_of_pos_right (lt_add_one (p : ℝ)) hε
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma jointCharFun_eq_cos_add_sin_mul_I {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (t : E) (s : F) :
    jointCharFun X Y μ t s =
      ((∫ ω, Real.cos (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) ∂μ : ℝ) : ℂ) +
        ((∫ ω, Real.sin (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) ∂μ : ℝ) : ℂ) * Complex.I := by
  have hθ : AEMeasurable (fun ω ↦ ⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) μ :=
    ((continuous_fst.inner continuous_const).add
      (continuous_snd.inner continuous_const)).measurable.comp_aemeasurable (hX.prodMk hY)
  have hc : Integrable (fun ω ↦ ((Real.cos (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.measurable.comp_aemeasurable hθ).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
  have hs : Integrable (fun ω ↦ ((Real.sin (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) : ℝ) : ℂ) * Complex.I) μ :=
    (Complex.ofRealCLM.integrable_comp ((integrable_const (1 : ℝ)).mono'
      (Real.continuous_sin.measurable.comp_aemeasurable hθ).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))).mul_const _
  rw [jointCharFun_def]
  have hpt : (fun ω ↦ Complex.exp ((⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) * Complex.I)) =
      fun ω ↦ ((Real.cos (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) : ℝ) : ℂ) +
        ((Real.sin (⟪X ω, t⟫_ℝ + ⟪Y ω, s⟫_ℝ) : ℝ) : ℂ) * Complex.I := by
    ext ω
    rw [← Complex.ofReal_add, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hpt, integral_add hc hs, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

private lemma ae_forall_tendsto_empirical_jointCharFun {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)))
    (hXY_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hXY_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hX_int : Integrable (X 0) μ) (hY_int : Integrable (Y 0) μ) :
    ∀ᵐ ω ∂μ, ∀ (t : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin q)),
      Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (X i ω, Y i ω)) n :
          Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) t s)
        atTop (𝓝 (jointCharFun (X 0) (Y 0) μ t s)) := by
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) := fun i ω ↦ (X i ω, Y i ω)
  let toE (r : Fin p → ℚ) : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun j ↦ (r j : ℝ))
  let toF (r : Fin q → ℚ) : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ (r j : ℝ))
  -- Step 1: Apply Etemadi's SLLN to the marginal norms and all rational frequency pairs.
  have hnormX := ae_tendsto_empirical_integral_real hXY_indep hXY_ident
    (φ := fun z ↦ ‖z.1‖) measurable_fst.norm hX_int.norm
  have hnormY := ae_tendsto_empirical_integral_real hXY_indep hXY_ident
    (φ := fun z ↦ ‖z.2‖) measurable_snd.norm hY_int.norm
  have hrat : ∀ᵐ ω ∂μ, ∀ r : (Fin p → ℚ) × (Fin q → ℚ),
      Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd
        (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n :
          Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) (toE r.1) (toF r.2))
        atTop (𝓝 (jointCharFun (X 0) (Y 0) μ (toE r.1) (toF r.2))) := by
    rw [ae_all_iff]
    intro r
    let θ (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ :=
      ⟪z.1, toE r.1⟫_ℝ + ⟪z.2, toF r.2⟫_ℝ
    have hθ_meas : Measurable θ :=
      ((continuous_fst.inner continuous_const).add
        (continuous_snd.inner continuous_const)).measurable
    have hcos := ae_tendsto_empirical_integral_real hXY_indep hXY_ident
      (φ := fun z ↦ Real.cos (θ z)) (Real.continuous_cos.measurable.comp hθ_meas)
      ((integrable_const (1 : ℝ)).mono' (Real.continuous_cos.measurable.comp
        (hθ_meas.comp (hXY_meas 0))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _))
    have hsin := ae_tendsto_empirical_integral_real hXY_indep hXY_ident
      (φ := fun z ↦ Real.sin (θ z)) (Real.continuous_sin.measurable.comp hθ_meas)
      ((integrable_const (1 : ℝ)).mono' (Real.continuous_sin.measurable.comp
        (hθ_meas.comp (hXY_meas 0))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))
    filter_upwards [hcos, hsin] with ω hωc hωs
    rw [jointCharFun_eq_cos_add_sin_mul_I (X := X 0) (Y := Y 0)
      (measurable_fst.comp (hXY_meas 0)).aemeasurable
      (measurable_snd.comp (hXY_meas 0)).aemeasurable]
    simp_rw [jointCharFun_eq_cos_add_sin_mul_I measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hωc).add
      ((Complex.continuous_ofReal.tendsto _ |>.comp hωs).mul_const _)
  -- Step 2: Extend pointwise convergence from `ℚ^p × ℚ^q` to `ℝ^p × ℝ^q` via equicontinuity.
  filter_upwards [hnormX, hnormY, hrat] with ω hωX hωY hωrat t s
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (∫ ω', ‖X 0 ω'‖ ∂μ) + (∫ ω', ‖Y 0 ω'‖ ∂μ) + 3
  have hIX_nn : 0 ≤ ∫ ω', ‖X 0 ω'‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hIY_nn : 0 ≤ ∫ ω', ‖Y 0 ω'‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hδ : 0 < ε / (4 * M) := div_pos hε (by positivity)
  obtain ⟨rt, hrt⟩ := exists_rat_euclidean_approx t hδ
  obtain ⟨rs, hrs⟩ := exists_rat_euclidean_approx s hδ
  have hevX := hωX.eventually (gt_mem_nhds (lt_add_one (∫ ω', ‖X 0 ω'‖ ∂μ)))
  have hevY := hωY.eventually (gt_mem_nhds (lt_add_one (∫ ω', ‖Y 0 ω'‖ ∂μ)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hevX.and hevY)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hωrat (rt, rs))) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hnX, hnY⟩ := hN₁ n ((le_max_left _ _).trans hn)
  have hnR := hN₂ n ((le_max_right _ _).trans hn)
  let μn : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :=
    (TauCeti.Probability.empiricalMeasure (fun i ↦ Z i ω) n :
      Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)))
  have hμnX_int : Integrable Prod.fst μn :=
    integrable_of_empiricalMeasure _ _ _ measurable_fst.stronglyMeasurable
  have hμnY_int : Integrable Prod.snd μn :=
    integrable_of_empiricalMeasure _ _ _ measurable_snd.stronglyMeasurable
  have hlip1 := norm_jointCharFun_sub_le hμnX_int hμnY_int t (toE rt) s (toF rs)
  have hlip2 := norm_jointCharFun_sub_le hX_int hY_int (toE rt) t (toF rs) s
  rw [norm_sub_rev t (toE rt), norm_sub_rev s (toF rs)] at hlip1
  rw [dist_eq_norm] at hnR ⊢
  have hμnX_nn : 0 ≤ ∫ z, ‖z.1‖ ∂μn := integral_nonneg fun _ ↦ norm_nonneg _
  have hμnY_nn : 0 ≤ ∫ z, ‖z.2‖ ∂μn := integral_nonneg fun _ ↦ norm_nonneg _
  have hsum_emp : (∫ z, ‖z.1‖ ∂μn) + (∫ z, ‖z.2‖ ∂μn) < M := by dsimp [M] at *; linarith
  have hsum_pop : (∫ ω', ‖X 0 ω'‖ ∂μ) + (∫ ω', ‖Y 0 ω'‖ ∂μ) < M := by dsimp [M]; linarith
  have hbd1 : ‖jointCharFun Prod.fst Prod.snd μn t s -
      jointCharFun Prod.fst Prod.snd μn (toE rt) (toF rs)‖ ≤ ε / (4 * M) * M :=
    hlip1.trans (by nlinarith [norm_nonneg (toE rt - t), norm_nonneg (toF rs - s)])
  have hbd2 : ‖jointCharFun (X 0) (Y 0) μ (toE rt) (toF rs) -
      jointCharFun (X 0) (Y 0) μ t s‖ ≤ ε / (4 * M) * M :=
    hlip2.trans (by nlinarith [norm_nonneg (toE rt - t), norm_nonneg (toF rs - s)])
  have hcancel : ε / (4 * M) * M = ε / 4 := by field_simp [hM_pos.ne']
  calc
    ‖jointCharFun Prod.fst Prod.snd μn t s - jointCharFun (X 0) (Y 0) μ t s‖
        = ‖(jointCharFun Prod.fst Prod.snd μn t s -
              jointCharFun Prod.fst Prod.snd μn (toE rt) (toF rs)) +
            (jointCharFun Prod.fst Prod.snd μn (toE rt) (toF rs) -
              jointCharFun (X 0) (Y 0) μ (toE rt) (toF rs)) +
            (jointCharFun (X 0) (Y 0) μ (toE rt) (toF rs) -
              jointCharFun (X 0) (Y 0) μ t s)‖ := by congr 1; abel
    _ ≤ ‖jointCharFun Prod.fst Prod.snd μn t s -
          jointCharFun Prod.fst Prod.snd μn (toE rt) (toF rs)‖ +
        ‖jointCharFun Prod.fst Prod.snd μn (toE rt) (toF rs) -
          jointCharFun (X 0) (Y 0) μ (toE rt) (toF rs)‖ +
        ‖jointCharFun (X 0) (Y 0) μ (toE rt) (toF rs) -
          jointCharFun (X 0) (Y 0) μ t s‖ := norm_add₃_le
    _ < ε / 4 + ε / 2 + ε / 4 := by linarith [hbd1, hbd2, hcancel]
    _ = ε := by ring

/-! ### Half-open cube grid discretization for the pairwise distance V-statistic SLLN -/

private abbrev GridIdx (p M K : ℕ) := Fin p → Fin (2 * (M + 1) * (K + 1))

private def halfOpenCube (p M : ℕ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ r : Fin p, -(M + 1 : ℝ) ≤ x r ∧ x r < (M + 1 : ℝ)}

private def gridCell (p M K : ℕ) (a : GridIdx p M K) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | ∀ r : Fin p,
    -(M + 1 : ℝ) + ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ x r ∧
      x r < -(M + 1 : ℝ) + (((a r : ℕ) : ℝ) + 1) / ((K + 1 : ℕ) : ℝ)}

private def gridRep (p M K : ℕ) (a : GridIdx p M K) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun r ↦ -(M + 1 : ℝ) + ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)

private lemma measurableSet_halfOpenCube (p M : ℕ) : MeasurableSet (halfOpenCube p M) := by
  have heq : halfOpenCube p M = ⋂ r : Fin p,
      (fun x : EuclideanSpace ℝ (Fin p) ↦ x r) ⁻¹' Set.Ico (-(M + 1 : ℝ)) (M + 1 : ℝ) := by
    ext x; simp [halfOpenCube]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj r).continuous.measurable

private lemma measurableSet_gridCell (p M K : ℕ) (a : GridIdx p M K) :
    MeasurableSet (gridCell p M K a) := by
  have heq : gridCell p M K a = ⋂ r : Fin p,
      (fun x : EuclideanSpace ℝ (Fin p) ↦ x r) ⁻¹'
        Set.Ico (-(M + 1 : ℝ) + ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ))
          (-(M + 1 : ℝ) + (((a r : ℕ) : ℝ) + 1) / ((K + 1 : ℕ) : ℝ)) := by
    ext x; simp [gridCell]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦
    measurableSet_Ico.preimage (EuclideanSpace.proj r).continuous.measurable

private lemma disjoint_gridCell {p M K : ℕ} {a b : GridIdx p M K} (hab : a ≠ b) :
    Disjoint (gridCell p M K a) (gridCell p M K b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hab
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
  · have hle : ((a r : ℕ) : ℝ) + 1 ≤ ((b r : ℕ) : ℝ) := by exact_mod_cast hlt
    have hdiv := div_le_div_of_nonneg_right hle hK.le
    linarith [(hxa r).2, (hxb r).1]
  · have hle : ((b r : ℕ) : ℝ) + 1 ≤ ((a r : ℕ) : ℝ) := by exact_mod_cast hgt
    have hdiv := div_le_div_of_nonneg_right hle hK.le
    linarith [(hxb r).2, (hxa r).1]

private lemma exists_mem_gridCell_of_mem_halfOpenCube {p M K : ℕ}
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ halfOpenCube p M) :
    ∃ a : GridIdx p M K, x ∈ gridCell p M K a := by
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hcoord : ∀ r : Fin p, ∃ m : Fin (2 * (M + 1) * (K + 1)),
      -(M + 1 : ℝ) + ((m : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ x r ∧
        x r < -(M + 1 : ℝ) + (((m : ℕ) : ℝ) + 1) / ((K + 1 : ℕ) : ℝ) := by
    intro r
    let s : ℝ := (x r + (M + 1 : ℝ)) * ((K + 1 : ℕ) : ℝ)
    have hs_nn : 0 ≤ s := mul_nonneg (by linarith [(hx r).1]) hK.le
    have hs_lt : s < ((2 * (M + 1) * (K + 1) : ℕ) : ℝ) := by
      have h1 : x r + (M + 1 : ℝ) < 2 * (M + 1 : ℝ) := by linarith [(hx r).2]
      calc
        s < (2 * (M + 1 : ℝ)) * ((K + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_right h1 hK
        _ = ((2 * (M + 1) * (K + 1) : ℕ) : ℝ) := by push_cast; ring
    refine ⟨⟨⌊s⌋₊, (Nat.floor_lt hs_nn).mpr hs_lt⟩, ?_, ?_⟩
    · have hdiv : (⌊s⌋₊ : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ x r + (M + 1 : ℝ) :=
        (div_le_iff₀ hK).mpr (Nat.floor_le hs_nn)
      linarith
    · have hdiv : x r + (M + 1 : ℝ) < ((⌊s⌋₊ : ℝ) + 1) / ((K + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀ hK).mpr (Nat.lt_floor_add_one s)
      linarith
  choose a ha using hcoord
  exact ⟨a, ha⟩

private lemma mem_halfOpenCube_of_mem_gridCell {p M K : ℕ}
    {a : GridIdx p M K} {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ gridCell p M K a) : x ∈ halfOpenCube p M := by
  intro r
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have h1 : 0 ≤ ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) := div_nonneg (Nat.cast_nonneg _) hK.le
  have ha_lt : (a r : ℕ) + 1 ≤ 2 * (M + 1) * (K + 1) := (a r).isLt
  have h2 : (((a r : ℕ) : ℝ) + 1) / ((K + 1 : ℕ) : ℝ) ≤ 2 * (M + 1 : ℝ) := by
    rw [div_le_iff₀ hK]
    calc
      ((a r : ℕ) : ℝ) + 1 = (((a r : ℕ) + 1 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 * (M + 1) * (K + 1) : ℕ) : ℝ) := by exact_mod_cast ha_lt
      _ = 2 * (M + 1 : ℝ) * ((K + 1 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨by linarith [(hx r).1], by linarith [(hx r).2]⟩

private lemma norm_sub_gridRep_le {p M K : ℕ} {a : GridIdx p M K}
    {x : EuclideanSpace ℝ (Fin p)} (hx : x ∈ gridCell p M K a) :
    ‖x - gridRep p M K a‖ ≤ Real.sqrt p / ((K + 1 : ℕ) : ℝ) := by
  have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_eq_mul_inv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hcoord : ∀ r : Fin p, ‖(x - gridRep p M K a) r‖ ^ 2 ≤ (((K + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    intro r
    have hr := hx r
    have hsub : 0 ≤ x r - (gridRep p M K a) r := by
      change 0 ≤ x r - (-(M + 1 : ℝ) + ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)); linarith [hr.1]
    have hlt : x r - (gridRep p M K a) r ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by
      change x r - (-(M + 1 : ℝ) + ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ≤ _
      have hdiff : (-(M + 1 : ℝ) + (((a r : ℕ) : ℝ) + 1) / ((K + 1 : ℕ) : ℝ)) -
          (-(M + 1 : ℝ) + ((a r : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) = ((K + 1 : ℕ) : ℝ)⁻¹ := by
        rw [add_div, one_div]; ring
      linarith [hr.2]
    have hnorm : ‖(x - gridRep p M K a) r‖ = x r - (gridRep p M K a) r := by
      change |x r - (gridRep p M K a) r| = _; exact abs_of_nonneg hsub
    rw [hnorm]
    exact (sq_le_sq₀ hsub (inv_nonneg.mpr hK.le)).mpr hlt
  calc
    ∑ r : Fin p, ‖(x - gridRep p M K a) r‖ ^ 2
        ≤ ∑ _r : Fin p, (((K + 1 : ℕ) : ℝ)⁻¹) ^ 2 := Finset.sum_le_sum fun r _ ↦ hcoord r
    _ = (p : ℝ) * (((K + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by simp

private lemma grid_approx_bound (p M K : ℕ) (u v : EuclideanSpace ℝ (Fin p)) :
    |‖u - v‖ * (halfOpenCube p M).indicator 1 u * (halfOpenCube p M).indicator 1 v -
      ∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
        ‖gridRep p M K a - gridRep p M K b‖ *
          (gridCell p M K a).indicator 1 u * (gridCell p M K b).indicator 1 v| ≤
      2 * Real.sqrt p / ((K + 1 : ℕ) : ℝ) := by
  by_cases huv : u ∈ halfOpenCube p M ∧ v ∈ halfOpenCube p M
  · obtain ⟨a₀, ha₀⟩ := exists_mem_gridCell_of_mem_halfOpenCube (K := K) huv.1
    obtain ⟨b₀, hb₀⟩ := exists_mem_gridCell_of_mem_halfOpenCube (K := K) huv.2
    have hsum_a : ∀ a, a ≠ a₀ →
        (gridCell p M K a).indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u = 0 := fun a ha ↦
      Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_gridCell ha) · ha₀) _
    have hsum_b : ∀ b, b ≠ b₀ →
        (gridCell p M K b).indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) v = 0 := fun b hb ↦
      Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_gridCell hb) · hb₀) _
    have collapse : (∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
        ‖gridRep p M K a - gridRep p M K b‖ *
          (gridCell p M K a).indicator 1 u * (gridCell p M K b).indicator 1 v) =
        ‖gridRep p M K a₀ - gridRep p M K b₀‖ := by
      rw [Finset.sum_eq_single a₀, Finset.sum_eq_single b₀]
      · simp [ha₀, hb₀]
      · intro b _ hb; rw [hsum_b b hb, mul_zero]
      · intro h; exact absurd (Finset.mem_univ b₀) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by rw [hsum_a a ha, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    have hind_uv : ‖u - v‖ * (halfOpenCube p M).indicator 1 u *
        (halfOpenCube p M).indicator 1 v = ‖u - v‖ := by
      simp [huv.1, huv.2]
    rw [hind_uv, collapse]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (u - v) - (gridRep p M K a₀ - gridRep p M K b₀) =
      (u - gridRep p M K a₀) - (v - gridRep p M K b₀) by abel]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_gridRep_le ha₀) (norm_sub_gridRep_le hb₀)).trans_eq ?_
    ring
  · have hzero_sum : (∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
        ‖gridRep p M K a - gridRep p M K b‖ *
          (gridCell p M K a).indicator 1 u * (gridCell p M K b).indicator 1 v) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hu : u ∈ gridCell p M K a
      · have hv : v ∉ gridCell p M K b := fun hvb ↦
          huv ⟨mem_halfOpenCube_of_mem_gridCell hu, mem_halfOpenCube_of_mem_gridCell hvb⟩
        simp [hv]
      · simp [hu]
    have hzero_ind : ‖u - v‖ * (halfOpenCube p M).indicator 1 u *
        (halfOpenCube p M).indicator 1 v = 0 := by
      by_cases hu : u ∈ halfOpenCube p M
      · have hv : v ∉ halfOpenCube p M := fun hv ↦ huv ⟨hu, hv⟩
        simp [hv]
      · simp [hu]
    rw [hzero_ind, hzero_sum, sub_zero, abs_zero]
    positivity

private lemma tail_decomp_bound (p M : ℕ) (u v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ‖u - v‖ - ‖u - v‖ * (halfOpenCube p M).indicator 1 u * (halfOpenCube p M).indicator 1 v ∧
    ‖u - v‖ - ‖u - v‖ * (halfOpenCube p M).indicator 1 u * (halfOpenCube p M).indicator 1 v ≤
      (‖u‖ * (halfOpenCube p M)ᶜ.indicator 1 u + ‖v‖ * (halfOpenCube p M)ᶜ.indicator 1 v) +
      ((halfOpenCube p M)ᶜ.indicator 1 u * ‖v‖ + (halfOpenCube p M)ᶜ.indicator 1 v * ‖u‖) := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  by_cases hu : u ∈ halfOpenCube p M <;> by_cases hv : v ∈ halfOpenCube p M
  · simp [hu, hv]
  · simp only [hu, hv, not_false_eq_true, mem_compl_iff, not_true_eq_false, indicator_of_mem,
      indicator_of_notMem, Pi.one_apply, mul_one, mul_zero, sub_zero, zero_mul, zero_add]
    exact ⟨norm_nonneg _, by linarith [norm_nonneg u, norm_nonneg v]⟩
  · simp only [hu, hv, not_false_eq_true, mem_compl_iff, not_true_eq_false, indicator_of_mem,
      indicator_of_notMem, Pi.one_apply, mul_one, mul_zero, sub_zero, zero_mul, add_zero]
    exact ⟨norm_nonneg _, by linarith [norm_nonneg u, norm_nonneg v]⟩
  · simp only [hu, hv, not_false_eq_true, mem_compl_iff, indicator_of_mem, indicator_of_notMem,
      Pi.one_apply, mul_one, mul_zero, sub_zero]
    exact ⟨norm_nonneg _, by linarith [norm_nonneg u, norm_nonneg v]⟩

private lemma integral_norm_sub_approx_grid {p : ℕ} (M K : ℕ)
    {ν : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν]
    (h_int : Integrable (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) ν) :
    |(∫ z, ‖z.1 - z.2‖ ∂(ν.prod ν)) -
      ∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
        ‖gridRep p M K a - gridRep p M K b‖ *
          (∫ u, (gridCell p M K a).indicator 1 u ∂ν) *
          (∫ v, (gridCell p M K b).indicator 1 v ∂ν)| ≤
      2 * Real.sqrt p / ((K + 1 : ℕ) : ℝ) +
        2 * (∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator 1 u ∂ν) +
        2 * (∫ u, (halfOpenCube p M)ᶜ.indicator 1 u ∂ν) * (∫ u, ‖u‖ ∂ν) := by
  let Q := halfOpenCube p M
  have hQ : MeasurableSet Q := measurableSet_halfOpenCube p M
  have hQc : MeasurableSet Qᶜ := hQ.compl
  have hind_int : ∀ {S : Set (EuclideanSpace ℝ (Fin p))}, MeasurableSet S →
      Integrable (fun u ↦ S.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u) ν := fun hS ↦
    (integrable_const (1 : ℝ)).indicator hS
  have hnorm_ind_int :
      Integrable (fun u ↦ ‖u‖ * Qᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u) ν := by
    refine h_int.norm.mono'
      (measurable_norm.mul (measurable_const.indicator hQc)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u ∈ Qᶜ <;> simp [hu]
  have hprod_norm : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      ‖z.1 - z.2‖) (ν.prod ν) := ((h_int.comp_fst ν).sub (h_int.comp_snd ν)).norm
  -- Step 1: Identify the finite grid sum with the integral of the piecewise-constant approximant.
  let f_in : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun z ↦ ‖z.1 - z.2‖ * Q.indicator 1 z.1 * Q.indicator 1 z.2
  have hf_in_int : Integrable f_in (ν.prod ν) := by
    refine hprod_norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · exact (((continuous_fst.sub continuous_snd).norm.measurable.mul
        ((measurable_const.indicator hQ).comp measurable_fst)).mul
        ((measurable_const.indicator hQ).comp measurable_snd)).aestronglyMeasurable
    · dsimp [f_in]
      by_cases h1 : z.1 ∈ Q <;> by_cases h2 : z.2 ∈ Q <;> simp [h1, h2]
  let f_grid : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦
    ∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
      ‖gridRep p M K a - gridRep p M K b‖ *
        (gridCell p M K a).indicator 1 z.1 * (gridCell p M K b).indicator 1 z.2
  have hcell_int : ∀ a b : GridIdx p M K,
      Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        ‖gridRep p M K a - gridRep p M K b‖ *
          (gridCell p M K a).indicator 1 z.1 * (gridCell p M K b).indicator 1 z.2) (ν.prod ν) := by
    intro a b
    have h := ((hind_int (measurableSet_gridCell p M K a)).mul_prod
      (hind_int (measurableSet_gridCell p M K b))).const_mul ‖gridRep p M K a - gridRep p M K b‖
    exact h.congr (ae_of_all _ fun _ ↦ by ring)
  have hf_grid_int : Integrable f_grid (ν.prod ν) :=
    integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hcell_int a b
  have hf_grid_val : ∫ z, f_grid z ∂(ν.prod ν) =
      ∑ a : GridIdx p M K, ∑ b : GridIdx p M K, ‖gridRep p M K a - gridRep p M K b‖ *
        (∫ u, (gridCell p M K a).indicator 1 u ∂ν) *
        (∫ v, (gridCell p M K b).indicator 1 v ∂ν) := by
    dsimp [f_grid]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hcell_int a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ hcell_int a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have heq : (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        ‖gridRep p M K a - gridRep p M K b‖ *
          (gridCell p M K a).indicator 1 z.1 * (gridCell p M K b).indicator 1 z.2) =
        fun z ↦ ‖gridRep p M K a - gridRep p M K b‖ *
          ((gridCell p M K a).indicator 1 z.1 * (gridCell p M K b).indicator 1 z.2) := by
      ext z; ring
    rw [heq, integral_const_mul,
      integral_prod_mul (fun u ↦ (gridCell p M K a).indicator 1 u)
        (fun v ↦ (gridCell p M K b).indicator 1 v)]
    ring
  -- Step 2: Bound the discretization error on `Q × Q`.
  have hgrid_diff : |(∫ z, f_in z ∂(ν.prod ν)) - ∫ z, f_grid z ∂(ν.prod ν)| ≤
      2 * Real.sqrt p / ((K + 1 : ℕ) : ℝ) := by
    rw [← integral_sub hf_in_int hf_grid_int]
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (hf_in_int.sub hf_grid_int).abs
      (integrable_const (2 * Real.sqrt p / ((K + 1 : ℕ) : ℝ)))
      fun z ↦ grid_approx_bound p M K z.1 z.2).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  -- Step 3: Bound the tail integral outside `Q × Q`.
  have htail_diff : |(∫ z, ‖z.1 - z.2‖ ∂(ν.prod ν)) - ∫ z, f_in z ∂(ν.prod ν)| ≤
      2 * (∫ u, ‖u‖ * Qᶜ.indicator 1 u ∂ν) +
        2 * (∫ u, Qᶜ.indicator 1 u ∂ν) * (∫ u, ‖u‖ ∂ν) := by
    rw [← integral_sub hprod_norm hf_in_int,
      abs_of_nonneg (integral_nonneg fun z ↦ (tail_decomp_bound p M z.1 z.2).1)]
    have ht1 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        ‖z.1‖ * Qᶜ.indicator 1 z.1) (ν.prod ν) := hnorm_ind_int.comp_fst ν
    have ht2 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        ‖z.2‖ * Qᶜ.indicator 1 z.2) (ν.prod ν) := hnorm_ind_int.comp_snd ν
    have ht3 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        Qᶜ.indicator 1 z.1 * ‖z.2‖) (ν.prod ν) := (hind_int hQc).mul_prod h_int.norm
    have ht4 : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
        Qᶜ.indicator 1 z.2 * ‖z.1‖) (ν.prod ν) :=
      (h_int.norm.mul_prod (hind_int hQc)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    refine (integral_mono (hprod_norm.sub hf_in_int)
      ((ht1.fun_add ht2).fun_add (ht3.fun_add ht4))
      fun z ↦ (tail_decomp_bound p M z.1 z.2).2).trans_eq ?_
    have h4_eq : ∫ z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p),
        Qᶜ.indicator 1 z.2 * ‖z.1‖ ∂(ν.prod ν) =
        (∫ u, ‖u‖ ∂ν) * (∫ v, Qᶜ.indicator 1 v ∂ν) := by
      rw [show (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
          Qᶜ.indicator 1 z.2 * ‖z.1‖) = fun z ↦ ‖z.1‖ * Qᶜ.indicator 1 z.2 by ext z; ring,
        integral_prod_mul (fun u ↦ ‖u‖) (fun v ↦ Qᶜ.indicator 1 v)]
    rw [integral_add (ht1.fun_add ht2) (ht3.fun_add ht4), integral_add ht1 ht2,
      integral_add ht3 ht4, integral_fun_fst (fun u ↦ ‖u‖ * Qᶜ.indicator 1 u),
      integral_fun_snd (fun u ↦ ‖u‖ * Qᶜ.indicator 1 u),
      integral_prod_mul (fun u ↦ Qᶜ.indicator 1 u) (fun v ↦ ‖v‖), h4_eq,
      probReal_univ, one_smul]
    ring
  -- Step 4: Combine both bounds by the triangle inequality.
  rw [← hf_grid_val]
  calc
    |(∫ z, ‖z.1 - z.2‖ ∂(ν.prod ν)) - ∫ z, f_grid z ∂(ν.prod ν)|
        = |((∫ z, ‖z.1 - z.2‖ ∂(ν.prod ν)) - ∫ z, f_in z ∂(ν.prod ν)) +
            ((∫ z, f_in z ∂(ν.prod ν)) - ∫ z, f_grid z ∂(ν.prod ν))| := by congr 1; ring
    _ ≤ |(∫ z, ‖z.1 - z.2‖ ∂(ν.prod ν)) - ∫ z, f_in z ∂(ν.prod ν)| +
          |(∫ z, f_in z ∂(ν.prod ν)) - ∫ z, f_grid z ∂(ν.prod ν)| := abs_add_le _ _
    _ ≤ 2 * Real.sqrt p / ((K + 1 : ℕ) : ℝ) +
          2 * (∫ u, ‖u‖ * Qᶜ.indicator 1 u ∂ν) +
          2 * (∫ u, Qᶜ.indicator 1 u ∂ν) * (∫ u, ‖u‖ ∂ν) := by
        linarith [hgrid_diff, htail_diff]

private lemma eventually_mem_halfOpenCube {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) :
    ∀ᶠ M : ℕ in atTop, u ∈ halfOpenCube p M := by
  refine eventually_atTop.mpr ⟨⌊‖u‖⌋₊, fun M hM r ↦ ?_⟩
  have h1 : |u r| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u r
  have h2 : ‖u‖ < (M + 1 : ℝ) :=
    (Nat.lt_floor_add_one ‖u‖).trans_le (by exact_mod_cast Nat.succ_le_succ hM)
  exact ⟨by linarith [neg_abs_le (u r)], by linarith [le_abs_self (u r)]⟩

private lemma tendsto_integral_compl_halfOpenCube_zero {p : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))} [IsProbabilityMeasure ν] :
    Tendsto
      (fun M : ℕ ↦ ∫ u, (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u ∂ν)
      atTop (𝓝 0) := by
  have hdct := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun M u ↦ (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u)
    (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    (fun M ↦ ((measurable_const (a := (1 : ℝ))).indicator
      (measurableSet_halfOpenCube p M).compl).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun M ↦ ae_of_all _ fun u ↦ by by_cases h : u ∈ (halfOpenCube p M)ᶜ <;> simp [h])
    (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_mem_halfOpenCube u] with M hM; simp [hM])
  simpa only [integral_zero] using hdct

private lemma tendsto_integral_norm_mul_compl_halfOpenCube_zero {p : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin p))}
    (h_int : Integrable (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) ν) :
    Tendsto
      (fun M : ℕ ↦
        ∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u ∂ν)
      atTop (𝓝 0) := by
  have hdct := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun M u ↦ ‖u‖ * (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u)
    (f := fun _ ↦ (0 : ℝ)) (fun u ↦ ‖u‖)
    (fun M ↦ (measurable_norm.mul ((measurable_const (a := (1 : ℝ))).indicator
      (measurableSet_halfOpenCube p M).compl)).aestronglyMeasurable)
    h_int.norm
    (fun M ↦ ae_of_all _ fun u ↦ by by_cases h : u ∈ (halfOpenCube p M)ᶜ <;> simp [h])
    (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_mem_halfOpenCube u] with M hM; simp [hM])
  simpa only [integral_zero] using hdct

private lemma ae_tendsto_vStat_norm_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hX_int : Integrable (X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖X i ω - X j ω‖)
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂((μ.map (X 0)).prod (μ.map (X 0))))) := by
  let PX : Measure (EuclideanSpace ℝ (Fin p)) := μ.map (X 0)
  have hPX_int : Integrable (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) PX :=
    (integrable_map_measure aestronglyMeasurable_id (hX_meas 0).aemeasurable).mpr hX_int
  -- Step 1: Collect countable one-sample SLLNs for norms, cube tails, and grid cells.
  have hslln_norm := ae_tendsto_empirical_integral_real hX_indep hX_ident
    (φ := fun u ↦ ‖u‖) measurable_norm hX_int.norm
  have hslln_tail1 : ∀ᵐ ω ∂μ, ∀ M : ℕ, Tendsto
      (fun n : ℕ ↦ ∫ u, (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin p))))
      atTop (𝓝 (∫ ω', (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ)
        (X 0 ω') ∂μ)) :=
    ae_all_iff.mpr fun M ↦ ae_tendsto_empirical_indicator_real (hX_meas 0) hX_indep hX_ident
      (measurableSet_halfOpenCube p M).compl
  have hslln_tail2 : ∀ᵐ ω ∂μ, ∀ M : ℕ, Tendsto
      (fun n : ℕ ↦ ∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin p))))
      atTop (𝓝 (∫ ω', ‖X 0 ω'‖ * (halfOpenCube p M)ᶜ.indicator
        (1 : EuclideanSpace ℝ (Fin p) → ℝ) (X 0 ω') ∂μ)) := by
    rw [ae_all_iff]; intro M
    have hm : Measurable (fun u : EuclideanSpace ℝ (Fin p) ↦
        ‖u‖ * (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u) :=
      measurable_norm.mul (measurable_const.indicator (measurableSet_halfOpenCube p M).compl)
    exact ae_tendsto_empirical_integral_real hX_indep hX_ident hm
      (hX_int.norm.mono' (hm.comp (hX_meas 0)).aestronglyMeasurable
        (ae_of_all _ fun ω' ↦ by by_cases h : X 0 ω' ∈ (halfOpenCube p M)ᶜ <;> simp [h]))
  have hslln_cell : ∀ᵐ ω ∂μ, ∀ (mk : ℕ × ℕ) (a : GridIdx p mk.1 mk.2), Tendsto
      (fun n : ℕ ↦ ∫ u, (gridCell p mk.1 mk.2 a).indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin p))))
      atTop (𝓝 (∫ ω', (gridCell p mk.1 mk.2 a).indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ)
        (X 0 ω') ∂μ)) :=
    ae_all_iff.mpr fun mk ↦ ae_all_iff.mpr fun a ↦
      ae_tendsto_empirical_indicator_real (hX_meas 0) hX_indep hX_ident
        (measurableSet_gridCell p mk.1 mk.2 a)
  -- Step 2: Fix a realization `ω` in the full-measure event and choose `M` and `K` for a given `ε`.
  filter_upwards [hslln_norm, hslln_tail1, hslln_tail2, hslln_cell] with
    ω hω_norm hω_t1 hω_t2 hω_cell
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_comb : Tendsto (fun M : ℕ ↦
      2 * (∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator 1 u ∂PX) +
      2 * (∫ u, (halfOpenCube p M)ᶜ.indicator 1 u ∂PX) * (∫ u, ‖u‖ ∂PX)) atTop (𝓝 0) := by
    simpa using ((tendsto_integral_norm_mul_compl_halfOpenCube_zero hPX_int).const_mul 2).add
      ((tendsto_integral_compl_halfOpenCube_zero.const_mul 2).mul_const _)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (htail_comb.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)))
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 * Real.sqrt p / ((K + 1 : ℕ) : ℝ) < ε / 6 := by
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.sqrt p / (ε / 6))
    refine ⟨K, (div_lt_iff₀ (by positivity)).mpr ?_⟩
    have h1 := (div_lt_iff₀ (by positivity : 0 < ε / 6)).mp hK
    linarith [show ((K : ℝ) * (ε / 6)) < ((K + 1 : ℕ) : ℝ) * (ε / 6) by push_cast; nlinarith]
  -- Step 3: Pass to the limit in the finite grid sum and empirical tail bound.
  let G_emp (n : ℕ) : ℝ :=
    ∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
      ‖gridRep p M K a - gridRep p M K b‖ *
        (∫ u, (gridCell p M K a).indicator 1 u
          ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin p)))) *
        (∫ v, (gridCell p M K b).indicator 1 v
          ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin p))))
  let G_pop : ℝ :=
    ∑ a : GridIdx p M K, ∑ b : GridIdx p M K,
      ‖gridRep p M K a - gridRep p M K b‖ *
        (∫ u, (gridCell p M K a).indicator 1 u ∂PX) *
        (∫ v, (gridCell p M K b).indicator 1 v ∂PX)
  have hcell_pop : ∀ a : GridIdx p M K,
      ∫ u, (gridCell p M K a).indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u ∂PX =
        ∫ ω', (gridCell p M K a).indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ)
          (X 0 ω') ∂μ := fun a ↦
    integral_map (hX_meas 0).aemeasurable
      (((measurable_const (a := (1 : ℝ))).indicator
        (measurableSet_gridCell p M K a)).aestronglyMeasurable)
  have hG_lim : Tendsto G_emp atTop (𝓝 G_pop) := by
    refine tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ ?_
    rw [hcell_pop a, hcell_pop b]
    exact (tendsto_const_nhds.mul (hω_cell (M, K) a)).mul (hω_cell (M, K) b)
  have ht_emp_lim : Tendsto (fun n : ℕ ↦
      2 * (∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator 1 u
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin p)))) +
      2 * (∫ u, (halfOpenCube p M)ᶜ.indicator 1 u
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin p)))) *
      (∫ u, ‖u‖ ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin p)))))
      atTop (𝓝 (2 * (∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator 1 u ∂PX) +
        2 * (∫ u, (halfOpenCube p M)ᶜ.indicator 1 u ∂PX) * (∫ u, ‖u‖ ∂PX))) := by
    have hm1 : ∫ u, (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u ∂PX =
        ∫ ω', (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) (X 0 ω') ∂μ :=
      integral_map (hX_meas 0).aemeasurable
        (((measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_halfOpenCube p M).compl).aestronglyMeasurable)
    have hm2 : ∫ u, ‖u‖ * (halfOpenCube p M)ᶜ.indicator (1 : EuclideanSpace ℝ (Fin p) → ℝ) u ∂PX =
        ∫ ω', ‖X 0 ω'‖ * (halfOpenCube p M)ᶜ.indicator
          (1 : EuclideanSpace ℝ (Fin p) → ℝ) (X 0 ω') ∂μ :=
      integral_map (hX_meas 0).aemeasurable
        (measurable_norm.mul ((measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_halfOpenCube p M).compl)).aestronglyMeasurable
    have hm3 : ∫ u, ‖u‖ ∂PX = ∫ ω', ‖X 0 ω'‖ ∂μ :=
      integral_map (hX_meas 0).aemeasurable measurable_norm.aestronglyMeasurable
    rw [hm1, hm2, hm3]
    exact ((hω_t2 M).const_mul 2).add (((hω_t1 M).const_mul 2).mul hω_norm)
  -- Step 4: Conclude via the three-term approximation bound.
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hG_lim) (ε / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht_emp_lim.eventually (gt_mem_nhds (hM M le_rfl)))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 := hN₁ n ((le_max_left _ _).trans hn)
  have hn2 := hN₂ n ((le_max_right _ _).trans hn)
  let νn : Measure (EuclideanSpace ℝ (Fin p)) :=
    (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure (EuclideanSpace ℝ (Fin p)))
  have hνn_int : Integrable (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) νn :=
    integrable_of_empiricalMeasure _ _ id stronglyMeasurable_id
  have hbd_emp := integral_norm_sub_approx_grid M K hνn_int
  have hbd_pop := integral_norm_sub_approx_grid M K hPX_int
  have hemp_eq : (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ *
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖X i ω - X j ω‖ =
      ∫ z, ‖z.1 - z.2‖ ∂(νn.prod νn) := by
    dsimp [νn]
    rw [empiricalMeasure_eq_ofFintype, integral_norm_sub_empiricalMeasureOfFintype_prod,
      Fintype.card_fin]
  rw [Real.dist_eq, hemp_eq]
  rw [Real.dist_eq] at hn1
  have htri : |(∫ z, ‖z.1 - z.2‖ ∂(νn.prod νn)) - ∫ z, ‖z.1 - z.2‖ ∂(PX.prod PX)| ≤
      |(∫ z, ‖z.1 - z.2‖ ∂(νn.prod νn)) - G_emp n| + |G_emp n - G_pop| +
        |G_pop - ∫ z, ‖z.1 - z.2‖ ∂(PX.prod PX)| := by
    calc
      |(∫ z, ‖z.1 - z.2‖ ∂(νn.prod νn)) - ∫ z, ‖z.1 - z.2‖ ∂(PX.prod PX)|
          = |((∫ z, ‖z.1 - z.2‖ ∂(νn.prod νn)) - G_emp n) + (G_emp n - G_pop) +
              (G_pop - ∫ z, ‖z.1 - z.2‖ ∂(PX.prod PX))| := by congr 1; ring
      _ ≤ |(∫ z, ‖z.1 - z.2‖ ∂(νn.prod νn)) - G_emp n| + |G_emp n - G_pop| +
            |G_pop - ∫ z, ‖z.1 - z.2‖ ∂(PX.prod PX)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  rw [abs_sub_comm G_pop] at htri
  linarith [hM M le_rfl, hK, hn1, hn2, hbd_emp, hbd_pop, htri]

private lemma ae_empirical_good_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)))
    (hXY_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hXY_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hX_int : Integrable (X 0) μ) (hY_int : Integrable (Y 0) μ) :
    ∀ᵐ ω ∂μ,
      (∀ t s, Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd
        (TauCeti.Probability.empiricalMeasure (fun i ↦ (X i ω, Y i ω)) n :
          Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) t s)
        atTop (𝓝 (jointCharFun Prod.fst Prod.snd (μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))) t s))) ∧
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖X i ω - X j ω‖)
        atTop (𝓝 (∫ z, ‖z.1 - z.2‖
          ∂(((μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))).map Prod.fst).prod
            ((μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))).map Prod.fst)))) ∧
      Tendsto (fun n : ℕ ↦
        (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖Y i ω - Y j ω‖)
        atTop (𝓝 (∫ z, ‖z.1 - z.2‖
          ∂(((μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))).map Prod.snd).prod
            ((μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))).map Prod.snd)))) := by
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_fst.comp (hXY_meas i)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ measurable_snd.comp (hXY_meas i)
  have hX_indep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ :=
    fun _ _ hij ↦ (hXY_indep hij).comp measurable_fst measurable_fst
  have hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) μ :=
    fun _ _ hij ↦ (hXY_indep hij).comp measurable_snd measurable_snd
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i ↦ (hXY_ident i).comp measurable_fst
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := fun i ↦ (hXY_ident i).comp measurable_snd
  have hPX_eq : (μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))).map Prod.fst = μ.map (X 0) :=
    Measure.map_map measurable_fst (hXY_meas 0)
  have hPY_eq : (μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))).map Prod.snd = μ.map (Y 0) :=
    Measure.map_map measurable_snd (hXY_meas 0)
  have hchar_pop : ∀ t s,
      jointCharFun Prod.fst Prod.snd (μ.map (fun ω' ↦ (X 0 ω', Y 0 ω'))) t s =
        jointCharFun (X 0) (Y 0) μ t s := fun t s ↦ by
    rw [jointCharFun_def, jointCharFun_def, integral_map (hXY_meas 0).aemeasurable (by fun_prop)]
  filter_upwards [ae_forall_tendsto_empirical_jointCharFun hXY_meas hXY_indep hXY_ident
      hX_int hY_int,
    ae_tendsto_vStat_norm_sub hX_meas hX_indep hX_ident hX_int,
    ae_tendsto_vStat_norm_sub hY_meas hY_indep hY_ident hY_int] with ω h1 h2 h3
  refine ⟨fun t s ↦ ?_, ?_, ?_⟩
  · rw [hchar_pop]; exact h1 t s
  · rwa [hPX_eq]
  · rwa [hPY_eq]

private lemma integrable_fst_snd_map_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℕ} {X₀ : Ω → EuclideanSpace ℝ (Fin p)} {Y₀ : Ω → EuclideanSpace ℝ (Fin q)}
    (hXY₀ : Measurable (fun ω ↦ (X₀ ω, Y₀ ω)))
    (hX_int : Integrable X₀ μ) (hY_int : Integrable Y₀ μ) :
    Integrable Prod.fst (μ.map (fun ω ↦ (X₀ ω, Y₀ ω))) ∧
      Integrable Prod.snd (μ.map (fun ω ↦ (X₀ ω, Y₀ ω))) :=
  ⟨(integrable_map_measure measurable_fst.aestronglyMeasurable hXY₀.aemeasurable).mpr hX_int,
   (integrable_map_measure measurable_snd.aestronglyMeasurable hXY₀.aemeasurable).mpr hY_int⟩

/-! ### Sample consistency and perturbation stability -/

private lemma tendsto_empiricalDistCovSq_subseq_of_empirical_of_l1 {p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    {P : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure P]
    (hPX : Integrable Prod.fst P) (hPY : Integrable Prod.snd P)
    {x : ℕ → EuclideanSpace ℝ (Fin p)} {y : ℕ → EuclideanSpace ℝ (Fin q)}
    (h_char : ∀ t s, Tendsto (fun n ↦ jointCharFun Prod.fst Prod.snd
      (TauCeti.Probability.empiricalMeasure (fun i ↦ (x i, y i)) n :
        Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) t s)
      atTop (𝓝 (jointCharFun Prod.fst Prod.snd P t s)))
    (h_distX : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖x i - x j‖)
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.fst).prod (P.map Prod.fst))))
    (h_distY : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖y i - y j‖)
      atTop (𝓝 (∫ z, ‖z.1 - z.2‖ ∂(P.map Prod.snd).prod (P.map Prod.snd))))
    {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {y_tilde : ∀ k, Fin (ns k + 1) → EuclideanSpace ℝ (Fin q)}
    (h_l1 : Tendsto (fun k : ℕ ↦
      ((ns k + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (ns k + 1), ‖y_tilde k i - y i‖) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ empiricalDistCovSq (fun i : Fin (ns k + 1) ↦ x i) (y_tilde k))
      atTop (𝓝 (distCovSq Prod.fst Prod.snd P)) := by
  let R_seq (k : ℕ) : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ×
      EuclideanSpace ℝ (Fin q)) :=
    (TauCeti.Probability.empiricalMeasureOfFintype
      (fun i : Fin (ns k + 1) ↦ (x i, y i, y_tilde k i)) : Measure _)
  have hRX : ∀ k, Integrable (fun r ↦ r.1) (R_seq k) := fun _ ↦
    integrable_of_empiricalMeasureOfFintype _ _ measurable_fst.stronglyMeasurable
  have hRY1 : ∀ k, Integrable (fun r ↦ r.2.1) (R_seq k) := fun _ ↦
    integrable_of_empiricalMeasureOfFintype _ _
      (measurable_fst.comp measurable_snd).stronglyMeasurable
  have hRY2 : ∀ k, Integrable (fun r ↦ r.2.2) (R_seq k) := fun _ ↦
    integrable_of_empiricalMeasureOfFintype _ _
      (measurable_snd.comp measurable_snd).stronglyMeasurable
  have hπ₁ : ∀ k, (R_seq k).map (fun r ↦ (r.1, r.2.1)) =
      (TauCeti.Probability.empiricalMeasure (fun i ↦ (x i, y i)) (ns k) : Measure _) := fun k ↦ by
    rw [empiricalMeasure_eq_ofFintype]
    exact map_empiricalMeasureOfFintype_toMeasure
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) _
  have hπ₂ : ∀ k, (R_seq k).map (fun r ↦ (r.1, r.2.2)) =
      (TauCeti.Probability.empiricalMeasureOfFintype
        (fun i : Fin (ns k + 1) ↦ (x i, y_tilde k i)) : Measure _) := fun _ ↦
    map_empiricalMeasureOfFintype_toMeasure
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) _
  have hfst : ∀ k, (((R_seq k).map (fun r ↦ (r.1, r.2.1))).map Prod.fst) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (ns k + 1) ↦ x i) :
        Measure _) := fun k ↦ by
    rw [hπ₁ k, empiricalMeasure_eq_ofFintype]
    exact map_empiricalMeasureOfFintype_toMeasure measurable_fst _
  have hsnd : ∀ k, (((R_seq k).map (fun r ↦ (r.1, r.2.1))).map Prod.snd) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (ns k + 1) ↦ y i) :
        Measure _) := fun k ↦ by
    rw [hπ₁ k, empiricalMeasure_eq_ofFintype]
    exact map_empiricalMeasureOfFintype_toMeasure measurable_snd _
  have hR_l1 : Tendsto (fun k ↦ ∫ r, ‖r.2.2 - r.2.1‖ ∂(R_seq k)) atTop (𝓝 0) := by
    refine h_l1.congr fun k ↦ ?_
    rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
      (Continuous.stronglyMeasurable (by fun_prop)), Fintype.card_fin, smul_eq_mul]
  have hmain := tendsto_distCovSq_of_coupled_l1 hp hq hRX hRY1 hRY2 hPX hPY
    (fun t s ↦ by simp_rw [hπ₁]; exact (h_char t s).comp hns)
    (by
      simp_rw [hfst, integral_norm_sub_empiricalMeasureOfFintype_prod, Fintype.card_fin]
      exact h_distX.comp hns)
    (by
      simp_rw [hsnd, integral_norm_sub_empiricalMeasureOfFintype_prod, Fintype.card_fin]
      exact h_distY.comp hns)
    hR_l1
  simpa only [hπ₂, ← empiricalDistCovSq_eq_distCovSq_empirical hp hq] using hmain

/-- **Almost-Sure Consistency of Perturbed Sample Distance Covariance**: if `(X i, Y i)` are
pairwise independent, identically distributed paired Euclidean random vectors (`p ≥ 1`, `q ≥ 1`)
with integrable first moments, and `Y_tilde n i` satisfies
`((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖Y_tilde n i ω - Y i ω‖ → 0` almost surely, then
`empiricalDistCovSq (fun i ↦ X i ω) (fun i ↦ Y_tilde n i ω) → distCovSq (X 0) (Y 0) μ` a.s. -/
theorem tendsto_empiricalDistCovSq_perturbed_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {Y_tilde : ∀ n, Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin q)}
    (hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)))
    (hXY_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hXY_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hX_int : Integrable (X 0) μ) (hY_int : Integrable (Y 0) μ)
    (h_err : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖Y_tilde n i ω - Y i ω‖) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ empiricalDistCovSq
      (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y_tilde n i ω))
      atTop (𝓝 (distCovSq (X 0) (Y 0) μ)) := by
  obtain ⟨hPX_int, hPY_int⟩ := integrable_fst_snd_map_pair (hXY_meas 0) hX_int hY_int
  filter_upwards [ae_empirical_good_event hXY_meas hXY_indep hXY_ident hX_int hY_int, h_err] with
    ω ⟨hchar, hdistX, hdistY⟩ hω_err
  rw [distCovSq_eq_map_prod (X := X 0) (Y := Y 0)
    (measurable_fst.comp (hXY_meas 0)).aemeasurable
    (measurable_snd.comp (hXY_meas 0)).aemeasurable]
  exact tendsto_empiricalDistCovSq_subseq_of_empirical_of_l1 hp hq hPX_int hPY_int
    hchar hdistX hdistY tendsto_id hω_err

/-- **Székely–Rizzo–Bakirov Strong Consistency of Sample Distance Covariance**: for pairwise
independent, identically distributed paired Euclidean random vectors `(X i, Y i)` (`p ≥ 1`,
`q ≥ 1`) on a probability space with integrable first moments `Integrable (X 0) μ` and
`Integrable (Y 0) μ`, the squared sample distance covariance converges almost surely to the
population squared distance covariance `distCovSq (X 0) (Y 0) μ`. -/
theorem tendsto_empiricalDistCovSq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    (hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)))
    (hXY_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hXY_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hX_int : Integrable (X 0) μ) (hY_int : Integrable (Y 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ empiricalDistCovSq
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y i ω))
      atTop (𝓝 (distCovSq (X 0) (Y 0) μ)) :=
  tendsto_empiricalDistCovSq_perturbed_ae hp hq hXY_meas hXY_indep hXY_ident hX_int hY_int
    (ae_of_all _ fun _ ↦ by simp)

/-- **Convergence in Measure of Perturbed Sample Distance Covariance**: if `(X i, Y i)` are
pairwise independent, identically distributed paired Euclidean random vectors (`p ≥ 1`, `q ≥ 1`)
with integrable first moments, and measurable perturbations `Y_tilde n i` satisfy
`((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖Y_tilde n i ω - Y i ω‖ → 0` in probability, then
`empiricalDistCovSq (fun i ↦ X i ω) (fun i ↦ Y_tilde n i ω)` converges in measure to
`distCovSq (X 0) (Y 0) μ`. -/
theorem tendstoInMeasure_empiricalDistCovSq_perturbed {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {Y_tilde : ∀ n, Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin q)}
    (hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)))
    (hXY_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hXY_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hX_int : Integrable (X 0) μ) (hY_int : Integrable (Y 0) μ)
    (hY_tilde_meas : ∀ n i, AEMeasurable (Y_tilde n i) μ)
    (h_err : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ ↦ μ.real
      {ω | η ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖Y_tilde n i ω - Y i ω‖})
      atTop (𝓝 0)) :
    TendstoInMeasure μ
      (fun n ω ↦ empiricalDistCovSq
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y_tilde n i ω))
      atTop (fun _ ↦ distCovSq (X 0) (Y 0) μ) := by
  let Δ (n : ℕ) (ω : Ω) : ℝ :=
    ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖Y_tilde n i ω - Y i ω‖
  have hΔ_nn : ∀ n ω, 0 ≤ Δ n ω := fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hΔ_inMeas : TendstoInMeasure μ Δ atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro η hη
    refine (h_err η hη).congr fun n ↦ ?_
    congr 1; ext ω
    change η ≤ Δ n ω ↔ η ≤ ‖Δ n ω - 0‖
    rw [sub_zero, Real.norm_of_nonneg (hΔ_nn n ω)]
  have hS_meas : ∀ n, AEStronglyMeasurable
      (fun ω ↦ empiricalDistCovSq
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y_tilde n i ω)) μ := fun n ↦
    (continuous_empiricalDistCovSq.measurable.comp_aemeasurable
      ((AEMeasurable.of_eval fun i : Fin (n + 1) ↦
          (measurable_fst.comp (hXY_meas i)).aemeasurable).prodMk
        (AEMeasurable.of_eval fun i : Fin (n + 1) ↦
          hY_tilde_meas n i))).aestronglyMeasurable
  rw [exists_seq_tendstoInMeasure_atTop_iff hS_meas]
  intro ns hns
  obtain ⟨ns', hns', hae_Δ⟩ := (hΔ_inMeas.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ns', hns', ?_⟩
  obtain ⟨hPX_int, hPY_int⟩ := integrable_fst_snd_map_pair (hXY_meas 0) hX_int hY_int
  filter_upwards [ae_empirical_good_event hXY_meas hXY_indep hXY_ident hX_int hY_int, hae_Δ] with
    ω ⟨hchar, hdistX, hdistY⟩ hω_Δ
  rw [distCovSq_eq_map_prod (X := X 0) (Y := Y 0)
    (measurable_fst.comp (hXY_meas 0)).aemeasurable
    (measurable_snd.comp (hXY_meas 0)).aemeasurable]
  exact tendsto_empiricalDistCovSq_subseq_of_empirical_of_l1 hp hq hPX_int hPY_int
    hchar hdistX hdistY (hns.comp hns').tendsto_atTop hω_Δ

/-- **Consistency in Probability of Perturbed Sample Distance Covariance**: under the hypotheses
of `ProbabilityTheory.tendstoInMeasure_empiricalDistCovSq_perturbed`, for every `ε > 0`,
`μ.real {ω | ε ≤ |empiricalDistCovSq (fun i ↦ X i ω) (fun i ↦ Y_tilde n i ω) - distCovSq ...|} → 0`.
-/
theorem tendsto_empiricalDistCovSq_perturbed_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin q)}
    {Y_tilde : ∀ n, Fin (n + 1) → Ω → EuclideanSpace ℝ (Fin q)}
    (hXY_meas : ∀ i, Measurable (fun ω ↦ (X i ω, Y i ω)))
    (hXY_indep : Pairwise fun i j ↦ IndepFun (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X j ω, Y j ω)) μ)
    (hXY_ident : ∀ i, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) μ μ)
    (hX_int : Integrable (X 0) μ) (hY_int : Integrable (Y 0) μ)
    (hY_tilde_meas : ∀ n i, AEMeasurable (Y_tilde n i) μ)
    (h_err : ∀ η : ℝ, 0 < η → Tendsto (fun n : ℕ ↦ μ.real
      {ω | η ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖Y_tilde n i ω - Y i ω‖})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ μ.real
      {ω | ε ≤ |empiricalDistCovSq
        (fun i : Fin (n + 1) ↦ X i ω) (fun i : Fin (n + 1) ↦ Y_tilde n i ω) -
        distCovSq (X 0) (Y 0) μ|})
      atTop (𝓝 0) := by
  have hinMeas := tendstoInMeasure_empiricalDistCovSq_perturbed hp hq hXY_meas hXY_indep hXY_ident
    hX_int hY_int hY_tilde_meas h_err
  simpa only [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp hinMeas) ε hε

end ProbabilityTheory
