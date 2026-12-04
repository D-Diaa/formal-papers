module

public import PaperLib.Probability.LargeDeviations.ProductSanov
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Kolmogorov–Smirnov and Total-Variation Divergence Projection Limits

Topological bridges between the weak topology on `ProbabilityMeasure` and the Kolmogorov–Smirnov
and total-variation metrics, together with relative-entropy (Kullback–Leibler and product Sanov
rate) projection limits and Gaussian/Dirac continuity witnesses:

1. **Kolmogorov–Smirnov weak-topology bridges**: weak-neighborhood domination by closed KS balls
   (`exists_kolmogorovSmirnovDist_ball_subset_weak`), unconditional weak closedness of KS sublevel
   balls and diagonal tubes (`isClosed_setOf_kolmogorovSmirnovDist_le`,
   `isClosed_setOf_kolmogorovSmirnovDist_le_prod`), and weak continuity when the target CDF is
   continuous (`continuous_kolmogorovSmirnovDist_of_continuous_cdf`).
2. **Relative-entropy projection limits**: abstract compact-sublevel minimax identity for good rate
   functions (`iSup_iInf_eq_iInf_iInter_of_isGoodRateFunction`), one- and two-sample KL projection
   limits over KS neighborhoods (`iSup_iInf_klDiv_kolmogorovSmirnovDist_le_eq`,
   `iSup_iInf_productSanovRate_kolmogorovSmirnovDist_le_eq`), and finite-alphabet total-variation
   continuity and KL projection limits (`continuous_tvDist_prod`, `exists_tvDist_ball_subset_weak`,
   `iSup_iInf_klDiv_tvDist_le_eq`, `iSup_iInf_productSanovRate_tvDist_le_eq`).
3. **Gaussian and Dirac KS continuity witnesses**: weak continuity at `gaussianReal 0 1` vs.
   weak discontinuity of `P' ↦ kolmogorovSmirnovDist P' (Measure.dirac 0)` at `Measure.dirac 0`.

## Main declarations

- **Kolmogorov–Smirnov weak-topology bridges**:
  `PaperLib.Probability.LargeDeviations.exists_kolmogorovSmirnovDist_ball_subset_weak`,
  `PaperLib.Probability.LargeDeviations.isClosed_setOf_kolmogorovSmirnovDist_le`,
  `PaperLib.Probability.LargeDeviations.continuous_kolmogorovSmirnovDist_of_continuous_cdf`,
  `PaperLib.Probability.LargeDeviations.isOpen_setOf_kolmogorovSmirnovDist_lt_of_continuous_cdf`,
  `PaperLib.Probability.LargeDeviations.isClosed_setOf_le_kolmogorovSmirnovDist_of_continuous_cdf`,
  `PaperLib.Probability.LargeDeviations.isClosed_setOf_kolmogorovSmirnovDist_le_prod`.
- **Relative-entropy projection limits**:
  `PaperLib.Probability.LargeDeviations.iSup_iInf_eq_iInf_iInter_of_isGoodRateFunction`,
  `PaperLib.Probability.LargeDeviations.iSup_iInf_klDiv_kolmogorovSmirnovDist_le_eq`,
  `PaperLib.Probability.LargeDeviations.iSup_iInf_productSanovRate_kolmogorovSmirnovDist_le_eq`.
- **Finite-alphabet total variation bridges**:
  `PaperLib.Probability.LargeDeviations.continuous_tvDist_prod`,
  `PaperLib.Probability.LargeDeviations.isClosed_setOf_tvDist_le`,
  `PaperLib.Probability.LargeDeviations.isClosed_setOf_tvDist_le_prod`,
  `PaperLib.Probability.LargeDeviations.exists_tvDist_ball_subset_weak`,
  `PaperLib.Probability.LargeDeviations.iSup_iInf_klDiv_tvDist_le_eq`,
  `PaperLib.Probability.LargeDeviations.iSup_iInf_productSanovRate_tvDist_le_eq`.
- **Gaussian and Dirac KS continuity witnesses**:
  `PaperLib.Probability.LargeDeviations.continuous_kolmogorovSmirnovDist_gaussianReal`,
  `PaperLib.Probability.LargeDeviations.isOpen_setOf_kolmogorovSmirnovDist_lt_gaussianReal`,
  `PaperLib.Probability.LargeDeviations.isClosed_setOf_le_kolmogorovSmirnovDist_gaussianReal`,
  `PaperLib.Probability.LargeDeviations.not_continuousAt_kolmogorovSmirnovDist_dirac`,
  `PaperLib.Probability.LargeDeviations.not_isOpen_setOf_kolmogorovSmirnovDist_lt_dirac`,
  `PaperLib.Probability.LargeDeviations.not_isClosed_setOf_le_kolmogorovSmirnovDist_dirac`.
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Set Function
open TauCeti.Probability
open scoped ENNReal NNReal BoundedContinuousFunction

namespace PaperLib.Probability.LargeDeviations

/-! ### 1. Kolmogorov–Smirnov Metric, Weak Topology, and KL Projection Limits -/

section KolmogorovSmirnovAndKL

private lemma exists_finset_abs_integral_sub_lt_subset {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (P : ProbabilityMeasure α)
    {U : Set (ProbabilityMeasure α)} (hU : IsOpen U) (hPU : P ∈ U) :
    ∃ I : Finset (α →ᵇ ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ P' : ProbabilityMeasure α,
      (∀ g ∈ I, |∫ y, g y ∂(P' : Measure α) - ∫ y, g y ∂(P : Measure α)| < δ) → P' ∈ U := by
  classical
  let Φ : ProbabilityMeasure α → (α →ᵇ ℝ≥0) → ℝ≥0 := fun τ ↦ τ.toWeakDualBCNN
  have hΦ : Topology.IsInducing Φ :=
    (Topology.IsInducing.mk (f := fun φ : WeakDual ℝ≥0 (α →ᵇ ℝ≥0) ↦
        (φ : (α →ᵇ ℝ≥0) → ℝ≥0)) rfl).comp <|
      (Topology.IsInducing.mk (f := FiniteMeasure.toWeakDualBCNN (Ω := α)) rfl).comp
        (ProbabilityMeasure.toFiniteMeasure_isEmbedding α).isInducing
  obtain ⟨W, hW, hWU⟩ := hΦ.isOpen_iff.1 hU
  obtain ⟨J, u, hu, hJu⟩ := isOpen_pi_iff.1 hW (Φ P) (by rwa [← Set.mem_preimage, hWU])
  choose δ₀ hδ₀_pos hδ₀_ball using fun g : J ↦
    Metric.isOpen_iff.1 (hu g.1 g.2).1 (Φ P g.1) (hu g.1 g.2).2
  let liftReal : (α →ᵇ ℝ≥0) → (α →ᵇ ℝ) := fun g ↦
    let hb := g.map_bounded'
    BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ (g y : ℝ), NNReal.continuous_coe.comp g.continuous⟩ (Classical.choose hb)
      fun y₁ y₂ ↦ by
        change |(g y₁ : ℝ) - (g y₂ : ℝ)| ≤ Classical.choose hb
        simpa [NNReal.dist_eq] using Classical.choose_spec hb y₁ y₂
  let δ : ℝ := if hJ : J.Nonempty then
    J.attach.inf' (Finset.attach_nonempty_iff.2 hJ) δ₀ else 1
  refine ⟨J.image liftReal, δ, (by dsimp only [δ]; split_ifs with hJ; exacts
    [(Finset.lt_inf'_iff (Finset.attach_nonempty_iff.2 hJ)).2 fun g _ ↦ hδ₀_pos g,
      zero_lt_one]),
    fun P' hP' ↦ hWU ▸ hJu fun g hgJ ↦ hδ₀_ball ⟨g, hgJ⟩ ?_⟩
  have hcoe : ∀ τ : ProbabilityMeasure α,
      ((Φ τ g : ℝ≥0) : ℝ) = ∫ y, (liftReal g) y ∂(τ : Measure α) := fun τ ↦ by
    change ((τ.toWeakDualBCNN g : ℝ≥0) : ℝ) = ∫ y, (g y : ℝ) ∂(τ : Measure α)
    rw [ProbabilityMeasure.toWeakDualBCNN_apply, ← ENNReal.coe_toReal,
      ENNReal.coe_toNNReal (g.lintegral_lt_top_of_nnreal (τ : Measure α)).ne,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)
        (NNReal.continuous_coe.measurable.comp g.continuous.measurable).aestronglyMeasurable]
    exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal.symm)
  have hδ_le : δ ≤ δ₀ ⟨g, hgJ⟩ := by
    have hJ : J.Nonempty := ⟨g, hgJ⟩; dsimp only [δ]; simp only [hJ, ↓reduceDIte]
    exact Finset.inf'_le δ₀ (Finset.mem_attach J ⟨g, hgJ⟩)
  rw [Metric.mem_ball, NNReal.dist_eq, hcoe P', hcoe P]
  exact (hP' (liftReal g) (Finset.mem_image_of_mem liftReal hgJ)).trans_le hδ_le

private lemma biUnion_range_Ioc_eq_Ioc {x : ℕ → ℝ} (hx : Monotone x) (m : ℕ) :
    (⋃ j ∈ Finset.range m, Set.Ioc (x j) (x (j + 1))) = Set.Ioc (x 0) (x m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one]; simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left,
      Set.union_comm (Set.Ioc (x m) (x (m + 1))), ih]
    exact Set.Ioc_union_Ioc_eq_Ioc (hx (Nat.zero_le m)) (hx (Nat.le_succ m))

private lemma exists_kolmogorovSmirnovDist_le_abs_integral_sub_lt (P : ProbabilityMeasure ℝ)
    (f : ℝ →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ∀ P' : ProbabilityMeasure ℝ,
      kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ) ≤ ε →
        |∫ y, f y ∂(P' : Measure ℝ) - ∫ y, f y ∂(P : Measure ℝ)| < δ := by
  set B : ℝ := ‖f‖ + 1; have hB : 0 < B := by positivity
  have hf_bound : ∀ y : ℝ, |f y| ≤ B := fun y ↦
    ((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm y)).trans (by dsimp only [B]; linarith)
  set r : ℝ := δ / 8; have hr : 0 < r := by positivity
  set η : ℝ := δ / (8 * B); have hη : 0 < η := by positivity
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atBot.1
    ((tendsto_order.1 (tendsto_cdf_atBot (P : Measure ℝ))).2 (η / 2) (by positivity))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.1
    ((tendsto_order.1 (tendsto_cdf_atTop (P : Measure ℝ))).1 (1 - η / 2) (by linarith only [hη]))
  set M : ℝ := max (max (-M₁) M₂) 1
  have hM_le : -M ≤ M := by linarith only [le_max_right (max (-M₁) M₂) 1]
  have hPSc : (P : Measure ℝ).real (Set.Ioc (-M) M)ᶜ < η := by
    rw [measureReal_compl measurableSet_Ioc, probReal_univ,
      Measure.measureReal_Ioc_eq_cdf_sub _ hM_le]
    linarith only [hM₁ (-M) (by linarith only [le_trans (le_max_left (-M₁) M₂) (le_max_left _ 1)]),
      hM₂ M (le_trans (le_max_right (-M₁) M₂) (le_max_left _ 1))]
  obtain ⟨γ, hγ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous f.continuous.continuousOn) r hr
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M / γ); set N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hstep_lt : 2 * M / (N : ℝ) < γ := (div_lt_iff₀ hN_pos).2
    (((div_lt_iff₀ hγ).1 (hn.trans (by push_cast [N]; linarith only))).trans_eq (mul_comm _ _))
  let x : ℕ → ℝ := fun j ↦ -M + (j : ℝ) * (2 * M / (N : ℝ))
  have hx_mono : Monotone x := fun _ _ hab ↦ by dsimp only [x]; gcongr
  have hS_eq : Set.Ioc (-M) M = ⋃ j ∈ Finset.range N, Set.Ioc (x j) (x (j + 1)) := by
    rw [biUnion_range_Ioc_eq_Ioc hx_mono N, show x 0 = -M by simp [x],
      show x N = M by dsimp only [x]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring]
  let g : ℝ → ℝ := fun y ↦
    ∑ j ∈ Finset.range N, (Set.Ioc (x j) (x (j + 1))).indicator (fun _ ↦ f (x (j + 1))) y
  have hg_int : ∀ μ : ProbabilityMeasure ℝ, Integrable g (μ : Measure ℝ) := fun _ ↦
    integrable_finsetSum _ fun _ _ ↦ (integrable_const _).indicator measurableSet_Ioc
  have hdiff_bound : ∀ μ : ProbabilityMeasure ℝ,
      |∫ y, f y ∂(μ : Measure ℝ) - ∫ y, g y ∂(μ : Measure ℝ)| ≤
        r + B * (μ : Measure ℝ).real (Set.Ioc (-M) M)ᶜ := fun μ ↦ by
    rw [← integral_sub (f.integrable _) (hg_int μ)]
    calc _ ≤ ∫ y, ‖f y - g y‖ ∂(μ : Measure ℝ) := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ f y - g y)
      _ ≤ ∫ y, ((Set.Ioc (-M) M).indicator (fun _ ↦ r) y +
            (Set.Ioc (-M) M)ᶜ.indicator (fun _ ↦ B) y) ∂(μ : Measure ℝ) := by
          refine integral_mono ((f.integrable _).sub (hg_int μ)).norm
            (((integrable_const _).indicator measurableSet_Ioc).add
              ((integrable_const _).indicator measurableSet_Ioc.compl)) fun y ↦ ?_
          rw [Real.norm_eq_abs]; by_cases hy : y ∈ Set.Ioc (-M) M
          · obtain ⟨j, hjN, hyj⟩ := by
              have hy' := hy; rw [hS_eq] at hy'
              simpa only [Set.mem_iUnion, Finset.mem_range, exists_prop] using hy'
            have hgy : g y = f (x (j + 1)) := by
              dsimp only [g]; rw [Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
                (fun h ↦ absurd (Finset.mem_range.2 hjN) h)]
              · simp [Set.indicator_of_mem hyj]
              · have hnot : y ∉ Set.Ioc (x k) (x (k + 1)) := fun hyk ↦ by
                  rcases lt_or_gt_of_ne hkj with hlt | hgt
                  · linarith only [hyj.1, hyk.2, hx_mono hlt]
                  · linarith only [hyj.2, hyk.1, hx_mono hgt]
                simp [Set.indicator_of_notMem hnot]
            have hxIcc : x (j + 1) ∈ Set.Icc (-M) M := by
              rw [show -M = x 0 by simp [x],
                show M = x N by dsimp only [x]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring]
              exact ⟨hx_mono (Nat.zero_le _), hx_mono hjN⟩
            have hdist : dist y (x (j + 1)) < γ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hyj.2)]
              have hdiff : x (j + 1) - x j = 2 * M / (N : ℝ) := by dsimp only [x]; push_cast; ring
              linarith only [hyj.1, hdiff, hstep_lt]
            have hlt : |f y - g y| < r := by
              simpa [Real.dist_eq, hgy] using
                huc y (Set.Ioc_subset_Icc_self hy) (x (j + 1)) hxIcc hdist
            simp [hy, hlt.le]
          · have hgy : g y = 0 := Finset.sum_eq_zero fun j hjN ↦ Set.indicator_of_notMem
              (fun hyj ↦ hy (by rw [hS_eq]; exact Set.mem_biUnion hjN hyj)) _
            simp [hy, hgy, hf_bound y]
      _ = r * (μ : Measure ℝ).real (Set.Ioc (-M) M) +
            B * (μ : Measure ℝ).real (Set.Ioc (-M) M)ᶜ := by
          rw [integral_add ((integrable_const _).indicator measurableSet_Ioc)
              ((integrable_const _).indicator measurableSet_Ioc.compl),
            integral_indicator_const _ measurableSet_Ioc,
            integral_indicator_const _ measurableSet_Ioc.compl, smul_eq_mul, smul_eq_mul,
            mul_comm _ r, mul_comm _ B]
      _ ≤ r + B * (μ : Measure ℝ).real (Set.Ioc (-M) M)ᶜ := by
          gcongr; exact mul_le_of_le_one_right hr.le
            ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  refine ⟨δ / (8 * B * (N : ℝ)), by positivity, fun P' hKS ↦ ?_⟩
  set ε : ℝ := δ / (8 * B * (N : ℝ))
  have hP'Sc : (P' : Measure ℝ).real (Set.Ioc (-M) M)ᶜ ≤
      (P : Measure ℝ).real (Set.Ioc (-M) M)ᶜ + 2 * ε := by
    rw [measureReal_compl measurableSet_Ioc, measureReal_compl measurableSet_Ioc, probReal_univ,
      probReal_univ]
    linarith only [(abs_le.1 ((abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
      (P' : Measure ℝ) (P : Measure ℝ) hM_le).trans (mul_le_mul_of_nonneg_left hKS zero_le_two))).1]
  have hg_eval : ∀ μ : ProbabilityMeasure ℝ, ∫ y, g y ∂(μ : Measure ℝ) =
      ∑ j ∈ Finset.range N, (μ : Measure ℝ).real (Set.Ioc (x j) (x (j + 1))) * f (x (j + 1)) :=
    fun μ ↦ by
      dsimp only [g]; rw [integral_finsetSum _ fun _ _ ↦ (integrable_const _).indicator
        measurableSet_Ioc]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hg_diff : |∫ y, g y ∂(P' : Measure ℝ) - ∫ y, g y ∂(P : Measure ℝ)| ≤
      2 * B * (N : ℝ) * ε := by
    rw [hg_eval P', hg_eval P, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ Finset.range N, |(P' : Measure ℝ).real (Set.Ioc (x j) (x (j + 1))) *
            f (x (j + 1)) - (P : Measure ℝ).real (Set.Ioc (x j) (x (j + 1))) * f (x (j + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, (2 * ε) * B := Finset.sum_le_sum fun j _ ↦ by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul ((abs_measureReal_Ioc_sub_le_two_mul_kolmogorovSmirnovDist
            (P' : Measure ℝ) (P : Measure ℝ) (hx_mono (Nat.le_succ j))).trans
            (mul_le_mul_of_nonneg_left hKS zero_le_two)) (hf_bound _) (abs_nonneg _) (by positivity)
      _ = 2 * B * (N : ℝ) * ε := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h1 := abs_sub_le (∫ y, f y ∂(P' : Measure ℝ)) (∫ y, g y ∂(P' : Measure ℝ))
    (∫ y, f y ∂(P : Measure ℝ))
  have h2 := abs_sub_le (∫ y, g y ∂(P' : Measure ℝ)) (∫ y, g y ∂(P : Measure ℝ))
    (∫ y, f y ∂(P : Measure ℝ))
  rw [abs_sub_comm (∫ y, g y ∂(P : Measure ℝ))] at h2
  have hBNε : 2 * B * (N : ℝ) * ε = δ / 4 := by dsimp only [ε]; field_simp; ring
  have hBε : 2 * B * ε ≤ δ / 4 := hBNε ▸ (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) hN1) (by positivity)).trans_eq (by ring)
  have hBη : B * (P : Measure ℝ).real (Set.Ioc (-M) M)ᶜ < δ / 8 :=
    (mul_lt_mul_of_pos_left hPSc hB).trans_eq (by dsimp only [η]; field_simp)
  have hB_P' : B * (P' : Measure ℝ).real (Set.Ioc (-M) M)ᶜ ≤
      B * (P : Measure ℝ).real (Set.Ioc (-M) M)ᶜ + 2 * B * ε :=
    (mul_le_mul_of_nonneg_left hP'Sc hB.le).trans_eq (by ring)
  linarith only [h1, h2, hdiff_bound P', hdiff_bound P, hg_diff, show r = δ / 8 from rfl,
    hBNε, hBε, hBη, hB_P']

/-- **Weak-topology domination by the Kolmogorov–Smirnov metric.** -/
theorem exists_kolmogorovSmirnovDist_ball_subset_weak (P : ProbabilityMeasure ℝ)
    {U : Set (ProbabilityMeasure ℝ)} (hU : IsOpen U) (hPU : P ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧
      {P' : ProbabilityMeasure ℝ | kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ) ≤ ε} ⊆
        U := by
  classical
  obtain ⟨I, δ, hδ, hI_sub⟩ := exists_finset_abs_integral_sub_lt_subset P hU hPU
  choose εg hεg_pos hεg using fun g : I ↦
    exists_kolmogorovSmirnovDist_le_abs_integral_sub_lt P g.1 hδ
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact ⟨1, zero_lt_one, fun P' _ ↦ hI_sub P' (fun _ h ↦ (Finset.notMem_empty _ h).elim)⟩
  · let J : Finset I := I.attach; have hJne : J.Nonempty := Finset.attach_nonempty_iff.2 hIne
    refine ⟨J.inf' hJne εg, (Finset.lt_inf'_iff hJne).2 fun g _ ↦ hεg_pos g, fun P' hKS ↦
      hI_sub P' fun g hg ↦ hεg ⟨g, hg⟩ P'
        (hKS.trans (Finset.inf'_le εg (Finset.mem_attach I ⟨g, hg⟩)))⟩

private lemma dense_continuousAt_cdf (μ : ProbabilityMeasure ℝ) :
    Dense {x : ℝ | ContinuousAt (cdf (μ : Measure ℝ)) x} := by
  simpa only [Set.compl_ofPred, not_not] using
    ((cdf (μ : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ

private lemma exists_seq_gt_tendsto_nhdsWithin_of_dense {D : Set ℝ} (hD : Dense D) (t : ℝ) :
    ∃ x : ℕ → ℝ, (∀ k, x k ∈ D) ∧ (∀ k, t < x k) ∧ Tendsto x atTop (𝓝[≥] t) := by
  choose x hxIoo hxD using fun k : ℕ ↦ hD.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.2 (lt_add_of_pos_right t (inv_pos.2 (Nat.cast_add_one_pos k))))
  have htop : Tendsto (fun k : ℕ ↦ t + ((k + 1 : ℝ))⁻¹) atTop (𝓝 t) := by
    simpa [one_div] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨x, hxD, fun k ↦ (hxIoo k).1, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k ↦ (hxIoo k).1.le) (fun k ↦ (hxIoo k).2.le))
    (Eventually.of_forall fun k ↦ (hxIoo k).1.le)⟩

/-- **Unconditional weak closedness of closed Kolmogorov–Smirnov balls.** -/
theorem isClosed_setOf_kolmogorovSmirnovDist_le (P : ProbabilityMeasure ℝ) (ε : ℝ) :
    IsClosed {P' : ProbabilityMeasure ℝ |
      kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ) ≤ ε} := by
  refine isSeqClosed_iff_isClosed.1 fun μs μ hmem hlim ↦ ?_
  rw [Set.mem_ofPred_eq, kolmogorovSmirnovDist_le_iff]; intro t
  obtain ⟨x, hxD, _, hx_lim⟩ := exists_seq_gt_tendsto_nhdsWithin_of_dense
    (dense_continuousAt_cdf μ) t
  have hx_bound : ∀ k : ℕ, |cdf (μ : Measure ℝ) (x k) - cdf (P : Measure ℝ) (x k)| ≤ ε :=
    fun k ↦ le_of_tendsto ((ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
        hlim (hxD k)).sub tendsto_const_nhds).abs
      (Eventually.of_forall fun n ↦ (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _).trans (hmem n))
  exact le_of_tendsto ((((cdf (μ : Measure ℝ)).right_continuous t).tendsto.comp hx_lim).sub
    (((cdf (P : Measure ℝ)).right_continuous t).tendsto.comp hx_lim)).abs
    (Eventually.of_forall hx_bound)

private lemma eventually_kolmogorovSmirnovDist_lower_of_continuous_cdf {P : ProbabilityMeasure ℝ}
    (hP : Continuous (cdf (P : Measure ℝ))) {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto μs atTop (𝓝 μ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) - δ <
      kolmogorovSmirnovDist (μs n : Measure ℝ) (P : Measure ℝ) := by
  by_cases hlt : kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) < δ
  · exact Eventually.of_forall fun n ↦
      lt_of_lt_of_le (by linarith only [hlt]) (kolmogorovSmirnovDist_nonneg _ _)
  · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
      (show kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) - δ / 2 <
        kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) by linarith only [hδ])
    obtain ⟨x, hxD, _, hx_lim⟩ := exists_seq_gt_tendsto_nhdsWithin_of_dense
      (dense_continuousAt_cdf μ) t
    have hPt : ContinuousAt (cdf (P : Measure ℝ)) t := hP.continuousAt
    have hdiff_lim := ((((cdf (μ : Measure ℝ)).right_continuous t).tendsto.comp hx_lim).sub
      (hPt.tendsto.comp (hx_lim.mono_right nhdsWithin_le_nhds))).abs
    obtain ⟨k, hk⟩ := (hdiff_lim.eventually (Ioi_mem_nhds (by linarith only [ht, hδ] :
      kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) - 3 * δ / 4 <
        |cdf (μ : Measure ℝ) t - cdf (P : Measure ℝ) t|))).exists
    have hcdf_lim := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim (hxD k)
    have hgap : kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) - δ <
        |cdf (μ : Measure ℝ) (x k) - cdf (P : Measure ℝ) (x k)| := by
      dsimp only [Function.comp_def] at hk; linarith only [hδ, hk]
    refine ((hcdf_lim.sub tendsto_const_nhds).abs.eventually (Ioi_mem_nhds hgap)).mono
      fun n hn ↦ hn.trans_le
        (abs_cdf_sub_le_kolmogorovSmirnovDist (μs n : Measure ℝ) (P : Measure ℝ) (x k))

private lemma eventually_kolmogorovSmirnovDist_upper_of_continuous_cdf {P : ProbabilityMeasure ℝ}
    (hP : Continuous (cdf (P : Measure ℝ))) {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hlim : Tendsto μs atTop (𝓝 μ)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, kolmogorovSmirnovDist (μs n : Measure ℝ) (P : Measure ℝ) <
      kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) + δ := by
  have hD := dense_continuousAt_cdf μ; set η : ℝ := δ / 4; have hη : 0 < η := by positivity
  obtain ⟨Ma, hMa⟩ := Filter.eventually_atBot.1
    (((tendsto_cdf_atBot (μ : Measure ℝ)).eventually (Iio_mem_nhds hη)).and
      ((tendsto_cdf_atBot (P : Measure ℝ)).eventually (Iio_mem_nhds hη)))
  obtain ⟨Mb, hMb⟩ := Filter.eventually_atTop.1
    (((tendsto_cdf_atTop (μ : Measure ℝ)).eventually (Ioi_mem_nhds (by linarith only [hη] :
      1 - η < 1))).and ((tendsto_cdf_atTop (P : Measure ℝ)).eventually
        (Ioi_mem_nhds (by linarith only [hη] : 1 - η < 1))))
  set a : ℝ := min Ma Mb - 1; set b : ℝ := max Ma Mb + 1
  have hab : a < b := by dsimp only [a, b]; linarith only [(min_le_max : min Ma Mb ≤ max Ma Mb)]
  obtain ⟨γ, hγ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (hP.continuousOn :
      ContinuousOn _ (Set.Icc (a - 1) (b + 1)))) η hη
  set γ' : ℝ := min γ 1; have hγ' : 0 < γ' := lt_min hγ zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (b - a) / γ'); set N : ℕ := m + 1
  set h : ℝ := (b - a) / (N : ℝ); have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (sub_pos.2 hab) hN_pos
  have h2h_lt : 2 * h < γ' := by
    dsimp only [h]; rw [show 2 * ((b - a) / (N : ℝ)) = 2 * (b - a) / (N : ℝ) by ring]
    exact (div_lt_iff₀ hN_pos).2
      (((div_lt_iff₀ hγ').1 (hm.trans (by push_cast [N]; linarith only))).trans_eq (mul_comm _ _))
  have hh1 : h < 1 := by linarith only [h2h_lt, (min_le_right γ 1 : γ' ≤ 1), hh_pos]
  choose grid hgridIoo hgridD using fun j : ℕ ↦ hD.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.2
      (by linarith only [hh_pos] : a + (j : ℝ) * h - h / 4 < a + (j : ℝ) * h + h / 4))
  have hgrid_step : ∀ j : ℕ, grid j < grid (j + 1) ∧ grid (j + 1) - grid j < γ := fun j ↦ by
    have h1 := hgridIoo j; have h2 := hgridIoo (j + 1)
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h2
    exact ⟨by linarith only [h1.2, h2.1, hh_pos],
      by linarith only [h1.1, h2.2, h2h_lt, (min_le_left γ 1 : γ' ≤ γ), hh_pos]⟩
  have hgrid_Icc : ∀ j ≤ N, grid j ∈ Set.Icc (a - 1) (b + 1) := fun j hj ↦ by
    have hjN := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj : (j : ℝ) ≤ N) hh_pos.le
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_pos.ne'
    have h1 := hgridIoo j; have h0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh_pos.le
    exact ⟨by linarith only [h1.1, h0, hh1], by linarith only [h1.2, hjN, hNh, hh1]⟩
  have hgrid0_lt : grid 0 ≤ Ma := by
    have h0 := hgridIoo 0; simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    linarith only [h0.2, hh1, min_le_left Ma Mb]
  have hgridN_gt : Mb ≤ grid N := by
    have hN := hgridIoo N; have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_pos.ne'
    linarith only [hN.1, hNh, hh1, le_max_right Ma Mb]
  have hev_grid : ∀ j ∈ Finset.range (N + 1), ∀ᶠ n : ℕ in atTop,
      |cdf (μs n : Measure ℝ) (grid j) - cdf (μ : Measure ℝ) (grid j)| < η := fun j _ ↦
    (tendsto_iff_dist_tendsto_zero.1 (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim
      (hgridD j))).eventually (Iio_mem_nhds hη)
  filter_upwards [(Finset.eventually_all (Finset.range (N + 1))).2 hev_grid] with n hn
  have hKS_le : kolmogorovSmirnovDist (μs n : Measure ℝ) (P : Measure ℝ) ≤
      kolmogorovSmirnovDist (μ : Measure ℝ) (P : Measure ℝ) + 2 * η := by
    rw [kolmogorovSmirnovDist_le_iff]; intro t
    have hKS_nn := kolmogorovSmirnovDist_nonneg (μ : Measure ℝ) (P : Measure ℝ)
    rcases le_or_gt t (grid 0) with ht0 | ht0
    · have h2 := abs_lt.1 (hn 0 (Finset.mem_range.2 (Nat.zero_lt_succ N)))
      have hμ0 := (hMa (grid 0) hgrid0_lt).1; have hP0 := (hMa (grid 0) hgrid0_lt).2
      have hmμ := monotone_cdf (μs n : Measure ℝ) ht0; have hmP := monotone_cdf (P : Measure ℝ) ht0
      have hc1 := cdf_nonneg (μs n : Measure ℝ) t; have hc2 := cdf_nonneg (P : Measure ℝ) t
      exact abs_le.2 ⟨by linarith only [hc1, hP0, hmP, hKS_nn, hη],
        by linarith only [hmμ, h2.2, hμ0, hc2, hKS_nn, hη]⟩
    · rcases le_or_gt (grid N) t with htN | htN
      · have h2 := abs_lt.1 (hn N (Finset.mem_range.2 (Nat.lt_succ_self N)))
        have hμN := (hMb (grid N) hgridN_gt).1; have hPN := (hMb (grid N) hgridN_gt).2
        have hmμ := monotone_cdf (μs n : Measure ℝ) htN
        have hmP := monotone_cdf (P : Measure ℝ) htN
        have hc1 := cdf_le_one (μs n : Measure ℝ) t; have hc2 := cdf_le_one (P : Measure ℝ) t
        exact abs_le.2 ⟨by linarith only [hmμ, h2.1, hμN, hc2, hKS_nn, hη],
          by linarith only [hc1, hPN, hmP, hKS_nn, hη]⟩
      · have hex_j : ∀ m ≤ N, grid 0 ≤ t → t ≤ grid m →
            ∃ j < m, grid j ≤ t ∧ t ≤ grid (j + 1) := fun m ↦ by
          induction m with
          | zero => intro _ _ hm_le; exact absurd ht0 (not_lt.2 hm_le)
          | succ k ih =>
            intro hm h0 hm_le; by_cases htk : grid k ≤ t
            · exact ⟨k, Nat.lt_succ_self k, htk, hm_le⟩
            · obtain ⟨j, hjk, hj⟩ := ih (Nat.le_of_succ_le hm) h0 (not_le.1 htk).le
              exact ⟨j, hjk.trans (Nat.lt_succ_self k), hj⟩
        obtain ⟨j, hjN, hjt, htj1⟩ := hex_j N le_rfl ht0.le htN.le
        have hdist : dist (grid (j + 1)) (grid j) < γ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 (hgrid_step j).1)]; exact (hgrid_step j).2
        have hP_osc_raw :
            |cdf (P : Measure ℝ) (grid (j + 1)) - cdf (P : Measure ℝ) (grid j)| < η := by
          simpa [Real.dist_eq] using
            huc (grid (j + 1)) (hgrid_Icc (j + 1) hjN) (grid j) (hgrid_Icc j hjN.le) hdist
        have hP_osc := abs_lt.1 hP_osc_raw
        have hμn_j := abs_lt.1 (hn j (Finset.mem_range.2 (hjN.trans (Nat.lt_succ_self N))))
        have hμn_j1 := abs_lt.1 (hn (j + 1) (Finset.mem_range.2 (Nat.succ_lt_succ hjN)))
        have hμ_j := abs_le.1 (abs_cdf_sub_le_kolmogorovSmirnovDist
          (μ : Measure ℝ) (P : Measure ℝ) (grid j))
        have hμ_j1 := abs_le.1 (abs_cdf_sub_le_kolmogorovSmirnovDist
          (μ : Measure ℝ) (P : Measure ℝ) (grid (j + 1)))
        have hm1 := monotone_cdf (μs n : Measure ℝ) hjt
        have hm2 := monotone_cdf (P : Measure ℝ) htj1
        have hm3 := monotone_cdf (μs n : Measure ℝ) htj1
        have hm4 := monotone_cdf (P : Measure ℝ) hjt
        exact abs_le.2 ⟨by linarith only [hm1, hm2, hμn_j.1, hP_osc.2, hμ_j.1],
          by linarith only [hm3, hm4, hμn_j1.2, hP_osc.2, hμ_j1.2]⟩
  exact hKS_le.trans_lt (by linarith only [hδ, show η = δ / 4 from rfl])

/-- **Weak continuity of the Kolmogorov–Smirnov distance at continuous distributions.** -/
theorem continuous_kolmogorovSmirnovDist_of_continuous_cdf {P : ProbabilityMeasure ℝ}
    (hP : Continuous (cdf (P : Measure ℝ))) :
    Continuous (fun P' : ProbabilityMeasure ℝ ↦
      kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ)) := by
  refine continuous_iff_seqContinuous.2 fun μs μ hlim ↦ Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_kolmogorovSmirnovDist_lower_of_continuous_cdf hP hlim hδ,
    eventually_kolmogorovSmirnovDist_upper_of_continuous_cdf hP hlim hδ] with n hn1 hn2
  dsimp only [Function.comp_def]; rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith only [hn2], by linarith only [hn1]⟩

/-- Strict Kolmogorov–Smirnov open balls around a continuous-CDF law are weakly open. -/
theorem isOpen_setOf_kolmogorovSmirnovDist_lt_of_continuous_cdf {P : ProbabilityMeasure ℝ}
    (hP : Continuous (cdf (P : Measure ℝ))) (ε : ℝ) : IsOpen {P' : ProbabilityMeasure ℝ |
      kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ) < ε} :=
  isOpen_Iio.preimage (continuous_kolmogorovSmirnovDist_of_continuous_cdf hP)

/-- Kolmogorov–Smirnov superlevel sets around a continuous-CDF law are weakly closed. -/
theorem isClosed_setOf_le_kolmogorovSmirnovDist_of_continuous_cdf {P : ProbabilityMeasure ℝ}
    (hP : Continuous (cdf (P : Measure ℝ))) (ε : ℝ) : IsClosed {P' : ProbabilityMeasure ℝ |
      ε ≤ kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ)} :=
  isClosed_Ici.preimage (continuous_kolmogorovSmirnovDist_of_continuous_cdf hP)

/-- Paired Kolmogorov–Smirnov diagonal tube `{(P', Q') | kolmogorovSmirnovDist P' Q' ≤ ε}` is
weakly closed in `ProbabilityMeasure ℝ × ProbabilityMeasure ℝ`. -/
theorem isClosed_setOf_kolmogorovSmirnovDist_le_prod (ε : ℝ) :
    IsClosed {p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ |
      kolmogorovSmirnovDist (p.1 : Measure ℝ) (p.2 : Measure ℝ) ≤ ε} := by
  refine isSeqClosed_iff_isClosed.1 fun seq p hmem hlim ↦ ?_
  rw [Set.mem_ofPred_eq, kolmogorovSmirnovDist_le_iff]; intro t
  let D₁ : Set ℝ := {x : ℝ | ContinuousAt (cdf (p.1 : Measure ℝ)) x}
  let D₂ : Set ℝ := {x : ℝ | ContinuousAt (cdf (p.2 : Measure ℝ)) x}
  have hD : Dense (D₁ ∩ D₂) := by
    rw [← compl_compl (D₁ ∩ D₂), show (D₁ ∩ D₂)ᶜ = D₁ᶜ ∪ D₂ᶜ by ext x; simp]
    exact (((cdf (p.1 : Measure ℝ)).mono.countable_not_continuousAt).union
      ((cdf (p.2 : Measure ℝ)).mono.countable_not_continuousAt)).dense_compl ℝ
  obtain ⟨x, hxD, _, hx_lim⟩ := exists_seq_gt_tendsto_nhdsWithin_of_dense hD t
  have hx_bound : ∀ k : ℕ, |cdf (p.1 : Measure ℝ) (x k) - cdf (p.2 : Measure ℝ) (x k)| ≤ ε :=
    fun k ↦ le_of_tendsto ((ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
        ((continuous_fst.tendsto p).comp hlim) (hxD k).1).sub
        (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt
        ((continuous_snd.tendsto p).comp hlim) (hxD k).2)).abs
      (Eventually.of_forall fun n ↦ (abs_cdf_sub_le_kolmogorovSmirnovDist _ _ _).trans (hmem n))
  exact le_of_tendsto ((((cdf (p.1 : Measure ℝ)).right_continuous t).tendsto.comp hx_lim).sub
    (((cdf (p.2 : Measure ℝ)).right_continuous t).tendsto.comp hx_lim)).abs
    (Eventually.of_forall hx_bound)

/-- **Abstract compact-sublevel minimax projection limit.** -/
theorem iSup_iInf_eq_iInf_iInter_of_isGoodRateFunction {X : Type*} [TopologicalSpace X]
    {I : X → ℝ≥0∞} (hI : IsGoodRateFunction I) {S : {ε : ℝ // 0 < ε} → Set X}
    (hS_mono : Monotone S) (hS_closed : ∀ ε, IsClosed (S ε)) :
    (⨆ ε : {ε : ℝ // 0 < ε}, ⨅ x ∈ S ε, I x) = ⨅ x ∈ ⋂ ε : {ε : ℝ // 0 < ε}, S ε, I x := by
  refine le_antisymm (iSup_le fun ε ↦ le_iInf fun x ↦ le_iInf fun hx ↦
    biInf_le I (Set.mem_iInter.1 hx ε)) (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  have hdisj : Disjoint {x : X | I x ≤ a} (⋂ ε : {ε : ℝ // 0 < ε}, S ε) :=
    Set.disjoint_left.2 fun _ hxK hxS ↦ not_le_of_gt ha ((biInf_le I hxS).trans hxK)
  obtain ⟨t, ht⟩ := (hI.isCompact_sublevel a (ha.trans_le le_top).ne).elim_finite_subfamily_closed
    S hS_closed hdisj
  let ε₀ : {ε : ℝ // 0 < ε} := if hte : t.Nonempty then
    ⟨t.inf' hte (fun e ↦ e.1), (Finset.lt_inf'_iff hte).2 fun e _ ↦ e.2⟩ else ⟨1, zero_lt_one⟩
  have hsub : S ε₀ ⊆ ⋂ e ∈ t, S e := fun x hx ↦ Set.mem_biInter fun e he ↦ hS_mono (by
    change ε₀.1 ≤ e.1; dsimp only [ε₀]; simp only [show t.Nonempty from ⟨e, he⟩, ↓reduceDIte]
    exact Finset.inf'_le (fun e : {ε : ℝ // 0 < ε} ↦ e.1) he) hx
  exact (le_iInf fun x ↦ le_iInf fun hx ↦ by
    by_contra hlt; exact Set.disjoint_left.1 (ht.mono_right hsub) (not_le.1 hlt).le hx).trans
    (le_iSup (fun ε : {ε : ℝ // 0 < ε} ↦ ⨅ x ∈ S ε, I x) ε₀)

/-- **One-sample relative-entropy projection limit for Kolmogorov–Smirnov balls.** -/
theorem iSup_iInf_klDiv_kolmogorovSmirnovDist_le_eq (P Q : ProbabilityMeasure ℝ) :
    (⨆ ε : {ε : ℝ // 0 < ε}, ⨅ P' ∈ {P' : ProbabilityMeasure ℝ |
        kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ) ≤ ε},
        klDiv (P' : Measure ℝ) (Q : Measure ℝ)) =
      klDiv (P : Measure ℝ) (Q : Measure ℝ) := by
  refine le_antisymm (iSup_le fun ε ↦ biInf_le (fun P' : ProbabilityMeasure ℝ ↦
      klDiv (P' : Measure ℝ) (Q : Measure ℝ)) (by simp [ε.2.le]))
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  have hlsc : LowerSemicontinuous (fun P' : ProbabilityMeasure ℝ ↦
      klDiv (P' : Measure ℝ) (Q : Measure ℝ)) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ProbabilityMeasure ℝ ↦ Q))
  obtain ⟨ε, hε, hsub⟩ :=
    exists_kolmogorovSmirnovDist_ball_subset_weak P (hlsc.isOpen_preimage a) ha
  exact (le_iInf fun P' ↦ le_iInf fun hP' ↦ (hsub hP').le).trans
    (le_iSup (fun ε : {ε : ℝ // 0 < ε} ↦ ⨅ P' ∈ {P' : ProbabilityMeasure ℝ |
      kolmogorovSmirnovDist (P' : Measure ℝ) (P : Measure ℝ) ≤ ε.1},
      klDiv (P' : Measure ℝ) (Q : Measure ℝ)) ⟨ε, hε⟩)

private lemma iInf_diag_productSanovRate_eq {E : Type*} [MeasurableSpace E]
    (P Q : ProbabilityMeasure E) :
    (⨅ p ∈ {p : ProbabilityMeasure E × ProbabilityMeasure E | p.1 = p.2},
      productSanovRate P Q p) = ⨅ R : ProbabilityMeasure E, sanovRate P R + sanovRate Q R :=
  le_antisymm (le_iInf fun R ↦ (biInf_le (productSanovRate P Q)
    (show (R, R).1 = (R, R).2 from rfl)).trans_eq (productSanovRate_apply P Q R R))
    (le_iInf fun p ↦ le_iInf fun hp ↦ (iInf_le _ p.1).trans_eq (by
      have hp' : p.1 = p.2 := Eq.mp Set.mem_ofPred_eq hp
      rw [productSanovRate_def]; exact congrArg (sanovRate P p.1 + ·) (congrArg (sanovRate Q) hp')))

/-- **Two-sample relative-entropy projection limit for Kolmogorov–Smirnov diagonal tubes.** -/
theorem iSup_iInf_productSanovRate_kolmogorovSmirnovDist_le_eq (P Q : ProbabilityMeasure ℝ) :
    (⨆ ε : {ε : ℝ // 0 < ε}, ⨅ p ∈ {p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ |
        kolmogorovSmirnovDist (p.1 : Measure ℝ) (p.2 : Measure ℝ) ≤ ε},
        productSanovRate P Q p) = ⨅ R : ProbabilityMeasure ℝ, sanovRate P R + sanovRate Q R := by
  let S : {ε : ℝ // 0 < ε} → Set (ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) := fun ε ↦
    {p | kolmogorovSmirnovDist (p.1 : Measure ℝ) (p.2 : Measure ℝ) ≤ ε.1}
  have hlim := iSup_iInf_eq_iInf_iInter_of_isGoodRateFunction (S := S)
    (isGoodRateFunction_productSanovRate_polish P Q)
    (fun _ _ hle p hp ↦ le_trans (Eq.mp Set.mem_ofPred_eq hp) (Subtype.coe_le_coe.2 hle))
    (fun ε ↦ isClosed_setOf_kolmogorovSmirnovDist_le_prod ε.1)
  have hinter : (⋂ ε : {ε : ℝ // 0 < ε}, S ε) =
      {p : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ | p.1 = p.2} := by
    ext ⟨P', Q'⟩; simp only [Set.mem_iInter, S, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective <|
        kolmogorovSmirnovDist_eq_zero_iff.1 <|
        le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using h ⟨δ, hδ⟩)
          (kolmogorovSmirnovDist_nonneg _ _),
      fun heq ε ↦ by subst heq; simp [ε.2.le]⟩
  rw [hinter] at hlim; exact hlim.trans (iInf_diag_productSanovRate_eq P Q)

section FiniteAlphabetTV

variable {α : Type*} [Finite α] [TopologicalSpace α] [DiscreteTopology α]
  [MeasurableSpace α] [BorelSpace α]

private lemma continuous_measureReal_singleton_finite (a : α) :
    Continuous (fun P' : ProbabilityMeasure α ↦ (P' : Measure α).real {a}) := by
  let f : α →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨Set.indicator {a} (1 : α → ℝ), continuous_of_discreteTopology⟩ 1 fun x y ↦ by
      rw [Real.dist_eq]; by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy]
  rw [show (fun P' : ProbabilityMeasure α ↦ (P' : Measure α).real {a}) =
      fun P' : ProbabilityMeasure α ↦ ∫ x, f x ∂(P' : Measure α) from funext fun P' ↦ by
    change (P' : Measure α).real {a} =
      ∫ x, ({a} : Set α).indicator (1 : α → ℝ) x ∂(P' : Measure α)
    rw [integral_indicator_one (measurableSet_singleton a)]]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction f

/-- Joint weak continuity of total variation distance `(P', Q') ↦ tvDist P' Q'`. -/
theorem continuous_tvDist_prod :
    Continuous (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      tvDist (p.1 : Measure α) (p.2 : Measure α)) := by
  cases nonempty_fintype α
  rw [show (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦
      tvDist (p.1 : Measure α) (p.2 : Measure α)) =
      fun p ↦ ∑ a : α, |(p.1 : Measure α).real {a} - (p.2 : Measure α).real {a}| from
    funext fun ⟨P', Q'⟩ ↦ by rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]]
  exact continuous_finsetSum Finset.univ fun a _ ↦
    (((continuous_measureReal_singleton_finite a).comp continuous_fst).sub
      ((continuous_measureReal_singleton_finite a).comp continuous_snd)).abs

/-- Closed total-variation balls on a finite discrete Borel space are weakly closed. -/
theorem isClosed_setOf_tvDist_le (P : ProbabilityMeasure α) (ε : ℝ) :
    IsClosed {P' : ProbabilityMeasure α | tvDist (P' : Measure α) (P : Measure α) ≤ ε} :=
  isClosed_Iic.preimage (continuous_tvDist_prod.comp (continuous_id.prodMk continuous_const))

/-- Closed total-variation diagonal tubes on a finite discrete Borel space are weakly closed. -/
theorem isClosed_setOf_tvDist_le_prod (ε : ℝ) :
    IsClosed {p : ProbabilityMeasure α × ProbabilityMeasure α |
      tvDist (p.1 : Measure α) (p.2 : Measure α) ≤ ε} :=
  isClosed_Iic.preimage continuous_tvDist_prod

/-- On a finite discrete Borel space, every weak open neighborhood of `P` contains a closed
total-variation ball around `P`. -/
theorem exists_tvDist_ball_subset_weak (P : ProbabilityMeasure α)
    {U : Set (ProbabilityMeasure α)} (hU : IsOpen U) (hPU : P ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧
      {P' : ProbabilityMeasure α | tvDist (P' : Measure α) (P : Measure α) ≤ ε} ⊆ U := by
  classical
  cases nonempty_fintype α
  obtain ⟨I, δ, hδ, hI_sub⟩ := exists_finset_abs_integral_sub_lt_subset P hU hPU
  have hTV_bound : ∀ (f : α →ᵇ ℝ) (P' : ProbabilityMeasure α),
      |∫ y, f y ∂(P' : Measure α) - ∫ y, f y ∂(P : Measure α)| ≤
        tvDist (P' : Measure α) (P : Measure α) * (‖f‖ + 1) := fun f P' ↦ by
    have hint : ∀ τ : ProbabilityMeasure α, ∫ y, f y ∂(τ : Measure α) =
        ∑ a : α, (τ : Measure α).real {a} * f a := fun τ ↦ by
      simpa [smul_eq_mul] using
        integral_fintype (μ := (τ : Measure α)) (f := f) Integrable.of_finite
    rw [hint P', hint P, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ a : α, |(P' : Measure α).real {a} * f a - (P : Measure α).real {a} * f a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : α, |(P' : Measure α).real {a} - (P : Measure α).real {a}| * (‖f‖ + 1) :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [← sub_mul, abs_mul]; exact mul_le_mul_of_nonneg_left
              (((Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm a)).trans (by linarith only))
              (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, tvDist_eq_tsum_abs_singleton, tsum_fintype]
  let εf : I → ℝ := fun g ↦ δ / (2 * (‖g.1‖ + 1))
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · exact ⟨1, zero_lt_one, fun P' _ ↦ hI_sub P' (fun _ h ↦ (Finset.notMem_empty _ h).elim)⟩
  · let J : Finset I := I.attach; have hJne : J.Nonempty := Finset.attach_nonempty_iff.2 hIne
    refine ⟨J.inf' hJne εf, (Finset.lt_inf'_iff hJne).2 fun g _ ↦ div_pos hδ (by positivity),
      fun P' hTV ↦ hI_sub P' fun g hg ↦ ?_⟩
    have h1 := (hTV_bound g P').trans (mul_le_mul_of_nonneg_right
      (hTV.trans (Finset.inf'_le εf (Finset.mem_attach I ⟨g, hg⟩)))
      (by positivity : 0 ≤ ‖g‖ + 1))
    have h2 : εf ⟨g, hg⟩ * (‖g‖ + 1) = δ / 2 := by dsimp only [εf]; field_simp
    linarith only [h1, h2, hδ]

/-- **One-sample finite-alphabet relative-entropy projection limit for total variation balls.** -/
theorem iSup_iInf_klDiv_tvDist_le_eq (P Q : ProbabilityMeasure α) :
    (⨆ ε : {ε : ℝ // 0 < ε},
      ⨅ P' ∈ {P' : ProbabilityMeasure α | tvDist (P' : Measure α) (P : Measure α) ≤ ε},
        klDiv (P' : Measure α) (Q : Measure α)) =
      klDiv (P : Measure α) (Q : Measure α) := by
  refine le_antisymm (iSup_le fun ε ↦ biInf_le
    (fun P' : ProbabilityMeasure α ↦ klDiv (P' : Measure α) (Q : Measure α))
    (by simp [ε.2.le])) (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  have hlsc : LowerSemicontinuous (fun P' : ProbabilityMeasure α ↦
      klDiv (P' : Measure α) (Q : Measure α)) :=
    TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ProbabilityMeasure α ↦ Q))
  obtain ⟨ε, hε, hsub⟩ := exists_tvDist_ball_subset_weak P (hlsc.isOpen_preimage a) ha
  exact (le_iInf fun P' ↦ le_iInf fun hP' ↦ (hsub hP').le).trans
    (le_iSup (fun ε : {ε : ℝ // 0 < ε} ↦ ⨅ P' ∈ {P' : ProbabilityMeasure α |
      tvDist (P' : Measure α) (P : Measure α) ≤ ε.1},
      klDiv (P' : Measure α) (Q : Measure α)) ⟨ε, hε⟩)

/-- **Two-sample finite-alphabet relative-entropy projection limit for total variation tubes.** -/
theorem iSup_iInf_productSanovRate_tvDist_le_eq (P Q : ProbabilityMeasure α) :
    (⨆ ε : {ε : ℝ // 0 < ε}, ⨅ p ∈ {p : ProbabilityMeasure α × ProbabilityMeasure α |
        tvDist (p.1 : Measure α) (p.2 : Measure α) ≤ ε},
        productSanovRate P Q p) = ⨅ R : ProbabilityMeasure α, sanovRate P R + sanovRate Q R := by
  cases nonempty_fintype α
  have hgood : IsGoodRateFunction (productSanovRate P Q) := by
    rw [show productSanovRate P Q = fun ν ↦ sanovRate P ν.1 + sanovRate Q ν.2 from
      funext (productSanovRate_def P Q)]
    exact isGoodRateFunction_add (isGoodRateFunction_sanovRate P) (isGoodRateFunction_sanovRate Q)
  let S : {ε : ℝ // 0 < ε} → Set (ProbabilityMeasure α × ProbabilityMeasure α) := fun ε ↦
    {p | tvDist (p.1 : Measure α) (p.2 : Measure α) ≤ ε.1}
  have hlim := iSup_iInf_eq_iInf_iInter_of_isGoodRateFunction (S := S) hgood
    (fun _ _ hle p hp ↦ le_trans (Eq.mp Set.mem_ofPred_eq hp) (Subtype.coe_le_coe.2 hle))
    (fun ε ↦ isClosed_setOf_tvDist_le_prod ε.1)
  have hinter : (⋂ ε : {ε : ℝ // 0 < ε}, S ε) =
      {p : ProbabilityMeasure α × ProbabilityMeasure α | p.1 = p.2} := by
    ext ⟨P', Q'⟩; simp only [Set.mem_iInter, S, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ProbabilityMeasure.toMeasure_injective <| tvDist_eq_zero_iff.1 <|
      le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ by simpa using h ⟨δ, hδ⟩)
        tvDist_nonneg, fun heq ε ↦ by subst heq; simp [ε.2.le]⟩
  rw [hinter] at hlim; exact hlim.trans (iInf_diag_productSanovRate_eq P Q)

end FiniteAlphabetTV

end KolmogorovSmirnovAndKL

/-! ### 2. Gaussian and Dirac Kolmogorov–Smirnov Continuity Witnesses -/

section Witnesses

/-- Positive witness for KS weak continuity at `gaussianReal 0 1`. -/
theorem continuous_kolmogorovSmirnovDist_gaussianReal :
    Continuous (fun P' : ProbabilityMeasure ℝ ↦
      kolmogorovSmirnovDist (P' : Measure ℝ) (gaussianReal 0 1)) := by
  have : NullSingletonClass ((gaussianReal (0 : ℝ) 1).toProbabilityMeasure : Measure ℝ) := by
    simpa using nullSingletonClass_gaussianReal (μ := (0 : ℝ)) one_ne_zero
  exact continuous_kolmogorovSmirnovDist_of_continuous_cdf
    (P := (gaussianReal (0 : ℝ) 1).toProbabilityMeasure) (Measure.continuous_cdf_of_noAtoms _)

/-- Positive witness: strict Kolmogorov–Smirnov balls around `gaussianReal 0 1` are weakly open. -/
theorem isOpen_setOf_kolmogorovSmirnovDist_lt_gaussianReal (ε : ℝ) : IsOpen
    {P' : ProbabilityMeasure ℝ | kolmogorovSmirnovDist (P' : Measure ℝ) (gaussianReal 0 1) < ε} :=
  isOpen_Iio.preimage continuous_kolmogorovSmirnovDist_gaussianReal

/-- Positive witness: Kolmogorov–Smirnov superlevel sets around `gaussianReal 0 1` are weakly
closed. -/
theorem isClosed_setOf_le_kolmogorovSmirnovDist_gaussianReal (ε : ℝ) : IsClosed
    {P' : ProbabilityMeasure ℝ | ε ≤ kolmogorovSmirnovDist (P' : Measure ℝ) (gaussianReal 0 1)} :=
  isClosed_Ici.preimage continuous_kolmogorovSmirnovDist_gaussianReal

private lemma tendsto_dirac_inv_add_one_zero :
    Tendsto (fun n : ℕ ↦ (Measure.dirac ((n + 1 : ℝ)⁻¹)).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac (0 : ℝ)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp_rw [show ∀ a : ℝ, ∫ x, f x ∂((Measure.dirac a).toProbabilityMeasure : Measure ℝ) = f a
    from fun a ↦ by simp [integral_dirac]]
  exact (f.continuous.tendsto 0).comp
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma kolmogorovSmirnovDist_dirac_inv_add_one_zero (n : ℕ) :
    kolmogorovSmirnovDist (Measure.dirac ((n + 1 : ℝ)⁻¹)) (Measure.dirac (0 : ℝ)) = 1 := by
  refine le_antisymm (kolmogorovSmirnovDist_le_one _ _) ?_
  have h0 : cdf (Measure.dirac ((n + 1 : ℝ)⁻¹)) 0 = 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
    simp [not_le.2 (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)]
  have h1 : cdf (Measure.dirac (0 : ℝ)) 0 = 1 := by
    rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]; simp
  simpa [h0, h1] using abs_cdf_sub_le_kolmogorovSmirnovDist
    (Measure.dirac ((n + 1 : ℝ)⁻¹)) (Measure.dirac (0 : ℝ)) 0

/-- Negative witness: `P' ↦ kolmogorovSmirnovDist P' (Measure.dirac 0)` is NOT weakly continuous
at `Measure.dirac 0`. -/
theorem not_continuousAt_kolmogorovSmirnovDist_dirac :
    ¬ ContinuousAt (fun P' : ProbabilityMeasure ℝ ↦
        kolmogorovSmirnovDist (P' : Measure ℝ) (Measure.dirac (0 : ℝ)))
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure := fun hcont ↦
  one_ne_zero <| tendsto_nhds_unique (by
    simpa [Function.comp_def, kolmogorovSmirnovDist_dirac_inv_add_one_zero] using
      hcont.tendsto.comp tendsto_dirac_inv_add_one_zero)
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

/-- Negative witness: strict KS balls around `Measure.dirac 0` (`ε ∈ (0, 1]`) are not weakly
open. -/
theorem not_isOpen_setOf_kolmogorovSmirnovDist_lt_dirac {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ IsOpen {P' : ProbabilityMeasure ℝ |
      kolmogorovSmirnovDist (P' : Measure ℝ) (Measure.dirac (0 : ℝ)) < ε} := fun hopen ↦ by
  obtain ⟨n, hn⟩ := (tendsto_dirac_inv_add_one_zero.eventually (hopen.mem_nhds
    (show (Measure.dirac (0 : ℝ)).toProbabilityMeasure ∈ _ by simpa using hε0))).exists
  simp only [Measure.coe_toProbabilityMeasure, kolmogorovSmirnovDist_dirac_inv_add_one_zero] at hn
  exact not_lt_of_ge hε1 hn

/-- Negative witness: KS superlevel sets around `Measure.dirac 0` (`ε ∈ (0, 1]`) are not weakly
closed. -/
theorem not_isClosed_setOf_le_kolmogorovSmirnovDist_dirac {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ IsClosed {P' : ProbabilityMeasure ℝ |
      ε ≤ kolmogorovSmirnovDist (P' : Measure ℝ) (Measure.dirac (0 : ℝ))} := fun hclosed ↦ by
  have hlim_mem := hclosed.isSeqClosed (fun n : ℕ ↦
    (by simpa [kolmogorovSmirnovDist_dirac_inv_add_one_zero] using hε1 :
      (Measure.dirac ((n + 1 : ℝ)⁻¹)).toProbabilityMeasure ∈ _)) tendsto_dirac_inv_add_one_zero
  simp only [Set.mem_ofPred_eq, Measure.coe_toProbabilityMeasure, kolmogorovSmirnovDist_self]
    at hlim_mem
  exact not_le_of_gt hε0 hlim_mem

end Witnesses

end PaperLib.Probability.LargeDeviations
