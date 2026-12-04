module

public import PaperLib.MeasureTheory.OptimalTransport.LipschitzDuality
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Order.Disjointed
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Bobkov–Götze Duality Between Sub-Gaussian Concentration and $T_1$ Transport-Entropy Inequalities

This module formalizes Theorem 3.1 of S. G. Bobkov and F. Götze, *Exponential integrability and
transportation cost related to logarithmic Sobolev inequalities*, J. Funct. Anal. 163 (1999),
1–28, on arbitrary second-countable Borel metric spaces (not necessarily complete).

We first introduce the optimal extended-real metric Lipschitz seminorm
$\mathrm{Lip}_d(f) = \sup_{u \neq v} |f(u) - f(v)| / d(u, v)$ in $[0, \infty]$ (with $0 / 0 = 0$
and $c / 0 = \infty$ for $c > 0$) and prove its exact equivalence with `LipschitzWith` on
pseudometric spaces. Next, we prove isometric pushforward invariance of the
$1$-Wasserstein distance under any Borel-measurable isometry into a second-countable Borel
pseudometric space via a countable ball-partition blockwise product coupling approximation, without
assuming measurability or closedness of the image. Combining this invariance along the canonical
embedding into the uniform completion with Polish infimal-convolution duality yields
single-potential Kantorovich–Rubinstein duality over bounded $1$-Lipschitz functions on arbitrary
second-countable Borel pseudometric spaces without moment assumptions. Finally, we combine
bounded-Lipschitz Kantorovich–Rubinstein duality with Donsker–Varadhan variational duality,
Lipschitz truncation, exponential tilting, dominated convergence, and Fatou's lemma to establish
the Bobkov–Götze equivalence between Lipschitz sub-Gaussian moment-generating bounds and the
$T_1(\varrho)$ transportation-cost inequality $W_1(\nu, \mu)^2 \le 2 \varrho H(\nu \mid \mu)$,
together with bounded-diameter Hoeffding–Pinsker consequences and sharpness witnesses.

## Main declarations

- `MeasureTheory.metricLipSeminorm`, `MeasureTheory.metricLipSeminorm_def`,
  `MeasureTheory.metricLipSeminorm_eq_iSup`,
  `MeasureTheory.metricLipSeminorm_eq_iSup_ofReal_div_dist`,
  `MeasureTheory.metricLipSeminorm_const`, `MeasureTheory.metricLipSeminorm_neg`,
  `MeasureTheory.metricLipSeminorm_add_const`, `MeasureTheory.metricLipSeminorm_sub_const`,
  `MeasureTheory.metricLipSeminorm_const_mul`,
  `MeasureTheory.metricLipSeminorm_le_of_lipschitzWith`,
  `MeasureTheory.metricLipSeminorm_le_coe_iff_lipschitzWith`,
  `MeasureTheory.lipschitzWith_toNNReal_of_metricLipSeminorm_lt_top`,
  `MeasureTheory.abs_sub_le_toReal_metricLipSeminorm_mul_dist`:
  optimal metric Lipschitz seminorm on pseudometric spaces and its algebraic and `LipschitzWith`
  interface.
- `MeasureTheory.hasFiniteMoment_one_iff_exists_lintegral_edist_lt_top`,
  `MeasureTheory.hasFiniteMoment_one_iff_exists_integrable_dist`:
  first-moment characterizations via `lintegral` of `edist` and Bochner integrability of `dist`.
- `MeasureTheory.wassersteinEDist_one_map_isometry_eq`,
  `MeasureTheory.wassersteinEDist_one_map_completion_eq`,
  `MeasureTheory.wassersteinEDist_one_eq_iSup_boundedLipschitz_of_polish`,
  `MeasureTheory.wassersteinEDist_one_eq_iSup_boundedLipschitz`:
  isometric invariance of $W_1$ and single-potential Kantorovich–Rubinstein duality over bounded
  $1$-Lipschitz functions on second-countable Borel pseudometric spaces.
- `MeasureTheory.bobkov_gotze_equiv`, `MeasureTheory.bobkov_gotze_sqrt_equiv`,
  `MeasureTheory.bobkov_gotze_exists_equiv`:
  Bobkov–Götze Theorem 3.1 in fixed-constant `ℝ≥0∞`, finite-entropy square-root, and existential
  forms on second-countable Borel metric spaces.
- `MeasureTheory.wassersteinEDist_one_sq_le_of_ae_dist_le`,
  `MeasureTheory.dirac_satisfies_bobkov_gotze`,
  `MeasureTheory.exists_bernoulli_bobkov_gotze_sharp_witness`:
  bounded-diameter $T_1$ corollary (via Hoeffding's lemma), Dirac witness, and sharp two-point
  Bernoulli positive/negative witness on `ℝ`.
-/

public section

noncomputable section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Optimal metric Lipschitz seminorm and first-moment characterizations -/

section MetricLipSeminorm

/-- The optimal extended-real metric Lipschitz seminorm
`⨆ (u : E) (v : E) (_ : u ≠ v), edist (f u) (f v) / edist u v` of a real-valued function `f` on a
pseudometric space `E` (where `0 / 0 = 0` and `c / 0 = ⊤` for `0 < c` in `ℝ≥0∞`). -/
def metricLipSeminorm {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) : ℝ≥0∞ :=
  ⨆ (u : E) (v : E) (_ : u ≠ v), edist (f u) (f v) / edist u v

/-- Definitional unfolding of `metricLipSeminorm`. -/
theorem metricLipSeminorm_def {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) :
    metricLipSeminorm f =
      ⨆ (u : E) (v : E) (_ : u ≠ v), edist (f u) (f v) / edist u v := by
  unfold metricLipSeminorm
  rfl

/-- Because `edist (f u) (f u) / edist u u = 0 / 0 = 0`, `metricLipSeminorm f` coincides with the
unrestricted supremum `⨆ (u : E) (v : E), edist (f u) (f v) / edist u v`. -/
theorem metricLipSeminorm_eq_iSup {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) :
    metricLipSeminorm f = ⨆ (u : E) (v : E), edist (f u) (f v) / edist u v := by
  rw [metricLipSeminorm_def]
  refine le_antisymm
    (iSup_mono fun u ↦ iSup_mono fun v ↦ iSup_le fun _ ↦ le_rfl)
    (iSup_mono fun u ↦ iSup_le fun v ↦ ?_)
  by_cases huv : u = v
  · subst huv; simp
  · exact le_iSup₂_of_le v huv le_rfl

/-- On a metric space `E`, `metricLipSeminorm f` equals the supremum of real difference quotients
`ENNReal.ofReal (|f u - f v| / dist u v)` over distinct points `u ≠ v`. -/
theorem metricLipSeminorm_eq_iSup_ofReal_div_dist {E : Type*} [MetricSpace E] (f : E → ℝ) :
    metricLipSeminorm f =
      ⨆ (u : E) (v : E) (_ : u ≠ v), ENNReal.ofReal (|f u - f v| / dist u v) := by
  rw [metricLipSeminorm_def]
  refine iSup_congr fun u ↦ iSup_congr fun v ↦ iSup_congr fun huv ↦ ?_
  have hpos : 0 < dist u v := dist_pos.mpr huv
  rw [edist_dist, Real.dist_eq, edist_dist, ENNReal.ofReal_div_of_pos hpos]

@[simp]
theorem metricLipSeminorm_const {E : Type*} [PseudoMetricSpace E] (c : ℝ) :
    metricLipSeminorm (fun _ : E ↦ c) = 0 := by
  simp [metricLipSeminorm_def]

@[simp]
theorem metricLipSeminorm_neg {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) :
    metricLipSeminorm (fun x ↦ -f x) = metricLipSeminorm f := by
  simp only [metricLipSeminorm_def, edist_dist (f _), edist_dist (-f _), Real.dist_eq,
    neg_sub_neg, abs_sub_comm]

@[simp]
theorem metricLipSeminorm_add_const {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (c : ℝ) :
    metricLipSeminorm (fun x ↦ f x + c) = metricLipSeminorm f := by
  simp only [metricLipSeminorm_def, edist_dist (f _ + c), edist_dist (f _), Real.dist_eq,
    add_sub_add_right_eq_sub]

@[simp]
theorem metricLipSeminorm_sub_const {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (c : ℝ) :
    metricLipSeminorm (fun x ↦ f x - c) = metricLipSeminorm f := by
  simp only [metricLipSeminorm_def, edist_dist (f _ - c), edist_dist (f _), Real.dist_eq,
    sub_sub_sub_cancel_right]

/-- Scaling `f` by `c : ℝ` scales `metricLipSeminorm f` by `ENNReal.ofReal |c|`. -/
theorem metricLipSeminorm_const_mul {E : Type*} [PseudoMetricSpace E] (c : ℝ) (f : E → ℝ) :
    metricLipSeminorm (fun x ↦ c * f x) = ENNReal.ofReal |c| * metricLipSeminorm f := by
  rw [metricLipSeminorm_def, metricLipSeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun u ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun v ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [edist_dist (c * f u), Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
    ← Real.dist_eq, ← edist_dist, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- Any `K`-Lipschitz function on a pseudometric space has `metricLipSeminorm f ≤ K`. -/
theorem metricLipSeminorm_le_of_lipschitzWith {E : Type*} [PseudoMetricSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    metricLipSeminorm f ≤ (K : ℝ≥0∞) := by
  rw [metricLipSeminorm_def]
  refine iSup_le fun u ↦ iSup_le fun v ↦ iSup_le fun _ ↦ ?_
  have hle : edist (f u) (f v) ≤ (K : ℝ≥0∞) * edist u v := hf u v
  by_cases hd0 : edist u v = 0
  · have hf0 : edist (f u) (f v) = 0 := nonpos_iff_eq_zero.mp (hle.trans_eq (by simp [hd0]))
    simp [hf0]
  · calc edist (f u) (f v) / edist u v
        ≤ ((K : ℝ≥0∞) * edist u v) * (edist u v)⁻¹ := by rw [div_eq_mul_inv]; gcongr
      _ = (K : ℝ≥0∞) := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hd0 (edist_ne_top u v), mul_one]

/-- On a pseudometric space, `metricLipSeminorm f ≤ K` holds if and only if `LipschitzWith K f`. -/
theorem metricLipSeminorm_le_coe_iff_lipschitzWith {E : Type*} [PseudoMetricSpace E]
    {K : ℝ≥0} {f : E → ℝ} :
    metricLipSeminorm f ≤ (K : ℝ≥0∞) ↔ LipschitzWith K f := by
  refine ⟨fun h u v ↦ ?_, metricLipSeminorm_le_of_lipschitzWith⟩
  rw [metricLipSeminorm_eq_iSup] at h
  have hq : edist (f u) (f v) / edist u v ≤ (K : ℝ≥0∞) :=
    iSup_le_iff.mp (iSup_le_iff.mp h u) v
  by_cases hd0 : edist u v = 0
  · by_cases hf0 : edist (f u) (f v) = 0
    · simp [hf0]
    · rw [hd0, div_eq_mul_inv, ENNReal.inv_zero, ENNReal.mul_top hf0] at hq
      exact absurd hq (not_le_of_gt ENNReal.coe_lt_top)
  · calc edist (f u) (f v)
        = (edist (f u) (f v) / edist u v) * edist u v := by
          rw [div_eq_mul_inv, mul_assoc, ENNReal.inv_mul_cancel hd0 (edist_ne_top u v), mul_one]
      _ ≤ (K : ℝ≥0∞) * edist u v := by gcongr

/-- If `metricLipSeminorm f < ⊤` on a pseudometric space, then `f` is Lipschitz with optimal `ℝ≥0`
constant `(metricLipSeminorm f).toNNReal`. -/
theorem lipschitzWith_toNNReal_of_metricLipSeminorm_lt_top {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} (hf : metricLipSeminorm f < ⊤) :
    LipschitzWith (metricLipSeminorm f).toNNReal f :=
  metricLipSeminorm_le_coe_iff_lipschitzWith.mp (ENNReal.coe_toNNReal hf.ne).ge

/-- Pointwise Lipschitz bound in terms of `(metricLipSeminorm f).toReal` when
`metricLipSeminorm f < ⊤`. -/
theorem abs_sub_le_toReal_metricLipSeminorm_mul_dist {E : Type*} [PseudoMetricSpace E]
    {f : E → ℝ} (hf : metricLipSeminorm f < ⊤) (u v : E) :
    |f u - f v| ≤ (metricLipSeminorm f).toReal * dist u v := by
  have hlip := (lipschitzWith_toNNReal_of_metricLipSeminorm_lt_top hf).dist_le_mul u v
  rwa [Real.dist_eq, ENNReal.coe_toNNReal_eq_toReal (metricLipSeminorm f)] at hlip

/-- On an opens-measurable pseudometric space, a measure `μ` has finite first moment if and only if
`∫⁻ x, edist x x₀ ∂μ < ⊤` for some basepoint `x₀`. -/
theorem hasFiniteMoment_one_iff_exists_lintegral_edist_lt_top {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} :
    TauCeti.HasFiniteMoment 1 μ ↔ ∃ x₀ : E, ∫⁻ x, edist x x₀ ∂μ < ⊤ := by
  rw [TauCeti.hasFiniteMoment_def]
  refine exists_congr fun x₀ ↦ ?_
  rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm measurable_edist_right.aestronglyMeasurable]
  have heq : ∫⁻ y, ‖edist x₀ y‖ₑ ∂μ = ∫⁻ x, edist x x₀ ∂μ :=
    lintegral_congr fun x ↦ by simp only [eNorm_eq_self, edist_comm x₀]
  rw [heq]

/-- On an opens-measurable pseudometric space, a measure `μ` has finite first moment if and only if
`x ↦ dist x x₀` is `μ`-integrable for some basepoint `x₀`. -/
theorem hasFiniteMoment_one_iff_exists_integrable_dist {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} :
    TauCeti.HasFiniteMoment 1 μ ↔ ∃ x₀ : E, Integrable (fun x ↦ dist x x₀) μ := by
  rw [hasFiniteMoment_one_iff_exists_lintegral_edist_lt_top]
  refine exists_congr fun x₀ ↦ ?_
  have hm : AEStronglyMeasurable (fun x : E ↦ dist x x₀) μ :=
    (continuous_id.dist continuous_const).aestronglyMeasurable
  rw [Integrable, and_iff_right hm, hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ dist_nonneg)]
  simp only [edist_dist]

end MetricLipSeminorm

/-! ### 2. Isometric pushforward invariance of $W_1$ and bounded-Lipschitz duality -/

section IsometricInvarianceAndDuality

/-- **Isometric pushforward invariance of $W_1$.**
For any isometry `ι : E → F` from an opens-measurable pseudometric space `E` into a
second-countable Borel pseudometric space `F`, pushing probability measures `ν, μ` on `E` forward
along `ι` preserves `TauCeti.wassersteinEDist 1` without assuming measurability of `Set.range ι`. -/
theorem wassersteinEDist_one_map_isometry_eq
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [PseudoMetricSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {ι : E → F} (hι : Isometry ι) (ν μ : Measure E)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 (ν.map ι) (μ.map ι) = TauCeti.wassersteinEDist 1 ν μ := by
  have hneE : Nonempty E := nonempty_of_isProbabilityMeasure ν
  have hneF : Nonempty F := ⟨ι hneE.some⟩
  have hι_meas : Measurable ι := hι.continuous.measurable
  have hdE : Measurable fun z : E × E ↦ edist z.1 z.2 := by
    have heq : (fun z : E × E ↦ edist z.1 z.2) =
        (fun q : F × F ↦ edist q.1 q.2) ∘ Prod.map ι ι :=
      funext fun z ↦ (hι.edist_eq z.1 z.2).symm
    rw [heq]
    exact measurable_edist.comp (hι_meas.prodMap hι_meas)
  refine le_antisymm ?_ ?_
  · simpa using TauCeti.wassersteinEDist_map_le_mul measurable_edist hι_meas hι.lipschitzWith ν μ
      (p := 1)
  · refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set δ : ℝ := (ε : ℝ) / 2
    have hδ : 0 < δ := half_pos (NNReal.coe_pos.mpr hε)
    have hδ2 : 0 < δ / 2 := half_pos hδ
    obtain ⟨z, hz_dense⟩ := TopologicalSpace.exists_dense_seq F
    let B : ℕ → Set F := fun n ↦ Metric.ball (z n) (δ / 2)
    let A : ℕ → Set F := disjointed B
    have hA_meas : ∀ n, MeasurableSet (A n) :=
      MeasurableSet.disjointed fun _ ↦ Metric.isOpen_ball.measurableSet
    have hA_disj : Pairwise (Disjoint on A) := disjoint_disjointed B
    have hB_univ : (⋃ n, B n) = Set.univ := by
      refine eq_univ_iff_forall.mpr fun y ↦ mem_iUnion.mpr ?_
      obtain ⟨w, ⟨n, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (hz_dense y) (δ / 2) hδ2
      exact ⟨n, by simpa [B, dist_comm] using hdist⟩
    have hA_univ : (⋃ n, A n) = Set.univ := iUnion_disjointed.trans hB_univ
    have hA_sub : ∀ n, A n ⊆ B n := disjointed_subset B
    let C : ℕ → Set E := fun n ↦ ι ⁻¹' A n
    have hC_meas : ∀ n, MeasurableSet (C n) := fun n ↦ (hA_meas n).preimage hι_meas
    have hC_disj : Pairwise (Disjoint on C) := fun m n hmn ↦ (hA_disj hmn).preimage ι
    have hC_univ : (⋃ n, C n) = Set.univ := by
      simp only [C, ← preimage_iUnion, hA_univ, preimage_univ]
    have hνC : ∀ m, (ν.map ι) (A m) = ν (C m) := fun m ↦ Measure.map_apply hι_meas (hA_meas m)
    have hμC : ∀ n, (μ.map ι) (A n) = μ (C n) := fun n ↦ Measure.map_apply hι_meas (hA_meas n)
    have hrow : ∀ m, (∑' n, π (A m ×ˢ A n)) = ν (C m) := fun m ↦ by
      have hdisj_n : Pairwise (Disjoint on fun n : ℕ ↦ A m ×ˢ A n) := fun i j hij ↦
        Disjoint.set_prod_right (hA_disj hij) (A m) (A m)
      have hunion_n : (⋃ n, A m ×ˢ A n) = Prod.fst ⁻¹' A m := by
        rw [← prod_iUnion, hA_univ, prod_univ]
      rw [← measure_iUnion hdisj_n (fun n ↦ (hA_meas m).prod (hA_meas n)), hunion_n,
        ← Measure.map_apply measurable_fst (hA_meas m), ← Measure.fst, hπ.fst_eq, hνC]
    have hcol : ∀ n, (∑' m, π (A m ×ˢ A n)) = μ (C n) := fun n ↦ by
      have hdisj_m : Pairwise (Disjoint on fun m : ℕ ↦ A m ×ˢ A n) := fun i j hij ↦
        Disjoint.set_prod_left (hA_disj hij) (A n) (A n)
      have hunion_m : (⋃ m, A m ×ˢ A n) = Prod.snd ⁻¹' A n := by
        rw [← iUnion_prod_const, hA_univ, univ_prod]
      rw [← measure_iUnion hdisj_m (fun m ↦ (hA_meas m).prod (hA_meas n)), hunion_m,
        ← Measure.map_apply measurable_snd (hA_meas n), ← Measure.snd, hπ.snd_eq, hμC]
    let block : ℕ × ℕ → Measure (E × E) := fun p ↦
      (π (A p.1 ×ˢ A p.2) * (ν (C p.1))⁻¹ * (μ (C p.2))⁻¹) •
        ((ν.restrict (C p.1)).prod (μ.restrict (C p.2)))
    let π' : Measure (E × E) := Measure.sum block
    have hw_le_ν : ∀ m n, π (A m ×ˢ A n) ≤ ν (C m) := fun m n ↦
      hrow m ▸ le_tsum (f := fun k ↦ π (A m ×ˢ A k)) n
    have hw_le_μ : ∀ m n, π (A m ×ˢ A n) ≤ μ (C n) := fun m n ↦
      hcol n ▸ le_tsum (f := fun k ↦ π (A k ×ˢ A n)) m
    have hπ'_coup : TauCeti.IsCoupling π' ν μ := by
      constructor
      · refine Measure.ext fun S hS ↦ ?_
        rw [Measure.fst, Measure.map_apply measurable_fst hS,
          Measure.sum_apply _ (hS.preimage measurable_fst), tsum_prod']
        have hterm : ∀ m n, block (m, n) (Prod.fst ⁻¹' S) =
            π (A m ×ˢ A n) * ((ν (C m))⁻¹ * ν (S ∩ C m)) := fun m n ↦ by
          have hpre : Prod.fst ⁻¹' S = S ×ˢ (Set.univ : Set E) := by ext; simp
          simp only [block, smul_apply, smul_eq_mul, hpre, Measure.prod_prod,
            Measure.restrict_apply hS, Measure.restrict_apply_univ]
          by_cases hμ0 : μ (C n) = 0
          · have hw0 : π (A m ×ˢ A n) = 0 := le_antisymm ((hw_le_μ m n).trans_eq hμ0) zero_le
            simp [hw0]
          · have hμtop : μ (C n) ≠ ⊤ := measure_ne_top μ (C n)
            calc (π (A m ×ˢ A n) * (ν (C m))⁻¹ * (μ (C n))⁻¹) * (ν (S ∩ C m) * μ (C n))
                = π (A m ×ˢ A n) * ((ν (C m))⁻¹ * ν (S ∩ C m)) * ((μ (C n))⁻¹ * μ (C n)) := by
                  ring
              _ = π (A m ×ˢ A n) * ((ν (C m))⁻¹ * ν (S ∩ C m)) := by
                  rw [ENNReal.inv_mul_cancel hμ0 hμtop, mul_one]
        simp_rw [hterm, ENNReal.tsum_mul_right, hrow]
        have hterm2 : ∀ m, ν (C m) * ((ν (C m))⁻¹ * ν (S ∩ C m)) = ν (S ∩ C m) := fun m ↦ by
          by_cases hν0 : ν (C m) = 0
          · have hSC0 : ν (S ∩ C m) = 0 :=
              le_antisymm ((measure_mono inter_subset_right).trans_eq hν0) zero_le
            simp [hν0, hSC0]
          · rw [← mul_assoc, ENNReal.mul_inv_cancel hν0 (measure_ne_top ν (C m)), one_mul]
        simp_rw [hterm2]
        have hdisj_S : Pairwise (Disjoint on fun m : ℕ ↦ S ∩ C m) := fun i j hij ↦
          (hC_disj hij).mono inter_subset_right inter_subset_right
        rw [← measure_iUnion hdisj_S (fun m ↦ hS.inter (hC_meas m)), ← inter_iUnion,
          hC_univ, inter_univ]
      · refine Measure.ext fun S hS ↦ ?_
        rw [Measure.snd, Measure.map_apply measurable_snd hS,
          Measure.sum_apply _ (hS.preimage measurable_snd), tsum_prod', tsum_comm]
        have hterm : ∀ n m, block (m, n) (Prod.snd ⁻¹' S) =
            π (A m ×ˢ A n) * ((μ (C n))⁻¹ * μ (S ∩ C n)) := fun n m ↦ by
          have hpre : Prod.snd ⁻¹' S = (Set.univ : Set E) ×ˢ S := by ext; simp
          simp only [block, smul_apply, smul_eq_mul, hpre, Measure.prod_prod,
            Measure.restrict_apply hS, Measure.restrict_apply_univ]
          by_cases hν0 : ν (C m) = 0
          · have hw0 : π (A m ×ˢ A n) = 0 := le_antisymm ((hw_le_ν m n).trans_eq hν0) zero_le
            simp [hw0]
          · have hνtop : ν (C m) ≠ ⊤ := measure_ne_top ν (C m)
            calc (π (A m ×ˢ A n) * (ν (C m))⁻¹ * (μ (C n))⁻¹) * (ν (C m) * μ (S ∩ C n))
                = π (A m ×ˢ A n) * ((μ (C n))⁻¹ * μ (S ∩ C n)) * ((ν (C m))⁻¹ * ν (C m)) := by
                  ring
              _ = π (A m ×ˢ A n) * ((μ (C n))⁻¹ * μ (S ∩ C n)) := by
                  rw [ENNReal.inv_mul_cancel hν0 hνtop, mul_one]
        simp_rw [hterm, ENNReal.tsum_mul_right, hcol]
        have hterm2 : ∀ n, μ (C n) * ((μ (C n))⁻¹ * μ (S ∩ C n)) = μ (S ∩ C n) := fun n ↦ by
          by_cases hμ0 : μ (C n) = 0
          · have hSC0 : μ (S ∩ C n) = 0 :=
              le_antisymm ((measure_mono inter_subset_right).trans_eq hμ0) zero_le
            simp [hμ0, hSC0]
          · rw [← mul_assoc, ENNReal.mul_inv_cancel hμ0 (measure_ne_top μ (C n)), one_mul]
        simp_rw [hterm2]
        have hdisj_S : Pairwise (Disjoint on fun n : ℕ ↦ S ∩ C n) := fun i j hij ↦
          (hC_disj hij).mono inter_subset_right inter_subset_right
        rw [← measure_iUnion hdisj_S (fun n ↦ hS.inter (hC_meas n)), ← inter_iUnion,
          hC_univ, inter_univ]
    have hblock_univ : ∀ p : ℕ × ℕ, block p Set.univ ≤ π (A p.1 ×ˢ A p.2) := fun ⟨m, n⟩ ↦ by
      simp only [block, smul_apply, smul_eq_mul, ← univ_prod_univ, Measure.prod_prod,
        Measure.restrict_apply_univ]
      by_cases hν0 : ν (C m) = 0
      · simp [hν0]
      · by_cases hμ0 : μ (C n) = 0
        · simp [hμ0]
        · have h1 : (ν (C m))⁻¹ * ν (C m) = 1 :=
            ENNReal.inv_mul_cancel hν0 (measure_ne_top ν _)
          have h2 : (μ (C n))⁻¹ * μ (C n) = 1 :=
            ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ _)
          calc (π (A m ×ˢ A n) * (ν (C m))⁻¹ * (μ (C n))⁻¹) * (ν (C m) * μ (C n))
              = π (A m ×ˢ A n) * ((ν (C m))⁻¹ * ν (C m)) * ((μ (C n))⁻¹ * μ (C n)) := by ring
            _ ≤ π (A m ×ˢ A n) := by rw [h1, h2, mul_one, mul_one]
    have hblock_compl : ∀ p : ℕ × ℕ, block p (C p.1 ×ˢ C p.2)ᶜ = 0 := fun ⟨m, n⟩ ↦ by
      have hsub : (C m ×ˢ C n)ᶜ ⊆ (C m)ᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ (C n)ᶜ := by
        rintro ⟨x, y⟩ hxy
        rw [mem_compl_iff, mem_prod, not_and_or] at hxy
        rcases hxy with hx | hy
        · exact Or.inl ⟨hx, trivial⟩
        · exact Or.inr ⟨trivial, hy⟩
      refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
      simp only [block, smul_apply, smul_eq_mul, Measure.prod_prod,
        Measure.restrict_apply (hC_meas m).compl, Measure.restrict_apply (hC_meas n).compl,
        compl_inter_self, measure_empty, zero_mul, mul_zero, add_zero, le_rfl]
    have hblock_lint : ∀ p : ℕ × ℕ,
        ∫⁻ r, edist r.1 r.2 ∂(block p) ≤
          (∫⁻ q in A p.1 ×ˢ A p.2, edist q.1 q.2 ∂π) +
            ENNReal.ofReal (2 * δ) * π (A p.1 ×ˢ A p.2) := fun ⟨m, n⟩ ↦ by
      have hae_mem : ∀ᵐ r ∂(block (m, n)), r ∈ C m ×ˢ C n :=
        compl_compl (C m ×ˢ C n) ▸ measure_eq_zero_iff_ae_notMem.mp (hblock_compl (m, n))
      have hae_le : ∀ᵐ r ∂(block (m, n)),
          edist r.1 r.2 ≤ edist (z m) (z n) + ENNReal.ofReal δ := by
        filter_upwards [hae_mem] with r ⟨hx, hy⟩
        have hux : dist (ι r.1) (z m) < δ / 2 := Metric.mem_ball.mp (hA_sub m hx)
        have hvy : dist (z n) (ι r.2) < δ / 2 := by
          simpa only [dist_comm] using Metric.mem_ball.mp (hA_sub n hy)
        calc edist r.1 r.2
            = edist (ι r.1) (ι r.2) := (hι.edist_eq r.1 r.2).symm
          _ ≤ edist (ι r.1) (z m) + edist (z m) (z n) + edist (z n) (ι r.2) :=
              edist_triangle4 (ι r.1) (z m) (z n) (ι r.2)
          _ ≤ ENNReal.ofReal (δ / 2) + edist (z m) (z n) + ENNReal.ofReal (δ / 2) := by
              rw [edist_dist (ι r.1) (z m), edist_dist (z n) (ι r.2)]
              gcongr
          _ = edist (z m) (z n) + ENNReal.ofReal δ := by
              rw [add_comm (ENNReal.ofReal (δ / 2)) (edist (z m) (z n)), add_assoc,
                ← ENNReal.ofReal_add hδ2.le hδ2.le, add_halves]
      have h1 : ∫⁻ r, edist r.1 r.2 ∂(block (m, n)) ≤
          edist (z m) (z n) * π (A m ×ˢ A n) + ENNReal.ofReal δ * π (A m ×ˢ A n) := by
        calc ∫⁻ r, edist r.1 r.2 ∂(block (m, n))
            ≤ ∫⁻ _r, (edist (z m) (z n) + ENNReal.ofReal δ) ∂(block (m, n)) :=
              lintegral_mono_ae hae_le
          _ = (edist (z m) (z n) + ENNReal.ofReal δ) * block (m, n) Set.univ :=
              lintegral_const _
          _ ≤ (edist (z m) (z n) + ENNReal.ofReal δ) * π (A m ×ˢ A n) := by
              gcongr
              exact hblock_univ (m, n)
          _ = edist (z m) (z n) * π (A m ×ˢ A n) + ENNReal.ofReal δ * π (A m ×ˢ A n) :=
              add_mul _ _ _
      have h2 : edist (z m) (z n) * π (A m ×ˢ A n) ≤
          (∫⁻ q in A m ×ˢ A n, edist q.1 q.2 ∂π) + ENNReal.ofReal δ * π (A m ×ˢ A n) := by
        have hpt : ∀ q ∈ A m ×ˢ A n, edist (z m) (z n) ≤ edist q.1 q.2 + ENNReal.ofReal δ := by
          rintro ⟨u, v⟩ ⟨hu, hv⟩
          have hu' : dist (z m) u < δ / 2 := by
            simpa only [dist_comm] using Metric.mem_ball.mp (hA_sub m hu)
          have hv' : dist v (z n) < δ / 2 := Metric.mem_ball.mp (hA_sub n hv)
          calc edist (z m) (z n)
              ≤ edist (z m) u + edist u v + edist v (z n) := edist_triangle4 (z m) u v (z n)
            _ ≤ ENNReal.ofReal (δ / 2) + edist u v + ENNReal.ofReal (δ / 2) := by
                rw [edist_dist (z m) u, edist_dist v (z n)]
                gcongr
            _ = edist u v + ENNReal.ofReal δ := by
                rw [add_comm (ENNReal.ofReal (δ / 2)) (edist u v), add_assoc,
                  ← ENNReal.ofReal_add hδ2.le hδ2.le, add_halves]
        calc edist (z m) (z n) * π (A m ×ˢ A n)
            = ∫⁻ _q in A m ×ˢ A n, edist (z m) (z n) ∂π := by
              rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ∫⁻ q in A m ×ˢ A n, (edist q.1 q.2 + ENNReal.ofReal δ) ∂π :=
              setLIntegral_mono (measurable_edist.add_const _) hpt
          _ = (∫⁻ q in A m ×ˢ A n, edist q.1 q.2 ∂π) + ENNReal.ofReal δ * π (A m ×ˢ A n) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                Measure.restrict_apply_univ]
      calc ∫⁻ r, edist r.1 r.2 ∂(block (m, n))
          ≤ ((∫⁻ q in A m ×ˢ A n, edist q.1 q.2 ∂π) + ENNReal.ofReal δ * π (A m ×ˢ A n)) +
              ENNReal.ofReal δ * π (A m ×ˢ A n) :=
            h1.trans (add_le_add h2 le_rfl)
        _ = (∫⁻ q in A m ×ˢ A n, edist q.1 q.2 ∂π) +
              ENNReal.ofReal (2 * δ) * π (A m ×ˢ A n) := by
            rw [add_assoc, ← add_mul, ← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
    have hP_meas : ∀ p : ℕ × ℕ, MeasurableSet (A p.1 ×ˢ A p.2) := fun p ↦
      (hA_meas p.1).prod (hA_meas p.2)
    have hP_disj : Pairwise (Disjoint on fun p : ℕ × ℕ ↦ A p.1 ×ˢ A p.2) := by
      rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ hne
      by_cases hm : m₁ = m₂
      · subst hm
        have hn : n₁ ≠ n₂ := fun h ↦ hne (Prod.ext rfl h)
        exact Disjoint.set_prod_right (hA_disj hn) (A m₁) (A m₁)
      · exact Disjoint.set_prod_left (hA_disj hm) (A n₁) (A n₂)
    have hP_univ : (⋃ p : ℕ × ℕ, A p.1 ×ˢ A p.2) = Set.univ := by
      refine eq_univ_iff_forall.mpr fun ⟨u, v⟩ ↦ mem_iUnion.mpr ?_
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hA_univ.symm ▸ mem_univ u)
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hA_univ.symm ▸ mem_univ v)
      exact ⟨(m, n), hm, hn⟩
    calc TauCeti.wassersteinEDist 1 ν μ
        ≤ eLpNorm (fun r : E × E ↦ edist r.1 r.2) 1 π' :=
          TauCeti.wassersteinEDist_le hπ'_coup 1
      _ = ∫⁻ r, edist r.1 r.2 ∂π' := by
          rw [eLpNorm_one_eq_lintegral_eNorm hdE.aestronglyMeasurable]
          exact lintegral_congr fun r ↦ eNorm_eq_self (edist r.1 r.2)
      _ = ∑' p : ℕ × ℕ, ∫⁻ r, edist r.1 r.2 ∂(block p) := by
          dsimp only [π']
          exact lintegral_sum_measure _ block
      _ ≤ ∑' p : ℕ × ℕ, ((∫⁻ q in A p.1 ×ˢ A p.2, edist q.1 q.2 ∂π) +
            ENNReal.ofReal (2 * δ) * π (A p.1 ×ˢ A p.2)) :=
          tsum_le_tsum hblock_lint
      _ = (∑' p : ℕ × ℕ, ∫⁻ q in A p.1 ×ˢ A p.2, edist q.1 q.2 ∂π) +
            ENNReal.ofReal (2 * δ) * ∑' p : ℕ × ℕ, π (A p.1 ×ˢ A p.2) := by
          rw [tsum_add, ENNReal.tsum_mul_left]
      _ = (∫⁻ q, edist q.1 q.2 ∂π) + ENNReal.ofReal (2 * δ) * π Set.univ := by
          rw [← lintegral_iUnion hP_meas hP_disj (fun q : F × F ↦ edist q.1 q.2), hP_univ,
            Measure.restrict_univ, ← measure_iUnion hP_disj hP_meas, hP_univ]
      _ = eLpNorm (fun q : F × F ↦ edist q.1 q.2) 1 π + ε := by
          have h2δ : ENNReal.ofReal (2 * δ) = (ε : ℝ≥0∞) := by
            dsimp only [δ]
            rw [mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]
          have heLp : eLpNorm (fun q : F × F ↦ edist q.1 q.2) 1 π = ∫⁻ q, edist q.1 q.2 ∂π := by
            rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
            exact lintegral_congr fun q ↦ eNorm_eq_self (edist q.1 q.2)
          rw [heLp, measure_univ, mul_one, h2δ]

/-- **Isometric invariance of $W_1$ under embedding into `UniformSpace.Completion`.** -/
theorem wassersteinEDist_one_map_completion_eq
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    let _ : MeasurableSpace (UniformSpace.Completion E) := borel (UniformSpace.Completion E)
    TauCeti.wassersteinEDist 1
        (ν.map ((↑) : E → UniformSpace.Completion E))
        (μ.map ((↑) : E → UniformSpace.Completion E)) =
      TauCeti.wassersteinEDist 1 ν μ := by
  let _ : MeasurableSpace (UniformSpace.Completion E) := borel (UniformSpace.Completion E)
  have _ : BorelSpace (UniformSpace.Completion E) := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace (UniformSpace.Completion E) := inferInstance
  have _ : SecondCountableTopology (UniformSpace.Completion E) :=
    UniformSpace.secondCountable_of_separable (UniformSpace.Completion E)
  exact wassersteinEDist_one_map_isometry_eq UniformSpace.Completion.coe_isometry ν μ

/-- **Single-potential bounded-Lipschitz Kantorovich–Rubinstein duality on Polish spaces.**
For any Borel probability measures `ν, μ` on a Polish pseudometric space (with no moment
assumptions), `W_1(ν, μ)` equals the supremum of `ENNReal.ofReal (∫ f dν - ∫ f dμ)` over bounded
`1`-Lipschitz functions `f : E →ᵇ ℝ`. -/
theorem wassersteinEDist_one_eq_iSup_boundedLipschitz_of_polish
    {E : Type*} [PseudoMetricSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 ν μ =
      ⨆ (f : E →ᵇ ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, f x ∂μ) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure ν
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦
    TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf (f.integrable ν)
      (f.integrable μ))
  have hlsc : LowerSemicontinuous (fun z : E × E ↦ edist z.1 z.2) := by
    have heq : (fun z : E × E ↦ edist z.1 z.2) =
        fun z : E × E ↦ ENNReal.ofReal (dist z.1 z.2) :=
      funext fun z ↦ edist_dist z.1 z.2
    rw [heq]
    exact (ENNReal.continuous_ofReal.comp continuous_dist).lowerSemicontinuous
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist ν μ,
    transportCost_eq_sSup_ofReal_kantorovichDualValue_boundedLipschitz_of_lowerSemicontinuous hlsc]
  refine sSup_le ?_
  rintro _ ⟨φ, ψ, -, -, hfeas, rfl⟩
  have hfeas_real : ∀ x y : E, φ x + ψ y ≤ dist x y := by
    have hcost : (fun z : E × E ↦ (edist z.1 z.2 : EReal)) =
        fun z : E × E ↦ (ENNReal.ofReal (dist z.1 z.2) : EReal) :=
      funext fun z ↦ by rw [edist_dist]
    rw [hcost] at hfeas
    exact (TauCeti.dualFeasible_ofReal_iff (fun _ ↦ dist_nonneg) φ ψ).mp hfeas
  have hbdd : ∀ x : E, BddBelow (range fun y : E ↦ dist x y - ψ y) := fun x ↦
    ⟨-‖ψ‖, forall_mem_range.mpr fun y ↦ by
      have hy : ψ y ≤ ‖ψ‖ := (le_abs_self _).trans (ψ.norm_coe_le_norm y)
      linarith [dist_nonneg (x := x) (y := y)]⟩
  let h : E → ℝ := fun x ↦ ⨅ y : E, (dist x y - ψ y)
  have hφ_le : ∀ x : E, φ x ≤ h x := fun x ↦
    le_ciInf fun y ↦ by linarith [hfeas_real x y]
  have hψ_le : ∀ y : E, ψ y ≤ -h y := fun y ↦ by
    have hself := ciInf_le (hbdd y) y
    rw [dist_self, zero_sub] at hself
    linarith
  have hh_lip : LipschitzWith 1 h := LipschitzWith.of_le_add fun x₁ x₂ ↦ by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    linarith [ciInf_le (hbdd x₁) y, dist_triangle x₁ x₂ y]
  have hh_bdd : ∀ x : E, ‖h x‖ ≤ max ‖φ‖ ‖ψ‖ := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hlow : -‖φ‖ ≤ φ x := neg_le_of_abs_le (φ.norm_coe_le_norm x)
    have hhigh : -ψ x ≤ ‖ψ‖ := by
      have := neg_le_of_abs_le (ψ.norm_coe_le_norm x)
      linarith
    have hself : h x ≤ -ψ x := by linarith [hψ_le x]
    exact ⟨(neg_le_neg (le_max_left ‖φ‖ ‖ψ‖)).trans (hlow.trans (hφ_le x)),
      hself.trans (hhigh.trans (le_max_right ‖φ‖ ‖ψ‖))⟩
  let f : E →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup h hh_lip.continuous (max ‖φ‖ ‖ψ‖) hh_bdd
  have hf_lip : LipschitzWith 1 f := hh_lip
  have hint_φ : ∫ x, φ x ∂ν ≤ ∫ x, f x ∂ν :=
    integral_mono (φ.integrable ν) (f.integrable ν) hφ_le
  have hint_ψ : ∫ y, ψ y ∂μ ≤ -∫ y, f y ∂μ :=
    (integral_mono (ψ.integrable μ) (f.integrable μ).neg hψ_le).trans_eq (integral_neg _)
  have hval : TauCeti.kantorovichDualValue ν μ φ ψ ≤ ∫ x, f x ∂ν - ∫ x, f x ∂μ := by
    rw [TauCeti.kantorovichDualValue_def]
    linarith
  exact (ENNReal.ofReal_le_ofReal hval).trans (le_iSup₂_of_le f hf_lip le_rfl)

/-- **Single-potential bounded-Lipschitz Kantorovich–Rubinstein duality on second-countable Borel
pseudometric spaces.**
For any Borel probability measures `ν, μ` on `[PseudoMetricSpace E] [SecondCountableTopology E]`
(not necessarily complete, and with no moment assumptions), `W_1(ν, μ)` equals the supremum of
`ENNReal.ofReal (∫ f dν - ∫ f dμ)` over bounded `1`-Lipschitz functions `f : E →ᵇ ℝ`. -/
theorem wassersteinEDist_one_eq_iSup_boundedLipschitz
    {E : Type*} [PseudoMetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (ν μ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 ν μ =
      ⨆ (f : E →ᵇ ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂ν - ∫ x, f x ∂μ) := by
  refine le_antisymm ?_ (iSup₂_le fun f hf ↦
    TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf (f.integrable ν)
      (f.integrable μ))
  let F := UniformSpace.Completion E
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  have _ : TopologicalSpace.SeparableSpace F := inferInstance
  have _ : SecondCountableTopology F := UniformSpace.secondCountable_of_separable F
  have _ : PolishSpace F := inferInstance
  let ι : E → F := (↑)
  have hι_iso : Isometry ι := UniformSpace.Completion.coe_isometry
  have hι_meas : Measurable ι := hι_iso.continuous.measurable
  have _ : IsProbabilityMeasure (ν.map ι) :=
    ⟨by rw [Measure.map_apply hι_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (μ.map ι) :=
    ⟨by rw [Measure.map_apply hι_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [← wassersteinEDist_one_map_isometry_eq hι_iso ν μ,
    wassersteinEDist_one_eq_iSup_boundedLipschitz_of_polish (ν.map ι) (μ.map ι)]
  refine iSup₂_le fun g hg ↦ ?_
  let f : E →ᵇ ℝ := g.compContinuous ⟨ι, hι_iso.continuous⟩
  have hf_lip : LipschitzWith 1 f := by
    change LipschitzWith 1 (⇑g ∘ ι)
    simpa only [one_mul] using hg.comp hι_iso.lipschitzWith
  have hint_ν : ∫ z, g z ∂(ν.map ι) = ∫ x, f x ∂ν :=
    integral_map hι_meas.aemeasurable g.continuous.aestronglyMeasurable
  have hint_μ : ∫ z, g z ∂(μ.map ι) = ∫ x, f x ∂μ :=
    integral_map hι_meas.aemeasurable g.continuous.aestronglyMeasurable
  rw [hint_ν, hint_μ]
  exact le_iSup₂_of_le f hf_lip le_rfl

end IsometricInvarianceAndDuality

/-! ### 3. Bobkov–Götze Theorem 3.1 and transportation-cost corollaries -/

section BobkovGotze

private lemma integral_sub_le_mul_wassersteinEDist_one_toReal
    {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hW : TauCeti.wassersteinEDist 1 ν μ ≠ ⊤)
    {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g)
    (hg_ν : Integrable g ν) (hg_μ : Integrable g μ) :
    ∫ x, g x ∂ν - ∫ x, g x ∂μ ≤ (K : ℝ) * (TauCeti.wassersteinEDist 1 ν μ).toReal := by
  by_cases hK : K = 0
  · subst hK
    obtain ⟨x₀⟩ : Nonempty E := nonempty_of_isProbabilityMeasure ν
    have hconst : g = fun _ ↦ g x₀ := funext fun x ↦ by
      have := hg.dist_le_mul x x₀
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at this
      exact this
    rw [hconst, integral_const, integral_const, probReal_univ, probReal_univ, sub_self]
    positivity
  · have hK_pos : 0 < (K : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    let φ : E → ℝ := fun x ↦ (K : ℝ)⁻¹ * g x
    have hφ_lip : LipschitzWith 1 φ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [φ, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK_pos),
        NNReal.coe_one, one_mul]
      exact (inv_mul_le_iff₀ hK_pos).mpr (by simpa only [Real.dist_eq] using hg.dist_le_mul x y)
    have hweak := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ_lip
      (hg_ν.const_mul _) (hg_μ.const_mul _)
    have htr := ENNReal.toReal_mono hW hweak
    have hdiff : ∫ x, φ x ∂ν - ∫ x, φ x ∂μ =
        (K : ℝ)⁻¹ * (∫ x, g x ∂ν - ∫ x, g x ∂μ) := by
      simp only [φ, integral_const_mul, ← mul_sub]
    rw [hdiff] at htr
    rcases le_or_gt 0 (∫ x, g x ∂ν - ∫ x, g x ∂μ) with hnn | hneg
    · rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hK_pos.le) hnn),
        inv_mul_le_iff₀ hK_pos] at htr
      exact htr
    · exact hneg.le.trans (mul_nonneg K.coe_nonneg ENNReal.toReal_nonneg)

private lemma truncate_lipschitzWith {E : Type*} [PseudoMetricSpace E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) (n : ℕ) :
    LipschitzWith K (fun x ↦ max (-(n : ℝ)) (min (n : ℝ) (f x))) := by
  simpa using (LipschitzWith.const (-(n : ℝ))).max ((LipschitzWith.const (n : ℝ)).min hf)

private lemma abs_truncate_le_nat {E : Type*} (f : E → ℝ) (n : ℕ) (x : E) :
    |max (-(n : ℝ)) (min (n : ℝ) (f x))| ≤ (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_truncate_le_abs {E : Type*} (f : E → ℝ) (n : ℕ) (x : E) :
    |max (-(n : ℝ)) (min (n : ℝ) (f x))| ≤ |f x| := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rcases le_total (n : ℝ) (f x) with hge | hle
  · rw [min_eq_left hge, max_eq_right (by linarith), abs_of_nonneg hn,
      abs_of_nonneg (hn.trans hge)]
    exact hge
  · rw [min_eq_right hle]
    rcases le_total (-(n : ℝ)) (f x) with hge' | hle'
    · rw [max_eq_right hge']
    · rw [max_eq_left hle', abs_neg, abs_of_nonneg hn, abs_of_nonpos (hle'.trans (by linarith))]
      linarith

private lemma tendsto_truncate {E : Type*} (f : E → ℝ) (x : E) :
    Tendsto (fun n : ℕ ↦ max (-(n : ℝ)) (min (n : ℝ) (f x))) atTop (𝓝 (f x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
  have hle : |f x| ≤ (n : ℝ) := (Nat.le_ceil |f x|).trans (by exact_mod_cast hn)
  obtain ⟨h1, h2⟩ := abs_le.mp hle
  rw [min_eq_right h2, max_eq_right h1]

private lemma tilted_measure_klDiv_eq
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg_meas : Measurable g) {B : ℝ} (hB : ∀ x, |g x| ≤ B) :
    let Z := ∫ x, Real.exp (g x) ∂μ
    let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g x - Real.log Z)))
    IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ⊤ ∧
      ∫ x, g x ∂ν - (klDiv ν μ).toReal = Real.log Z := by
  intro Z ν
  have hexp_int : Integrable (fun x ↦ Real.exp (g x)) μ :=
    .of_bound (Real.continuous_exp.measurable.comp hg_meas).aestronglyMeasurable (Real.exp B)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hB x)))
  have hZ : 0 < Z := integral_exp_pos hexp_int
  let h : E → ℝ := fun x ↦ g x - Real.log Z
  have hh_meas : Measurable h := hg_meas.sub_const _
  have hexp_h_eq : (fun x ↦ Real.exp (h x)) = fun x ↦ Real.exp (g x) / Z :=
    funext fun x ↦ by dsimp only [h]; rw [Real.exp_sub, Real.exp_log hZ]
  have hexp_h_int : Integrable (fun x ↦ Real.exp (h x)) μ := hexp_h_eq ▸ hexp_int.div_const Z
  have hint1 : ∫ x, Real.exp (h x) ∂μ = 1 := by
    rw [hexp_h_eq, integral_div, div_self hZ.ne']
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hexp_h_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
      hint1, ENNReal.ofReal_one]⟩
  have hν_eq : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (h x))) := rfl
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun x ↦ ENNReal.ofReal (Real.exp (h x)) := by
    rw [hν_eq]
    exact Measure.rnDeriv_withDensity μ
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hh_meas))
  have hkl_fun_int : Integrable (fun x ↦ klFun (Real.exp (h x))) μ := by
    let C : ℝ := B + |Real.log Z|
    have hC : ∀ x, |h x| ≤ C := fun x ↦
      (abs_sub _ _).trans (add_le_add (hB x) le_rfl)
    refine .of_bound (continuous_klFun.measurable.comp
      (Real.continuous_exp.measurable.comp hh_meas)).aestronglyMeasurable
      (Real.exp C * C + 1 + Real.exp C) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (klFun_nonneg (Real.exp_pos _).le), klFun_apply,
      Real.log_exp]
    have h1 : Real.exp (h x) * h x ≤ Real.exp C * C := by
      calc Real.exp (h x) * h x
          ≤ |Real.exp (h x) * h x| := le_abs_self _
        _ = Real.exp (h x) * |h x| := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp C * C := mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))
            (hC x) (abs_nonneg _) (Real.exp_pos _).le
    linarith [Real.exp_pos (h x), Real.exp_pos C]
  have hkl_eq : klDiv ν μ = ENNReal.ofReal (∫ x, klFun (Real.exp (h x)) ∂μ) := by
    rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
    have hae : (fun x ↦ ENNReal.ofReal (klFun (ν.rnDeriv μ x).toReal)) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (klFun (Real.exp (h x))) := by
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [lintegral_congr_ae hae,
      ofReal_integral_eq_lintegral_ofReal hkl_fun_int
        (ae_of_all _ fun _ ↦ klFun_nonneg (Real.exp_pos _).le)]
  have hkl_ne : klDiv ν μ ≠ ⊤ := hkl_eq ▸ ENNReal.ofReal_ne_top
  have hg_ν_int : Integrable g ν :=
    .of_bound hg_meas.aestronglyMeasurable B
      (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hB x)
  have hh_ν_int : Integrable h ν := hg_ν_int.sub (integrable_const _)
  have heq_dv := (TauCeti.integral_sub_integral_indicator_exp_sub_one_eq_toReal_klDiv_iff
    (μ := ν) (ν := μ) (s := Set.univ) (f := h)
    (ae_of_all _ fun _ ↦ mem_univ _) hh_ν_int
    (by simpa only [indicator_univ] using hexp_h_int) hkl_ne).mpr
    (by simp only [indicator_univ]; exact hν_eq)
  simp only [indicator_univ] at heq_dv
  rw [integral_sub hexp_h_int (integrable_const 1), hint1, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self, sub_zero,
    integral_sub hg_ν_int (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul] at heq_dv
  exact ⟨hν_prob, hkl_ne, by linarith⟩

/-- **Bobkov–Götze Theorem 3.1 (fixed-constant `ℝ≥0∞` form).**
Let `μ` be a Borel probability measure with finite first moment on a second-countable metric space
`E`, and let `0 < ϱ`. Then `μ` satisfies the Lipschitz sub-Gaussian moment-generating bound with
variance factor `ϱ` if and only if `μ` satisfies the transportation-cost inequality
`W_1(ν, μ)^2 ≤ 2 ϱ H(ν | μ)` for every Borel probability measure `ν` on `E`. -/
theorem bobkov_gotze_equiv
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    {ϱ : ℝ} (hϱ : 0 < ϱ) :
    (∀ (f : E → ℝ), metricLipSeminorm f < ⊤ → ∀ β : ℝ,
      Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂μ))) μ ∧
        Real.log (∫ x, Real.exp (β * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
          (ϱ * β ^ 2 / 2) * (metricLipSeminorm f).toReal ^ 2) ↔
    (∀ (ν : Measure E) [IsProbabilityMeasure ν],
      TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (2 * ϱ) * klDiv ν μ) := by
  constructor
  · intro hgcb ν _
    by_cases hkl : klDiv ν μ = ⊤
    · rw [hkl, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    · have hW_le : TauCeti.wassersteinEDist 1 ν μ ≤
          ENNReal.ofReal (Real.sqrt (2 * ϱ * (klDiv ν μ).toReal)) := by
        rw [wassersteinEDist_one_eq_iSup_boundedLipschitz ν μ]
        refine iSup₂_le fun f hf ↦ ?_
        have hlip_le1 : metricLipSeminorm f ≤ 1 := by
          simpa using metricLipSeminorm_le_of_lipschitzWith hf
        have hlip_fin : metricLipSeminorm f < ⊤ := hlip_le1.trans_lt ENNReal.one_lt_top
        have hlip_real : (metricLipSeminorm f).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hlip_le1
        have hlip_sq : (metricLipSeminorm f).toReal ^ 2 ≤ 1 := by
          nlinarith [ENNReal.toReal_nonneg (a := metricLipSeminorm (f : E → ℝ)), hlip_real]
        set a : ℝ := ∫ x, f x ∂ν - ∫ y, f y ∂μ
        have hquad : ∀ β : ℝ, β * a - ϱ * β ^ 2 / 2 ≤ (klDiv ν μ).toReal := fun β ↦ by
          let g : E → ℝ := fun x ↦ β * (f x - ∫ y, f y ∂μ)
          have hg_ν : Integrable g ν := ((f.integrable ν).sub (integrable_const _)).const_mul β
          obtain ⟨hexp_μ, hlog_le⟩ := hgcb f hlip_fin β
          have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_ν hexp_μ
          have hdv_r : ∫ x, g x ∂ν - Real.log (∫ x, Real.exp (g x) ∂μ) ≤ (klDiv ν μ).toReal := by
            have htr := ENNReal.toReal_mono hkl hdv
            rcases le_or_gt 0 (∫ x, g x ∂ν - Real.log (∫ x, Real.exp (g x) ∂μ)) with hnn | hneg
            · rwa [ENNReal.toReal_ofReal hnn] at htr
            · exact hneg.le.trans ENNReal.toReal_nonneg
          have hg_int_eq : ∫ x, g x ∂ν = β * a := by
            simp only [g, integral_const_mul, integral_sub (f.integrable ν) (integrable_const _),
              integral_const, probReal_univ, smul_eq_mul, one_mul, a]
          have hlog_le' : Real.log (∫ x, Real.exp (g x) ∂μ) ≤ ϱ * β ^ 2 / 2 :=
            hlog_le.trans ((mul_le_mul_of_nonneg_left hlip_sq (by positivity)).trans_eq (mul_one _))
          linarith
        have hopt := hquad (a / ϱ)
        have ha_sq : a ^ 2 ≤ 2 * ϱ * (klDiv ν μ).toReal := by
          have hrew : (a / ϱ) * a - ϱ * (a / ϱ) ^ 2 / 2 = a ^ 2 / (2 * ϱ) := by
            field_simp [hϱ.ne']
            ring
          rw [hrew, div_le_iff₀ (by positivity)] at hopt
          linarith
        exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ha_sq)
      calc TauCeti.wassersteinEDist 1 ν μ ^ 2
          ≤ ENNReal.ofReal (Real.sqrt (2 * ϱ * (klDiv ν μ).toReal)) ^ 2 :=
            pow_le_pow_left' hW_le 2
        _ = ENNReal.ofReal (Real.sqrt (2 * ϱ * (klDiv ν μ).toReal) ^ 2) :=
            (ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2).symm
        _ = ENNReal.ofReal (2 * ϱ * (klDiv ν μ).toReal) := by
            rw [Real.sq_sqrt (mul_nonneg (by positivity) ENNReal.toReal_nonneg)]
        _ = ENNReal.ofReal (2 * ϱ) * klDiv ν μ := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hkl]
  · intro hT1 f hf β
    set K : ℝ≥0 := (metricLipSeminorm f).toNNReal
    set L : ℝ := (metricLipSeminorm f).toReal
    have hKL : (K : ℝ) = L := ENNReal.coe_toNNReal_eq_toReal (metricLipSeminorm f)
    have hf_lip : LipschitzWith K f := lipschitzWith_toNNReal_of_metricLipSeminorm_lt_top hf
    have hf_int : Integrable f μ := hμ.integrable_of_lipschitzWith hf_lip
    let fn : ℕ → E → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (f x))
    have hfn_lip : ∀ n, LipschitzWith K (fn n) := fun n ↦ truncate_lipschitzWith hf_lip n
    have hfn_int : ∀ n, Integrable (fn n) μ := fun n ↦
      .of_bound (hfn_lip n).continuous.aestronglyMeasurable n
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using abs_truncate_le_nat f n x)
    have hmean_lim : Tendsto (fun n ↦ ∫ y, fn n y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun n ↦ (hfn_lip n).continuous.aestronglyMeasurable) hf_int.norm
        (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ tendsto_truncate f x)
      simpa only [Real.norm_eq_abs] using abs_truncate_le_abs f n x
    have hbound_n : ∀ n : ℕ,
        ∫⁻ x, ENNReal.ofReal (Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))) ∂μ ≤
          ENNReal.ofReal (Real.exp ((ϱ * β ^ 2 / 2) * L ^ 2)) := fun n ↦ by
      let gn : E → ℝ := fun x ↦ β * fn n x
      have hgn_meas : Measurable gn := ((hfn_lip n).continuous.const_mul β).measurable
      have hgn_bdd : ∀ x, |gn x| ≤ |β| * (n : ℝ) := fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_truncate_le_nat f n x) (abs_nonneg β)
      obtain ⟨hν_prob, hkl_ne, hdv_eq⟩ := tilted_measure_klDiv_eq μ hgn_meas hgn_bdd
      set Zn := ∫ x, Real.exp (gn x) ∂μ
      set νn := μ.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (gn x - Real.log Zn)))
      have : IsProbabilityMeasure νn := hν_prob
      have hT1_n := hT1 νn
      have hrhs_ne : ENNReal.ofReal (2 * ϱ) * klDiv νn μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl_ne
      have hWn_sq_ne : TauCeti.wassersteinEDist 1 νn μ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top hrhs_ne hT1_n
      have hWn_ne : TauCeti.wassersteinEDist 1 νn μ ≠ ⊤ := fun htop ↦
        hWn_sq_ne (by simp [htop])
      set Wn : ℝ := (TauCeti.wassersteinEDist 1 νn μ).toReal
      set Hn : ℝ := (klDiv νn μ).toReal
      have hWn_sq : Wn ^ 2 ≤ 2 * ϱ * Hn := by
        have htr := ENNReal.toReal_mono hrhs_ne hT1_n
        simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * ϱ), Wn, Hn] using htr
      have hgn_lip : LipschitzWith (‖β‖₊ * K) gn := by
        refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
        simp only [gn, Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm,
          Real.norm_eq_abs]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [Real.dist_eq] using (hfn_lip n).dist_le_mul x y) (abs_nonneg β)
      have hgn_νn : Integrable gn νn :=
        .of_bound hgn_meas.aestronglyMeasurable (|β| * n)
          (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs] using hgn_bdd x)
      have hgn_μ : Integrable gn μ := (hfn_int n).const_mul β
      have hdiff_le : ∫ x, gn x ∂νn - ∫ x, gn x ∂μ ≤ |β| * L * Wn := by
        simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, hKL] using
          integral_sub_le_mul_wassersteinEDist_one_toReal hWn_ne hgn_lip hgn_νn hgn_μ
      have hcent_eq : ∫ x, Real.exp (β * (fn n x - ∫ y, fn n y ∂μ)) ∂μ =
          Zn * Real.exp (-(∫ y, gn y ∂μ)) := by
        have heq : (fun x ↦ Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))) =
            fun x ↦ Real.exp (gn x) * Real.exp (-(∫ y, gn y ∂μ)) := by
          ext x
          dsimp only [gn]
          rw [integral_const_mul, ← Real.exp_add]
          congr 1
          ring
        rw [heq, integral_mul_const]
      have hZn_pos : 0 < Zn := integral_exp_pos
        (.of_bound (Real.continuous_exp.measurable.comp hgn_meas).aestronglyMeasurable
          (Real.exp (|β| * n)) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hgn_bdd x))))
      have hlog_cent : Real.log (∫ x, Real.exp (β * (fn n x - ∫ y, fn n y ∂μ)) ∂μ) ≤
          (ϱ * β ^ 2 / 2) * L ^ 2 := by
        rw [hcent_eq, Real.log_mul hZn_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        have hstep1 : Real.log Zn + -(∫ y, gn y ∂μ) ≤ |β| * L * Wn - Hn := by
          linarith [hdv_eq, hdiff_le]
        have hstep2 : (|β| * L * Wn - Hn) * (2 * ϱ) ≤ ϱ ^ 2 * β ^ 2 * L ^ 2 := by
          calc (|β| * L * Wn - Hn) * (2 * ϱ)
              = 2 * ϱ * |β| * L * Wn - 2 * ϱ * Hn := by ring
            _ ≤ 2 * ϱ * |β| * L * Wn - Wn ^ 2 := by linarith [hWn_sq]
            _ = ϱ ^ 2 * |β| ^ 2 * L ^ 2 - (Wn - ϱ * |β| * L) ^ 2 := by ring
            _ ≤ ϱ ^ 2 * β ^ 2 * L ^ 2 := by
                rw [sq_abs]
                linarith [sq_nonneg (Wn - ϱ * |β| * L)]
        have hstep3 : |β| * L * Wn - Hn ≤ (ϱ * β ^ 2 / 2) * L ^ 2 := by
          have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ϱ)).mpr hstep2
          refine hdiv.trans_eq ?_
          field_simp [hϱ.ne']
        linarith
      have hcent_int : Integrable (fun x ↦ Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))) μ := by
        let M : ℝ := |β| * (n + |∫ y, fn n y ∂μ|)
        have hmeas_n : Measurable (fun x ↦ Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))) :=
          Real.continuous_exp.measurable.comp
            (((hfn_lip n).continuous.sub continuous_const).const_mul β).measurable
        refine .of_bound hmeas_n.aestronglyMeasurable (Real.exp M) (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (abs_truncate_le_nat f n x) le_rfl)) (abs_nonneg β)
      have hcent_pos : 0 < ∫ x, Real.exp (β * (fn n x - ∫ y, fn n y ∂μ)) ∂μ :=
        integral_exp_pos hcent_int
      have hint_le : ∫ x, Real.exp (β * (fn n x - ∫ y, fn n y ∂μ)) ∂μ ≤
          Real.exp ((ϱ * β ^ 2 / 2) * L ^ 2) := by
        rw [← Real.exp_log hcent_pos]
        exact Real.exp_le_exp.mpr hlog_cent
      rw [← ofReal_integral_eq_lintegral_ofReal hcent_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal hint_le
    let F : E → ℝ := fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂μ))
    have hF_meas : Measurable F :=
      Real.continuous_exp.measurable.comp
        (((hf_lip.continuous.sub continuous_const).const_mul β).measurable)
    have hFn_meas : ∀ n, Measurable fun x ↦
        ENNReal.ofReal (Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))) := fun n ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((((hfn_lip n).continuous.sub continuous_const).const_mul β).measurable))
    have hpt_lim : ∀ x, Tendsto
        (fun n ↦ ENNReal.ofReal (Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))))
        atTop (𝓝 (ENNReal.ofReal (F x))) := fun x ↦
      (ENNReal.continuous_ofReal.tendsto _).comp <|
        (Real.continuous_exp.tendsto _).comp <|
          ((tendsto_truncate f x).sub hmean_lim).const_mul β
    have hfatou : ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤
        ENNReal.ofReal (Real.exp ((ϱ * β ^ 2 / 2) * L ^ 2)) := by
      calc ∫⁻ x, ENNReal.ofReal (F x) ∂μ
          = ∫⁻ x, liminf (fun n ↦
              ENNReal.ofReal (Real.exp (β * (fn n x - ∫ y, fn n y ∂μ)))) atTop ∂μ :=
            lintegral_congr fun x ↦ (hpt_lim x).liminf_eq.symm
        _ ≤ liminf (fun n ↦ ∫⁻ x,
              ENNReal.ofReal (Real.exp (β * (fn n x - ∫ y, fn n y ∂μ))) ∂μ) atTop :=
            lintegral_liminf_le hFn_meas
        _ ≤ ENNReal.ofReal (Real.exp ((ϱ * β ^ 2 / 2) * L ^ 2)) :=
            liminf_le_of_frequently_le' (Eventually.of_forall hbound_n).frequently
    have hF_int : Integrable F μ := by
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact hfatou.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hF_int, ?_⟩
    have hint_le : ∫ x, F x ∂μ ≤ Real.exp ((ϱ * β ^ 2 / 2) * L ^ 2) := by
      have heq := (ofReal_integral_eq_lintegral_ofReal hF_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_le hfatou
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp heq
    exact (Real.log_le_log (integral_exp_pos hF_int) hint_le).trans_eq (Real.log_exp _)

/-- **Bobkov–Götze Theorem 3.1 (finite-entropy square-root form).**
Under the hypotheses of `bobkov_gotze_equiv`, the sub-Gaussian moment-generating bound is
equivalent to finiteness of `W_1(ν, μ)` together with `(W_1(ν, μ)).toReal ≤ √(2 ϱ H(ν | μ))` for
every probability measure `ν` with finite relative entropy `klDiv ν μ ≠ ⊤`. -/
theorem bobkov_gotze_sqrt_equiv
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ)
    {ϱ : ℝ} (hϱ : 0 < ϱ) :
    (∀ (f : E → ℝ), metricLipSeminorm f < ⊤ → ∀ β : ℝ,
      Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂μ))) μ ∧
        Real.log (∫ x, Real.exp (β * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
          (ϱ * β ^ 2 / 2) * (metricLipSeminorm f).toReal ^ 2) ↔
    (∀ (ν : Measure E) [IsProbabilityMeasure ν], klDiv ν μ ≠ ⊤ →
      TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ ∧
        (TauCeti.wassersteinEDist 1 ν μ).toReal ≤ Real.sqrt (2 * ϱ * (klDiv ν μ).toReal)) := by
  rw [bobkov_gotze_equiv hμ hϱ]
  constructor
  · intro h ν _ hkl
    have hineq := h ν
    have hrhs_ne : ENNReal.ofReal (2 * ϱ) * klDiv ν μ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl
    have hW_sq_ne : TauCeti.wassersteinEDist 1 ν μ ^ 2 ≠ ⊤ := ne_top_of_le_ne_top hrhs_ne hineq
    have hW_ne : TauCeti.wassersteinEDist 1 ν μ ≠ ⊤ := fun htop ↦ hW_sq_ne (by simp [htop])
    refine ⟨hW_ne, Real.le_sqrt_of_sq_le ?_⟩
    have htr := ENNReal.toReal_mono hrhs_ne hineq
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * ϱ)] using htr
  · intro h ν _
    by_cases hkl : klDiv ν μ = ⊤
    · rw [hkl, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    · obtain ⟨hW_ne, hle⟩ := h ν hkl
      have hsq : (TauCeti.wassersteinEDist 1 ν μ).toReal ^ 2 ≤ 2 * ϱ * (klDiv ν μ).toReal := by
        calc (TauCeti.wassersteinEDist 1 ν μ).toReal ^ 2
            ≤ Real.sqrt (2 * ϱ * (klDiv ν μ).toReal) ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * ϱ * (klDiv ν μ).toReal),
                ENNReal.toReal_nonneg (a := TauCeti.wassersteinEDist 1 ν μ)]) hle
          _ = 2 * ϱ * (klDiv ν μ).toReal :=
              Real.sq_sqrt (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      rw [← ENNReal.ofReal_toReal hW_ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_toReal hkl, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq

/-- **Bobkov–Götze Theorem 3.1 (existential form).**
Existence of `ϱ > 0` for the Lipschitz sub-Gaussian moment-generating bound is equivalent to
existence of `ϱ > 0` for the transportation-cost inequality `W_1(ν, μ)^2 ≤ 2 ϱ H(ν | μ)`. -/
theorem bobkov_gotze_exists_equiv
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 1 μ) :
    (∃ ϱ > 0, ∀ (f : E → ℝ), metricLipSeminorm f < ⊤ → ∀ β : ℝ,
      Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂μ))) μ ∧
        Real.log (∫ x, Real.exp (β * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
          (ϱ * β ^ 2 / 2) * (metricLipSeminorm f).toReal ^ 2) ↔
    (∃ ϱ > 0, ∀ (ν : Measure E) [IsProbabilityMeasure ν],
      TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (2 * ϱ) * klDiv ν μ) :=
  exists_congr fun _ ↦ and_congr_right fun hϱ ↦ bobkov_gotze_equiv hμ hϱ

/-! ### 4. Bounded-diameter $T_1$ corollary and concrete witnesses -/

/-- **Bounded-diameter transportation-cost inequality (Bobkov–Götze / Marton–Pinsker).**
If a Borel probability measure `μ` on a second-countable metric space `E` is almost surely
supported on a set `s` whose pairwise distances are bounded by `D > 0`, then
`W_1(ν, μ)^2 ≤ (D^2 / 2) H(ν | μ)` for every Borel probability measure `ν` on `E`. -/
theorem wassersteinEDist_one_sq_le_of_ae_dist_le
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E} {D : ℝ} (hD : 0 < D)
    (hs_ae : ∀ᵐ x ∂μ, x ∈ s) (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (D ^ 2 / 2) * klDiv ν μ := by
  have hs_ne : s.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    have h0 : μ Set.univ = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hs_ae.mono fun _ hx ↦ False.elim hx)
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  obtain ⟨x₀, hx₀⟩ := hs_ne
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ := by
    rw [hasFiniteMoment_one_iff_exists_integrable_dist]
    refine ⟨x₀, .of_bound (continuous_id.dist continuous_const).aestronglyMeasurable D ?_⟩
    filter_upwards [hs_ae] with x hx
    rw [Real.norm_of_nonneg dist_nonneg]
    exact hdiam x hx x₀ hx₀
  have hT1 := (bobkov_gotze_equiv hμ_mom (by positivity : 0 < D ^ 2 / 4)).mp ?_ ν
  · refine hT1.trans_eq ?_
    congr 2
    ring
  · intro f hf β
    set L : ℝ := (metricLipSeminorm f).toReal
    have hL_nn : 0 ≤ L := ENNReal.toReal_nonneg
    have hf_lip : LipschitzWith (metricLipSeminorm f).toNNReal f :=
      lipschitzWith_toNNReal_of_metricLipSeminorm_lt_top hf
    have hbdd_s : BddBelow (f '' s) := ⟨f x₀ - L * D, by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := abs_sub_le_toReal_metricLipSeminorm_mul_dist hf x x₀
      have h2 : L * dist x x₀ ≤ L * D := mul_le_mul_of_nonneg_left (hdiam x hx x₀ hx₀) hL_nn
      linarith [(abs_le.mp h1).1]⟩
    set m : ℝ := sInf (f '' s)
    have hmem_Icc : ∀ᵐ x ∂μ, f x ∈ Set.Icc m (m + L * D) := by
      filter_upwards [hs_ae] with x hx
      refine ⟨csInf_le hbdd_s ⟨x, hx, rfl⟩, ?_⟩
      have hle_m : f x - L * D ≤ m :=
        le_csInf ⟨f x₀, x₀, hx₀, rfl⟩ (by
          rintro _ ⟨y, hy, rfl⟩
          have h1 := abs_sub_le_toReal_metricLipSeminorm_mul_dist hf x y
          have h2 : L * dist x y ≤ L * D := mul_le_mul_of_nonneg_left (hdiam x hx y hy) hL_nn
          linarith [(abs_le.mp h1).2])
      linarith
    have hsubg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μ)
      hf_lip.continuous.aemeasurable hmem_Icc
    refine ⟨hsubg.integrable_exp_mul β, ?_⟩
    have hmgf := hsubg.mgf_le β
    have hpos : 0 < ProbabilityTheory.mgf (fun x ↦ f x - ∫ y, f y ∂μ) μ β :=
      integral_exp_pos (hsubg.integrable_exp_mul β)
    have hlog := (Real.log_le_log hpos hmgf).trans_eq (Real.log_exp _)
    change Real.log (ProbabilityTheory.mgf (fun x ↦ f x - ∫ y, f y ∂μ) μ β) ≤ _
    refine hlog.trans_eq ?_
    simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL_nn hD.le)]
    ring

/-- **Positive witness 1 (Dirac measure).**
For any point `x₀ : E` and any `0 < ϱ`, `Measure.dirac x₀` has finite first moment and satisfies
both sides of `bobkov_gotze_equiv`. -/
theorem dirac_satisfies_bobkov_gotze
    {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (x₀ : E) {ϱ : ℝ} (hϱ : 0 < ϱ) :
    TauCeti.HasFiniteMoment 1 (Measure.dirac x₀) ∧
    (∀ (f : E → ℝ), metricLipSeminorm f < ⊤ → ∀ β : ℝ,
      Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂Measure.dirac x₀)))
          (Measure.dirac x₀) ∧
        Real.log (∫ x, Real.exp (β * (f x - ∫ y, f y ∂Measure.dirac x₀))
          ∂Measure.dirac x₀) ≤ (ϱ * β ^ 2 / 2) * (metricLipSeminorm f).toReal ^ 2) ∧
    (∀ (ν : Measure E) [IsProbabilityMeasure ν],
      TauCeti.wassersteinEDist 1 ν (Measure.dirac x₀) ^ 2 ≤
        ENNReal.ofReal (2 * ϱ) * klDiv ν (Measure.dirac x₀)) := by
  have hmom : TauCeti.HasFiniteMoment 1 (Measure.dirac x₀) := TauCeti.hasFiniteMoment_dirac 1 x₀
  have hgcb : ∀ (f : E → ℝ), metricLipSeminorm f < ⊤ → ∀ β : ℝ,
      Integrable (fun x ↦ Real.exp (β * (f x - ∫ y, f y ∂Measure.dirac x₀)))
          (Measure.dirac x₀) ∧
        Real.log (∫ x, Real.exp (β * (f x - ∫ y, f y ∂Measure.dirac x₀))
          ∂Measure.dirac x₀) ≤ (ϱ * β ^ 2 / 2) * (metricLipSeminorm f).toReal ^ 2 := by
    intro f _ β
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, integral_dirac, sub_self, mul_zero, Real.exp_zero, Real.log_one]
    positivity
  exact ⟨hmom, hgcb, (bobkov_gotze_equiv hmom hϱ).mp hgcb⟩

/-- **Positive and sharpness witness 2 (symmetric Bernoulli law on `{0, 1} ⊂ ℝ`).**
The non-degenerate two-point law `μ = (1/2) δ_0 + (1/2) δ_1` on `ℝ` satisfies `T_1(1/4)` (i.e.
`W_1(ν, μ)^2 ≤ (1/2) H(ν | μ)` for all `ν`), whereas `T_1(1/8)` fails at `ν = δ_1` because
`W_1(δ_1, μ)^2 = 1/4 > (1/4) log 2`. -/
theorem exists_bernoulli_bobkov_gotze_sharp_witness :
    let μ : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    ∃ (_ : IsProbabilityMeasure μ),
      TauCeti.HasFiniteMoment 1 μ ∧
      (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (1 / 2) * klDiv ν μ) ∧
      ¬ (∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (1 / 4) * klDiv ν μ) := by
  intro μ
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have _ : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    Measure.smul_finite _ (by simp)
  have hμ_mom : TauCeti.HasFiniteMoment 1 μ :=
    ((TauCeti.hasFiniteMoment_dirac 1 (0 : ℝ)).smul_measure (by simp)).add_measure
      ((TauCeti.hasFiniteMoment_dirac 1 (1 : ℝ)).smul_measure (by simp))
  have hs_ae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    simp [μ]
  have hT1_quarter : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      TauCeti.wassersteinEDist 1 ν μ ^ 2 ≤ ENNReal.ofReal (1 / 2) * klDiv ν μ := by
    intro ν _
    have h := wassersteinEDist_one_sq_le_of_ae_dist_le (μ := μ) (s := Set.Icc (0 : ℝ) 1)
      (D := 1) one_pos hs_ae (fun x hx y hy ↦ by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) ν
    simpa using h
  refine ⟨hμ_prob, hμ_mom, hT1_quarter, fun hbad ↦ ?_⟩
  have h1 := hbad (Measure.dirac (1 : ℝ))
  have hW1 : TauCeti.wassersteinEDist 1 (Measure.dirac (1 : ℝ)) μ = ENNReal.ofReal (1 / 2) := by
    have hm : Measurable (fun y : ℝ ↦ edist (1 : ℝ) y) := measurable_edist_right
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm]
    simp only [edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one,
      smul_eq_mul, mul_one, sub_self, abs_zero, ENNReal.ofReal_zero, mul_zero, add_zero]
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  let ρ : ℝ → ℝ≥0∞ := Set.indicator {(1 : ℝ)} (fun _ ↦ 2)
  have hρ_meas : Measurable ρ := measurable_const.indicator (measurableSet_singleton 1)
  have hd_eq : Measure.dirac (1 : ℝ) = μ.withDensity ρ := by
    refine Measure.ext fun A hA ↦ ?_
    rw [withDensity_apply _ hA, Measure.restrict_add, lintegral_add_measure,
      Measure.restrict_smul, Measure.restrict_smul, lintegral_smul_measure, lintegral_smul_measure]
    have h0 : ∫⁻ x in A, ρ x ∂Measure.dirac (0 : ℝ) = 0 := by
      rw [← lintegral_indicator hA, lintegral_dirac' _ (hρ_meas.indicator hA)]
      by_cases h0A : (0 : ℝ) ∈ A <;> simp [ρ, h0A]
    have h1' : (2⁻¹ : ℝ≥0∞) • ∫⁻ x in A, ρ x ∂Measure.dirac (1 : ℝ) =
        Measure.dirac (1 : ℝ) A := by
      rw [← lintegral_indicator hA, lintegral_dirac' _ (hρ_meas.indicator hA),
        Measure.dirac_apply' _ hA]
      by_cases h1A : (1 : ℝ) ∈ A
      · simp only [Set.indicator_of_mem h1A, ρ, Pi.one_apply, smul_eq_mul,
          Set.indicator_of_mem (Set.mem_singleton (1 : ℝ))]
        exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
      · simp [h1A]
    rw [h0, smul_zero, zero_add, h1']
  have _ : IsProbabilityMeasure (μ.withDensity ρ) := hd_eq ▸ inferInstance
  have hkl : klDiv (Measure.dirac (1 : ℝ)) μ = ENNReal.ofReal (Real.log 2) := by
    rw [hd_eq, klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous μ ρ)]
    have hrn := Measure.rnDeriv_withDensity μ hρ_meas
    have hae : (fun x ↦ ENNReal.ofReal (klFun ((μ.withDensity ρ).rnDeriv μ x).toReal)) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (klFun (ρ x).toReal) :=
      hrn.mono fun x hx ↦ by
        dsimp only
        rw [hx]
    have hmeas_k : Measurable (fun x : ℝ ↦ ENNReal.ofReal (klFun (ρ x).toReal)) :=
      ENNReal.measurable_ofReal.comp (continuous_klFun.measurable.comp hρ_meas.ennreal_toReal)
    rw [lintegral_congr_ae hae, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ hmeas_k, lintegral_dirac' _ hmeas_k]
    have hk0 : klFun (ρ 0).toReal = 1 := by simp [ρ, klFun_zero]
    have hk1 : klFun (ρ 1).toReal = 2 * Real.log 2 - 1 := by
      have hρ1 : (ρ 1).toReal = 2 := by simp [ρ]
      rw [hρ1, klFun_apply]
      ring
    have hk1_nn : 0 ≤ 2 * Real.log 2 - 1 := by
      have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h : Real.exp (1 / 2) ≤ 2 := by
          have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          rw [Real.exp_neg] at hexp_neg
          have hmul := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos (1 / 2 : ℝ)).le
          rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hmul
          linarith
        exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h)
      linarith
    rw [hk0, hk1]
    have h2inv : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [smul_eq_mul, smul_eq_mul, h2inv,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hk1_nn)]
    congr 1
    ring
  rw [hW1, hkl, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h1
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (Real.log_nonneg (by norm_num)))).mp h1
  have hlog2_lt : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    simpa using Real.log_lt_log two_pos h2
  nlinarith

end BobkovGotze

end MeasureTheory
