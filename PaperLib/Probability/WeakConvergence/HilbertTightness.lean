/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Distributions.HilbertGaussian
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Prokhorov

import PaperLib.Probability.RademacherMenshov
import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Hilbert-Space Tightness, Disintegration Tightness, and Prohorov Gaussian Limits

This module establishes tightness criteria for probability measures on separable real Hilbert
spaces and product spaces, together with a Prohorov weak-convergence theorem for Hilbert-valued
sequences whose finite-dimensional projections converge to a Gaussian law:

1. **Tightness of normalized sums of independent Hilbert-space random elements**:
   `MeasureTheory.isTightMeasureSet_range_inv_sqrt_smul_sum` proves that for a sequence
   `{X_i}_{i ∈ ℕ}` of independent centered random elements in a separable real Hilbert space `H`
   with uniformly bounded second moments and uniformly decaying tail projections onto the
   orthogonal complements of finite spans `span {b 0, ..., b (J - 1)}` of an orthonormal basis `b`,
   the laws of `n⁻¹/² • ∑ i < n, X i` form a uniformly tight family of Borel probability measures
   on `H`. We also provide the i.i.d. specialization
   `MeasureTheory.isTightMeasureSet_range_inv_sqrt_smul_sum_iid` and a sharpness counterexample
   `MeasureTheory.not_isTightMeasureSet_unbounded_secondMoment` showing that pointwise finite
   second moments without uniform tail control do not imply tightness.
2. **Marginal and joint tightness under conditional disintegration**:
   `MeasureTheory.isTightMeasureSet_fst_of_disintegration`,
   `MeasureTheory.isTightMeasureSet_fst_of_indexed_disintegration`, and
   `MeasureTheory.isTightMeasureSet_prod_of_disintegration` deduce uniform tightness of marginal
   and joint probability measures from uniform tightness of conditional disintegration kernels.
3. **Prohorov Gaussian weak convergence on separable real Hilbert spaces**:
   `ProbabilityTheory.tendsto_hilbertGaussian_of_isTightMeasureSet_of_tendsto_inner` combines
   Prohorov compactness with characteristic-function uniqueness to prove that a tight sequence of
   probability measures on `H` whose one-dimensional inner-product projections converge weakly to
   those of `ProbabilityTheory.hilbertGaussian 0 C` converges weakly on `H` to
   `ProbabilityTheory.hilbertGaussian 0 C`.

## Main declarations

* `MeasureTheory.isTightMeasureSet_range_inv_sqrt_smul_sum`: uniform tightness of normalized sums
  of independent mean-zero Hilbert-space random elements with uniformly decaying tail projections.
* `MeasureTheory.isTightMeasureSet_range_inv_sqrt_smul_sum_iid`: uniform tightness for identically
  distributed square-integrable mean-zero Hilbert-space random elements.
* `MeasureTheory.not_isTightMeasureSet_unbounded_secondMoment`: sharpness counterexample showing
  pointwise finite second moments alone do not yield tightness.
* `MeasureTheory.isTightMeasureSet_fst_of_disintegration`,
  `MeasureTheory.isTightMeasureSet_fst_of_indexed_disintegration`,
  `MeasureTheory.isTightMeasureSet_prod_of_disintegration`: marginal and joint tightness from
  conditional disintegration families.
* `ProbabilityTheory.tendsto_hilbertGaussian_of_isTightMeasureSet_of_tendsto_inner`: Prohorov weak
  convergence to `ProbabilityTheory.hilbertGaussian 0 C` from tightness and 1D projection limits.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section DisintegrationTightness

/-- **Marginal tightness from conditional disintegration (varying base spaces)**: if a sequence of
probability measures `P n` on `𝒳 × 𝒴 n` disintegrates against a family of probability measures
`κ n y` on `𝒳` that is uniformly tight across all `(n, y)`, then the first marginals
`{(P n).fst | n}` form a tight set of measures on `𝒳`. -/
theorem isTightMeasureSet_fst_of_indexed_disintegration
    {𝒳 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳] [T2Space 𝒳] [OpensMeasurableSpace 𝒳]
    {𝒴 : ℕ → Type*} [∀ n, MeasurableSpace (𝒴 n)]
    {P : (n : ℕ) → Measure (𝒳 × 𝒴 n)} [∀ n, IsProbabilityMeasure (P n)]
    {κ : (n : ℕ) → 𝒴 n → Measure 𝒳}
    (hdis : ∀ (n : ℕ) (E : Set 𝒳) (F : Set (𝒴 n)), MeasurableSet E → MeasurableSet F →
      P n (E ×ˢ F) = ∫⁻ y in F, κ n y E ∂(P n).snd)
    (htight : IsTightMeasureSet {μ : Measure 𝒳 | ∃ (n : ℕ) (y : 𝒴 n), κ n y = μ}) :
    IsTightMeasureSet {μ : Measure 𝒳 | ∃ n : ℕ, (P n).fst = μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hK_comp, hK_le⟩ := htight ε hε
  refine ⟨K, hK_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Measure.fst_apply hK_comp.measurableSet.compl]
  have hprod : Kᶜ ×ˢ (univ : Set (𝒴 n)) = Prod.fst ⁻¹' Kᶜ := by ext p; simp
  rw [← hprod, hdis n Kᶜ univ hK_comp.measurableSet.compl MeasurableSet.univ,
    Measure.restrict_univ]
  calc
    ∫⁻ y, κ n y Kᶜ ∂(P n).snd
      ≤ ∫⁻ _, ε ∂(P n).snd :=
        lintegral_mono fun y ↦ hK_le (κ n y) ⟨n, y, rfl⟩
    _ = ε * (P n).snd univ := lintegral_const ε
    _ = ε := by simp

/-- **Marginal tightness from conditional disintegration**: if `P n` are probability measures on
`𝒳 × 𝒴` disintegrating against uniformly tight conditional laws `κ n y` on `𝒳`, then the first
marginals `{(P n).fst | n}` are uniformly tight. -/
theorem isTightMeasureSet_fst_of_disintegration
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳] [T2Space 𝒳] [OpensMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴]
    {P : ℕ → Measure (𝒳 × 𝒴)} [∀ n, IsProbabilityMeasure (P n)]
    {κ : ℕ → 𝒴 → Measure 𝒳}
    (hdis : ∀ (n : ℕ) (E : Set 𝒳) (F : Set 𝒴), MeasurableSet E → MeasurableSet F →
      P n (E ×ˢ F) = ∫⁻ y in F, κ n y E ∂(P n).snd)
    (htight : IsTightMeasureSet {μ : Measure 𝒳 | ∃ (n : ℕ) (y : 𝒴), κ n y = μ}) :
    IsTightMeasureSet {μ : Measure 𝒳 | ∃ n : ℕ, (P n).fst = μ} :=
  isTightMeasureSet_fst_of_indexed_disintegration hdis htight

/-- **Joint tightness from conditional disintegration**: if `P n` are probability measures on
`𝒳 × 𝒴` whose conditional laws `κ n y` on `𝒳` are uniformly tight and whose second marginals
`{(P n).snd | n}` are uniformly tight on `𝒴`, then `{P n | n}` is uniformly tight on `𝒳 × 𝒴`. -/
theorem isTightMeasureSet_prod_of_disintegration
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒳] [TopologicalSpace 𝒳] [T2Space 𝒳] [OpensMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [TopologicalSpace 𝒴]
    {P : ℕ → Measure (𝒳 × 𝒴)} [∀ n, IsProbabilityMeasure (P n)]
    {κ : ℕ → 𝒴 → Measure 𝒳}
    (hdis : ∀ (n : ℕ) (E : Set 𝒳) (F : Set 𝒴), MeasurableSet E → MeasurableSet F →
      P n (E ×ˢ F) = ∫⁻ y in F, κ n y E ∂(P n).snd)
    (htightX : IsTightMeasureSet {μ : Measure 𝒳 | ∃ (n : ℕ) (y : 𝒴), κ n y = μ})
    (htightY : IsTightMeasureSet {ν : Measure 𝒴 | ∃ n : ℕ, (P n).snd = ν}) :
    IsTightMeasureSet {μ : Measure (𝒳 × 𝒴) | ∃ n : ℕ, P n = μ} := by
  have hfst : IsTightMeasureSet (Measure.fst '' {μ : Measure (𝒳 × 𝒴) | ∃ n : ℕ, P n = μ}) := by
    refine (isTightMeasureSet_fst_of_disintegration hdis htightX).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hsnd : IsTightMeasureSet (Measure.snd '' {μ : Measure (𝒳 × 𝒴) | ∃ n : ℕ, P n = μ}) := by
    refine htightY.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  exact IsTightMeasureSet.prodMk hfst hsnd

end DisintegrationTightness

section HilbertSumHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def spanPrefix (b : HilbertBasis ℕ ℝ H) (J : ℕ) : Submodule ℝ H :=
  Submodule.span ℝ (b '' (Finset.range J : Set ℕ))

private instance instFiniteDimensionalSpanPrefix (b : HilbertBasis ℕ ℝ H) (J : ℕ) :
    FiniteDimensional ℝ (spanPrefix b J) :=
  FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image b)

private noncomputable def projPrefix (b : HilbertBasis ℕ ℝ H) (J : ℕ) : H →L[ℝ] H :=
  (spanPrefix b J).starProjection

private noncomputable def projPrefixOrth (b : HilbertBasis ℕ ℝ H) (J : ℕ) : H →L[ℝ] H :=
  (spanPrefix b J)ᗮ.starProjection

private lemma projPrefix_add_projPrefixOrth (b : HilbertBasis ℕ ℝ H) (J : ℕ) (x : H) :
    projPrefix b J x + projPrefixOrth b J x = x :=
  Submodule.starProjection_add_starProjection_orthogonal (K := spanPrefix b J) x

private lemma norm_projPrefix_le (b : HilbertBasis ℕ ℝ H) (J : ℕ) (x : H) :
    ‖projPrefix b J x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le (K := spanPrefix b J) x

private lemma norm_projPrefixOrth_le (b : HilbertBasis ℕ ℝ H) (J : ℕ) (x : H) :
    ‖projPrefixOrth b J x‖ ≤ ‖x‖ :=
  Submodule.norm_starProjection_apply_le (K := (spanPrefix b J)ᗮ) x

private def approxShell (b : HilbertBasis ℕ ℝ H) (J : ℕ) (r ε : ℝ) : Set H :=
  {x : H | ‖projPrefix b J x‖ ≤ r ∧ ‖projPrefixOrth b J x‖ ≤ ε}

private lemma isClosed_approxShell (b : HilbertBasis ℕ ℝ H) (J : ℕ) (r ε : ℝ) :
    IsClosed (approxShell b J r ε) :=
  (isClosed_le (continuous_norm.comp (projPrefix b J).continuous) continuous_const).inter
    (isClosed_le (continuous_norm.comp (projPrefixOrth b J).continuous) continuous_const)

private lemma isCompact_finDim_closedBall (b : HilbertBasis ℕ ℝ H) (J : ℕ) (r : ℝ) :
    IsCompact ((spanPrefix b J : Set H) ∩ Metric.closedBall 0 r) := by
  have hcomp : IsCompact (Metric.closedBall (0 : spanPrefix b J) r) :=
    isCompact_closedBall (0 : spanPrefix b J) r
  have himg : ((↑) : spanPrefix b J → H) '' Metric.closedBall (0 : spanPrefix b J) r =
      (spanPrefix b J : Set H) ∩ Metric.closedBall 0 r := by
    ext x
    simp only [mem_image, Metric.mem_closedBall, dist_zero_right, mem_inter_iff, SetLike.mem_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.2, hy⟩, fun ⟨hx, hr⟩ ↦ ⟨⟨x, hx⟩, hr, rfl⟩⟩
  rw [← himg]
  exact hcomp.image continuous_subtype_val

private lemma isCompact_iInter_approxShell [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (J : ℕ → ℕ) (r ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) :
    IsCompact (⋂ k : ℕ, approxShell b (J k) (r k) (ε k)) := by
  refine TotallyBounded.isCompact_of_isClosed ?_
    (isClosed_iInter fun k ↦ isClosed_approxShell b (J k) (r k) (ε k))
  rw [Metric.totallyBounded_iff]
  intro η hη
  obtain ⟨k, hk⟩ := (hε.eventually (gt_mem_nhds (half_pos hη))).exists
  have hcomp := isCompact_finDim_closedBall b (J k) (r k)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hcomp.totallyBounded (η / 2) (half_pos hη)
  refine ⟨t, ht_fin, fun x hx ↦ ?_⟩
  have hxk : x ∈ approxShell b (J k) (r k) (ε k) := mem_iInter.mp hx k
  have hmem : projPrefix b (J k) x ∈ (spanPrefix b (J k) : Set H) ∩ Metric.closedBall 0 (r k) := by
    refine ⟨Submodule.starProjection_apply_mem (spanPrefix b (J k)) x, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hxk.1
  have hcov_mem := ht_cov hmem
  simp only [mem_iUnion, exists_prop] at hcov_mem ⊢
  obtain ⟨y, hyt, hy_ball⟩ := hcov_mem
  refine ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  have hdiff : x - y = (projPrefix b (J k) x - y) + projPrefixOrth b (J k) x := by
    have hsum := projPrefix_add_projPrefixOrth b (J k) x
    calc
      x - y = (projPrefix b (J k) x + projPrefixOrth b (J k) x) - y := by rw [hsum]
      _ = (projPrefix b (J k) x - y) + projPrefixOrth b (J k) x := by abel
  calc
    dist x y = ‖x - y‖ := dist_eq_norm x y
    _ = ‖(projPrefix b (J k) x - y) + projPrefixOrth b (J k) x‖ := by rw [hdiff]
    _ ≤ ‖projPrefix b (J k) x - y‖ + ‖projPrefixOrth b (J k) x‖ := norm_add_le _ _
    _ = dist (projPrefix b (J k) x) y + ‖projPrefixOrth b (J k) x‖ := by rw [dist_eq_norm]
    _ < η / 2 + ε k := add_lt_add_of_lt_of_le hy_ball hxk.2
    _ < η / 2 + η / 2 := add_lt_add_right hk (η / 2)
    _ = η := add_halves η

end HilbertSumHelpers

section HilbertSumTightness

private lemma memLp_clm_comp {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Y : Ω → H} (hY : MemLp Y 2 P) (T : H →L[ℝ] H) :
    MemLp (fun ω ↦ T (Y ω)) 2 P :=
  hY.of_le_mul (T.continuous.comp_aestronglyMeasurable hY.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ T.le_opNorm (Y ω))

private lemma integrable_norm_sq_of_memLp {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P := by
  simpa using hY.integrable_norm_rpow (by norm_num) (by norm_num)

variable {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]

private lemma integral_norm_inv_sqrt_smul_sum_sq_le
    {Y : ℕ → Ω → H} (hind : iIndepFun Y P)
    (hY2 : ∀ i, MemLp (Y i) 2 P) (hYm : ∀ i, ∫ ω, Y i ω ∂P = 0)
    {B : ℝ} (hB : 0 ≤ B) (hYbound : ∀ i, ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ B) (n : ℕ) :
    ∫ ω, ‖(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2 ∂P ≤ B := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hB
  · have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hnorm : ∀ ω, ‖(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, Y i ω‖ ^ 2 =
        (n : ℝ)⁻¹ * ‖∑ i ∈ Finset.range n, Y i ω‖ ^ 2 := fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqrt_pos), mul_pow,
        inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hnorm]
    have hpyth := ProbabilityTheory.integral_norm_sum_sq_eq_of_pairwise_indep
      (s := Finset.range n) (fun i _ ↦ hY2 i) (fun i _ ↦ hYm i)
      (fun i _ j _ hij ↦ hind.indepFun hij)
    rw [integral_const_mul, hpyth.2]
    have hsum_le : ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P ≤ (n : ℝ) * B := by
      calc
        ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P
          ≤ ∑ _ ∈ Finset.range n, B := Finset.sum_le_sum fun i _ ↦ hYbound i
        _ = (n : ℝ) * B := by simp
    calc
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂P
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = B := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp [hn_ne]

omit [IsProbabilityMeasure P] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] in
private lemma measure_norm_gt_le_of_integral_norm_sq_le
    {Z : Ω → H} (hZ2 : MemLp Z 2 P)
    {ε B : ℝ} (hε : 0 < ε) (hB : ∫ ω, ‖Z ω‖ ^ 2 ∂P ≤ B) :
    P {ω | ε < ‖Z ω‖} ≤ ENNReal.ofReal (B / ε ^ 2) := by
  have hint : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P := integrable_norm_sq_of_memLp hZ2
  have hsub : {ω | ε < ‖Z ω‖} ⊆ {ω | ε ^ 2 ≤ ‖Z ω‖ ^ 2} := by
    intro ω (hω : ε < ‖Z ω‖)
    exact pow_le_pow_left₀ hε.le hω.le 2
  have hmarkov := mul_meas_ge_le_lintegral₀
    (hint.aemeasurable.ennreal_ofReal) (ENNReal.ofReal (ε ^ 2))
  have hset : {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (‖Z ω‖ ^ 2)} =
      {ω | ε ^ 2 ≤ ‖Z ω‖ ^ 2} := by
    ext ω
    exact ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)
  rw [hset] at hmarkov
  have hlint : ∫⁻ ω, ENNReal.ofReal (‖Z ω‖ ^ 2) ∂P = ENNReal.ofReal (∫ ω, ‖Z ω‖ ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  rw [hlint] at hmarkov
  have hε2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  have hε2_ne : ENNReal.ofReal (ε ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    P {ω | ε < ‖Z ω‖}
      ≤ P {ω | ε ^ 2 ≤ ‖Z ω‖ ^ 2} := measure_mono hsub
    _ ≤ ENNReal.ofReal (∫ ω, ‖Z ω‖ ^ 2 ∂P) / ENNReal.ofReal (ε ^ 2) :=
        (ENNReal.le_div_iff_mul_le (Or.inl hε2_pos.ne') (Or.inl hε2_ne)).mpr
          (by simpa [mul_comm] using hmarkov)
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal (ε ^ 2) :=
        ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hB) _
    _ = ENNReal.ofReal (B / ε ^ 2) :=
        (ENNReal.ofReal_div_of_pos (sq_pos_of_pos hε)).symm

/-- **Uniform tightness of normalized sums of independent Hilbert-space random elements**:
let `X : ℕ → Ω → H` be a sequence of independent centered random elements in a separable real
Hilbert space `H` equipped with an orthonormal basis `b : HilbertBasis ℕ ℝ H`. If the second
moments `∫ ω, ‖X i ω‖ ^ 2 ∂P` are uniformly bounded above by `M` and the tail orthogonal
projections onto `(span {b 0, ..., b (J - 1)})ᗮ` satisfy
`∀ δ > 0, ∃ J, ∀ i, ∫ ω, ‖(span {b 0, ..., b (J - 1)})ᗮ.starProjection (X i ω)‖ ^ 2 ∂P ≤ δ`,
then the laws of `ξ n = (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i` form a tight set of
probability measures on `H`. -/
theorem isTightMeasureSet_range_inv_sqrt_smul_sum
    (b : HilbertBasis ℕ ℝ H) {X : ℕ → Ω → H}
    (hind : iIndepFun X P)
    (hX2 : ∀ i, MemLp (X i) 2 P)
    (hXm : ∀ i, ∫ ω, X i ω ∂P = 0)
    {M : ℝ} (hM : 0 ≤ M) (hX_bound : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ M)
    (hX_tail : ∀ δ : ℝ, 0 < δ → ∃ J : ℕ, ∀ i : ℕ,
      ∫ ω, ‖(Submodule.span ℝ (b '' (Finset.range J : Set ℕ)))ᗮ.starProjection
        (X i ω)‖ ^ 2 ∂P ≤ δ) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      P.map fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro η_enn hη_enn
  let η : ℝ := if η_enn = ⊤ then 1 / 2 else min η_enn.toReal (1 / 2)
  have hη_pos : 0 < η := by
    dsimp [η]
    split_ifs with htop
    · norm_num
    · exact lt_min (ENNReal.toReal_pos hη_enn.ne' htop) (by norm_num)
  have hη_le_enn : ENNReal.ofReal η ≤ η_enn := by
    dsimp [η]
    split_ifs with htop
    · subst htop; exact le_top
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ENNReal.ofReal_toReal_le
  let ε : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)
  let δ : ℕ → ℝ := fun k ↦ η * (2 : ℝ)⁻¹ ^ (k + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hJ_exists : ∀ k : ℕ, ∃ J : ℕ, ∀ i : ℕ,
      ∫ ω, ‖projPrefixOrth b J (X i ω)‖ ^ 2 ∂P ≤ δ k * (ε k) ^ 2 := by
    intro k
    obtain ⟨J, hJ⟩ := hX_tail (δ k * (ε k) ^ 2) (mul_pos (hδ_pos k) (sq_pos_of_pos (hε_pos k)))
    exact ⟨J, hJ⟩
  choose J hJ using hJ_exists
  let r : ℕ → ℝ := fun k ↦ Real.sqrt ((M + 1) / δ k)
  have hr_pos : ∀ k, 0 < r k := fun k ↦ Real.sqrt_pos.mpr (div_pos (by linarith) (hδ_pos k))
  let K : Set H := ⋂ k : ℕ, approxShell b (J k) (r k) (ε k)
  have hK_comp : IsCompact K := by
    refine isCompact_iInter_approxShell b J r ε ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine ⟨K, hK_comp, ?_⟩
  rintro _ ⟨n, rfl⟩
  let ξ : Ω → H := fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω
  have hξ_meas : AEMeasurable ξ P := by
    refine AEMeasurable.const_smul ?_ _
    exact (memLp_finsetSum (Finset.range n) fun i _ ↦ hX2 i).aestronglyMeasurable.aemeasurable
  rw [Measure.map_apply_of_aemeasurable hξ_meas hK_comp.measurableSet.compl]
  have hcompl_eq : ξ ⁻¹' Kᶜ = ⋃ k : ℕ, ξ ⁻¹' (approxShell b (J k) (r k) (ε k))ᶜ := by
    simp [K, compl_iInter]
  rw [hcompl_eq]
  have hshell_bound : ∀ k : ℕ,
      P (ξ ⁻¹' (approxShell b (J k) (r k) (ε k))ᶜ) ≤ ENNReal.ofReal (2 * δ k) := by
    intro k
    have hsub : ξ ⁻¹' (approxShell b (J k) (r k) (ε k))ᶜ ⊆
        {ω | r k < ‖projPrefix b (J k) (ξ ω)‖} ∪
          {ω | ε k < ‖projPrefixOrth b (J k) (ξ ω)‖} := by
      intro ω hω
      change ¬ (‖projPrefix b (J k) (ξ ω)‖ ≤ r k ∧ ‖projPrefixOrth b (J k) (ξ ω)‖ ≤ ε k) at hω
      rw [not_and_or, not_le, not_le] at hω
      exact hω
    have hproj1_eq : ∀ ω, projPrefix b (J k) (ξ ω) =
        (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, projPrefix b (J k) (X i ω) := fun ω ↦ by
      simp [ξ, map_smul, map_sum]
    have hproj2_eq : ∀ ω, projPrefixOrth b (J k) (ξ ω) =
        (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, projPrefixOrth b (J k) (X i ω) := fun ω ↦ by
      simp [ξ, map_smul, map_sum]
    have hind1 : iIndepFun (fun i ω ↦ projPrefix b (J k) (X i ω)) P :=
      hind.comp (fun _ ↦ projPrefix b (J k)) (fun _ ↦ (projPrefix b (J k)).continuous.measurable)
    have hind2 : iIndepFun (fun i ω ↦ projPrefixOrth b (J k) (X i ω)) P :=
      hind.comp (fun _ ↦ projPrefixOrth b (J k))
        (fun _ ↦ (projPrefixOrth b (J k)).continuous.measurable)
    have h1_memLp : ∀ i, MemLp (fun ω ↦ projPrefix b (J k) (X i ω)) 2 P := fun i ↦
      memLp_clm_comp (hX2 i) (projPrefix b (J k))
    have h2_memLp : ∀ i, MemLp (fun ω ↦ projPrefixOrth b (J k) (X i ω)) 2 P := fun i ↦
      memLp_clm_comp (hX2 i) (projPrefixOrth b (J k))
    have h1_mean : ∀ i, ∫ ω, projPrefix b (J k) (X i ω) ∂P = 0 := fun i ↦ by
      rw [(projPrefix b (J k)).integral_comp_comm ((hX2 i).integrable one_le_two), hXm i, map_zero]
    have h2_mean : ∀ i, ∫ ω, projPrefixOrth b (J k) (X i ω) ∂P = 0 := fun i ↦ by
      rw [(projPrefixOrth b (J k)).integral_comp_comm ((hX2 i).integrable one_le_two),
        hXm i, map_zero]
    have h1_sq_bound : ∀ i, ∫ ω, ‖projPrefix b (J k) (X i ω)‖ ^ 2 ∂P ≤ M + 1 := fun i ↦ by
      calc
        ∫ ω, ‖projPrefix b (J k) (X i ω)‖ ^ 2 ∂P
          ≤ ∫ ω, ‖X i ω‖ ^ 2 ∂P :=
            integral_mono (integrable_norm_sq_of_memLp (h1_memLp i))
              (integrable_norm_sq_of_memLp (hX2 i)) fun ω ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_projPrefix_le b (J k) (X i ω)) 2
        _ ≤ M := hX_bound i
        _ ≤ M + 1 := by linarith
    have hξ1_2 : MemLp (fun ω ↦ projPrefix b (J k) (ξ ω)) 2 P := by
      simp_rw [hproj1_eq]
      exact (memLp_finsetSum (Finset.range n) fun i _ ↦ h1_memLp i).const_smul _
    have hξ2_2 : MemLp (fun ω ↦ projPrefixOrth b (J k) (ξ ω)) 2 P := by
      simp_rw [hproj2_eq]
      exact (memLp_finsetSum (Finset.range n) fun i _ ↦ h2_memLp i).const_smul _
    have hbound1_int : ∫ ω, ‖projPrefix b (J k) (ξ ω)‖ ^ 2 ∂P ≤ M + 1 := by
      simp_rw [hproj1_eq]
      exact integral_norm_inv_sqrt_smul_sum_sq_le hind1 h1_memLp h1_mean (by linarith) h1_sq_bound n
    have hbound2_int : ∫ ω, ‖projPrefixOrth b (J k) (ξ ω)‖ ^ 2 ∂P ≤ δ k * (ε k) ^ 2 := by
      simp_rw [hproj2_eq]
      exact integral_norm_inv_sqrt_smul_sum_sq_le hind2 h2_memLp h2_mean
        (mul_nonneg (hδ_pos k).le (sq_nonneg _)) (hJ k) n
    have hp1 : P {ω | r k < ‖projPrefix b (J k) (ξ ω)‖} ≤ ENNReal.ofReal (δ k) := by
      refine (measure_norm_gt_le_of_integral_norm_sq_le hξ1_2 (hr_pos k) hbound1_int).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hr_sq : (r k) ^ 2 = (M + 1) / δ k :=
        Real.sq_sqrt (div_nonneg (by linarith) (hδ_pos k).le)
      rw [hr_sq]
      have hδ_ne : δ k ≠ 0 := (hδ_pos k).ne'
      have hM_ne : M + 1 ≠ 0 := by linarith
      have hdiv : (M + 1) / ((M + 1) / δ k) = δ k := by field_simp [hδ_ne, hM_ne]
      exact hdiv.le
    have hp2 : P {ω | ε k < ‖projPrefixOrth b (J k) (ξ ω)‖} ≤ ENNReal.ofReal (δ k) := by
      refine (measure_norm_gt_le_of_integral_norm_sq_le hξ2_2 (hε_pos k) hbound2_int).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hε_ne : (ε k) ^ 2 ≠ 0 := (sq_pos_of_pos (hε_pos k)).ne'
      have hdiv : (δ k * (ε k) ^ 2) / (ε k) ^ 2 = δ k := by
        rw [mul_div_cancel_right₀ _ hε_ne]
      exact hdiv.le
    calc
      P (ξ ⁻¹' (approxShell b (J k) (r k) (ε k))ᶜ)
        ≤ P ({ω | r k < ‖projPrefix b (J k) (ξ ω)‖} ∪
            {ω | ε k < ‖projPrefixOrth b (J k) (ξ ω)‖}) := measure_mono hsub
      _ ≤ P {ω | r k < ‖projPrefix b (J k) (ξ ω)‖} +
          P {ω | ε k < ‖projPrefixOrth b (J k) (ξ ω)‖} := measure_union_le _ _
      _ ≤ ENNReal.ofReal (δ k) + ENNReal.ofReal (δ k) := add_le_add hp1 hp2
      _ = ENNReal.ofReal (2 * δ k) := by
          rw [← ENNReal.ofReal_add (hδ_pos k).le (hδ_pos k).le]
          ring_nf
  have hsum_δ : (∑' k : ℕ, ENNReal.ofReal (2 * δ k)) = ENNReal.ofReal η := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal (2 * δ k) =
        ENNReal.ofReal η * ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦ by
      have h2δ : 2 * δ k = η * ((2 : ℝ)⁻¹) ^ (k + 1) := by
        simp only [δ]
        ring
      rw [h2δ, ENNReal.ofReal_mul hη_pos.le, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    simp_rw [hterm, ENNReal.tsum_mul_left]
    have hgeom : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) = 1 := by
      rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [hgeom, mul_one]
  calc
    P (⋃ k : ℕ, ξ ⁻¹' (approxShell b (J k) (r k) (ε k))ᶜ)
      ≤ ∑' k : ℕ, P (ξ ⁻¹' (approxShell b (J k) (r k) (ε k))ᶜ) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * δ k) :=
        Summable.tsum_le_tsum hshell_bound CompleteLattice.summable CompleteLattice.summable
    _ = ENNReal.ofReal η := hsum_δ
    _ ≤ η_enn := hη_le_enn

/-- **Uniform tightness for i.i.d. Hilbert-space random elements**: if `X : ℕ → Ω → H` are
independent and identically distributed centered square-integrable random elements in a separable
real Hilbert space `H` with orthonormal basis `b : HilbertBasis ℕ ℝ H`, then the laws of
`(Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i` form a tight set of measures on `H`. -/
theorem isTightMeasureSet_range_inv_sqrt_smul_sum_iid
    (b : HilbertBasis ℕ ℝ H) {X : ℕ → Ω → H}
    (hind : iIndepFun X P)
    (hX2 : MemLp (X 0) 2 P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hXm : ∫ ω, X 0 ω ∂P = 0) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      P.map fun ω ↦ (Real.sqrt n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) := by
  have hXi2 : ∀ i, MemLp (X i) 2 P := fun i ↦ (hident i).memLp_iff.mpr hX2
  have hXim : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    rw [(hident i).integral_eq, hXm]
  have hX_bound : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X 0 ω‖ ^ 2 ∂P := fun i ↦ by
    have hsq_id : IdentDistrib ((fun x : H ↦ ‖x‖ ^ 2) ∘ X i)
        ((fun x : H ↦ ‖x‖ ^ 2) ∘ X 0) P P :=
      (hident i).comp (continuous_norm.pow 2).measurable
    exact hsq_id.integral_eq.le
  have hM : 0 ≤ ∫ ω, ‖X 0 ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  refine isTightMeasureSet_range_inv_sqrt_smul_sum b hind hXi2 hXim hM hX_bound ?_
  intro δ hδ
  have htend : Tendsto (fun J : ℕ ↦ ∫ ω, ‖projPrefixOrth b J (X 0 ω)‖ ^ 2 ∂P) atTop (𝓝 0) := by
    have hpt : ∀ ω : Ω,
        Tendsto (fun J : ℕ ↦ ‖projPrefixOrth b J (X 0 ω)‖ ^ 2) atTop (𝓝 0) := by
      intro ω
      have hproj_tend : Tendsto (fun J : ℕ ↦ projPrefix b J (X 0 ω)) atTop (𝓝 (X 0 ω)) := by
        have hrepr := b.hasSum_repr (X 0 ω)
        have hsum_eq : ∀ J : ℕ, projPrefix b J (X 0 ω) =
            ∑ j ∈ Finset.range J, (b.repr (X 0 ω) j) • b j := by
          intro J
          set sJ : H := ∑ j ∈ Finset.range J, (b.repr (X 0 ω) j) • b j
          have hsJ_mem : sJ ∈ spanPrefix b J :=
            Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩)
          have horth_mem : X 0 ω - sJ ∈ (spanPrefix b J)ᗮ := by
            rw [Submodule.mem_orthogonal]
            intro y hy
            induction hy using Submodule.span_induction with
            | mem z hz =>
              obtain ⟨m, hm, rfl⟩ := hz
              rw [Finset.mem_coe, Finset.mem_range] at hm
              rw [inner_sub_right, inner_sum, Finset.sum_eq_single m]
              · simp [b.repr_apply_apply, inner_smul_right, b.orthonormal.1 m]
              · intro j _ hjm
                simp [inner_smul_right, b.orthonormal.2 (Ne.symm hjm)]
              · intro hnot
                exact False.elim (hnot (Finset.mem_range.mpr hm))
            | zero => simp
            | add u v _ _ hu hv =>
              rw [inner_add_left]
              linarith
            | smul c u _ hu =>
              rw [inner_smul_left, hu, mul_zero]
          have hsplit : X 0 ω = sJ + (X 0 ω - sJ) := (add_sub_cancel sJ (X 0 ω)).symm
          dsimp [projPrefix]
          calc
            (spanPrefix b J).starProjection (X 0 ω)
              = (spanPrefix b J).starProjection (sJ + (X 0 ω - sJ)) :=
                  congrArg ((spanPrefix b J).starProjection) hsplit
            _ = (spanPrefix b J).starProjection sJ +
                  (spanPrefix b J).starProjection (X 0 ω - sJ) := map_add _ _ _
            _ = sJ + 0 := by
                rw [Submodule.starProjection_eq_self_iff.mpr hsJ_mem,
                  (Submodule.starProjection_apply_eq_zero_iff (K := spanPrefix b J)).mpr horth_mem]
            _ = sJ := add_zero sJ
        simp_rw [hsum_eq]
        exact hrepr.tendsto_sum_nat
      have horth_tend : Tendsto (fun J : ℕ ↦ projPrefixOrth b J (X 0 ω)) atTop (𝓝 0) := by
        have horth_eq : ∀ J : ℕ, projPrefixOrth b J (X 0 ω) = X 0 ω - projPrefix b J (X 0 ω) :=
          fun J ↦ eq_sub_of_add_eq' (projPrefix_add_projPrefixOrth b J (X 0 ω))
        simp_rw [horth_eq]
        simpa using (tendsto_const_nhds (x := X 0 ω)).sub hproj_tend
      simpa using (horth_tend.norm.pow 2)
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X 0 ω‖ ^ 2)
        (fun J ↦ (integrable_norm_sq_of_memLp
          (memLp_clm_comp hX2 (projPrefixOrth b J))).aestronglyMeasurable)
        (integrable_norm_sq_of_memLp hX2)
        (fun J ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_projPrefixOrth_le b J (X 0 ω)) 2)
        (ae_of_all _ hpt)
  obtain ⟨J, hJ⟩ := (htend.eventually (ge_mem_nhds hδ)).exists
  refine ⟨J, fun i ↦ ?_⟩
  have hsq_id : IdentDistrib ((fun x : H ↦ ‖projPrefixOrth b J x‖ ^ 2) ∘ X i)
      ((fun x : H ↦ ‖projPrefixOrth b J x‖ ^ 2) ∘ X 0) P P :=
    (hident i).comp ((continuous_norm.comp (projPrefixOrth b J).continuous).pow 2).measurable
  calc
    ∫ ω, ‖(Submodule.span ℝ (b '' (Finset.range J : Set ℕ)))ᗮ.starProjection
        (X i ω)‖ ^ 2 ∂P
      = ∫ ω, ((fun x : H ↦ ‖projPrefixOrth b J x‖ ^ 2) ∘ X i) ω ∂P := rfl
    _ = ∫ ω, ((fun x : H ↦ ‖projPrefixOrth b J x‖ ^ 2) ∘ X 0) ω ∂P := hsq_id.integral_eq
    _ ≤ δ := hJ

/-- **Sharpness counterexample for uniform second-moment control**: on the one-dimensional
Hilbert space `ℝ`, independent symmetric Rademacher variables `X i ∈ {-(i + 1), i + 1}` have
mean `0` and finite second moment `(i + 1)²` for every `i : ℕ`, yet the laws of
`(Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i` fail to be uniformly tight. -/
theorem not_isTightMeasureSet_unbounded_secondMoment :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → ℝ),
      iIndepFun X P ∧
      (∀ i, MemLp (X i) 2 P) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      ¬ IsTightMeasureSet (Set.range fun n : ℕ ↦
        P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) := by
  let rad : ℕ → Measure ℝ := fun i ↦
    (2⁻¹ : ℝ≥0∞) • (Measure.dirac (-((i : ℝ) + 1)) + Measure.dirac ((i : ℝ) + 1))
  have hrad_prob : ∀ i, IsProbabilityMeasure (rad i) := fun i ↦ by
    refine ⟨?_⟩
    simp [rad, ENNReal.inv_two_add_inv_two]
  let P : Measure (ℕ → ℝ) := Measure.infinitePi rad
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, X, ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  · intro i
    have hmap : P.map (X i) = rad i :=
      (measurePreserving_eval_infinitePi rad i).map_eq
    have hmem : MemLp id 2 (rad i) := by
      refine MemLp.of_bound aestronglyMeasurable_id ((i : ℝ) + 1) ?_
      have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      rw [ae_iff]
      suffices H : |-((i : ℝ) + 1)| ≤ (i : ℝ) + 1 ∧ |(i : ℝ) + 1| ≤ (i : ℝ) + 1 by
        simpa [rad, smul_apply, add_apply, Measure.dirac_apply] using H
      rw [abs_neg, abs_of_pos hpos]
      exact ⟨le_rfl, le_rfl⟩
    rw [← hmap] at hmem
    exact (memLp_map_measure_iff hmem.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp hmem
  · intro i
    have hmap : P.map (X i) = rad i :=
      (measurePreserving_eval_infinitePi rad i).map_eq
    rw [← integral_map (φ := X i) (f := fun y : ℝ ↦ y) (measurable_pi_apply i).aemeasurable
      aestronglyMeasurable_id, hmap]
    dsimp [rad]
    rw [integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp
  · intro htight
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
    obtain ⟨K, hK_comp, hK_le⟩ := htight (1 / 8) (by norm_num)
    obtain ⟨R, hR_pos, hK_sub⟩ : ∃ R : ℝ, 0 < R ∧ K ⊆ Metric.closedBall 0 R := by
      obtain ⟨R₀, hR₀⟩ := hK_comp.isBounded.subset_closedBall 0
      exact ⟨max R₀ 1, by positivity,
        hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R + 1) ^ 2)
    let n := N + 1
    have hn_pos : 0 < n := Nat.succ_pos N
    let ξ : (ℕ → ℝ) → ℝ := fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω
    have hξ_meas : Measurable ξ := by fun_prop
    have hbound := hK_le (P.map ξ) ⟨n, rfl⟩
    rw [Measure.map_apply hξ_meas hK_comp.measurableSet.compl] at hbound
    have hcompl_ge : P (ξ ⁻¹' (Metric.closedBall 0 R)ᶜ) ≤ P (ξ ⁻¹' Kᶜ) :=
      measure_mono (preimage_mono (compl_subset_compl.mpr hK_sub))
    -- Sign-flip symmetry on coordinates < N gives P(∑_{i < N} X_i ≥ 0) ≥ 1/2.
    let flip : (ℕ → ℝ) → (ℕ → ℝ) := fun ω k ↦ if k < N then -ω k else ω k
    have hflip_meas : Measurable flip :=
      Measurable.of_eval fun k ↦ by
        change Measurable fun ω : ℕ → ℝ ↦ if k < N then -ω k else ω k
        split_ifs
        · exact (measurable_pi_apply k).neg
        · exact measurable_pi_apply k
    have hflip_map : P.map flip = P := by
      have hcoord : ∀ k : ℕ, (rad k).map (fun x : ℝ ↦ if k < N then -x else x) = rad k := by
        intro k
        split_ifs with hk
        · dsimp [rad]
          rw [Measure.map_smul, Measure.map_add,
            Measure.map_dirac (-((k : ℝ) + 1)),
            Measure.map_dirac ((k : ℝ) + 1),
            neg_neg, add_comm]
          · fun_prop
          · fun_prop
        · exact Measure.map_id
      simpa [P, flip, hcoord] using
        Measure.infinitePi_map_pi (μ := rad)
          (f := fun k (x : ℝ) ↦ if k < N then -x else x)
          (fun k ↦ by split_ifs <;> fun_prop)
    let S_prev : (ℕ → ℝ) → ℝ := fun ω ↦ ∑ i ∈ Finset.range N, ω i
    have hS_prev_meas : Measurable S_prev := by fun_prop
    let A : Set (ℕ → ℝ) := {ω | 0 ≤ S_prev ω}
    let B : Set (ℕ → ℝ) := {ω | S_prev ω ≤ 0}
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hS_prev_meas
    have hB_meas : MeasurableSet B := measurableSet_le hS_prev_meas measurable_const
    have hAB_univ : A ∪ B = Set.univ := by
      ext ω
      simp only [Set.mem_union, A, B, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total 0 (S_prev ω)
    have hflip_B : flip ⁻¹' B = A := by
      ext ω
      have hsum_neg : S_prev (flip ω) = -S_prev ω := by
        simp only [S_prev, flip, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [Finset.mem_range.mp hi]
      simp [A, B, hsum_neg]
    have hPA_eq_PB : P A = P B := by
      rw [← hflip_B, ← Measure.map_apply hflip_meas hB_meas, hflip_map]
    have hPA_ge : (2⁻¹ : ℝ≥0∞) ≤ P A := by
      have h1 : (1 : ℝ≥0∞) ≤ P A + P A := by
        calc
          (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
          _ = P (A ∪ B) := by rw [hAB_univ]
          _ ≤ P A + P B := measure_union_le A B
          _ = P A + P A := by rw [hPA_eq_PB]
      have htwo : P A + P A = 2 * P A := two_mul (P A) |>.symm
      rw [htwo] at h1
      simpa using (ENNReal.inv_mul_le_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mpr h1
    let C : Set (ℕ → ℝ) := {ω | ω N = (N : ℝ) + 1}
    have hC_meas : MeasurableSet C :=
      (measurable_pi_apply N) (measurableSet_singleton _)
    have hPC : P C = 2⁻¹ := by
      have hC_pre : C = X N ⁻¹' {(N : ℝ) + 1} := rfl
      rw [hC_pre, ← Measure.map_apply (measurable_pi_apply N) (measurableSet_singleton _),
        (measurePreserving_eval_infinitePi rad N).map_eq]
      have hne : -((N : ℝ) + 1) ≠ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
      simp only [rad, smul_apply, add_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, hne, ↓reduceIte]
      norm_num
    have hind_AC : IndepSet A C P := by
      have hind_seq : iIndepFun X P :=
        iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
      have hind_fn : IndepFun S_prev (X N) P :=
        PaperLib.ProbabilityTheory.indepFun_finset_sum_of_notMem
          hind_seq (fun i ↦ (measurable_pi_apply i).aemeasurable) Finset.notMem_range_self
      exact hind_fn.indepSet_of_measurableSet
        ⟨Set.Ici (0 : ℝ), measurableSet_Ici, rfl⟩
        ⟨{(N : ℝ) + 1}, measurableSet_singleton _, rfl⟩
    have hPAC : P (A ∩ C) = P A * P C := hind_AC.measure_inter_eq_mul
    have hsub_AC : A ∩ C ⊆ ξ ⁻¹' (Metric.closedBall 0 R)ᶜ := by
      intro ω ⟨hAω, hCω⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall,
        dist_zero_right, Real.norm_eq_abs, not_le]
      have hsum_ge : (N : ℝ) + 1 ≤ ∑ i ∈ Finset.range n, X i ω := by
        have hsplit_sum : ∑ i ∈ Finset.range n, X i ω = S_prev ω + ω N :=
          Finset.sum_range_succ (fun i ↦ X i ω) N
        have hA' : 0 ≤ S_prev ω := hAω
        have hC' : ω N = (N : ℝ) + 1 := hCω
        linarith
      have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos'
      have hsqrt_lt : 2 * R + 1 < Real.sqrt n := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * R + 1)]
        refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
        simp only [n, Nat.cast_add, Nat.cast_one]
        linarith
      have hξ_gt : R < ξ ω := by
        have h1 : (2 * R + 1) * Real.sqrt n < (n : ℝ) := by
          calc
            (2 * R + 1) * Real.sqrt n < Real.sqrt n * Real.sqrt n :=
              mul_lt_mul_of_pos_right hsqrt_lt hsqrt_pos
            _ = (n : ℝ) := Real.mul_self_sqrt hn_pos'.le
        have h2 : (n : ℝ) ≤ ∑ i ∈ Finset.range n, X i ω := by
          simpa [n, Nat.cast_add, Nat.cast_one] using hsum_ge
        have h3 : R < (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω := by
          rw [lt_inv_mul_iff₀ hsqrt_pos]
          nlinarith
        exact h3
      exact hξ_gt.trans_le (le_abs_self _)
    have hquarter : (4⁻¹ : ℝ≥0∞) ≤ P (A ∩ C) := by
      rw [hPAC, hPC]
      have hfour : (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := by
        have h22 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
        rw [h22, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      calc
        (4⁻¹ : ℝ≥0∞) = 2⁻¹ * 2⁻¹ := hfour
        _ ≤ P A * 2⁻¹ := mul_le_mul_of_nonneg_right hPA_ge (by positivity)
    have hlt_bad : (1 / 8 : ℝ≥0∞) < (4⁻¹ : ℝ≥0∞) := by norm_num
    exact not_lt.mpr hbound
      (hlt_bad.trans_le (hquarter.trans ((measure_mono hsub_AC).trans hcompl_ge)))

end HilbertSumTightness

end MeasureTheory

namespace ProbabilityTheory

section ProhorovHilbertGaussian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

/-- **Prohorov Gaussian weak-convergence theorem on separable real Hilbert spaces**: if a sequence
`μ : ℕ → ProbabilityMeasure H` is uniformly tight (`MeasureTheory.IsTightMeasureSet`) and for
every `t : H` the 1-dimensional inner-product pushforward `(μ n).map (fun x ↦ ⟪x, t⟫)` converges
weakly in `ProbabilityMeasure ℝ` to `(hilbertGaussian m C).map (fun x ↦ ⟪x, t⟫)`, then `μ n`
converges weakly in `ProbabilityMeasure H` to `hilbertGaussian m C`. -/
theorem tendsto_hilbertGaussian_of_isTightMeasureSet_of_tendsto_inner
    (m : H) (C : H →L[ℝ] H)
    {μ : ℕ → ProbabilityMeasure H}
    (htight : IsTightMeasureSet {((ν : ProbabilityMeasure H) : Measure H) | ν ∈ Set.range μ})
    (hinner : ∀ t : H, Tendsto
      (fun n : ℕ ↦ (μ n).map (fun x : H ↦ ⟪x, t⟫))
      atTop (𝓝 ((hilbertGaussian m C).toProbabilityMeasure.map (fun x : H ↦ ⟪x, t⟫)))) :
    Tendsto μ atTop (𝓝 (hilbertGaussian m C).toProbabilityMeasure) := by
  have hcomp : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet htight
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ν, _, sub, hsub_mono, hν⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (Set.mem_range_self (ns k))
  refine ⟨sub, ?_⟩
  suffices hν_eq : ν = (hilbertGaussian m C).toProbabilityMeasure from hν_eq ▸ hν
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  ext t
  let f : H → ℝ := fun x ↦ ⟪x, t⟫
  have hf_cont : Continuous f := continuous_id.inner continuous_const
  have hmap1 : Tendsto (fun k : ℕ ↦ (μ (ns (sub k))).map f) atTop (𝓝 (ν.map f)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hf_cont
  have hmap2 : Tendsto (fun k : ℕ ↦ (μ (ns (sub k))).map f) atTop
      (𝓝 ((hilbertGaussian m C).toProbabilityMeasure.map f)) :=
    (hinner t).comp (hns.comp hsub_mono.tendsto_atTop)
  have hmap_eq :
      (ν : Measure H).map f = ((hilbertGaussian m C).toProbabilityMeasure : Measure H).map f := by
    have hpm_eq := tendsto_nhds_unique hmap1 hmap2
    simpa [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure hpm_eq
  have hcf : ∀ (ρ : Measure H) [IsFiniteMeasure ρ],
      charFun ρ t = charFun (ρ.map f) 1 := by
    intro ρ _
    rw [charFun_apply, charFun_apply_real, integral_map hf_cont.aemeasurable (by fun_prop)]
    simp [f]
  rw [hcf (ν : Measure H), hcf ((hilbertGaussian m C).toProbabilityMeasure : Measure H), hmap_eq]

end ProhorovHilbertGaussian

end ProbabilityTheory
