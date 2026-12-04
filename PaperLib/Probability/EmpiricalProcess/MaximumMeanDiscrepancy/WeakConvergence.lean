module

public import PaperLib.Probability.EmpiricalProcess.MaximumMeanDiscrepancy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Metrization of Weak and Wasserstein Convergence via Maximum Mean Discrepancy

This module establishes the topological equivalence between Maximum Mean Discrepancy (MMD), weak
convergence of probability measures, and `p`-Wasserstein convergence on compact spaces:

- **Weak continuity of kernel mean embeddings**
  (`PaperLib.ProbabilityTheory.continuous_featureMeanEmbedding_probabilityMeasure`): on any compact
  space `X`, the map `μ ↦ featureMeanEmbedding Φ (μ : Measure X)` is norm-continuous with respect
  to the weak topology on `MeasureTheory.ProbabilityMeasure X` whenever `Φ : X → H` is continuous.
- **MMD metric space on probability measures** (`PaperLib.ProbabilityTheory.MMDProbabilitySpace`,
  `PaperLib.ProbabilityTheory.MMDProbabilitySpace.instPseudoMetricSpace`,
  `PaperLib.ProbabilityTheory.MMDProbabilitySpace.metricSpaceOfCharacteristic`): a dedicated
  wrapper around `MeasureTheory.ProbabilityMeasure X` equipped with `mmdDist Φ`, avoiding any
  topological instance diamond with weak convergence, forming a metric space whenever `Φ` is
  characteristic.
- **Homeomorphism with the weak topology**
  (`PaperLib.ProbabilityTheory.continuous_toMMDProbabilitySpace`,
  `PaperLib.ProbabilityTheory.probabilityMeasureHomeomorphMMD`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_iff_tendsto_probabilityMeasure`): on a compact Hausdorff
  Borel space, the identity map is a homeomorphism `ProbabilityMeasure X ≃ₜ MMDProbabilitySpace Φ`
  for every continuous characteristic feature map `Φ`, so `mmdDist Φ (μs i) μ → 0` if and only if
  `μs i → μ` weakly.
- **Equivalence with `p`-Wasserstein convergence**
  (`PaperLib.ProbabilityTheory.tendsto_wasserstein_iff_tendsto_probabilityMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_iff_tendsto_wasserstein`,
  `PaperLib.ProbabilityTheory.probabilityMeasureHomeomorphWasserstein`,
  `PaperLib.ProbabilityTheory.wassersteinHomeomorphMMD`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_scalarRKHS_iff_tendsto_wasserstein`): on a compact metric
  Borel space, for every `1 ≤ p < ∞`, `p`-Wasserstein convergence agrees with weak convergence and
  with MMD convergence for any continuous characteristic feature map (and in particular for any
  characteristic `ScalarRKHS` kernel), yielding `TauCeti.WassersteinSpace p X ≃ₜ
  MMDProbabilitySpace Φ`.

## Main definitions

- `PaperLib.ProbabilityTheory.MMDProbabilitySpace`,
  `PaperLib.ProbabilityTheory.MMDProbabilitySpace.metricSpaceOfCharacteristic`
- `PaperLib.ProbabilityTheory.probabilityMeasureHomeomorphMMD`,
  `PaperLib.ProbabilityTheory.probabilityMeasureHomeomorphWasserstein`,
  `PaperLib.ProbabilityTheory.wassersteinHomeomorphMMD`,
  `PaperLib.ProbabilityTheory.wassersteinUniformEquivMMD`,
  `PaperLib.ProbabilityTheory.wassersteinHomeomorphMMDScalarRKHS`

## Main results

- `PaperLib.ProbabilityTheory.continuous_featureMeanEmbedding_probabilityMeasure`
- `PaperLib.ProbabilityTheory.continuous_toMMDProbabilitySpace`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_iff_tendsto_probabilityMeasure`
- `PaperLib.ProbabilityTheory.tendsto_wasserstein_iff_tendsto_probabilityMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_iff_tendsto_wasserstein`,
  `PaperLib.ProbabilityTheory.mmdDist_le_mul_wassersteinEDist_one`,
  `PaperLib.ProbabilityTheory.mmdDist_le_mul_wassersteinEDist`
- `PaperLib.ProbabilityTheory.tendsto_mmd_scalarRKHS_iff_tendsto_probabilityMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_scalarRKHS_iff_tendsto_wasserstein`,
  `PaperLib.ProbabilityTheory.tendsto_mmd_scalarRKHS_iff_tendsto_wasserstein_of_universal`

## References

- A. Berlinet and C. Thomas-Agnan, *Reproducing Kernel Hilbert Spaces in Probability and
  Statistics*, Springer, 2004, DOI `10.1007/978-1-4419-9096-9`.
- P. Billingsley, *Convergence of Probability Measures*, Wiley, 1999,
  DOI `10.1002/9780470316962`.
- C. Villani, *Optimal Transport: Old and New*, Springer, 2008, DOI `10.1007/978-3-540-71050-9`.
- B. K. Sriperumbudur et al., *Hilbert Space Embeddings and Metrics on Probability Measures*,
  JMLR 11 (2010), 1517–1561.
- A. Gretton et al., *A kernel two-sample test*, JMLR 13 (2012), 723–773.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Weak continuity of kernel mean embeddings on compact spaces -/

/-- On a compact space `X`, the kernel mean embedding `μ ↦ ∫ x, Φ x ∂μ` is continuous from
`MeasureTheory.ProbabilityMeasure X` (equipped with the weak topology) into the Hilbert space
`H` whenever `Φ : X → H` is continuous. -/
theorem continuous_featureMeanEmbedding_probabilityMeasure
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) :
    Continuous (fun μ : ProbabilityMeasure X ↦ featureMeanEmbedding Φ (μ : Measure X)) := by
  rcases isEmpty_or_nonempty X with hX | _
  · rw [continuous_iff_continuousAt]
    intro μ
    exact False.elim (hX.false μ.nonempty.some)
  · rw [continuous_iff_continuousAt]
    intro μ₀
    change Tendsto (fun μ : ProbabilityMeasure X ↦ featureMeanEmbedding Φ (μ : Measure X))
      (𝓝 μ₀) (𝓝 (featureMeanEmbedding Φ (μ₀ : Measure X)))
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / 3
    have hδ : 0 < δ := by positivity
    let U : X → Set X := fun x ↦ {y : X | ‖Φ y - Φ x‖ < δ}
    have hU_open : ∀ x : X, IsOpen (U x) := fun x ↦
      isOpen_Iio.preimage (hΦ.sub continuous_const).norm
    have hU_cov : (Set.univ : Set X) ⊆ ⋃ x : X, U x := fun y _ ↦
      Set.mem_iUnion.mpr ⟨y, by simp [U, hδ]⟩
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
    let ψ : X → X → ℝ := fun x y ↦ max (δ - ‖Φ y - Φ x‖) 0
    let S : X → ℝ := fun y ↦ ∑ x ∈ t, ψ x y
    let χ : X → X → ℝ := fun x y ↦ ψ x y / S y
    have hψ_cont : ∀ x : X, Continuous (ψ x) := fun x ↦
      (continuous_const.sub (hΦ.sub continuous_const).norm).max continuous_const
    have hψ_nonneg : ∀ x y : X, 0 ≤ ψ x y := fun x y ↦ le_max_right _ _
    have hS_cont : Continuous S := by fun_prop
    have hS_pos : ∀ y : X, 0 < S y := by
      intro y
      have hy_mem : y ∈ ⋃ x ∈ t, U x := ht_cov (Set.mem_univ y)
      simp only [Set.mem_iUnion, exists_prop] at hy_mem
      obtain ⟨x, hx_t, hx_U⟩ := hy_mem
      have hx_pos : 0 < ψ x y := lt_max_of_lt_left (sub_pos.mpr hx_U)
      exact lt_of_lt_of_le hx_pos (Finset.single_le_sum (fun x' _ ↦ hψ_nonneg x' y) hx_t)
    have hχ_cont : ∀ x : X, Continuous (χ x) := fun x ↦
      (hψ_cont x).div hS_cont fun y ↦ (hS_pos y).ne'
    have hχ_nonneg : ∀ x y : X, 0 ≤ χ x y := fun x y ↦
      div_nonneg (hψ_nonneg x y) (hS_pos y).le
    have hχ_sum : ∀ y : X, ∑ x ∈ t, χ x y = 1 := by
      intro y
      simp only [χ, ← Finset.sum_div]
      exact div_self (hS_pos y).ne'
    have hχ_mul_le : ∀ x y : X, χ x y * ‖Φ y - Φ x‖ ≤ χ x y * δ := by
      intro x y
      by_cases hy : ‖Φ y - Φ x‖ ≤ δ
      · exact mul_le_mul_of_nonneg_left hy (hχ_nonneg x y)
      · push Not at hy
        have hψ0 : ψ x y = 0 := max_eq_right (sub_nonpos.mpr hy.le)
        simp [χ, hψ0]
    have h_ptwise : ∀ y : X, ‖Φ y - ∑ x ∈ t, χ x y • Φ x‖ ≤ δ := by
      intro y
      have hΦy : Φ y = ∑ x ∈ t, χ x y • Φ y := by
        rw [← Finset.sum_smul, hχ_sum y, one_smul]
      rw [hΦy, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      calc ‖∑ x ∈ t, χ x y • (Φ y - Φ x)‖
          ≤ ∑ x ∈ t, ‖χ x y • (Φ y - Φ x)‖ := norm_sum_le t _
        _ = ∑ x ∈ t, χ x y * ‖Φ y - Φ x‖ := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (hχ_nonneg x y)]
        _ ≤ ∑ x ∈ t, χ x y * δ := Finset.sum_le_sum fun x _ ↦ hχ_mul_le x y
        _ = δ := by rw [← Finset.sum_mul, hχ_sum y, one_mul]
    let approx : ProbabilityMeasure X → H := fun μ ↦
      ∑ x ∈ t, (∫ y, χ x y ∂(μ : Measure X)) • Φ x
    have h_approx_bound : ∀ μ : ProbabilityMeasure X,
        ‖featureMeanEmbedding Φ (μ : Measure X) - approx μ‖ ≤ δ := by
      intro μ
      rw [featureMeanEmbedding_def]
      have hint_Φ : Integrable Φ (μ : Measure X) :=
        integrable_of_continuous_of_compactSpace hΦ (μ : Measure X)
      have hint_term : ∀ x ∈ t, Integrable (fun y ↦ χ x y • Φ x) (μ : Measure X) :=
        fun x _ ↦ integrable_of_continuous_of_compactSpace
          ((hχ_cont x).smul continuous_const) (μ : Measure X)
      have h_sum_int : approx μ = ∫ y, (∑ x ∈ t, χ x y • Φ x) ∂(μ : Measure X) := by
        rw [integral_finsetSum t hint_term]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact (integral_smul_const (χ x) (Φ x)).symm
      rw [h_sum_int, ← integral_sub hint_Φ (integrable_finsetSum t hint_term)]
      have h_norm_int : Integrable (fun y ↦ ‖Φ y - ∑ x ∈ t, χ x y • Φ x‖) (μ : Measure X) :=
        (hint_Φ.sub (integrable_finsetSum t hint_term)).norm
      calc ‖∫ y, (Φ y - ∑ x ∈ t, χ x y • Φ x) ∂(μ : Measure X)‖
          ≤ ∫ y, ‖Φ y - ∑ x ∈ t, χ x y • Φ x‖ ∂(μ : Measure X) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : X, δ ∂(μ : Measure X) :=
            integral_mono h_norm_int (integrable_const δ) h_ptwise
        _ = δ := by simp
    have h_approx_cont : Continuous approx := by
      have h_term_cont : ∀ x ∈ t, Continuous (fun μ : ProbabilityMeasure X ↦
          (∫ y, χ x y ∂(μ : Measure X)) • Φ x) := fun x _ ↦
        (ProbabilityMeasure.continuous_integral_continuousMap
          (⟨χ x, hχ_cont x⟩ : C(X, ℝ))).smul continuous_const
      fun_prop
    have h_near : ∀ᶠ μ in 𝓝 μ₀, dist (approx μ) (approx μ₀) < δ :=
      Metric.tendsto_nhds.mp h_approx_cont.continuousAt δ hδ
    filter_upwards [h_near] with μ hμ
    rw [dist_eq_norm] at hμ ⊢
    have h1 := norm_add_le (featureMeanEmbedding Φ (μ : Measure X) - approx μ)
      (approx μ - approx μ₀)
    have h2 := norm_add_le
      ((featureMeanEmbedding Φ (μ : Measure X) - approx μ) + (approx μ - approx μ₀))
      (approx μ₀ - featureMeanEmbedding Φ (μ₀ : Measure X))
    have h_split :
        featureMeanEmbedding Φ (μ : Measure X) - featureMeanEmbedding Φ (μ₀ : Measure X) =
          (featureMeanEmbedding Φ (μ : Measure X) - approx μ) + (approx μ - approx μ₀) +
            (approx μ₀ - featureMeanEmbedding Φ (μ₀ : Measure X)) := by
      abel
    have h0 : ‖approx μ₀ - featureMeanEmbedding Φ (μ₀ : Measure X)‖ ≤ δ := by
      rw [norm_sub_rev]
      exact h_approx_bound μ₀
    have h_mu := h_approx_bound μ
    rw [h_split]
    dsimp only [δ] at h1 h2 h0 h_mu hμ ⊢
    linarith

/-! ### MMD metric space on probability measures and weak topology homeomorphism -/

/-- Wrapper around `MeasureTheory.ProbabilityMeasure X` equipped with the Maximum Mean
Discrepancy (MMD) pseudometric induced by a Hilbert-space feature map `Φ : X → H`.

Keeping this as a dedicated one-field structure avoids any `TopologicalSpace` instance diamond
with the weak convergence topology on `MeasureTheory.ProbabilityMeasure X`. -/
structure MMDProbabilitySpace {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Φ : X → H) where
  /-- Underlying probability measure on `X`. -/
  toProbabilityMeasure : ProbabilityMeasure X

namespace MMDProbabilitySpace

section Basic

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coercion from `MMDProbabilitySpace Φ` to `MeasureTheory.ProbabilityMeasure X`. -/
@[expose, coe]
def coe {Φ : X → H} (μ : MMDProbabilitySpace Φ) : ProbabilityMeasure X :=
  μ.toProbabilityMeasure

instance instCoeOutProbabilityMeasure (Φ : X → H) :
    CoeOut (MMDProbabilitySpace Φ) (ProbabilityMeasure X) :=
  ⟨coe⟩

/-- Two elements of `MMDProbabilitySpace Φ` are equal when their underlying probability measures
agree. -/
@[ext]
theorem ext {Φ : X → H} {μ ν : MMDProbabilitySpace Φ}
    (h : (μ : ProbabilityMeasure X) = (ν : ProbabilityMeasure X)) : μ = ν := by
  cases μ
  cases ν
  congr

@[simp, grind =]
theorem toProbabilityMeasure_eq_coe {Φ : X → H} (μ : MMDProbabilitySpace Φ) :
    μ.toProbabilityMeasure = (μ : ProbabilityMeasure X) :=
  rfl

@[simp, grind =]
theorem coe_mk {Φ : X → H} (μ : ProbabilityMeasure X) :
    ((mk μ : MMDProbabilitySpace Φ) : ProbabilityMeasure X) = μ :=
  rfl

@[simp, grind =]
theorem mk_coe {Φ : X → H} (μ : MMDProbabilitySpace Φ) :
    mk (μ : ProbabilityMeasure X) = μ :=
  rfl

/-- Coercion from `MMDProbabilitySpace Φ` to `MeasureTheory.ProbabilityMeasure X` is
injective. -/
theorem coe_injective (Φ : X → H) :
    Function.Injective (coe : MMDProbabilitySpace Φ → ProbabilityMeasure X) :=
  fun _ _ h ↦ ext h

/-- Two elements of `MMDProbabilitySpace Φ` are equal when their underlying measures agree. -/
theorem ext_measure {Φ : X → H} {μ ν : MMDProbabilitySpace Φ}
    (h : ((μ : ProbabilityMeasure X) : Measure X) = ((ν : ProbabilityMeasure X) : Measure X)) :
    μ = ν :=
  ext (ProbabilityMeasure.toMeasure_injective h)

end Basic

section Metric

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The MMD pseudometric on `MMDProbabilitySpace Φ`, with distance
`dist μ ν = mmdDist Φ (μ : Measure X) (ν : Measure X)`. -/
instance instPseudoMetricSpace (Φ : X → H) : PseudoMetricSpace (MMDProbabilitySpace Φ) where
  dist μ ν := mmdDist Φ (μ : Measure X) (ν : Measure X)
  dist_self μ := mmdDist_self Φ (μ : Measure X)
  dist_comm μ ν := mmdDist_comm Φ (μ : Measure X) (ν : Measure X)
  dist_triangle μ ν ρ := mmdDist_triangle Φ (μ : Measure X) (ν : Measure X) (ρ : Measure X)

/-- Distance on `MMDProbabilitySpace Φ` in terms of `PaperLib.ProbabilityTheory.mmdDist`. -/
@[grind =]
theorem dist_def {Φ : X → H} (μ ν : MMDProbabilitySpace Φ) :
    dist μ ν = mmdDist Φ (μ : Measure X) (ν : Measure X) := by
  rfl

/-- Extended distance on `MMDProbabilitySpace Φ` in terms of
`PaperLib.ProbabilityTheory.mmdDist`. -/
@[grind =]
theorem edist_def {Φ : X → H} (μ ν : MMDProbabilitySpace Φ) :
    edist μ ν = ENNReal.ofReal (mmdDist Φ (μ : Measure X) (ν : Measure X)) := by
  rw [edist_dist, dist_def]

/-- When `Φ : X → H` is characteristic, `MMDProbabilitySpace Φ` is a metric space. -/
@[expose, instance_reducible]
def metricSpaceOfCharacteristic {Φ : X → H} (hchar : IsCharacteristicFeatureMap Φ) :
    MetricSpace (MMDProbabilitySpace Φ) where
  toPseudoMetricSpace := instPseudoMetricSpace Φ
  eq_of_dist_eq_zero {μ ν} h := by
    ext1
    exact (hchar.mmdDist_eq_zero_iff _ _).mp h

/-- Metric space instance on `MMDProbabilitySpace Φ` when `Fact (IsCharacteristicFeatureMap Φ)`
is available. -/
instance instMetricSpace (Φ : X → H) [Fact (IsCharacteristicFeatureMap Φ)] :
    MetricSpace (MMDProbabilitySpace Φ) :=
  metricSpaceOfCharacteristic Fact.out

end Metric

end MMDProbabilitySpace

/-- When `X` is compact and `Φ : X → H` is continuous, the canonical map
`MMDProbabilitySpace.mk : ProbabilityMeasure X → MMDProbabilitySpace Φ` is continuous from the
weak topology to the MMD topology. -/
theorem continuous_toMMDProbabilitySpace
    {X H : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) :
    Continuous (MMDProbabilitySpace.mk : ProbabilityMeasure X → MMDProbabilitySpace Φ) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  change Tendsto (MMDProbabilitySpace.mk : ProbabilityMeasure X → MMDProbabilitySpace Φ)
    (𝓝 μ₀) (𝓝 (MMDProbabilitySpace.mk μ₀))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont := Metric.tendsto_nhds.mp
    ((continuous_featureMeanEmbedding_probabilityMeasure hΦ).continuousAt (x := μ₀)) ε hε
  filter_upwards [hcont] with μ hμ
  rw [MMDProbabilitySpace.dist_def, MMDProbabilitySpace.coe_mk, MMDProbabilitySpace.coe_mk,
    mmdDist_def, ← dist_eq_norm]
  exact hμ

/-- On a compact Hausdorff Borel space `X`, for any continuous characteristic feature map
`Φ : X → H`, the canonical map `μ ↦ MMDProbabilitySpace.mk μ` is a homeomorphism between
`MeasureTheory.ProbabilityMeasure X` (with the weak topology) and `MMDProbabilitySpace Φ`. -/
def probabilityMeasureHomeomorphMMD
    {X H : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ) :
    ProbabilityMeasure X ≃ₜ MMDProbabilitySpace Φ where
  toFun := MMDProbabilitySpace.mk
  invFun := MMDProbabilitySpace.coe
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toMMDProbabilitySpace hΦ
  continuous_invFun := by
    let _ : MetricSpace (MMDProbabilitySpace Φ) :=
      MMDProbabilitySpace.metricSpaceOfCharacteristic hchar
    let e : ProbabilityMeasure X ≃ MMDProbabilitySpace Φ :=
      { toFun := MMDProbabilitySpace.mk
        invFun := MMDProbabilitySpace.coe
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (continuous_toMMDProbabilitySpace hΦ).homeoOfEquivCompactToT2 (f := e) |>.continuous_symm

@[simp, grind =]
theorem probabilityMeasureHomeomorphMMD_apply
    {X H : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    (μ : ProbabilityMeasure X) :
    probabilityMeasureHomeomorphMMD hΦ hchar μ = MMDProbabilitySpace.mk μ := by
  rfl

@[simp, grind =]
theorem probabilityMeasureHomeomorphMMD_symm_apply
    {X H : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    (μ : MMDProbabilitySpace Φ) :
    (probabilityMeasureHomeomorphMMD hΦ hchar).symm μ = (μ : ProbabilityMeasure X) := by
  rfl

/-- On a compact Hausdorff Borel space `X`, for any continuous characteristic feature map
`Φ : X → H`, Maximum Mean Discrepancy metrizes weak convergence of probability measures along
arbitrary filters: `mmdDist Φ (μs i) μ → 0` if and only if `μs i → μ` weakly. -/
theorem tendsto_mmd_iff_tendsto_probabilityMeasure
    {X H : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ mmdDist Φ (μs i : Measure X) (μ : Measure X)) l (𝓝 0) ↔
      Tendsto μs l (𝓝 μ) := by
  let h := probabilityMeasureHomeomorphMMD hΦ hchar
  have h_ind := (h.isInducing.tendsto_nhds_iff (f := μs) (l := l) (y := μ)).symm
  simp only [Function.comp_def] at h_ind
  rw [h_ind.symm, tendsto_iff_dist_tendsto_zero (f := fun x ↦ h (μs x)) (a := h μ)]
  rfl

/-! ### Equivalence with `p`-Wasserstein convergence (`1 ≤ p < ∞`) on compact metric spaces -/

/-- On a compact metric Borel space `X`, for every `1 ≤ p < ∞`, convergence in `p`-Wasserstein
extended distance `TauCeti.wassersteinEDist p (μs i) μ → 0` is equivalent to weak convergence
`μs i → μ` along any filter. -/
theorem tendsto_wasserstein_iff_tendsto_probabilityMeasure
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X)) l (𝓝 0) ↔
      Tendsto μs l (𝓝 μ) := by
  constructor
  · intro hW
    have hLP : Tendsto (fun i ↦ LevyProkhorov.ofMeasure (μs i)) l
        (𝓝 (LevyProkhorov.ofMeasure μ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 2)
      have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hε)
      have hδsq_pos : 0 < δ * δ := ENNReal.mul_pos hδ_pos.ne' hδ_pos.ne'
      filter_upwards [hW.eventually (gt_mem_nhds hδsq_pos)] with i hi
      have hbound : levyProkhorovEDist (μs i : Measure X) (μ : Measure X) ≤ δ :=
        TauCeti.levyProkhorovEDist_le_of_wassersteinEDist_lt_mul_self measurable_edist hp1 hi
      rw [LevyProkhorov.dist_probabilityMeasure_def, levyProkhorovDist]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_lt ?_
      rw [ENNReal.toReal_ofReal (half_pos hε).le]
      exact half_lt_self hε
    exact (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp hLP
  · intro hμ
    let D : ℝ := Metric.diam (Set.univ : Set X) + 1
    have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := (Set.univ : Set X))]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hp1_real : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
    have hp_pos : 0 < p.toReal := by linarith
    have h_dist_le_D : ∀ z : X × X, dist z.1 z.2 ≤ D := by
      intro z
      have hd : dist z.1 z.2 ≤ Metric.diam (Set.univ : Set X) :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ z.1) (Set.mem_univ z.2)
      linarith
    have h_edist_le : ∀ z : X × X, edist z.1 z.2 ≤ ENNReal.ofReal D := by
      intro z
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (h_dist_le_D z)
    have h_min_eq : ∀ z : X × X, ENNReal.ofReal (min (dist z.1 z.2) (2 * D)) = edist z.1 z.2 := by
      intro z
      rw [edist_dist, min_eq_left (by linarith [h_dist_le_D z])]
    let C : ℝ≥0∞ := ENNReal.ofReal D ^ (p.toReal - 1)
    have hC_ne_zero : C ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hD_pos) ENNReal.ofReal_ne_top).ne'
    have hC_ne_top : C ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1_real) ENNReal.ofReal_ne_top
    have h_rpow_le : ∀ z : X × X, edist z.1 z.2 ^ p.toReal ≤ C * edist z.1 z.2 := by
      intro z
      by_cases hz : edist z.1 z.2 = 0
      · simp [hz, hp_pos]
      · have hz_top : edist z.1 z.2 ≠ ∞ := edist_ne_top z.1 z.2
        have h_exp : p.toReal = (p.toReal - 1) + 1 := by ring
        nth_rw 1 [h_exp]
        rw [ENNReal.rpow_add (p.toReal - 1) 1 hz hz_top, ENNReal.rpow_one]
        gcongr
        exact ENNReal.rpow_le_rpow (h_edist_le z) (sub_nonneg.mpr hp1_real)
    have h_tc_le : ∀ i : ι,
        TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X) ^ p.toReal ≤
          C * TauCeti.transportCost
            (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * D)))
            (μs i : Measure X) (μ : Measure X) := by
      intro i
      rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hptop]
      calc TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal)
              (μs i : Measure X) (μ : Measure X)
          ≤ TauCeti.transportCost (fun z : X × X ↦ C * edist z.1 z.2)
              (μs i : Measure X) (μ : Measure X) :=
            TauCeti.transportCost_mono h_rpow_le
        _ = C * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2)
              (μs i : Measure X) (μ : Measure X) :=
            TauCeti.transportCost_const_mul hC_ne_zero hC_ne_top
        _ = C * TauCeti.transportCost
              (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * D)))
              (μs i : Measure X) (μ : Measure X) := by
            simp_rw [h_min_eq]
    have h_tc_tendsto : Tendsto
        (fun i ↦ TauCeti.transportCost
          (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * D)))
          (μs i : Measure X) (μ : Measure X)) l (𝓝 0) :=
      (TauCeti.tendsto_probabilityMeasure_iff_transportCost_truncated_dist hD_pos).mp hμ
    have h_mul_tendsto : Tendsto
        (fun i ↦ C * TauCeti.transportCost
          (fun z : X × X ↦ ENNReal.ofReal (min (dist z.1 z.2) (2 * D)))
          (μs i : Measure X) (μ : Measure X)) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h_tc_tendsto (Or.inr hC_ne_top)
    have h_pow_tendsto : Tendsto
        (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X) ^ p.toReal)
        l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
        h_mul_tendsto (fun _ ↦ bot_le) h_tc_le
    have h_root_tendsto : Tendsto (fun t : ℝ≥0∞ ↦ t ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
      simpa [ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)] using
        (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
    have h_eq : (fun i ↦
        (TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X) ^ p.toReal) ^
          (1 / p.toReal)) =
        fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X) := by
      ext i
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    rw [← h_eq]
    exact h_root_tendsto.comp h_pow_tendsto

/-- On a compact metric Borel space `X`, for every `1 ≤ p < ∞` and any continuous characteristic
feature map `Φ : X → H`, convergence in MMD (`mmdDist Φ (μs i) μ → 0`) is equivalent to
convergence in `p`-Wasserstein extended distance (`TauCeti.wassersteinEDist p (μs i) μ → 0`). -/
theorem tendsto_mmd_iff_tendsto_wasserstein
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ mmdDist Φ (μs i : Measure X) (μ : Measure X)) l (𝓝 0) ↔
      Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X))
        l (𝓝 0) :=
  (tendsto_mmd_iff_tendsto_probabilityMeasure hΦ hchar).trans
    (tendsto_wasserstein_iff_tendsto_probabilityMeasure hp1 hptop).symm

/-- Every probability measure on a compact metric Borel space has finite `p`-moment. -/
theorem hasFiniteMoment_of_compactSpace
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (μ : ProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p (μ : Measure X) :=
  TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (ProbabilityMeasure.nonempty μ).some
    isCompact_univ.isBounded (.of_forall fun _ ↦ Set.mem_univ _)

/-- On a compact metric Borel space `X`, for every `1 ≤ p < ∞`, the canonical identification
between `MeasureTheory.ProbabilityMeasure X` (with the weak topology) and
`TauCeti.WassersteinSpace p X` is a homeomorphism. -/
def probabilityMeasureHomeomorphWasserstein
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    ProbabilityMeasure X ≃ₜ TauCeti.WassersteinSpace p X where
  toFun μ := TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace μ)
  invFun := TauCeti.WassersteinSpace.toProbabilityMeasure
  left_inv _ := TauCeti.WassersteinSpace.coe_mk _ _
  right_inv _ := TauCeti.WassersteinSpace.ext (TauCeti.WassersteinSpace.coe_mk _ _)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro μ₀
    change Tendsto
      (fun μ : ProbabilityMeasure X ↦
        TauCeti.WassersteinSpace.mk μ (hasFiniteMoment_of_compactSpace μ))
      (𝓝 μ₀) (𝓝 (TauCeti.WassersteinSpace.mk μ₀ (hasFiniteMoment_of_compactSpace μ₀)))
    rw [tendsto_iff_dist_tendsto_zero]
    have h_wass : Tendsto
        (fun μ : ProbabilityMeasure X ↦
          TauCeti.wassersteinEDist p (μ : Measure X) (μ₀ : Measure X))
        (𝓝 μ₀) (𝓝 0) :=
      (tendsto_wasserstein_iff_tendsto_probabilityMeasure Fact.out hptop).mpr
        continuous_id.continuousAt
    have h_toReal : Tendsto
        (fun μ : ProbabilityMeasure X ↦
          (TauCeti.wassersteinEDist p (μ : Measure X) (μ₀ : Measure X)).toReal)
        (𝓝 μ₀) (𝓝 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_wass
    simpa [TauCeti.WassersteinSpace.dist_def] using h_toReal
  continuous_invFun := by exact TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

@[simp, grind =]
theorem probabilityMeasureHomeomorphWasserstein_apply
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) (μ : ProbabilityMeasure X) :
    (probabilityMeasureHomeomorphWasserstein hptop μ : ProbabilityMeasure X) = μ :=
  TauCeti.WassersteinSpace.coe_mk _ _

@[simp, grind =]
theorem probabilityMeasureHomeomorphWasserstein_symm_apply
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤) (μ : TauCeti.WassersteinSpace p X) :
    (probabilityMeasureHomeomorphWasserstein hptop).symm μ = (μ : ProbabilityMeasure X) := by
  rfl

/-- On a compact metric Borel space `X`, for every `1 ≤ p < ∞` and any continuous characteristic
feature map `Φ : X → H`, the `p`-Wasserstein space `TauCeti.WassersteinSpace p X` and
`MMDProbabilitySpace Φ` are canonically homeomorphic. -/
def wassersteinHomeomorphMMD
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ) :
    TauCeti.WassersteinSpace p X ≃ₜ MMDProbabilitySpace Φ :=
  (probabilityMeasureHomeomorphWasserstein hptop).symm.trans
    (probabilityMeasureHomeomorphMMD hΦ hchar)

@[simp, grind =]
theorem wassersteinHomeomorphMMD_apply
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    (μ : TauCeti.WassersteinSpace p X) :
    wassersteinHomeomorphMMD hptop hΦ hchar μ =
      MMDProbabilitySpace.mk (μ : ProbabilityMeasure X) := by
  rfl

@[simp, grind =]
theorem wassersteinHomeomorphMMD_symm_apply
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    (μ : MMDProbabilitySpace Φ) :
    ((wassersteinHomeomorphMMD hptop hΦ hchar).symm μ : ProbabilityMeasure X) =
      (μ : ProbabilityMeasure X) :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- On a compact metric Borel space `X`, for every `1 ≤ p < ∞` and any continuous characteristic
feature map `Φ : X → H`, the canonical homeomorphism between `TauCeti.WassersteinSpace p X` and
`MMDProbabilitySpace Φ` is a uniform equivalence. -/
def wassersteinUniformEquivMMD
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ) :
    TauCeti.WassersteinSpace p X ≃ᵤ MMDProbabilitySpace Φ where
  toEquiv := (wassersteinHomeomorphMMD hptop hΦ hchar).toEquiv
  uniformContinuous_toFun := by
    have hcomp : CompactSpace (TauCeti.WassersteinSpace p X) :=
      (probabilityMeasureHomeomorphWasserstein hptop).compactSpace
    exact CompactSpace.uniformContinuous_of_continuous
      (wassersteinHomeomorphMMD hptop hΦ hchar).continuous
  uniformContinuous_invFun := by
    have hcomp : CompactSpace (MMDProbabilitySpace Φ) :=
      (probabilityMeasureHomeomorphMMD hΦ hchar).compactSpace
    exact CompactSpace.uniformContinuous_of_continuous
      (wassersteinHomeomorphMMD hptop hΦ hchar).symm.continuous

@[simp, grind =]
theorem wassersteinUniformEquivMMD_apply
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    (μ : TauCeti.WassersteinSpace p X) :
    wassersteinUniformEquivMMD hptop hΦ hchar μ =
      MMDProbabilitySpace.mk (μ : ProbabilityMeasure X) := by
  rfl

@[simp, grind =]
theorem wassersteinUniformEquivMMD_symm_apply
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {Φ : X → H} (hΦ : Continuous Φ) (hchar : IsCharacteristicFeatureMap Φ)
    (μ : MMDProbabilitySpace Φ) :
    ((wassersteinUniformEquivMMD hptop hΦ hchar).symm μ : ProbabilityMeasure X) =
      (μ : ProbabilityMeasure X) :=
  TauCeti.WassersteinSpace.coe_mk _ _

/-- If `Φ : X → H` is `L`-Lipschitz on a compact metric Borel space `X`, then the Maximum Mean
Discrepancy between any two probability measures is bounded by `L` times their `1`-Wasserstein
distance. -/
theorem mmdDist_le_mul_wassersteinEDist_one
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Φ : X → H} {L : ℝ≥0} (hΦ : LipschitzWith L Φ) (μ ν : ProbabilityMeasure X) :
    mmdDist Φ (μ : Measure X) (ν : Measure X) ≤
      (L : ℝ) * (TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X)).toReal := by
  have hμ : Integrable Φ (μ : Measure X) :=
    integrable_of_continuous_of_compactSpace hΦ.continuous _
  have hν : Integrable Φ (ν : Measure X) :=
    integrable_of_continuous_of_compactSpace hΦ.continuous _
  rw [mmdDist_eq_sSup_integral_sub hμ hν]
  refine csSup_le ⟨0, ⟨0, by simp⟩⟩ ?_
  rintro r ⟨g, hg_norm, rfl⟩
  have hg_lip : LipschitzWith L (fun x ↦ g x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, FeatureRKHS.coe_apply, FeatureRKHS.coe_apply, ← inner_sub_right]
    calc |⟪(g : H), Φ x - Φ y⟫_ℝ|
        = ‖⟪(g : H), Φ x - Φ y⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(g : H)‖ * ‖Φ x - Φ y‖ := norm_inner_le_norm _ _
      _ = ‖g‖ * dist (Φ x) (Φ y) := by rw [FeatureRKHS.norm_coe, dist_eq_norm]
      _ ≤ 1 * ((L : ℝ) * dist x y) :=
          mul_le_mul hg_norm (hΦ.dist_le_mul x y) dist_nonneg zero_le_one
      _ = (L : ℝ) * dist x y := one_mul _
  by_cases hL : L = 0
  · subst hL
    have hconst : ∀ x y : X, g x = g y := fun x y ↦ by
      simpa using hg_lip.dist_le_mul x y
    let x₀ : X := μ.nonempty.some
    have h1 : ∫ x, g x ∂(μ : Measure X) = g x₀ := by
      simp_rw [hconst _ x₀]
      simp
    have h2 : ∫ x, g x ∂(ν : Measure X) = g x₀ := by
      simp_rw [hconst _ x₀]
      simp
    rw [h1, h2, sub_self]
    simp
  · have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hL)
    let f : X → ℝ := fun x ↦ (L : ℝ)⁻¹ * g x
    have hf_lip : LipschitzWith 1 f := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      exact (inv_mul_le_iff₀ hL_pos).mpr (by simpa [Real.dist_eq] using hg_lip.dist_le_mul x y)
    have hf_int_μ : Integrable f (μ : Measure X) :=
      ((ContinuousMap.equivBoundedOfCompact X ℝ)
        ⟨f, hf_lip.continuous⟩).integrable _
    have hf_int_ν : Integrable f (ν : Measure X) :=
      ((ContinuousMap.equivBoundedOfCompact X ℝ)
        ⟨f, hf_lip.continuous⟩).integrable _
    have hKR := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hf_lip hf_int_μ hf_int_ν
    have hW_ne_top : TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X) ≠ ∞ := by
      let μ' := TauCeti.WassersteinSpace.mk (p := 1) μ (hasFiniteMoment_of_compactSpace μ)
      let ν' := TauCeti.WassersteinSpace.mk (p := 1) ν (hasFiniteMoment_of_compactSpace ν)
      have h := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ' ν'
      simpa [μ', ν'] using h
    have hKR_real : ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) ≤
        (TauCeti.wassersteinEDist 1 (μ : Measure X) (ν : Measure X)).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp hKR
    have h_eq : ∫ x, f x ∂(μ : Measure X) - ∫ x, f x ∂(ν : Measure X) =
        (L : ℝ)⁻¹ * (∫ x, g x ∂(μ : Measure X) - ∫ x, g x ∂(ν : Measure X)) := by
      simp only [f, integral_const_mul]
      ring
    rw [h_eq, inv_mul_le_iff₀ hL_pos] at hKR_real
    exact hKR_real

/-- If `Φ : X → H` is `L`-Lipschitz on a compact metric Borel space `X`, then for any
`1 ≤ p`, the Maximum Mean Discrepancy between any two probability measures is bounded by `L`
times their `p`-Wasserstein distance. -/
theorem mmdDist_le_mul_wassersteinEDist
    {X H : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Φ : X → H} {L : ℝ≥0} (hΦ : LipschitzWith L Φ) (μ ν : ProbabilityMeasure X) :
    mmdDist Φ (μ : Measure X) (ν : Measure X) ≤
      (L : ℝ) * (TauCeti.wassersteinEDist p (μ : Measure X) (ν : Measure X)).toReal := by
  refine (mmdDist_le_mul_wassersteinEDist_one hΦ μ ν).trans ?_
  let μ' := TauCeti.WassersteinSpace.mk (p := p) μ (hasFiniteMoment_of_compactSpace μ)
  let ν' := TauCeti.WassersteinSpace.mk (p := p) ν (hasFiniteMoment_of_compactSpace ν)
  have hW_ne_top : TauCeti.wassersteinEDist p (μ : Measure X) (ν : Measure X) ≠ ∞ := by
    have h := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ' ν'
    simpa [μ', ν'] using h
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hW_ne_top
      (TauCeti.wassersteinEDist_mono_exponent hp1 (μ : Measure X) (ν : Measure X)))
    L.coe_nonneg

/-- Scalar-RKHS specialization of
`PaperLib.ProbabilityTheory.tendsto_mmd_iff_tendsto_probabilityMeasure` for any continuous
positive semidefinite kernel `k : X → X → ℝ` whose canonical feature map is characteristic. -/
theorem tendsto_mmd_scalarRKHS_iff_tendsto_probabilityMeasure
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {k : X → X → ℝ} (hk : IsPSDContinuousKernel k)
    (hchar : IsCharacteristicFeatureMap (ScalarRKHS.featureMap hk))
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ mmdDist (ScalarRKHS.featureMap hk) (μs i : Measure X) (μ : Measure X))
      l (𝓝 0) ↔
      Tendsto μs l (𝓝 μ) :=
  tendsto_mmd_iff_tendsto_probabilityMeasure (ScalarRKHS.continuous_featureMap hk) hchar

/-- Scalar-RKHS specialization of `PaperLib.ProbabilityTheory.tendsto_mmd_iff_tendsto_wasserstein`
for any continuous positive semidefinite kernel `k : X → X → ℝ` whose canonical feature map is
characteristic, and any `1 ≤ p < ∞`. -/
theorem tendsto_mmd_scalarRKHS_iff_tendsto_wasserstein
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {k : X → X → ℝ} (hk : IsPSDContinuousKernel k)
    (hchar : IsCharacteristicFeatureMap (ScalarRKHS.featureMap hk))
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ mmdDist (ScalarRKHS.featureMap hk) (μs i : Measure X) (μ : Measure X))
      l (𝓝 0) ↔
      Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X))
        l (𝓝 0) :=
  tendsto_mmd_iff_tendsto_wasserstein hp1 hptop (ScalarRKHS.continuous_featureMap hk) hchar

/-- Scalar-RKHS equivalence between MMD convergence and `p`-Wasserstein convergence (`1 ≤ p < ∞`)
for any continuous positive semidefinite kernel `k : X → X → ℝ` whose canonical feature map is
universal on a compact metric Borel space. -/
theorem tendsto_mmd_scalarRKHS_iff_tendsto_wasserstein_of_universal
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {k : X → X → ℝ} (hk : IsPSDContinuousKernel k)
    (huniv : IsUniversalFeatureMap (ScalarRKHS.featureMap hk) (ScalarRKHS.continuous_featureMap hk))
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto (fun i ↦ mmdDist (ScalarRKHS.featureMap hk) (μs i : Measure X) (μ : Measure X))
      l (𝓝 0) ↔
      Tendsto (fun i ↦ TauCeti.wassersteinEDist p (μs i : Measure X) (μ : Measure X))
        l (𝓝 0) :=
  tendsto_mmd_scalarRKHS_iff_tendsto_wasserstein hp1 hptop hk huniv.isCharacteristicFeatureMap

/-- Scalar-RKHS homeomorphism between `TauCeti.WassersteinSpace p X` (`1 ≤ p < ∞`) and
`MMDProbabilitySpace (ScalarRKHS.featureMap hk)` on a compact metric Borel space. -/
def wassersteinHomeomorphMMDScalarRKHS
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {k : X → X → ℝ} (hk : IsPSDContinuousKernel k)
    (hchar : IsCharacteristicFeatureMap (ScalarRKHS.featureMap hk)) :
    TauCeti.WassersteinSpace p X ≃ₜ MMDProbabilitySpace (ScalarRKHS.featureMap hk) :=
  wassersteinHomeomorphMMD hptop (ScalarRKHS.continuous_featureMap hk) hchar

/-! ### Benchmark instantiation on `Bool` -/

/-- The orthogonal one-hot feature map on `Bool` supplies a `Fact` witness of
characteristicness, equipping `MMDProbabilitySpace boolOrthFeatureMap` with a genuine `MetricSpace`
structure. -/
local instance instFactCharacteristic_boolOrthFeatureMap :
    Fact (IsCharacteristicFeatureMap boolOrthFeatureMap) :=
  ⟨boolOrthFeatureMap_universal_and_characteristic.2⟩

/-- Canonical weak-topology homeomorphism `ProbabilityMeasure Bool ≃ₜ MMDProbabilitySpace
boolOrthFeatureMap` for the orthogonal one-hot feature map on `Bool`. -/
def boolOrthProbabilityMeasureHomeomorphMMD :
    ProbabilityMeasure Bool ≃ₜ MMDProbabilitySpace boolOrthFeatureMap :=
  probabilityMeasureHomeomorphMMD continuous_of_discreteTopology
    boolOrthFeatureMap_universal_and_characteristic.2

end PaperLib.ProbabilityTheory

end
