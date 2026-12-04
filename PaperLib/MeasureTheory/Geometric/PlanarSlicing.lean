module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import PaperLib.MeasureTheory.Geometric.MeasureDimension
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg

/-!
# Planar Slicing, Product Frostman Measures, Exact Dimensionality, and $L \log^\kappa L$ Density

This module provides reusable tools in geometric measure theory under standard Lean axioms:

1. **Mattila slicing upper bound**: integral and $\mathcal{L}^1$-almost-everywhere fiber Hausdorff
   measure and dimension upper bounds for Lipschitz maps $f : X \to \mathbb{R}$, deduced from
   Eilenberg's coarea inequality (`TauCeti.MeasureTheory.Function.Coarea.Eilenberg`).
2. **Product Frostman and finite Riesz energy**: product ball-growth bounds on $X \times Y$
   (`Prod` sup metric) and uniform finite Riesz $t$-energy bounds for $0 < t < s$ from an
   $s$-dimensional ball-growth bound.
3. **Exact dimensionality and nested-set criterion**: `MeasureTheory.IsExactDimensional`,
   equivalence with a.e. convergence of `pointwiseDimRatio`, lower bounds on $\dim_{\mathrm{H}}(E)$
   for positive- and full-measure sets, and exact dimensionality from nested sets sandwiched
   between proportional balls.
4. **Uniform-integrability-to-density and Lebesgue density positivity**: De la Vallée–Poussin
   $L (\log (e + f))^\kappa$ weak-convergence criterion yielding absolute continuity
   $\mu \ll \mathrm{vol}$ and the same $L \log^\kappa L$ bound on the Radon–Nikodym density,
   together with Lebesgue-density positivity on $\mathbb{R}$.
5. **Non-vacuity witnesses**: concrete positive and negative witnesses on $\mathbb{R}$ and
   $\mathbb{R} \times \mathbb{R}$.

## Main declarations

- Slicing: `lintegral_hausdorffMeasure_inter_preimage_le`,
  `ae_dimH_inter_preimage_le_of_lipschitz`, `ae_dimH_inter_preimage_le_sub_one`.
- Product Frostman & energy: `IsFrostmanMeasure.prod`, `isFrostmanMeasure_prod`,
  `lintegral_edist_rpow_neg_lt_top_of_ball_bound`.
- Exact dimensionality: `IsExactDimensional`, `isExactDimensional_of_ae_tendsto_pointwiseDimRatio`,
  `IsExactDimensional.le_dimH_of_pos`, `isExactDimensional_of_nested_sets`,
  `isExactDimensional_of_exp_nested_sets`.
- Density & regularity: `absolutelyContinuous_volume_of_LlogL_bound`,
  `absolutelyContinuous_volume_of_LlogL_bound_bcf`, `ae_pos_density_of_limsup_pos`.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### 1. Mattila Slicing Upper Bound -/

section MattilaSlicing

private lemma volume_ball_zero_one_real : (volume : Measure ℝ) (Metric.ball 0 1) = 2 := by
  simp [Real.volume_ball]

/-- **Mattila slicing / Eilenberg upper bound** for Lipschitz maps to `ℝ`: if `f : X → ℝ` is
`K`-Lipschitz and `E : Set X`, then for every `s : ℝ`,
`∫⁻ y : ℝ, μH[s - 1] (E ∩ f ⁻¹' {y}) ∂volume ≤ 2 * (K : ℝ≥0∞) * μH[s] E`. -/
theorem lintegral_hausdorffMeasure_inter_preimage_le {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) (s : ℝ) :
    ∫⁻ y : ℝ, μH[s - 1] (E ∩ f ⁻¹' {y}) ∂volume ≤
      2 * (K : ℝ≥0∞) * μH[s] E := by
  have h := (hf.lipschitzOnWith (s := E)).lintegral_hausdorffMeasure_inter_preimage_le
    (μ := (volume : Measure ℝ)) (t := s - 1)
  simpa [volume_ball_zero_one_real, Module.finrank_self, add_sub_cancel] using h

/-- If `f : X → ℝ` is `K`-Lipschitz and `μH[s] E < ⊤`, then for `volume`-a.e. `y : ℝ`,
the fiber `E ∩ f ⁻¹' {y}` has finite `(s - 1)`-dimensional Hausdorff measure. -/
theorem ae_hausdorffMeasure_inter_preimage_lt_top {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) {s : ℝ} (hE : μH[s] E < ⊤) :
    ∀ᵐ y : ℝ ∂volume, μH[s - 1] (E ∩ f ⁻¹' {y}) < ⊤ :=
  (hf.lipschitzOnWith (s := E)).ae_hausdorffMeasure_inter_preimage_lt_top
    (μ := (volume : Measure ℝ)) (t := s - 1)
    (by simpa [Module.finrank_self, add_sub_cancel] using hE.ne)

/-- If `f : X → ℝ` is `K`-Lipschitz and `μH[s] E = 0`, then for `volume`-a.e. `y : ℝ`,
the fiber `E ∩ f ⁻¹' {y}` is `μH[s - 1]`-null. -/
theorem ae_hausdorffMeasure_inter_preimage_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) {s : ℝ} (hE : μH[s] E = 0) :
    ∀ᵐ y : ℝ ∂volume, μH[s - 1] (E ∩ f ⁻¹' {y}) = 0 :=
  (hf.lipschitzOnWith (s := E)).ae_hausdorffMeasure_inter_preimage_eq_zero
    (μ := (volume : Measure ℝ)) (t := s - 1)
    (by simpa [Module.finrank_self, add_sub_cancel] using hE)

/-- If `f : X → ℝ` is `K`-Lipschitz, `1 ≤ s`, and `μH[s] E < ⊤`, then for `volume`-a.e.
`y : ℝ`, `dimH (E ∩ f ⁻¹' {y}) ≤ ENNReal.ofReal (s - 1)`. -/
theorem ae_dimH_inter_preimage_le_of_hausdorffMeasure_lt_top {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) {s : ℝ} (hs : 1 ≤ s) (hE : μH[s] E < ⊤) :
    ∀ᵐ y : ℝ ∂volume, dimH (E ∩ f ⁻¹' {y}) ≤ ENNReal.ofReal (s - 1) := by
  let d : ℝ≥0 := ⟨s - 1, sub_nonneg.mpr hs⟩
  filter_upwards [ae_hausdorffMeasure_inter_preimage_lt_top E hf hE] with y hy
  rw [show ENNReal.ofReal (s - 1) = (d : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := d)]
  have hd_eq : (d : ℝ) = s - 1 := rfl
  exact dimH_le_of_hausdorffMeasure_ne_top (by rw [hd_eq]; exact hy.ne)

/-- **Mattila slicing dimension upper bound**: for any extended metric space `X`, `E : Set X`,
and `K`-Lipschitz map `f : X → ℝ`, `dimH (E ∩ f ⁻¹' {y}) ≤ dimH E - 1` for `volume`-a.e.
`y : ℝ`. -/
theorem ae_dimH_inter_preimage_le_of_lipschitz {X : Type*} [EMetricSpace X] (E : Set X)
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ y : ℝ ∂volume, dimH (E ∩ f ⁻¹' {y}) ≤ dimH E - 1 := by
  by_cases htop : dimH E = ⊤
  · simp [htop]
  borelize X
  let q : ℕ → ℝ≥0 := fun n ↦ max 1 (dimH E).toNNReal + ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hlt : ∀ n : ℕ, dimH E < (q n : ℝ≥0∞) := fun n ↦ by
    have hpos : (0 : ℝ≥0∞) < (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) :=
      ENNReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    calc dimH E = ((dimH E).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
      _ ≤ (max 1 (dimH E).toNNReal : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (le_max_right _ _)
      _ < (max 1 (dimH E).toNNReal : ℝ≥0∞) + (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) :=
          ENNReal.lt_add_right ENNReal.coe_ne_top hpos.ne'
      _ = (q n : ℝ≥0∞) := (ENNReal.coe_add _ _).symm
  have hslice : ∀ n : ℕ, ∀ᵐ y : ℝ ∂volume,
      dimH (E ∩ f ⁻¹' {y}) ≤ ENNReal.ofReal ((q n : ℝ) - 1) := fun n ↦
    ae_dimH_inter_preimage_le_of_hausdorffMeasure_lt_top E hf
      (by exact_mod_cast le_add_of_le_of_nonneg (le_max_left 1 (dimH E).toNNReal) zero_le)
      (by rw [hausdorffMeasure_of_dimH_lt (hlt n)]; exact ENNReal.zero_lt_top)
  filter_upwards [ae_all_iff.mpr hslice] with y hy
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  have hinv : (((n + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) ≤ ε := by
    exact_mod_cast (by simpa [one_div] using hn.le : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ (ε : ℝ))
  have hsub : ENNReal.ofReal ((q n : ℝ) - 1) ≤ (dimH E - 1) + (ε : ℝ≥0∞) := by
    have hmax : (1 : ℝ≥0) ≤ max 1 (dimH E).toNNReal := le_max_left _ _
    let r₁ : ℝ≥0 := max 1 (dimH E).toNNReal - 1
    let r₂ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h1 : (q n : ℝ) - 1 = (r₁ : ℝ) + (r₂ : ℝ) := by
      simp only [q, r₁, r₂, NNReal.coe_add, NNReal.coe_sub hmax, NNReal.coe_one]
      ring
    rw [h1, ENNReal.ofReal_add r₁.coe_nonneg r₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal (p := r₁), ENNReal.ofReal_coe_nnreal (p := r₂)]
    refine add_le_add ?_ (ENNReal.coe_le_coe.mpr hinv)
    by_cases hle1 : (dimH E).toNNReal ≤ 1
    · simp only [r₁, max_eq_left hle1, tsub_self, ENNReal.coe_zero]; exact zero_le
    · push Not at hle1
      simp only [r₁, max_eq_right hle1.le, ENNReal.coe_sub, ENNReal.coe_toNNReal htop,
        ENNReal.coe_one, le_rfl]
  exact (hy n).trans hsub

/-- Specialization of `ae_dimH_inter_preimage_le_of_lipschitz` when `1 ≤ dimH E`. -/
theorem ae_dimH_inter_preimage_le_sub_one {X : Type*} [EMetricSpace X] (E : Set X)
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f) (_hE : 1 ≤ dimH E) :
    ∀ᵐ y : ℝ ∂volume, dimH (E ∩ f ⁻¹' {y}) ≤ dimH E - 1 :=
  ae_dimH_inter_preimage_le_of_lipschitz E hf

end MattilaSlicing

/-! ### 2. Product Frostman Measures and Finite Riesz Energy -/

section ProductFrostmanAndRiesz

private lemma closedEBall_prod_same {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (x : X) (y : Y) (r : ℝ≥0∞) :
    Metric.closedEBall x r ×ˢ Metric.closedEBall y r = Metric.closedEBall (x, y) r := by
  ext ⟨a, b⟩
  simp [Metric.mem_closedEBall, Prod.edist_eq, max_le_iff]

/-- The product of an `(s₁, C₁, r₀₁)`-Frostman measure and an `(s₂, C₂, r₀₂)`-Frostman
measure (`0 ≤ s₁`, `0 ≤ s₂`) is an `(s₁ + s₂, C₁ * C₂, min r₀₁ r₀₂)`-Frostman measure on
`X × Y` with respect to the product sup extended pseudometric. -/
theorem IsFrostmanMeasure.prod {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) {C₁ C₂ r₀₁ r₀₂ : ℝ≥0∞}
    (hμ : IsFrostmanMeasure μ s₁ C₁ r₀₁) (hν : IsFrostmanMeasure ν s₂ C₂ r₀₂) :
    IsFrostmanMeasure (μ.prod ν) (s₁ + s₂) (C₁ * C₂) (min r₀₁ r₀₂) := by
  refine ⟨lt_min hμ.r₀_pos hν.r₀_pos, ENNReal.mul_ne_top hμ.const_ne_top hν.const_ne_top,
    fun ⟨x, y⟩ r hr ↦ ?_⟩
  rw [← closedEBall_prod_same, Measure.prod_prod]
  calc μ (Metric.closedEBall x r) * ν (Metric.closedEBall y r)
      ≤ (C₁ * r ^ s₁) * (C₂ * r ^ s₂) :=
        mul_le_mul' (hμ.measure_closedEBall_le x (hr.trans (min_le_left _ _)))
          (hν.measure_closedEBall_le y (hr.trans (min_le_right _ _)))
    _ = (C₁ * C₂) * (r ^ s₁ * r ^ s₂) := by ring
    _ = (C₁ * C₂) * r ^ (s₁ + s₂) := by
        rw [ENNReal.rpow_add_of_nonneg s₁ s₂ hs₁ hs₂]

/-- Product Frostman ball-growth bound for `closedBall` at radii `r ∈ Ioo 0 r₀`: if `μ`
and `ν` satisfy upper ball bounds `C₁ * r ^ s₁` and `C₂ * r ^ s₂` (`0 ≤ C₁`) for
`r ∈ Ioo 0 r₀`, then `μ.prod ν` satisfies `(C₁ * C₂) * r ^ (s₁ + s₂)` on
`closedBall (x, y) r`. -/
theorem isFrostmanMeasure_prod {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {s₁ s₂ C₁ C₂ r₀ : ℝ} (hC₁ : 0 ≤ C₁)
    (hμ : ∀ x : X, ∀ r ∈ Set.Ioo 0 r₀,
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C₁ * r ^ s₁))
    (hν : ∀ y : Y, ∀ r ∈ Set.Ioo 0 r₀,
      ν (Metric.closedBall y r) ≤ ENNReal.ofReal (C₂ * r ^ s₂))
    (x : X) (y : Y) {r : ℝ} (hr : r ∈ Set.Ioo 0 r₀) :
    (μ.prod ν) (Metric.closedBall (x, y) r) ≤
      ENNReal.ofReal ((C₁ * C₂) * r ^ (s₁ + s₂)) := by
  rw [← closedBall_prod_same, Measure.prod_prod]
  calc μ (Metric.closedBall x r) * ν (Metric.closedBall y r)
      ≤ ENNReal.ofReal (C₁ * r ^ s₁) * ENNReal.ofReal (C₂ * r ^ s₂) :=
        mul_le_mul' (hμ x r hr) (hν y r hr)
    _ = ENNReal.ofReal ((C₁ * r ^ s₁) * (C₂ * r ^ s₂)) :=
        (ENNReal.ofReal_mul (mul_nonneg hC₁ (Real.rpow_pos_of_pos hr.1 s₁).le)).symm
    _ = ENNReal.ofReal ((C₁ * C₂) * r ^ (s₁ + s₂)) := by
        rw [Real.rpow_add hr.1]; ring_nf

private lemma measure_singleton_eq_zero_of_ball_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s C r₀ : ℝ} (hs : 0 < s) (hr₀ : 0 < r₀)
    (hball : ∀ x : X, ∀ r ∈ Set.Ioo 0 r₀,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s))
    (x : X) : μ {x} = 0 := by
  have htend_real : Tendsto (fun r : ℝ ↦ C * r ^ s) (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ s) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hs.ne'] using
        ((Real.continuous_rpow_const hs.le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hpow.const_mul C
  have htend_enn : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (C * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto htend_enn ?_)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact (measure_mono (singleton_subset_iff.mpr (Metric.mem_ball_self hr.1))).trans (hball x r hr)

/-- **Finite Riesz energy from a Frostman ball-growth bound**: if `μ` is a finite Borel measure on
a metric space satisfying `μ (ball x r) ≤ ENNReal.ofReal (C * r ^ s)` for all `x` and
`r ∈ Ioo 0 r₀` (`0 < r₀`), then for every `0 < t < s`, the Riesz `t`-energy
`∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ` is finite (`< ⊤`). -/
theorem lintegral_edist_rpow_neg_lt_top_of_ball_bound {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {s t C r₀ : ℝ} (ht0 : 0 < t) (hts : t < s) (hr₀ : 0 < r₀)
    (hball : ∀ x : X, ∀ r ∈ Set.Ioo 0 r₀,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ < ⊤ := by
  have hs0 : 0 < s := ht0.trans hts
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hball' : ∀ x : X, ∀ r ∈ Set.Ioo 0 r₀,
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C' * r ^ s) :=
    fun x r hr ↦ (hball x r hr).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hr.1 s).le))
  let ρ : ℝ := r₀ / 2
  have hρ_pos : 0 < ρ := half_pos hr₀
  let rseq : ℕ → ℝ := fun k ↦ ρ * (1 / 2 : ℝ) ^ k
  have hrseq_pos : ∀ k, 0 < rseq k := fun k ↦ mul_pos hρ_pos (by positivity)
  have hrseq_mem : ∀ k, rseq k ∈ Set.Ioo 0 r₀ := fun k ↦
    ⟨hrseq_pos k, by
      have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc ρ * (1 / 2 : ℝ) ^ k ≤ ρ * 1 := mul_le_mul_of_nonneg_left hpow hρ_pos.le
        _ = r₀ / 2 := mul_one _
        _ < r₀ := half_lt_self hr₀⟩
  let q : ℝ := (1 / 2 : ℝ) ^ (s - t)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hts)
  let B : ℝ := 2 ^ t * C' * ρ ^ (s - t)
  have hB : 0 ≤ B := by positivity
  let M : ℝ≥0∞ :=
    ENNReal.ofReal (ρ ^ (-t)) * μ Set.univ +
      ENNReal.ofReal B * (∑' k : ℕ, (ENNReal.ofReal q) ^ k)
  have hM_lt : M < ⊤ := by
    have hgeom : ∑' k : ℕ, (ENNReal.ofReal q) ^ k < ⊤ := by
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq1))
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ),
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom⟩
  have hx_bound : ∀ x : X, ∫⁻ y, edist x y ^ (-t) ∂μ ≤ M := fun x ↦ by
    let A₀ : Set X := {y : X | ρ ≤ dist x y}
    let A : ℕ → Set X := fun k ↦ {y : X | rseq (k + 1) ≤ dist x y ∧ dist x y < rseq k}
    have hsing : μ {x} = 0 := measure_singleton_eq_zero_of_ball_bound hs0 hr₀ hball x
    have hdist_meas : Measurable (fun y : X ↦ dist x y) :=
      (continuous_dist.comp (continuous_const.prodMk continuous_id)).measurable
    have hA₀_meas : MeasurableSet A₀ := measurableSet_le measurable_const hdist_meas
    have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
      (measurableSet_le measurable_const hdist_meas).inter
        (measurableSet_lt hdist_meas measurable_const)
    have hcov : ∀ y : X, y ≠ x → y ∈ A₀ ∨ ∃ k : ℕ, y ∈ A k := fun y hyx ↦ by
      by_cases hyρ : ρ ≤ dist x y
      · exact Or.inl hyρ
      · push Not at hyρ
        have hd_pos : 0 < dist x y := dist_pos.mpr hyx.symm
        have htend0 : Tendsto rseq atTop (𝓝 0) := by
          simpa [rseq, one_div] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ρ
        obtain ⟨N, hN⟩ := (htend0.eventually (gt_mem_nhds hd_pos)).exists
        let S : ℕ → Prop := fun k ↦ rseq k ≤ dist x y
        classical
        have hex : ∃ k, S k := ⟨N, hN.le⟩
        have hfind_ne0 : Nat.find hex ≠ 0 := fun h0 ↦
          not_lt_of_ge (h0 ▸ Nat.find_spec hex) (by simpa [rseq] using hyρ)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hfind_ne0
        refine Or.inr ⟨k, ?_, lt_of_not_ge (Nat.find_min hex (by omega))⟩
        simpa [S, hk] using Nat.find_spec hex
    have hae_le : ∀ᵐ y ∂μ, edist x y ^ (-t) ≤
        A₀.indicator (fun y ↦ edist x y ^ (-t)) y +
          ∑' k : ℕ, (A k).indicator (fun y ↦ edist x y ^ (-t)) y := by
      have hne : ∀ᵐ y ∂μ, y ≠ x := ae_iff.mpr (by simpa using hsing)
      filter_upwards [hne] with y hyx
      rcases hcov y hyx with h0 | ⟨k, hk⟩
      · calc edist x y ^ (-t) = A₀.indicator (fun y ↦ edist x y ^ (-t)) y :=
            (indicator_of_mem h0 (fun y ↦ edist x y ^ (-t))).symm
          _ ≤ _ := le_self_add
      · calc edist x y ^ (-t) = (A k).indicator (fun y ↦ edist x y ^ (-t)) y :=
            (indicator_of_mem hk (fun y ↦ edist x y ^ (-t))).symm
          _ ≤ ∑' j : ℕ, (A j).indicator (fun y ↦ edist x y ^ (-t)) y :=
              le_tsum (fun j ↦ (A j).indicator (fun y ↦ edist x y ^ (-t)) y) k
          _ ≤ _ := le_add_self
    have hA₀_int :
        ∫⁻ y in A₀, edist x y ^ (-t) ∂μ ≤ ENNReal.ofReal (ρ ^ (-t)) * μ Set.univ := by
      calc ∫⁻ y in A₀, edist x y ^ (-t) ∂μ
          ≤ ∫⁻ _ in A₀, ENNReal.ofReal (ρ ^ (-t)) ∂μ := by
            refine setLIntegral_mono' hA₀_meas fun y hy ↦ ?_
            rw [edist_dist, ENNReal.ofReal_rpow_of_pos (hρ_pos.trans_le hy)]
            exact ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos hρ_pos hy (neg_nonpos.mpr ht0.le))
        _ = ENNReal.ofReal (ρ ^ (-t)) * μ A₀ := setLIntegral_const A₀ _
        _ ≤ ENNReal.ofReal (ρ ^ (-t)) * μ Set.univ :=
            mul_right_mono (measure_mono (subset_univ A₀))
    have hA_int : ∀ k : ℕ, ∫⁻ y in A k, edist x y ^ (-t) ∂μ ≤
        ENNReal.ofReal B * (ENNReal.ofReal q) ^ k := fun k ↦ by
      have hrk1 : 0 < rseq (k + 1) := hrseq_pos (k + 1)
      have hsub_ball : A k ⊆ Metric.ball x (rseq k) := fun y hy ↦ Metric.mem_ball'.mpr hy.2
      have hbound_y :
          ∀ y ∈ A k, edist x y ^ (-t) ≤ ENNReal.ofReal (2 ^ t * (rseq k) ^ (-t)) := by
        intro y hy
        rw [edist_dist]
        have hrk_eq : rseq (k + 1) = rseq k / 2 := by simp [rseq, pow_succ]; ring
        have hpow_le : (rseq (k + 1)) ^ (-t) = 2 ^ t * (rseq k) ^ (-t) := by
          rw [hrk_eq, div_eq_mul_inv, Real.mul_rpow (hrseq_pos k).le (by norm_num),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, mul_comm]
        rw [← hpow_le, ENNReal.ofReal_rpow_of_pos (hrk1.trans_le hy.1)]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_nonpos hrk1 hy.1 (neg_nonpos.mpr ht0.le))
      calc ∫⁻ y in A k, edist x y ^ (-t) ∂μ
          ≤ ∫⁻ _ in A k, ENNReal.ofReal (2 ^ t * (rseq k) ^ (-t)) ∂μ :=
            setLIntegral_mono' (hA_meas k) hbound_y
        _ = ENNReal.ofReal (2 ^ t * (rseq k) ^ (-t)) * μ (A k) := setLIntegral_const (A k) _
        _ ≤ ENNReal.ofReal (2 ^ t * (rseq k) ^ (-t)) * μ (Metric.ball x (rseq k)) :=
            mul_right_mono (measure_mono hsub_ball)
        _ ≤ ENNReal.ofReal (2 ^ t * (rseq k) ^ (-t)) * ENNReal.ofReal (C' * (rseq k) ^ s) :=
            mul_right_mono (hball' x (rseq k) (hrseq_mem k))
        _ = ENNReal.ofReal ((2 ^ t * (rseq k) ^ (-t)) * (C' * (rseq k) ^ s)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ = ENNReal.ofReal (B * q ^ k) := by
            congr 1
            have hrk_pow : (rseq k) ^ (-t) * (rseq k) ^ s = (rseq k) ^ (s - t) := by
              rw [← Real.rpow_add (hrseq_pos k)]; ring_nf
            calc (2 ^ t * (rseq k) ^ (-t)) * (C' * (rseq k) ^ s)
                = (2 ^ t * C') * ((rseq k) ^ (-t) * (rseq k) ^ s) := by ring
              _ = (2 ^ t * C') * (rseq k) ^ (s - t) := by rw [hrk_pow]
              _ = (2 ^ t * C') * (ρ ^ (s - t) * ((1 / 2 : ℝ) ^ k) ^ (s - t)) := by
                  dsimp [rseq]; rw [Real.mul_rpow hρ_pos.le (by positivity)]
              _ = B * q ^ k := by
                  dsimp [B, q]
                  rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (s - t)) k,
                    ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((1 / 2 : ℝ)) k,
                    ← Real.rpow_mul (by norm_num), mul_comm (k : ℝ) (s - t)]
                  ring
        _ = ENNReal.ofReal B * (ENNReal.ofReal q) ^ k := by
            rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_pow hq0.le]
    have hmeas_ed : Measurable (fun y : X ↦ edist x y ^ (-t)) :=
      (ENNReal.continuous_rpow_const (y := -t)).measurable.comp
        (continuous_edist.comp (continuous_const.prodMk continuous_id)).measurable
    calc ∫⁻ y, edist x y ^ (-t) ∂μ
        ≤ ∫⁻ y, A₀.indicator (fun y ↦ edist x y ^ (-t)) y +
            ∑' k : ℕ, (A k).indicator (fun y ↦ edist x y ^ (-t)) y ∂μ :=
          lintegral_mono_ae hae_le
      _ = ∫⁻ y in A₀, edist x y ^ (-t) ∂μ +
            ∑' k : ℕ, ∫⁻ y in A k, edist x y ^ (-t) ∂μ := by
          rw [lintegral_add_left (hmeas_ed.indicator hA₀_meas), lintegral_indicator hA₀_meas,
            lintegral_tsum (fun k ↦ (hmeas_ed.indicator (hA_meas k)).aemeasurable)]
          congr 1; exact tsum_congr fun k ↦ lintegral_indicator (hA_meas k) _
      _ ≤ ENNReal.ofReal (ρ ^ (-t)) * μ Set.univ +
            ∑' k : ℕ, ENNReal.ofReal B * (ENNReal.ofReal q) ^ k :=
          add_le_add hA₀_int (tsum_le_tsum hA_int)
      _ = M := by rw [ENNReal.tsum_mul_left]
  calc ∫⁻ x, ∫⁻ y, edist x y ^ (-t) ∂μ ∂μ
      ≤ ∫⁻ _ : X, M ∂μ := lintegral_mono hx_bound
    _ = M * μ Set.univ := lintegral_const M
    _ < ⊤ := ENNReal.mul_lt_top hM_lt (measure_lt_top μ Set.univ)

end ProductFrostmanAndRiesz

/-! ### 3. Exact Dimensionality Predicate and Nested-Set Criterion -/

section ExactDimensional

/-- A measure `μ` on a metric measurable space `(X, d)` is *exact dimensional* if for `μ`-a.e.
`x`, the logarithmic ball ratio `pointwiseDimRatio μ x r` converges as `r → 0⁺` to
`upperMeasureHausdorffDim μ`. -/
@[expose] def IsExactDimensional {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  ∀ᵐ x ∂μ, Filter.Tendsto (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0)
    (𝓝 (upperMeasureHausdorffDim μ))

/-- Definitional unfolding of `MeasureTheory.IsExactDimensional`. -/
theorem isExactDimensional_def {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    IsExactDimensional μ =
      (∀ᵐ x ∂μ, Filter.Tendsto (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0)
        (𝓝 (upperMeasureHausdorffDim μ))) := rfl

/-- Logical characterization of `MeasureTheory.IsExactDimensional`. -/
@[simp, grind =]
theorem isExactDimensional_iff {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X} :
    IsExactDimensional μ ↔
      ∀ᵐ x ∂μ, Filter.Tendsto (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0)
        (𝓝 (upperMeasureHausdorffDim μ)) := Iff.rfl

/-- If `μ ≠ 0` is a finite opens-measurable measure on a separable metric space and
`pointwiseDimRatio μ x r → d` as `r → 0⁺` for `μ`-a.e. `x`, then `IsExactDimensional μ` and
`upperMeasureHausdorffDim μ = d` (as well as `lowerMeasureHausdorffDim μ = d`). -/
theorem isExactDimensional_of_ae_tendsto_pointwiseDimRatio {X : Type*} [MetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (hμ : μ ≠ 0) {d : ℝ≥0∞}
    (htend : ∀ᵐ x ∂μ,
      Filter.Tendsto (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0) (𝓝 d)) :
    IsExactDimensional μ ∧
      upperMeasureHausdorffDim μ = d ∧ lowerMeasureHausdorffDim μ = d := by
  have hlo_ae : ∀ᵐ x ∂μ, lowerPointwiseDim μ x = d :=
    htend.mono fun _ hx ↦ by rw [lowerPointwiseDim_def, hx.liminf_eq]
  have hdim_eq : upperMeasureHausdorffDim μ = d ∧ lowerMeasureHausdorffDim μ = d := by
    by_cases hd_top : d = ⊤
    · subst hd_top
      have hlow : ∀ s : ℝ, ENNReal.ofReal s ≤ lowerMeasureHausdorffDim μ := fun s ↦
        ofReal_le_lowerMeasureHausdorffDim_of_ae_le_lowerPointwiseDim
          (hlo_ae.mono fun _ hx ↦ hx ▸ le_top)
      have hlo_top : lowerMeasureHausdorffDim μ = ⊤ := eq_top_iff.mpr <|
        le_of_forall_lt_imp_le_of_dense fun a ha ↦ by
          rw [← ENNReal.ofReal_toReal (ne_top_of_lt ha)]
          exact hlow a.toReal
      have hup_top : upperMeasureHausdorffDim μ = ⊤ :=
        eq_top_iff.mpr (hlo_top ▸ lowerMeasureHausdorffDim_le_upperMeasureHausdorffDim hμ)
      exact ⟨hup_top, hlo_top⟩
    · have hreal : d = ENNReal.ofReal d.toReal := (ENNReal.ofReal_toReal hd_top).symm
      have hexact := hasMeasureHausdorffDim_ofReal_of_ae_lowerPointwiseDim_eq hμ
        ENNReal.toReal_nonneg (hlo_ae.mono fun _ hx ↦ hx.trans hreal)
      rw [← hreal] at hexact
      exact ⟨hexact.2, hexact.1⟩
  refine ⟨?_, hdim_eq.1, hdim_eq.2⟩
  rw [isExactDimensional_iff, hdim_eq.1]
  exact htend

/-- An exact-dimensional finite nonzero opens-measurable measure on a separable metric space
satisfies `HasMeasureHausdorffDim μ (upperMeasureHausdorffDim μ)`. -/
theorem IsExactDimensional.hasMeasureHausdorffDim {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (h : IsExactDimensional μ) :
    HasMeasureHausdorffDim μ (upperMeasureHausdorffDim μ) :=
  ⟨(isExactDimensional_of_ae_tendsto_pointwiseDimRatio hμ h).2.2, rfl⟩

/-- For an exact-dimensional locally finite measure `μ`, every set `E` of positive `μ`-measure
has Hausdorff dimension at least `upperMeasureHausdorffDim μ`. -/
theorem IsExactDimensional.le_dimH_of_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] (h : IsExactDimensional μ) {E : Set X}
    (hμE : 0 < μ E) : upperMeasureHausdorffDim μ ≤ dimH E := by
  let N : Set X := {x : X | lowerPointwiseDim μ x ≠ upperMeasureHausdorffDim μ}
  have hN : μ N = 0 := ae_iff.mp (h.mono fun _ hx ↦ by
    rw [lowerPointwiseDim_def, hx.liminf_eq])
  have hpos : 0 < μ (E \ N) := by
    classical
    refine pos_iff_ne_zero.mpr fun h0 ↦ hμE.ne' (nonpos_iff_eq_zero.mp ?_)
    calc μ E ≤ μ (E \ N ∪ N) := measure_mono fun x hx ↦
          if hxN : x ∈ N then Or.inr hxN else Or.inl ⟨hx, hxN⟩
      _ ≤ μ (E \ N) + μ N := measure_union_le _ _
      _ = 0 := by simp [h0, hN]
  have hall : ∀ s : ℝ, ENNReal.ofReal s ≤ upperMeasureHausdorffDim μ →
      ENNReal.ofReal s ≤ dimH E := fun s hs ↦
    (ofReal_le_dimH_of_forall_le_lowerPointwiseDim hpos fun x hx ↦
      (not_not.mp hx.2).symm ▸ hs).trans (dimH_mono sdiff_subset)
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  rw [← ENNReal.ofReal_toReal hatop]
  exact hall a.toReal ((ENNReal.ofReal_toReal hatop).symm ▸ ha.le)

/-- For an exact-dimensional locally finite measure `μ ≠ 0`, every full-measure set `E`
(`μ Eᶜ = 0`) satisfies `upperMeasureHausdorffDim μ ≤ dimH E`. -/
theorem IsExactDimensional.le_dimH_of_compl_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] (h : IsExactDimensional μ)
    (hμ : μ ≠ 0) {E : Set X} (hEc : μ Eᶜ = 0) : upperMeasureHausdorffDim μ ≤ dimH E := by
  have huniv : 0 < μ Set.univ := pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hμ)
  have hpos : 0 < μ E := huniv.trans_le <| by
    calc μ Set.univ ≤ μ (E ∪ Eᶜ) := measure_mono (fun x _ ↦ em (x ∈ E))
      _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
      _ = μ E := by simp [hEc]
  exact h.le_dimH_of_pos hpos

private lemma ae_forall_pos_measure_ball_pos {X : Type*} [PseudoMetricSpace X]
    [SeparableSpace X] [MeasurableSpace X] (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ ρ : ℝ, 0 < ρ → 0 < μ (Metric.ball x ρ) := by
  let U : Set X := {x : X | ∃ ρ : ℝ, 0 < ρ ∧ μ (Metric.ball x ρ) = 0}
  have hU_null : μ U = 0 := by
    by_cases hU_empty : U = ∅
    · simp [hU_empty]
    have hex : ∀ x : U, ∃ ρ : ℝ, 0 < ρ ∧ μ (Metric.ball x.1 ρ) = 0 := fun x ↦ x.2
    choose ρ hρ_pos hρ_zero using hex
    have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
    obtain ⟨S, hS_cnt, hS_eq⟩ := isOpen_iUnion_countable (fun x : U ↦ Metric.ball x.1 (ρ x))
      (fun _ ↦ Metric.isOpen_ball)
    have hU_sub : U ⊆ ⋃ x ∈ S, Metric.ball x.1 (ρ x) := by
      rw [hS_eq]
      exact fun x hx ↦
        mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
    exact measure_mono_null hU_sub ((measure_biUnion_null_iff hS_cnt).mpr fun x _ ↦ hρ_zero x)
  rw [ae_iff]
  convert hU_null using 2
  ext x
  simp [U]

private lemma tendsto_log_div_log_scale {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_zero : Tendsto r atTop (𝓝 0)) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ Real.log (r n) / Real.log (c * r n)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n ↦ Real.log (r n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero
        (Eventually.of_forall hr_pos))
  have hinv : Tendsto (fun n ↦ 1 + Real.log c / Real.log (r n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log c)).div_atBot hlog)
  have hinv' : Tendsto (fun n ↦ (1 + Real.log c / Real.log (r n))⁻¹) atTop (𝓝 1) := by
    simpa using hinv.inv₀ one_ne_zero
  refine hinv'.congr' ?_
  filter_upwards [hr_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn1
  have hlogn : Real.log (r n) ≠ 0 := (Real.log_neg (hr_pos n) hn1).ne
  rw [Real.log_mul hc.ne' (hr_pos n).ne']
  field_simp [hlogn]
  ring

/-- **Nested-sets (stopping-ball) exact dimensionality criterion**: if `μ ≠ 0` is a finite
opens-measurable measure on a separable metric space, `r : ℕ → ℝ` satisfies `0 < r n`,
`r n → 0`, and `c * r n ≤ r (n + 1) ≤ r n` (`0 < c`), and for `μ`-a.e. `x` there exist sets
`C n` sandwiched as `ball x (c₁ * r n) ⊆ C n ⊆ ball x (c₂ * r n)` (`0 < c₁, c₂`) with
`Real.log (μ.real (C n)) / Real.log (r n) → d` (`0 ≤ d`), then `IsExactDimensional μ`,
`upperMeasureHausdorffDim μ = ENNReal.ofReal d`, and
`lowerMeasureHausdorffDim μ = ENNReal.ofReal d`. -/
theorem isExactDimensional_of_nested_sets {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {d : ℝ} (_hd : 0 ≤ d) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hr_pos : ∀ n, 0 < r n)
    (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_step : ∀ n, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n)
    (hC : ∀ᵐ x ∂μ, ∃ C : ℕ → Set X,
      (∀ n, Metric.ball x (c₁ * r n) ⊆ C n ∧ C n ⊆ Metric.ball x (c₂ * r n)) ∧
        Tendsto (fun n ↦ Real.log (μ.real (C n)) / Real.log (r n)) atTop (𝓝 d)) :
    IsExactDimensional μ ∧
      upperMeasureHausdorffDim μ = ENNReal.ofReal d ∧
      lowerMeasureHausdorffDim μ = ENNReal.ofReal d := by
  refine isExactDimensional_of_ae_tendsto_pointwiseDimRatio hμ ?_
  filter_upwards [hC, ae_forall_pos_measure_ball_pos μ] with x ⟨C, hsub, htend⟩ hball_pos
  have hr₁_pos : ∀ n, 0 < c₁ * r n := fun n ↦ mul_pos hc₁ (hr_pos n)
  have hr₂_pos : ∀ n, 0 < c₂ * r n := fun n ↦ mul_pos hc₂ (hr_pos n)
  have hr₁_zero : Tendsto (fun n ↦ c₁ * r n) atTop (𝓝 0) := by
    simpa using hr_zero.const_mul c₁
  have hr₂_zero : Tendsto (fun n ↦ c₂ * r n) atTop (𝓝 0) := by
    simpa using hr_zero.const_mul c₂
  have hr₁_step :
      ∀ n, c * (c₁ * r n) ≤ c₁ * r (n + 1) ∧ c₁ * r (n + 1) ≤ c₁ * r n := fun n ↦
    ⟨by linarith [mul_le_mul_of_nonneg_left (hr_step n).1 hc₁.le],
     mul_le_mul_of_nonneg_left (hr_step n).2 hc₁.le⟩
  have hr₂_step :
      ∀ n, c * (c₂ * r n) ≤ c₂ * r (n + 1) ∧ c₂ * r (n + 1) ≤ c₂ * r n := fun n ↦
    ⟨by linarith [mul_le_mul_of_nonneg_left (hr_step n).1 hc₂.le],
     mul_le_mul_of_nonneg_left (hr_step n).2 hc₂.le⟩
  have hev_lt1 : ∀ᶠ n in atTop, r n < 1 ∧ c₁ * r n < 1 ∧ c₂ * r n < 1 :=
    (hr_zero.eventually (gt_mem_nhds zero_lt_one)).and
      ((hr₁_zero.eventually (gt_mem_nhds zero_lt_one)).and
        (hr₂_zero.eventually (gt_mem_nhds zero_lt_one)))
  have htend_enn : ∀ {c₀ : ℝ}, 0 < c₀ → Tendsto (fun n ↦
      ENNReal.ofReal (Real.log (r n) / Real.log (c₀ * r n)) *
        ENNReal.ofReal (Real.log (μ.real (C n)) / Real.log (r n)))
      atTop (𝓝 (ENNReal.ofReal d)) := fun {c₀} hc₀ ↦ by
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp
      (tendsto_log_div_log_scale hr_pos hr_zero hc₀)
    have h2 := (ENNReal.continuous_ofReal.tendsto d).comp htend
    simpa using ENNReal.Tendsto.mul h1 (Or.inr ENNReal.ofReal_ne_top) h2
      (Or.inr ENNReal.ofReal_ne_top)
  have hlow_ev : ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.log (r n) / Real.log (c₁ * r n)) *
        ENNReal.ofReal (Real.log (μ.real (C n)) / Real.log (r n)) ≤
        pointwiseDimRatio μ x (c₁ * r n) := by
    filter_upwards [hev_lt1] with n ⟨hr1, hcr1, _⟩
    have hpos1 : 0 < μ (Metric.ball x (c₁ * r n)) := hball_pos (c₁ * r n) (hr₁_pos n)
    have hfin1 : μ (Metric.ball x (c₁ * r n)) ≠ ⊤ := (measure_lt_top μ _).ne
    have hlogr : Real.log (r n) < 0 := Real.log_neg (hr_pos n) hr1
    have hlogc : Real.log (c₁ * r n) < 0 := Real.log_neg (hr₁_pos n) hcr1
    have hq_pos : 0 < Real.log (r n) / Real.log (c₁ * r n) := div_pos_of_neg_of_neg hlogr hlogc
    have hdiv_le : Real.log (μ.real (C n)) / Real.log (r n) ≤
        Real.log (μ.real (Metric.ball x (c₁ * r n))) / Real.log (r n) :=
      div_le_div_of_nonpos_of_le hlogr.le <| Real.log_le_log (ENNReal.toReal_pos hpos1.ne' hfin1)
        (ENNReal.toReal_mono (measure_lt_top μ _).ne (measure_mono (hsub n).1))
    rw [pointwiseDimRatio_of_ne_zero_of_ne_top hpos1.ne' hfin1]
    by_cases hneg : Real.log (μ.real (C n)) / Real.log (r n) ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hneg, mul_zero]; exact zero_le
    · rw [← ENNReal.ofReal_mul hq_pos.le]
      refine ENNReal.ofReal_le_ofReal <| (mul_le_mul_of_nonneg_left hdiv_le hq_pos.le).trans_eq ?_
      field_simp [hlogr.ne, hlogc.ne]
  have hup_ev : ∀ᶠ n in atTop,
      pointwiseDimRatio μ x (c₂ * r n) ≤
        ENNReal.ofReal (Real.log (r n) / Real.log (c₂ * r n)) *
          ENNReal.ofReal (Real.log (μ.real (C n)) / Real.log (r n)) := by
    filter_upwards [hev_lt1] with n ⟨hr1, _, hcr2⟩
    have hposC : 0 < μ (C n) :=
      (hball_pos (c₁ * r n) (hr₁_pos n)).trans_le (measure_mono (hsub n).1)
    have hpos2 : 0 < μ (Metric.ball x (c₂ * r n)) := hposC.trans_le (measure_mono (hsub n).2)
    have hfin2 : μ (Metric.ball x (c₂ * r n)) ≠ ⊤ := (measure_lt_top μ _).ne
    have hlogr : Real.log (r n) < 0 := Real.log_neg (hr_pos n) hr1
    have hlogc : Real.log (c₂ * r n) < 0 := Real.log_neg (hr₂_pos n) hcr2
    have hq_pos : 0 < Real.log (r n) / Real.log (c₂ * r n) := div_pos_of_neg_of_neg hlogr hlogc
    have hdiv_le : Real.log (μ.real (Metric.ball x (c₂ * r n))) / Real.log (r n) ≤
        Real.log (μ.real (C n)) / Real.log (r n) :=
      div_le_div_of_nonpos_of_le hlogr.le <| Real.log_le_log
        (ENNReal.toReal_pos hposC.ne' (measure_lt_top μ _).ne)
        (ENNReal.toReal_mono hfin2 (measure_mono (hsub n).2))
    rw [pointwiseDimRatio_of_ne_zero_of_ne_top hpos2.ne' hfin2]
    have hmul : Real.log (μ.real (Metric.ball x (c₂ * r n))) / Real.log (c₂ * r n) ≤
        (Real.log (r n) / Real.log (c₂ * r n)) *
          (Real.log (μ.real (C n)) / Real.log (r n)) := by
      convert mul_le_mul_of_nonneg_left hdiv_le hq_pos.le using 1
      field_simp [hlogr.ne, hlogc.ne]
    by_cases hneg : Real.log (μ.real (Metric.ball x (c₂ * r n))) / Real.log (c₂ * r n) ≤ 0
    · rw [ENNReal.ofReal_eq_zero.mpr hneg]; exact zero_le
    · exact (ENNReal.ofReal_le_ofReal hmul).trans_eq (ENNReal.ofReal_mul hq_pos.le)
  have hlo_bound : ENNReal.ofReal d ≤ lowerPointwiseDim μ x := by
    rw [lowerPointwiseDim_eq_liminf_of_ratio_bound μ x hc hr₁_pos hr₁_zero hr₁_step]
    exact (htend_enn hc₁).liminf_eq.symm.trans_le (liminf_le_liminf hlow_ev)
  have hhi_bound : upperPointwiseDim μ x ≤ ENNReal.ofReal d := by
    rw [upperPointwiseDim_eq_limsup_of_ratio_bound μ x hc hr₂_pos hr₂_zero hr₂_step]
    exact (limsup_le_limsup hup_ev).trans_eq (htend_enn hc₂).limsup_eq
  exact tendsto_of_le_liminf_of_limsup_le (hlo_bound.trans_eq rfl) (hhi_bound.trans_eq' rfl)

/-- Exponentially scaled nested-sets criterion (`r n = r₀ * exp (-n)` and
`-Real.log (μ.real (C n)) / n → d`). -/
theorem isExactDimensional_of_exp_nested_sets {X : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {d : ℝ} (hd : 0 ≤ d) {r₀ c₁ c₂ : ℝ} (hr₀ : 0 < r₀)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hC : ∀ᵐ x ∂μ, ∃ C : ℕ → Set X,
      (∀ n : ℕ, Metric.ball x (c₁ * (r₀ * Real.exp (-(n : ℝ)))) ⊆ C n ∧
        C n ⊆ Metric.ball x (c₂ * (r₀ * Real.exp (-(n : ℝ))))) ∧
        Tendsto (fun n : ℕ ↦ -Real.log (μ.real (C n)) / (n : ℝ)) atTop (𝓝 d)) :
    IsExactDimensional μ ∧
      upperMeasureHausdorffDim μ = ENNReal.ofReal d ∧
      lowerMeasureHausdorffDim μ = ENNReal.ofReal d := by
  let r : ℕ → ℝ := fun n ↦ r₀ * Real.exp (-(n : ℝ))
  have hr_pos : ∀ n, 0 < r n := fun n ↦ mul_pos hr₀ (Real.exp_pos _)
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot |>.comp
      tendsto_natCast_atTop_atTop).const_mul r₀
  have hr_step : ∀ n, Real.exp (-1) * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n := fun n ↦ by
    have heq : r (n + 1) = Real.exp (-1) * r n := by
      dsimp [r]; rw [Nat.cast_add, Nat.cast_one, neg_add, Real.exp_add]; ring
    rw [heq]
    exact ⟨le_rfl,
      mul_le_of_le_one_left (hr_pos n).le (Real.exp_le_one_iff.mpr (by norm_num))⟩
  refine isExactDimensional_of_nested_sets hμ hd hc₁ hc₂ (Real.exp_pos (-1)) hr_pos hr_zero
    hr_step ?_
  filter_upwards [hC] with x ⟨C, hsub, htend⟩
  refine ⟨C, hsub, ?_⟩
  have hratio : Tendsto (fun n : ℕ ↦ (-(n : ℝ)) / Real.log (r n)) atTop (𝓝 1) := by
    have hdiv :
        Tendsto (fun n : ℕ ↦ (Real.log r₀ / (-(n : ℝ)) + 1)⁻¹) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ Real.log r₀ / (-(n : ℝ)) + 1) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := Real.log r₀)).div_atBot
          (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).add_const (1 : ℝ)
      simpa using h0.inv₀ one_ne_zero
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlog : Real.log (r n) = Real.log r₀ + -(n : ℝ) := by
      dsimp [r]; rw [Real.log_mul hr₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [hlog]
    have h1 : (Real.log r₀ / -(n : ℝ) + 1) = (Real.log r₀ + -(n : ℝ)) / -(n : ℝ) := by
      field_simp [hn_ne]; ring
    rw [h1, inv_div]
  have hmul : Tendsto (fun n : ℕ ↦
      (-(n : ℝ) / Real.log (r n)) * (-Real.log (μ.real (C n)) / (n : ℝ)))
      atTop (𝓝 (1 * d)) := hratio.mul htend
  rw [one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

end ExactDimensional

/-! ### 4. Uniform-Integrability-to-Density and Lebesgue Density Positivity -/

section LlogLAndLebesgueDensity

private lemma tendsto_sum_finset {ι : Type*} (S : Finset ι) {f : ι → ℕ → ℝ}
    {a : ι → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def lloglPhi (κ t : ℝ) : ℝ := t * (Real.log (Real.exp 1 + t)) ^ κ

private lemma log_exp_one_add_ge_one {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ Real.log (Real.exp 1 + t) := by
  nth_rw 1 [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ht)

private lemma lloglPhi_nonneg {κ t : ℝ} (ht : 0 ≤ t) : 0 ≤ lloglPhi κ t :=
  mul_nonneg ht (Real.rpow_nonneg (zero_le_one.trans (log_exp_one_add_ge_one ht)) κ)

private lemma continuousOn_lloglPhi (κ : ℝ) : ContinuousOn (lloglPhi κ) (Ici 0) := by
  refine continuousOn_id.mul (ContinuousOn.rpow_const ?_ ?_)
  · exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦
      ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right ht)).ne'
  · exact fun t ht ↦ Or.inl ((zero_lt_one.trans_le (log_exp_one_add_ge_one ht)).ne')

private lemma monotoneOn_lloglPhi {κ : ℝ} (hκ : 0 ≤ κ) :
    MonotoneOn (lloglPhi κ) (Ici 0) := by
  intro x hx y hy hxy
  dsimp [lloglPhi]
  have hxL : 0 ≤ Real.log (Real.exp 1 + x) := zero_le_one.trans (log_exp_one_add_ge_one hx)
  have hlog : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
    Real.log_le_log ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right hx)) (by linarith)
  exact mul_le_mul hxy (Real.rpow_le_rpow hxL hlog hκ) (Real.rpow_nonneg hxL κ) hy

private lemma convexOn_lloglPhi {κ : ℝ} (hκ : 1 ≤ κ) :
    ConvexOn ℝ (Ici 0) (lloglPhi κ) := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hκ1 : 0 ≤ κ - 1 := sub_nonneg.mpr hκ
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hhasDeriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (lloglPhi κ)
      ((Real.log (Real.exp 1 + t)) ^ κ +
        κ * (t / (Real.exp 1 + t)) * (Real.log (Real.exp 1 + t)) ^ (κ - 1)) t := by
    intro t ht
    have hsum_pos : 0 < Real.exp 1 + t :=
      (Real.exp_pos 1).trans_le (le_add_of_nonneg_right ht.le)
    have hlog_pos : 0 < Real.log (Real.exp 1 + t) :=
      zero_lt_one.trans_le (log_exp_one_add_ge_one ht.le)
    have hlog_deriv :
        HasDerivAt (fun x ↦ Real.log (Real.exp 1 + x)) (1 / (Real.exp 1 + t)) t := by
      simpa [one_div] using
        HasDerivAt.log ((hasDerivAt_id t).const_add (Real.exp 1)) hsum_pos.ne'
    have hpow_deriv : HasDerivAt (fun x ↦ (Real.log (Real.exp 1 + x)) ^ κ)
        (κ * (Real.log (Real.exp 1 + t)) ^ (κ - 1) * (1 / (Real.exp 1 + t))) t := by
      convert HasDerivAt.rpow_const hlog_deriv (Or.inl hlog_pos.ne') using 1; ring
    convert (hasDerivAt_id t).mul hpow_deriv using 1
    · rfl
    · simp only [id_eq]; ring
  refine MonotoneOn.convexOn_of_deriv (convex_Ici (0 : ℝ)) (continuousOn_lloglPhi κ)
    (hint ▸ fun t ht ↦ (hhasDeriv t ht).differentiableAt.differentiableWithinAt) ?_
  rw [hint]
  intro x hx y hy hxy
  rw [(hhasDeriv x hx).deriv, (hhasDeriv y hy).deriv]
  have hxL : 0 ≤ Real.log (Real.exp 1 + x) := zero_le_one.trans (log_exp_one_add_ge_one hx.le)
  have hlog : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
    Real.log_le_log ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right hx.le)) (by linarith)
  have hfrac : x / (Real.exp 1 + x) ≤ y / (Real.exp 1 + y) := by
    have hxpos : 0 < Real.exp 1 + x :=
      (Real.exp_pos 1).trans_le (le_add_of_nonneg_right hx.le)
    have hypos : 0 < Real.exp 1 + y :=
      (Real.exp_pos 1).trans_le (le_add_of_nonneg_right hy.le)
    rw [div_le_div_iff₀ hxpos hypos]
    nlinarith [Real.exp_pos 1]
  have hmul : (x / (Real.exp 1 + x)) * (Real.log (Real.exp 1 + x)) ^ (κ - 1) ≤
      (y / (Real.exp 1 + y)) * (Real.log (Real.exp 1 + y)) ^ (κ - 1) :=
    mul_le_mul hfrac (Real.rpow_le_rpow hxL hlog hκ1) (Real.rpow_nonneg hxL (κ - 1))
      (div_nonneg hy.le ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right hy.le)).le)
  rw [mul_assoc κ, mul_assoc κ]
  exact add_le_add (Real.rpow_le_rpow hxL hlog hκ0) (mul_le_mul_of_nonneg_left hmul hκ0)

private lemma exists_cc_approx_open (μ : Measure ℝ) [IsFiniteMeasure μ]
    {U : Set ℝ} (hUo : IsOpen U) (hUne : Uᶜ.Nonempty) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ k, Continuous (φ k)) ∧
      (∀ k, HasCompactSupport (φ k)) ∧
      (∀ k x, 0 ≤ φ k x ∧ φ k x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      Tendsto (fun k ↦ ∫ x, φ k x ∂μ) atTop (𝓝 (μ.real U)) := by
  let φ : ℕ → ℝ → ℝ := fun k x ↦
    min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ) * max 0 (min 1 (((k : ℝ) + 1) - |x|))
  have hcont : ∀ k, Continuous (φ k) := fun k ↦
    (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))).mul
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs)))
  have hsupp : ∀ k, HasCompactSupport (φ k) := fun k ↦ by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -((k : ℝ) + 1)) (b := (k : ℝ) + 1)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hne : max 0 (min 1 (((k : ℝ) + 1) - |x|)) ≠ 0 := fun h0 ↦ hx (by simp [φ, h0])
    have hpos : 0 < ((k : ℝ) + 1) - |x| := by
      by_contra! hle
      exact hne (max_eq_left (le_trans (min_le_right _ _) hle))
    exact mem_Icc.mpr (abs_le.mp (by linarith))
  have hbdd : ∀ k x, 0 ≤ φ k x ∧ φ k x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x := fun k x ↦ by
    have h1_nn : 0 ≤ min 1 (((k : ℝ) + 1) * Metric.infDist x Uᶜ) :=
      le_min zero_le_one (mul_nonneg (by positivity) Metric.infDist_nonneg)
    have h2_nn : 0 ≤ max 0 (min 1 (((k : ℝ) + 1) - |x|)) := le_max_left _ _
    have h2_le : max 0 (min 1 (((k : ℝ) + 1) - |x|)) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    refine ⟨mul_nonneg h1_nn h2_nn, ?_⟩
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2_nn).trans (by linarith)
    · rw [indicator_of_notMem hxU]
      simp [φ, Metric.infDist_zero_of_mem (mem_compl hxU)]
  have htend :
      ∀ x, Tendsto (fun k ↦ φ k x) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
    by_cases hxU : x ∈ U
    · rw [indicator_of_mem hxU]
      have hinf_pos : 0 < Metric.infDist x Uᶜ := by
        rw [← Metric.infDist_pos_iff_notMem_closure hUne, hUo.isClosed_compl.closure_eq]
        exact not_not.mpr hxU
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / Metric.infDist x Uᶜ)
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun k hk ↦ ?_
      have hk1 : 1 ≤ ((k : ℝ) + 1) * Metric.infDist x Uᶜ := by
        have hlt : 1 / Metric.infDist x Uᶜ < (k : ℝ) + 1 := hN₁.trans_le (by
          exact_mod_cast ((le_max_left N₁ N₂).trans hk).trans (Nat.le_succ k))
        exact (div_lt_iff₀ hinf_pos).mp hlt |>.le
      have hk2 : 1 ≤ ((k : ℝ) + 1) - |x| := by
        have hlt : |x| < (k : ℝ) :=
          hN₂.trans_le (by exact_mod_cast (le_max_right N₁ N₂).trans hk)
        linarith
      simp [φ, min_eq_left hk1, min_eq_left hk2]
    · rw [indicator_of_notMem hxU]
      simp [φ, Metric.infDist_zero_of_mem (mem_compl hxU)]
  have hμ_tend : Tendsto (fun k ↦ ∫ x, φ k x ∂μ) atTop (𝓝 (μ.real U)) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hcont k).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hbdd k x).1]
        exact (hbdd k x).2.trans (indicator_le_self' (fun _ _ ↦ zero_le_one) x))
      (Eventually.of_forall htend)
    rw [integral_indicator hUo.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at h
    exact h
  exact ⟨φ, hcont, hsupp, hbdd, hμ_tend⟩

private lemma integral_cc_mul_le_setIntegral {U : Set ℝ} (hUm : MeasurableSet U)
    {φ f : ℝ → ℝ} (hφc : Continuous φ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume)
    (hφ_bdd : ∀ x, 0 ≤ φ x ∧ φ x ≤ U.indicator (fun _ ↦ (1 : ℝ)) x) :
    ∫ x, φ x * f x ≤ ∫ x in U, f x := by
  have hφf_int : Integrable (fun x ↦ φ x * f x) volume :=
    hf_int.bdd_mul hφc.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hφ_bdd x).1]
      exact (hφ_bdd x).2.trans (indicator_le_self' (fun _ _ ↦ zero_le_one) x))
  rw [← integral_indicator hUm]
  refine integral_mono hφf_int (hf_int.indicator hUm) fun x ↦ ?_
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU]
    exact mul_le_of_le_one_left (hf_nn x) (by simpa [hxU] using (hφ_bdd x).2)
  · have h0 : φ x = 0 := le_antisymm (by simpa [hxU] using (hφ_bdd x).2) (hφ_bdd x).1
    simp [h0, hxU]

/-- **Uniform-integrability-to-density ($L \log^\kappa L$ weak-convergence regularity)**:
if `μ` is a finite Borel measure on `ℝ`, `f : ℕ → ℝ → ℝ` are nonnegative integrable
functions converging weakly against `C_c(ℝ, ℝ)` to `μ`, and
`∫ x, f n x * (Real.log (Real.exp 1 + f n x)) ^ κ ≤ C` (`κ ≥ 1`) holds uniformly with
integrable integrand, then `μ ≪ volume` and its Radon–Nikodym density
`g := (μ.rnDeriv volume).toReal` satisfies `0 ≤ g x`,
`Integrable (fun x ↦ g x * (Real.log (Real.exp 1 + g x)) ^ κ) volume`, and
`∫ x, g x * (Real.log (Real.exp 1 + g x)) ^ κ ≤ C`. -/
theorem absolutelyContinuous_volume_of_LlogL_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℕ → ℝ → ℝ} (hf_nn : ∀ n x, 0 ≤ f n x) (hf_int : ∀ n, Integrable (f n) volume)
    (hweak : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n ↦ ∫ x, φ x * f n x) atTop (𝓝 (∫ x, φ x ∂μ)))
    {κ C : ℝ} (hκ : 1 ≤ κ)
    (hLlogL_int :
      ∀ n, Integrable (fun x ↦ f n x * (Real.log (Real.exp 1 + f n x)) ^ κ) volume)
    (hLlogL_bound : ∀ n, ∫ x, f n x * (Real.log (Real.exp 1 + f n x)) ^ κ ≤ C) :
    μ ≪ volume ∧
      let g : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
      (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧
      Integrable (fun x ↦ g x * (Real.log (Real.exp 1 + g x)) ^ κ) volume ∧
      ∫ x, g x * (Real.log (Real.exp 1 + g x)) ^ κ ≤ C := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  have hC0 : 0 ≤ C :=
    (integral_nonneg fun x ↦ lloglPhi_nonneg (hf_nn 0 x)).trans (hLlogL_bound 0)
  have hopen_bound : ∀ (M : ℝ), 0 ≤ M → ∀ U : Set ℝ, IsOpen U → volume U < ⊤ →
      μ.real U ≤ M * volume.real U + C / (Real.log (Real.exp 1 + M)) ^ κ := by
    intro M hM U hUo hUvol
    have hUne : Uᶜ.Nonempty := by
      by_contra! h
      have hUeq : U = Set.univ := by rw [← compl_empty, ← compl_compl U, h]
      rw [hUeq, Real.volume_univ] at hUvol
      exact lt_irrefl ⊤ hUvol
    obtain ⟨φ, hφ_cont, hφ_supp, hφ_bdd, hμ_tend⟩ := exists_cc_approx_open μ hUo hUne
    refine le_of_tendsto hμ_tend (Eventually.of_forall fun k ↦ ?_)
    refine le_of_tendsto (hweak (φ k) (hφ_cont k) (hφ_supp k))
      (Eventually.of_forall fun n ↦ ?_)
    have hL_pos : 0 < (Real.log (Real.exp 1 + M)) ^ κ :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (log_exp_one_add_ge_one hM)) κ
    have hpt :
        ∀ x, f n x ≤ M + lloglPhi κ (f n x) / (Real.log (Real.exp 1 + M)) ^ κ := fun x ↦ by
      by_cases hfx : f n x ≤ M
      · exact hfx.trans (le_add_of_nonneg_right
          (div_nonneg (lloglPhi_nonneg (hf_nn n x)) hL_pos.le))
      · push Not at hfx
        have hlog_le : Real.log (Real.exp 1 + M) ≤ Real.log (Real.exp 1 + f n x) :=
          Real.log_le_log ((Real.exp_pos 1).trans_le (le_add_of_nonneg_right hM)) (by linarith)
        have hpow_le :
            (Real.log (Real.exp 1 + M)) ^ κ ≤ (Real.log (Real.exp 1 + f n x)) ^ κ :=
          Real.rpow_le_rpow (zero_le_one.trans (log_exp_one_add_ge_one hM)) hlog_le hκ0
        have hle : f n x ≤ lloglPhi κ (f n x) / (Real.log (Real.exp 1 + M)) ^ κ := by
          rw [le_div_iff₀ hL_pos]
          exact mul_le_mul_of_nonneg_left hpow_le (hf_nn n x)
        exact hle.trans (le_add_of_nonneg_left hM)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ M) U volume := integrableOn_const hUvol.ne
    have hPhi_int : Integrable (fun x ↦ lloglPhi κ (f n x)) volume := hLlogL_int n
    have hrhs_int : IntegrableOn
        (fun x ↦ M + lloglPhi κ (f n x) / (Real.log (Real.exp 1 + M)) ^ κ) U volume :=
      hconst_int.add ((hPhi_int.div_const _).integrableOn)
    calc ∫ x, φ k x * f n x
        ≤ ∫ x in U, f n x :=
          integral_cc_mul_le_setIntegral hUo.measurableSet (hφ_cont k) (hf_nn n) (hf_int n)
            (hφ_bdd k)
      _ ≤ ∫ x in U, (M + lloglPhi κ (f n x) / (Real.log (Real.exp 1 + M)) ^ κ) :=
          setIntegral_mono_on (hf_int n).integrableOn hrhs_int hUo.measurableSet fun x _ ↦ hpt x
      _ = M * volume.real U +
            (∫ x in U, lloglPhi κ (f n x)) / (Real.log (Real.exp 1 + M)) ^ κ := by
          rw [integral_add hconst_int ((hPhi_int.div_const _).integrableOn),
            setIntegral_const, smul_eq_mul, mul_comm, integral_div]
      _ ≤ M * volume.real U +
            (∫ x, lloglPhi κ (f n x)) / (Real.log (Real.exp 1 + M)) ^ κ :=
          add_le_add_right
            (div_le_div_of_nonneg_right
              (setIntegral_le_integral hPhi_int
                (Eventually.of_forall fun x ↦ lloglPhi_nonneg (hf_nn n x)))
              hL_pos.le)
            _
      _ ≤ M * volume.real U + C / (Real.log (Real.exp 1 + M)) ^ κ := by
          gcongr; exact hLlogL_bound n
  have hac : μ ≪ volume := by
    rw [Measure.AbsolutelyContinuous]
    intro A hA
    have hA_real : μ.real A = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      have hM_bound :
          ∀ M : ℝ, 0 ≤ M → μ.real A ≤ C / (Real.log (Real.exp 1 + M)) ^ κ := fun M hM ↦ by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let δ : ℝ := min 1 (ε / (M + 1))
        have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
        obtain ⟨U, hAU, hUo, hUvol⟩ := A.exists_isOpen_lt_of_lt (ENNReal.ofReal δ)
          (by rw [hA]; exact ENNReal.ofReal_pos.mpr hδ_pos)
        have hU_real : volume.real U ≤ δ := by
          rw [Measure.real, ← ENNReal.toReal_ofReal hδ_pos.le]
          exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hUvol.le
        calc μ.real A ≤ μ.real U := by
              simp only [Measure.real]
              exact ENNReal.toReal_mono (measure_ne_top μ U) (measure_mono hAU)
          _ ≤ M * volume.real U + C / (Real.log (Real.exp 1 + M)) ^ κ :=
              hopen_bound M hM U hUo (hUvol.trans ENNReal.ofReal_lt_top)
          _ ≤ M * (ε / (M + 1)) + C / (Real.log (Real.exp 1 + M)) ^ κ := by
              gcongr; exact hU_real.trans (min_le_right _ _)
          _ ≤ C / (Real.log (Real.exp 1 + M)) ^ κ + ε := by
              have hMε : M * (ε / (M + 1)) ≤ ε := by
                rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
              linarith
      have htend0 :
          Tendsto (fun M : ℝ ↦ C / (Real.log (Real.exp 1 + M)) ^ κ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop <| (tendsto_rpow_atTop (zero_lt_one.trans_le hκ)).comp <|
          Real.tendsto_log_atTop.comp <|
            tendsto_atTop_mono (fun M ↦ le_add_of_nonneg_left (Real.exp_pos 1).le) tendsto_id
      exact ge_of_tendsto htend0 (eventually_ge_atTop 0 |>.mono fun M hM ↦ hM_bound M hM)
    exact (ENNReal.toReal_eq_zero_iff (μ A)).mp hA_real |>.resolve_right (measure_ne_top μ A)
  let g : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hg_int : Integrable g volume :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top μ Set.univ))
  have hg_setInt : ∀ s : Set ℝ, ∫ x in s, g x = μ.real s := fun s ↦
    Measure.setIntegral_toReal_rnDeriv hac s
  let I : ℕ → ℤ → Set ℝ := fun m j ↦
    Set.Ioo ((j : ℝ) * (2 : ℝ)⁻¹ ^ m) (((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m)
  have hI_open : ∀ m j, IsOpen (I m j) := fun _ _ ↦ isOpen_Ioo
  have hI_vol : ∀ m j, volume (I m j) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ m) := fun m j ↦ by
    rw [Real.volume_Ioo]; congr 1; ring
  have hI_vol_real : ∀ m j, volume.real (I m j) = (2 : ℝ)⁻¹ ^ m := fun m j ↦ by
    rw [Measure.real, hI_vol m j, ENNReal.toReal_ofReal (by positivity)]
  have hI_vol_pos : ∀ m j, 0 < volume.real (I m j) := fun m j ↦ by rw [hI_vol_real]; positivity
  have hI_vol_lt : ∀ m j, volume (I m j) < ⊤ := fun m j ↦ hI_vol m j ▸ ENNReal.ofReal_lt_top
  have hI_disj : ∀ m : ℕ, Pairwise (Function.onFun Disjoint (I m)) := fun m i j hij ↦ by
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
    rcases lt_or_gt_of_ne hij with h | h
    · have hle : (i : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith [hxi.2, hxj.1, mul_le_mul_of_nonneg_right hle hpow_pos.le]
    · have hle : (j : ℝ) + 1 ≤ i := by exact_mod_cast Int.add_one_le_iff.mpr h
      linarith [hxj.2, hxi.1, mul_le_mul_of_nonneg_right hle hpow_pos.le]
  have havg_sum : ∀ (m N : ℕ),
      ∑ j ∈ Finset.Ico (-(N : ℤ) * 2 ^ m) ((N : ℤ) * 2 ^ m),
        lloglPhi κ (⨍ y in I m j, g y) * volume.real (I m j) ≤ C := fun m N ↦ by
    let S := Finset.Ico (-(N : ℤ) * 2 ^ m) ((N : ℤ) * 2 ^ m)
    choose φ hφ_cont hφ_supp hφ_bdd hμ_tend using fun j : ℤ ↦
      exists_cc_approx_open μ (hI_open m j)
        ⟨(j : ℝ) * (2 : ℝ)⁻¹ ^ m, fun h ↦ lt_irrefl _ h.1⟩
    have hk_bound : ∀ k : ℕ,
        ∑ j ∈ S, lloglPhi κ ((∫ x, φ j k x ∂μ) / volume.real (I m j)) *
          volume.real (I m j) ≤ C := fun k ↦ by
      have hn_bound : ∀ n : ℕ,
          ∑ j ∈ S, lloglPhi κ ((∫ x, φ j k x * f n x) / volume.real (I m j)) *
            volume.real (I m j) ≤ C := fun n ↦ by
        have hPhi_int : Integrable (fun x ↦ lloglPhi κ (f n x)) volume := hLlogL_int n
        have hterm : ∀ j : ℤ,
            lloglPhi κ ((∫ x, φ j k x * f n x) / volume.real (I m j)) *
              volume.real (I m j) ≤ ∫ x in I m j, lloglPhi κ (f n x) := fun j ↦ by
          have hφf_nn : 0 ≤ (∫ x, φ j k x * f n x) / volume.real (I m j) := div_nonneg
            (integral_nonneg fun x ↦ mul_nonneg (hφ_bdd j k x).1 (hf_nn n x))
            (hI_vol_pos m j).le
          have hdiv_le :
              (∫ x, φ j k x * f n x) / volume.real (I m j) ≤ ⨍ x in I m j, f n x := by
            rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (integral_cc_mul_le_setIntegral
              (hI_open m j).measurableSet (hφ_cont j k) (hf_nn n) (hf_int n) (hφ_bdd j k))
              (hI_vol_pos m j).le
          have hjensen : lloglPhi κ (⨍ x in I m j, f n x) ≤
              ⨍ x in I m j, lloglPhi κ (f n x) :=
            (convexOn_lloglPhi hκ).map_set_average_le (continuousOn_lloglPhi κ) isClosed_Ici
              (hI_vol m j ▸ (ENNReal.ofReal_pos.mpr (by positivity)).ne') (hI_vol_lt m j).ne
              (Eventually.of_forall fun x ↦ hf_nn n x)
              (hf_int n).integrableOn hPhi_int.integrableOn
          calc lloglPhi κ ((∫ x, φ j k x * f n x) / volume.real (I m j)) * volume.real (I m j)
              ≤ (⨍ x in I m j, lloglPhi κ (f n x)) * volume.real (I m j) :=
                mul_le_mul_of_nonneg_right
                  ((monotoneOn_lloglPhi hκ0 hφf_nn (hφf_nn.trans hdiv_le) hdiv_le).trans hjensen)
                  (hI_vol_pos m j).le
            _ = ∫ x in I m j, lloglPhi κ (f n x) := by
                rw [setAverage_eq, smul_eq_mul, mul_comm, ← mul_assoc,
                  mul_inv_cancel₀ (hI_vol_pos m j).ne', one_mul]
        calc ∑ j ∈ S, lloglPhi κ ((∫ x, φ j k x * f n x) / volume.real (I m j)) *
                volume.real (I m j)
            ≤ ∑ j ∈ S, ∫ x in I m j, lloglPhi κ (f n x) :=
              Finset.sum_le_sum fun j _ ↦ hterm j
          _ = ∫ x in ⋃ j ∈ S, I m j, lloglPhi κ (f n x) := by
              rw [integral_biUnion_finset S (fun j _ ↦ (hI_open m j).measurableSet)
                (fun i _ j _ hij ↦ hI_disj m hij) (fun j _ ↦ hPhi_int.integrableOn)]
          _ ≤ ∫ x, lloglPhi κ (f n x) :=
              setIntegral_le_integral hPhi_int
                (Eventually.of_forall fun x ↦ lloglPhi_nonneg (hf_nn n x))
          _ ≤ C := hLlogL_bound n
      refine le_of_tendsto (tendsto_sum_finset S fun j _ ↦ ?_) (Eventually.of_forall hn_bound)
      exact ((continuousOn_lloglPhi κ _ (div_nonneg
        (integral_nonneg fun x ↦ (hφ_bdd j k x).1) (hI_vol_pos m j).le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hweak (φ j k) (hφ_cont j k) (hφ_supp j k)).div_const _)
            (Eventually.of_forall fun n ↦ div_nonneg
              (integral_nonneg fun x ↦ mul_nonneg (hφ_bdd j k x).1 (hf_nn n x))
              (hI_vol_pos m j).le))).mul_const _
    refine le_of_tendsto (tendsto_sum_finset S fun j _ ↦ ?_) (Eventually.of_forall hk_bound)
    rw [setAverage_eq, smul_eq_mul, hg_setInt, inv_mul_eq_div]
    exact ((continuousOn_lloglPhi κ _ (div_nonneg ENNReal.toReal_nonneg
      (hI_vol_pos m j).le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((hμ_tend j).div_const _) (Eventually.of_forall fun k ↦ div_nonneg
            (integral_nonneg fun x ↦ (hφ_bdd j k x).1) (hI_vol_pos m j).le))).mul_const _
  let gm : ℕ → ℝ → ℝ := fun m x ↦ ⨍ y in I m ⌊x * (2 : ℝ) ^ m⌋, g y
  have hgm_nn : ∀ m x, 0 ≤ gm m x := fun m x ↦ integral_nonneg fun y ↦ hg_nn y
  have hgm_meas : ∀ m, Measurable (gm m) := fun m ↦
    (measurable_from_top (f := fun j : ℤ ↦ ⨍ y in I m j, g y)).comp
      (Int.measurable_floor.comp (measurable_id.mul_const _))
  have hgm_bound :
      ∀ m, ∫⁻ x, ENNReal.ofReal (lloglPhi κ (gm m x)) ∂volume ≤ ENNReal.ofReal C := fun m ↦ by
    let U_N : ℕ → Set ℝ := fun N ↦
      ⋃ j ∈ Finset.Ico (-(N : ℤ) * 2 ^ m) ((N : ℤ) * 2 ^ m), I m j
    have hU_mono : Monotone U_N := fun N₁ N₂ hN ↦
      biUnion_subset_biUnion_left fun j hj ↦ by
        simp only [Finset.coe_Ico, mem_Ico] at hj ⊢
        have h2 : (0 : ℤ) ≤ 2 ^ m := by positivity
        have hN' : (N₁ : ℤ) ≤ N₂ := Int.ofNat_le.mpr hN
        exact ⟨by nlinarith, by nlinarith⟩
    let D : Set ℝ := ⋃ j : ℤ, {(j : ℝ) * (2 : ℝ)⁻¹ ^ m}
    have hD_null : volume D = 0 := measure_iUnion_null fun j ↦ Real.volume_singleton
    have hcov_compl : ∀ x ∉ D, x ∈ ⋃ N : ℕ, U_N N := fun x hxD ↦ by
      let j : ℤ := ⌊x * (2 : ℝ) ^ m⌋
      have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
      have hx_gt : (j : ℝ) * (2 : ℝ)⁻¹ ^ m < x :=
        lt_of_le_of_ne (by simpa [mul_assoc, ← mul_pow] using
          mul_le_mul_of_nonneg_right (Int.floor_le (x * (2 : ℝ) ^ m)) hinv_pos.le)
          fun heq ↦ hxD (mem_iUnion.mpr ⟨j, heq.symm⟩)
      have hx_lt : x < ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := by
        simpa [mul_assoc, ← mul_pow] using
          mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x * (2 : ℝ) ^ m)) hinv_pos
      obtain ⟨N, hN⟩ := exists_nat_gt (Int.natAbs j)
      have h2 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      have hN' : (Int.natAbs j : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr hN
      have hlo : -(N : ℤ) ≤ j := by rcases Int.natAbs_eq j with h | h <;> linarith
      have hhi : j < (N : ℤ) := by rcases Int.natAbs_eq j with h | h <;> linarith
      exact mem_iUnion.mpr ⟨N, mem_iUnion₂.mpr ⟨j, Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩,
        hx_gt, hx_lt⟩⟩
    have hUN_bound : ∀ N : ℕ,
        ∫⁻ x in U_N N, ENNReal.ofReal (lloglPhi κ (gm m x)) ∂volume ≤ ENNReal.ofReal C := by
      intro N
      let S := Finset.Ico (-(N : ℤ) * 2 ^ m) ((N : ℤ) * 2 ^ m)
      change ∫⁻ x in ⋃ j ∈ S, I m j, ENNReal.ofReal (lloglPhi κ (gm m x)) ∂volume ≤
        ENNReal.ofReal C
      rw [lintegral_biUnion_finset (fun i _ j _ hij ↦ hI_disj m hij)
        (fun j _ ↦ (hI_open m j).measurableSet)]
      have hterm_eq : ∀ j ∈ S,
          ∫⁻ x in I m j, ENNReal.ofReal (lloglPhi κ (gm m x)) ∂volume =
            ENNReal.ofReal (lloglPhi κ (⨍ y in I m j, g y) * volume.real (I m j)) := by
        intro j _
        have hcongr : Set.EqOn (fun x ↦ ENNReal.ofReal (lloglPhi κ (gm m x)))
            (fun _ ↦ ENNReal.ofReal (lloglPhi κ (⨍ y in I m j, g y))) (I m j) := fun x hx ↦ by
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hx1 : (j : ℝ) ≤ x * (2 : ℝ) ^ m := by
            simpa [mul_assoc, ← mul_pow] using
              mul_le_mul_of_nonneg_right hx.1.le hpow_pos.le
          have hx2 : x * (2 : ℝ) ^ m < (j : ℝ) + 1 := by
            simpa [mul_assoc, ← mul_pow] using mul_lt_mul_of_pos_right hx.2 hpow_pos
          simp [gm, Int.floor_eq_iff.mpr ⟨hx1, hx2⟩]
        have hnn : 0 ≤ lloglPhi κ (⨍ y in I m j, g y) :=
          lloglPhi_nonneg (integral_nonneg fun y ↦ hg_nn y)
        rw [setLIntegral_congr_fun (hI_open m j).measurableSet hcongr, setLIntegral_const,
          ← ENNReal.ofReal_toReal (hI_vol_lt m j).ne, ← ENNReal.ofReal_mul hnn]
        rfl
      calc ∑ j ∈ S, ∫⁻ x in I m j, ENNReal.ofReal (lloglPhi κ (gm m x)) ∂volume
          = ∑ j ∈ S, ENNReal.ofReal (lloglPhi κ (⨍ y in I m j, g y) *
              volume.real (I m j)) := Finset.sum_congr rfl hterm_eq
        _ = ENNReal.ofReal
              (∑ j ∈ S, lloglPhi κ (⨍ y in I m j, g y) * volume.real (I m j)) :=
            (ENNReal.ofReal_sum_of_nonneg fun j _ ↦ mul_nonneg
              (lloglPhi_nonneg (integral_nonneg fun y ↦ hg_nn y)) (hI_vol_pos m j).le).symm
        _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (havg_sum m N)
    let F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (lloglPhi κ (gm m x))
    have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp ((hgm_meas m).mul
      ((Real.continuous_rpow_const hκ0).measurable.comp
        (Real.measurable_log.comp (measurable_const.add (hgm_meas m)))))
    have hU_meas : ∀ N, MeasurableSet (U_N N) := fun N ↦
      Finset.measurableSet_biUnion _ fun j _ ↦ (hI_open m j).measurableSet
    have hfull : ∫⁻ x, F x ∂volume = ∫⁻ x in ⋃ N : ℕ, U_N N, F x ∂volume := by
      rw [← setLIntegral_univ]
      refine setLIntegral_congr <| ae_eq_set.mpr ⟨measure_mono_null
        (fun x ⟨_, hx⟩ ↦ by by_contra hxD; exact hx (hcov_compl x hxD)) hD_null,
        measure_mono_null (fun x ⟨_, hnu⟩ ↦ False.elim (hnu (mem_univ x))) measure_empty⟩
    have hsup_eq :
        (⋃ N : ℕ, U_N N).indicator F = fun x ↦ ⨆ N : ℕ, (U_N N).indicator F x := by
      ext x
      by_cases hx : x ∈ ⋃ N : ℕ, U_N N
      · obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp hx
        rw [indicator_of_mem hx]
        exact le_antisymm ((indicator_of_mem hN₀ F).symm.le.trans
          (le_iSup (fun N ↦ (U_N N).indicator F x) N₀))
          (iSup_le fun N ↦ indicator_le_self' (fun _ _ ↦ bot_le) x)
      · rw [indicator_of_notMem hx]
        simp [fun N ↦ indicator_of_notMem (fun hN ↦ hx (mem_iUnion.mpr ⟨N, hN⟩)) F]
    rw [hfull, ← lintegral_indicator (MeasurableSet.iUnion hU_meas), hsup_eq,
      lintegral_iSup (fun N ↦ hF_meas.indicator (hU_meas N))
        (fun _ _ hN x ↦ indicator_le_indicator_of_subset (hU_mono hN) (fun _ ↦ bot_le) x)]
    refine iSup_le fun N ↦ ?_
    rw [lintegral_indicator (hU_meas N)]
    exact hUN_bound N
  have hlebesgue : ∀ᵐ x ∂volume, Tendsto (fun m ↦ gm m x) atTop (𝓝 (g x)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume)
      hg_int.locallyIntegrable 1] with x hx_diff
    let w : ℕ → ℝ := fun m ↦ ((⌊x * (2 : ℝ) ^ m⌋ : ℝ) + 1 / 2) * (2 : ℝ)⁻¹ ^ m
    let δ : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m
    have hδ_tend : Tendsto δ atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          rw [show δ = fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m by
            funext m; simp [δ, one_div]]
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (1 / 2 : ℝ))
        (Eventually.of_forall fun m ↦ mul_pos (by norm_num) (pow_pos (by norm_num) m))
    have hx_mem : ∀ᶠ m in atTop, x ∈ Metric.closedBall (w m) (1 * δ m) :=
      Eventually.of_forall fun m ↦ by
        rw [one_mul, Metric.mem_closedBall, Real.dist_eq, abs_le]
        have hpow : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
        have h1 : (⌊x * (2 : ℝ) ^ m⌋ : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x := by
          simpa [mul_assoc, ← mul_pow] using
            mul_le_mul_of_nonneg_right (Int.floor_le (x * (2 : ℝ) ^ m)) hpow.le
        have h2 : x < ((⌊x * (2 : ℝ) ^ m⌋ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m := by
          simpa [mul_assoc, ← mul_pow] using
            mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x * (2 : ℝ) ^ m)) hpow
        dsimp [w, δ]; constructor <;> linarith
    refine (hx_diff w δ hδ_tend hx_mem).congr fun m ↦ ?_
    have hcb_eq : Metric.closedBall (w m) (δ m) = Set.Icc ((⌊x * (2 : ℝ) ^ m⌋ : ℝ) *
        (2 : ℝ)⁻¹ ^ m) (((⌊x * (2 : ℝ) ^ m⌋ : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m) := by
      rw [Real.closedBall_eq_Icc]; congr 1 <;> dsimp [w, δ] <;> ring
    have hae_set :
        (I m ⌊x * (2 : ℝ) ^ m⌋ : Set ℝ) =ᵐ[volume] Metric.closedBall (w m) (δ m) :=
      hcb_eq ▸ Ioo_ae_eq_Icc
    dsimp [gm]
    rw [setAverage_eq, setAverage_eq, Measure.restrict_congr_set hae_set,
      measureReal_congr hae_set]
  have hPhi_g_meas : Measurable (fun x ↦ lloglPhi κ (g x)) :=
    hg_meas.mul ((Real.continuous_rpow_const hκ0).measurable.comp
      (Real.measurable_log.comp (measurable_const.add hg_meas)))
  have hPhi_gm_meas :
      ∀ m, Measurable (fun x ↦ ENNReal.ofReal (lloglPhi κ (gm m x))) := fun m ↦
    ENNReal.measurable_ofReal.comp ((hgm_meas m).mul
      ((Real.continuous_rpow_const hκ0).measurable.comp
        (Real.measurable_log.comp (measurable_const.add (hgm_meas m)))))
  have hPhi_g_lint : ∫⁻ x, ENNReal.ofReal (lloglPhi κ (g x)) ∂volume ≤ ENNReal.ofReal C := by
    have hae_liminf : ∀ᵐ x ∂volume, ENNReal.ofReal (lloglPhi κ (g x)) ≤
        Filter.liminf (fun m ↦ ENNReal.ofReal (lloglPhi κ (gm m x))) atTop := by
      filter_upwards [hlebesgue] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        ((continuousOn_lloglPhi κ _ (hg_nn x)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
            (Eventually.of_forall fun m ↦ hgm_nn m x)))).liminf_eq.ge
    calc ∫⁻ x, ENNReal.ofReal (lloglPhi κ (g x)) ∂volume
        ≤ ∫⁻ x, Filter.liminf (fun m ↦ ENNReal.ofReal (lloglPhi κ (gm m x))) atTop ∂volume :=
          lintegral_mono_ae hae_liminf
      _ ≤ Filter.liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal (lloglPhi κ (gm m x)) ∂volume) atTop :=
          lintegral_liminf_le hPhi_gm_meas
      _ ≤ ENNReal.ofReal C :=
          Filter.liminf_le_of_frequently_le' (Eventually.of_forall hgm_bound).frequently
  have hPhi_g_int : Integrable (fun x ↦ lloglPhi κ (g x)) volume := by
    refine ⟨hPhi_g_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lloglPhi_nonneg (hg_nn x))]]
    exact hPhi_g_lint.trans_lt ENNReal.ofReal_lt_top
  have hPhi_g_le : ∫ x, lloglPhi κ (g x) ≤ C := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ lloglPhi_nonneg (hg_nn x))
      hPhi_g_meas.aestronglyMeasurable, ← ENNReal.toReal_ofReal hC0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hPhi_g_lint
  exact ⟨hac, hg_nn, hg_int, hPhi_g_int, hPhi_g_le⟩

/-- Bounded-continuous-function variant of `absolutelyContinuous_volume_of_LlogL_bound`. -/
theorem absolutelyContinuous_volume_of_LlogL_bound_bcf {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℕ → ℝ → ℝ} (hf_nn : ∀ n x, 0 ≤ f n x) (hf_int : ∀ n, Integrable (f n) volume)
    (hweak : ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ ∫ x, φ x * f n x) atTop (𝓝 (∫ x, φ x ∂μ)))
    {κ C : ℝ} (hκ : 1 ≤ κ)
    (hLlogL_int :
      ∀ n, Integrable (fun x ↦ f n x * (Real.log (Real.exp 1 + f n x)) ^ κ) volume)
    (hLlogL_bound : ∀ n, ∫ x, f n x * (Real.log (Real.exp 1 + f n x)) ^ κ ≤ C) :
    μ ≪ volume ∧
      let g : ℝ → ℝ := fun x ↦ (μ.rnDeriv volume x).toReal
      (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧
      Integrable (fun x ↦ g x * (Real.log (Real.exp 1 + g x)) ^ κ) volume ∧
      ∫ x, g x * (Real.log (Real.exp 1 + g x)) ^ κ ≤ C := by
  refine absolutelyContinuous_volume_of_LlogL_bound hf_nn hf_int
    (fun φ hφ_cont hφ_supp ↦ ?_) hκ hLlogL_int hLlogL_bound
  have hbdd : ∃ C, ∀ x y, dist (φ x) (φ y) ≤ C := by
    classical
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨M, hM⟩ := hφ_supp.isCompact.exists_bound_of_continuousOn hφ_cont.continuousOn
      refine ⟨2 * max M 0, fun x y ↦ ?_⟩
      have hnorm : ∀ z, ‖φ z‖ ≤ max M 0 := fun z ↦
        if hz : z ∈ tsupport φ then (hM z hz).trans (le_max_left _ _)
        else by simp [image_eq_zero_of_notMem_tsupport hz]
      exact (dist_le_norm_add_norm (φ x) (φ y)).trans (by linarith [hnorm x, hnorm y])
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun x y ↦ ?_⟩
      simp [image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty x),
        image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty y)]
  exact hweak ⟨⟨φ, hφ_cont⟩, hbdd⟩

/-- **Lebesgue density positivity**: if `g : ℝ → ℝ` is integrable and `E : Set ℝ` satisfies
`0 < Filter.limsup (fun r ↦ (volume ({x | 0 < g x} ∩ closedBall y r)).toReal / (2 * r))`
along `𝓝[>] 0` for every `y ∈ E`, then `volume (E \ {x | 0 < g x}) = 0`. -/
theorem ae_pos_density_of_limsup_pos {g : ℝ → ℝ} (hg : Integrable g volume) {E : Set ℝ}
    (hlim : ∀ y ∈ E, 0 < Filter.limsup
      (fun r : ℝ ↦ (volume ({x : ℝ | 0 < g x} ∩ Metric.closedBall y r)).toReal / (2 * r))
      (𝓝[>] 0)) :
    volume (E \ {x : ℝ | 0 < g x}) = 0 := by
  let S : Set ℝ := {x : ℝ | 0 < g x}
  have hS_nullMeas : NullMeasurableSet S volume :=
    hg.aemeasurable.nullMeasurable (measurableSet_Ioi (a := (0 : ℝ)))
  have hdens :=
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure ℝ)) Sᶜ 0
  have hae_zero : ∀ᵐ y ∂(volume.restrict Sᶜ),
      Filter.limsup (fun r : ℝ ↦ (volume (S ∩ Metric.closedBall y r)).toReal / (2 * r))
        (𝓝[>] 0) ≤ 0 := by
    filter_upwards [hdens] with y hy
    have hy_tend := hy (fun _ ↦ y) (fun r ↦ r) tendsto_id
      (Eventually.of_forall fun r ↦ by rw [zero_mul]; exact Metric.mem_closedBall_self le_rfl)
    have hy_real : Tendsto (fun r : ℝ ↦
        (volume (Sᶜ ∩ Metric.closedBall y r) / volume (Metric.closedBall y r)).toReal)
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.toReal_one] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hy_tend
    have hcompl_tend : Tendsto (fun r : ℝ ↦
        (volume (S ∩ Metric.closedBall y r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hy_real
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hcb_eq : volume (Metric.closedBall y r) = ENNReal.ofReal (2 * r) :=
        Real.volume_closedBall y r
      have hcb_ne0 : volume (Metric.closedBall y r) ≠ 0 := by
        rw [hcb_eq]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      have hcb_top : volume (Metric.closedBall y r) ≠ ⊤ := by
        rw [hcb_eq]; exact ENNReal.ofReal_ne_top
      have hadd : volume (S ∩ Metric.closedBall y r) + volume (Sᶜ ∩ Metric.closedBall y r) =
          volume (Metric.closedBall y r) := by
        rw [inter_comm S, inter_comm Sᶜ]
        exact measure_inter_add_sdiff₀ (Metric.closedBall y r) hS_nullMeas
      have hdiv_add :
          (volume (S ∩ Metric.closedBall y r) / volume (Metric.closedBall y r)).toReal +
            (volume (Sᶜ ∩ Metric.closedBall y r) / volume (Metric.closedBall y r)).toReal =
              1 := by
        rw [← ENNReal.toReal_add
          (ENNReal.div_lt_top ((measure_mono inter_subset_right).trans_lt hcb_top.lt_top).ne
            hcb_ne0).ne
          (ENNReal.div_lt_top ((measure_mono inter_subset_right).trans_lt hcb_top.lt_top).ne
            hcb_ne0).ne,
          ← ENNReal.add_div, hadd, ENNReal.div_self hcb_ne0 hcb_top, ENNReal.toReal_one]
      have hLHS : (volume (S ∩ Metric.closedBall y r)).toReal / (2 * r) =
          (volume (S ∩ Metric.closedBall y r) / volume (Metric.closedBall y r)).toReal := by
        rw [ENNReal.toReal_div, hcb_eq, ENNReal.toReal_ofReal (by positivity)]
      linarith
    exact hcompl_tend.limsup_eq.le
  have hsub_null : (volume.restrict Sᶜ) (E \ S) = 0 := by
    have hsub : E \ S ⊆ {y : ℝ | ¬ Filter.limsup
        (fun r : ℝ ↦ (volume (S ∩ Metric.closedBall y r)).toReal / (2 * r))
        (𝓝[>] 0) ≤ 0} := fun y hy hle ↦ (hlim y hy.1).not_ge hle
    exact measure_mono_null hsub (ae_iff.mp hae_zero)
  have hsub_compl : E \ S ⊆ Sᶜ := fun _ hx ↦ hx.2
  rwa [Measure.restrict_apply₀' hS_nullMeas.compl, inter_eq_left.mpr hsub_compl] at hsub_null

end LlogLAndLebesgueDensity

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Planar slicing witness: almost every horizontal fiber of the unit square `[0, 1] × [0, 1]`
in `ℝ × ℝ` has Hausdorff dimension at most `1`. -/
theorem ae_dimH_unitSquare_slice_le :
    ∀ᵐ y : ℝ ∂volume,
      dimH ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∩ Prod.fst ⁻¹' {y}) ≤ 1 := by
  have hslice := ae_dimH_inter_preimage_le_of_lipschitz
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (LipschitzWith.prod_fst : LipschitzWith 1 Prod.fst)
  have hdim_le : dimH (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) ≤ 2 :=
    (dimH_mono (subset_univ _)).trans_eq
      ((Real.dimH_univ_eq_finrank (ℝ × ℝ)).trans (by norm_num))
  filter_upwards [hslice] with y hy
  exact hy.trans (tsub_le_iff_right.mpr (hdim_le.trans (by norm_num)))

/-- Product Frostman witness: `(volume.restrict (Icc 0 1)).prod (volume.restrict (Icc 0 1))`
is a `(2, 4, 1)`-Frostman measure on `ℝ × ℝ`. -/
theorem isFrostmanMeasure_volume_Icc_prod :
    IsFrostmanMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
      2 4 1 := by
  simpa [show (2 : ℝ≥0∞) * 2 = 4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using
    isFrostmanMeasure_volume_restrict_Icc.prod zero_le_one zero_le_one
      isFrostmanMeasure_volume_restrict_Icc

/-- Finite Riesz energy witness on `ℝ × ℝ`: the product measure of `volume|_{[0, 1]}` has
finite Riesz `1`-energy. -/
theorem lintegral_edist_rpow_neg_lt_top_volume_Icc_prod :
    ∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ, edist p q ^ (-(1 : ℝ))
      ∂((volume.restrict (Set.Icc 0 1)).prod (volume.restrict (Set.Icc 0 1)))
      ∂((volume.restrict (Set.Icc 0 1)).prod (volume.restrict (Set.Icc 0 1))) < ⊤ := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine lintegral_edist_rpow_neg_lt_top_of_ball_bound (s := 2) (t := 1) (C := 4) (r₀ := 1)
    zero_lt_one one_lt_two zero_lt_one fun ⟨x, y⟩ r hr ↦ ?_
  have hbound : ∀ z : ℝ, ∀ r' ∈ Set.Ioo (0 : ℝ) 1,
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.closedBall z r') ≤
        ENNReal.ofReal (2 * r' ^ (1 : ℝ)) := fun z r' _ ↦
    (Measure.restrict_apply_le _ _).trans_eq (by rw [Real.volume_closedBall]; simp)
  exact (measure_mono Metric.ball_subset_closedBall).trans <| by
    simpa [show (2 : ℝ) * 2 = 4 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] using
      isFrostmanMeasure_prod (C₁ := 2) (C₂ := 2) (s₁ := 1) (s₂ := 1) (r₀ := 1)
        zero_le_two hbound hbound x y hr

/-- Exact-dimensionality positive witness: `volume|_{[0, 1]}` on `ℝ` is exact dimensional with
Hausdorff dimension `1`. -/
theorem isExactDimensional_volume_Icc :
    IsExactDimensional (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      upperMeasureHausdorffDim (volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine ⟨?_, hasMeasureHausdorffDim_volume_Icc.2⟩
  rw [isExactDimensional_iff, hasMeasureHausdorffDim_volume_Icc.2]
  have hae_Ioo :
      ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), x ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Ioo (0 : ℝ) 1)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Ioo.compl]
    have hsub : (Set.Ioo (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) :=
      fun x ⟨h1, h2⟩ ↦ by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at h1
        exact h1.elim (fun h ↦ Or.inl (le_antisymm h h2.1))
          (fun h ↦ Or.inr (le_antisymm h2.2 h))
    exact measure_mono_null hsub
      ((Set.finite_insert.mpr (Set.finite_singleton (1 : ℝ))).measure_zero volume)
  filter_upwards [hae_Ioo] with x hx
  have hev :
      (fun r ↦ pointwiseDimRatio (volume.restrict (Set.Icc (0 : ℝ) 1)) x r) =ᶠ[𝓝[>] 0]
        (fun r ↦ pointwiseDimRatio (volume : Measure ℝ) x r) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hx.1 (sub_pos.mpr hx.2))] with r hr
    have hsub : Metric.ball x r ⊆ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      exact ⟨by linarith [hr.2.trans_le (min_le_left _ _)],
        by linarith [hr.2.trans_le (min_le_right _ _)]⟩
    simp only [pointwiseDimRatio_def, Measure.real,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hsub]
  exact (tendsto_of_le_liminf_of_limsup_le
    (by rw [← lowerPointwiseDim_def, lowerPointwiseDim_volume])
    (by rw [← upperPointwiseDim_def, upperPointwiseDim_volume])).congr' hev.symm

/-- Exact-dimensionality negative witness: `volume|_{[0, 1]} + δ_2` on `ℝ` is not exact
dimensional. -/
theorem not_isExactDimensional_volume_Icc_add_dirac :
    ¬ IsExactDimensional (volume.restrict (Set.Icc (0 : ℝ) 1) + Measure.dirac (2 : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) + Measure.dirac (2 : ℝ)
  intro h
  have hfin : IsFiniteMeasure μ := ⟨by
    change (volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ + Measure.dirac (2 : ℝ) Set.univ < ⊤
    simp [Real.volume_Icc]⟩
  have hμ0 : μ ≠ 0 := fun h0 ↦ by
    have h1 : μ {2} = 0 := by simp [h0]
    have hpos : (1 : ℝ≥0∞) ≤
        (volume.restrict (Set.Icc (0 : ℝ) 1)) {2} + Measure.dirac (2 : ℝ) {2} := by simp
    exact absurd (hpos.trans_eq h1) (by norm_num)
  exact not_exists_hasMeasureHausdorffDim_volume_Icc_add_dirac.2.2
    ⟨upperMeasureHausdorffDim μ, h.hasMeasureHausdorffDim hμ0⟩

/-- Lebesgue density positivity witness for the indicator of `[0, 1]`. -/
theorem ae_pos_density_indicator_Icc_witness :
    volume ((Set.Icc (0 : ℝ) 1) \
      {x : ℝ | 0 < (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x}) = 0 := by
  refine ae_pos_density_of_limsup_pos (g := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)))
    ((integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc)
    fun y hy ↦ ?_
  have hsupp : {x : ℝ | 0 < (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x} =
      Set.Icc (0 : ℝ) 1 := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [hsupp]
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, (1 / 2 : ℝ) ≤
      (volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r)).toReal / (2 * r) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hr_pos : 0 < r := hr.1
    have hsub : (if y ≤ 1 / 2 then Set.Icc y (y + r) else Set.Icc (y - r) y) ⊆
        Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r := by
      split_ifs with hyhalf
      · intro z hz
        exact ⟨⟨by linarith [hy.1, hz.1], by linarith [hz.2, hr.2]⟩, by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          exact ⟨by linarith [hz.1, hr.1], by linarith [hz.2, hr.1]⟩⟩
      · intro z hz
        exact ⟨⟨by linarith [hyhalf, hz.1, hr.2], by linarith [hy.2, hz.2]⟩, by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          exact ⟨by linarith [hz.1, hr.1], by linarith [hz.2, hr.1]⟩⟩
    have hvol : ENNReal.ofReal r ≤ volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) :=
      le_trans (by split_ifs <;> simp [Real.volume_Icc]) (measure_mono hsub)
    have hfin : volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_eq (Real.volume_closedBall y r) |>.trans_lt
        ENNReal.ofReal_lt_top).ne
    have hreal : r ≤ (volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r)).toReal := by
      have h := ENNReal.toReal_mono hfin hvol
      rwa [ENNReal.toReal_ofReal hr_pos.le] at h
    calc (1 / 2 : ℝ) = r / (2 * r) := by field_simp [hr_pos.ne']
      _ ≤ (volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r)).toReal / (2 * r) :=
          div_le_div_of_nonneg_right hreal (by positivity)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun r : ℝ ↦
      (volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r)).toReal / (2 * r)) :=
    ⟨1, eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ by
      have hle := (measure_mono (inter_subset_right (s := Set.Icc (0 : ℝ) 1)
        (t := Metric.closedBall y r))).trans_eq (Real.volume_closedBall y r)
      have hreal : (volume (Set.Icc (0 : ℝ) 1 ∩ Metric.closedBall y r)).toReal ≤ 2 * r := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)] at h
      exact (div_le_one (by positivity)).mpr hreal⟩
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_limsup_of_le hbdd fun b hb ↦ ?_)
  obtain ⟨r, hr1, hr2⟩ := (hev.and hb).exists
  exact hr1.trans hr2

end Witnesses

end MeasureTheory
