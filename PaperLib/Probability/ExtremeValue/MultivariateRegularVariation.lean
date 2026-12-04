module

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Probability.Quantile

import Mathlib.Probability.Distributions.Pareto
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Multivariate Regular Variation and High-Quantile Asymptotics

Multivariate regular variation for Borel measures on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι` via radial and directional upper-tail regular variation (Resnick 2007;
Girard and Stupfler 2015), univariate high-quantile blow-up and Potter-bound power-law rates,
exact tail-constant quantile normalization, directional quantile asymptotics for multivariate
regularly varying probability measures, and non-vacuity via symmetric radial Pareto mixtures.

## Main declarations

- `MeasureTheory.Measure.IsMultivariateRegularlyVarying`,
  `MeasureTheory.Measure.isMultivariateRegularlyVarying_def`,
  `MeasureTheory.Measure.isMultivariateRegularlyVarying_iff`,
  `MeasureTheory.Measure.IsMultivariateRegularlyVarying.pos`,
  `MeasureTheory.Measure.IsMultivariateRegularlyVarying.radial_isRegularlyVarying`,
  `MeasureTheory.Measure.IsMultivariateRegularlyVarying.inner_isRegularlyVarying`,
  `MeasureTheory.Measure.IsMultivariateRegularlyVarying.map_inner_rightTail_isRegularlyVarying`:
  multivariate regular variation on `EuclideanSpace ℝ ι` and its radial and directional right-tail
  projections.
- `MeasureTheory.Measure.tendsto_quantile_one_sub_atTop_of_isRegularlyVarying`,
  `MeasureTheory.Measure.eventually_quantile_one_sub_bounds_of_isRegularlyVarying`,
  `MeasureTheory.Measure.tendsto_quantile_one_sub_div_rpow_of_tendsto_tail`,
  `MeasureTheory.Measure.IsMultivariateRegularlyVarying.eventually_directional_quantile_bounds`:
  univariate and directional high-quantile divergence, Potter-bound power-law rates, and exact
  asymptotic normalization.
- `MeasureTheory.Measure.exists_isProbabilityMeasure_isMultivariateRegularlyVarying`,
  `MeasureTheory.Measure.not_isMultivariateRegularlyVarying_dirac`: non-vacuity via symmetric
  radial Pareto mixtures on `EuclideanSpace ℝ ι` and non-tautology via Dirac point masses.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace MeasureTheory.Measure

/-! ### 1. Multivariate Regular Variation on Euclidean Space -/

/-- A Borel measure `μ` on `EuclideanSpace ℝ ι` is *multivariate regularly varying* with tail
index `β > 0` if its radial upper tail `r ↦ μ.real {x | r < ‖x‖}` and every directional upper
tail `t ↦ μ.real {x | t < ⟪u, x⟫_ℝ}` along `u ∈ Metric.sphere 0 1` are regularly varying at
`+∞` with index `-β`. -/
@[expose] def IsMultivariateRegularlyVarying {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (β : ℝ) : Prop :=
  0 < β ∧
    Asymptotics.IsRegularlyVarying
      (fun r : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | r < ‖x‖}) (-β) ∧
    ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      Asymptotics.IsRegularlyVarying
        (fun t : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ})
        (-β)

/-- Definitional unfolding of `IsMultivariateRegularlyVarying`. -/
theorem isMultivariateRegularlyVarying_def {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (β : ℝ) :
    IsMultivariateRegularlyVarying μ β =
      (0 < β ∧
        Asymptotics.IsRegularlyVarying
          (fun r : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | r < ‖x‖}) (-β) ∧
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          Asymptotics.IsRegularlyVarying
            (fun t : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ})
            (-β)) := rfl

/-- Characterization of `IsMultivariateRegularlyVarying` by positivity of the tail index and
regular variation of the radial and directional upper tails. -/
@[simp, grind =]
theorem isMultivariateRegularlyVarying_iff {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (β : ℝ) :
    IsMultivariateRegularlyVarying μ β ↔
      0 < β ∧
        Asymptotics.IsRegularlyVarying
          (fun r : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | r < ‖x‖}) (-β) ∧
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
          Asymptotics.IsRegularlyVarying
            (fun t : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ})
            (-β) := Iff.rfl

/-- Strict positivity of the tail index of a multivariate regularly varying measure. -/
theorem IsMultivariateRegularlyVarying.pos {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {β : ℝ} (hμ : IsMultivariateRegularlyVarying μ β) :
    0 < β := hμ.1

/-- Regular variation of index `-β` for the radial upper tail `r ↦ μ.real {x | r < ‖x‖}`. -/
theorem IsMultivariateRegularlyVarying.radial_isRegularlyVarying {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {β : ℝ} (hμ : IsMultivariateRegularlyVarying μ β) :
    Asymptotics.IsRegularlyVarying
      (fun r : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | r < ‖x‖}) (-β) := hμ.2.1

/-- Regular variation of index `-β` for the directional upper tail
`t ↦ μ.real {x | t < ⟪u, x⟫_ℝ}` along `u ∈ Metric.sphere 0 1`. -/
theorem IsMultivariateRegularlyVarying.inner_isRegularlyVarying {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {β : ℝ} (hμ : IsMultivariateRegularlyVarying μ β)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ μ.real {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ})
      (-β) := hμ.2.2 u

private lemma measurable_inner_sphere {ι : Type*} [Fintype ι]
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Measurable (fun x : EuclideanSpace ℝ ι ↦ ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ) :=
  (continuous_const.inner continuous_id).measurable

private lemma map_inner_real_Ioi {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (t : ℝ) :
    (μ.map (fun x ↦ ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ)).real (Set.Ioi t) =
      μ.real {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ} := by
  rw [measureReal_def, Measure.map_apply (measurable_inner_sphere u) measurableSet_Ioi]
  rfl

/-- Regular variation of index `-β` for the pushed-forward directional right tail
`t ↦ (μ.map (fun x ↦ ⟪u, x⟫_ℝ)).real (Set.Ioi t)` along any unit direction `u`. -/
theorem IsMultivariateRegularlyVarying.map_inner_rightTail_isRegularlyVarying {ι : Type*}
    [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} {β : ℝ}
    (hμ : IsMultivariateRegularlyVarying μ β) (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Asymptotics.IsRegularlyVarying
      (fun t : ℝ ↦ (μ.map (fun x ↦ ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ)).real (Set.Ioi t)) (-β) := by
  simpa only [map_inner_real_Ioi] using hμ.inner_isRegularlyVarying u

/-! ### 2. Univariate and Directional High-Quantile Asymptotics -/

private lemma real_Ioi_eq_one_sub_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    ν.real (Set.Ioi x) = 1 - ProbabilityTheory.cdf ν x := by
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ProbabilityTheory.cdf_eq_real]

private lemma measurable_real_Ioi (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (fun t : ℝ ↦ ν.real (Set.Ioi t)) := by
  simp_rw [real_Ioi_eq_one_sub_cdf]
  exact measurable_const.sub (ProbabilityTheory.monotone_cdf ν).measurable

private lemma quantile_one_sub_le_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] {τ x : ℝ}
    (h0 : 0 < τ) (h1 : τ < 1) :
    ν.quantile (1 - τ) ≤ x ↔ ν.real (Set.Ioi x) ≤ τ := by
  rw [ν.quantile_le_iff (by linarith) (by linarith), real_Ioi_eq_one_sub_cdf]
  constructor <;> intro h <;> linarith

private lemma lt_quantile_one_sub_iff (ν : Measure ℝ) [IsProbabilityMeasure ν] {τ x : ℝ}
    (h0 : 0 < τ) (h1 : τ < 1) :
    x < ν.quantile (1 - τ) ↔ τ < ν.real (Set.Ioi x) := by
  rw [← not_le, quantile_one_sub_le_iff ν h0 h1, not_le]

private lemma tendsto_rpow_neg_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun τ : ℝ ↦ τ ^ (-α)) (𝓝[>] (0 : ℝ)) atTop := by
  refine ((tendsto_rpow_atTop hα).comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with τ hτ
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]

/-- If a Borel probability measure `ν` on `ℝ` has a regularly varying right tail of index `-β`
with `β > 0`, then its upper `(1 - τ)`-quantile diverges to `+∞` as `τ → 0⁺`. -/
theorem tendsto_quantile_one_sub_atTop_of_isRegularlyVarying
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ} (_hβ : 0 < β)
    (hrv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ ν.real (Set.Ioi t)) (-β)) :
    Tendsto (fun τ : ℝ ↦ ν.quantile (1 - τ)) (𝓝[>] (0 : ℝ)) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨T, hTM, hTpos⟩ := ((eventually_ge_atTop M).and hrv.eventually_pos).exists
  have hδ : 0 < min (1 / 2) (ν.real (Set.Ioi T)) := lt_min (by norm_num) hTpos
  filter_upwards [Ioo_mem_nhdsGT hδ] with τ hτ
  have hτ1 : τ < 1 := lt_of_lt_of_le (lt_of_lt_of_le hτ.2 (min_le_left _ _)) (by norm_num)
  have hτT : τ < ν.real (Set.Ioi T) := lt_of_lt_of_le hτ.2 (min_le_right _ _)
  exact hTM.trans ((lt_quantile_one_sub_iff ν hτ.1 hτ1).mpr hτT).le

/-- Potter-bound power-law rates for high quantiles: if `ν` is a Borel probability measure on `ℝ`
whose right tail `t ↦ ν.real (Set.Ioi t)` is regularly varying of index `-β` (`β > 0`), then for
every `ε ∈ (0, β)` there exist `c₁, c₂ > 0` such that
`c₁ τ^{-(1/(β + ε))} ≤ ν.quantile (1 - τ) ≤ c₂ τ^{-(1/(β - ε))}` eventually as `τ → 0⁺`. -/
theorem eventually_quantile_one_sub_bounds_of_isRegularlyVarying
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 < β)
    (hrv : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ ν.real (Set.Ioi t)) (-β))
    {ε : ℝ} (hε0 : 0 < ε) (hεβ : ε < β) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      c₁ * τ ^ (-(1 / (β + ε))) ≤ ν.quantile (1 - τ) ∧
        ν.quantile (1 - τ) ≤ c₂ * τ ^ (-(1 / (β - ε))) := by
  obtain ⟨A, hA, T, hT, hpos, hpot⟩ := hrv.hasPotterBound (measurable_real_Ioi ν) ε hε0
  have hfT : 0 < ν.real (Set.Ioi T) := hpos T le_rfl
  have hβp : 0 < β + ε := by linarith
  have hβm : 0 < β - ε := by linarith
  let C_hi : ℝ := ν.real (Set.Ioi T) * A * T ^ (β - ε)
  have hChi : 0 < C_hi := mul_pos (mul_pos hfT hA) (Real.rpow_pos_of_pos hT _)
  let c₂ : ℝ := (2 * C_hi) ^ (1 / (β - ε))
  have hc₂ : 0 < c₂ := Real.rpow_pos_of_pos (mul_pos two_pos hChi) _
  let C_lo : ℝ := ν.real (Set.Ioi T) * T ^ (β + ε) / A
  have hClo : 0 < C_lo := div_pos (mul_pos hfT (Real.rpow_pos_of_pos hT _)) hA
  let c₁ : ℝ := (C_lo / 2) ^ (1 / (β + ε))
  have hc₁ : 0 < c₁ := Real.rpow_pos_of_pos (div_pos hClo two_pos) _
  refine ⟨c₁, hc₁, c₂, hc₂, ?_⟩
  have h_top₁ : Tendsto (fun τ : ℝ ↦ c₁ * τ ^ (-(1 / (β + ε)))) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (one_div_pos.mpr hβp)).const_mul_atTop hc₁
  have h_top₂ : Tendsto (fun τ : ℝ ↦ c₂ * τ ^ (-(1 / (β - ε)))) (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (one_div_pos.mpr hβm)).const_mul_atTop hc₂
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    h_top₁.eventually_ge_atTop T, h_top₂.eventually_ge_atTop T] with τ hτ0 hτ1 hzT hyT
  let z : ℝ := c₁ * τ ^ (-(1 / (β + ε)))
  let y : ℝ := c₂ * τ ^ (-(1 / (β - ε)))
  have hz_pos : 0 < z := hT.trans_le hzT
  have hy_pos : 0 < y := hT.trans_le hyT
  refine ⟨?_, ?_⟩
  · have h_pot_lo := hpot z hzT T le_rfl
    have hTz_pos : 0 < T / z := div_pos hT hz_pos
    have hTz_pow : (T / z) ^ (-β) * (T / z) ^ (-ε) = (z ^ (β + ε)) / (T ^ (β + ε)) := by
      rw [← Real.rpow_add hTz_pos, show -β + -ε = -(β + ε) by ring,
        Real.rpow_neg hTz_pos.le, ← Real.inv_rpow hTz_pos.le, inv_div,
        Real.div_rpow hz_pos.le hT.le]
    rw [Asymptotics.max_rpow_eq_of_le_one hTz_pos ((div_le_one hz_pos).mpr hzT) hε0,
      mul_assoc, hTz_pow] at h_pot_lo
    have hfz_pos : 0 < ν.real (Set.Ioi z) := hpos z hzT
    have hTβp_pos : 0 < T ^ (β + ε) := Real.rpow_pos_of_pos hT (β + ε)
    have h_low : C_lo * z ^ (-(β + ε)) ≤ ν.real (Set.Ioi z) := by
      have h1 : ν.real (Set.Ioi T) ≤
          A * (z ^ (β + ε) / T ^ (β + ε)) * ν.real (Set.Ioi z) :=
        (div_le_iff₀ hfz_pos).mp h_pot_lo
      have h2 : ν.real (Set.Ioi T) * T ^ (β + ε) ≤
          A * z ^ (β + ε) * ν.real (Set.Ioi z) := by
        calc ν.real (Set.Ioi T) * T ^ (β + ε)
            ≤ A * (z ^ (β + ε) / T ^ (β + ε)) * ν.real (Set.Ioi z) * T ^ (β + ε) :=
              mul_le_mul_of_nonneg_right h1 hTβp_pos.le
          _ = A * z ^ (β + ε) * ν.real (Set.Ioi z) := by field_simp [hTβp_pos.ne']
      rw [Real.rpow_neg hz_pos.le]
      dsimp only [C_lo]
      have hden : 0 < A * z ^ (β + ε) := mul_pos hA (Real.rpow_pos_of_pos hz_pos _)
      have hrew : ν.real (Set.Ioi T) * T ^ (β + ε) / A * (z ^ (β + ε))⁻¹ =
          (ν.real (Set.Ioi T) * T ^ (β + ε)) / (A * z ^ (β + ε)) := by ring
      rw [hrew, div_le_iff₀ hden]
      nlinarith
    have hz_pow : z ^ (-(β + ε)) = (C_lo / 2)⁻¹ * τ := by
      dsimp only [z, c₁]
      rw [Real.mul_rpow hc₁.le (Real.rpow_nonneg hτ0.le _),
        ← Real.rpow_mul (div_pos hClo two_pos).le,
        ← Real.rpow_mul hτ0.le,
        show (1 / (β + ε)) * -(β + ε) = -1 by field_simp [hβp.ne'],
        show -(1 / (β + ε)) * -(β + ε) = 1 by field_simp [hβp.ne'],
        Real.rpow_neg_one, Real.rpow_one]
    have h_gt : τ < ν.real (Set.Ioi z) := by
      have h2τ : C_lo * z ^ (-(β + ε)) = 2 * τ := by
        rw [hz_pow]; field_simp [hClo.ne']
      linarith [show (0 : ℝ) < τ from hτ0]
    exact ((lt_quantile_one_sub_iff ν hτ0 hτ1).mpr h_gt).le
  · have h_pot_hi := hpot T le_rfl y hyT
    have hyT_pos : 0 < y / T := div_pos hy_pos hT
    have hyT_pow : (y / T) ^ (-β) * (y / T) ^ ε = (y ^ (-(β - ε))) / (T ^ (-(β - ε))) := by
      rw [← Real.rpow_add hyT_pos, show -β + ε = -(β - ε) by ring,
        Real.div_rpow hy_pos.le hT.le]
    rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT).mpr hyT) hε0,
      mul_assoc, hyT_pow] at h_pot_hi
    have h_up : ν.real (Set.Ioi y) ≤ C_hi * y ^ (-(β - ε)) := by
      have h1 : ν.real (Set.Ioi y) ≤
          A * (y ^ (-(β - ε)) / T ^ (-(β - ε))) * ν.real (Set.Ioi T) :=
        (div_le_iff₀ hfT).mp h_pot_hi
      dsimp only [C_hi]
      calc ν.real (Set.Ioi y)
          ≤ A * (y ^ (-(β - ε)) / T ^ (-(β - ε))) * ν.real (Set.Ioi T) := h1
        _ = ν.real (Set.Ioi T) * A * (T ^ (-(β - ε)))⁻¹ * y ^ (-(β - ε)) := by ring
        _ = ν.real (Set.Ioi T) * A * T ^ (β - ε) * y ^ (-(β - ε)) := by
            rw [← Real.rpow_neg hT.le, neg_neg]
    have hy_pow : y ^ (-(β - ε)) = (2 * C_hi)⁻¹ * τ := by
      dsimp only [y, c₂]
      rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg hτ0.le _),
        ← Real.rpow_mul (mul_pos two_pos hChi).le,
        ← Real.rpow_mul hτ0.le,
        show (1 / (β - ε)) * -(β - ε) = -1 by field_simp [hβm.ne'],
        show -(1 / (β - ε)) * -(β - ε) = 1 by field_simp [hβm.ne'],
        Real.rpow_neg_one, Real.rpow_one]
    have h_le : ν.real (Set.Ioi y) ≤ τ := by
      have hhalf : C_hi * y ^ (-(β - ε)) = τ / 2 := by
        rw [hy_pow]; field_simp [hChi.ne']
      linarith [show (0 : ℝ) < τ from hτ0]
    exact (quantile_one_sub_le_iff ν hτ0 hτ1).mpr h_le

/-- Exact asymptotic quantile normalization: if `ν` is a Borel probability measure on `ℝ` with
`t^β ν(t, ∞) → c > 0` as `t → +∞` (`β > 0`), then
`ν.quantile (1 - τ) / (c^{1/β} τ^{-1/β}) → 1` as `τ → 0⁺`. -/
theorem tendsto_quantile_one_sub_div_rpow_of_tendsto_tail
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (htail : Tendsto (fun t : ℝ ↦ t ^ β * ν.real (Set.Ioi t)) atTop (𝓝 c)) :
    Tendsto (fun τ : ℝ ↦ ν.quantile (1 - τ) / (c ^ (1 / β) * τ ^ (-(1 / β))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let u : ℝ → ℝ := fun τ ↦ c ^ (1 / β) * τ ^ (-(1 / β))
  have hcβ : 0 < c ^ (1 / β) := Real.rpow_pos_of_pos hc (1 / β)
  have hu_top : Tendsto u (𝓝[>] (0 : ℝ)) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (one_div_pos.mpr hβ)).const_mul_atTop hcβ
  rw [Metric.tendsto_nhds]
  intro η hη
  let δ : ℝ := min (η / 2) (1 / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  have hlow_lt : c * (1 - δ) ^ β < c :=
    mul_lt_of_lt_one_right hc (Real.rpow_lt_one h1m_pos.le (by linarith) hβ)
  have hhigh_gt : c < c * (1 + δ) ^ β :=
    lt_mul_of_one_lt_right hc (Real.one_lt_rpow (by linarith) hβ)
  have hx_low_top : Tendsto (fun τ : ℝ ↦ (1 - δ) * u τ) (𝓝[>] (0 : ℝ)) atTop :=
    hu_top.const_mul_atTop h1m_pos
  have hx_high_top : Tendsto (fun τ : ℝ ↦ (1 + δ) * u τ) (𝓝[>] (0 : ℝ)) atTop :=
    hu_top.const_mul_atTop h1p_pos
  have h_ev_low : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      c * (1 - δ) ^ β < ((1 - δ) * u τ) ^ β * ν.real (Set.Ioi ((1 - δ) * u τ)) :=
    (htail.comp hx_low_top).eventually (lt_mem_nhds hlow_lt)
  have h_ev_high : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ((1 + δ) * u τ) ^ β * ν.real (Set.Ioi ((1 + δ) * u τ)) < c * (1 + δ) ^ β :=
    (htail.comp hx_high_top).eventually (gt_mem_nhds hhigh_gt)
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    hu_top.eventually_gt_atTop 0, h_ev_low, h_ev_high] with τ hτ0 hτ1 hu_pos hlow hhigh
  have huβ : (u τ) ^ β = c * τ⁻¹ := by
    dsimp only [u]
    rw [Real.mul_rpow hcβ.le (Real.rpow_nonneg hτ0.le _),
      ← Real.rpow_mul hc.le, ← Real.rpow_mul hτ0.le,
      show (1 / β) * β = 1 by field_simp [hβ.ne'],
      show -(1 / β) * β = -1 by field_simp [hβ.ne'],
      Real.rpow_one, Real.rpow_neg_one]
  have hx_low_pos : 0 < (1 - δ) * u τ := mul_pos h1m_pos hu_pos
  have hx_high_pos : 0 < (1 + δ) * u τ := mul_pos h1p_pos hu_pos
  have h_tau_low : τ < ν.real (Set.Ioi ((1 - δ) * u τ)) := by
    have hpow : ((1 - δ) * u τ) ^ β = c * (1 - δ) ^ β * τ⁻¹ := by
      rw [Real.mul_rpow h1m_pos.le hu_pos.le, huβ]; ring
    have h1 : (c * (1 - δ) ^ β) / ((1 - δ) * u τ) ^ β < ν.real (Set.Ioi ((1 - δ) * u τ)) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos hx_low_pos β)).mpr (by linarith [hlow])
    rw [hpow] at h1
    have h2 : τ = c * (1 - δ) ^ β / (c * (1 - δ) ^ β * τ⁻¹) := by
      field_simp [hc.ne', (Real.rpow_pos_of_pos h1m_pos β).ne', hτ0.ne']
    exact lt_of_eq_of_lt h2 h1
  have h_tau_high : ν.real (Set.Ioi ((1 + δ) * u τ)) ≤ τ := by
    have hpow : ((1 + δ) * u τ) ^ β = c * (1 + δ) ^ β * τ⁻¹ := by
      rw [Real.mul_rpow h1p_pos.le hu_pos.le, huβ]; ring
    have h1 : ν.real (Set.Ioi ((1 + δ) * u τ)) < (c * (1 + δ) ^ β) / ((1 + δ) * u τ) ^ β :=
      (lt_div_iff₀ (Real.rpow_pos_of_pos hx_high_pos β)).mpr (by linarith [hhigh])
    rw [hpow] at h1
    have h2 : c * (1 + δ) ^ β / (c * (1 + δ) ^ β * τ⁻¹) = τ := by
      field_simp [hc.ne', (Real.rpow_pos_of_pos h1p_pos β).ne', hτ0.ne']
    exact (lt_of_lt_of_eq h1 h2).le
  have hq_low : 1 - δ < ν.quantile (1 - τ) / u τ := by
    rw [lt_div_iff₀ hu_pos]
    exact (lt_quantile_one_sub_iff ν hτ0 hτ1).mpr h_tau_low
  have hq_high : ν.quantile (1 - τ) / u τ ≤ 1 + δ := by
    rw [div_le_iff₀ hu_pos]
    exact (quantile_one_sub_le_iff ν hτ0 hτ1).mpr h_tau_high
  rw [Real.dist_eq, abs_lt]
  have hδη : δ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  exact ⟨by linarith, by linarith⟩

/-- Directional high-quantile power-law bounds for a multivariate regularly varying probability
measure `μ` on `EuclideanSpace ℝ ι`: for every `u ∈ Metric.sphere 0 1` and every `ε ∈ (0, β)`,
there exist `c₁, c₂ > 0` such that the `(1 - τ)`-quantile of `⟪u, ·⟫_ℝ` under `μ` lies in
`[c₁ τ^{-(1/(β + ε))}, c₂ τ^{-(1/(β - ε))}]` eventually as `τ → 0⁺`. -/
theorem IsMultivariateRegularlyVarying.eventually_directional_quantile_bounds
    {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {β : ℝ} (hμ : IsMultivariateRegularlyVarying μ β)
    (u : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hεβ : ε < β) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      c₁ * τ ^ (-(1 / (β + ε))) ≤
        (μ.map (fun x ↦ ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ)).quantile (1 - τ) ∧
      (μ.map (fun x ↦ ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ)).quantile (1 - τ) ≤
        c₂ * τ ^ (-(1 / (β - ε))) := by
  have hprob : IsProbabilityMeasure (μ.map (fun x ↦ ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ)) :=
    ⟨by rw [Measure.map_apply (measurable_inner_sphere u) MeasurableSet.univ]; simp⟩
  exact eventually_quantile_one_sub_bounds_of_isRegularlyVarying hμ.pos
    (hμ.map_inner_rightTail_isRegularlyVarying u) hε0 hεβ

/-! ### 3. Non-Vacuity via Symmetric Radial Pareto Mixtures and Dirac Non-Tautology -/

private noncomputable def basisVec {ι : Type*} [DecidableEq ι] (i : ι) : EuclideanSpace ℝ ι :=
  EuclideanSpace.single i (1 : ℝ)

private lemma norm_basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    ‖basisVec i‖ = 1 := by
  simp [basisVec, PiLp.norm_single]

private lemma finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, f i) S = ∑ i ∈ s, f i S := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, add_apply, ih]

private noncomputable def paretoStarMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (β : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  ((2 * (Fintype.card ι : ℝ≥0∞))⁻¹) •
    ∑ i : ι,
      ((ProbabilityTheory.paretoMeasure 1 β).map (fun r : ℝ ↦ r • basisVec i) +
       (ProbabilityTheory.paretoMeasure 1 β).map (fun r : ℝ ↦ (-r) • basisVec i))

private lemma isProbabilityMeasure_paretoStarMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (paretoStarMeasure (ι := ι) β) where
  measure_univ := by
    have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 β) :=
      ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hβ
    have hcard_ne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have h2c_ne : (2 : ℝ≥0∞) * Fintype.card ι ≠ 0 := mul_ne_zero two_ne_zero hcard_ne
    have h2c_top : (2 : ℝ≥0∞) * Fintype.card ι ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top _)
    rw [paretoStarMeasure, smul_apply, finset_sum_measure_apply, smul_eq_mul]
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        ((ProbabilityTheory.paretoMeasure 1 β).map (fun r : ℝ ↦ r • basisVec i) +
         (ProbabilityTheory.paretoMeasure 1 β).map (fun r : ℝ ↦ (-r) • basisVec i))
          Set.univ = 2 := by
      intro i _
      have hm1 : Measurable (fun r : ℝ ↦ r • basisVec i) :=
        (continuous_id.smul continuous_const).measurable
      have hm2 : Measurable (fun r : ℝ ↦ (-r) • basisVec i) :=
        (continuous_neg.smul continuous_const).measurable
      rw [add_apply, Measure.map_apply hm1 MeasurableSet.univ,
        Measure.map_apply hm2 MeasurableSet.univ]
      simp [one_add_one_eq_two]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm (Fintype.card ι : ℝ≥0∞) 2, ENNReal.inv_mul_cancel h2c_ne h2c_top]

private lemma paretoMeasure_real_Ioi_of_one_le {β x : ℝ} (hβ : 0 < β) (hx : 1 ≤ x) :
    (ProbabilityTheory.paretoMeasure 1 β).real (Set.Ioi x) = x ^ (-β) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 β) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  rw [real_Ioi_eq_one_sub_cdf, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hβ x,
    ite_eq_right_iff.mpr (fun hlt ↦ absurd hx (not_le.mpr hlt))]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [sub_sub_cancel, one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]

private lemma paretoMeasure_Iio_one {β : ℝ} (hβ : 0 < β) :
    ProbabilityTheory.paretoMeasure 1 β (Set.Iio 1) = 0 := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 β) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  refine measure_mono_null Set.Iio_subset_Iic_self ?_
  rw [← ProbabilityTheory.ofReal_cdf, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hβ 1,
    ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (lt_irrefl 1))]
  simp

private lemma paretoMeasure_real_abs_gt {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    (ProbabilityTheory.paretoMeasure 1 β).real {s : ℝ | r < |s|} = r ^ (-β) := by
  have hsub1 : Set.Ioi r ⊆ {s : ℝ | r < |s|} := by
    intro s hs
    simp only [Set.mem_Ioi] at hs
    simp only [Set.mem_ofPred_eq]
    rw [abs_of_pos (zero_lt_one.trans (hr.trans_lt hs))]
    exact hs
  have hsub2 : {s : ℝ | r < |s|} ⊆ Set.Ioi r ∪ Set.Iio 1 := by
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs
    by_cases hs0 : 0 ≤ s
    · left
      simp only [Set.mem_Ioi]
      rwa [abs_of_nonneg hs0] at hs
    · right
      push Not at hs0
      exact lt_trans hs0 zero_lt_one
  have hle1 : ProbabilityTheory.paretoMeasure 1 β (Set.Ioi r) ≤
      ProbabilityTheory.paretoMeasure 1 β {s : ℝ | r < |s|} := measure_mono hsub1
  have hle2 : ProbabilityTheory.paretoMeasure 1 β {s : ℝ | r < |s|} ≤
      ProbabilityTheory.paretoMeasure 1 β (Set.Ioi r) := by
    calc ProbabilityTheory.paretoMeasure 1 β {s : ℝ | r < |s|}
        ≤ ProbabilityTheory.paretoMeasure 1 β (Set.Ioi r ∪ Set.Iio 1) := measure_mono hsub2
      _ ≤ ProbabilityTheory.paretoMeasure 1 β (Set.Ioi r) +
            ProbabilityTheory.paretoMeasure 1 β (Set.Iio 1) := measure_union_le _ _
      _ = ProbabilityTheory.paretoMeasure 1 β (Set.Ioi r) := by
          rw [paretoMeasure_Iio_one hβ, add_zero]
  rw [measureReal_def, le_antisymm hle2 hle1, ← measureReal_def,
    paretoMeasure_real_Ioi_of_one_le hβ hr]

private lemma paretoMeasure_real_ray {β a t : ℝ} (hβ : 0 < β) (ha1 : a ≤ 1) (ht : 1 ≤ t) :
    (ProbabilityTheory.paretoMeasure 1 β).real {r : ℝ | t < r * a} =
      if 0 < a then a ^ β * t ^ (-β) else 0 := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 β) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  split_ifs with ha
  · have hset : {r : ℝ | t < r * a} = Set.Ioi (t / a) := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, div_lt_iff₀ ha]
    have hta : 1 ≤ t / a := (one_le_div ha).mpr (ha1.trans ht)
    rw [hset, paretoMeasure_real_Ioi_of_one_le hβ hta,
      Real.div_rpow (zero_lt_one.trans_le ht).le ha.le,
      div_eq_mul_inv, ← Real.rpow_neg ha.le, neg_neg, mul_comm]
  · push Not at ha
    have hsub : {r : ℝ | t < r * a} ⊆ Set.Iio 1 := by
      intro r hr
      simp only [Set.mem_ofPred_eq] at hr
      simp only [Set.mem_Iio]
      by_contra hr1
      push Not at hr1
      have hmul : r * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hr1) ha
      linarith
    rw [measureReal_def, measure_mono_null hsub (paretoMeasure_Iio_one hβ), ENNReal.toReal_zero]

private lemma paretoStarMeasure_real_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ℝ} (hβ : 0 < β) {S : Set (EuclideanSpace ℝ ι)} (hS : MeasurableSet S) :
    (paretoStarMeasure (ι := ι) β).real S =
      (∑ i : ι,
        ((ProbabilityTheory.paretoMeasure 1 β).real ((fun r : ℝ ↦ r • basisVec i) ⁻¹' S) +
         (ProbabilityTheory.paretoMeasure 1 β).real ((fun r : ℝ ↦ (-r) • basisVec i) ⁻¹' S))) /
        (2 * (Fintype.card ι : ℝ)) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 β) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  rw [measureReal_def, paretoStarMeasure, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, finset_sum_measure_apply,
    ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ S), inv_mul_eq_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hm1 : Measurable (fun r : ℝ ↦ r • basisVec i) :=
    (continuous_id.smul continuous_const).measurable
  have hm2 : Measurable (fun r : ℝ ↦ (-r) • basisVec i) :=
    (continuous_neg.smul continuous_const).measurable
  rw [add_apply, ENNReal.toReal_add (measure_ne_top _ S) (measure_ne_top _ S),
    Measure.map_apply hm1 hS, Measure.map_apply hm2 hS]
  rfl

private lemma isMultivariateRegularlyVarying_paretoStarMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    IsMultivariateRegularlyVarying (paretoStarMeasure (ι := ι) β) β := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.paretoMeasure 1 β) :=
    ProbabilityTheory.isProbabilityMeasure_paretoMeasure zero_lt_one hβ
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h2c_pos : (0 : ℝ) < 2 * Fintype.card ι := mul_pos two_pos hcard_pos
  refine ⟨hβ, ?_, fun u ↦ ?_⟩
  · have h_ev :
        (fun r : ℝ ↦ (paretoStarMeasure (ι := ι) β).real {x : EuclideanSpace ℝ ι | r < ‖x‖})
          =ᶠ[atTop] fun r : ℝ ↦ r ^ (-β) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hS : MeasurableSet {x : EuclideanSpace ℝ ι | r < ‖x‖} :=
        isOpen_lt continuous_const continuous_norm |>.measurableSet
      rw [paretoStarMeasure_real_apply hβ hS]
      have hterm : ∀ i : ι,
          (ProbabilityTheory.paretoMeasure 1 β).real
              ((fun s : ℝ ↦ s • basisVec i) ⁻¹' {x : EuclideanSpace ℝ ι | r < ‖x‖}) +
            (ProbabilityTheory.paretoMeasure 1 β).real
              ((fun s : ℝ ↦ (-s) • basisVec i) ⁻¹' {x : EuclideanSpace ℝ ι | r < ‖x‖}) =
            2 * r ^ (-β) := fun i ↦ by
        have hnorm1 : ‖basisVec i‖ = 1 := norm_basisVec i
        have hpre1 :
            ((fun s : ℝ ↦ s • basisVec i) ⁻¹' {x : EuclideanSpace ℝ ι | r < ‖x‖}) =
              {s : ℝ | r < |s|} := by
          ext s
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, hnorm1,
            Real.norm_eq_abs, mul_one]
        have hpre2 :
            ((fun s : ℝ ↦ (-s) • basisVec i) ⁻¹' {x : EuclideanSpace ℝ ι | r < ‖x‖}) =
              {s : ℝ | r < |s|} := by
          ext s
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, norm_smul, hnorm1,
            Real.norm_eq_abs, abs_neg, mul_one]
        rw [hpre1, hpre2, paretoMeasure_real_abs_gt hβ hr, two_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hcard_pos.ne']
    exact (Asymptotics.isRegularlyVarying_rpow (-β)).congr h_ev.symm
  · let C : ℝ := (∑ i : ι, |(u : EuclideanSpace ℝ ι) i| ^ β) / (2 * Fintype.card ι)
    have hC_pos : 0 < C := by
      have hu_ne : (u : EuclideanSpace ℝ ι) ≠ 0 := by
        intro h0
        have hn := u.2
        simp [h0] at hn
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp
        (fun h : (fun i : ι ↦ (u : EuclideanSpace ℝ ι) i) = 0 ↦
          hu_ne (PiLp.ext fun i ↦ by simpa using congr_fun h i))
      have hterm0 : 0 < |(u : EuclideanSpace ℝ ι) i₀| ^ β :=
        Real.rpow_pos_of_pos (abs_pos.mpr hi₀) β
      have hsum : 0 < ∑ i : ι, |(u : EuclideanSpace ℝ ι) i| ^ β :=
        Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) β)
          ⟨i₀, Finset.mem_univ i₀, hterm0⟩
      exact div_pos hsum h2c_pos
    have h_ev :
        (fun t : ℝ ↦ (paretoStarMeasure (ι := ι) β).real
          {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ}) =ᶠ[atTop]
          fun t : ℝ ↦ C * t ^ (-β) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hS : MeasurableSet {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ} :=
        isOpen_lt continuous_const (continuous_const.inner continuous_id) |>.measurableSet
      rw [paretoStarMeasure_real_apply hβ hS]
      have hterm : ∀ i : ι,
          (ProbabilityTheory.paretoMeasure 1 β).real
              ((fun s : ℝ ↦ s • basisVec i) ⁻¹'
                {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ}) +
            (ProbabilityTheory.paretoMeasure 1 β).real
              ((fun s : ℝ ↦ (-s) • basisVec i) ⁻¹'
                {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ}) =
            |(u : EuclideanSpace ℝ ι) i| ^ β * t ^ (-β) := fun i ↦ by
        let a : ℝ := (u : EuclideanSpace ℝ ι) i
        have ha_abs : |a| ≤ 1 := by
          have h1 : |a| ≤ ‖(u : EuclideanSpace ℝ ι)‖ := by
            simpa only [a, Real.norm_eq_abs] using PiLp.norm_apply_le (u : EuclideanSpace ℝ ι) i
          have hu1 : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := by simp
          linarith
        have hpre1 :
            ((fun s : ℝ ↦ s • basisVec i) ⁻¹'
              {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ}) =
              {s : ℝ | t < s * a} := by
          ext s
          simp [a, basisVec, inner_smul_right, EuclideanSpace.inner_single_right]
        have hpre2 :
            ((fun s : ℝ ↦ (-s) • basisVec i) ⁻¹'
              {x : EuclideanSpace ℝ ι | t < ⟪(u : EuclideanSpace ℝ ι), x⟫_ℝ}) =
              {s : ℝ | t < s * (-a)} := by
          ext s
          simp [a, basisVec, inner_smul_right, EuclideanSpace.inner_single_right]
        rw [hpre1, hpre2,
          paretoMeasure_real_ray hβ (le_trans (le_abs_self a) ha_abs) ht,
          paretoMeasure_real_ray hβ (le_trans (neg_le_abs a) ha_abs) ht]
        rcases lt_trichotomy a 0 with ha | ha | ha
        · rw [ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr ha.le)),
            ite_eq_left_iff.mpr (fun hlt ↦ absurd (neg_pos.mpr ha) hlt),
            abs_of_neg ha, zero_add]
        · dsimp only [a] at ha ⊢
          simp [ha, Real.zero_rpow hβ.ne']
        · rw [ite_eq_left_iff.mpr (fun hlt ↦ absurd ha hlt),
            ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr (neg_nonpos.mpr ha.le))),
            abs_of_pos ha, add_zero]
      simp_rw [hterm]
      rw [← Finset.sum_mul, div_mul_eq_mul_div]
    have hrvC : Asymptotics.IsRegularlyVarying (fun t : ℝ ↦ C * t ^ (-β)) (-β) := by
      simpa only [mul_comm] using (Asymptotics.isSlowlyVarying_const hC_pos).rpow_mul (-β)
    exact hrvC.congr h_ev.symm

/-- Non-vacuity witness: for every nonempty finite index type `ι` and every `β > 0`, there exists
a Borel probability measure `μ` on `EuclideanSpace ℝ ι` that is multivariate regularly varying
with tail index `β`. -/
theorem exists_isProbabilityMeasure_isMultivariateRegularlyVarying
    (ι : Type*) [Fintype ι] [Nonempty ι] {β : ℝ} (hβ : 0 < β) :
    ∃ μ : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure μ ∧ IsMultivariateRegularlyVarying μ β := by
  classical
  exact ⟨paretoStarMeasure β, isProbabilityMeasure_paretoStarMeasure hβ,
    isMultivariateRegularlyVarying_paretoStarMeasure hβ⟩

/-- Non-tautology witness: a Dirac point mass at `0` on `EuclideanSpace ℝ ι` is not multivariate
regularly varying for any index `β`. -/
theorem not_isMultivariateRegularlyVarying_dirac
    (ι : Type*) [Fintype ι] (β : ℝ) :
    ¬ IsMultivariateRegularlyVarying (Measure.dirac (0 : EuclideanSpace ℝ ι)) β := by
  intro h
  obtain ⟨r, hr0, hrpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and h.radial_isRegularlyVarying.1).exists
  have hzero : (Measure.dirac (0 : EuclideanSpace ℝ ι)).real {x | r < ‖x‖} = 0 := by
    rw [dirac_real_apply]
    simp [not_lt.mpr hr0.le]
  linarith

end MeasureTheory.Measure
