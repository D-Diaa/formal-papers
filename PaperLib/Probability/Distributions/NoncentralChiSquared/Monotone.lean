module

public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.NoncentralChiSquared.Continuity
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Monotonicity and Tail Inversion in the Noncentral Chi-Squared Noncentrality Parameter

For a fixed positive number of degrees of freedom `k > 0` and positive cutoff `x > 0`, the
noncentral chi-squared cdf `l ↦ cdf (noncentralChiSquaredMeasure k l) x` is continuous and strictly
decreasing in the noncentrality parameter `l : ℝ≥0`, tending to `0` as `l → ∞`. Equivalently, the
upper-tail probability `l ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)` is continuous and
strictly increasing in `l`, rising from the central tail
`(noncentralChiSquaredMeasure k 0).real (Set.Ioi x)` at `l = 0` to `1` as `l → ∞`.

Consequently, every target level `p` strictly between the central upper-tail probability and `1` is
attained by a unique positive noncentrality parameter `noncentralChiSquaredNoncentrality k x p`.

## Main declarations

- `ProbabilityTheory.continuous_cdf_noncentralChiSquaredMeasure_noncentrality`,
  `ProbabilityTheory.continuous_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality`:
  continuity of the cdf and upper-tail probability in `l : ℝ≥0` for `k > 0`.
- `ProbabilityTheory.strictAnti_cdf_noncentralChiSquaredMeasure_noncentrality`,
  `ProbabilityTheory.strictMono_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality`:
  strict antitonicity of the cdf and strict monotonicity of the upper tail in `l : ℝ≥0` for
  `k > 0`, `x > 0`, proved via additive convolution with `noncentralChiSquaredMeasure 0 (l₂ - l₁)`.
- `ProbabilityTheory.tendsto_cdf_noncentralChiSquaredMeasure_noncentrality_atTop`,
  `ProbabilityTheory.tendsto_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality_atTop`:
  large-noncentrality tail limits `0` and `1` via Chebyshev's inequality.
- `ProbabilityTheory.existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq`,
  `ProbabilityTheory.existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_ofReal_eq`:
  existence and uniqueness of the matching positive noncentrality parameter in `ℝ≥0` and `ℝ`.
- `ProbabilityTheory.noncentralChiSquaredNoncentrality` (with `_def`, `_of_not`, `_eq_zero`,
  `_eq_zero_iff`, `_pos`, `measureReal_Ioi_noncentralChiSquaredNoncentrality`,
  `eq_noncentralChiSquaredNoncentrality`, `_eq_iff`, and `strictMonoOn_` API): canonical inverse
  noncentrality function.
- `ProbabilityTheory.measureReal_Ioi_noncentralChiSquaredMeasure_two_zero_two`,
  `ProbabilityTheory.noncentralChiSquaredNoncentrality_two_two_one_half_witness`: concrete
  witness at `k = 2`, `x = 2`, `p = 1 / 2`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal MeasureTheory

namespace ProbabilityTheory

/-! ### Continuity in the noncentrality parameter -/

/-- For positive degrees of freedom `k > 0` and any cutoff `x : ℝ`, the cumulative distribution
function `l ↦ cdf (noncentralChiSquaredMeasure k l) x` is continuous in `l : ℝ≥0`. -/
theorem continuous_cdf_noncentralChiSquaredMeasure_noncentrality
    {k : ℝ} (hk : 0 < k) (x : ℝ) :
    Continuous fun l : ℝ≥0 ↦ cdf (noncentralChiSquaredMeasure k l) x := by
  let μs : ℝ≥0 → ProbabilityMeasure ℝ := fun l ↦
    ⟨noncentralChiSquaredMeasure k l,
      isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l⟩
  have hcont : Continuous μs :=
    continuous_const.noncentralChiSquaredMeasure continuous_id fun _ ↦ hk.le
  rw [continuous_iff_continuousAt]
  intro l₀
  have hlim : Tendsto μs (𝓝 l₀) (𝓝 (μs l₀)) := hcont.continuousAt
  have hcat : ContinuousAt (cdf (μs l₀ : Measure ℝ)) x :=
    (continuous_cdf_noncentralChiSquaredMeasure hk l₀).continuousAt
  exact ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hlim hcat

/-- For positive degrees of freedom `k > 0` and any cutoff `x : ℝ`, the upper-tail probability
`l ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)` is continuous in `l : ℝ≥0`. -/
theorem continuous_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality
    {k : ℝ} (hk : 0 < k) (x : ℝ) :
    Continuous fun l : ℝ≥0 ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x) := by
  have heq : (fun l : ℝ≥0 ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)) =
      fun l : ℝ≥0 ↦ 1 - cdf (noncentralChiSquaredMeasure k l) x := by
    funext l
    have := isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l
    exact Measure.measureReal_Ioi_eq_one_sub_cdf _ x
  rw [heq]
  exact continuous_const.sub (continuous_cdf_noncentralChiSquaredMeasure_noncentrality hk x)

/-! ### Strict monotonicity in the noncentrality parameter -/

/-- For `k > 0` and `x > 0`, the cumulative distribution function
`l ↦ cdf (noncentralChiSquaredMeasure k l) x` is strictly decreasing in `l : ℝ≥0`. -/
theorem strictAnti_cdf_noncentralChiSquaredMeasure_noncentrality
    {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    StrictAnti fun l : ℝ≥0 ↦ cdf (noncentralChiSquaredMeasure k l) x := by
  intro l₁ l₂ hlt
  set d : ℝ≥0 := l₂ - l₁
  have hd : 0 < d := tsub_pos_of_lt hlt
  have hl₂ : l₁ + d = l₂ := add_tsub_cancel_of_le hlt.le
  let μ := noncentralChiSquaredMeasure 0 d
  let ν := noncentralChiSquaredMeasure k l₁
  have := isProbabilityMeasure_noncentralChiSquaredMeasure le_rfl d
  have := isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l₁
  have hconv : μ ∗ ν = noncentralChiSquaredMeasure k l₂ := by
    simpa only [μ, ν, zero_add, add_comm d l₁, hl₂] using
      noncentralChiSquaredMeasure_conv_noncentralChiSquaredMeasure le_rfl hk.le d l₁
  have hcdf_conv : cdf (noncentralChiSquaredMeasure k l₂) x =
      ∫ y, cdf ν (x - y) ∂μ := by
    rw [← hconv, Measure.cdf_conv μ ν x]
  have hint_sub : Integrable (fun y : ℝ ↦ cdf ν (x - y)) μ :=
    (Measure.memLp_cdf_comp ν (by fun_prop) 1).integrable le_rfl
  have hint_diff : Integrable (fun y : ℝ ↦ cdf ν x - cdf ν (x - y)) μ :=
    (integrable_const _).sub hint_sub
  have hdiff_eq : cdf ν x - cdf (noncentralChiSquaredMeasure k l₂) x =
      ∫ y, (cdf ν x - cdf ν (x - y)) ∂μ := by
    rw [hcdf_conv, integral_sub (integrable_const _) hint_sub, integral_const,
      probReal_univ, one_smul]
  have hae_nonneg : 0 ≤ᵐ[μ] fun y : ℝ ↦ cdf ν x - cdf ν (x - y) := by
    filter_upwards [ae_nonneg_noncentralChiSquaredMeasure 0 d] with y hy
    exact sub_nonneg.mpr (monotone_cdf ν (sub_le_self x hy))
  have hsup : Set.Ioi (0 : ℝ) ⊆
      Function.support fun y : ℝ ↦ cdf ν x - cdf ν (x - y) := by
    intro y hy
    change cdf ν x - cdf ν (x - y) ≠ 0
    refine ne_of_gt (sub_pos.mpr ?_)
    rcases lt_or_ge (x - y) 0 with hxy | hxy
    · rw [show cdf ν (x - y) = 0 from cdf_noncentralChiSquaredMeasure_of_neg l₁ hxy]
      exact cdf_noncentralChiSquaredMeasure_pos l₁ hx
    · exact strictMonoOn_cdf_noncentralChiSquaredMeasure hk.le (Or.inl hk.ne')
        (Set.mem_Ici.mpr hxy) (Set.mem_Ici.mpr hx.le) (sub_lt_self x hy)
  have hpos_real : 0 < μ.real (Set.Ioi 0) := by
    have heq : μ.real (Set.Ioi 0) = 1 - Real.exp (-(d : ℝ) / 2) := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf,
        cdf_noncentralChiSquaredMeasure_zero le_rfl d, ite_eq_left rfl]
    rw [heq, sub_pos, Real.exp_lt_one_iff]
    have hd_real : (0 : ℝ) < d := NNReal.coe_pos.mpr hd
    linarith
  have hpos_meas : 0 < μ (Function.support fun y : ℝ ↦ cdf ν x - cdf ν (x - y)) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsup)
    by_contra hle
    have hz : μ (Set.Ioi 0) = 0 := le_antisymm (not_lt.mp hle) zero_le
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hpos_real
    exact lt_irrefl 0 hpos_real
  have hdiff_pos : 0 < cdf ν x - cdf (noncentralChiSquaredMeasure k l₂) x := by
    rw [hdiff_eq]
    exact (integral_pos_iff_support_of_nonneg_ae hae_nonneg hint_diff).mpr hpos_meas
  exact sub_pos.mp hdiff_pos

/-- For `k > 0` and `x > 0`, the upper-tail probability
`l ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)` is strictly increasing in `l : ℝ≥0`. -/
theorem strictMono_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality
    {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    StrictMono fun l : ℝ≥0 ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x) := by
  intro l₁ l₂ hlt
  have := isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l₁
  have := isProbabilityMeasure_noncentralChiSquaredMeasure hk.le l₂
  dsimp only
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  exact sub_lt_sub_left (strictAnti_cdf_noncentralChiSquaredMeasure_noncentrality hk hx hlt) 1

/-! ### Large-noncentrality limits via Chebyshev's inequality -/

/-- For any nonnegative degrees of freedom `k ≥ 0` and any cutoff `x : ℝ`, the cumulative
probability `cdf (noncentralChiSquaredMeasure k l) x` tends to `0` as `l → ∞`. -/
theorem tendsto_cdf_noncentralChiSquaredMeasure_noncentrality_atTop
    {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    Tendsto (fun l : ℝ≥0 ↦ cdf (noncentralChiSquaredMeasure k l) x) atTop (𝓝 0) := by
  have hcoe : Tendsto (fun l : ℝ≥0 ↦ (l : ℝ)) atTop atTop :=
    tendsto_atTop.2 fun b ↦
      eventually_atTop.2 ⟨⟨max b 0, le_max_right _ _⟩, fun l hl ↦ (le_max_left b 0).trans hl⟩
  let M : ℝ := 2 * (k + |x|) + 1
  have hM_pos : 0 < M := by positivity
  have hupper : Tendsto (fun l : ℝ≥0 ↦ 20 / (l : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hcoe
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun l ↦ cdf_nonneg _ x) ?_
  filter_upwards [hcoe.eventually (eventually_ge_atTop M)] with l hl
  have ht : M ≤ (l : ℝ) := hl
  have hl_pos : 0 < (l : ℝ) := hM_pos.trans_le ht
  have hk_half : k ≤ (l : ℝ) / 2 := by dsimp [M] at ht; linarith [abs_nonneg x]
  have hc_ge : (l : ℝ) / 2 ≤ k + (l : ℝ) - x := by
    have hxabs : x ≤ |x| := le_abs_self x
    dsimp [M] at ht
    linarith
  have hc_pos : 0 < k + (l : ℝ) - x := lt_of_lt_of_le (half_pos hl_pos) hc_ge
  let μ := noncentralChiSquaredMeasure k l
  have := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
  have hL2 : MemLp (id : ℝ → ℝ) 2 μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2
      (integrable_pow_noncentralChiSquaredMeasure k l 2)
  have hsub : Set.Iic x ⊆ {y : ℝ | k + (l : ℝ) - x ≤ |id y - μ[id]|} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, id_eq]
    have hmean : ∫ z, z ∂μ = k + (l : ℝ) := integral_id_noncentralChiSquaredMeasure hk l
    rw [hmean]
    exact le_trans (by linarith [Set.mem_Iic.mp hy]) (neg_le_abs (y - (k + (l : ℝ))))
  have hcheb : μ (Set.Iic x) ≤
      ENNReal.ofReal (variance id μ / (k + (l : ℝ) - x) ^ 2) :=
    (measure_mono hsub).trans (meas_ge_le_variance_div_sq hL2 hc_pos)
  have hcdf_le : cdf μ x ≤ 2 * (k + 2 * (l : ℝ)) / (k + (l : ℝ) - x) ^ 2 := by
    rw [cdf_eq_real, measureReal_def]
    have hvar_eq : variance id μ = 2 * (k + 2 * (l : ℝ)) :=
      variance_id_noncentralChiSquaredMeasure hk l
    have hnn : 0 ≤ variance id μ / (k + (l : ℝ) - x) ^ 2 :=
      div_nonneg (variance_nonneg id μ) (sq_nonneg _)
    calc
      (μ (Set.Iic x)).toReal
          ≤ (ENNReal.ofReal (variance id μ / (k + (l : ℝ) - x) ^ 2)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = variance id μ / (k + (l : ℝ) - x) ^ 2 := ENNReal.toReal_ofReal hnn
      _ = 2 * (k + 2 * (l : ℝ)) / (k + (l : ℝ) - x) ^ 2 := by rw [hvar_eq]
  have hnum : 2 * (k + 2 * (l : ℝ)) ≤ 5 * (l : ℝ) := by linarith
  have hden : ((l : ℝ) / 2) ^ 2 ≤ (k + (l : ℝ) - x) ^ 2 :=
    sq_le_sq' (by linarith) hc_ge
  have hden_pos : 0 < ((l : ℝ) / 2) ^ 2 := sq_pos_of_pos (half_pos hl_pos)
  calc
    cdf μ x ≤ 2 * (k + 2 * (l : ℝ)) / (k + (l : ℝ) - x) ^ 2 := hcdf_le
    _ ≤ (5 * (l : ℝ)) / ((l : ℝ) / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 20 / (l : ℝ) := by field_simp; ring

/-- For any nonnegative degrees of freedom `k ≥ 0` and any cutoff `x : ℝ`, the upper-tail
probability `(noncentralChiSquaredMeasure k l).real (Set.Ioi x)` tends to `1` as `l → ∞`. -/
theorem tendsto_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality_atTop
    {k : ℝ} (hk : 0 ≤ k) (x : ℝ) :
    Tendsto (fun l : ℝ≥0 ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)) atTop (𝓝 1) := by
  have heq : (fun l : ℝ≥0 ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)) =
      fun l : ℝ≥0 ↦ 1 - cdf (noncentralChiSquaredMeasure k l) x := by
    funext l
    have := isProbabilityMeasure_noncentralChiSquaredMeasure hk l
    exact Measure.measureReal_Ioi_eq_one_sub_cdf _ x
  rw [heq]
  simpa using
    tendsto_const_nhds.sub (tendsto_cdf_noncentralChiSquaredMeasure_noncentrality_atTop hk x)

/-! ### Existence, uniqueness, and canonical tail inversion in noncentrality -/

/-- For `k > 0`, `x > 0`, and any target tail probability `p` strictly between the central
upper tail `(noncentralChiSquaredMeasure k 0).real (Set.Ioi x)` and `1`, there exists a unique
positive noncentrality parameter `l : ℝ≥0` attaining upper-tail probability `p`. -/
theorem existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq
    {k x p : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hp : p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1) :
    ∃! l : ℝ≥0, 0 < l ∧ (noncentralChiSquaredMeasure k l).real (Set.Ioi x) = p := by
  let f : ℝ≥0 → ℝ := fun l ↦ (noncentralChiSquaredMeasure k l).real (Set.Ioi x)
  have hf_cont : Continuous f :=
    continuous_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality hk x
  have hf_tend : Tendsto f atTop (𝓝 1) :=
    tendsto_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality_atTop hk.le x
  have hf_mono : StrictMono f :=
    strictMono_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality hk hx
  have himg : Set.Ico (f 0) 1 ⊆ f '' Set.Ici (0 : ℝ≥0) :=
    isPreconnected_Ici.intermediate_value_Ico Set.self_mem_Ici
      (Filter.le_principal_iff.mpr (Filter.Ici_mem_atTop 0)) hf_cont.continuousOn hf_tend
  obtain ⟨l, -, hl_eq⟩ := himg ⟨hp.1.le, hp.2⟩
  have hl_pos : 0 < l := by
    by_contra hle
    have hl0 : l = 0 := le_antisymm (not_lt.mp hle) zero_le
    rw [hl0] at hl_eq
    exact hp.1.ne hl_eq
  refine ⟨l, ⟨hl_pos, hl_eq⟩, ?_⟩
  rintro l' ⟨-, hl'⟩
  exact hf_mono.injective (hl'.trans hl_eq.symm)

/-- Real-parameter counterpart of `existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq`:
for `k > 0`, `x > 0`, and `p ∈ ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x), 1)`, there
exists a unique `lam : ℝ` with `0 < lam` such that
`(noncentralChiSquaredMeasure k (Real.toNNReal lam)).real (Set.Ioi x) = p`. -/
theorem existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_ofReal_eq
    {k x p : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hp : p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1) :
    ∃! lam : ℝ, 0 < lam ∧
      (noncentralChiSquaredMeasure k (Real.toNNReal lam)).real (Set.Ioi x) = p := by
  obtain ⟨l, ⟨hl_pos, hl_eq⟩, hl_uniq⟩ :=
    existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq hk hx hp
  refine ⟨(l : ℝ), ⟨NNReal.coe_pos.mpr hl_pos, ?_⟩, ?_⟩
  · simpa only [Real.toNNReal_coe] using hl_eq
  · rintro lam ⟨hlam_pos, hlam_eq⟩
    have hnn_eq : Real.toNNReal lam = l :=
      hl_uniq (Real.toNNReal lam) ⟨Real.toNNReal_pos.mpr hlam_pos, hlam_eq⟩
    have hcoe := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hnn_eq
    simpa only [Real.coe_toNNReal lam hlam_pos.le] using hcoe

/-- The unique positive noncentrality parameter `l : ℝ≥0` solving
`(noncentralChiSquaredMeasure k l).real (Set.Ioi x) = p` for `k > 0`, `x > 0`, and
`p ∈ ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x), 1)`, defaulted to `0` elsewhere. -/
noncomputable def noncentralChiSquaredNoncentrality (k x p : ℝ) : ℝ≥0 :=
  if h : 0 < k ∧ 0 < x ∧
      p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1 then
    Classical.choose
      (existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq h.1 h.2.1 h.2.2).exists
  else 0

/-- Unfolding lemma for `ProbabilityTheory.noncentralChiSquaredNoncentrality`. -/
theorem noncentralChiSquaredNoncentrality_def (k x p : ℝ) :
    noncentralChiSquaredNoncentrality k x p =
      if h : 0 < k ∧ 0 < x ∧
          p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1 then
        Classical.choose
          (existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq h.1 h.2.1 h.2.2).exists
      else 0 := by
  rw [noncentralChiSquaredNoncentrality]

/-- Outside its valid domain, `noncentralChiSquaredNoncentrality` defaults to `0`. -/
theorem noncentralChiSquaredNoncentrality_of_not {k x p : ℝ}
    (h : ¬ (0 < k ∧ 0 < x ∧
      p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1)) :
    noncentralChiSquaredNoncentrality k x p = 0 := by
  rw [noncentralChiSquaredNoncentrality_def, dite_eq_right h]

/-- At target upper-tail probability `0`, `noncentralChiSquaredNoncentrality` equals `0`. -/
@[simp, grind =]
theorem noncentralChiSquaredNoncentrality_eq_zero (k x : ℝ) :
    noncentralChiSquaredNoncentrality k x 0 = 0 := by
  refine noncentralChiSquaredNoncentrality_of_not fun h ↦ ?_
  exact not_lt_of_ge measureReal_nonneg h.2.2.1

/-- Inside the valid domain, `noncentralChiSquaredNoncentrality k x p` is strictly positive. -/
theorem noncentralChiSquaredNoncentrality_pos {k x p : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hp : p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1) :
    0 < noncentralChiSquaredNoncentrality k x p := by
  have hdom : 0 < k ∧ 0 < x ∧
      p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1 :=
    ⟨hk, hx, hp⟩
  rw [noncentralChiSquaredNoncentrality_def, dite_eq_left hdom]
  exact (Classical.choose_spec
    (existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq hk hx hp).exists).1

/-- `noncentralChiSquaredNoncentrality` vanishes if and only if `(k, x, p)` lies outside the
valid domain. -/
theorem noncentralChiSquaredNoncentrality_eq_zero_iff (k x p : ℝ) :
    noncentralChiSquaredNoncentrality k x p = 0 ↔
      ¬ (0 < k ∧ 0 < x ∧
        p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1) := by
  constructor
  · intro hz hdom
    exact (noncentralChiSquaredNoncentrality_pos hdom.1 hdom.2.1 hdom.2.2).ne' hz
  · exact noncentralChiSquaredNoncentrality_of_not

/-- Inside the valid domain, evaluating the noncentral chi-squared upper tail at
`noncentralChiSquaredNoncentrality k x p` recovers `p` exactly. -/
theorem measureReal_Ioi_noncentralChiSquaredNoncentrality
    {k x p : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hp : p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1) :
    (noncentralChiSquaredMeasure k (noncentralChiSquaredNoncentrality k x p)).real
      (Set.Ioi x) = p := by
  have hdom : 0 < k ∧ 0 < x ∧
      p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1 :=
    ⟨hk, hx, hp⟩
  rw [noncentralChiSquaredNoncentrality_def, dite_eq_left hdom]
  exact (Classical.choose_spec
    (existsUnique_measureReal_Ioi_noncentralChiSquaredMeasure_eq hk hx hp).exists).2

/-- Any `l : ℝ≥0` achieving upper-tail probability `p` inside the valid domain equals
`noncentralChiSquaredNoncentrality k x p`. -/
theorem eq_noncentralChiSquaredNoncentrality
    {k x p : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hp : p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1)
    {l : ℝ≥0} (hl : (noncentralChiSquaredMeasure k l).real (Set.Ioi x) = p) :
    l = noncentralChiSquaredNoncentrality k x p :=
  (strictMono_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality hk hx).injective
    (hl.trans (measureReal_Ioi_noncentralChiSquaredNoncentrality hk hx hp).symm)

/-- Characterization of `noncentralChiSquaredNoncentrality k x p = l` inside the valid domain. -/
theorem noncentralChiSquaredNoncentrality_eq_iff
    {k x p : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hp : p ∈ Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1)
    {l : ℝ≥0} :
    noncentralChiSquaredNoncentrality k x p = l ↔
      (noncentralChiSquaredMeasure k l).real (Set.Ioi x) = p :=
  ⟨fun h ↦ h ▸ measureReal_Ioi_noncentralChiSquaredNoncentrality hk hx hp,
    fun h ↦ (eq_noncentralChiSquaredNoncentrality hk hx hp h).symm⟩

/-- For fixed `k > 0` and `x > 0`, the inverse noncentrality function
`p ↦ noncentralChiSquaredNoncentrality k x p` is strictly increasing on
`((noncentralChiSquaredMeasure k 0).real (Set.Ioi x), 1)`. -/
theorem strictMonoOn_noncentralChiSquaredNoncentrality {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    StrictMonoOn (noncentralChiSquaredNoncentrality k x)
      (Set.Ioo ((noncentralChiSquaredMeasure k 0).real (Set.Ioi x)) 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  by_contra hle
  have hmono :=
    (strictMono_measureReal_Ioi_noncentralChiSquaredMeasure_noncentrality hk hx).monotone
  have htail := hmono (not_lt.mp hle)
  dsimp only at htail
  rw [measureReal_Ioi_noncentralChiSquaredNoncentrality hk hx hp₁,
    measureReal_Ioi_noncentralChiSquaredNoncentrality hk hx hp₂] at htail
  exact not_le_of_gt hlt htail

/-! ### Concrete benchmark witness -/

/-- At `k = 2`, `l = 0`, and cutoff `x = 2`, the noncentral chi-squared upper tail is
`Real.exp (-1)`. -/
theorem measureReal_Ioi_noncentralChiSquaredMeasure_two_zero_two :
    (noncentralChiSquaredMeasure 2 0).real (Set.Ioi 2) = Real.exp (-1) := by
  have := isProbabilityMeasure_chiSquaredMeasure (k := 2) (by norm_num)
  rw [noncentralChiSquaredMeasure_zero_noncentrality, Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_chiSquaredMeasure_eq (by norm_num) 2, show (2 : ℝ) / 2 = 1 by norm_num,
    TauCeti.regularizedGamma_one zero_le_one]
  ring

/-- Concrete witness at `k = 2`, `x = 2`, `p = 1 / 2`: the central tail `exp (-1)` lies strictly
below `1 / 2`, so `0 < noncentralChiSquaredNoncentrality 2 2 (1 / 2)` and the inverted law
matches upper-tail probability `1 / 2` exactly. -/
theorem noncentralChiSquaredNoncentrality_two_two_one_half_witness :
    (noncentralChiSquaredMeasure 2 0).real (Set.Ioi 2) < 1 / 2 ∧
      0 < noncentralChiSquaredNoncentrality 2 2 (1 / 2) ∧
      (noncentralChiSquaredMeasure 2
        (noncentralChiSquaredNoncentrality 2 2 (1 / 2))).real (Set.Ioi 2) = 1 / 2 := by
  have hexp : Real.exp (-1) < 1 / 2 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt zero_lt_two h2
  have hlt : (noncentralChiSquaredMeasure 2 0).real (Set.Ioi 2) < 1 / 2 := by
    rw [measureReal_Ioi_noncentralChiSquaredMeasure_two_zero_two]
    exact hexp
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo ((noncentralChiSquaredMeasure 2 0).real (Set.Ioi 2)) 1 :=
    ⟨hlt, by norm_num⟩
  exact ⟨hlt,
    noncentralChiSquaredNoncentrality_pos two_pos two_pos hmem,
    measureReal_Ioi_noncentralChiSquaredNoncentrality two_pos two_pos hmem⟩

end ProbabilityTheory
