module

public import PaperLib.Probability.Distributions.EllipticalSRD.Basic
public import Mathlib.Probability.Moments.Variance

import TauCeti.Probability.Distributions.Chi.Basic

/-!
# SRD Variance Reduction, Chi-Density Bounds, and Rank-2 Constraint Qualification

Quantitative variance-reduction bounds for spherical-radial decomposition (SRD) estimators, the
exact global maximum and Lipschitz constant of the chi distribution, asymptotic variance-ratio
decay for large, small, and nearly symmetric feasible sets, explicit ray-radius formulas for
max-of-affine constraints, and almost-sure uniqueness of the active constraint under rank-2
constraint qualification.

## Main declarations

* `ProbabilityTheory.chiMaxPDF`: exact global maximum of the standard chi density `chiPDFReal k 1`
  for `1 ≤ k`, with `ProbabilityTheory.chiPDFReal_le_chiMaxPDF` and Lipschitzness
  `ProbabilityTheory.lipschitzWith_cdf_chiMeasure`.
* `ProbabilityTheory.variance_indicator_eq_mul_one_sub`,
  `ProbabilityTheory.variance_le_variance_indicator_of_ae_mem_Icc`,
  `ProbabilityTheory.variance_le_min_of_ae_mem_Icc`,
  `ProbabilityTheory.variance_srd_extendedCdf_le_min`: variance of standard Monte Carlo indicators
  and the fundamental SRD variance-reduction inequalities.
* `ProbabilityTheory.tendsto_variance_srd_div_mc_of_tendsto_iInf_top`,
  `ProbabilityTheory.tendsto_variance_srd_div_mc_of_tendsto_iSup_zero`: vanishing asymptotic ratio
  `V_SRD / V_MC → 0` for growing sets (`r_inf → ⊤`) and shrinking sets (`r_sup → 0`).
* `ProbabilityTheory.variance_srd_chiMeasure_le`,
  `ProbabilityTheory.variance_srd_const_radius_eq_zero`,
  `ProbabilityTheory.tendsto_variance_srd_chiMeasure_of_tendsto_asymmetry`: radial-asymmetry
  variance bound `Var ≤ chiMaxPDF k ^ 2 * (r_sup - r_inf) ^ 2` (sharpened by factor `1 / 4`) and
  exact vanishing on centered balls.
* `ProbabilityTheory.rayRadius_sup'_eq_iInf`, `ProbabilityTheory.rayRadius_affine_eq`: explicit
  infimum decomposition for convex families and exact closed form for affine constraints.
* `ProbabilityTheory.SatisfiesRank2CQ`, `ProbabilityTheory.SatisfiesPulledBackRank2CQ`,
  `ProbabilityTheory.SatisfiesPulledBackRank2CQ.ae_unique_minimizer_rayRadius`,
  `ProbabilityTheory.SatisfiesPulledBackRank2CQ.ae_pi_unique_minimizer_rayRadius`: rank-2
  constraint qualification and probability-one uniqueness of the active constraint index.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Global Maximum and Lipschitz Constant of the Chi Distribution -/

section ChiLipschitz

/-- Global maximum of the unit-scale chi density `chiPDFReal k 1` for degrees `1 ≤ k`, equal to
`2 ^ (1 - k / 2) / Γ(k / 2) * (k - 1) ^ ((k - 1) / 2) * exp (-(k - 1) / 2)` (achieved at
`x = √(k - 1)` for `k > 1`, and in the limit `x → 0⁺` for `k = 1`). -/
def chiMaxPDF (k : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) *
    (k - 1) ^ ((k - 1) / 2) * Real.exp (-(k - 1) / 2)

/-- Definitional expansion of `chiMaxPDF`. -/
theorem chiMaxPDF_def (k : ℝ) :
    chiMaxPDF k = (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) *
      (k - 1) ^ ((k - 1) / 2) * Real.exp (-(k - 1) / 2) := rfl

/-- Exact global maximum of the 1-dimensional chi (half-normal) density:
`chiMaxPDF 1 = √(2 / π)`. -/
@[simp]
theorem chiMaxPDF_one : chiMaxPDF 1 = Real.sqrt (2 / Real.pi) := by
  rw [chiMaxPDF_def]
  simp only [sub_self, zero_div, Real.rpow_zero, mul_one, neg_zero, Real.exp_zero]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow, Real.Gamma_one_half_eq, Real.sqrt_div zero_le_two]

/-- For `1 ≤ k`, `chiMaxPDF k` is strictly positive. -/
theorem chiMaxPDF_pos {k : ℝ} (hk : 1 ≤ k) : 0 < chiMaxPDF k := by
  rw [chiMaxPDF_def]
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hgam : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk0)
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp only [sub_self, zero_div, Real.rpow_zero, mul_one, neg_zero, Real.exp_zero]
    exact div_pos (Real.rpow_pos_of_pos two_pos _) hgam
  · have hsub : 0 < k - 1 := sub_pos.2 hk1
    positivity

/-- For every `1 ≤ k` and every `x : ℝ`, `chiPDFReal k 1 x ≤ chiMaxPDF k`. -/
theorem chiPDFReal_le_chiMaxPDF {k : ℝ} (hk : 1 ≤ k) (x : ℝ) :
    TauCeti.Probability.chiPDFReal k 1 x ≤ chiMaxPDF k := by
  by_cases hx : 0 < x
  swap
  · rw [TauCeti.Probability.chiPDFReal_of_nonpos (le_of_not_gt hx)]
    exact (chiMaxPDF_pos hk).le
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  rw [TauCeti.Probability.chiPDFReal_of_pos hk0 one_pos hx, div_one, div_one, chiMaxPDF_def]
  have hgam : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk0)
  have hconst_nonneg : 0 ≤ (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2) :=
    div_nonneg (Real.rpow_pos_of_pos two_pos _).le hgam.le
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp only [sub_self, Real.rpow_zero, mul_one, neg_zero, zero_div, Real.exp_zero]
    exact mul_le_of_le_one_right hconst_nonneg (Real.exp_le_one_iff.2 (by linarith [sq_nonneg x]))
  · have hc : 0 < k - 1 := sub_pos.2 hk1
    have hadd : x ^ 2 / (k - 1) ≤ Real.exp (x ^ 2 / (k - 1) - 1) := by
      linarith [Real.add_one_le_exp (x ^ 2 / (k - 1) - 1)]
    have hrpow : (x ^ 2 / (k - 1)) ^ ((k - 1) / 2) ≤
        (Real.exp (x ^ 2 / (k - 1) - 1)) ^ ((k - 1) / 2) :=
      Real.rpow_le_rpow (by positivity) hadd (half_pos hc).le
    have hpow_lhs : (x ^ 2 / (k - 1)) ^ ((k - 1) / 2) =
        x ^ (k - 1) / (k - 1) ^ ((k - 1) / 2) := by
      rw [Real.div_rpow (sq_nonneg x) hc.le]
      congr 1
      have h2 : ((2 : ℕ) : ℝ) * ((k - 1) / 2) = k - 1 := by norm_num; ring
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le, h2]
    have hpow_rhs : (Real.exp (x ^ 2 / (k - 1) - 1)) ^ ((k - 1) / 2) =
        Real.exp (x ^ 2 / 2 - (k - 1) / 2) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp [hc.ne']
    rw [hpow_lhs, hpow_rhs, Real.exp_sub] at hrpow
    have hcore : x ^ (k - 1) * Real.exp (-x ^ 2 / 2) ≤
        (k - 1) ^ ((k - 1) / 2) * Real.exp (-(k - 1) / 2) := by
      have h1 : x ^ (k - 1) / (k - 1) ^ ((k - 1) / 2) ≤
          Real.exp (x ^ 2 / 2) * Real.exp (-(k - 1) / 2) := by
        have hneg : (Real.exp ((k - 1) / 2))⁻¹ = Real.exp (-(k - 1) / 2) := by
          rw [← Real.exp_neg, neg_div]
        rwa [div_eq_mul_inv (Real.exp (x ^ 2 / 2)), hneg] at hrpow
      have hden : 0 < (k - 1) ^ ((k - 1) / 2) := Real.rpow_pos_of_pos hc _
      rw [div_le_iff₀ hden] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(x ^ 2 / 2))).le
      have hcancel : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        x ^ (k - 1) * Real.exp (-x ^ 2 / 2)
            = x ^ (k - 1) * Real.exp (-(x ^ 2 / 2)) := by rw [neg_div]
        _ ≤ (Real.exp (x ^ 2 / 2) * Real.exp (-(k - 1) / 2) * (k - 1) ^ ((k - 1) / 2)) *
              Real.exp (-(x ^ 2 / 2)) := h2
        _ = (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) *
              ((k - 1) ^ ((k - 1) / 2) * Real.exp (-(k - 1) / 2)) := by ring
        _ = (k - 1) ^ ((k - 1) / 2) * Real.exp (-(k - 1) / 2) := by rw [hcancel, one_mul]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hcore hconst_nonneg

/-- For `1 < k`, the maximum `chiMaxPDF k` is attained at `x = √(k - 1)`. -/
theorem chiPDFReal_sqrt_sub_one_eq_chiMaxPDF {k : ℝ} (hk : 1 < k) :
    TauCeti.Probability.chiPDFReal k 1 (Real.sqrt (k - 1)) = chiMaxPDF k := by
  have hc : 0 < k - 1 := sub_pos.2 hk
  have hx : 0 < Real.sqrt (k - 1) := Real.sqrt_pos.2 hc
  rw [TauCeti.Probability.chiPDFReal_of_pos (lt_trans zero_lt_one hk) one_pos hx,
    div_one, div_one, chiMaxPDF_def, Real.sq_sqrt hc.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hc.le, neg_div]
  ring_nf

/-- For every `1 ≤ k`, `cdf (chiMeasure k 1)` is Lipschitz on `ℝ` with Lipschitz constant
`(chiMaxPDF k).toNNReal`. -/
theorem lipschitzWith_cdf_chiMeasure {k : ℝ} (hk : 1 ≤ k) :
    LipschitzWith (chiMaxPDF k).toNNReal (cdf (TauCeti.Probability.chiMeasure k 1)) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure k 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk0.le one_pos
  have hbound : ∀ a b : ℝ, a ≤ b →
      cdf (TauCeti.Probability.chiMeasure k 1) b -
        cdf (TauCeti.Probability.chiMeasure k 1) a ≤ chiMaxPDF k * (b - a) := by
    intro a b hab
    have hdisj : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
    have hunion : Iic a ∪ Ioc a b = Iic b := Iic_union_Ioc_eq_Iic hab
    have hsplit : (TauCeti.Probability.chiMeasure k 1).real (Iic b) =
        (TauCeti.Probability.chiMeasure k 1).real (Iic a) +
          (TauCeti.Probability.chiMeasure k 1).real (Ioc a b) := by
      rw [← hunion, measureReal_union hdisj measurableSet_Ioc]
    rw [cdf_eq_real, cdf_eq_real, hsplit, add_sub_cancel_left]
    rw [TauCeti.Probability.chiMeasure_eq_withDensity hk0, measureReal_def,
      withDensity_apply _ measurableSet_Ioc]
    have hle : ∫⁻ t in Ioc a b, TauCeti.Probability.chiPDF k 1 t ∂volume ≤
        ENNReal.ofReal (chiMaxPDF k) * volume (Ioc a b) := by
      calc
        ∫⁻ t in Ioc a b, TauCeti.Probability.chiPDF k 1 t ∂volume
            ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal (chiMaxPDF k) ∂volume :=
              lintegral_mono fun t ↦ by
                rw [TauCeti.Probability.chiPDF_eq_ofReal]
                exact ENNReal.ofReal_le_ofReal (chiPDFReal_le_chiMaxPDF hk t)
        _ = ENNReal.ofReal (chiMaxPDF k) * volume (Ioc a b) := setLIntegral_const _ _
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (chiMaxPDF_pos hk).le,
      ← measureReal_def, Real.volume_real_Ioc_of_le hab] at htoReal
  refine lipschitzWith_iff_dist_le_mul.2 fun a b ↦ ?_
  rcases le_total a b with hab | hba
  · have hmono := monotone_cdf (TauCeti.Probability.chiMeasure k 1) hab
    rw [dist_comm (cdf (TauCeti.Probability.chiMeasure k 1) a), dist_comm a b,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 hab), Real.coe_toNNReal _ (chiMaxPDF_pos hk).le]
    exact hbound a b hab
  · have hmono := monotone_cdf (TauCeti.Probability.chiMeasure k 1) hba
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono), Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 hba), Real.coe_toNNReal _ (chiMaxPDF_pos hk).le]
    exact hbound b a hba

/-- Lipschitz bound on `extendedCdf (chiMeasure k 1)` for `a ≤ b < ⊤` when `1 ≤ k`. -/
theorem extendedCdf_chiMeasure_sub_le {k : ℝ} (hk : 1 ≤ k) {a b : ℝ≥0∞}
    (hab : a ≤ b) (hb : b ≠ ⊤) :
    extendedCdf (TauCeti.Probability.chiMeasure k 1) b -
        extendedCdf (TauCeti.Probability.chiMeasure k 1) a ≤
      chiMaxPDF k * (b - a).toReal := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure k 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk0.le one_pos
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  rw [extendedCdf_of_ne_top _ ha, extendedCdf_of_ne_top _ hb]
  have hdist := (lipschitzWith_cdf_chiMeasure hk).dist_le_mul b.toReal a.toReal
  have hle_real : a.toReal ≤ b.toReal := ENNReal.toReal_mono hb hab
  have hmono := monotone_cdf (TauCeti.Probability.chiMeasure k 1) hle_real
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hmono), Real.dist_eq,
    abs_of_nonneg (sub_nonneg.2 hle_real), Real.coe_toNNReal _ (chiMaxPDF_pos hk).le,
    ← ENNReal.toReal_sub_of_le hab hb] at hdist
  exact hdist

end ChiLipschitz

/-! ### 2. Variance Reduction for SRD Estimators -/

section VarianceReduction

/-- Variance of an indicator random variable `S.indicator 1` under a probability measure `μ` is
`μ.real S * (1 - μ.real S)`. -/
theorem variance_indicator_eq_mul_one_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) :
    Var[S.indicator (fun _ ↦ (1 : ℝ)); μ] = μ.real S * (1 - μ.real S) := by
  let X : α → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hMemLp : MemLp X 2 μ := by
    refine MemLp.of_bound ((measurable_const.indicator hS).aestronglyMeasurable) 1 ?_
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [X, hx]
  have hXsq : (X ^ 2) = X := by
    ext x
    by_cases hx : x ∈ S <;> simp [X, hx]
  have hEX : μ[X] = μ.real S := by
    simp [X, integral_indicator hS]
  rw [variance_eq_sub hMemLp, hXsq, hEX]
  ring

/-- Any random variable `g` valued a.e. in `[0, 1]` has variance at most `𝔼[g] * (1 - 𝔼[g])`,
hence at most the variance of a Monte Carlo indicator of mean `𝔼[g]`. -/
theorem variance_le_variance_indicator_of_ae_mem_Icc {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (hg : AEMeasurable g μ)
    (h01 : ∀ᵐ x ∂μ, g x ∈ Icc (0 : ℝ) 1) :
    Var[g; μ] ≤ μ[g] * (1 - μ[g]) := by
  have h := variance_le_sub_mul_sub h01 hg
  linarith

/-- **Two-sided range variance bound**: for any random variable `g` valued a.e. in `[a, b]` with
`0 ≤ a` and `b ≤ 1`, `Var[g; μ] ≤ min ((1 - 𝔼[g]) * (𝔼[g] - a)) (𝔼[g] * (b - 𝔼[g]))`. -/
theorem variance_le_min_of_ae_mem_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {g : α → ℝ} (hg : AEMeasurable g μ)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hab : ∀ᵐ x ∂μ, g x ∈ Icc a b) :
    Var[g; μ] ≤ min ((1 - μ[g]) * (μ[g] - a)) (μ[g] * (b - μ[g])) := by
  have ha1 : ∀ᵐ x ∂μ, g x ∈ Icc a 1 := by
    filter_upwards [hab] with x hx
    exact ⟨hx.1, hx.2.trans hb1⟩
  have h0b : ∀ᵐ x ∂μ, g x ∈ Icc 0 b := by
    filter_upwards [hab] with x hx
    exact ⟨ha0.trans hx.1, hx.2⟩
  refine le_min (variance_le_sub_mul_sub ha1 hg) ?_
  simpa [sub_zero, mul_comm] using variance_le_sub_mul_sub h0b hg

/-- **SRD variance bound in terms of extremal ray radii**: for any measurable radius map
`r : sphere (0 : F) 1 → ℝ≥0∞` and probability measure `ρ` on `ℝ`, letting
`p = ∫ v, extendedCdf ρ (r v) ∂μ_U`, `r_inf = ⨅ v, r v`, and `r_sup = ⨆ v, r v`,
`Var[extendedCdf ρ ∘ r; μ_U] ≤ min ((1 - p) * (p - extendedCdf ρ r_inf))
(p * (extendedCdf ρ r_sup - p))`. -/
theorem variance_srd_extendedCdf_le_min {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {r : sphere (0 : F) 1 → ℝ≥0∞} (hr : Measurable r) :
    let μU := TauCeti.Probability.uniformSphereMeasure F
    let g : sphere (0 : F) 1 → ℝ := fun v ↦ extendedCdf ρ (r v)
    let p : ℝ := μU[g]
    Var[g; μU] ≤
      min ((1 - p) * (p - extendedCdf ρ (⨅ v, r v)))
          (p * (extendedCdf ρ (⨆ v, r v) - p)) := by
  intro μU g p
  refine variance_le_min_of_ae_mem_Icc μU
    ((measurable_extendedCdf ρ).comp hr).aemeasurable
    (extendedCdf_nonneg ρ _) (extendedCdf_le_one ρ _) ?_
  refine Eventually.of_forall fun v ↦ ⟨?_, ?_⟩
  · exact monotone_extendedCdf ρ (iInf_le r v)
  · exact monotone_extendedCdf ρ (le_iSup r v)

/-- **Asymptotic variance-ratio decay for growing feasible sets (`r_inf → ⊤`)**: if `⨅ v, r k v → ⊤`
along a filter `l` and eventually `p k < 1`, then `V_SRD k / (p k * (1 - p k)) → 0`. -/
theorem tendsto_variance_srd_div_mc_of_tendsto_iInf_top {F ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {l : Filter ι}
    {r : ι → sphere (0 : F) 1 → ℝ≥0∞} (hr_meas : ∀ k, Measurable (r k))
    (hr_top : Tendsto (fun k ↦ ⨅ v, r k v) l (𝓝 ⊤))
    (hp_lt : ∀ᶠ k in l,
      (∫ v, extendedCdf ρ (r k v) ∂TauCeti.Probability.uniformSphereMeasure F) < 1) :
    Tendsto (fun k ↦
      Var[fun v ↦ extendedCdf ρ (r k v); TauCeti.Probability.uniformSphereMeasure F] /
        ((∫ v, extendedCdf ρ (r k v) ∂TauCeti.Probability.uniformSphereMeasure F) *
          (1 - ∫ v, extendedCdf ρ (r k v) ∂TauCeti.Probability.uniformSphereMeasure F)))
      l (𝓝 0) := by
  let μU := TauCeti.Probability.uniformSphereMeasure F
  have ha_tend : Tendsto (fun k ↦ extendedCdf ρ (⨅ v, r k v)) l (𝓝 1) :=
    (tendsto_extendedCdf_nhds_top ρ).comp hr_top
  have ha_pos : ∀ᶠ k in l, 0 < extendedCdf ρ (⨅ v, r k v) :=
    ha_tend.eventually (lt_mem_nhds zero_lt_one)
  have hzero_tend : Tendsto (fun k ↦ 1 - extendedCdf ρ (⨅ v, r k v)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_tend ?_ ?_
  · exact Eventually.of_forall fun k ↦ div_nonneg (variance_nonneg _ _) (by
      have hint : Integrable (fun v ↦ extendedCdf ρ (r k v)) μU := by
        refine Integrable.of_bound
          ((measurable_extendedCdf ρ).comp (hr_meas k)).aestronglyMeasurable 1 ?_
        exact Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (extendedCdf_nonneg ρ _)]
          exact extendedCdf_le_one ρ _
      have hp0 : 0 ≤ μU[fun v ↦ extendedCdf ρ (r k v)] :=
        integral_nonneg fun v ↦ extendedCdf_nonneg ρ _
      have hp1 : μU[fun v ↦ extendedCdf ρ (r k v)] ≤ 1 := by
        have h := integral_mono hint (integrable_const 1) fun v ↦ extendedCdf_le_one ρ _
        simpa [μU, measureReal_def] using h
      exact mul_nonneg hp0 (sub_nonneg.2 hp1))
  · filter_upwards [hp_lt, ha_pos] with k hplt hak
    set g : sphere (0 : F) 1 → ℝ := fun v ↦ extendedCdf ρ (r k v)
    set p : ℝ := μU[g]
    set a : ℝ := extendedCdf ρ (⨅ v, r k v)
    have hint : Integrable g μU := by
      refine Integrable.of_bound
        ((measurable_extendedCdf ρ).comp (hr_meas k)).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (extendedCdf_nonneg ρ _)]
        exact extendedCdf_le_one ρ _
    have hap : a ≤ p := by
      have h := integral_mono (integrable_const a) hint fun v ↦ monotone_extendedCdf ρ (iInf_le _ v)
      simpa [a, p, μU, measureReal_def] using h
    have hp_pos : 0 < p := hak.trans_le hap
    have hvar : Var[g; μU] ≤ (1 - p) * (p - a) :=
      (variance_srd_extendedCdf_le_min (hr_meas k)).trans (min_le_left _ _)
    have h1p : 0 < 1 - p := sub_pos.2 hplt
    calc
      Var[g; μU] / (p * (1 - p))
          ≤ ((1 - p) * (p - a)) / (p * (1 - p)) :=
            div_le_div_of_nonneg_right hvar (mul_nonneg hp_pos.le h1p.le)
      _ = (p - a) / p := by field_simp [hp_pos.ne', h1p.ne']
      _ = 1 - a / p := by field_simp [hp_pos.ne']
      _ ≤ 1 - a := by
            gcongr
            exact le_div_self hak.le hp_pos hplt.le

/-- **Asymptotic variance-ratio decay for shrinking feasible sets (`r_sup → 0`)**: if
`ρ (Iic 0) = 0`, `⨆ v, r k v → 0`, and eventually `0 < p k`, then
`V_SRD k / (p k * (1 - p k)) → 0`. -/
theorem tendsto_variance_srd_div_mc_of_tendsto_iSup_zero {F ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (hρ0 : ρ (Iic 0) = 0) {l : Filter ι}
    {r : ι → sphere (0 : F) 1 → ℝ≥0∞} (hr_meas : ∀ k, Measurable (r k))
    (hr_zero : Tendsto (fun k ↦ ⨆ v, r k v) l (𝓝 0))
    (hp_pos : ∀ᶠ k in l,
      0 < ∫ v, extendedCdf ρ (r k v) ∂TauCeti.Probability.uniformSphereMeasure F) :
    Tendsto (fun k ↦
      Var[fun v ↦ extendedCdf ρ (r k v); TauCeti.Probability.uniformSphereMeasure F] /
        ((∫ v, extendedCdf ρ (r k v) ∂TauCeti.Probability.uniformSphereMeasure F) *
          (1 - ∫ v, extendedCdf ρ (r k v) ∂TauCeti.Probability.uniformSphereMeasure F)))
      l (𝓝 0) := by
  let μU := TauCeti.Probability.uniformSphereMeasure F
  have hb_tend : Tendsto (fun k ↦ extendedCdf ρ (⨆ v, r k v)) l (𝓝 0) :=
    (tendsto_extendedCdf_nhds_zero ρ hρ0).comp hr_zero
  have hb_lt : ∀ᶠ k in l, extendedCdf ρ (⨆ v, r k v) < 1 :=
    hb_tend.eventually (gt_mem_nhds zero_lt_one)
  have hzero_tend : Tendsto
      (fun k ↦ extendedCdf ρ (⨆ v, r k v) / (1 - extendedCdf ρ (⨆ v, r k v))) l (𝓝 0) := by
    have hden : Tendsto (fun k ↦ 1 - extendedCdf ρ (⨆ v, r k v)) l (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hb_tend
    simpa [Pi.div_def] using hb_tend.div hden (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_tend ?_ ?_
  · exact Eventually.of_forall fun k ↦ div_nonneg (variance_nonneg _ _) (by
      have hint : Integrable (fun v ↦ extendedCdf ρ (r k v)) μU := by
        refine Integrable.of_bound
          ((measurable_extendedCdf ρ).comp (hr_meas k)).aestronglyMeasurable 1 ?_
        exact Eventually.of_forall fun v ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (extendedCdf_nonneg ρ _)]
          exact extendedCdf_le_one ρ _
      have hp0 : 0 ≤ μU[fun v ↦ extendedCdf ρ (r k v)] :=
        integral_nonneg fun v ↦ extendedCdf_nonneg ρ _
      have hp1 : μU[fun v ↦ extendedCdf ρ (r k v)] ≤ 1 := by
        have h := integral_mono hint (integrable_const 1) fun v ↦ extendedCdf_le_one ρ _
        simpa [μU, measureReal_def] using h
      exact mul_nonneg hp0 (sub_nonneg.2 hp1))
  · filter_upwards [hp_pos, hb_lt] with k hpk hblt
    set g : sphere (0 : F) 1 → ℝ := fun v ↦ extendedCdf ρ (r k v)
    set p : ℝ := μU[g]
    set b : ℝ := extendedCdf ρ (⨆ v, r k v)
    have hint : Integrable g μU := by
      refine Integrable.of_bound
        ((measurable_extendedCdf ρ).comp (hr_meas k)).aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (extendedCdf_nonneg ρ _)]
        exact extendedCdf_le_one ρ _
    have hpb : p ≤ b := by
      have h := integral_mono hint (integrable_const b) fun v ↦ monotone_extendedCdf ρ (le_iSup _ v)
      simpa [b, p, μU, measureReal_def] using h
    have h1b : 0 < 1 - b := sub_pos.2 hblt
    have h1p : 0 < 1 - p := lt_of_lt_of_le h1b (sub_le_sub_left hpb 1)
    have hvar : Var[g; μU] ≤ p * (b - p) :=
      (variance_srd_extendedCdf_le_min (hr_meas k)).trans (min_le_right _ _)
    calc
      Var[g; μU] / (p * (1 - p))
          ≤ (p * (b - p)) / (p * (1 - p)) :=
            div_le_div_of_nonneg_right hvar (mul_nonneg hpk.le h1p.le)
      _ = (b - p) / (1 - p) := by field_simp [hpk.ne', h1p.ne']
      _ ≤ b / (1 - b) := by
            refine div_le_div₀ (extendedCdf_nonneg ρ _) (by linarith) h1b (sub_le_sub_left hpb 1)

/-- **Variance bound for near-symmetric feasibility sets (chi radial law)**: for `1 ≤ k`, if
`r_sup = ⨆ v, r v ≠ ⊤` and `r_inf = ⨅ v, r v`, then
`Var[extendedCdf (chiMeasure k 1) ∘ r; μ_U] ≤ ((chiMaxPDF k * (r_sup - r_inf).toReal) / 2) ^ 2`
(and hence `≤ chiMaxPDF k ^ 2 * (r_sup - r_inf).toReal ^ 2`). -/
theorem variance_srd_chiMeasure_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {k : ℝ} (hk : 1 ≤ k)
    {r : sphere (0 : F) 1 → ℝ≥0∞} (hr : Measurable r)
    (hfin : (⨆ v, r v) ≠ ⊤) :
    Var[fun v ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (r v);
        TauCeti.Probability.uniformSphereMeasure F] ≤
      ((chiMaxPDF k * ((⨆ v, r v) - ⨅ v, r v).toReal) / 2) ^ 2 := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure k 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hk0.le one_pos
  let ρ := TauCeti.Probability.chiMeasure k 1
  let rInf := ⨅ v, r v
  let rSup := ⨆ v, r v
  let _ : Nonempty (sphere (0 : F) 1) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨v0⟩ := (inferInstance : Nonempty (sphere (0 : F) 1))
  have hle_inf_sup : rInf ≤ rSup := (iInf_le r v0).trans (le_iSup r v0)
  have haemeas : AEMeasurable (fun v ↦ extendedCdf ρ (r v))
      (TauCeti.Probability.uniformSphereMeasure F) :=
    ((measurable_extendedCdf ρ).comp hr).aemeasurable
  have hmem : ∀ᵐ v ∂TauCeti.Probability.uniformSphereMeasure F,
      extendedCdf ρ (r v) ∈ Icc (extendedCdf ρ rInf) (extendedCdf ρ rSup) :=
    Eventually.of_forall fun v ↦ ⟨monotone_extendedCdf ρ (iInf_le r v),
      monotone_extendedCdf ρ (le_iSup r v)⟩
  have hpop := variance_le_sq_of_bounded hmem haemeas
  have hdiff := extendedCdf_chiMeasure_sub_le hk hle_inf_sup hfin
  have hnonneg : 0 ≤ extendedCdf ρ rSup - extendedCdf ρ rInf :=
    sub_nonneg.2 (monotone_extendedCdf ρ hle_inf_sup)
  have hdiv2 : (extendedCdf ρ rSup - extendedCdf ρ rInf) / 2 ≤
      (chiMaxPDF k * (rSup - rInf).toReal) / 2 :=
    div_le_div_of_nonneg_right hdiff two_pos.le
  exact hpop.trans (sq_le_sq' (by linarith [div_nonneg hnonneg two_pos.le]) hdiv2)

/-- Corollary of `variance_srd_chiMeasure_le` with the standard `L^2 * (r_sup - r_inf)^2` constant.
-/
theorem variance_srd_chiMeasure_le_sq {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {k : ℝ} (hk : 1 ≤ k)
    {r : sphere (0 : F) 1 → ℝ≥0∞} (hr : Measurable r)
    (hfin : (⨆ v, r v) ≠ ⊤) :
    Var[fun v ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (r v);
        TauCeti.Probability.uniformSphereMeasure F] ≤
      chiMaxPDF k ^ 2 * ((⨆ v, r v) - ⨅ v, r v).toReal ^ 2 := by
  have h := variance_srd_chiMeasure_le hk hr hfin
  have hsq : ((chiMaxPDF k * ((⨆ v, r v) - ⨅ v, r v).toReal) / 2) ^ 2 =
      (1 / 4 : ℝ) * (chiMaxPDF k ^ 2 * ((⨆ v, r v) - ⨅ v, r v).toReal ^ 2) := by ring
  rw [hsq] at h
  have hnonneg : 0 ≤ chiMaxPDF k ^ 2 * ((⨆ v, r v) - ⨅ v, r v).toReal ^ 2 := by positivity
  linarith

/-- On any centered ball (constant ray radius), the SRD estimator has zero variance. -/
@[simp]
theorem variance_srd_const_radius_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (ρ : Measure ℝ) (c : ℝ≥0∞) :
    Var[fun _ : sphere (0 : F) 1 ↦ extendedCdf ρ c;
        TauCeti.Probability.uniformSphereMeasure F] = 0 := by
  rcases subsingleton_or_nontrivial F with hsub | hnontriv
  · have hzero : TauCeti.Probability.uniformSphereMeasure F = 0 := Subsingleton.elim _ _
    rw [hzero, variance_zero_measure]
  · simp [variance, evariance, integral_const, measureReal_def]

/-- If the radial asymmetry `(r_sup k - r_inf k).toReal → 0` with `r_sup k < ⊤` eventually, then
the chi-based SRD variance converges to `0`. -/
theorem tendsto_variance_srd_chiMeasure_of_tendsto_asymmetry {F ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {k : ℝ} (hk : 1 ≤ k) {l : Filter ι}
    {r : ι → sphere (0 : F) 1 → ℝ≥0∞} (hr_meas : ∀ j, Measurable (r j))
    (hr_fin : ∀ᶠ j in l, (⨆ v, r j v) ≠ ⊤)
    (hr_asym : Tendsto (fun j ↦ ((⨆ v, r j v) - ⨅ v, r j v).toReal) l (𝓝 0)) :
    Tendsto (fun j ↦
      Var[fun v ↦ extendedCdf (TauCeti.Probability.chiMeasure k 1) (r j v);
          TauCeti.Probability.uniformSphereMeasure F]) l (𝓝 0) := by
  have hbound_tend : Tendsto (fun j ↦
      ((chiMaxPDF k * ((⨆ v, r j v) - ⨅ v, r j v).toReal) / 2) ^ 2) l (𝓝 0) := by
    have h0 : Tendsto (fun j ↦
        ((chiMaxPDF k * ((⨆ v, r j v) - ⨅ v, r j v).toReal) / 2) ^ 2) l
        (𝓝 (((chiMaxPDF k * 0) / 2) ^ 2)) :=
      (((tendsto_const_nhds.mul hr_asym).div_const 2).pow 2)
    simpa using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend ?_ ?_
  · exact Eventually.of_forall fun _ ↦ variance_nonneg _ _
  · filter_upwards [hr_fin] with j hj
    exact variance_srd_chiMeasure_le hk (hr_meas j) hj

end VarianceReduction

/-! ### 3. Max-of-Affine Ray Radius and Rank-2 Constraint Qualification -/

section PolyhedralRank2CQ

section Polyhedral

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Ray radius of a finite supremum of convex constraints (`\eqref{rhomax}`)**: if `J` is finite
and nonempty, each `g j` is convex on `E` with `g j m ≤ 0`, then
`rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ g j z)) m w` equals
`⨅ j, rayRadius (g j) m w`. -/
theorem rayRadius_sup'_eq_iInf {J : Type*} [Fintype J] [Nonempty J]
    {g : J → E → ℝ} (hg : ∀ j, ConvexOn ℝ univ (g j)) {m : E} (hm : ∀ j, g j m ≤ 0) (w : E) :
    rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ g j z) m w =
      ⨅ j : J, rayRadius (g j) m w := by
  let gMax : E → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ g j z
  have hgMax_conv : ConvexOn ℝ univ gMax := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    rw [Finset.sup'_le_iff]
    intro j _
    calc
      g j (a • x + b • y) ≤ a • g j x + b • g j y := (hg j).2 (mem_univ x) (mem_univ y) ha hb hab
      _ = a * g j x + b * g j y := by simp [smul_eq_mul]
      _ ≤ a * gMax x + b * gMax y := by
            gcongr
            · exact Finset.le_sup' (fun k ↦ g k x) (Finset.mem_univ j)
            · exact Finset.le_sup' (fun k ↦ g k y) (Finset.mem_univ j)
  have hmMax : gMax m ≤ 0 := Finset.sup'_le _ _ fun j _ ↦ hm j
  refine le_antisymm ?_ ?_
  · refine le_iInf fun j ↦ rayRadius_le_iff.2 fun r hr hfr ↦ ?_
    refine le_rayRadius hr ?_
    exact (Finset.le_sup' (fun k ↦ g k (m + r • w)) (Finset.mem_univ j)).trans hfr
  · by_cases hR : (⨅ j : J, rayRadius (g j) m w) = ⊤
    · have htop : rayRadius gMax m w = ⊤ := by
        rw [rayRadius_eq_top_iff hgMax_conv hmMax w]
        intro r hr
        rw [Finset.sup'_le_iff]
        intro j _
        have hle_j : ENNReal.ofReal r ≤ rayRadius (g j) m w :=
          le_top.trans_eq hR.symm |>.trans (iInf_le _ j)
        exact (mem_ray_le_zero_iff_ofReal_le_rayRadius (hg j) (hm j) w hr).2 hle_j
      exact htop ▸ hR.le
    · set R : ℝ≥0∞ := ⨅ j : J, rayRadius (g j) m w
      set r : ℝ := R.toReal
      have hr : 0 ≤ r := ENNReal.toReal_nonneg
      have hall : gMax (m + r • w) ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro j _
        have hle_j : ENNReal.ofReal r ≤ rayRadius (g j) m w := by
          rw [ENNReal.ofReal_toReal hR]
          exact iInf_le _ j
        exact (mem_ray_le_zero_iff_ofReal_le_rayRadius (hg j) (hm j) w hr).2 hle_j
      calc
        R = ENNReal.ofReal r := (ENNReal.ofReal_toReal hR).symm
        _ ≤ rayRadius gMax m w := le_rayRadius hr hall

/-- **Closed-form ray radius for an affine constraint (`\eqref{eq:rho_j}`)**: for `ℓ : E →ₗ[ℝ] ℝ`,
`b : ℝ`, and `ℓ m + b < 0`, `rayRadius (fun z ↦ ℓ z + b) m w` equals
`ENNReal.ofReal (-(ℓ m + b) / ℓ w)` when `0 < ℓ w`, and `⊤` when `ℓ w ≤ 0`. -/
theorem rayRadius_affine_eq (ℓ : E →ₗ[ℝ] ℝ) (b : ℝ) {m : E} (hm : ℓ m + b < 0) (w : E) :
    rayRadius (fun z ↦ ℓ z + b) m w =
      if 0 < ℓ w then ENNReal.ofReal (-(ℓ m + b) / ℓ w) else ⊤ := by
  have hconv : ConvexOn ℝ univ (fun z ↦ ℓ z + b) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have hbc : a * b + b' * b = b := by rw [← add_mul, hab, one_mul]
    linarith
  split_ifs with hpos
  · refine le_antisymm ?_ ?_
    · refine rayRadius_le_iff.2 fun r hr hfr ↦ ENNReal.ofReal_le_ofReal ?_
      simp only [map_add, map_smul, smul_eq_mul] at hfr
      exact (le_div_iff₀ hpos).2 (by linarith)
    · have hr0 : 0 ≤ -(ℓ m + b) / ℓ w := div_nonneg (neg_nonneg.2 hm.le) hpos.le
      refine le_rayRadius hr0 ?_
      simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne']
      linarith
  · push Not at hpos
    refine (rayRadius_eq_top_iff hconv hm.le w).2 fun r hr ↦ ?_
    simp only [map_add, map_smul, smul_eq_mul]
    nlinarith

end Polyhedral

section Rank2CQDef

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Rank-2 Constraint Qualification (`R2CQ`, `\eqref{r2cq}`)**: for a finite family of affine
constraints `g j z = ℓ j z + b j`, whenever two distinct constraints `i ≠ j` are simultaneously
active at a boundary point `z` of the intersection (`g_max z = 0 = g i z = g j z`), their
gradients `ℓ i` and `ℓ j` are linearly independent. -/
def SatisfiesRank2CQ {J : Type*} [Fintype J] [Nonempty J]
    (ℓ : J → StrongDual ℝ E) (b : J → ℝ) : Prop :=
  ∀ z : E, ∀ i j : J, i ≠ j →
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k) = 0 →
    ℓ i z + b i = 0 → ℓ j z + b j = 0 → LinearIndependent ℝ ![ℓ i, ℓ j]

/-- Definitional expansion of `SatisfiesRank2CQ`. -/
theorem satisfiesRank2CQ_def {J : Type*} [Fintype J] [Nonempty J]
    (ℓ : J → StrongDual ℝ E) (b : J → ℝ) :
    SatisfiesRank2CQ ℓ b ↔
      ∀ z : E, ∀ i j : J, i ≠ j →
        (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k) = 0 →
        ℓ i z + b i = 0 → ℓ j z + b j = 0 → LinearIndependent ℝ ![ℓ i, ℓ j] := Iff.rfl

/-- **Pulled-back Rank-2 Constraint Qualification** along `z = m + L x`: whenever two distinct
affine constraints `i ≠ j` are active at `z = m + L x` on the boundary `g_max z = 0`, their
pulled-back gradients `ℓ i ∘L L` and `ℓ j ∘L L` are linearly independent in `StrongDual ℝ F`.
(When `L` is surjective, `SatisfiesRank2CQ` implies `SatisfiesPulledBackRank2CQ`.) -/
def SatisfiesPulledBackRank2CQ {J : Type*} [Fintype J] [Nonempty J]
    (m : E) (L : F →L[ℝ] E) (ℓ : J → StrongDual ℝ E) (b : J → ℝ) : Prop :=
  ∀ x : F, ∀ i j : J, i ≠ j →
    (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k (m + L x) + b k) = 0 →
    ℓ i (m + L x) + b i = 0 → ℓ j (m + L x) + b j = 0 →
    LinearIndependent ℝ ![ℓ i ∘L L, ℓ j ∘L L]

/-- Definitional expansion of `SatisfiesPulledBackRank2CQ`. -/
theorem satisfiesPulledBackRank2CQ_def {J : Type*} [Fintype J] [Nonempty J]
    (m : E) (L : F →L[ℝ] E) (ℓ : J → StrongDual ℝ E) (b : J → ℝ) :
    SatisfiesPulledBackRank2CQ m L ℓ b ↔
      ∀ x : F, ∀ i j : J, i ≠ j →
        (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k (m + L x) + b k) = 0 →
        ℓ i (m + L x) + b i = 0 → ℓ j (m + L x) + b j = 0 →
        LinearIndependent ℝ ![ℓ i ∘L L, ℓ j ∘L L] := Iff.rfl

/-- When `L : F →L[ℝ] E` is surjective, `SatisfiesRank2CQ` implies `SatisfiesPulledBackRank2CQ`. -/
theorem SatisfiesRank2CQ.pulledBack {J : Type*} [Fintype J] [Nonempty J]
    {m : E} {L : F →L[ℝ] E} (hL : Function.Surjective L)
    {ℓ : J → StrongDual ℝ E} {b : J → ℝ} (hcq : SatisfiesRank2CQ ℓ b) :
    SatisfiesPulledBackRank2CQ m L ℓ b := by
  intro x i j hij hmax hi hj
  have hli := hcq (m + L x) i j hij hmax hi hj
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc k
  apply hli c
  ext z
  obtain ⟨y, rfl⟩ := hL z
  have hy := DFunLike.congr_fun hc y
  simpa [Fin.sum_univ_two] using hy

/-- On the identity factor `ContinuousLinearMap.id ℝ E`, pulled-back R2CQ reduces to
`SatisfiesRank2CQ`. -/
@[simp]
theorem satisfiesPulledBackRank2CQ_id {J : Type*} [Fintype J] [Nonempty J]
    (m : E) (ℓ : J → StrongDual ℝ E) (b : J → ℝ) :
    SatisfiesPulledBackRank2CQ m (ContinuousLinearMap.id ℝ E) ℓ b ↔ SatisfiesRank2CQ ℓ b := by
  refine ⟨fun h z i j hij hmax hi hj ↦ ?_, fun h ↦ h.pulledBack Function.surjective_id⟩
  have hz := h (z - m) i j hij (by simpa using hmax) (by simpa using hi) (by simpa using hj)
  simpa using hz

end Rank2CQDef

section Rank2CQ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Almost-sure uniqueness of the minimizing constraint (`Proposition \ref{prop:r2cq}`)**: under
`SatisfiesPulledBackRank2CQ` and strict feasibility at `m` (`ℓ k m + b k < 0`), for
`uniformSphereMeasure F`-almost every `v : sphere (0 : F) 1`, whenever the max-of-affine ray radius
is finite, there is a unique active constraint index `j : J` realizing the minimum ray radius. -/
theorem SatisfiesPulledBackRank2CQ.ae_unique_minimizer_rayRadius [Nontrivial F]
    {J : Type*} [Fintype J] [Nonempty J]
    {m : E} {L : F →L[ℝ] E} {ℓ : J → StrongDual ℝ E} {b : J → ℝ}
    (hm : ∀ k : J, ℓ k m + b k < 0)
    (hcq : SatisfiesPulledBackRank2CQ m L ℓ b) :
    ∀ᵐ v : sphere (0 : F) 1 ∂TauCeti.Probability.uniformSphereMeasure F,
      rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
        m (L (v : F)) < ⊤ →
      ∃! j : J,
        rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
          m (L (v : F)) = rayRadius (fun z ↦ ℓ j z + b j) m (L (v : F)) := by
  classical
  let gMax : E → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k
  let ρMax (v : sphere (0 : F) 1) : ℝ≥0∞ := rayRadius gMax m (L (v : F))
  let ρ (j : J) (v : sphere (0 : F) 1) : ℝ≥0∞ :=
    rayRadius (fun z ↦ ℓ j z + b j) m (L (v : F))
  have hconv : ∀ k : J, ConvexOn ℝ univ (fun z ↦ ℓ k z + b k) := fun k ↦ by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    simp only [map_add, map_smul, smul_eq_mul]
    have hbc : a * b k + c * b k = b k := by rw [← add_mul, hac, one_mul]
    linarith
  have hρ_eq (v : sphere (0 : F) 1) : ρMax v = ⨅ k : J, ρ k v :=
    rayRadius_sup'_eq_iInf hconv (fun k ↦ (hm k).le) (L (v : F))
  have hinf_eq (v : sphere (0 : F) 1) :
      (⨅ k : J, ρ k v) = Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ρ k v) :=
    le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ iInf_le (fun s ↦ ρ s v) k)
      (le_iInf fun k ↦ Finset.inf'_le (fun s ↦ ρ s v) (Finset.mem_univ k))
  have hpos_of_fin : ∀ v : sphere (0 : F) 1, 0 < ρMax v := fun v ↦ by
    rw [hρ_eq v, hinf_eq v]
    obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ ρ k v)
    rw [hk0]
    exact rayRadius_pos_of_lt_zero (hconv k0) (hm k0) (L (v : F))
  have hray_eq : ∀ (v : sphere (0 : F) 1) (k : J), ρMax v < ⊤ → ρMax v = ρ k v →
      0 < ℓ k (L (v : F)) ∧
        (ρMax v).toReal * ℓ k (L (v : F)) = -(ℓ k m + b k) := by
    intro v k hfin hk_eq
    set r : ℝ := (ρMax v).toReal
    have hrpos : 0 < r := ENNReal.toReal_pos (hpos_of_fin v).ne' hfin.ne
    have haff := rayRadius_affine_eq (ℓ k).toLinearMap (b k) (hm k) (L (v : F))
    change ρ k v = if 0 < ℓ k (L (v : F)) then
      ENNReal.ofReal (-(ℓ k m + b k) / ℓ k (L (v : F))) else ⊤ at haff
    rw [← hk_eq, ← ENNReal.ofReal_toReal hfin.ne] at haff
    change ENNReal.ofReal r = _ at haff
    split_ifs at haff with hℓk_pos
    · have hr_eq : r = -(ℓ k m + b k) / ℓ k (L (v : F)) :=
        (ENNReal.ofReal_eq_ofReal_iff hrpos.le
          (div_nonneg (neg_nonneg.2 (hm k).le) hℓk_pos.le)).1 haff
      exact ⟨hℓk_pos, by rw [hr_eq, div_mul_cancel₀ _ hℓk_pos.ne']⟩
    · exact False.elim (ENNReal.ofReal_ne_top haff)
  have hpair : ∀ i j : J, i ≠ j →
      (TauCeti.Probability.uniformSphereMeasure F)
        {v : sphere (0 : F) 1 | ρMax v < ⊤ ∧ ρMax v = ρ i v ∧ ρMax v = ρ j v} = 0 := by
    intro i j hij
    let ci : ℝ := ℓ i m + b i
    let cj : ℝ := ℓ j m + b j
    let ℓF : StrongDual ℝ F := cj • (ℓ i ∘L L) - ci • (ℓ j ∘L L)
    let w : F := (InnerProductSpace.toDual ℝ F).symm ℓF
    by_cases hw : w = 0
    · have hempty :
          {v : sphere (0 : F) 1 | ρMax v < ⊤ ∧ ρMax v = ρ i v ∧ ρMax v = ρ j v} = ∅ := by
        ext v
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hfin, hi_eq, hj_eq⟩
        set r : ℝ := (ρMax v).toReal
        have hrpos : 0 < r := ENNReal.toReal_pos (hpos_of_fin v).ne' hfin.ne
        obtain ⟨hℓi_pos, hri_mul⟩ := hray_eq v i hfin hi_eq
        obtain ⟨hℓj_pos, hrj_mul⟩ := hray_eq v j hfin hj_eq
        have hgi0 : ℓ i (m + L (r • (v : F))) + b i = 0 := by
          simp only [map_add, map_smul, smul_eq_mul]
          linarith
        have hgj0 : ℓ j (m + L (r • (v : F))) + b j = 0 := by
          simp only [map_add, map_smul, smul_eq_mul]
          linarith
        have hgMax0 : gMax (m + L (r • (v : F))) = 0 := by
          refine le_antisymm ?_ ?_
          · rw [Finset.sup'_le_iff]
            intro k _
            have hle_k : ENNReal.ofReal r ≤ ρ k v := by
              rw [ENNReal.ofReal_toReal hfin.ne, hρ_eq v]
              exact iInf_le (fun s ↦ ρ s v) k
            simpa [map_smul] using
              (mem_ray_le_zero_iff_ofReal_le_rayRadius (hconv k) (hm k).le (L (v : F))
                hrpos.le).2 hle_k
          · calc
              0 = ℓ i (m + L (r • (v : F))) + b i := hgi0.symm
              _ ≤ gMax (m + L (r • (v : F))) :=
                    Finset.le_sup' (fun k ↦ ℓ k _ + b k) (Finset.mem_univ i)
        have hli := hcq (r • (v : F)) i j hij hgMax0 hgi0 hgj0
        have hℓF0 : ℓF = 0 := by
          have h := congrArg (InnerProductSpace.toDual ℝ F) hw
          simpa [w] using h
        rw [Fintype.linearIndependent_iff] at hli
        have hci : cj = 0 := by
          have h0 := hli ![cj, -ci] (by
            ext y
            have hy := DFunLike.congr_fun hℓF0 y
            simpa [ℓF, Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using hy) 0
          simpa using h0
        exact (hm j).ne hci
      rw [hempty, measure_empty]
    · have hsub :
          {v : sphere (0 : F) 1 | ρMax v < ⊤ ∧ ρMax v = ρ i v ∧ ρMax v = ρ j v} ⊆
            {v : sphere (0 : F) 1 | ⟪w, (v : F)⟫ = 0} := by
        intro v ⟨hfin, hi_eq, hj_eq⟩
        set r : ℝ := (ρMax v).toReal
        have hrpos : 0 < r := ENNReal.toReal_pos (hpos_of_fin v).ne' hfin.ne
        obtain ⟨_, hri_mul⟩ := hray_eq v i hfin hi_eq
        obtain ⟨_, hrj_mul⟩ := hray_eq v j hfin hj_eq
        have hcross : cj * ℓ i (L (v : F)) = ci * ℓ j (L (v : F)) := by
          have h1 : r * (cj * ℓ i (L (v : F))) = r * (ci * ℓ j (L (v : F))) := by
            calc
              r * (cj * ℓ i (L (v : F))) = cj * (r * ℓ i (L (v : F))) := by ring
              _ = cj * (-ci) := by rw [hri_mul]
              _ = ci * (-cj) := by ring
              _ = ci * (r * ℓ j (L (v : F))) := by rw [hrj_mul]
              _ = r * (ci * ℓ j (L (v : F))) := by ring
          exact mul_left_cancel₀ hrpos.ne' h1
        simp only [mem_ofPred_eq, w, InnerProductSpace.toDual_symm_apply, ℓF,
          sub_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
        linarith
      exact measure_mono_null hsub (uniformSphereMeasure_hyperplane_eq_zero hw)
  let bad : Set (sphere (0 : F) 1) :=
    ⋃ (p : {p : J × J // p.1 ≠ p.2}),
      {v : sphere (0 : F) 1 | ρMax v < ⊤ ∧ ρMax v = ρ p.1.1 v ∧ ρMax v = ρ p.1.2 v}
  have hbad : (TauCeti.Probability.uniformSphereMeasure F) bad = 0 :=
    measure_iUnion_null fun p ↦ hpair p.1.1 p.1.2 p.2
  have hae : ∀ᵐ v : sphere (0 : F) 1 ∂TauCeti.Probability.uniformSphereMeasure F, v ∉ bad :=
    ae_iff.2 (by simpa using hbad)
  filter_upwards [hae] with v hv hfin
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ ρ k v)
  refine ⟨j0, ?_, fun j hj ↦ ?_⟩
  · change ρMax v = ρ j0 v
    rw [hρ_eq v, hinf_eq v, hj0]
  · by_contra hij
    apply hv
    refine mem_iUnion.2 ⟨⟨(j, j0), hij⟩, hfin, hj, ?_⟩
    change ρMax v = ρ j0 v
    rw [hρ_eq v, hinf_eq v, hj0]

/-- Surjective-factor corollary of `SatisfiesPulledBackRank2CQ.ae_unique_minimizer_rayRadius`. -/
theorem SatisfiesRank2CQ.ae_unique_minimizer_rayRadius [Nontrivial F]
    {J : Type*} [Fintype J] [Nonempty J]
    {m : E} {L : F →L[ℝ] E} (hL : Function.Surjective L)
    {ℓ : J → StrongDual ℝ E} {b : J → ℝ}
    (hm : ∀ k : J, ℓ k m + b k < 0) (hcq : SatisfiesRank2CQ ℓ b) :
    ∀ᵐ v : sphere (0 : F) 1 ∂TauCeti.Probability.uniformSphereMeasure F,
      rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
        m (L (v : F)) < ⊤ →
      ∃! j : J,
        rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
          m (L (v : F)) = rayRadius (fun z ↦ ℓ j z + b j) m (L (v : F)) :=
  (hcq.pulledBack hL).ae_unique_minimizer_rayRadius hm

/-- Almost-sure simultaneous uniqueness over `N` i.i.d. uniform sphere draws under `Measure.pi`.
-/
theorem SatisfiesPulledBackRank2CQ.ae_pi_unique_minimizer_rayRadius [Nontrivial F]
    {J : Type*} [Fintype J] [Nonempty J] (N : ℕ)
    {m : E} {L : F →L[ℝ] E} {ℓ : J → StrongDual ℝ E} {b : J → ℝ}
    (hm : ∀ k : J, ℓ k m + b k < 0) (hcq : SatisfiesPulledBackRank2CQ m L ℓ b) :
    ∀ᵐ v : Fin N → sphere (0 : F) 1
        ∂Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.uniformSphereMeasure F),
      ∀ i : Fin N,
        rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
          m (L (v i : F)) < ⊤ →
        ∃! j : J,
          rayRadius (fun z ↦ Finset.univ.sup' Finset.univ_nonempty fun k ↦ ℓ k z + b k)
            m (L (v i : F)) = rayRadius (fun z ↦ ℓ j z + b j) m (L (v i : F)) := by
  have hsingle := hcq.ae_unique_minimizer_rayRadius hm
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun _ : Fin N ↦ TauCeti.Probability.uniformSphereMeasure F) i)
    |>.quasiMeasurePreserving.ae hsingle

end Rank2CQ

end PolyhedralRank2CQ

end ProbabilityTheory
