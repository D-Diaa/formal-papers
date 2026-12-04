module

public import PaperLib.Statistics.Nonparametric.SmirnovLil
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Quantile

import PaperLib.Probability.Concentration.BoundedLil
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Law of the Iterated Logarithm for the Left-Truncated Right-Censored Product-Limit Estimator

This module establishes the uniform law of the iterated logarithm (Gijbels & Wang 1993,
Corollary 1) for the nonparametric product-limit cumulative distribution estimator under random
left truncation and right censoring (LTRC) on a compact risk interval $[a, b]$, without
requiring a Lebesgue density on the lifetime, censoring, or truncation variables.

## Main declarations

- `ProbabilityTheory.ltrcEmpRisk`: empirical at-risk proportion
  $C_n(y) = n^{-1} \sum_{k < n} \mathbf{1}_{\{T_k \le y \le Z_k\}}$.
- `ProbabilityTheory.ltrcProductLimitSurv`, `ProbabilityTheory.ltrcProductLimitCdf`:
  product-limit survival estimator $\hat{S}_n(y)$ and cumulative distribution estimator
  $\hat{F}_n(y) = 1 - \hat{S}_n(y)$ for left-truncated right-censored samples.
- `ProbabilityTheory.ae_eventually_sup_ordConnected_markedSubdist_sub_le`: uniform law of the
  iterated logarithm for binary-marked empirical subdistributions over arbitrary order-connected
  subsets of $\mathbb{R}$, with sharp constant $2$.
- `ProbabilityTheory.ae_eventually_sup_ltrcProductLimitCdf_sub_le`: uniform law of the iterated
  logarithm $\sup_{t \in [a, b]} |\hat{F}_n(t) - F(t)| = O(\sqrt{\log\log n / n})$ almost
  surely under continuous lifetime and censoring distributions and a positive risk lower bound
  $\beta \le C(y)$ on $[a, b]$.
- `ProbabilityTheory.exists_ltrc_productLimit_lil_witness`,
  `ProbabilityTheory.not_ae_eventually_sup_ltrcProductLimitCdf_of_no_risk_lb`: joint non-vacuity
  witness with non-degenerate truncation ($0 < \alpha < 1$) and sharpness counterexample when the
  risk lower bound on $[a, b]$ is omitted.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. LTRC Empirical At-Risk Process and Product-Limit Estimator -/

section Estimators

/-- Finite-sample empirical at-risk proportion
$C_n(y) = n^{-1} \sum_{k = 0}^{n - 1} \mathbf{1}_{\{T_k \le y \le Z_k\}}$ for left-truncated
right-censored observations $(Z_k, T_k)$. -/
def ltrcEmpRisk (Z T : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if T k ≤ y ∧ y ≤ Z k then (1 : ℝ) else 0

/-- Definitional expansion of `ltrcEmpRisk`. -/
theorem ltrcEmpRisk_def (Z T : ℕ → ℝ) (n : ℕ) :
    ltrcEmpRisk Z T n = fun y ↦
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if T k ≤ y ∧ y ≤ Z k then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `ltrcEmpRisk`. -/
@[simp, grind =]
theorem ltrcEmpRisk_apply (Z T : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ltrcEmpRisk Z T n y =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, if T k ≤ y ∧ y ≤ Z k then (1 : ℝ) else 0 := by rfl

/-- The empirical at-risk proportion `ltrcEmpRisk` is always nonnegative. -/
theorem ltrcEmpRisk_nonneg (Z T : ℕ → ℝ) (n : ℕ) (y : ℝ) : 0 ≤ ltrcEmpRisk Z T n y := by
  rw [ltrcEmpRisk_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> norm_num)

/-- The empirical at-risk proportion `ltrcEmpRisk` is bounded above by `1`. -/
theorem ltrcEmpRisk_le_one (Z T : ℕ → ℝ) (n : ℕ) (y : ℝ) : ltrcEmpRisk Z T n y ≤ 1 := by
  rw [ltrcEmpRisk_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : (∑ k ∈ Finset.range n, if T k ≤ y ∧ y ≤ Z k then (1 : ℝ) else 0) ≤ n :=
      (Finset.sum_le_sum fun k _ ↦
        show (if T k ≤ y ∧ y ≤ Z k then (1 : ℝ) else 0) ≤ 1 by split_ifs <;> norm_num).trans_eq
        (by simp)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (inv_mul_cancel₀ hn_pos.ne')

/-- Left-truncated right-censored product-limit survival estimator
$\hat{S}_n(y) = \prod_{k < n,\, Z_k \le y} \bigl(1 - \frac{1}{n C_n(Z_k)}\bigr)^{\delta_k}$. -/
def ltrcProductLimitSurv (Z T δ : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ≤ y),
    (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Z T n (Z k)) ^ δ k

/-- Definitional expansion of `ltrcProductLimitSurv`. -/
theorem ltrcProductLimitSurv_def (Z T δ : ℕ → ℝ) (n : ℕ) :
    ltrcProductLimitSurv Z T δ n = fun y ↦
      ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ≤ y),
        (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Z T n (Z k)) ^ δ k := by rfl

/-- Pointwise evaluation of `ltrcProductLimitSurv`. -/
@[simp, grind =]
theorem ltrcProductLimitSurv_apply (Z T δ : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ltrcProductLimitSurv Z T δ n y =
      ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ≤ y),
        (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Z T n (Z k)) ^ δ k := by rfl

/-- When each censoring indicator `δ k` takes values in `{0, 1}` on `Finset.range n`, the
product-limit survival estimator reduces to the product over uncensored observations `δ k = 1`. -/
theorem ltrcProductLimitSurv_eq_prod_uncensored {Z T δ : ℕ → ℝ} {n : ℕ} {y : ℝ}
    (hδ : ∀ k ∈ Finset.range n, δ k = 0 ∨ δ k = 1) :
    ltrcProductLimitSurv Z T δ n y =
      ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ≤ y ∧ δ k = 1),
        (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Z T n (Z k)) := by
  rw [ltrcProductLimitSurv_apply]
  have hsub : (Finset.range n).filter (fun k ↦ Z k ≤ y ∧ δ k = 1) ⊆
      (Finset.range n).filter (fun k ↦ Z k ≤ y) := fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
  have hpow : ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ≤ y ∧ δ k = 1),
        (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Z T n (Z k)) =
      ∏ k ∈ (Finset.range n).filter (fun k ↦ Z k ≤ y ∧ δ k = 1),
        (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Z T n (Z k)) ^ δ k :=
    Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2.2, Real.rpow_one]
  rw [hpow]
  refine (Finset.prod_subset hsub fun k hk hnot ↦ ?_).symm
  rw [Finset.mem_filter] at hk hnot
  rcases hδ k hk.1 with hk0 | hk1
  · rw [hk0, Real.rpow_zero]
  · exact absurd ⟨hk.1, hk.2, hk1⟩ hnot

/-- Left-truncated right-censored product-limit cumulative distribution estimator
$\hat{F}_n(y) = 1 - \hat{S}_n(y)$. -/
def ltrcProductLimitCdf (Z T δ : ℕ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  1 - ltrcProductLimitSurv Z T δ n y

/-- Definitional expansion of `ltrcProductLimitCdf`. -/
theorem ltrcProductLimitCdf_def (Z T δ : ℕ → ℝ) (n : ℕ) :
    ltrcProductLimitCdf Z T δ n = fun y ↦ 1 - ltrcProductLimitSurv Z T δ n y := by rfl

/-- Pointwise evaluation of `ltrcProductLimitCdf`. -/
@[simp, grind =]
theorem ltrcProductLimitCdf_apply (Z T δ : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ltrcProductLimitCdf Z T δ n y = 1 - ltrcProductLimitSurv Z T δ n y := by rfl

end Estimators

/-! ### 2. Marked Subdistribution LIL Over Order-Connected Sets -/

section OrdConnectedMarkedLil

private def markedArctanEmbed (p : ℝ × ℝ) : ℝ :=
  if p.2 = 1 then Real.arctan p.1 else 2

private lemma measurable_markedArctanEmbed : Measurable markedArctanEmbed := by
  classical
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage measurable_snd
  exact Measurable.ite hset (Real.continuous_arctan.measurable.comp measurable_fst) measurable_const

private lemma ordConnected_arctan_image {J : Set ℝ} (hJ : J.OrdConnected) :
    (Real.arctan '' J).OrdConnected := ⟨by
  rintro x ⟨a, ha, rfl⟩ z ⟨b, hb, rfl⟩ y ⟨hxy, hyz⟩
  have hy1 : -(Real.pi / 2) < y := (Real.neg_pi_div_two_lt_arctan a).trans_le hxy
  have hy2 : y < Real.pi / 2 := hyz.trans_lt (Real.arctan_lt_pi_div_two b)
  refine ⟨Real.tan y, hJ.out ha hb ⟨?_, ?_⟩, Real.arctan_tan hy1 hy2⟩
  · exact Real.arctan_strictMono.le_iff_le.mp (by simpa [Real.arctan_tan hy1 hy2] using hxy)
  · exact Real.arctan_strictMono.le_iff_le.mp (by simpa [Real.arctan_tan hy1 hy2] using hyz)⟩

private lemma markedArctanEmbed_mem_arctan_image_iff (J : Set ℝ) (z d : ℝ) :
    markedArctanEmbed (z, d) ∈ Real.arctan '' J ↔ d = 1 ∧ z ∈ J := by
  dsimp only [markedArctanEmbed]
  split_ifs with hd
  · simp [hd, Real.arctan_strictMono.injective.mem_set_image]
  · refine ⟨fun ⟨w, _, hw⟩ ↦ ?_, fun h ↦ absurd h.1 hd⟩
    linarith [Real.arctan_lt_pi_div_two w, Real.pi_lt_four]

/-- **Uniform law of the iterated logarithm for marked subdistributions over order-connected
sets**: if $((Z_i, \delta_i))_{i \in \mathbb{N}}$ are i.i.d. pairs on $(\Omega, \mu)$, then
almost surely for every $\varepsilon > 0$ and all sufficiently large $n$, uniformly over all
order-connected sets $J \subseteq \mathbb{R}$,
$|n^{-1}\sum_{k < n} \mathbf{1}_{\{Z_k \in J,\, \delta_k = 1\}} -
\mu(\{\delta_0 = 1 \wedge Z_0 \in J\})| \le (2 + \varepsilon)\sqrt{\frac{\log\log n}{2n}}$. -/
theorem ae_eventually_sup_ordConnected_markedSubdist_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z δ : ℕ → Ω → ℝ} (hZ : ∀ i, Measurable (Z i)) (hδ : ∀ i, Measurable (δ i))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, δ i ω)) μ)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, δ i ω)) (fun ω ↦ (Z 0 ω, δ 0 ω)) μ μ) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ J : Set ℝ, [J.OrdConnected] →
      |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          @ite ℝ (Z k ω ∈ J ∧ δ k ω = 1) (Classical.propDecidable _) 1 0) -
        μ.real {ω' | δ 0 ω' = 1 ∧ Z 0 ω' ∈ J}| ≤
        (2 + ε) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) := by
  classical
  let U : ℕ → Ω → ℝ := fun i ω ↦ markedArctanEmbed (Z i ω, δ i ω)
  have hU : ∀ i, Measurable (U i) :=
    fun i ↦ measurable_markedArctanEmbed.comp ((hZ i).prodMk (hδ i))
  have hU_ind : iIndepFun U μ :=
    hindep.comp (fun _ ↦ markedArctanEmbed) (fun _ ↦ measurable_markedArctanEmbed)
  let Q : Measure ℝ := μ.map (U 0)
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (hU 0).aemeasurable).mpr inferInstance
  have hU_map : ∀ i, μ.map (U i) = Q :=
    fun i ↦ ((hident i).comp measurable_markedArctanEmbed).map_eq
  filter_upwards [ae_eventually_kolmogorovSmirnovDist_le hU hU_map hU_ind] with ω hω_lil
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hω_lil (ε / 2) (half_pos hε))
  rw [eventually_atTop]
  refine ⟨M₀ + 1, fun n hn J hJ ↦ ?_⟩
  have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  let emp : Measure ℝ := TauCeti.Probability.empiricalMeasure (fun i ↦ U i ω) (n - 1)
  have hord : (Real.arctan '' J).OrdConnected := ordConnected_arctan_image hJ
  have hemp_prob : IsProbabilityMeasure emp := inferInstance
  obtain ⟨hJ_meas, hks⟩ :=
    abs_measureReal_ordConnected_sub_le_two_mul_kolmogorovSmirnovDist emp Q (Real.arctan '' J)
  have hemp_eq : emp.real (Real.arctan '' J) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        @ite ℝ (Z k ω ∈ J ∧ δ k ω = 1) (Classical.propDecidable _) 1 0 := by
    rw [measureReal_def, TauCeti.Probability.empiricalMeasure_apply_toReal hJ_meas, hn_eq]
    refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hmem : U k ω ∈ Real.arctan '' J ↔ Z k ω ∈ J ∧ δ k ω = 1 := by
      dsimp only [U]; rw [markedArctanEmbed_mem_arctan_image_iff, and_comm]
    by_cases h : Z k ω ∈ J ∧ δ k ω = 1
    · rw [Set.indicator_of_mem (hmem.mpr h), Pi.one_apply]; split_ifs; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp h)]; split_ifs; rfl
  have hQ_eq : Q.real (Real.arctan '' J) = μ.real {ω' | δ 0 ω' = 1 ∧ Z 0 ω' ∈ J} := by
    rw [map_measureReal_apply (hU 0) hJ_meas]; congr 1; ext ω'
    exact markedArctanEmbed_mem_arctan_image_iff J (Z 0 ω') (δ 0 ω')
  rw [← hemp_eq, ← hQ_eq]
  have hbound := hks.trans (mul_le_mul_of_nonneg_left (hM₀ (n - 1) (by omega)) (by norm_num))
  rw [hn_eq] at hbound
  exact hbound.trans_eq (by ring)

end OrdConnectedMarkedLil

/-! ### 3. LTRC Identifiability, Log-Survival Expansion, and Uniform LIL -/

section ProductLimitLil

private lemma nullSingletonClass_map_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y S : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S)
    (hY_atom : ∀ y, (P.map Y) {y} = 0) (hS_atom : ∀ y, (P.map S) {y} = 0) :
    NullSingletonClass (P.map fun ω ↦ min (Y ω) (S ω)) := ⟨fun y ↦ by
  have hsub : (fun ω ↦ min (Y ω) (S ω)) ⁻¹' {y} ⊆ Y ⁻¹' {y} ∪ S ⁻¹' {y} := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union] at hω ⊢
    rcases min_cases (Y ω) (S ω) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · exact Or.inl (hmin.symm.trans hω)
    · exact Or.inr (hmin.symm.trans hω)
  rw [Measure.map_apply (hY.min hS) (measurableSet_singleton y)]
  exact measure_mono_null hsub (measure_union_null
    (by simpa [Measure.map_apply hY (measurableSet_singleton y)] using hY_atom y)
    (by simpa [Measure.map_apply hS (measurableSet_singleton y)] using hS_atom y))⟩

private lemma one_sub_cdf_min_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y S : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S)
    (hYS : IndepFun Y S P) (y : ℝ) :
    1 - cdf (P.map fun ω ↦ min (Y ω) (S ω)) y =
      (1 - cdf (P.map Y) y) * (1 - cdf (P.map S) y) := by
  have hZ : Measurable fun ω ↦ min (Y ω) (S ω) := hY.min hS
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hPS : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hPZ : IsProbabilityMeasure (P.map fun ω ↦ min (Y ω) (S ω)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hpre : (fun ω ↦ min (Y ω) (S ω)) ⁻¹' Set.Ioi y =
      Y ⁻¹' Set.Ioi y ∩ S ⁻¹' Set.Ioi y := by ext ω; simp [lt_min_iff]
  rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    ← Measure.measureReal_Ioi_eq_one_sub_cdf,
    map_measureReal_apply hZ measurableSet_Ioi, hpre, measureReal_def,
    hYS.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Ioi,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    ← map_measureReal_apply hY measurableSet_Ioi, ← map_measureReal_apply hS measurableSet_Ioi]

private lemma cdf_eq_zero_of_ha_low {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y S : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S)
    (hYS : IndepFun Y S P) (hY_atom : ∀ y, (P.map Y) {y} = 0)
    (hS_atom : ∀ y, (P.map S) {y} = 0) {a : ℝ}
    (ha_low : ∀ y < a, cdf (P.map fun ω ↦ min (Y ω) (S ω)) y = 0) :
    cdf (P.map fun ω ↦ min (Y ω) (S ω)) a = 0 ∧
      cdf (P.map Y) a = 0 ∧ cdf (P.map S) a = 0 ∧
      ∀ᵐ ω ∂P, a < min (Y ω) (S ω) := by
  have hZ : Measurable fun ω ↦ min (Y ω) (S ω) := hY.min hS
  have hPZ : IsProbabilityMeasure (P.map fun ω ↦ min (Y ω) (S ω)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hPZ_null : NullSingletonClass (P.map fun ω ↦ min (Y ω) (S ω)) :=
    nullSingletonClass_map_min hY hS hY_atom hS_atom
  have hcont : Continuous (cdf (P.map fun ω ↦ min (Y ω) (S ω))) :=
    Measure.continuous_cdf_of_noAtoms _
  let s : ℕ → ℝ := fun n ↦ a - 1 / ((n : ℝ) + 1)
  have hs_lim : Tendsto s atTop (𝓝 a) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [s] using tendsto_const_nhds.sub h0
  have hs_val : ∀ n : ℕ, cdf (P.map fun ω ↦ min (Y ω) (S ω)) (s n) = 0 := fun n ↦
    ha_low (s n) (by dsimp only [s]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hs_tend0 : Tendsto (fun n ↦ cdf (P.map fun ω ↦ min (Y ω) (S ω)) (s n)) atTop (𝓝 0) := by
    simp_rw [hs_val]; exact tendsto_const_nhds
  have hZa : cdf (P.map fun ω ↦ min (Y ω) (S ω)) a = 0 :=
    tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hs_lim) hs_tend0
  have hmul : (1 - cdf (P.map Y) a) * (1 - cdf (P.map S) a) = 1 := by
    rw [← one_sub_cdf_min_eq_mul hY hS hYS a, hZa, sub_zero]
  have hYa : cdf (P.map Y) a = 0 := by
    nlinarith [cdf_nonneg (P.map Y) a, cdf_le_one (P.map Y) a,
      cdf_nonneg (P.map S) a, cdf_le_one (P.map S) a]
  have hSa : cdf (P.map S) a = 0 := by
    nlinarith [cdf_nonneg (P.map Y) a, cdf_le_one (P.map Y) a,
      cdf_nonneg (P.map S) a, cdf_le_one (P.map S) a]
  have hae : ∀ᵐ ω ∂P, a < min (Y ω) (S ω) := by
    rw [ae_iff]
    have hnot : {ω | ¬ a < min (Y ω) (S ω)} = (fun ω ↦ min (Y ω) (S ω)) ⁻¹' Set.Iic a := by
      ext ω; simp only [Set.mem_ofPred_eq, not_lt, Set.mem_preimage, Set.mem_Iic]
    rw [hnot, ← Measure.map_apply hZ measurableSet_Iic, ← ofReal_cdf, hZa, ENNReal.ofReal_zero]
  exact ⟨hZa, hYa, hSa, hae⟩

private lemma ltrc_risk_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y S T : Ω → ℝ}
    (hY : Measurable Y) (hS : Measurable S) (hT : Measurable T)
    (hTY : IndepFun T (fun ω ↦ (Y ω, S ω)) P) (hYS : IndepFun Y S P)
    (hY_atom : ∀ y, (P.map Y) {y} = 0) (hS_atom : ∀ y, (P.map S) {y} = 0) (y : ℝ) :
    (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)} =
      (P.real {ω | T ω ≤ min (Y ω) (S ω)})⁻¹ * cdf (P.map T) y *
        (1 - cdf (P.map Y) y) * (1 - cdf (P.map S) y) := by
  let A : Set Ω := {ω | T ω ≤ min (Y ω) (S ω)}
  have hA_meas : MeasurableSet A := measurableSet_le hT (hY.min hS)
  have hsub : A ∩ {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)} =
      {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)} :=
    Set.inter_eq_right.mpr fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  have hZ : Measurable fun ω ↦ min (Y ω) (S ω) := hY.min hS
  have hPZ : IsProbabilityMeasure (P.map fun ω ↦ min (Y ω) (S ω)) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hPZ_null : NullSingletonClass (P.map fun ω ↦ min (Y ω) (S ω)) :=
    nullSingletonClass_map_min hY hS hY_atom hS_atom
  have hPT : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hpre : {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)} =
      T ⁻¹' Set.Iic y ∩ (fun ω ↦ (Y ω, S ω)) ⁻¹' {p : ℝ × ℝ | y ≤ min p.1 p.2} := by
    ext ω; simp
  have hm2 : MeasurableSet {p : ℝ × ℝ | y ≤ min p.1 p.2} :=
    measurableSet_le measurable_const (measurable_fst.min measurable_snd)
  have hP_inter : P.real (T ⁻¹' Set.Iic y ∩
        (fun ω ↦ (Y ω, S ω)) ⁻¹' {p : ℝ × ℝ | y ≤ min p.1 p.2}) =
      P.real (T ⁻¹' Set.Iic y) *
        P.real ((fun ω ↦ (Y ω, S ω)) ⁻¹' {p : ℝ × ℝ | y ≤ min p.1 p.2}) := by
    rw [measureReal_def, hTY.measure_inter_preimage_eq_mul _ _ measurableSet_Iic hm2,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hIci : P.real ((fun ω ↦ (Y ω, S ω)) ⁻¹' {p : ℝ × ℝ | y ≤ min p.1 p.2}) =
      (1 - cdf (P.map Y) y) * (1 - cdf (P.map S) y) := by
    have hpre2 : (fun ω ↦ (Y ω, S ω)) ⁻¹' {p : ℝ × ℝ | y ≤ min p.1 p.2} =
        (fun ω ↦ min (Y ω) (S ω)) ⁻¹' Set.Ici y := by ext ω; simp
    rw [hpre2, ← map_measureReal_apply hZ measurableSet_Ici,
      measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
      one_sub_cdf_min_eq_mul hY hS hYS y]
  rw [measureReal_def, cond_apply hA_meas, hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, hpre, hP_inter,
    ← map_measureReal_apply hT measurableSet_Iic, ← cdf_eq_real, hIci]
  ring

private lemma lintegral_muH1_eq {Ω Ω_obs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_obs]
    {P : Measure Ω} {P_obs : Measure Ω_obs} [IsProbabilityMeasure P]
    {Y S T : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S) (hT : Measurable T)
    (hTY : IndepFun T (fun ω ↦ (Y ω, S ω)) P) (hYS : IndepFun Y S P)
    (hS_atom : ∀ y, (P.map S) {y} = 0)
    {Zs Ts δs : ℕ → Ω_obs → ℝ} (hZs : ∀ i, Measurable (Zs i))
    (hTs : ∀ i, Measurable (Ts i)) (hδs : ∀ i, Measurable (δs i))
    (hobs_law : ∀ i, P_obs.map (fun ω ↦ (Zs i ω, Ts i ω, δs i ω)) =
      (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).map
        (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0)))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂((P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0)) =
      (P {ω | T ω ≤ min (Y ω) (S ω)})⁻¹ *
        ∫⁻ y, g y * ENNReal.ofReal (cdf (P.map T) y * (1 - cdf (P.map S) y)) ∂(P.map Y) := by
  let A : Set Ω := {ω | T ω ≤ min (Y ω) (S ω)}
  have hA_meas : MeasurableSet A := measurableSet_le hT (hY.min hS)
  let Φ_obs : Ω_obs → ℝ × ℝ × ℝ := fun ω ↦ (Zs 0 ω, Ts 0 ω, δs 0 ω)
  have hΦ_obs : Measurable Φ_obs := (hZs 0).prodMk ((hTs 0).prodMk (hδs 0))
  let Φ_pop : Ω → ℝ × ℝ × ℝ := fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0)
  have hΦ_pop : Measurable Φ_pop := (hY.min hS).prodMk
    (hT.prodMk (Measurable.ite (measurableSet_le hY hS) measurable_const measurable_const))
  let G : ℝ × ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2.2 = 1 then g p.1 else 0
  have hG : Measurable G := Measurable.ite
    ((measurableSet_singleton (1 : ℝ)).preimage (measurable_snd.comp measurable_snd))
    (hg.comp measurable_fst) measurable_const
  have hδ_meas : MeasurableSet {ω : Ω_obs | δs 0 ω = 1} :=
    (measurableSet_singleton (1 : ℝ)).preimage (hδs 0)
  have hlhs1 : ∫⁻ y, g y ∂((P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0)) =
      ∫⁻ ω, G (Φ_obs ω) ∂P_obs := by
    rw [lintegral_map hg (hZs 0), ← lintegral_indicator hδ_meas]
    exact lintegral_congr fun ω ↦ by by_cases h1 : δs 0 ω = 1 <;> simp [G, Φ_obs, h1]
  have hlhs2 : ∫⁻ ω, G (Φ_obs ω) ∂P_obs = ∫⁻ ω, G (Φ_pop ω) ∂(P[|A]) := by
    rw [← lintegral_map hG hΦ_obs, hobs_law 0, lintegral_map hG hΦ_pop]
  have hlhs3 : ∫⁻ ω, G (Φ_pop ω) ∂(P[|A]) =
      (P A)⁻¹ * ∫⁻ ω, (if T ω ≤ Y ω ∧ Y ω ≤ S ω then g (Y ω) else 0) ∂P := by
    rw [cond, lintegral_smul_measure, ← lintegral_indicator hA_meas]; congr 1
    refine lintegral_congr fun ω ↦ ?_
    dsimp only [A, G, Φ_pop]
    by_cases hYS : Y ω ≤ S ω
    · by_cases hTY : T ω ≤ Y ω
      · rw [Set.indicator_of_mem (le_min hTY (hTY.trans hYS))]; simp [hYS, hTY]
      · rw [Set.indicator_of_notMem (fun (h : T ω ≤ min _ _) ↦ hTY (h.trans (min_le_left _ _)))]
        simp [hYS, hTY]
    · simp [hYS]
  have hprod_law : P.map (fun ω ↦ (T ω, (Y ω, S ω))) =
      (P.map T).prod ((P.map Y).prod (P.map S)) := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable
      (hY.prodMk hS).aemeasurable).mp hTY
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hS.aemeasurable).mp hYS
    change P.map (fun ω ↦ (T ω, (Y ω, S ω))) = (P.map T).prod ((P.map Y).prod (P.map S))
    rw [h1, h2]
  have hPT : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hPS : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have : NullSingletonClass (P.map S) := ⟨hS_atom⟩
  let F₃ : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦ if p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 then g p.2.1 else 0
  have hF₃ : Measurable F₃ := Measurable.ite
    ((measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)).inter
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_snd.comp measurable_snd)))
    (hg.comp (measurable_fst.comp measurable_snd)) measurable_const
  have hlhs4 : ∫⁻ ω, (if T ω ≤ Y ω ∧ Y ω ≤ S ω then g (Y ω) else 0) ∂P =
      ∫⁻ y, g y * ENNReal.ofReal (cdf (P.map T) y * (1 - cdf (P.map S) y)) ∂(P.map Y) := by
    have hmap3 : ∫⁻ ω, (if T ω ≤ Y ω ∧ Y ω ≤ S ω then g (Y ω) else 0) ∂P =
        ∫⁻ p, F₃ p ∂((P.map T).prod ((P.map Y).prod (P.map S))) := by
      rw [← hprod_law, lintegral_map hF₃ (hT.prodMk (hY.prodMk hS))]
    rw [hmap3, lintegral_prod_symm _ hF₃.aemeasurable]
    have hinner1 : ∀ q : ℝ × ℝ, (∫⁻ t : ℝ, F₃ (t, q) ∂(P.map T)) =
        if q.1 ≤ q.2 then g q.1 * ENNReal.ofReal (cdf (P.map T) q.1) else 0 := fun q ↦ by
      by_cases hq : q.1 ≤ q.2
      · have heq : (fun t : ℝ ↦ F₃ (t, q)) = (Set.Iic q.1).indicator (fun _ ↦ g q.1) := by
          ext t; by_cases ht : t ≤ q.1 <;> simp [F₃, hq, ht]
        rw [heq, lintegral_indicator measurableSet_Iic, lintegral_const,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ofReal_cdf]
        simp [hq]
      · have heq : (fun t : ℝ ↦ F₃ (t, q)) = 0 := by ext t; simp [F₃, hq]
        rw [heq]; change ∫⁻ _t : ℝ, (0 : ℝ≥0∞) ∂(P.map T) = _; simp [hq]
    simp_rw [hinner1]
    let F₂ : ℝ × ℝ → ℝ≥0∞ := fun q ↦
      if q.1 ≤ q.2 then g q.1 * ENNReal.ofReal (cdf (P.map T) q.1) else 0
    have hF₂ : Measurable F₂ := Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      (hg.comp measurable_fst |>.mul
        (ENNReal.measurable_ofReal.comp ((cdf (P.map T)).mono.measurable.comp measurable_fst)))
      measurable_const
    rw [lintegral_prod _ hF₂.aemeasurable]
    refine lintegral_congr fun y ↦ ?_
    have heq2 : (fun s : ℝ ↦ F₂ (y, s)) =
        (Set.Ici y).indicator (fun _ ↦ g y * ENNReal.ofReal (cdf (P.map T) y)) := by
      ext s; by_cases hys : y ≤ s <;> simp [F₂, hys]
    have hS_ici : (P.map S) (Set.Ici y) = ENNReal.ofReal (1 - cdf (P.map S) y) := by
      rw [← measure_congr (Ioi_ae_eq_Ici (μ := P.map S) (a := y)),
        ← Measure.measureReal_Ioi_eq_one_sub_cdf, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top (P.map S) (Set.Ioi y))]
    rw [heq2, lintegral_indicator measurableSet_Ici, lintegral_const,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hS_ici, mul_assoc,
      ← ENNReal.ofReal_mul (cdf_nonneg (P.map T) y)]
  rw [hlhs1, hlhs2, hlhs3, hlhs4]

private lemma setIntegral_muH1_inv_risk_eq {Ω Ω_obs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_obs]
    {P : Measure Ω} {P_obs : Measure Ω_obs} [IsProbabilityMeasure P]
    {Y S T : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S) (hT : Measurable T)
    (hα_pos : 0 < P.real {ω | T ω ≤ min (Y ω) (S ω)})
    (hTY : IndepFun T (fun ω ↦ (Y ω, S ω)) P) (hYS : IndepFun Y S P)
    (hY_atom : ∀ y, (P.map Y) {y} = 0) (hS_atom : ∀ y, (P.map S) {y} = 0)
    {Zs Ts δs : ℕ → Ω_obs → ℝ} (hZs : ∀ i, Measurable (Zs i))
    (hTs : ∀ i, Measurable (Ts i)) (hδs : ∀ i, Measurable (δs i))
    (hobs_law : ∀ i, P_obs.map (fun ω ↦ (Zs i ω, Ts i ω, δs i ω)) =
      (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).map
        (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0)))
    {a b β t : ℝ}
    (ha_low : ∀ y < a, cdf (P.map fun ω ↦ min (Y ω) (S ω)) y = 0)
    (hβ_pos : 0 < β)
    (hβ : ∀ y ∈ Set.Icc a b, β ≤
      (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)})
    (ht : t ∈ Set.Icc a b) :
    ∫ y in Set.Icc a t,
        ((P[|{ω | T ω ≤ min (Y ω) (S ω)}]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)})⁻¹
      ∂((P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0)) =
      -Real.log (1 - cdf (P.map Y) t) := by
  let A : Set Ω := {ω | T ω ≤ min (Y ω) (S ω)}
  let α : ℝ := P.real A
  let F : ℝ → ℝ := cdf (P.map Y)
  let G : ℝ → ℝ := cdf (P.map S)
  let L : ℝ → ℝ := cdf (P.map T)
  let C : ℝ → ℝ := fun y ↦ (P[|A]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)}
  let μ_H1 : Measure ℝ := (P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0)
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hC_eq : ∀ y, C y = α⁻¹ * L y * (1 - F y) * (1 - G y) :=
    ltrc_risk_eq hY hS hT hTY hYS hY_atom hS_atom
  have hC_meas : Measurable C := by
    rw [show C = fun y ↦ α⁻¹ * L y * (1 - F y) * (1 - G y) from funext hC_eq]
    exact (((measurable_const.mul (cdf (P.map T)).mono.measurable).mul
      (measurable_const.sub (cdf (P.map Y)).mono.measurable)).mul
      (measurable_const.sub (cdf (P.map S)).mono.measurable))
  let g : ℝ → ℝ := (Set.Icc a t).indicator (fun y ↦ (C y)⁻¹)
  have hg_meas : Measurable g := hC_meas.inv.indicator measurableSet_Icc
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp only [g]; by_cases hy : y ∈ Set.Icc a t
    · rw [Set.indicator_of_mem hy]
      exact inv_nonneg.mpr (hβ_pos.le.trans (hβ y ⟨hy.1, hy.2.trans ht.2⟩))
    · rw [Set.indicator_of_notMem hy]
  have hmul_meas : Measurable fun y ↦ g y * (L y * (1 - G y)) :=
    hg_meas.mul ((cdf (P.map T)).mono.measurable.mul
      (measurable_const.sub (cdf (P.map S)).mono.measurable))
  have hmul_nn : ∀ y, 0 ≤ g y * (L y * (1 - G y)) := fun y ↦
    mul_nonneg (hg_nn y) (mul_nonneg (cdf_nonneg _ y) (sub_nonneg.mpr (cdf_le_one _ y)))
  have hlint := lintegral_muH1_eq hY hS hT hTY hYS hS_atom hZs hTs hδs hobs_law
    (g := fun y ↦ ENNReal.ofReal (g y)) (ENNReal.measurable_ofReal.comp hg_meas)
  have hstep1 : ∫ y in Set.Icc a t, (C y)⁻¹ ∂μ_H1 =
      ∫ y, α⁻¹ * (g y * (L y * (1 - G y))) ∂(P.map Y) := by
    rw [← integral_indicator measurableSet_Icc]
    change ∫ y, g y ∂μ_H1 = _
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hg_meas.aestronglyMeasurable,
      hlint, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, integral_const_mul,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hmul_nn) hmul_meas.aestronglyMeasurable]
    congr 2; exact lintegral_congr fun y ↦ (ENNReal.ofReal_mul (hg_nn y)).symm
  have hstep2 : (fun y ↦ α⁻¹ * (g y * (L y * (1 - G y)))) =
      (Set.Icc a t).indicator (fun y ↦ (1 - F y)⁻¹) := by
    ext y; dsimp only [g]
    by_cases hy : y ∈ Set.Icc a t
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hCy_pos : 0 < C y := hβ_pos.trans_le (hβ y ⟨hy.1, hy.2.trans ht.2⟩)
      have hprod_ne : α⁻¹ * L y * (1 - F y) * (1 - G y) ≠ 0 := by linarith [hC_eq y]
      have hα_ne : α ≠ 0 := hα_pos.ne'
      have h1G_ne : 1 - G y ≠ 0 := right_ne_zero_of_mul hprod_ne
      have h1F_ne : 1 - F y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
      have hL_ne : L y ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne))
      rw [hC_eq y]; field_simp [hα_ne, hL_ne, h1F_ne, h1G_ne]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, mul_zero]
  rw [hstep1, hstep2]
  have ⟨_, hFa, _, _⟩ := cdf_eq_zero_of_ha_low hY hS hYS hY_atom hS_atom ha_low
  have hFb_pos : 0 < 1 - F b := by
    have hCb_pos : 0 < C b := hβ_pos.trans_le (hβ b ⟨ht.1.trans ht.2, le_rfl⟩)
    by_contra hnot
    have h0 : 1 - F b = 0 := le_antisymm (not_lt.mp hnot) (sub_nonneg.mpr (cdf_le_one _ b))
    linarith [show C b = 0 by rw [hC_eq b, h0, mul_zero, zero_mul]]
  have hFt_lt1 : F t < 1 := by linarith [(cdf (P.map Y)).mono ht.2]
  have hFt_nn : 0 ≤ F t := cdf_nonneg _ t
  have hPY_null : NullSingletonClass (P.map Y) := ⟨hY_atom⟩
  have hF_meas : Measurable F := (cdf (P.map Y)).mono.measurable
  have hcdf_map : (P.map Y).map F = volume.restrict (Set.Icc (0 : ℝ) 1) :=
    Measure.cdf_map_eq_volume_restrict (P.map Y)
  have hne : ∀ c : ℝ, ∀ᵐ y ∂(P.map Y), F y ≠ c := fun c ↦ ae_iff.mpr <| by
    rw [show {y | ¬ F y ≠ c} = F ⁻¹' {c} by ext y; simp,
      ← Measure.map_apply hF_meas (measurableSet_singleton c), hcdf_map,
      Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hae_ind : (Set.Icc a t).indicator (fun y ↦ (1 - F y)⁻¹) =ᵐ[P.map Y]
      fun y ↦ (Set.Ioo 0 (F t)).indicator (fun u ↦ (1 - u)⁻¹) (F y) := by
    filter_upwards [hne 0, hne (F t)] with y hy0 hyFt
    by_cases hy : y ∈ Set.Icc a t
    · have hmem : F y ∈ Set.Ioo 0 (F t) :=
        ⟨lt_of_le_of_ne (hFa ▸ (cdf (P.map Y)).mono hy.1) hy0.symm,
          lt_of_le_of_ne ((cdf (P.map Y)).mono hy.2) hyFt⟩
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
    · have hnot : F y ∉ Set.Ioo 0 (F t) := fun ⟨h1, h2⟩ ↦ hy
        ⟨not_lt.mp fun hlt ↦ by linarith [(cdf (P.map Y)).mono hlt.le],
          not_lt.mp fun hlt ↦ by linarith [(cdf (P.map Y)).mono hlt.le]⟩
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot]
  have hu_meas : Measurable ((Set.Ioo 0 (F t)).indicator (fun u : ℝ ↦ (1 - u)⁻¹)) :=
    (measurable_const.sub measurable_id).inv.indicator measurableSet_Ioo
  rw [integral_congr_ae hae_ind, ← integral_map hF_meas.aemeasurable hu_meas.aestronglyMeasurable,
    hcdf_map, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Icc_self.trans
      (Set.Icc_subset_Icc le_rfl hFt_lt1.le)),
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hFt_nn]
  have hderiv : ∀ u ∈ Set.uIcc 0 (F t), HasDerivAt (fun x ↦ -Real.log (1 - x)) (1 - u)⁻¹ u :=
    fun u hu ↦ by
      rw [Set.uIcc_of_le hFt_nn] at hu
      have h1u : 1 - u ≠ 0 := by linarith [hu.2, hFt_lt1]
      have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
      convert ((Real.hasDerivAt_log h1u).comp u hd).neg using 1
      · ext; rfl
      · ring
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 - u)⁻¹) (Set.uIcc 0 (F t)) :=
    ContinuousOn.inv₀ (continuousOn_const.sub continuousOn_id) fun u hu ↦ by
      rw [Set.uIcc_of_le hFt_nn] at hu; linarith [hu.2, hFt_lt1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]; simp [F]

private lemma neg_log_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 := by
  have hlow : 0 ≤ -Real.log (1 - x) - x := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)]
  let φ : ℝ → ℝ := fun s ↦ s ^ 2 + s + Real.log (1 - s)
  have hderiv : ∀ s ∈ Set.Iio (1 : ℝ), HasDerivAt φ (2 * s + 1 - (1 - s)⁻¹) s := fun s hs ↦ by
    have h1s : 1 - s ≠ 0 := by linarith [Set.mem_Iio.mp hs]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + s) (2 * s + 1) s := by
      simpa using (hasDerivAt_pow 2 s).fun_add (hasDerivAt_id s)
    have hd0 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    simpa [φ, sub_eq_add_neg] using hd1.fun_add ((Real.hasDerivAt_log h1s).comp s hd0)
  have hcont : ContinuousOn φ (Set.Icc 0 (1 / 2)) := fun s hs ↦
    (hderiv s (lt_of_le_of_lt hs.2 (by norm_num))).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ φ (interior (Set.Icc 0 (1 / 2))) := fun s hs ↦
    (hderiv s (lt_of_le_of_lt (interior_subset hs).2
      (by norm_num))).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ s ∈ interior (Set.Icc (0 : ℝ) (1 / 2)), 0 ≤ deriv φ s := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset hs
    have h1s_pos : 0 < 1 - s := by linarith [hs_mem.2]
    rw [(hderiv s (lt_of_le_of_lt hs_mem.2 (by norm_num))).deriv,
      show 2 * s + 1 - (1 - s)⁻¹ = s * (1 - 2 * s) / (1 - s) by field_simp [h1s_pos.ne']; ring]
    exact div_nonneg (mul_nonneg hs_mem.1 (by linarith [hs_mem.2])) h1s_pos.le
  have h0x : φ 0 ≤ φ x := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont hdiff hnonneg
    ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp only [φ] at h0x; norm_num at h0x; exact ⟨hlow, by linarith⟩

private lemma exp_neg_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) (Set.Ici 0) s :=
    fun s _ ↦ by simpa using (hasDerivAt_neg s).exp.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Ici (0 : ℝ), ‖-Real.exp (-s)‖ ≤ (1 : ℝ) := fun s hs ↦ by
    rw [norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    linarith [Set.mem_Ici.mp hs]
  simpa [Real.norm_eq_abs, one_mul, abs_sub_comm] using
    (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hy hx

private lemma monotoneOn_decomp_inv_risk {α a b β : ℝ} (hα : 0 < α) (hβ_pos : 0 < β)
    (hab : a ≤ b) {L H : ℝ → ℝ} (hL_mono : Monotone L) (hH_mono : Monotone H)
    (hL_nn : ∀ y, 0 ≤ L y) (hH_le1 : ∀ y, H y ≤ 1)
    (hC_lb : ∀ y ∈ Set.Icc a b, β ≤ α⁻¹ * L y * (1 - H y)) :
    let u : ℝ → ℝ := fun y ↦ (1 - H y)⁻¹
    let v : ℝ → ℝ := fun y ↦ α / L y
    let M_u : ℝ := (1 - H b)⁻¹
    let M_v : ℝ := α / L a
    let f₂ : ℝ → ℝ := fun y ↦ M_u * (M_v - v y)
    let f₁ : ℝ → ℝ := fun y ↦ u y * v y + f₂ y
    0 < M_u ∧ 0 < M_v ∧ MonotoneOn f₁ (Set.Icc a b) ∧ MonotoneOn f₂ (Set.Icc a b) ∧
      (∀ y ∈ Set.Icc a b, 0 ≤ f₁ y ∧ f₁ y ≤ M_u * M_v) ∧
      (∀ y ∈ Set.Icc a b, 0 ≤ f₂ y ∧ f₂ y ≤ M_u * M_v) ∧
      (∀ y ∈ Set.Icc a b, (α⁻¹ * L y * (1 - H y))⁻¹ = f₁ y - f₂ y) := by
  intro u v M_u M_v f₂ f₁
  have hLa_pos : 0 < L a := by
    have h := hC_lb a ⟨le_rfl, hab⟩; by_contra hle
    have h0 : L a = 0 := le_antisymm (not_lt.mp hle) (hL_nn a)
    rw [h0, mul_zero, zero_mul] at h; linarith
  have hHb_pos : 0 < 1 - H b := by
    have h := hC_lb b ⟨hab, le_rfl⟩; by_contra hle
    have h0 : 1 - H b = 0 := le_antisymm (not_lt.mp hle) (sub_nonneg.mpr (hH_le1 b))
    rw [h0, mul_zero] at h; linarith
  have hMu_pos : 0 < M_u := inv_pos.mpr hHb_pos
  have hMv_pos : 0 < M_v := div_pos hα hLa_pos
  have hHy_pos : ∀ y ∈ Set.Icc a b, 0 < 1 - H y := fun y hy ↦
    lt_of_lt_of_le hHb_pos (sub_le_sub_left (hH_mono hy.2) 1)
  have hLy_pos : ∀ y ∈ Set.Icc a b, 0 < L y := fun y hy ↦ lt_of_lt_of_le hLa_pos (hL_mono hy.1)
  have hu_mono : MonotoneOn u (Set.Icc a b) := fun _ _ y hy hxy ↦
    inv_anti₀ (hHy_pos y hy) (sub_le_sub_left (hH_mono hxy) 1)
  have hv_anti : AntitoneOn v (Set.Icc a b) := fun x hx _ _ hxy ↦
    div_le_div_of_nonneg_left hα.le (hLy_pos x hx) (hL_mono hxy)
  have hu_le : ∀ y ∈ Set.Icc a b, u y ≤ M_u := fun y hy ↦ hu_mono hy ⟨hab, le_rfl⟩ hy.2
  have hv_le : ∀ y ∈ Set.Icc a b, v y ≤ M_v := fun y hy ↦ hv_anti ⟨le_rfl, hab⟩ hy hy.1
  have hv_nn : ∀ y ∈ Set.Icc a b, 0 ≤ v y := fun y hy ↦ (div_pos hα (hLy_pos y hy)).le
  have hf₂_mono : MonotoneOn f₂ (Set.Icc a b) := fun x hx y hy hxy ↦
    mul_le_mul_of_nonneg_left (sub_le_sub_left (hv_anti hx hy hxy) M_v) hMu_pos.le
  have hf₁_mono : MonotoneOn f₁ (Set.Icc a b) := fun x hx y hy hxy ↦ by
    have hdiff : f₁ y - f₁ x = (u y - u x) * v y + (M_u - u x) * (v x - v y) := by
      dsimp only [f₁, f₂]; ring
    linarith [mul_nonneg (sub_nonneg.mpr (hu_mono hx hy hxy)) (hv_nn y hy),
      mul_nonneg (sub_nonneg.mpr (hu_le x hx)) (sub_nonneg.mpr (hv_anti hx hy hxy))]
  have hf₂_bounds : ∀ y ∈ Set.Icc a b, 0 ≤ f₂ y ∧ f₂ y ≤ M_u * M_v := fun y hy ↦
    ⟨mul_nonneg hMu_pos.le (sub_nonneg.mpr (hv_le y hy)),
      mul_le_mul_of_nonneg_left (sub_le_self M_v (hv_nn y hy)) hMu_pos.le⟩
  have hf₁_bounds : ∀ y ∈ Set.Icc a b, 0 ≤ f₁ y ∧ f₁ y ≤ M_u * M_v := fun y hy ↦ by
    refine ⟨add_nonneg (mul_nonneg (inv_nonneg.mpr (hHy_pos y hy).le) (hv_nn y hy))
      (hf₂_bounds y hy).1, ?_⟩
    have hid : f₁ y = M_u * M_v - (M_u - u y) * v y := by dsimp only [f₁, f₂]; ring
    linarith [mul_nonneg (sub_nonneg.mpr (hu_le y hy)) (hv_nn y hy)]
  have heq_inv : ∀ y ∈ Set.Icc a b, (α⁻¹ * L y * (1 - H y))⁻¹ = f₁ y - f₂ y := fun y hy ↦ by
    rw [show f₁ y - f₂ y = u y * v y by dsimp only [f₁]; ring]; dsimp only [u, v]
    field_simp [(hLy_pos y hy).ne', (hHy_pos y hy).ne', hα.ne']
  exact ⟨hMu_pos, hMv_pos, hf₁_mono, hf₂_mono, hf₁_bounds, hf₂_bounds, heq_inv⟩

private lemma abs_empSum_sub_setIntegral_le {Ω_obs : Type*} [MeasurableSpace Ω_obs]
    {P_obs : Measure Ω_obs} [IsProbabilityMeasure P_obs]
    {Zs δs : ℕ → Ω_obs → ℝ} (hZs : ∀ i, Measurable (Zs i))
    {a b t M Δ : ℝ} (hM : 0 ≤ M) (ht : t ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_mono : MonotoneOn f (Set.Icc a b))
    (hf_bounds : ∀ y ∈ Set.Icc a b, 0 ≤ f y ∧ f y ≤ M)
    {ω : Ω_obs} {n : ℕ}
    (hord : ∀ J : Set ℝ, [J.OrdConnected] →
      |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          @ite ℝ (Zs k ω ∈ J ∧ δs k ω = 1) (Classical.propDecidable _) 1 0) -
        P_obs.real {ω' | δs 0 ω' = 1 ∧ Zs 0 ω' ∈ J}| ≤ Δ) :
    |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        @ite ℝ (Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1) (Classical.propDecidable _) (f (Zs k ω)) 0) -
      ∫ y in Set.Icc a t, f y ∂((P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0))| ≤ M * Δ := by
  let μ_H1 : Measure ℝ := (P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0)
  have hμH1_fin : IsFiniteMeasure μ_H1 := ⟨by
    rw [Measure.map_apply (hZs 0) MeasurableSet.univ, Set.preimage_univ]
    exact (Measure.restrict_le_self _).trans_lt (measure_lt_top P_obs Set.univ)⟩
  let J : ℝ → Set ℝ := fun s ↦ {y ∈ Set.Icc a t | s < f y}
  have hJ_ord : ∀ s : ℝ, (J s).OrdConnected := fun s ↦ ⟨fun y₁ hy₁ y₃ hy₃ y₂ hy₂ ↦
    ⟨⟨hy₁.1.1.trans hy₂.1, hy₂.2.trans hy₃.1.2⟩,
      hy₁.2.trans_le (hf_mono ⟨hy₁.1.1, hy₁.1.2.trans ht.2⟩ ⟨hy₁.1.1.trans hy₂.1,
        (hy₂.2.trans hy₃.1.2).trans ht.2⟩ hy₂.1)⟩⟩
  have hJ_meas : ∀ s : ℝ, MeasurableSet (J s) := fun s ↦
    measurableSet_Icc.inter (measurableSet_lt measurable_const hf_meas)
  let empTerm : ℕ → ℝ → ℝ := fun k s ↦
    @ite ℝ (Zs k ω ∈ J s ∧ δs k ω = 1) (Classical.propDecidable _) 1 0
  have hempTerm_pos : ∀ k : ℕ, Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1 →
      empTerm k = (Set.Iio (f (Zs k ω))).indicator (fun _ ↦ (1 : ℝ)) := fun k hk ↦ by
    ext s; dsimp only [empTerm, J]
    by_cases hs : s < f (Zs k ω)
    · rw [Set.indicator_of_mem hs]; split_ifs with h <;> [rfl; exact absurd ⟨⟨hk.1, hs⟩, hk.2⟩ h]
    · rw [Set.indicator_of_notMem hs]; split_ifs with h <;> [exact absurd h.1.2 hs; rfl]
  have hempTerm_neg : ∀ k : ℕ, ¬(Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1) →
      empTerm k = 0 := fun k hk ↦ by
    ext s; dsimp only [empTerm, J]; split_ifs with h <;> [exact absurd ⟨h.1.1, h.2⟩ hk; rfl]
  have hvol_fin : IsFiniteMeasure (volume.restrict (Set.Ioo 0 M)) := ⟨by simp⟩
  have hempTerm_int : ∀ k ∈ Finset.range n, IntegrableOn (empTerm k) (Set.Ioo 0 M) volume := by
    intro k _
    have hmeas : Measurable (empTerm k) := by
      by_cases hk : Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1
      · rw [hempTerm_pos k hk]; exact measurable_const.indicator measurableSet_Iio
      · rw [hempTerm_neg k hk]; exact measurable_zero
    exact Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
      dsimp only [empTerm]; split_ifs <;> norm_num)
  have hemp_layer : ∀ k ∈ Finset.range n,
      @ite ℝ (Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1) (Classical.propDecidable _) (f (Zs k ω)) 0 =
        ∫ s in Set.Ioo 0 M, empTerm k s := fun k _ ↦ by
    by_cases hk : Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1
    · obtain ⟨hf0, hfM⟩ := hf_bounds (Zs k ω) ⟨hk.1.1, hk.1.2.trans ht.2⟩
      have hinter : Set.Ioo 0 M ∩ Set.Iio (f (Zs k ω)) = Set.Ioo 0 (f (Zs k ω)) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_le hfM⟩, h2⟩⟩
      rw [hempTerm_pos k hk]; split_ifs
      rw [setIntegral_indicator measurableSet_Iio, hinter, setIntegral_one_eq_measureReal,
        measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hf0]
    · rw [hempTerm_neg k hk]; split_ifs; simp
  let empFun : ℝ → ℝ := fun s ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, empTerm k s
  have hempFun_int : IntegrableOn empFun (Set.Ioo 0 M) volume :=
    (integrable_finsetSum _ hempTerm_int).const_mul (n : ℝ)⁻¹
  have hemp_eq : ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
        @ite ℝ (Zs k ω ∈ Set.Icc a t ∧ δs k ω = 1) (Classical.propDecidable _) (f (Zs k ω)) 0) =
      ∫ s in Set.Ioo 0 M, empFun s := by
    rw [Finset.sum_congr rfl hemp_layer, ← integral_finsetSum _ hempTerm_int, ← integral_const_mul]
  let g_t : ℝ → ℝ := (Set.Icc a t).indicator f
  have hg_t_meas : Measurable g_t := hf_meas.indicator measurableSet_Icc
  have hg_t_nn : ∀ y, 0 ≤ g_t y := fun y ↦ by
    dsimp only [g_t]; by_cases hy : y ∈ Set.Icc a t
    · rw [Set.indicator_of_mem hy]; exact (hf_bounds y ⟨hy.1, hy.2.trans ht.2⟩).1
    · rw [Set.indicator_of_notMem hy]
  have hg_t_le : ∀ y, g_t y ≤ M := fun y ↦ by
    dsimp only [g_t]; by_cases hy : y ∈ Set.Icc a t
    · rw [Set.indicator_of_mem hy]; exact (hf_bounds y ⟨hy.1, hy.2.trans ht.2⟩).2
    · rw [Set.indicator_of_notMem hy]; exact hM
  have hg_t_int : Integrable g_t μ_H1 := Integrable.of_bound hg_t_meas.aestronglyMeasurable M
    (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hg_t_nn y)]; exact hg_t_le y)
  let popFun : ℝ → ℝ := fun s ↦ P_obs.real {ω' | δs 0 ω' = 1 ∧ Zs 0 ω' ∈ J s}
  have hpop_eq_mu : ∀ s : ℝ, popFun s = μ_H1.real (J s) := fun s ↦ by
    dsimp only [popFun, μ_H1]
    rw [map_measureReal_apply (hZs 0) (hJ_meas s), measureReal_def, measureReal_def,
      Measure.restrict_apply ((hZs 0) (hJ_meas s))]
    congr 2; ext ω'; simp [and_comm]
  have hpopFun_anti : Antitone popFun := fun s₁ s₂ hs ↦ by
    rw [hpop_eq_mu s₁, hpop_eq_mu s₂]
    exact measureReal_mono fun y hy ↦ ⟨hy.1, hs.trans_lt hy.2⟩
  have hpopFun_int : IntegrableOn popFun (Set.Ioo 0 M) volume :=
    Integrable.of_bound hpopFun_anti.measurable.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hpop_layer : ∫ y in Set.Icc a t, f y ∂μ_H1 = ∫ s in Set.Ioo 0 M, popFun s := by
    rw [← integral_indicator measurableSet_Icc]
    change ∫ y, g_t y ∂μ_H1 = _
    rw [hg_t_int.integral_eq_integral_meas_lt (ae_of_all _ hg_t_nn)]
    have hIoi_eq : ∫ s in Set.Ioi 0, μ_H1.real {y | s < g_t y} =
        ∫ s in Set.Ioo 0 M, μ_H1.real {y | s < g_t y} := by
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero nullMeasurableSet_Ioi
        Set.Ioo_subset_Ioi_self]
      refine ae_of_all _ fun s hs ↦ ?_
      have hMs : M ≤ s := by
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioo, not_and, not_lt] at hs; exact hs.2 hs.1
      have hempty : {y | s < g_t y} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (hg_t_le y).trans hMs
      simp [hempty]
    rw [hIoi_eq]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [hpop_eq_mu s]; congr 2; ext y
    by_cases hy : y ∈ Set.Icc a t
    · simp [g_t, hy]
    · simp [g_t, hy, not_lt.mpr (Set.mem_Ioo.mp hs).1.le]
  rw [hemp_eq, hpop_layer, ← integral_sub hempFun_int hpopFun_int]
  calc |∫ s in Set.Ioo 0 M, (empFun s - popFun s)|
      ≤ ∫ s in Set.Ioo 0 M, |empFun s - popFun s| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (empFun - popFun)
    _ ≤ ∫ _s in Set.Ioo 0 M, Δ := setIntegral_mono_on (hempFun_int.sub hpopFun_int).abs
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo
        fun s _ ↦ by have := hJ_ord s; exact hord (J s)
    _ = M * Δ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hM]

/-- **Uniform law of the iterated logarithm for the LTRC product-limit estimator**
(Gijbels & Wang 1993, Corollary 1): under independent truncation $T$ and lifetime/censoring
$(Y, S)$ with $Y \perp S$, atomless $Y$ and $S$, positive truncation probability
$0 < P(T \le \min(Y, S))$, lower endpoint $H(y) = 0$ for $y < a$, and positive at-risk lower
bound $\beta \le C(y)$ on $[a, b]$, almost surely there exist $K > 0$ and $N \in \mathbb{N}$ such
that for all $n \ge N$,
$\sup_{t \in [a, b]} |\hat{F}_n(t) - F(t)| \le K \sqrt{\frac{\log\log n}{n}}$. -/
theorem ae_eventually_sup_ltrcProductLimitCdf_sub_le {Ω Ω_obs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_obs]
    {P : Measure Ω} {P_obs : Measure Ω_obs}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P_obs]
    {Y S T : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S) (hT : Measurable T)
    (hα_pos : 0 < P.real {ω | T ω ≤ min (Y ω) (S ω)})
    (hTY : IndepFun T (fun ω ↦ (Y ω, S ω)) P) (hYS : IndepFun Y S P)
    (hY_atom : ∀ y, (P.map Y) {y} = 0) (hS_atom : ∀ y, (P.map S) {y} = 0)
    {Zs Ts δs : ℕ → Ω_obs → ℝ} (hZs : ∀ i, Measurable (Zs i))
    (hTs : ∀ i, Measurable (Ts i)) (hδs : ∀ i, Measurable (δs i))
    (hobs_ind : iIndepFun (fun i ω ↦ (Zs i ω, Ts i ω, δs i ω)) P_obs)
    (hobs_law : ∀ i, P_obs.map (fun ω ↦ (Zs i ω, Ts i ω, δs i ω)) =
      (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).map
        (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0)))
    {a b β : ℝ} (hab : a ≤ b)
    (ha_low : ∀ y < a, cdf (P.map fun ω ↦ min (Y ω) (S ω)) y = 0)
    (hβ_pos : 0 < β)
    (hβ : ∀ y ∈ Set.Icc a b, β ≤
      (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)}) :
    ∀ᵐ ω ∂P_obs, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
      |ltrcProductLimitCdf (fun k ↦ Zs k ω) (fun k ↦ Ts k ω) (fun k ↦ δs k ω) n t -
        cdf (P.map Y) t| ≤ K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
  let A : Set Ω := {ω | T ω ≤ min (Y ω) (S ω)}
  let α : ℝ := P.real A
  let F : ℝ → ℝ := cdf (P.map Y)
  let G : ℝ → ℝ := cdf (P.map S)
  let L : ℝ → ℝ := cdf (P.map T)
  let H : ℝ → ℝ := cdf (P.map fun ω ↦ min (Y ω) (S ω))
  let C : ℝ → ℝ := fun y ↦ (P[|A]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)}
  let μ_H1 : Measure ℝ := (P_obs.restrict {ω | δs 0 ω = 1}).map (Zs 0)
  have hA_meas : MeasurableSet A := measurableSet_le hT (hY.min hS)
  have hPA_ne : P A ≠ 0 := fun h0 ↦ by
    have : α = 0 := by simp [α, measureReal_def, h0]
    linarith
  have hcond_prob : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hPA_ne
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hPS : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hPT : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hPZ : IsProbabilityMeasure (P.map fun ω ↦ min (Y ω) (S ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.min hS).aemeasurable).mpr inferInstance
  have hC_eq : ∀ y, C y = α⁻¹ * L y * (1 - F y) * (1 - G y) :=
    ltrc_risk_eq hY hS hT hTY hYS hY_atom hS_atom
  have hCH_eq : ∀ y, C y = α⁻¹ * L y * (1 - H y) := fun y ↦ by
    rw [hC_eq y, one_sub_cdf_min_eq_mul hY hS hYS y]; ring
  obtain ⟨hMu_pos, hMv_pos, hf₁_mono, hf₂_mono, hf₁_bounds, hf₂_bounds, hinv_decomp⟩ :=
    monotoneOn_decomp_inv_risk hα_pos hβ_pos hab (cdf (P.map T)).mono
      (cdf (P.map fun ω ↦ min (Y ω) (S ω))).mono (cdf_nonneg _) (cdf_le_one _)
      (fun y hy ↦ (hβ y hy).trans_eq (hCH_eq y))
  let M : ℝ := (1 - H b)⁻¹ * (α / L a)
  let f₂ : ℝ → ℝ := fun y ↦ (1 - H b)⁻¹ * (α / L a - α / L y)
  let f₁ : ℝ → ℝ := fun y ↦ (1 - H y)⁻¹ * (α / L y) + f₂ y
  have hf₂_meas : Measurable f₂ := measurable_const.mul
    (measurable_const.sub (measurable_const.div (cdf (P.map T)).mono.measurable))
  have hf₁_meas : Measurable f₁ :=
    (((measurable_const.sub (cdf (P.map fun ω ↦ min (Y ω) (S ω))).mono.measurable).inv.mul
      (measurable_const.div (cdf (P.map T)).mono.measurable)).add hf₂_meas)
  have hobs_ident : ∀ i, IdentDistrib (fun ω ↦ (Zs i ω, Ts i ω, δs i ω))
      (fun ω ↦ (Zs 0 ω, Ts 0 ω, δs 0 ω)) P_obs P_obs := fun i ↦
    ⟨((hZs i).prodMk ((hTs i).prodMk (hδs i))).aemeasurable,
      ((hZs 0).prodMk ((hTs 0).prodMk (hδs 0))).aemeasurable, by rw [hobs_law i, hobs_law 0]⟩
  have hTZ_ind : iIndepFun (fun i ω ↦ (Ts i ω, Zs i ω)) P_obs :=
    hobs_ind.comp (fun _ p ↦ (p.2.1, p.1))
      (fun _ ↦ (measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hTZ_ident : ∀ i, IdentDistrib (fun ω ↦ (Ts i ω, Zs i ω))
      (fun ω ↦ (Ts 0 ω, Zs 0 ω)) P_obs P_obs := fun i ↦
    (hobs_ident i).comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)
  have hZδ_ind : iIndepFun (fun i ω ↦ (Zs i ω, δs i ω)) P_obs :=
    hobs_ind.comp (fun _ p ↦ (p.1, p.2.2))
      (fun _ ↦ measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hZδ_ident : ∀ i, IdentDistrib (fun ω ↦ (Zs i ω, δs i ω))
      (fun ω ↦ (Zs 0 ω, δs 0 ω)) P_obs P_obs := fun i ↦
    (hobs_ident i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have ha_low_cond : ∀ᵐ ω ∂(P[|A]), a < min (Y ω) (S ω) :=
    cond_absolutelyContinuous (cdf_eq_zero_of_ha_low hY hS hYS hY_atom hS_atom ha_low).2.2.2
  have hae_obs_good : ∀ k : ℕ, ∀ᵐ ω ∂P_obs,
      Ts k ω ≤ Zs k ω ∧ (δs k ω = 0 ∨ δs k ω = 1) ∧ a < Zs k ω := fun k ↦ by
    let S₀ : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ≤ p.1 ∧ (p.2.2 = 0 ∨ p.2.2 = 1) ∧ a < p.1}
    have hS₀_meas : MeasurableSet S₀ :=
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
        ((((measurableSet_singleton 0).union (measurableSet_singleton 1)).preimage
          (measurable_snd.comp measurable_snd)).inter
          (measurableSet_lt measurable_const measurable_fst))
    have hΦ_pop : Measurable (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0)) :=
      (hY.min hS).prodMk (hT.prodMk (Measurable.ite (measurableSet_le hY hS)
        measurable_const measurable_const))
    refine (ae_map_iff ((hZs k).prodMk ((hTs k).prodMk (hδs k))).aemeasurable hS₀_meas).mp ?_
    rw [hobs_law k]
    refine (ae_map_iff hΦ_pop.aemeasurable hS₀_meas).mpr ?_
    filter_upwards [ae_cond_mem hA_meas, ha_low_cond] with ω hTZω haω
    exact ⟨hTZω, by split_ifs <;> simp, haω⟩
  have hrisk_lil := ae_eventually_sup_riskProcess_sub_le hTs hZs hTZ_ind hTZ_ident
    ((hae_obs_good 0).mono fun _ h ↦ h.1)
  have hmark_lil := ae_eventually_sup_ordConnected_markedSubdist_sub_le hZs hδs hZδ_ind hZδ_ident
  have hlim_r : Tendsto (fun n : ℕ ↦
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ)))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_log_log_div_rpow_atTop (1 : ℝ) zero_lt_one
    have hdiv : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h0.const_mul (1 / 2 : ℝ)
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  have hev_r : ∀ᶠ n : ℕ in atTop,
      3 * Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ))) < β / 2 :=
    (hlim_r.const_mul 3).eventually (gt_mem_nhds (by linarith))
  have hev_n : ∀ᶠ n : ℕ in atTop, (2 : ℝ) / (n : ℝ) < β / 2 := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (2 : ℝ)
    exact h2.eventually (gt_mem_nhds (by linarith))
  let K : ℝ := 10 / β ^ 2 + 6 * M
  have hK_pos : 0 < K := by have hM_pos : 0 < M := mul_pos hMu_pos hMv_pos; positivity
  filter_upwards [ae_all_iff.mpr hae_obs_good, hrisk_lil, hmark_lil] with ω hω_good hω_risk hω_mark
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hω_risk 1 zero_lt_one).and
    ((hω_mark 1 zero_lt_one).and (hev_r.and (hev_n.and (eventually_ge_atTop 16)))))
  refine ⟨K, hK_pos, N, fun n hn t ht ↦ ?_⟩
  obtain ⟨hrisk_n, hmark_n, hr_lt, hn_lt, hn16⟩ := hN n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_gt1 : 1 < Real.log (Real.log (n : ℝ)) := one_lt_log_log_of_sixteen_le hn16
  have hinv_le_sqrt : (n : ℝ)⁻¹ ≤ Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    have hsq : ((n : ℝ)⁻¹) ^ 2 ≤ Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
      rw [sq, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n))).trans hlog_gt1.le)
        (by positivity)
    exact (Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ)⁻¹)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  let r : ℝ := Real.sqrt (Real.log (Real.log (n : ℝ)) / (2 * (n : ℝ)))
  have hr_le_sqrt : r ≤ Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hn_pos (by linarith))
  have hr_pop : ∀ y : ℝ, P_obs.real {ω' | Ts 0 ω' ≤ y ∧ y ≤ Zs 0 ω'} = C y := fun y ↦ by
    let E : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ≤ y ∧ y ≤ p.1}
    have hE_meas : MeasurableSet E :=
      (measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
        (measurableSet_le measurable_const measurable_fst)
    have hΦ_pop : Measurable (fun ω' ↦ (min (Y ω') (S ω'), T ω',
        if Y ω' ≤ S ω' then (1 : ℝ) else 0)) := (hY.min hS).prodMk
      (hT.prodMk (Measurable.ite (measurableSet_le hY hS) measurable_const measurable_const))
    change P_obs.real ((fun ω' ↦ (Zs 0 ω', Ts 0 ω', δs 0 ω')) ⁻¹' E) =
      (P[|A]).real ((fun ω' ↦ (min (Y ω') (S ω'), T ω', if Y ω' ≤ S ω' then (1 : ℝ) else 0)) ⁻¹' E)
    rw [← map_measureReal_apply ((hZs 0).prodMk ((hTs 0).prodMk (hδs 0))) hE_meas,
      hobs_law 0, map_measureReal_apply hΦ_pop hE_meas]
  let Zω := fun k ↦ Zs k ω
  let Tω := fun k ↦ Ts k ω
  let δω := fun k ↦ δs k ω
  let S_t : Finset ℕ := (Finset.range n).filter (fun k ↦ Zω k ≤ t ∧ δω k = 1)
  have hS_t_ab : ∀ k ∈ S_t, Zω k ∈ Set.Icc a b := fun k hk ↦ by
    rw [Finset.mem_filter] at hk; exact ⟨(hω_good k).2.2.le, hk.2.1.trans ht.2⟩
  have hCn_diff : ∀ y : ℝ, |ltrcEmpRisk Zω Tω n y - C y| ≤ 3 * r := fun y ↦ by
    have h := hrisk_n y; rw [hr_pop y] at h
    simpa [ltrcEmpRisk_apply, Zω, Tω, r, show (2 : ℝ) + 1 = 3 by norm_num] using h
  have hCn_lb : ∀ y ∈ Set.Icc a b, β / 2 ≤ ltrcEmpRisk Zω Tω n y := fun y hy ↦ by
    linarith [(abs_le.mp (hCn_diff y)).1, hβ y hy, hr_lt]
  have hx_bounds : ∀ k ∈ S_t, 0 ≤ (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k) ∧
      (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k) ≤ 2 / ((n : ℝ) * β) ∧
      2 / ((n : ℝ) * β) < 1 / 2 := fun k hk ↦ by
    have hCnk := hCn_lb (Zω k) (hS_t_ab k hk)
    refine ⟨div_nonneg (by positivity) (by linarith),
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hCnk).trans_eq
        (by field_simp [hn_pos.ne', hβ_pos.ne']), ?_⟩
    have hn_lt' : 2 / (n : ℝ) < β / 2 := hn_lt
    rw [div_lt_iff₀ hn_pos] at hn_lt'; rw [div_lt_iff₀ (mul_pos hn_pos hβ_pos)]; linarith
  have hsurv_eq : ltrcProductLimitSurv Zω Tω δω n t =
      ∏ k ∈ S_t, (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k)) :=
    ltrcProductLimitSurv_eq_prod_uncensored fun k _ ↦ (hω_good k).2.1
  have hsurv_pos : 0 < ltrcProductLimitSurv Zω Tω δω n t := by
    rw [hsurv_eq]; exact Finset.prod_pos fun k hk ↦ by linarith [hx_bounds k hk]
  have hsurv_le1 : ltrcProductLimitSurv Zω Tω δω n t ≤ 1 := by
    rw [hsurv_eq]
    exact Finset.prod_le_one₀ (fun k hk ↦ by linarith [hx_bounds k hk])
      (fun k hk ↦ by linarith [hx_bounds k hk])
  let Λ_n : ℝ := -Real.log (ltrcProductLimitSurv Zω Tω δω n t)
  have hΛn_nn : 0 ≤ Λ_n := neg_nonneg.mpr (Real.log_nonpos hsurv_pos.le hsurv_le1)
  have h1F_pos : 0 < 1 - F t := by
    have hCb : β ≤ C b := hβ b ⟨hab, le_rfl⟩
    have hFb_pos : 0 < 1 - F b := by
      by_contra hnot
      have h0 : 1 - F b = 0 := le_antisymm (not_lt.mp hnot) (sub_nonneg.mpr (cdf_le_one _ b))
      linarith [show C b = 0 by rw [hC_eq b, h0, mul_zero, zero_mul]]
    exact lt_of_lt_of_le hFb_pos (sub_le_sub_left ((cdf (P.map Y)).mono ht.2) 1)
  let Λ : ℝ := -Real.log (1 - F t)
  have hΛ_nn : 0 ≤ Λ := neg_nonneg.mpr (Real.log_nonpos h1F_pos.le (sub_le_self 1 (cdf_nonneg _ t)))
  have hcdf_sub_eq :
      |ltrcProductLimitCdf Zω Tω δω n t - F t| = |Real.exp (-Λ) - Real.exp (-Λ_n)| := by
    have hsurv_exp : ltrcProductLimitSurv Zω Tω δω n t = Real.exp (-Λ_n) := by
      dsimp only [Λ_n]; rw [neg_neg, Real.exp_log hsurv_pos]
    have h1F_exp : 1 - F t = Real.exp (-Λ) := by
      dsimp only [Λ]; rw [neg_neg, Real.exp_log h1F_pos]
    rw [ltrcProductLimitCdf_apply, hsurv_exp]; congr 1; linarith [h1F_exp]
  have hSt_card : (S_t.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le (Finset.range n) _).trans (by simp)
  let sumCn : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ S_t, (ltrcEmpRisk Zω Tω n (Zω k))⁻¹
  have hbreslow : |Λ_n - sumCn| ≤ 4 / ((n : ℝ) * β ^ 2) := by
    have hlog_eq : Λ_n = ∑ k ∈ S_t, -Real.log (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k)) := by
      dsimp only [Λ_n]
      rw [hsurv_eq, Real.log_prod fun k hk ↦ by linarith [hx_bounds k hk], Finset.sum_neg_distrib]
    have hsumCn_eq : sumCn = ∑ k ∈ S_t, (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k) := by
      dsimp only [sumCn]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (div_eq_mul_inv _ _).symm
    have hterm_b : ∀ k ∈ S_t,
        0 ≤ -Real.log (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k)) -
            (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k) ∧
          -Real.log (1 - (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k)) -
            (n : ℝ)⁻¹ / ltrcEmpRisk Zω Tω n (Zω k) ≤ (2 / ((n : ℝ) * β)) ^ 2 := fun k hk ↦ by
      obtain ⟨hnn, hle, hlt⟩ := hx_bounds k hk
      obtain ⟨h1, h2⟩ := neg_log_one_sub_bounds hnn (hle.trans hlt.le)
      exact ⟨h1, h2.trans (pow_le_pow_left₀ hnn hle 2)⟩
    rw [hlog_eq, hsumCn_eq, ← Finset.sum_sub_distrib,
      abs_of_nonneg (Finset.sum_nonneg fun k hk ↦ (hterm_b k hk).1)]
    calc ∑ k ∈ S_t, _ ≤ ∑ _k ∈ S_t, (2 / ((n : ℝ) * β)) ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ (hterm_b k hk).2
      _ = (S_t.card : ℝ) * (2 / ((n : ℝ) * β)) ^ 2 := by simp
      _ ≤ (n : ℝ) * (2 / ((n : ℝ) * β)) ^ 2 := mul_le_mul_of_nonneg_right hSt_card (sq_nonneg _)
      _ = 4 / ((n : ℝ) * β ^ 2) := by field_simp [hn_pos.ne', hβ_pos.ne']; ring
  let sumC : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ S_t, (C (Zω k))⁻¹
  have hreplace : |sumCn - sumC| ≤ (6 / β ^ 2) * r := by
    dsimp only [sumCn, sumC]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← Finset.sum_sub_distrib]
    have hterm_c : ∀ k ∈ S_t, |(ltrcEmpRisk Zω Tω n (Zω k))⁻¹ - (C (Zω k))⁻¹| ≤
        (2 / β ^ 2) * (3 * r) := fun k hk ↦ by
      have hk_ab := hS_t_ab k hk
      have hCk := hβ (Zω k) hk_ab
      have hCnk := hCn_lb (Zω k) hk_ab
      have hCk_pos : 0 < C (Zω k) := hβ_pos.trans_le hCk
      have hCnk_pos : 0 < ltrcEmpRisk Zω Tω n (Zω k) := by linarith
      have hid : (ltrcEmpRisk Zω Tω n (Zω k))⁻¹ - (C (Zω k))⁻¹ =
          (C (Zω k) - ltrcEmpRisk Zω Tω n (Zω k)) / (ltrcEmpRisk Zω Tω n (Zω k) * C (Zω k)) := by
        field_simp [hCk_pos.ne', hCnk_pos.ne']
      rw [hid, abs_div, abs_of_pos (mul_pos hCnk_pos hCk_pos), abs_sub_comm]
      exact (div_le_div₀ (by positivity) (hCn_diff (Zω k)) (by positivity)
        (mul_le_mul hCnk hCk hβ_pos.le (by positivity))).trans_eq (by field_simp [hβ_pos.ne'])
    calc (n : ℝ)⁻¹ * |∑ k ∈ S_t, _| ≤ (n : ℝ)⁻¹ * ∑ k ∈ S_t, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ S_t, ((2 / β ^ 2) * (3 * r)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_c) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((2 / β ^ 2) * (3 * r))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSt_card (by positivity))
            (by positivity)
      _ = (6 / β ^ 2) * r := by field_simp [hn_pos.ne']; ring
  have hsumC_eq : sumC = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      @ite ℝ (Zω k ∈ Set.Icc a t ∧ δω k = 1) (Classical.propDecidable _) (C (Zω k))⁻¹ 0 := by
    dsimp only [sumC, S_t]; congr 1; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : Zω k ≤ t ∧ δω k = 1
    · have h2 : Zω k ∈ Set.Icc a t ∧ δω k = 1 := ⟨⟨(hω_good k).2.2.le, h1.1⟩, h1.2⟩
      split_ifs; rfl
    · have h2 : ¬(Zω k ∈ Set.Icc a t ∧ δω k = 1) := fun h ↦ h1 ⟨h.1.2, h.2⟩
      split_ifs; rfl
  have hsumC_decomp : sumC =
      ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          @ite ℝ (Zω k ∈ Set.Icc a t ∧ δω k = 1) (Classical.propDecidable _) (f₁ (Zω k)) 0) -
        ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          @ite ℝ (Zω k ∈ Set.Icc a t ∧ δω k = 1) (Classical.propDecidable _) (f₂ (Zω k)) 0) := by
    rw [hsumC_eq, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : Zω k ∈ Set.Icc a t ∧ δω k = 1
    · split_ifs; rw [hCH_eq (Zω k)]; exact hinv_decomp (Zω k) ⟨hk.1.1, hk.1.2.trans ht.2⟩
    · split_ifs; ring
  have hμH1_fin : IsFiniteMeasure μ_H1 := ⟨by
    rw [Measure.map_apply (hZs 0) MeasurableSet.univ, Set.preimage_univ]
    exact (Measure.restrict_le_self _).trans_lt (measure_lt_top P_obs Set.univ)⟩
  have hΛ_decomp : Λ = (∫ y in Set.Icc a t, f₁ y ∂μ_H1) - (∫ y in Set.Icc a t, f₂ y ∂μ_H1) := by
    have hf_int : ∀ {f : ℝ → ℝ}, Measurable f → (∀ y ∈ Set.Icc a b, 0 ≤ f y ∧ f y ≤ M) →
        IntegrableOn f (Set.Icc a t) μ_H1 := fun {f} hfm hfb ↦
      Integrable.of_bound (hfm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) M
        ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun y hy ↦ by
          have hy_ab : y ∈ Set.Icc a b := ⟨hy.1, hy.2.trans ht.2⟩
          rw [Real.norm_of_nonneg (hfb y hy_ab).1]; exact (hfb y hy_ab).2))
    dsimp only [Λ]
    rw [← setIntegral_muH1_inv_risk_eq hY hS hT hα_pos hTY hYS hY_atom hS_atom
        hZs hTs hδs hobs_law ha_low hβ_pos hβ ht,
      ← integral_sub (hf_int hf₁_meas hf₁_bounds) (hf_int hf₂_meas hf₂_bounds)]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
    change (C y)⁻¹ = f₁ y - f₂ y; rw [hCH_eq y]; exact hinv_decomp y ⟨hy.1, hy.2.trans ht.2⟩
  have hmark_n' : ∀ J : Set ℝ, [J.OrdConnected] →
      |((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          @ite ℝ (Zω k ∈ J ∧ δω k = 1) (Classical.propDecidable _) 1 0) -
        P_obs.real {ω' | δs 0 ω' = 1 ∧ Zs 0 ω' ∈ J}| ≤ 3 * r := fun J _ ↦ by
    simpa [Zω, δω, r, show (2 : ℝ) + 1 = 3 by norm_num] using hmark_n J
  have hM_nn : 0 ≤ M := (mul_pos hMu_pos hMv_pos).le
  have hbound1 := abs_empSum_sub_setIntegral_le hZs hM_nn ht hf₁_meas hf₁_mono hf₁_bounds hmark_n'
  have hbound2 := abs_empSum_sub_setIntegral_le hZs hM_nn ht hf₂_meas hf₂_mono hf₂_bounds hmark_n'
  have hsumC_Λ : |sumC - Λ| ≤ 6 * M * r := by
    rw [hsumC_decomp, hΛ_decomp, show ∀ a₁ a₂ b₁ b₂ : ℝ,
      (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) from fun _ _ _ _ ↦ by ring]
    exact (abs_sub _ _).trans (by linarith [hbound1, hbound2])
  have hbreslow' : 4 / ((n : ℝ) * β ^ 2) ≤ (4 / β ^ 2) *
      Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    rw [show 4 / ((n : ℝ) * β ^ 2) = (4 / β ^ 2) * (n : ℝ)⁻¹ by field_simp]
    exact mul_le_mul_of_nonneg_left hinv_le_sqrt (by positivity)
  have htri : |Λ_n - Λ| ≤ |Λ_n - sumCn| + |sumCn - sumC| + |sumC - Λ| := by
    have h1 := abs_add_le (Λ_n - sumCn) (sumCn - sumC)
    have h2 := abs_add_le (Λ_n - sumCn + (sumCn - sumC)) (sumC - Λ)
    rw [show (Λ_n - sumCn + (sumCn - sumC)) + (sumC - Λ) = Λ_n - Λ by ring] at h2; linarith
  have hfinal : |Λ_n - Λ| ≤ K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
    have hr1 := mul_le_mul_of_nonneg_left hr_le_sqrt (show 0 ≤ 6 / β ^ 2 by positivity)
    have hr2 := mul_le_mul_of_nonneg_left hr_le_sqrt (show 0 ≤ 6 * M by positivity)
    calc |Λ_n - Λ| ≤ 4 / ((n : ℝ) * β ^ 2) + (6 / β ^ 2) * r + 6 * M * r := by linarith
      _ ≤ (4 / β ^ 2 + 6 / β ^ 2 + 6 * M) * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by
          linarith
      _ = K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ)) := by dsimp only [K]; ring
  exact hcdf_sub_eq.trans_le ((exp_neg_lipschitz hΛ_nn hΛn_nn).trans ((abs_sub_comm _ _).trans_le
    hfinal))

end ProductLimitLil

/-! ### 4. Joint Non-Vacuity Witness and Sharpness Without Risk Lower Bound -/

section WitnessesAndSharpness

private lemma measure_pi_three_indep {μ : Fin 3 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {f₁ f₂ : ℝ → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    IndepFun (fun u : Fin 3 → ℝ ↦ u 0) (fun u ↦ (f₁ (u 1), f₂ (u 2))) (Measure.pi μ) ∧
      IndepFun (fun u : Fin 3 → ℝ ↦ f₁ (u 1)) (fun u ↦ f₂ (u 2)) (Measure.pi μ) := by
  have hpi : iIndepFun (fun (i : Fin 3) (u : Fin 3 → ℝ) ↦ u i) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hS := hpi.indepFun_finset ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
    (by decide) (fun i ↦ measurable_pi_apply i)
  let g₁ : (({0} : Finset (Fin 3)) → ℝ) → ℝ := fun w ↦ w ⟨0, by simp⟩
  let g₂ : (({1, 2} : Finset (Fin 3)) → ℝ) → ℝ × ℝ :=
    fun w ↦ (f₁ (w ⟨1, by simp⟩), f₂ (w ⟨2, by simp⟩))
  have hg₁ : Measurable g₁ := measurable_pi_apply _
  have hg₂ : Measurable g₂ :=
    (hf₁.comp (measurable_pi_apply _)).prodMk (hf₂.comp (measurable_pi_apply _))
  exact ⟨hS.comp hg₁ hg₂, (hpi.indepFun (show (1 : Fin 3) ≠ 2 by decide)).comp hf₁ hf₂⟩

private lemma measure_pi_shift_atomless {μ : Fin 3 → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    {j : Fin 3} (hμj : ∀ z, (μ j) {z} = 0) (c y : ℝ) :
    ((Measure.pi μ).map fun u : Fin 3 → ℝ ↦ c + u j) {y} = 0 := by
  have hm : Measurable (fun u : Fin 3 → ℝ ↦ c + u j) :=
    measurable_const.add (measurable_pi_apply j)
  have hpre : (fun u : Fin 3 → ℝ ↦ c + u j) ⁻¹' {y} =
      (Function.eval (β := fun _ : Fin 3 ↦ ℝ) j) ⁻¹' {y - c} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.eval]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Measure.map_apply hm (measurableSet_singleton y), hpre,
    (measurePreserving_eval μ j).measure_preimage
      (measurableSet_singleton (y - c)).nullMeasurableSet]
  exact hμj (y - c)

private lemma cdf_min_eq_zero_of_ae_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y S : Ω → ℝ} (hY : Measurable Y) (hS : Measurable S)
    {a : ℝ} (hae : ∀ᵐ u ∂P, a ≤ min (Y u) (S u)) :
    ∀ y < a, cdf (P.map fun u ↦ min (Y u) (S u)) y = 0 := fun y hy ↦ by
  have hPZ : IsProbabilityMeasure (P.map fun u ↦ min (Y u) (S u)) :=
    (Measure.isProbabilityMeasure_map_iff (hY.min hS).aemeasurable).mpr inferInstance
  have hnull : P {u | min (Y u) (S u) ≤ y} = 0 := by
    rw [show {u : Ω | min (Y u) (S u) ≤ y} = {u : Ω | ¬ y < min (Y u) (S u)} by
      ext u; simp only [Set.mem_ofPred_eq]; exact not_lt.symm]
    exact ae_iff.mp (hae.mono fun u hu ↦ by linarith)
  rw [cdf_eq_real, map_measureReal_apply (hY.min hS) measurableSet_Iic, measureReal_def]
  change (P {u | min (Y u) (S u) ≤ y}).toReal = 0
  rw [hnull, ENNReal.toReal_zero]

private lemma infinitePi_cond_obs_props {P : Measure (Fin 3 → ℝ)} [IsProbabilityMeasure P]
    {Y S T : (Fin 3 → ℝ) → ℝ} (hY : Measurable Y) (hS : Measurable S) (hT : Measurable T)
    (hA : P {ω | T ω ≤ min (Y ω) (S ω)} ≠ 0) :
    let A : Set (Fin 3 → ℝ) := {ω | T ω ≤ min (Y ω) (S ω)}
    let P_obs : Measure (ℕ → Fin 3 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P[|A]
    let Zs : ℕ → (ℕ → Fin 3 → ℝ) → ℝ := fun k ω ↦ min (Y (ω k)) (S (ω k))
    let Ts : ℕ → (ℕ → Fin 3 → ℝ) → ℝ := fun k ω ↦ T (ω k)
    let δs : ℕ → (ℕ → Fin 3 → ℝ) → ℝ := fun k ω ↦ if Y (ω k) ≤ S (ω k) then 1 else 0
    IsProbabilityMeasure P_obs ∧
      (∀ i, Measurable (Zs i)) ∧ (∀ i, Measurable (Ts i)) ∧ (∀ i, Measurable (δs i)) ∧
      iIndepFun (fun i ω ↦ (Zs i ω, Ts i ω, δs i ω)) P_obs ∧
      (∀ i, P_obs.map (fun ω ↦ (Zs i ω, Ts i ω, δs i ω)) =
        (P[|A]).map (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0))) := by
  intro A P_obs Zs Ts δs
  have hcond : IsProbabilityMeasure (P[|A]) := cond_isProbabilityMeasure hA
  let φ : (Fin 3 → ℝ) → ℝ × ℝ × ℝ :=
    fun u ↦ (min (Y u) (S u), T u, if Y u ≤ S u then 1 else 0)
  have hφ : Measurable φ := (hY.min hS).prodMk
    (hT.prodMk (Measurable.ite (measurableSet_le hY hS) measurable_const measurable_const))
  refine ⟨inferInstance, fun i ↦ (hY.min hS).comp (measurable_pi_apply i),
    fun i ↦ hT.comp (measurable_pi_apply i),
    fun i ↦ Measurable.ite (measurableSet_le (hY.comp (measurable_pi_apply i))
      (hS.comp (measurable_pi_apply i))) measurable_const measurable_const,
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ P[|A])).comp
      (fun _ ↦ φ) (fun _ ↦ hφ),
    fun i ↦ ?_⟩
  change P_obs.map (φ ∘ fun ω : ℕ → Fin 3 → ℝ ↦ ω i) = (P[|A]).map φ
  rw [← Measure.map_map hφ (measurable_pi_apply i),
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ P[|A]) i]

private lemma uniformCubeMeasure3_real_box {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (hx₀ : 0 ≤ x₀) (h₀ : x₀ ≤ y₀) (hy₀ : y₀ ≤ 1)
    (hx₁ : 0 ≤ x₁) (h₁ : x₁ ≤ y₁) (hy₁ : y₁ ≤ 1)
    (hx₂ : 0 ≤ x₂) (h₂ : x₂ ≤ y₂) (hy₂ : y₂ ≤ 1) :
    (uniformCubeMeasure 3).real {u : Fin 3 → ℝ |
        u 0 ∈ Set.Icc x₀ y₀ ∧ u 1 ∈ Set.Icc x₁ y₁ ∧ u 2 ∈ Set.Icc x₂ y₂} =
      (y₀ - x₀) * (y₁ - x₁) * (y₂ - x₂) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  let S : Fin 3 → Set ℝ := ![Set.Icc x₀ y₀, Set.Icc x₁ y₁, Set.Icc x₂ y₂]
  have hset : {u : Fin 3 → ℝ |
      u 0 ∈ Set.Icc x₀ y₀ ∧ u 1 ∈ Set.Icc x₁ y₁ ∧ u 2 ∈ Set.Icc x₂ y₂} = Set.univ.pi S := by
    ext u
    refine ⟨fun ⟨h0, h1, h2⟩ i _ ↦ ?_,
      fun h ↦ ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _), h 2 (Set.mem_univ _)⟩⟩
    fin_cases i <;> assumption
  have hres : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc a b) = ENNReal.ofReal (b - a) :=
    fun a b ha _ hb ↦ by
      rw [Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc ha hb), Real.volume_Icc]
  rw [hset, measureReal_def, uniformCubeMeasure_def, Measure.pi_pi, Fin.prod_univ_three]
  simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hres x₀ y₀ hx₀ h₀ hy₀, hres x₁ y₁ hx₁ h₁ hy₁, hres x₂ y₂ hx₂ h₂ hy₂,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h₀),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h₁), ENNReal.toReal_ofReal (sub_nonneg.mpr h₂)]

/-- **Joint non-vacuity witness for the LTRC product-limit LIL**: on $[0, 1]^3$ with
$T(u) = u_0 \sim \mathrm{Unif}[0, 1]$, $Y(u) = 1 / 2 + u_1 \sim \mathrm{Unif}[1 / 2, 3 / 2]$, and
$S(u) = 1 / 2 + u_2 \sim \mathrm{Unif}[1 / 2, 3 / 2]$, and observed i.i.d. sequence under
`Measure.infinitePi` of $P[\cdot \mid \{T \le \min(Y, S)\}]$, all hypotheses of
`ae_eventually_sup_ltrcProductLimitCdf_sub_le` hold simultaneously on $[1 / 2, 1]$ with
non-degenerate truncation probability $0 < P(\{T \le \min(Y, S)\}) < 1$ and risk lower bound
$\beta = 1 / 8$, yielding the uniform product-limit LIL almost surely. -/
theorem exists_ltrc_productLimit_lil_witness :
    ∃ (P : Measure (Fin 3 → ℝ)) (P_obs : Measure (ℕ → Fin 3 → ℝ))
      (Y S T : (Fin 3 → ℝ) → ℝ) (Zs Ts δs : ℕ → (ℕ → Fin 3 → ℝ) → ℝ) (a b β : ℝ),
      Nontrivial (Fin 3 → ℝ) ∧ Nontrivial (ℕ → Fin 3 → ℝ) ∧
        IsProbabilityMeasure P ∧ IsProbabilityMeasure P_obs ∧
        Measurable Y ∧ Measurable S ∧ Measurable T ∧
        0 < P.real {ω | T ω ≤ min (Y ω) (S ω)} ∧
        P.real {ω | T ω ≤ min (Y ω) (S ω)} < 1 ∧
        IndepFun T (fun ω ↦ (Y ω, S ω)) P ∧ IndepFun Y S P ∧
        (∀ y, (P.map Y) {y} = 0) ∧ (∀ y, (P.map S) {y} = 0) ∧
        (∀ i, Measurable (Zs i)) ∧ (∀ i, Measurable (Ts i)) ∧ (∀ i, Measurable (δs i)) ∧
        iIndepFun (fun i ω ↦ (Zs i ω, Ts i ω, δs i ω)) P_obs ∧
        (∀ i, P_obs.map (fun ω ↦ (Zs i ω, Ts i ω, δs i ω)) =
          (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).map
            (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0))) ∧
        a ≤ b ∧
        (∀ y < a, cdf (P.map fun ω ↦ min (Y ω) (S ω)) y = 0) ∧
        0 < β ∧
        (∀ y ∈ Set.Icc a b, β ≤
          (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).real {ω | T ω ≤ y ∧ y ≤ min (Y ω) (S ω)}) ∧
        (∀ᵐ ω ∂P_obs, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
          |ltrcProductLimitCdf (fun k ↦ Zs k ω) (fun k ↦ Ts k ω) (fun k ↦ δs k ω) n t -
            cdf (P.map Y) t| ≤ K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
  let P : Measure (Fin 3 → ℝ) := uniformCubeMeasure 3
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  let μ₀ : Fin 3 → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP_eq : P = Measure.pi μ₀ := uniformCubeMeasure_def 3
  let Y : (Fin 3 → ℝ) → ℝ := fun u ↦ 1 / 2 + u 1
  let S : (Fin 3 → ℝ) → ℝ := fun u ↦ 1 / 2 + u 2
  let T : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0
  have hY : Measurable Y := measurable_const.add (measurable_pi_apply 1)
  have hS : Measurable S := measurable_const.add (measurable_pi_apply 2)
  have hT : Measurable T := measurable_pi_apply 0
  let A : Set (Fin 3 → ℝ) := {u | T u ≤ min (Y u) (S u)}
  have hA_meas : MeasurableSet A := measurableSet_le hT (hY.min hS)
  have hα_lb : (1 / 2 : ℝ) ≤ P.real A := by
    have hsub : {u : Fin 3 → ℝ |
        u 0 ∈ Set.Icc 0 (1 / 2) ∧ u 1 ∈ Set.Icc 0 1 ∧ u 2 ∈ Set.Icc 0 1} ⊆ A :=
      fun u ⟨h0, h1, h2⟩ ↦ le_min (by change u 0 ≤ 1 / 2 + u 1; linarith [h0.2, h1.1])
        (by change u 0 ≤ 1 / 2 + u 2; linarith [h0.2, h2.1])
    have hval := uniformCubeMeasure3_real_box (x₀ := 0) (y₀ := 1 / 2) (x₁ := 0) (y₁ := 1)
      (x₂ := 0) (y₂ := 1) le_rfl (by norm_num) (by norm_num) le_rfl zero_le_one le_rfl
      le_rfl zero_le_one le_rfl
    linarith [measureReal_mono (μ := P) hsub]
  have hα_pos : 0 < P.real A := by linarith
  have hPA_ne : P A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hα_pos
  have hα_lt1 : P.real A < 1 := by
    have hsub : {u : Fin 3 → ℝ |
        u 0 ∈ Set.Icc (3 / 4) 1 ∧ u 1 ∈ Set.Icc 0 (1 / 8) ∧ u 2 ∈ Set.Icc 0 1} ⊆ Aᶜ :=
      fun u ⟨h0, h1, _⟩ hmem ↦ by
        have h1' : T u ≤ Y u := hmem.trans (min_le_left _ _)
        dsimp only [T, Y] at h1'; linarith [h0.1, h1.2]
    have hval := uniformCubeMeasure3_real_box (x₀ := 3 / 4) (y₀ := 1) (x₁ := 0) (y₁ := 1 / 8)
      (x₂ := 0) (y₂ := 1) (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
      (by norm_num) le_rfl zero_le_one le_rfl
    have hle := measureReal_mono (μ := P) hsub
    rw [measureReal_compl hA_meas, probReal_univ] at hle; linarith
  have h_ind : IndepFun T (fun u ↦ (Y u, S u)) (Measure.pi μ₀) ∧
      IndepFun Y S (Measure.pi μ₀) :=
    measure_pi_three_indep (μ := μ₀)
      (measurable_const.add measurable_id) (measurable_const.add measurable_id)
  have hTY : IndepFun T (fun ω ↦ (Y ω, S ω)) P := hP_eq ▸ h_ind.1
  have hYS : IndepFun Y S P := hP_eq ▸ h_ind.2
  have hμ₀_atom : ∀ j : Fin 3, ∀ z : ℝ, (μ₀ j) {z} = 0 := fun _ z ↦ by
    dsimp only [μ₀]; rw [Measure.restrict_apply (measurableSet_singleton z)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have hY_atom : ∀ y, (P.map Y) {y} = 0 := fun y ↦
    hP_eq ▸ measure_pi_shift_atomless (hμ₀_atom 1) (1 / 2) y
  have hS_atom : ∀ y, (P.map S) {y} = 0 := fun y ↦
    hP_eq ▸ measure_pi_shift_atomless (hμ₀_atom 2) (1 / 2) y
  have ha_low : ∀ y < (1 / 2 : ℝ), cdf (P.map fun u ↦ min (Y u) (S u)) y = 0 :=
    cdf_min_eq_zero_of_ae_ge hY hS <| (ae_mem_Icc_uniformCubeMeasure 3).mono fun u hu ↦ by
      have h1 : 0 ≤ u 1 := by simpa only [Pi.zero_apply] using hu.1 1
      have h2 : 0 ≤ u 2 := by simpa only [Pi.zero_apply] using hu.1 2
      exact le_min (by dsimp only [Y]; linarith) (by dsimp only [S]; linarith)
  have hβ : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, (1 / 8 : ℝ) ≤
      (P[|A]).real {u | T u ≤ y ∧ y ≤ min (Y u) (S u)} := fun y hy ↦ by
    have hsub : {u : Fin 3 → ℝ |
        u 0 ∈ Set.Icc 0 y ∧ u 1 ∈ Set.Icc (y - 1 / 2) 1 ∧ u 2 ∈ Set.Icc (y - 1 / 2) 1} ⊆
        {u | T u ≤ y ∧ y ≤ min (Y u) (S u)} := fun u ⟨h0, h1, h2⟩ ↦
      ⟨h0.2, le_min (by dsimp only [Y]; linarith [h1.1]) (by dsimp only [S]; linarith [h2.1])⟩
    have hval := uniformCubeMeasure3_real_box (x₀ := 0) (y₀ := y) (x₁ := y - 1 / 2) (y₁ := 1)
      (x₂ := y - 1 / 2) (y₂ := 1) le_rfl (by linarith [hy.1]) hy.2 (by linarith [hy.1])
      (by linarith [hy.2]) le_rfl (by linarith [hy.1]) (by linarith [hy.2]) le_rfl
    have hpoly : (1 / 8 : ℝ) ≤ (y - 0) * (1 - (y - 1 / 2)) * (1 - (y - 1 / 2)) := by
      nlinarith [hy.1, hy.2, sq_nonneg (3 / 2 - y)]
    have hsubA : A ∩ {u | T u ≤ y ∧ y ≤ min (Y u) (S u)} =
        {u | T u ≤ y ∧ y ≤ min (Y u) (S u)} := Set.inter_eq_right.mpr fun _ h ↦ h.1.trans h.2
    rw [measureReal_def, cond_apply hA_meas, hsubA, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, ← measureReal_def]
    have hinv_ge1 : 1 ≤ (P.real A)⁻¹ := one_le_inv₀ hα_pos |>.mpr measureReal_le_one
    have hP_ge : (1 / 8 : ℝ) ≤ P.real {u | T u ≤ y ∧ y ≤ min (Y u) (S u)} :=
      hpoly.trans (hval ▸ measureReal_mono hsub)
    exact (mul_le_mul hinv_ge1 hP_ge (by norm_num) (by positivity)).trans_eq' (by ring)
  obtain ⟨hPobs_prob, hZs, hTs, hδs, hobs_ind, hobs_law⟩ :=
    infinitePi_cond_obs_props hY hS hT hPA_ne
  exact ⟨P, _, Y, S, T, _, _, _, 1 / 2, 1, 1 / 8, inferInstance, inferInstance,
    inferInstance, hPobs_prob, hY, hS, hT, hα_pos, hα_lt1, hTY, hYS, hY_atom, hS_atom,
    hZs, hTs, hδs, hobs_ind, hobs_law, by norm_num, ha_low, by norm_num, hβ,
    ae_eventually_sup_ltrcProductLimitCdf_sub_le hY hS hT hα_pos hTY hYS hY_atom hS_atom
      hZs hTs hδs hobs_ind hobs_law (by norm_num) ha_low (by norm_num) hβ⟩

/-- **Sharpness of the at-risk lower bound on $[a, b]$**: when $T \sim \mathrm{Unif}[2, 3]$,
$Y \sim \mathrm{Unif}[0, 4]$, and $S \sim \mathrm{Unif}[0, 4]$ on $[a, b] = [0, 1]$, every standing
hypothesis of `ae_eventually_sup_ltrcProductLimitCdf_sub_le` holds except the positive risk lower
bound $\beta \le C(y)$ on $[0, 1]$ (since $C(y) = 0$ on $[0, 1]$). Almost surely $Z_k > 2$ for
all $k \in \mathbb{N}$, forcing $\hat{F}_n(1) = 0$ identically while $F(1) = 1 / 4$, invalidating
the uniform LIL convergence on $[0, 1]$. -/
theorem not_ae_eventually_sup_ltrcProductLimitCdf_of_no_risk_lb :
    ∃ (P : Measure (Fin 3 → ℝ)) (P_obs : Measure (ℕ → Fin 3 → ℝ))
      (Y S T : (Fin 3 → ℝ) → ℝ) (Zs Ts δs : ℕ → (ℕ → Fin 3 → ℝ) → ℝ) (a b : ℝ),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure P_obs ∧
        Measurable Y ∧ Measurable S ∧ Measurable T ∧
        0 < P.real {ω | T ω ≤ min (Y ω) (S ω)} ∧
        IndepFun T (fun ω ↦ (Y ω, S ω)) P ∧ IndepFun Y S P ∧
        (∀ y, (P.map Y) {y} = 0) ∧ (∀ y, (P.map S) {y} = 0) ∧
        (∀ i, Measurable (Zs i)) ∧ (∀ i, Measurable (Ts i)) ∧ (∀ i, Measurable (δs i)) ∧
        iIndepFun (fun i ω ↦ (Zs i ω, Ts i ω, δs i ω)) P_obs ∧
        (∀ i, P_obs.map (fun ω ↦ (Zs i ω, Ts i ω, δs i ω)) =
          (P[|{ω | T ω ≤ min (Y ω) (S ω)}]).map
            (fun ω ↦ (min (Y ω) (S ω), T ω, if Y ω ≤ S ω then (1 : ℝ) else 0))) ∧
        a ≤ b ∧
        (∀ y < a, cdf (P.map fun ω ↦ min (Y ω) (S ω)) y = 0) ∧
        (∀ᵐ ω ∂P_obs, ∀ n : ℕ, (1 / 4 : ℝ) ≤
          |ltrcProductLimitCdf (fun k ↦ Zs k ω) (fun k ↦ Ts k ω) (fun k ↦ δs k ω) n b -
            cdf (P.map Y) b|) ∧
        ¬ (∀ᵐ ω ∂P_obs, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc a b,
          |ltrcProductLimitCdf (fun k ↦ Zs k ω) (fun k ↦ Ts k ω) (fun k ↦ δs k ω) n t -
            cdf (P.map Y) t| ≤ K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
  let μ : Fin 3 → Measure ℝ := ![TauCeti.Probability.uniformMeasure 2 3,
    TauCeti.Probability.uniformMeasure 0 4, TauCeti.Probability.uniformMeasure 0 4]
  have hμ_prob : ∀ i : Fin 3, IsProbabilityMeasure (μ i) := fun i ↦ by
    fin_cases i <;> exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let P : Measure (Fin 3 → ℝ) := Measure.pi μ
  let Y : (Fin 3 → ℝ) → ℝ := fun u ↦ u 1
  let S : (Fin 3 → ℝ) → ℝ := fun u ↦ u 2
  let T : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0
  have hY : Measurable Y := measurable_pi_apply 1
  have hS : Measurable S := measurable_pi_apply 2
  have hT : Measurable T := measurable_pi_apply 0
  let A : Set (Fin 3 → ℝ) := {u | T u ≤ min (Y u) (S u)}
  have hA_meas : MeasurableSet A := measurableSet_le hT (hY.min hS)
  have hα_pos : 0 < P.real A := by
    let B : Set (Fin 3 → ℝ) := Set.univ.pi ![Set.Ioc (2 : ℝ) 3, Set.Ioc 3 4, Set.Ioc 3 4]
    have hB_sub : B ⊆ A := fun u hu ↦
      le_min ((hu 0 (Set.mem_univ _)).2.trans (hu 1 (Set.mem_univ _)).1.le)
        ((hu 0 (Set.mem_univ _)).2.trans (hu 2 (Set.mem_univ _)).1.le)
    have hB_val : P.real B = 1 / 16 := by
      rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_three]
      simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        TauCeti.Probability.uniformMeasure_apply, Set.inter_self,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 3)),
        Real.volume_Ioc, ENNReal.toReal_mul]
      norm_num
    linarith [measureReal_mono (μ := P) hB_sub]
  have hPA_ne : P A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hα_pos
  have ⟨hTY, hYS⟩ := measure_pi_three_indep (μ := μ) measurable_id measurable_id
  have hunif04_atom : ∀ z : ℝ, TauCeti.Probability.uniformMeasure 0 4 {z} = 0 := fun z ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left Real.volume_singleton]
  have hY_atom : ∀ y, (P.map Y) {y} = 0 := fun y ↦ by
    simpa [Y] using measure_pi_shift_atomless (μ := μ) (j := 1) hunif04_atom 0 y
  have hS_atom : ∀ y, (P.map S) {y} = 0 := fun y ↦ by
    simpa [S] using measure_pi_shift_atomless (μ := μ) (j := 2) hunif04_atom 0 y
  have haeY : ∀ᵐ u ∂P, 0 < Y u := (measurePreserving_eval μ 1).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure) |>.mono fun _ h ↦ h.1
  have haeS : ∀ᵐ u ∂P, 0 < S u := (measurePreserving_eval μ 2).quasiMeasurePreserving.ae
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure) |>.mono fun _ h ↦ h.1
  have ha_low : ∀ y < (0 : ℝ), cdf (P.map fun u ↦ min (Y u) (S u)) y = 0 :=
    cdf_min_eq_zero_of_ae_ge hY hS <|
      (haeY.and haeS).mono fun u ⟨huY, huS⟩ ↦ (lt_min huY huS).le
  let P_obs : Measure (ℕ → Fin 3 → ℝ) := Measure.infinitePi fun _ : ℕ ↦ P[|A]
  let Zs : ℕ → (ℕ → Fin 3 → ℝ) → ℝ := fun k ω ↦ min (Y (ω k)) (S (ω k))
  let Ts : ℕ → (ℕ → Fin 3 → ℝ) → ℝ := fun k ω ↦ T (ω k)
  let δs : ℕ → (ℕ → Fin 3 → ℝ) → ℝ := fun k ω ↦ if Y (ω k) ≤ S (ω k) then 1 else 0
  obtain ⟨hPobs_prob, hZs, hTs, hδs, hobs_ind, hobs_law⟩ :=
    infinitePi_cond_obs_props hY hS hT hPA_ne
  have hcdf_Y1 : cdf (P.map Y) 1 = 1 / 4 := by
    rw [(measurePreserving_eval μ 1).map_eq]; dsimp only [μ]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero,
      TauCeti.Probability.cdf_uniformMeasure (by norm_num : (0 : ℝ) < 4) 1]; norm_num
  have hae_Z_gt2 : ∀ᵐ ω ∂P_obs, ∀ k : ℕ, 2 < Zs k ω := by
    have hae_T_gt2 : ∀ᵐ u ∂P, 2 < T u :=
      (measurePreserving_eval μ 0).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure) |>.mono fun _ h ↦ h.1
    have hcond_gt2 : ∀ᵐ u ∂(P[|A]), 2 < min (Y u) (S u) := by
      filter_upwards [cond_absolutelyContinuous hae_T_gt2, ae_cond_mem hA_meas] with u hu hA
      exact hu.trans_le hA
    refine ae_all_iff.mpr fun k ↦ ?_
    have hΦ : Measurable (fun ω ↦ (Zs k ω, Ts k ω, δs k ω)) :=
      (hZs k).prodMk ((hTs k).prodMk (hδs k))
    have hΦp : Measurable (fun u ↦ (min (Y u) (S u), T u, if Y u ≤ S u then (1 : ℝ) else 0)) :=
      (hY.min hS).prodMk (hT.prodMk (Measurable.ite (measurableSet_le hY hS)
        measurable_const measurable_const))
    have hset : MeasurableSet {p : ℝ × ℝ × ℝ | 2 < p.1} :=
      measurableSet_lt measurable_const measurable_fst
    refine (ae_map_iff hΦ.aemeasurable hset).mp ?_
    rw [hobs_law k]; exact (ae_map_iff hΦp.aemeasurable hset).mpr hcond_gt2
  have herr_lb : ∀ᵐ ω ∂P_obs, ∀ n : ℕ, (1 / 4 : ℝ) ≤
      |ltrcProductLimitCdf (fun k ↦ Zs k ω) (fun k ↦ Ts k ω) (fun k ↦ δs k ω) n 1 -
        cdf (P.map Y) 1| := by
    filter_upwards [hae_Z_gt2] with ω hω n
    have hempty : (Finset.range n).filter (fun k ↦ Zs k ω ≤ 1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ↦ not_le.mpr (by linarith [hω k])
    rw [ltrcProductLimitCdf_apply, ltrcProductLimitSurv_apply, hempty, Finset.prod_empty,
      sub_self, hcdf_Y1]; norm_num
  have hnot_lil : ¬ (∀ᵐ ω ∂P_obs, ∃ K > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |ltrcProductLimitCdf (fun k ↦ Zs k ω) (fun k ↦ Ts k ω) (fun k ↦ δs k ω) n t -
        cdf (P.map Y) t| ≤ K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) := by
    intro hlil
    have hlim0 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_log_log_div_rpow_atTop (1 : ℝ) zero_lt_one
    have hlim_sqrt :
        Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hlim0
    have hae_false : ∀ᵐ _ ∂P_obs, False := by
      filter_upwards [herr_lb, hlil] with ω hlb ⟨K, _, N, hN⟩
      have hK_lim : Tendsto (fun n : ℕ ↦
          K * Real.sqrt (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
        simpa [mul_zero] using hlim_sqrt.const_mul K
      obtain ⟨n, hnN, hn_lt⟩ := ((eventually_ge_atTop N).and
        (hK_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
      linarith [hlb n, hN n hnN 1 ⟨by norm_num, le_rfl⟩]
    exact one_ne_zero (hPobs_prob.measure_univ.symm.trans (by simpa using ae_iff.mp hae_false))
  exact ⟨P, P_obs, Y, S, T, Zs, Ts, δs, 0, 1, inferInstance, hPobs_prob, hY, hS, hT, hα_pos, hTY,
    hYS, hY_atom, hS_atom, hZs, hTs, hδs, hobs_ind, hobs_law, by norm_num, ha_low, herr_lb,
    hnot_lil⟩

end WitnessesAndSharpness

end ProbabilityTheory

end
