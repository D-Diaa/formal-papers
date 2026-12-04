module

public import PaperLib.Probability.CentralLimitTheorem.NormalStein.DependencyGraphCLT
public import PaperLib.Probability.Distributions.ChenStein.Approximation
public import PaperLib.Probability.LargeDeviations.FreidlinStein
public import PaperLib.Probability.LargeDeviations.Varadhan
public import PaperLib.Probability.SteinMethod.BiasCoupling.DiscreteWasserstein
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.Distributions.SizeBias
import PaperLib.Probability.SteinMethod.DependencyGraph.Rinott
import PaperLib.Probability.SteinMethod.ExchangeablePair.GoldsteinRinott
import PaperLib.Probability.SteinMethod.ZeroBias.Basic
import PaperLib.Probability.SteinMethod.ZeroBias.Wasserstein
import Mathlib.Probability.Distributions.Binomial
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Normal and Poisson Approximation via Stein's Method: Kolmogorov, TV, and `W₁` Bounds

Unified Stein-method approximation bounds and concrete positive and sharpness witnesses under
standard Lean axioms (companion large-deviation principles and Freidlin–Wentzell action bounds
live in `PaperLib.Probability.LargeDeviations.FreidlinStein`).

## Main declarations

1. Stein smoothing (`W₁` to Kolmogorov CDF) and normal CLT bounds:
   * `ProbabilityTheory.abs_cdf_sub_cdf_gaussianReal_le_two_mul_sqrt_wasserstein`
   * `ProbabilityTheory.abs_cdf_sub_gaussianReal_le_of_isZeroBiasOf`
   * `ProbabilityTheory.abs_cdf_sum_div_sub_gaussianReal_le_of_iid`
   * `ProbabilityTheory.dependencyGraph_normal_w1_and_kolmogorov_bounds`
2. Chen–Stein Poisson total-variation and `W₁` bounds:
   * `ProbabilityTheory.chenStein_sizeBias_poisson_tv_and_w1_bounds`
   * `ProbabilityTheory.chenStein_poissonBinomial_tv_and_w1_bounds`
3. Positive witnesses and sharpness counterexamples:
   * `ProbabilityTheory.exists_gaussian_ldp_varadhan_witness`
   * `ProbabilityTheory.exists_fwPathRate_zero_and_pos_witness`
   * `ProbabilityTheory.exists_stein_normal_and_poisson_witness`
   * `ProbabilityTheory.not_integrable_exp_cauchy_and_rademacher_zeroBias_sharpness`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability TopologicalSpace WithLp
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Stein Smoothing (`W₁ → Kolmogorov CDF`) and Normal CLT Bounds -/

section NormalSteinBounds

/-- **Gaussian Kolmogorov–Wasserstein Smoothing Inequality**: for any Borel probability measure
`μ` on `ℝ` at finite `1`-Wasserstein distance from `gaussianReal 0 1` and any `u : ℝ`,
`|cdf μ u - cdf (gaussianReal 0 1) u| ≤ 2 * √((wassersteinEDist 1 μ (gaussianReal 0 1)).toReal)`.
-/
theorem abs_cdf_sub_cdf_gaussianReal_le_two_mul_sqrt_wasserstein
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hfin : TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1) ≠ ⊤) (u : ℝ) :
    |cdf μ u - cdf (gaussianReal 0 1) u| ≤
      2 * Real.sqrt (TauCeti.wassersteinEDist 1 μ (gaussianReal 0 1)).toReal :=
  abs_cdf_sub_gaussianReal_zero_one_le_two_mul_sqrt_wasserstein hfin u

/-- **Zero-Bias `W₁` and Kolmogorov CDF Normal Approximation Bound**: for a unit-variance
zero-bias pair `NormalStein.IsZeroBiasOf W Wstar P`, bounds `W₁(Law(W), N(0, 1))` by
`2 * W₁(Law(W), Law(Wstar))` (and `2 * E|Wstar - W|` when `Wstar ∈ L¹(P)`), and transfers both to
pointwise Kolmogorov CDF error bounds via Stein smoothing. -/
theorem abs_cdf_sub_gaussianReal_le_of_isZeroBiasOf
    {Ω : Type*} [MeasurableSpace Ω] {W Wstar : Ω → ℝ} {P : Measure Ω}
    (h : NormalStein.IsZeroBiasOf W Wstar P) (hvar : ∫ u, W u ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
        2 * TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar) ∧
      (TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar) ≠ ⊤ →
        ∀ u : ℝ, |cdf (P.map W) u - cdf (gaussianReal 0 1) u| ≤
          2 * Real.sqrt (2 * (TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar)).toReal)) ∧
      (Integrable Wstar P →
        TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
          ENNReal.ofReal (2 * ∫ u, |Wstar u - W u| ∂P) ∧
        ∀ u : ℝ, |cdf (P.map W) u - cdf (gaussianReal 0 1) u| ≤
          2 * Real.sqrt (2 * ∫ u, |Wstar u - W u| ∂P)) := by
  have : IsProbabilityMeasure P := h.1
  have hW : Measurable W := h.2.1
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  obtain ⟨hw1, hw_int⟩ := NormalStein.w1_stdNormal_le_two_mul_w1_zeroBias h hvar
  refine ⟨hw1, fun hfin u ↦ ?_, fun hWs ↦ ?_⟩
  · have h2fin : 2 * TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
    have hwfin : TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top h2fin hw1
    have hcdf := abs_cdf_sub_cdf_gaussianReal_le_two_mul_sqrt_wasserstein hwfin u
    have htoReal : (TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1)).toReal ≤
        2 * (TauCeti.wassersteinEDist 1 (P.map W) (P.map Wstar)).toReal := by
      simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono h2fin hw1
    exact hcdf.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htoReal) zero_le_two)
  · have hle := hw_int hWs
    have hwfin : TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have htoReal : (TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1)).toReal ≤
        2 * ∫ u, |Wstar u - W u| ∂P :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two (integral_nonneg fun _ ↦ abs_nonneg _))
        hle
    refine ⟨hle, fun u ↦ ?_⟩
    exact (abs_cdf_sub_cdf_gaussianReal_le_two_mul_sqrt_wasserstein hwfin u).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htoReal) zero_le_two)

/-- **i.i.d. Standardized Sum `W₁` and Kolmogorov Berry–Esseen Bound**: for `n ≠ 0` i.i.d. centered
random variables `X : Fin n → Ω → ℝ` with law `μ`, positive variance `σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ`, and
finite third absolute moment, bounds both `W₁` and pointwise Kolmogorov CDF error against
`gaussianReal 0 1`. -/
theorem abs_cdf_sum_div_sub_gaussianReal_le_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} (hn : n ≠ 0)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) μ P)
    (hm : ∫ x, x ∂μ = 0) (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    {σ₀ : ℝ} (hσ₀_pos : 0 < σ₀) (hσ₀_sq : σ₀ ^ 2 = ∫ x, x ^ 2 ∂μ) :
    TauCeti.wassersteinEDist 1
        (P.map (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n))) (gaussianReal 0 1) ≤
        ENNReal.ofReal (3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * Real.sqrt n)) ∧
      ∀ u : ℝ,
        |cdf (P.map (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n))) u -
            cdf (gaussianReal 0 1) u| ≤
          2 * Real.sqrt (3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * Real.sqrt n)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmeas : AEMeasurable (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n)) P :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hX i).aemeasurable).div_const _
  have : IsProbabilityMeasure (P.map (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ]; simp⟩
  have hw : TauCeti.wassersteinEDist 1
      (P.map (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n))) (gaussianReal 0 1) ≤
      ENNReal.ofReal (3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * Real.sqrt n)) := by
    simpa only [Fintype.card_fin] using
      wassersteinEDist_one_iid_sum_div_gaussianReal_le hindep hX hm h3 hσ₀_pos hσ₀_sq
  have hwfin : TauCeti.wassersteinEDist 1
      (P.map (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n))) (gaussianReal 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  have htoReal : (TauCeti.wassersteinEDist 1
      (P.map (fun x ↦ (∑ i : Fin n, X i x) / (σ₀ * Real.sqrt n))) (gaussianReal 0 1)).toReal ≤
      3 * (∫ x, |x| ^ 3 ∂μ) / (σ₀ ^ 3 * Real.sqrt n) := by
    refine ENNReal.toReal_le_of_le_ofReal ?_ hw
    exact div_nonneg
      (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3))
      (mul_nonneg (pow_nonneg hσ₀_pos.le 3) (Real.sqrt_nonneg n))
  refine ⟨hw, fun u ↦ (abs_cdf_sub_cdf_gaussianReal_le_two_mul_sqrt_wasserstein hwfin u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htoReal) zero_le_two

/-- **Local Dependency Graph Normal `W₁` and Rinott Kolmogorov Approximation Bounds**:
for bounded centered random variables `X : V → Ω → ℝ` with dependency graph `G`
(`IsStrongDependencyGraph G X P`) satisfying `(G.neighborSet i).ncard < k`, `|X i u| ≤ B`,
`∫ u, X i u ∂P = 0`, and unit total second moment `∫ u, (∑ i, X i u) ^ 2 ∂P = 1`, yields
both:
1. the Chen–Shao / Baldi–Rinott `1`-Wasserstein normal approximation bound, and
2. Rinott's uniform Kolmogorov CDF bound for `cdf (P.map (fun u ↦ ∑ i, X i u)) z` against
   `gaussianReal 0 1`. -/
theorem dependencyGraph_normal_w1_and_kolmogorov_bounds
    {Ω V : Type*} [MeasurableSpace Ω] [Fintype V] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : SimpleGraph V} {X : V → Ω → ℝ} {k : ℕ} {B : ℝ}
    (hG : IsStrongDependencyGraph G X P)
    (hdeg : ∀ i : V, (G.neighborSet i).ncard < k)
    (hbdd : ∀ i : V, ∀ u : Ω, |X i u| ≤ B)
    (hm : ∀ i : V, ∫ u, X i u ∂P = 0)
    (hvar : ∫ u, (∑ i : V, X i u) ^ 2 ∂P = 1) :
    TauCeti.wassersteinEDist 1 (P.map (fun u ↦ ∑ i : V, X i u)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (2 * Real.sqrt (2 / Real.pi) * (k : ℝ) ^ ((3 : ℝ) / 2) *
        Real.sqrt ((Fintype.card V : ℝ) * B ^ 4) +
        (k : ℝ) ^ 2 * (Fintype.card V : ℝ) * B ^ 3) ∧
    ∀ z : ℝ,
      |cdf (P.map (fun u ↦ ∑ i : V, X i u)) z - cdf (gaussianReal 0 1) z| ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (k : ℝ) * B +
          16 * Real.sqrt (Fintype.card V : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 2) * B ^ 2 +
          10 * (Fintype.card V : ℝ) * (k : ℝ) ^ 2 * B ^ 3 := by
  classical
  have hD : ∀ i : V, ((NormalStein.dependencyNeighborhood G i).card : ℝ) ≤ (k : ℝ) := fun i ↦ by
    have hc1 := NormalStein.dependencyNeighborhood_card_le G i
    have hdeg_lt : G.degree i < k := by
      have heq : G.neighborSet i = (G.neighborFinset i : Set V) := by ext j; simp
      have hnc := hdeg i
      rwa [heq, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hnc
    exact_mod_cast hc1.trans hdeg_lt
  have hw1 := NormalStein.w1_stdNormal_of_dependencyGraph hG hD hbdd hm hvar
  have hX_int : ∀ i : V, Integrable (X i) P := fun i ↦
    Integrable.of_bound (hG.measurable i).aestronglyMeasurable B
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hbdd i ω)
  have hmean : ∫ ω, (∑ i : V, X i ω) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ hX_int i]
    simp [hm]
  have hW_meas : Measurable (fun ω ↦ ∑ i : V, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hG.measurable i
  have hvar' : variance (fun ω ↦ ∑ i : V, X i ω) P = 1 := by
    rw [variance_eq_integral hW_meas.aemeasurable]
    simpa [hmean] using hvar
  have hB : ∀ i : V, ∀ᵐ ω ∂P, |X i ω - ∫ ω', X i ω' ∂P| ≤ B := fun i ↦
    Eventually.of_forall fun ω ↦ by simpa [hm i] using hbdd i ω
  have hcdf (z : ℝ) :
      cdf (P.map (fun u ↦ ∑ i : V, X i u)) z = P.real {ω | ∑ i : V, X i ω ≤ z} := by
    have hprob : IsProbabilityMeasure (P.map (fun u ↦ ∑ i : V, X i u)) :=
      ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ]; simp⟩
    simp only [cdf_eq_real, measureReal_def, Measure.map_apply hW_meas measurableSet_Iic]
    rfl
  refine ⟨hw1, fun z ↦ ?_⟩
  rw [hcdf z]
  exact IsStrongDependencyGraph.abs_measureReal_sum_sub_cdf_gaussianReal_le
    hG hdeg hB hmean hvar' z

end NormalSteinBounds

/-! ### 2. Chen–Stein Poisson TV and `W₁` Approximation Bounds -/

section PoissonSteinBounds

/-- **Chen–Stein Discrete Size-Bias Poisson TV and `W₁` Approximation Bounds**: for a discrete
size-bias coupling `(W, Ws)` on `(Ω, P)` with `Ws ∈ L¹(P)` and rate
`r := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)`, establishes:
1. the exponential-factor total-variation bound `(1 - exp (-r)) * E|W + 1 - Ws|` for all events
   `A : Set ℕ`,
2. the monotone `min 1 r` total-variation refinement `min 1 r * E[W + 1 - Ws]` whenever
   `Ws ≤ W + 1` almost surely, and
3. the Barbour–Holst–Janson `1`-Wasserstein bound `ENNReal.ofReal (3 * √r * E|W + 1 - Ws|)`. -/
theorem chenStein_sizeBias_poisson_tv_and_w1_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Ws : Ω → ℕ}
    (h : IsDiscreteSizeBiasCoupling P W Ws) (hWs_int : Integrable (fun ω ↦ (Ws ω : ℝ)) P) :
    let r : ℝ≥0 := Real.toNNReal (∫ ω, (W ω : ℝ) ∂P)
    (∀ A : Set ℕ, |(P.map W).real A - (poissonMeasure r).real A| ≤
      (1 - Real.exp (-(r : ℝ))) * ∫ ω, |((W ω + 1 : ℕ) : ℝ) - (Ws ω : ℝ)| ∂P) ∧
    ((∀ᵐ ω ∂P, Ws ω ≤ W ω + 1) →
      ∀ A : Set ℕ, |(P.map W).real A - (poissonMeasure r).real A| ≤
        min 1 (r : ℝ) * ∫ ω, ((W ω : ℝ) + 1 - (Ws ω : ℝ)) ∂P) ∧
    TauCeti.wassersteinEDist 1 (P.map W) (poissonMeasure r) ≤
      ENNReal.ofReal (3 * Real.sqrt (r : ℝ) * ∫ ω, |(W ω : ℝ) + 1 - (Ws ω : ℝ)| ∂P) := by
  intro r
  rcases isDiscreteSizeBiasCoupling_iff.mp h with ⟨hW, hWs, hW_int, hW_pos, -⟩
  have hlaw := h.map_eq_natSizeBias
  refine ⟨fun A ↦ ?_,
    fun hle A ↦ IsDiscreteSizeBiasCoupling.abs_measureReal_sub_poissonMeasure_le_min h hWs_int
      hle A,
    wassersteinEDist_one_poissonMeasure_le_of_isDiscreteSizeBiasCoupling h hWs_int⟩
  have htv :=
    abs_measureReal_sub_poissonMeasure_le_of_natSizeBias hW hWs hW_int hWs_int hW_pos hlaw A
  have hmap_real : (P.map W).real A = P.real (W ⁻¹' A) := by
    rw [measureReal_def, Measure.map_apply hW MeasurableSet.of_discrete, measureReal_def]
  have hr_coe : (r : ℝ) = ∫ ω, (W ω : ℝ) ∂P := Real.coe_toNNReal _ hW_pos.le
  rw [hmap_real, hr_coe]
  exact htv

private lemma wassersteinEDist_one_poissonBinomialMeasure_le
    {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (hp : 0 < ∑ i : ι, (p i : ℝ)) :
    TauCeti.wassersteinEDist 1 (TauCeti.Probability.poissonBinomialMeasure p)
      (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal) ≤
      ENNReal.ofReal (3 * (∑ i : ι, (p i : ℝ) ^ 2) / Real.sqrt (∑ i : ι, (p i : ℝ))) := by
  classical
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  set r : ℝ := ∑ i : ι, (p i : ℝ)
  let μX : Measure (ι → ℕ) := Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)
  let ν : Measure ι := ∑ i : ι, ENNReal.ofReal ((p i : ℝ) / r) • Measure.dirac i
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [_root_.sum_apply]
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (p i).2.1 hp.le),
      ← Finset.sum_div, div_self hp.ne', ENNReal.ofReal_one]
  let P : Measure ((ι → ℕ) × ι) := μX.prod ν
  let W : (ι → ℕ) × ι → ℕ := fun z ↦ ∑ j : ι, z.1 j
  let Ws : (ι → ℕ) × ι → ℕ := fun z ↦ (∑ j ∈ Finset.univ.erase z.2, z.1 j) + 1
  have hW_meas : Measurable W :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst
  have hWs_meas : Measurable Ws := by
    have hrew : Ws = fun z ↦ (∑ j : ι, if z.2 = j then 0 else z.1 j) + 1 := by
      ext z; dsimp only [Ws]; congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if z.2 = j then 0 else z.1 j)
        (Finset.mem_univ z.2)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1.symm]
    rw [hrew]
    refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).add_const 1
    exact Measurable.ite ((measurableSet_singleton j).preimage measurable_snd) measurable_const
      ((measurable_pi_apply j).comp measurable_fst)
  have hW_map : P.map W = TauCeti.Probability.poissonBinomialMeasure p := by
    change P.map ((fun x : ι → ℕ ↦ ∑ j : ι, x j) ∘ Prod.fst) = _
    rw [← Measure.map_map (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
        measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul,
      TauCeti.Probability.map_sum_pi_bernoulliMeasure]
  have hWs_slice (i : ι) :
      μX.map (fun x : ι → ℕ ↦ (∑ j ∈ Finset.univ.erase i, x j) + 1) =
        (TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).map Nat.succ := by
    let Y : ι → (ι → ℕ) → ℕ := fun j x ↦ if j = i then 0 else x j
    have hY_indep : iIndepFun Y μX :=
      (iIndepFun_pi (μ := fun j : ι ↦ Ber((1 : ℕ), 0, p j)) (X := fun _ ↦ (id : ℕ → ℕ))
        fun _ ↦ aemeasurable_id).comp (fun j u ↦ if j = i then 0 else u)
        fun _ ↦ Measurable.of_discrete
    have hY_law : ∀ j : ι, HasLaw (Y j) Ber((1 : ℕ), 0, Function.update p i 0 j) μX := by
      intro j
      by_cases hji : j = i
      · subst hji
        refine ⟨(Measurable.of_discrete : Measurable (Y j)).aemeasurable, ?_⟩
        have hY0 : Y j = fun _ ↦ 0 := by ext x; simp [Y]
        rw [hY0, Measure.map_const, measure_univ, one_smul, Function.update_self]
        refine Measure.ext_of_singleton fun k ↦ ?_
        cases k with
        | zero => simp
        | succ m => simp
      · have hYj : Y j = fun x : ι → ℕ ↦ x j := by ext x; simp [Y, hji]
        rw [hYj, Function.update_of_ne hji]
        exact (measurePreserving_eval (fun k : ι ↦ Ber((1 : ℕ), 0, p k)) j).hasLaw
    have hsum_law := hY_indep.hasLaw_sum_poissonBinomialMeasure hY_law
    have hsum_eq : (fun x : ι → ℕ ↦ ∑ j ∈ Finset.univ.erase i, x j) =
        fun x : ι → ℕ ↦ ∑ j : ι, Y j x := by
      ext x
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Y j x) (Finset.mem_univ i)]
      simp only [Y, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [show (fun x : ι → ℕ ↦ (∑ j ∈ Finset.univ.erase i, x j) + 1) =
        Nat.succ ∘ fun x : ι → ℕ ↦ ∑ j ∈ Finset.univ.erase i, x j from rfl,
      ← Measure.map_map Measurable.of_discrete
        (Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ measurable_pi_apply j),
      hsum_eq, hsum_law.map_eq]
  have hWs_map : P.map Ws = natSizeBias (P.map W) := by
    rw [hW_map, natSizeBias_poissonBinomialMeasure hp]
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply hWs_meas (measurableSet_singleton k), ← lintegral_indicator_one
        (hWs_meas (measurableSet_singleton k)),
      show (Ws ⁻¹' {k}).indicator (1 : ((ι → ℕ) × ι) → ℝ≥0∞) =
        (({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) ∘ Ws) from by
          ext z; by_cases hz : Ws z = k <;> simp [hz],
      lintegral_prod_symm _ (Measurable.of_discrete.comp hWs_meas).aemeasurable]
    have hinner (i : ι) :
        ∫⁻ x : ι → ℕ, (({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) ∘ Ws) (x, i) ∂μX =
          ((TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)).map Nat.succ)
            {k} := by
      have hm : Measurable (fun x : ι → ℕ ↦ (∑ j ∈ Finset.univ.erase i, x j) + 1) :=
        (Finset.measurable_sum (Finset.univ.erase i) fun j _ ↦ measurable_pi_apply j).add_const 1
      have hind_eq : (fun x : ι → ℕ ↦ (({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) ∘ Ws) (x, i)) =
          ((fun x : ι → ℕ ↦ (∑ j ∈ Finset.univ.erase i, x j) + 1) ⁻¹' {k}).indicator
            (1 : (ι → ℕ) → ℝ≥0∞) := by
        ext x
        by_cases hx : (∑ j ∈ Finset.univ.erase i, x j) + 1 = k <;> simp [Ws, hx]
      rw [hind_eq, lintegral_indicator_one (hm (measurableSet_singleton k)),
        ← Measure.map_apply hm (measurableSet_singleton k), hWs_slice i]
    simp_rw [hinner]
    dsimp only [ν]
    rw [lintegral_finsetSum_measure, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac, _root_.smul_apply, smul_eq_mul]
  have hW_int : Integrable (fun z ↦ (W z : ℝ)) P := by
    rw [show (fun z ↦ (W z : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ W from rfl,
      ← integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW_meas.aemeasurable,
      hW_map]
    exact TauCeti.Probability.integrable_poissonBinomialMeasure _ p
  have hWs_int : Integrable (fun z ↦ (Ws z : ℝ)) P := by
    refine (hW_int.add (integrable_const (1 : ℝ))).mono'
      (Measurable.of_discrete.comp hWs_meas).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    dsimp only [W, Ws, Pi.add_apply]
    have hle : ∑ j ∈ Finset.univ.erase z.2, z.1 j ≤ ∑ j : ι, z.1 j :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset z.2 Finset.univ)
    exact_mod_cast Nat.add_le_add_right hle 1
  have hbound := wassersteinEDist_one_poissonMeasure_le_of_map_eq_natSizeBias
    hW_meas hWs_meas hW_int hWs_int hWs_map
  dsimp only at hbound
  have hW_mean : ∫ z, (W z : ℝ) ∂P = r := by
    rw [← integral_map hW_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable, hW_map]
    have h1 := integral_mul_poissonBinomialMeasure p (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1
  have hdiff_eq : ∀ z : (ι → ℕ) × ι,
      |(W z : ℝ) + 1 - (Ws z : ℝ)| = (z.1 z.2 : ℝ) := by
    intro ⟨x, i⟩
    dsimp only [W, Ws]
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
    push_cast
    rw [show (x i : ℝ) + (∑ j ∈ Finset.univ.erase i, (x j : ℝ)) + 1 -
        ((∑ j ∈ Finset.univ.erase i, (x j : ℝ)) + 1) = (x i : ℝ) by ring,
      abs_of_nonneg (Nat.cast_nonneg _)]
  have hdiff_int : Integrable (fun z : (ι → ℕ) × ι ↦ (z.1 z.2 : ℝ)) P := by
    have hrew : (fun z : (ι → ℕ) × ι ↦ (z.1 z.2 : ℝ)) =
        fun z ↦ ∑ i : ι, if z.2 = i then (z.1 i : ℝ) else 0 := by
      ext z; simp
    have hmeas_d : Measurable (fun z : (ι → ℕ) × ι ↦ (z.1 z.2 : ℝ)) := by
      rw [hrew]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact Measurable.ite ((measurableSet_singleton i).preimage measurable_snd)
        (measurable_from_nat.comp ((measurable_pi_apply i).comp measurable_fst)) measurable_const
    refine hW_int.mono' hmeas_d.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ z.2)
  have hdiff_mean : ∫ z, |(W z : ℝ) + 1 - (Ws z : ℝ)| ∂P = (∑ i : ι, (p i : ℝ) ^ 2) / r := by
    simp_rw [hdiff_eq]
    rw [integral_prod_symm _ hdiff_int]
    have hinner (i : ι) : ∫ x : ι → ℕ, (x i : ℝ) ∂μX = (p i : ℝ) := by
      have hmp := (measurePreserving_eval (fun j : ι ↦ Ber((1 : ℕ), 0, p j)) i).map_eq
      rw [← integral_map (measurable_pi_apply i).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable, hmp, integral_bernoulliMeasure]
      simp
    simp_rw [hinner]
    dsimp only [ν]
    rw [integral_finsetSum_measure (fun i _ ↦
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
    simp_rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (div_nonneg (p _).2.1 hp.le), smul_eq_mul]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hW_mean, hdiff_mean] at hbound
  have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hp.le
  rw [hcoe, hW_map] at hbound
  have hr_sqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hp
  have hr_sq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hp.le
  have hmul : Real.sqrt r * ((∑ i : ι, (p i : ℝ) ^ 2) / r) =
      (∑ i : ι, (p i : ℝ) ^ 2) / Real.sqrt r := by
    rw [mul_div_assoc', div_eq_div_iff hp.ne' hr_sqrt_pos.ne', mul_right_comm, hr_sq]; ring
  have hsimp : 3 * Real.sqrt r * ((∑ i : ι, (p i : ℝ) ^ 2) / r) =
      3 * (∑ i : ι, (p i : ℝ) ^ 2) / Real.sqrt r := by
    rw [mul_assoc, hmul, ← mul_div_assoc]
  exact hbound.trans_eq (congrArg ENNReal.ofReal hsimp)

private lemma wassersteinEDist_one_poissonBinomialMeasure_of_sum_eq_zero
    {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (h0 : ∑ i : ι, (p i : ℝ) = 0) :
    TauCeti.wassersteinEDist 1 (TauCeti.Probability.poissonBinomialMeasure p)
      (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal) = 0 := by
  classical
  have hp0 : ∀ i : ι, p i = 0 := fun i ↦ Subtype.ext <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (p j).2.1)).mp h0 i (Finset.mem_univ i)
  have hp_eq : p = 0 := funext hp0
  have hpb0 : TauCeti.Probability.poissonBinomialMeasure (0 : ι → unitInterval) =
      Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    cases k with
    | zero =>
      rw [TauCeti.Probability.poissonBinomialMeasure_singleton, Finset.powersetCard_zero,
        Finset.sum_singleton, TauCeti.Probability.poissonBinomialWeight_def]
      simp
    | succ m =>
      rw [TauCeti.Probability.poissonBinomialMeasure_singleton,
        Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem (by simp)]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨i, hi⟩ := Finset.card_pos.mp
        (by rw [(Finset.mem_powersetCard.mp hs).2]; exact Nat.succ_pos m)
      have hne : TauCeti.Probability.poissonBinomialWeight (0 : ι → unitInterval) s = 0 := by
        by_contra hnz
        exact ((TauCeti.Probability.poissonBinomialWeight_ne_zero_iff _ _).mp hnz).1 i hi rfl
      simp [hne]
  rw [hp_eq, hpb0]
  simp [TauCeti.Probability.poissonMeasure_zero, TauCeti.wassersteinEDist_self]

/-- **Barbour–Eagleson Poisson–Binomial TV and `W₁` Approximation Bounds**: for any finite family
of Bernoulli success probabilities `p : ι → unitInterval`, gives:
1. the Barbour–Eagleson total-variation error bound against `poissonMeasure (∑ i, p i).toNNReal`,
2. the `1`-Wasserstein approximation bound (both exact `0` at zero mean and
   `ENNReal.ofReal (3 * (∑ i, p i ^ 2) / √(∑ i, p i))` for positive mean), and
3. the homogeneous binomial `W₁` bound `ENNReal.ofReal (3 * √(|ι| * q) * q)` when `p` is constant
   equal to `q`. -/
theorem chenStein_poissonBinomial_tv_and_w1_bounds {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    (∀ A : Set ℕ,
      |(TauCeti.Probability.poissonBinomialMeasure p).real A -
          (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal).real A| ≤
        barbourEaglesonFactor (∑ i : ι, (p i : ℝ)) * ∑ i : ι, (p i : ℝ) ^ 2) ∧
    (∑ i : ι, (p i : ℝ) = 0 →
      TauCeti.wassersteinEDist 1 (TauCeti.Probability.poissonBinomialMeasure p)
        (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal) = 0) ∧
    (0 < ∑ i : ι, (p i : ℝ) →
      TauCeti.wassersteinEDist 1 (TauCeti.Probability.poissonBinomialMeasure p)
        (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal) ≤
        ENNReal.ofReal (3 * (∑ i : ι, (p i : ℝ) ^ 2) / Real.sqrt (∑ i : ι, (p i : ℝ)))) ∧
    (∀ q : unitInterval, p = (fun _ : ι ↦ q) →
      TauCeti.wassersteinEDist 1 (binomial (Fintype.card ι) q)
        (poissonMeasure ((Fintype.card ι : ℝ≥0) * unitInterval.toNNReal q)) ≤
        ENNReal.ofReal (3 * Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) * (q : ℝ))) := by
  refine ⟨fun A ↦ abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_barbourEagleson p A,
    fun h0 ↦ wassersteinEDist_one_poissonBinomialMeasure_of_sum_eq_zero p h0,
    fun hp ↦ wassersteinEDist_one_poissonBinomialMeasure_le p hp, fun q _ ↦ ?_⟩
  let p' : Fin (Fintype.card ι) → unitInterval := fun _ ↦ q
  have hconst := TauCeti.Probability.poissonBinomialMeasure_const (ι := Fin (Fintype.card ι)) q
  rw [Fintype.card_fin] at hconst
  have hsum1 : ∑ i : Fin (Fintype.card ι), (p' i : ℝ) = (Fintype.card ι : ℝ) * (q : ℝ) := by
    simp [p']
  have hsum2 : ∑ i : Fin (Fintype.card ι), (p' i : ℝ) ^ 2 =
      (Fintype.card ι : ℝ) * (q : ℝ) ^ 2 := by
    simp [p']
  have hr_nn : (∑ i : Fin (Fintype.card ι), (p' i : ℝ)).toNNReal =
      (Fintype.card ι : ℝ≥0) * unitInterval.toNNReal q := by
    ext
    rw [hsum1, Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg _) q.2.1)]
    simp [unitInterval.coe_toNNReal]
  rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) q.2.1) with hzero | hpos
  · have h0' : ∑ i : Fin (Fintype.card ι), (p' i : ℝ) = 0 := hsum1.trans hzero.symm
    have hw0 := wassersteinEDist_one_poissonBinomialMeasure_of_sum_eq_zero p' h0'
    rw [hconst, hr_nn] at hw0
    rw [hw0]
    exact bot_le
  · have hp' : 0 < ∑ i : Fin (Fintype.card ι), (p' i : ℝ) := hsum1.symm ▸ hpos
    have hw := wassersteinEDist_one_poissonBinomialMeasure_le p' hp'
    rw [hconst, hr_nn, hsum1, hsum2] at hw
    have hsq : Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) *
        Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) = (Fintype.card ι : ℝ) * (q : ℝ) :=
      Real.mul_self_sqrt hpos.le
    have hsqrt_ne : Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hpos).ne'
    have halg : 3 * ((Fintype.card ι : ℝ) * (q : ℝ) ^ 2) /
        Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) =
        3 * Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) * (q : ℝ) := by
      rw [div_eq_iff hsqrt_ne]
      calc 3 * ((Fintype.card ι : ℝ) * (q : ℝ) ^ 2)
        _ = 3 * ((Fintype.card ι : ℝ) * (q : ℝ)) * (q : ℝ) := by ring
        _ = 3 * (Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) *
              Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ))) * (q : ℝ) := by rw [hsq]
        _ = 3 * Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) * (q : ℝ) *
              Real.sqrt ((Fintype.card ι : ℝ) * (q : ℝ)) := by ring
    exact hw.trans_eq (congrArg ENNReal.ofReal halg)

end PoissonSteinBounds

/-! ### 3. Litmus 4 Positive Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

private lemma iSup_clamped_sub_half_norm_sq (φ : ℝ →ᵇ ℝ)
    (hφ : ∀ y : ℝ, φ y = max (-1 : ℝ) (min 1 y)) :
    (⨆ x : EuclideanSpace ℝ (Fin 2),
        (φ (x 0) : EReal) - (ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2) : EReal)) =
      ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · set t : ℝ := x 0
    have hnorm : t ^ 2 ≤ ‖x‖ ^ 2 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) x
      rw [Fin.sum_univ_two] at h
      have h0 : ‖x 0‖ ^ 2 = t ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg ‖x 1‖]
    have hI : ((ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2) : ℝ≥0∞) : EReal) =
        (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    rw [hI, ← EReal.coe_sub, EReal.coe_le_coe_iff, hφ t]
    by_cases ht1 : t ≤ 1
    · by_cases htm1 : -1 ≤ t
      · rw [min_eq_right ht1, max_eq_right htm1]
        nlinarith [sq_nonneg (t - 1)]
      · push Not at htm1
        rw [min_eq_right ht1, max_eq_left htm1.le]
        nlinarith [sq_nonneg ‖x‖]
    · push Not at ht1
      rw [min_eq_left ht1.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
      have ht_sq : 1 ≤ t ^ 2 := by nlinarith
      linarith
  · let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    refine le_trans (le_of_eq ?_) (le_iSup (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (φ (x 0) : EReal) - (ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2) : EReal)) x₀)
    have hx0 : x₀ 0 = 1 := rfl
    have hnorm : ‖x₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) x₀, Fin.sum_univ_two]
      simp [x₀]
    rw [hx0, hnorm]
    have hφ1 : φ 1 = 1 := by simp [hφ 1]
    rw [hφ1, mul_one, EReal.coe_ennreal_ofReal, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← EReal.coe_sub]
    norm_num

private lemma exp_neg_ode_and_linear_perturbed_ac :
    let b : ℝ → ℝ := fun x ↦ -x
    let φ₀ : C(unitInterval, ℝ) := ⟨fun t ↦ Real.exp (-(t : ℝ)), by fun_prop⟩
    let φ₁ : C(unitInterval, ℝ) := ⟨fun t ↦ 1 + (t : ℝ), by fun_prop⟩
    LipschitzWith 1 b ∧ Continuous b ∧
      (∀ t : unitInterval,
        φ₀ t = 1 + ∫ s in (0 : ℝ)..(t : ℝ), b (Set.IccExtend zero_le_one φ₀ s)) ∧
      (φ₁ 0 = 1 ∧ AbsolutelyContinuousOnInterval (Set.IccExtend zero_le_one φ₁) 0 1 ∧
        IntegrableOn (fun s ↦ (deriv (Set.IccExtend zero_le_one φ₁) s -
          b (Set.IccExtend zero_le_one φ₁ s)) ^ 2) (Icc 0 1) ∧
        (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (deriv (Set.IccExtend zero_le_one φ₁) s -
          b (Set.IccExtend zero_le_one φ₁ s)) ^ 2 = 19 / 6) := by
  intro b φ₀ φ₁
  have hLip : LipschitzWith 1 b := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show -x - -y = -(x - y) by ring, abs_neg]
  refine ⟨hLip, hLip.continuous, fun t ↦ ?_, by simp [φ₁], ?_, ?_, ?_⟩
  · have hcongr : ∫ s in (0 : ℝ)..(t : ℝ), b (Set.IccExtend zero_le_one φ₀ s) =
        ∫ s in (0 : ℝ)..(t : ℝ), -Real.exp (-s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs01 : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) t.2 hs
      rw [Set.IccExtend_of_mem zero_le_one φ₀ hs01]
      rfl
    have hftc : ∫ s in (0 : ℝ)..(t : ℝ), -Real.exp (-s) = Real.exp (-(t : ℝ)) - 1 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) (t : ℝ), HasDerivAt (fun r : ℝ ↦ Real.exp (-r))
          (-Real.exp (-s)) s := fun s _ ↦
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ -Real.exp (-s)).intervalIntegrable 0 (t : ℝ))]
      simp
    rw [hcongr, hftc]; simp [φ₀]
  · have hAC_lin : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ 1 + s) 0 1 :=
      (contDiffOn_const.add contDiffOn_id).absolutelyContinuousOnInterval
    refine hAC_lin.congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact (Set.IccExtend_of_mem zero_le_one φ₁ hs).symm
  · have hder_ae : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
        deriv (Set.IccExtend zero_le_one φ₁) s - b (Set.IccExtend zero_le_one φ₁ s) = s + 2 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with s hs0 hs1 hs
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), lt_of_le_of_ne hs.2 hs1⟩
      have hev : Set.IccExtend zero_le_one φ₁ =ᶠ[𝓝 s] fun r : ℝ ↦ 1 + r :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_oo) fun r hr ↦
          Set.IccExtend_of_mem zero_le_one φ₁ (Ioo_subset_Icc_self hr)
      have hderiv : deriv (Set.IccExtend zero_le_one φ₁) s = 1 := by
        rw [hev.deriv_eq]
        simp [((hasDerivAt_id' s).const_add 1).deriv]
      have hval : Set.IccExtend zero_le_one φ₁ s = 1 + s :=
        Set.IccExtend_of_mem zero_le_one φ₁ hs
      rw [hderiv, hval]; dsimp only [b]; ring
    have hint_lin : IntegrableOn (fun s : ℝ ↦ (s + 2) ^ 2) (Icc 0 1) :=
      (by fun_prop : Continuous fun s : ℝ ↦ (s + 2) ^ 2).integrableOn_Icc
    exact hint_lin.congr_fun_ae (hder_ae.mono fun s hs ↦ by dsimp only; rw [hs])
  · have hcongr : ∫ s in (0 : ℝ)..1,
        (deriv (Set.IccExtend zero_le_one φ₁) s - b (Set.IccExtend zero_le_one φ₁ s)) ^ 2 =
        ∫ s in (0 : ℝ)..1, (s + 2) ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [volume.ae_ne (1 : ℝ)] with s hs1 hs
      rw [uIoc_of_le zero_le_one] at hs
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      have hev : Set.IccExtend zero_le_one φ₁ =ᶠ[𝓝 s] fun r : ℝ ↦ 1 + r :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_oo) fun r hr ↦
          Set.IccExtend_of_mem zero_le_one φ₁ (Ioo_subset_Icc_self hr)
      have hderiv : deriv (Set.IccExtend zero_le_one φ₁) s = 1 := by
        rw [hev.deriv_eq]
        simp [((hasDerivAt_id' s).const_add 1).deriv]
      have hval : Set.IccExtend zero_le_one φ₁ s = 1 + s :=
        Set.IccExtend_of_mem zero_le_one φ₁ (Ioo_subset_Icc_self hs_oo)
      rw [hderiv, hval]; dsimp only [b]; ring
    have hftc : ∫ s in (0 : ℝ)..1, (s + 2) ^ 2 = 19 / 3 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ (r + 2) ^ 3 / 3) ((s + 2) ^ 2) s := fun s _ ↦
        ((((hasDerivAt_id' s).add_const 2).pow 3).div_const 3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ (s + 2) ^ 2).intervalIntegrable 0 1)]
      norm_num
    rw [hcongr, hftc]; norm_num

/-- Positive witness for Euclidean Gaussian LDP (`hasLDP_euclidean_gaussianReal_zero`) and the
Varadhan–Contraction identity (`tendsto_varadhan_pushforward_contraction`) on
`EuclideanSpace ℝ (Fin 2)` projected onto its first coordinate under the clamped potential
`y ↦ max (-1) (min 1 y)`, yielding limiting variational value `1 / 2`. -/
theorem exists_gaussian_ldp_varadhan_witness :
    ∃ (ε : ℕ → ℝ≥0) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)))
      (I_rate : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ) (φ : ℝ →ᵇ ℝ),
      (∀ n, ε n = ((n + 1 : ℝ≥0))⁻¹) ∧
      (∀ n, μ n = (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (ε n)).map (WithLp.toLp 2)) ∧
      (∀ x, I_rate x = ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2)) ∧
      (∀ x, f x = x 0) ∧
      (∀ y, φ y = max (-1 : ℝ) (min 1 y)) ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ᶠ n in atTop, 0 < ε n) ∧
      HasLDP atTop ε μ I_rate ∧ IsGoodRateFunction I_rate ∧ Continuous f ∧
      Tendsto (fun n ↦ ((ε n : ℝ) : EReal) *
        ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε n : ℝ))) ∂((μ n).map f)))
        atTop (𝓝 (⨆ x : EuclideanSpace ℝ (Fin 2), (φ (f x) : EReal) - (I_rate x : EReal))) ∧
      (⨆ x : EuclideanSpace ℝ (Fin 2), (φ (f x) : EReal) - (I_rate x : EReal)) =
        ((1 / 2 : ℝ) : EReal) := by
  let ε : ℕ → ℝ≥0 := fun n ↦ ⟨((n + 1 : ℕ) : ℝ)⁻¹, by positivity⟩
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (ε n)).map (WithLp.toLp 2)
  let I_rate : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0
  let φ : ℝ →ᵇ ℝ :=
    ⟨⟨fun y ↦ max (-1 : ℝ) (min 1 y), by fun_prop⟩, 2, fun x y ↦ by
      rw [Real.dist_eq]
      have h1 : ∀ z : ℝ, |max (-1 : ℝ) (min 1 z)| ≤ 1 := fun z ↦
        abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      linarith [abs_sub (max (-1 : ℝ) (min 1 x)) (max (-1 : ℝ) (min 1 y)), h1 x, h1 y]⟩
  have hε_eq : ∀ n, ε n = ((n + 1 : ℝ≥0))⁻¹ := fun n ↦ by ext; push_cast [ε]; rfl
  have ht_r : Tendsto (fun n : ℕ ↦ (ε n : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht_ε : Tendsto ε atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by simpa using ht_r)
  have hpos : ∀ᶠ n in atTop, 0 < ε n := Eventually.of_forall fun n ↦ by
    change (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹; positivity
  obtain ⟨hldp, hI⟩ := hasLDP_euclidean_gaussianReal_zero 2 ht_ε hpos
  have hf : Continuous f := by fun_prop
  have hvar := tendsto_varadhan_pushforward_contraction ht_ε hpos hldp hI hf
    φ.continuous φ.isBounded_range.bddAbove
  have hsup := iSup_clamped_sub_half_norm_sq φ (fun _ ↦ rfl)
  exact ⟨ε, μ, I_rate, f, φ, hε_eq, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    ht_ε, hpos, hldp, hI, hf, hvar, hsup⟩

/-- Positive witness for the unit-horizon Freidlin–Wentzell action functional `fwPathRate`:
for `b x = -x` starting at `x₀ = 1`, the deterministic ODE solution `t ↦ exp (-t)` achieves
action `0`, the perturbed `C¹` path `t ↦ 1 + t` has strictly positive finite action
`ENNReal.ofReal (19 / 6)`, and the zero path `φ₂ = 0` (`φ₂ 0 ≠ 1`) has action `⊤`. -/
theorem exists_fwPathRate_zero_and_pos_witness :
    ∃ (b : ℝ → ℝ) (x₀ : ℝ) (φ₀ φ₁ φ₂ : C(unitInterval, ℝ)),
      b = (fun x : ℝ ↦ -x) ∧
      x₀ = 1 ∧
      (∀ t : unitInterval, φ₀ t = Real.exp (-(t : ℝ))) ∧
      (∀ t : unitInterval, φ₁ t = 1 + (t : ℝ)) ∧
      φ₂ = 0 ∧
      LipschitzWith 1 b ∧
      fwPathRate b x₀ φ₀ = 0 ∧
      (0 < fwPathRate b x₀ φ₁ ∧ fwPathRate b x₀ φ₁ = ENNReal.ofReal (19 / 6) ∧
        fwPathRate b x₀ φ₁ ≠ ⊤) ∧
      (φ₂ 0 ≠ x₀ ∧ fwPathRate b x₀ φ₂ = ⊤) := by
  let b : ℝ → ℝ := fun x ↦ -x
  let φ₀ : C(unitInterval, ℝ) := ⟨fun t ↦ Real.exp (-(t : ℝ)), by fun_prop⟩
  let φ₁ : C(unitInterval, ℝ) := ⟨fun t ↦ 1 + (t : ℝ), by fun_prop⟩
  let φ₂ : C(unitInterval, ℝ) := 0
  obtain ⟨hLip, hb_cont, hode, hinit1, hAC1, hL2_1, hval1⟩ := exp_neg_ode_and_linear_perturbed_ac
  have hrate0 : fwPathRate b 1 φ₀ = 0 := (fwPathRate_eq_zero_iff hLip 1 φ₀).mpr hode
  have hrate1_eq : fwPathRate b 1 φ₁ = ENNReal.ofReal (19 / 6) := by
    rw [fwPathRate_eq_ofReal_half_integral_of_continuous hb_cont 1 φ₁ hinit1 hAC1 hL2_1, hval1]
  have hrate1_pos : 0 < fwPathRate b 1 φ₁ := by
    rw [hrate1_eq]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hrate1_ne_top : fwPathRate b 1 φ₁ ≠ ⊤ := by
    rw [hrate1_eq]
    exact ENNReal.ofReal_ne_top
  have hφ₂_ne : φ₂ 0 ≠ 1 := by simp [φ₂]
  have hrate2_top : fwPathRate b 1 φ₂ = ⊤ := by
    by_contra hne
    exact hφ₂_ne (fwPathRate_ne_top_implies hne).1
  exact ⟨b, 1, φ₀, φ₁, φ₂, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl, hLip, hrate0,
    ⟨hrate1_pos, hrate1_eq, hrate1_ne_top⟩, ⟨hφ₂_ne, hrate2_top⟩⟩

/-- Positive witness for Stein normal approximation (zero-bias coupling on Rademacher law and
i.i.d. Rademacher Berry–Esseen convergence to `gaussianReal 0 1` in `W₁` and Kolmogorov distance)
and Chen–Stein Poisson–Binomial TV and `W₁` approximation (`Binomial(n + 1, 1 / (n + 1))`
converging to `poissonMeasure 1`). -/
theorem exists_stein_normal_and_poisson_witness :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W Wstar : Ω → ℝ),
      P.map W = TauCeti.Probability.rademacherMeasure ∧
      NormalStein.IsZeroBiasOf W Wstar P ∧ ∫ u, W u ^ 2 ∂P = 1 ∧ Integrable Wstar P ∧
        TauCeti.wassersteinEDist 1 (P.map W) (gaussianReal 0 1) ≤
          ENNReal.ofReal (2 * ∫ u, |Wstar u - W u| ∂P) ∧
        ∀ u : ℝ, |cdf (P.map W) u - cdf (gaussianReal 0 1) u| ≤
          2 * Real.sqrt (2 * ∫ u, |Wstar u - W u| ∂P)) ∧
    (∃ (Ωₙ : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ωₙ n))
        (Pₙ : ∀ n, Measure (Ωₙ n)) (Xₙ : ∀ n, Fin (n + 1) → Ωₙ n → ℝ)
        (S : ℕ → Measure ℝ),
      (∀ n, IsProbabilityMeasure (Pₙ n)) ∧
      (∀ n, iIndepFun (Xₙ n) (Pₙ n)) ∧
      (∀ n i, HasLaw (Xₙ n i) TauCeti.Probability.rademacherMeasure (Pₙ n)) ∧
      (∀ n, S n = (Pₙ n).map (fun ω ↦
        (∑ i : Fin (n + 1), Xₙ n i ω) / Real.sqrt (n + 1 : ℕ))) ∧
      (∀ n, IsProbabilityMeasure (S n)) ∧
      (∀ n, TauCeti.wassersteinEDist 1 (S n) (gaussianReal 0 1) ≤
        ENNReal.ofReal (3 / Real.sqrt (n + 1 : ℕ))) ∧
      (∀ n u, |cdf (S n) u - cdf (gaussianReal 0 1) u| ≤
        2 * Real.sqrt (3 / Real.sqrt (n + 1 : ℕ))) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist 1 (S n) (gaussianReal 0 1))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ kolmogorovSmirnovDist (S n) (gaussianReal 0 1)) atTop (𝓝 0)) ∧
    (∃ (p : ℕ → unitInterval),
      (∀ n, ((n + 1 : ℕ) : ℝ) * (p n : ℝ) = 1) ∧
      (∀ n (A : Set ℕ),
        |(binomial (n + 1) (p n)).real A - (poissonMeasure 1).real A| ≤
          ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      (∀ n, TauCeti.wassersteinEDist 1 (binomial (n + 1) (p n)) (poissonMeasure 1) ≤
        ENNReal.ofReal (3 / ((n + 1 : ℕ) : ℝ))) ∧
      Tendsto (fun n ↦ TauCeti.wassersteinEDist 1
        (binomial (n + 1) (p n)) (poissonMeasure 1)) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
    have hμ_rad : μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
      dsimp only [μ]; rw [TauCeti.Probability.rademacherMeasure_eq]
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
        rw [one_div, ENNReal.coe_inv two_ne_zero]; rfl
      simp only [ENNReal.smul_def, hhalf]
    have hμ_2 : MemLp id 2 μ := by
      refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr ?_
      have hi : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
        TauCeti.Probability.integrable_pow_rademacherMeasure 2
      simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hi
    have hμ_m : ∫ x, x ∂μ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
    have hμ_var : ∫ x, x ^ 2 ∂μ = 1 := by
      rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]; norm_num
    have hμ_pos : 0 < ∫ x, x ^ 2 ∂μ := by rw [hμ_var]; exact zero_lt_one
    have _ : IsProbabilityMeasure (zeroBiasMeasure μ) :=
      isProbabilityMeasure_zeroBiasMeasure hμ_2 hμ_m hμ_pos
    let P : Measure (ℝ × ℝ) := μ.prod (zeroBiasMeasure μ)
    let W : ℝ × ℝ → ℝ := Prod.fst
    let Wstar : ℝ × ℝ → ℝ := Prod.snd
    have hzb_m : IsZeroBiasMeasure (P.map W) (P.map Wstar) := by
      rw [show P.map W = μ by simp [P, W, Measure.map_fst_prod],
        show P.map Wstar = zeroBiasMeasure μ by simp [P, Wstar, Measure.map_snd_prod]]
      exact isZeroBiasMeasure_zeroBiasMeasure hμ_2 hμ_m hμ_pos
    have hzb : NormalStein.IsZeroBiasOf W Wstar P := by
      rw [NormalStein.isZeroBiasOf_iff]
      refine ⟨inferInstance, measurable_fst, measurable_snd,
        (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp ?_,
        ?_, ?_, fun f hf hB ↦ ?_⟩
      · simpa [P, W, Measure.map_fst_prod] using hμ_2
      · change ∫ u : ℝ × ℝ, id (Prod.fst u) ∂P = 0
        rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id]
        simpa [P, Measure.map_fst_prod] using hμ_m
      · dsimp only [W]
        rw [← integral_map measurable_fst.aemeasurable
          (continuous_pow 2).aestronglyMeasurable]
        simpa [P, Measure.map_fst_prod] using hμ_pos
      · have hid := (isZeroBiasMeasure_iff.mp hzb_m).2.2.2.2.2 f hf hB
        have hmap1 : ∫ x, x * f x ∂(P.map W) = ∫ u, W u * f (W u) ∂P :=
          integral_map measurable_fst.aemeasurable
            (continuous_id.mul hf.continuous).aestronglyMeasurable
        have hmap2 : ∫ x, x ^ 2 ∂(P.map W) = ∫ u, W u ^ 2 ∂P :=
          integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable
        have hmap3 : ∫ y, deriv f y ∂(P.map Wstar) = ∫ u, deriv f (Wstar u) ∂P :=
          integral_map measurable_snd.aemeasurable (hf.continuous_deriv le_rfl).aestronglyMeasurable
        rwa [hmap1, hmap2, hmap3] at hid
    have hW_var : ∫ u, W u ^ 2 ∂P = 1 := by
      dsimp only [W]
      rw [← integral_map measurable_fst.aemeasurable (continuous_pow 2).aestronglyMeasurable]
      simpa [P, Measure.map_fst_prod] using hμ_var
    have hWs_int : Integrable Wstar P := by
      rw [show Wstar = id ∘ Prod.snd from rfl,
        ← integrable_map_measure aestronglyMeasurable_id measurable_snd.aemeasurable]
      simp only [P, Measure.map_snd_prod, measure_univ, one_smul]
      rw [hμ_rad, zeroBiasMeasure_rademacher]
      exact (continuousOn_id.integrableOn_Icc).smul_measure (ENNReal.inv_ne_top.mpr two_ne_zero)
    obtain ⟨_, _, hw_int⟩ := abs_cdf_sub_gaussianReal_le_of_isZeroBiasOf hzb hW_var
    obtain ⟨hw_ed, hcdf⟩ := hw_int hWs_int
    have hW_map : P.map W = μ := by simp [P, W, Measure.map_fst_prod]
    exact ⟨ℝ × ℝ, inferInstance, P, W, Wstar, hW_map, hzb, hW_var, hWs_int, hw_ed, hcdf⟩
  · let μ : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let Pn (n : ℕ) : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ μ
    let Xn (n : ℕ) : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun i x ↦ x i
    let S (n : ℕ) : Measure ℝ :=
      (Pn n).map (fun x ↦ (∑ i : Fin (n + 1), Xn n i x) / Real.sqrt (n + 1 : ℕ))
    have hμ_m : ∫ x, x ∂μ = 0 := TauCeti.Probability.integral_id_rademacherMeasure
    have hμ_3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ :=
      TauCeti.Probability.integrable_rademacherMeasure _
    have hμ_3_val : ∫ x, |x| ^ 3 ∂μ = 1 := by
      dsimp only [μ]
      rw [TauCeti.Probability.integral_rademacherMeasure]
      norm_num
    have hμ_var : (1 : ℝ) ^ 2 = ∫ x, x ^ 2 ∂μ := by
      rw [TauCeti.Probability.integral_pow_rademacherMeasure 2]; norm_num
    have hindep (n : ℕ) : iIndepFun (Xn n) (Pn n) :=
      iIndepFun_pi (μ := fun _ : Fin (n + 1) ↦ μ) (X := fun _ ↦ (id : ℝ → ℝ))
        fun _ ↦ aemeasurable_id
    have hlaw (n : ℕ) (i : Fin (n + 1)) : HasLaw (Xn n i) μ (Pn n) :=
      (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ) i).hasLaw
    have hbound (n : ℕ) := abs_cdf_sum_div_sub_gaussianReal_le_of_iid (Nat.succ_ne_zero n)
      (hindep n) (hlaw n) hμ_m hμ_3 zero_lt_one hμ_var
    have hS_eq (n : ℕ) :
        (Pn n).map (fun x ↦ (∑ i : Fin (n + 1), Xn n i x) / (1 * Real.sqrt (n.succ : ℕ))) =
          S n := by
      simp [S]
    have hprob (n : ℕ) : IsProbabilityMeasure (S n) :=
      ⟨by rw [Measure.map_apply ((Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_pi_apply i).div_const _) MeasurableSet.univ]; simp⟩
    have hw_ed (n : ℕ) :
        TauCeti.wassersteinEDist 1 (S n) (gaussianReal 0 1) ≤
          ENNReal.ofReal (3 / Real.sqrt (n + 1 : ℕ)) := by
      have hw := (hbound n).1
      rwa [hS_eq n, hμ_3_val, one_pow, one_mul, mul_one] at hw
    have hcdf_le (n : ℕ) (u : ℝ) :
        |cdf (S n) u - cdf (gaussianReal 0 1) u| ≤
          2 * Real.sqrt (3 / Real.sqrt (n + 1 : ℕ)) := by
      have hc := (hbound n).2 u
      rwa [hS_eq n, hμ_3_val, one_pow, one_mul, mul_one] at hc
    have ht_inv_sqrt : Tendsto (fun n : ℕ ↦ 3 / Real.sqrt (n + 1 : ℕ)) atTop (𝓝 0) := by
      have ht_sqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℕ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop ht_sqrt
    have ht_w1 : Tendsto (fun n ↦ TauCeti.wassersteinEDist 1 (S n) (gaussianReal 0 1))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_inv_sqrt)
        (fun _ ↦ bot_le) hw_ed
    have ht_ks : Tendsto (fun n ↦ kolmogorovSmirnovDist (S n) (gaussianReal 0 1)) atTop (𝓝 0) := by
      have hks_le (n : ℕ) :
          kolmogorovSmirnovDist (S n) (gaussianReal 0 1) ≤
            2 * Real.sqrt (3 / Real.sqrt (n + 1 : ℕ)) :=
        kolmogorovSmirnovDist_le_iff.mpr (hcdf_le n)
      have ht_rhs : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (3 / Real.sqrt (n + 1 : ℕ)))
          atTop (𝓝 0) := by
        simpa using
          (tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp ht_inv_sqrt))
      exact squeeze_zero (fun n ↦ kolmogorovSmirnovDist_nonneg (S n) (gaussianReal 0 1))
        hks_le ht_rhs
    exact ⟨fun n ↦ (Fin (n + 1) → ℝ), fun _ ↦ inferInstance, Pn, Xn, S,
      fun _ ↦ inferInstance, hindep, hlaw, fun _ ↦ rfl,
      hprob, hw_ed, hcdf_le, ht_w1, ht_ks⟩
  · let p : ℕ → unitInterval := fun n ↦
      ⟨((n + 1 : ℕ) : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _),
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)⟩
    have hp_mul (n : ℕ) : ((n + 1 : ℕ) : ℝ) * (p n : ℝ) = 1 :=
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hp_nn (n : ℕ) : ((n + 1 : ℕ) : ℝ≥0) * unitInterval.toNNReal (p n) = 1 := by
      ext; simpa [unitInterval.coe_toNNReal] using hp_mul n
    have htv (n : ℕ) (A : Set ℕ) :
        |(binomial (n + 1) (p n)).real A - (poissonMeasure 1).real A| ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hconst := TauCeti.Probability.poissonBinomialMeasure_const (ι := Fin (n + 1)) (p n)
      rw [Fintype.card_fin] at hconst
      have hbe := (chenStein_poissonBinomial_tv_and_w1_bounds (fun _ : Fin (n + 1) ↦ p n)).1 A
      rw [hconst] at hbe
      have hsum1 : ∑ _ : Fin (n + 1), (p n : ℝ) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact hp_mul n
      have hsum2 : ∑ _ : Fin (n + 1), (p n : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ)⁻¹ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [sq, ← mul_assoc, hp_mul n, one_mul]
      rw [hsum1, hsum2, Real.toNNReal_one] at hbe
      have hbe_le : barbourEaglesonFactor 1 * ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
        mul_le_of_le_one_left (by positivity) (barbourEaglesonFactor_le_one zero_lt_one)
      exact hbe.trans hbe_le
    have hw1 (n : ℕ) :
        TauCeti.wassersteinEDist 1 (binomial (n + 1) (p n)) (poissonMeasure 1) ≤
          ENNReal.ofReal (3 / ((n + 1 : ℕ) : ℝ)) := by
      have hw := (chenStein_poissonBinomial_tv_and_w1_bounds (fun _ : Fin (n + 1) ↦ p n)).2.2.2
        (p n) rfl
      rw [Fintype.card_fin, hp_nn n, hp_mul n, Real.sqrt_one, mul_one] at hw
      have hp_val : (p n : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := rfl
      rwa [hp_val, ← div_eq_mul_inv] at hw
    have ht_inv : Tendsto (fun n : ℕ ↦ 3 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have ht_w1 : Tendsto (fun n ↦ TauCeti.wassersteinEDist 1
        (binomial (n + 1) (p n)) (poissonMeasure 1)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_inv)
        (fun _ ↦ bot_le) hw1
    exact ⟨p, hp_mul, htv, hw1, ht_w1⟩

/-- **Sharpness Counterexamples Across LDP, Zero-Bias, and Chen–Stein**:
1. The standard Cauchy distribution `cauchyMeasure 0 1` has no finite exponential moment
   `∫ exp x ∂cauchyMeasure 0 1` (illustrating why Cramér/Varadhan exponential integrability fails);
2. The symmetric Rademacher distribution `TauCeti.Probability.rademacherMeasure` is not its own
   zero-bias distribution (`¬ NormalStein.IsZeroBiasOf id id rademacherMeasure`);
3. For every `p > 0`, `Ber(1, 0, p)` (equivalently `poissonBinomialMeasure (fun _ : Fin 1 ↦ p)`)
   fails `SatisfiesPoissonStein` at rate `p`. -/
theorem not_integrable_exp_cauchy_and_rademacher_zeroBias_sharpness :
    (¬ Integrable (fun x : ℝ ↦ Real.exp x) (cauchyMeasure 0 1)) ∧
    (¬ NormalStein.IsZeroBiasOf (id : ℝ → ℝ) (id : ℝ → ℝ)
      TauCeti.Probability.rademacherMeasure) ∧
    (∀ p : unitInterval, 0 < (p : ℝ) →
      ¬ SatisfiesPoissonStein (unitInterval.toNNReal p) Ber((1 : ℕ), 0, p) ∧
      ¬ SatisfiesPoissonStein (unitInterval.toNNReal p)
        (TauCeti.Probability.poissonBinomialMeasure (fun _ : Fin 1 ↦ p))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hint
    rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_cauchyPDF 0 1)
        (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)] at hint
    have hint_on : IntegrableOn (fun x : ℝ ↦ Real.exp x * (cauchyPDF 0 1 x).toReal)
        (Set.Ici (1 : ℝ)) volume := hint.integrableOn
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (12 * Real.pi)⁻¹) (Set.Ici (1 : ℝ)) volume := by
      refine hint_on.mono' continuous_const.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Eventually.of_forall fun x (hx : 1 ≤ x) ↦ ?_
      have hx0 : 0 ≤ x := zero_le_one.trans hx
      have hpdf_eq : (cauchyPDF 0 1 x).toReal = cauchyPDFReal 0 1 x :=
        ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero x).le
      have hexp_ge : x ^ 3 / 6 ≤ Real.exp x := by
        have hsum := Real.sum_le_exp_of_nonneg hx0 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        have h3 : x ^ 3 / ((Nat.factorial 3 : ℕ) : ℝ) = x ^ 3 / 6 := by
          norm_num [Nat.factorial]
        have h012 : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
        linarith
      have hden_le : (x - 0) ^ 2 + ((1 : ℝ≥0) : ℝ) ^ 2 ≤ 2 * x ^ 2 := by
        simp only [sub_zero, NNReal.coe_one, one_pow]; nlinarith
      have hpdf_ge : Real.pi⁻¹ * (2 * x ^ 2)⁻¹ ≤ cauchyPDFReal 0 1 x := by
        rw [cauchyPDFReal_def, NNReal.coe_one, mul_one]
        exact mul_le_mul_of_nonneg_left
          (inv_anti₀ (by positivity) hden_le) (inv_nonneg.mpr Real.pi_pos.le)
      have hprod_ge : (12 * Real.pi)⁻¹ ≤ Real.exp x * (cauchyPDF 0 1 x).toReal := by
        rw [hpdf_eq]
        calc (12 * Real.pi)⁻¹
          _ ≤ (12 * Real.pi)⁻¹ * x :=
              le_mul_of_one_le_right (by positivity) hx
          _ = (x ^ 3 / 6) * (Real.pi⁻¹ * (2 * x ^ 2)⁻¹) := by
              have hx_ne : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
              have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
              field_simp; norm_num
          _ ≤ Real.exp x * cauchyPDFReal 0 1 x :=
              mul_le_mul hexp_ge hpdf_ge (by positivity) (Real.exp_pos _).le
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (12 * Real.pi)⁻¹),
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)] using hprod_ge
    rcases (MeasureTheory.integrableOn_const_iff).mp hconst_int with hzero | hfin
    · exact absurd (eNorm_eq_zero.mp hzero)
        (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne'))
    · rw [Real.volume_Ici] at hfin
      exact lt_irrefl _ hfin
  · have hrad : TauCeti.Probability.rademacherMeasure =
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) := by
        rw [one_div, ENNReal.coe_inv two_ne_zero]; rfl
      simp only [ENNReal.smul_def, hhalf]
    rw [hrad]
    exact NormalStein.not_isZeroBiasOf_rademacher_self.2
  · intro p hp
    have hpb : TauCeti.Probability.poissonBinomialMeasure (fun _ : Fin 1 ↦ p) =
        Ber((1 : ℕ), 0, p) := by
      rw [TauCeti.Probability.poissonBinomialMeasure_const, Fintype.card_fin,
        binomial_one_eq_bernoulliMeasure]
    rw [hpb]
    exact ⟨not_satisfiesPoissonStein_bernoulliMeasure hp,
      not_satisfiesPoissonStein_bernoulliMeasure hp⟩

end WitnessesAndSharpness

end ProbabilityTheory

end
