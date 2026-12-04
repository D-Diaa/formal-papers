/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.RateDistortion.Waterfilling
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.MeasurableSpace.List

import PaperLib.InformationTheory.Entropy.Differential
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.InformationTheory.Coding.Kraft
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Countable Prefix-Free Kraft--Gibbs Bound and Gaussian Reverse Waterfilling Converse

This module develops information-theoretic converse bounds for countable prefix-free source
codes and parallel Gaussian reverse waterfilling, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Countable prefix-free Kraft--Gibbs bound**
   (`PaperLib.InformationTheory.shannonEntropy_div_log_two_le_expectedLength_of_isPrefixFree`):
   for any measurable prefix-free encoder $f : \Omega \to \{0,1\}^*$ on a probability space
   $(\Omega, \mu)$ with integrable codeword length,
   $\frac{1}{\ln 2} \sum_{w \in \{0,1\}^*} \mathrm{negMulLog}(\mu(f^{-1}(\{w\}))) \le
   \mathbb{E}_\mu[\ell(f)]$.
2. **Product KL marginal superadditivity for bounded densities**
   (`PaperLib.InformationTheory.sum_klDiv_marginal_le_of_bounded_density`): for any bounded
   nonnegative probability density $\rho$ against a product probability measure
   $\bigotimes_{i=0}^{n-1} \mu_i$, the sum of coordinate marginal KL divergences against $\mu_i$
   is bounded above by $\int \rho \ln \rho \, d(\bigotimes_{i=0}^{n-1} \mu_i)$.
3. **Univariate Gaussian KL lower bound**
   (`PaperLib.InformationTheory.half_log_div_le_klDiv_gaussianReal`): for any probability measure
   $Q$ with bounded density $g$ against $\mathcal{N}(0, v)$ ($v > 0$) and any reconstruction point
   $m \in \mathbb{R}$, the squared-error distortion $d = \mathbb{E}_Q[(X - m)^2]$ is strictly
   positive and satisfies
   $\frac{1}{2} \ln(v / d) + \frac{\mathbb{E}_Q[X^2] - v}{2v} \le
   \int g \ln g \, d\mathcal{N}(0, v)$.
4. **Parallel Gaussian reverse waterfilling converse**
   (`PaperLib.InformationTheory.waterfilling_converse_pi_gaussianReal` and
   `PaperLib.InformationTheory.waterfilling_converse_pi_gaussianReal_lintegral`): for any
   measurable prefix-free encoder $f : \mathbb{R}^n \to \{0,1\}^*$ and decoder
   $g : \{0,1\}^* \to \mathbb{R}^n$ on $W \sim \mathcal{N}(0, \sigma^2 I_n)$ achieving weighted
   mean-squared distortion at most $D$, the per-coordinate expected codeword length is at least
   $R_{\mathrm{WF}}(\sigma^2, D, \lambda)$.

## Main results

* `PaperLib.InformationTheory.shannonEntropy_div_log_two_le_expectedLength_of_isPrefixFree`:
  Kraft--Gibbs lower bound relating countable prefix-free expected length to Shannon entropy.
* `PaperLib.InformationTheory.sum_klDiv_marginal_le_of_bounded_density`:
  marginal KL superadditivity for bounded probability densities on product spaces.
* `PaperLib.InformationTheory.half_log_div_le_klDiv_gaussianReal`:
  univariate Gaussian maximum-entropy lower bound on KL divergence for bounded densities.
* `PaperLib.InformationTheory.waterfilling_converse_pi_gaussianReal`:
  operational reverse waterfilling converse under Bochner-integrable coordinate errors.
* `PaperLib.InformationTheory.waterfilling_converse_pi_gaussianReal_lintegral`:
  equivalent `lintegral` reverse waterfilling converse requiring no a priori Bochner
  integrability assumption on the decoder errors.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, Ch. 5 (§§5.3–5.4), Ch. 8 (§8.6), and Ch. 10 (§§10.3.2–10.3.3),
  doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and P. C. Shields, *Information Theory and Statistics: A Tutorial*,
  Now Publishers, 2004, doi:10.1561/9781933019543.

## Tags

Kraft-Gibbs inequality, prefix-free code, rate-distortion theory, reverse waterfilling,
Gaussian source, Kullback-Leibler divergence
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal BigOperators

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Fiber-partition summation helpers -/

section FiberPartition

private lemma hasSum_setIntegral_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    {μ : Measure Ω} {f : Ω → α} (hf : Measurable f)
    {φ : Ω → ℝ} (hφ : Integrable φ μ) :
    HasSum (fun a : α ↦ ∫ ω in f ⁻¹' {a}, φ ω ∂μ) (∫ ω, φ ω ∂μ) := by
  have hm : ∀ a : α, MeasurableSet (f ⁻¹' {a}) := fun a ↦ hf (measurableSet_singleton a)
  have hd : Pairwise fun a₁ a₂ : α ↦ Disjoint (f ⁻¹' {a₁}) (f ⁻¹' {a₂}) :=
    fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hu : (⋃ a : α, f ⁻¹' {a}) = Set.univ := Set.ext fun ω ↦ by simp
  have hs := MeasureTheory.hasSum_integral_iUnion (μ := μ) hm hd (by rw [hu]; exact hφ.integrableOn)
  rwa [hu, setIntegral_univ] at hs

private lemma hasSum_measureReal_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → α} (hf : Measurable f) :
    HasSum (fun a : α ↦ μ.real (f ⁻¹' {a})) 1 := by
  have hs := hasSum_setIntegral_preimage_singleton hf (integrable_const (1 : ℝ) : Integrable _ μ)
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hs
  refine hs.congr_fun fun a ↦ ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

private lemma hasSum_measureReal_mul_preimage_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (μ : Measure Ω) {f : Ω → α} (hf : Measurable f)
    (ψ : α → ℝ) (hψ : Integrable (fun ω ↦ ψ (f ω)) μ) :
    HasSum (fun a : α ↦ μ.real (f ⁻¹' {a}) * ψ a) (∫ ω, ψ (f ω) ∂μ) := by
  refine (hasSum_setIntegral_preimage_singleton hf hψ).congr_fun fun a ↦ ?_
  have hcongr : Set.EqOn (fun ω ↦ ψ (f ω)) (fun _ ↦ ψ a) (f ⁻¹' {a}) := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    exact congrArg ψ hω
  rw [setIntegral_congr_fun (hf (measurableSet_singleton a)) hcongr, setIntegral_const, smul_eq_mul]

end FiberPartition

/-! ### Countable prefix-free Kraft--Gibbs bound -/

section PrefixFreeKraftGibbs

private lemma pointwise_kraft_gibbs {k : ℕ} {p q : ℝ} (hp_nn : 0 ≤ p) (hq_pos : 0 < q)
    (hle : q = (1 / 2 : ℝ) ^ k) :
    Real.negMulLog p ≤ p * (k : ℝ) * Real.log 2 + q - p := by
  rcases eq_or_lt_of_le hp_nn with rfl | hp_pos
  · simp [hq_pos.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp_pos.ne', Real.log_div hq_pos.ne' hp_pos.ne',
      hle, Real.log_pow, one_div, Real.log_inv] at hmul
    rw [Real.negMulLog]
    linarith

/-- **Countable prefix-free Kraft--Gibbs bound**: for any measurable prefix-free encoder
$f : \Omega \to \{0,1\}^*$ on a probability space $(\Omega, \mu)$ with integrable codeword length,
$\sum_{w \in \{0,1\}^*} \mathrm{negMulLog}(\mu(f^{-1}(\{w\})))$ is summable and
$\frac{1}{\ln 2} \sum_{w \in \{0,1\}^*} \mathrm{negMulLog}(\mu(f^{-1}(\{w\}))) \le
\int_\Omega \ell(f(\omega)) \, d\mu(\omega)$. -/
theorem shannonEntropy_div_log_two_le_expectedLength_of_isPrefixFree
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → List Bool} (hf : Measurable f) (hpf : IsPrefixFree (Set.range f))
    (hint : Integrable (fun ω ↦ ((f ω).length : ℝ)) μ) :
    Summable (fun w : List Bool ↦ Real.negMulLog (μ.real (f ⁻¹' {w}))) ∧
      (∑' w : List Bool, Real.negMulLog (μ.real (f ⁻¹' {w}))) / Real.log 2 ≤
        ∫ ω, ((f ω).length : ℝ) ∂μ := by
  classical
  -- Step 1: express total probability and expected codeword length as sums over codewords.
  let p : List Bool → ℝ := fun w ↦ μ.real (f ⁻¹' {w})
  have hp_hasSum : HasSum p 1 := hasSum_measureReal_preimage_singleton μ hf
  have hlen_hasSum :
      HasSum (fun w : List Bool ↦ p w * (w.length : ℝ)) (∫ ω, ((f ω).length : ℝ) ∂μ) :=
    hasSum_measureReal_mul_preimage_singleton μ hf (fun w : List Bool ↦ (w.length : ℝ)) hint
  -- Step 2: form the Kraft sub-probability majorant `q(w) = 2^{-ℓ(w)}` on `range f`.
  let S : Set (List Bool) := Set.range f
  let q : List Bool → ℝ := S.indicator (fun w : List Bool ↦ (1 / 2 : ℝ) ^ w.length)
  have hkraft_sum : Summable (fun w : S ↦ (1 / 2 : ℝ) ^ (w : List Bool).length) := by
    simpa [Fintype.card_bool] using hpf.summable_one_div_card_pow_length
  have hkraft_le : ∑' w : S, (1 / 2 : ℝ) ^ (w : List Bool).length ≤ 1 := by
    simpa [Fintype.card_bool] using hpf.tsum_one_div_card_pow_length_le_one
  have hq_sum : Summable q :=
    (summable_subtype_iff_indicator (s := S) (f := fun w : List Bool ↦ (1 / 2 : ℝ) ^ w.length)).mp
      hkraft_sum
  have hq_tsum_le : ∑' w : List Bool, q w ≤ 1 := by
    rw [← tsum_subtype S (fun w : List Bool ↦ (1 / 2 : ℝ) ^ w.length)]
    exact hkraft_le
  -- Step 3: apply the pointwise Gibbs bound and sum over all binary words.
  have hpt : ∀ w : List Bool,
      Real.negMulLog (p w) ≤ p w * (w.length : ℝ) * Real.log 2 + q w - p w := by
    intro w
    by_cases hw : w ∈ S
    · have hq_eq : q w = (1 / 2 : ℝ) ^ w.length := Set.indicator_of_mem hw _
      have hq_pos : 0 < q w := by rw [hq_eq]; positivity
      exact pointwise_kraft_gibbs measureReal_nonneg hq_pos hq_eq
    · have hA_empty : f ⁻¹' {w} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hw ⟨ω, hω⟩
      have hp0 : p w = 0 := by simp [p, hA_empty]
      have hq0 : q w = 0 := Set.indicator_of_notMem hw _
      simp [hp0, hq0]
  have hrhs_sum :
      Summable (fun w : List Bool ↦ p w * (w.length : ℝ) * Real.log 2 + q w - p w) :=
    ((hlen_hasSum.summable.mul_right (Real.log 2)).add hq_sum).sub hp_hasSum.summable
  have hnml_sum : Summable (fun w : List Bool ↦ Real.negMulLog (p w)) :=
    Summable.of_nonneg_of_le
      (fun w ↦ Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one)
      hpt hrhs_sum
  refine ⟨hnml_sum, ?_⟩
  have htsum_le := hnml_sum.tsum_le_tsum hpt hrhs_sum
  rw [((hlen_hasSum.summable.mul_right (Real.log 2)).add hq_sum).tsum_sub hp_hasSum.summable,
    (hlen_hasSum.summable.mul_right (Real.log 2)).tsum_add hq_sum,
    hlen_hasSum.summable.tsum_mul_right, hlen_hasSum.tsum_eq, hp_hasSum.tsum_eq] at htsum_le
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith

end PrefixFreeKraftGibbs

/-! ### Bounded probability densities and product KL superadditivity -/

section BoundedDensityKL

private lemma bounded_mul_log_integrable
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {C : ℝ} (hg_bdd : ∀ x, g x ≤ C) :
    Integrable (fun x ↦ g x * Real.log (g x)) ν := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun u : ℝ ↦ u * Real.log u) Real.continuous_mul_log.continuousOn
  refine Integrable.of_bound
    (Real.continuous_mul_log.measurable.comp hg_meas).aestronglyMeasurable M ?_
  exact ae_of_all _ fun x ↦ hM (g x) ⟨hg_nn x, (hg_bdd x).trans (le_max_left C 0)⟩

private lemma withDensity_bounded_prob_props
    {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {g : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {C : ℝ} (hg_bdd : ∀ x, g x ≤ C) (hg_int : ∫ x, g x ∂ν = 1) :
    let Q := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
    IsProbabilityMeasure Q ∧ Q ≪ ν ∧
      Integrable (fun x ↦ g x * Real.log (g x)) ν ∧
      0 ≤ ∫ x, g x * Real.log (g x) ∂ν ∧
      klDiv Q ν = ENNReal.ofReal (∫ x, g x * Real.log (g x) ∂ν) ∧
      (klDiv Q ν).toReal = ∫ x, g x * Real.log (g x) ∂ν := by
  intro Q
  have hg_int_nu : Integrable g ν :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max C 0) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]
      exact (hg_bdd x).trans (le_max_left C 0))
  have hQ_univ : Q Set.univ = 1 := by
    change (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int_nu (ae_of_all _ hg_nn), hg_int,
      ENNReal.ofReal_one]
  have hQ_prob : IsProbabilityMeasure Q := ⟨hQ_univ⟩
  have hQ_ac : Q ≪ ν := withDensity_absolutelyContinuous _ _
  have hrn : Q.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity ν hg_meas.ennreal_ofReal
  have hrn_toReal : (fun x ↦ (Q.rnDeriv ν x).toReal) =ᵐ[ν] g :=
    hrn.mono fun x hx ↦ by simp [hx, ENNReal.toReal_ofReal (hg_nn x)]
  have hmul_log_int : Integrable (fun x ↦ g x * Real.log (g x)) ν :=
    bounded_mul_log_integrable ν hg_meas hg_nn hg_bdd
  have hrn_mul_log_ae :
      (fun x ↦ (Q.rnDeriv ν x).toReal * Real.log (Q.rnDeriv ν x).toReal) =ᵐ[ν]
        fun x ↦ g x * Real.log (g x) :=
    hrn_toReal.mono fun x hx ↦ by simp [hx]
  have hllr_int : Integrable (llr Q ν) Q :=
    (integrable_rnDeriv_mul_log_iff hQ_ac).mp (hmul_log_int.congr hrn_mul_log_ae.symm)
  have hint_eq : ∫ x, llr Q ν x ∂Q + ν.real Set.univ - Q.real Set.univ =
      ∫ x, g x * Real.log (g x) ∂ν := by
    rw [← integral_rnDeriv_mul_log hQ_ac, integral_congr_ae hrn_mul_log_ae,
      probReal_univ, probReal_univ]
    ring
  have hnonneg : 0 ≤ ∫ x, g x * Real.log (g x) ∂ν := by
    rw [← hint_eq]
    exact integral_llr_add_sub_measure_univ_nonneg hQ_ac hllr_int
  have hkl : klDiv Q ν = ENNReal.ofReal (∫ x, g x * Real.log (g x) ∂ν) := by
    rw [klDiv_of_ac_of_integrable hQ_ac hllr_int, hint_eq]
  refine ⟨hQ_prob, hQ_ac, hmul_log_int, hnonneg, hkl, ?_⟩
  rw [hkl, ENNReal.toReal_ofReal hnonneg]

/-- **Superadditivity of KL divergence on product probability measures** for bounded densities:
if $\rho : \mathbb{R}^n \to [0, C]$ integrates to $1$ against $\bigotimes_{i=0}^{n-1} \mu_i$, then
$P = \rho \, d(\bigotimes_{i=0}^{n-1} \mu_i)$ is a probability measure and
$\sum_{i=0}^{n-1} D_{\mathrm{KL}}(P_i \Vert \mu_i) \le
\int \rho \ln \rho \, d(\bigotimes_{i=0}^{n-1} \mu_i)$. -/
theorem sum_klDiv_marginal_le_of_bounded_density
    {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {ρ : (Fin n → ℝ) → ℝ} (hρ_meas : Measurable ρ) (hρ_nn : ∀ x, 0 ≤ ρ x)
    {C : ℝ} (hρ_bdd : ∀ x, ρ x ≤ C) (hρ_int : ∫ x, ρ x ∂(Measure.pi μ) = 1) :
    let P : Measure (Fin n → ℝ) := (Measure.pi μ).withDensity (fun x ↦ ENNReal.ofReal (ρ x))
    IsProbabilityMeasure P ∧
      ∑ i : Fin n, (klDiv (P.map (fun x ↦ x i)) (μ i)).toReal ≤
        ∫ x, ρ x * Real.log (ρ x) ∂(Measure.pi μ) := by
  intro P
  obtain ⟨hP_prob, _, _, _, hkl_eq, hkl_toReal⟩ :=
    withDensity_bounded_prob_props (Measure.pi μ) hρ_meas hρ_nn hρ_bdd hρ_int
  refine ⟨hP_prob, ?_⟩
  have hpi_le : ∑ i : Fin n, klDiv (P.map (fun x ↦ x i)) (μ i) ≤ klDiv P (Measure.pi μ) :=
    sum_klDiv_eval_le_klDiv_pi P μ
  have hkl_ne_top : klDiv P (Measure.pi μ) ≠ ∞ := by
    rw [hkl_eq]
    exact ENNReal.ofReal_ne_top
  have hsum_ne_top : ∑ i : Fin n, klDiv (P.map (fun x ↦ x i)) (μ i) ≠ ∞ :=
    ne_top_of_le_ne_top hkl_ne_top hpi_le
  have hterm_ne_top : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      klDiv (P.map (fun x ↦ x i)) (μ i) ≠ ∞ := fun i hi ↦
    ne_top_of_le_ne_top hsum_ne_top
      (Finset.single_le_sum (f := fun j : Fin n ↦ klDiv (P.map (fun x ↦ x j)) (μ j))
        (fun _ _ ↦ bot_le) hi)
  rw [← ENNReal.toReal_sum hterm_ne_top, ← hkl_toReal]
  exact ENNReal.toReal_mono hkl_ne_top hpi_le

end BoundedDensityKL

/-! ### Univariate Gaussian KL lower bound -/

section UnivariateGaussianKL

private lemma memLp_two_withDensity_of_bounded
    (ν : Measure ℝ) (hν2 : MemLp id 2 ν)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {C : ℝ} (hg_bdd : ∀ x, g x ≤ C) :
    MemLp id 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  have hint_sq : Integrable (fun x : ℝ ↦ (g x) • (x ^ 2)) ν := by
    refine (hν2.integrable_sq.const_mul (max C 0)).mono'
      (hg_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (hg_nn x), Real.norm_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_right ((hg_bdd x).trans (le_max_left C 0)) (sq_nonneg x)
  have hQ_sq : Integrable (fun x : ℝ ↦ x ^ 2) (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [integrable_withDensity_iff_integrable_smul' hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_sq.congr (ae_of_all _ fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hg_nn x)]
  exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hQ_sq

/-- **Univariate Gaussian KL lower bound**: for any $v > 0$, any bounded probability density $g$
against $\mathcal{N}(0, v)$, and any $m \in \mathbb{R}$, letting
$Q = \mathcal{N}(0, v).\mathrm{withDensity}(\mathrm{ofReal} \circ g)$, we have
$0 \le \int g \ln g \, d\mathcal{N}(0, v)$, $0 < \int (x - m)^2 \, dQ$, and
$\frac{1}{2} \ln\bigl(\frac{v}{\int (x - m)^2 \, dQ}\bigr) + \frac{\int x^2 \, dQ - v}{2v} \le
\int g \ln g \, d\mathcal{N}(0, v)$. -/
theorem half_log_div_le_klDiv_gaussianReal
    {v : ℝ} (hv : 0 < v) {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {C : ℝ} (hg_bdd : ∀ x, g x ≤ C) (hg_int : ∫ x, g x ∂(gaussianReal 0 v.toNNReal) = 1)
    (m : ℝ) :
    let Q := (gaussianReal 0 v.toNNReal).withDensity (fun x ↦ ENNReal.ofReal (g x))
    0 ≤ ∫ x, g x * Real.log (g x) ∂(gaussianReal 0 v.toNNReal) ∧
      0 < ∫ x, (x - m) ^ 2 ∂Q ∧
      2⁻¹ * Real.log (v / ∫ x, (x - m) ^ 2 ∂Q) + (∫ x, x ^ 2 ∂Q - v) / (2 * v) ≤
        ∫ x, g x * Real.log (g x) ∂(gaussianReal 0 v.toNNReal) := by
  intro Q
  -- Step 1: establish finite second moment, nonnegativity of KL, and positivity of MSE `d`.
  set ν : Measure ℝ := gaussianReal 0 v.toNNReal
  have hv_nn : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal v hv.le
  obtain ⟨hQ_prob, hQ_ac, _, hnonneg, hkl_eq, _⟩ :=
    withDensity_bounded_prob_props ν hg_meas hg_nn hg_bdd hg_int
  have hQ2 : MemLp id 2 Q :=
    memLp_two_withDensity_of_bounded ν (memLp_id_gaussianReal 2) hg_meas hg_nn hg_bdd
  have hQ_ac_vol : Q ≪ (volume : Measure ℝ) :=
    hQ_ac.trans (gaussianReal_absolutelyContinuous 0 hv_nn)
  have hvar_pos : 0 < Var[id; Q] := by
    refine lt_of_le_of_ne (variance_nonneg id Q) (fun hvar0 ↦ ?_)
    have hdirac := eq_dirac_of_variance_id_eq_zero hQ2 hvar0.symm
    set x₀ := ∫ x, x ∂Q
    have h1 : Q {x₀} = 1 := by
      rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton x₀)]
      simp
    have h0 : Q {x₀} = 0 := hQ_ac_vol volume_singleton
    exact one_ne_zero (h1.symm.trans h0)
  have hbias := integral_sub_sq_eq_variance_add_sq hQ2 m
  set d : ℝ := ∫ x, (x - m) ^ 2 ∂Q
  have hvar_le_d : Var[id; Q] ≤ d := by
    have hsq : 0 ≤ ((∫ x, x ∂Q) - m) ^ 2 := sq_nonneg _
    linarith
  have hd_pos : 0 < d := lt_of_lt_of_le hvar_pos hvar_le_d
  refine ⟨hnonneg, hd_pos, ?_⟩
  -- Step 2: combine the KL-to-differential-entropy bridge with Gaussian maximum entropy.
  have hbridge := klDiv_gaussianReal_eq_neg_diffEntropy_add hQ2 0 hv_nn
  have hmaxent := diffEntropy_le_of_variance_le hQ2 hd_pos hvar_le_d
  have hkl_coe : (klDiv Q ν : EReal) = ((∫ x, g x * Real.log (g x) ∂ν : ℝ) : EReal) := by
    rw [hkl_eq, EReal.coe_ennreal_ofReal, max_eq_left hnonneg]
  rw [hkl_coe, hv_coe] at hbridge
  simp only [sub_zero] at hbridge
  set B : ℝ := (2 * v)⁻¹ * ∫ x, x ^ 2 ∂Q + 2⁻¹ * Real.log (2 * Real.pi * v)
  have hneg_ent : -((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * d) : ℝ) : EReal) ≤
      -diffEntropy Q := EReal.neg_le_neg_iff.mpr hmaxent
  have hsum_ereal := add_le_add_right hneg_ent (B : EReal)
  nth_rw 2 [add_comm] at hsum_ereal
  rw [← hbridge, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsum_ereal
  rw [add_comm] at hsum_ereal
  have hlog_id :
      -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * d)) + B =
        2⁻¹ * Real.log (v / d) + (∫ x, x ^ 2 ∂Q - v) / (2 * v) := by
    have hpi_d : 0 < 2 * Real.pi * d := by positivity
    have hpi_v : 0 < 2 * Real.pi * v := by positivity
    rw [show 2 * Real.pi * Real.exp 1 * d = (2 * Real.pi * d) * Real.exp 1 by ring,
      Real.log_mul hpi_d.ne' (Real.exp_pos 1).ne', Real.log_exp,
      show v / d = (2 * Real.pi * v) / (2 * Real.pi * d) by field_simp [Real.pi_ne_zero],
      Real.log_div hpi_v.ne' hpi_d.ne']
    dsimp only [B]
    field_simp [hv.ne']
    ring
  exact hlog_id ▸ hsum_ereal

end UnivariateGaussianKL

/-! ### Parallel Gaussian reverse waterfilling converse -/

section WaterfillingConverse

private lemma half_log_max_one_eq_max_zero {u : ℝ} (hu : 0 < u) :
    2⁻¹ * Real.log (max 1 u) = max 0 (2⁻¹ * Real.log u) := by
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [max_eq_left hu1, Real.log_one, mul_zero,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hu.le hu1))]
  · rw [max_eq_right hu1.le,
      max_eq_right (mul_nonneg (by norm_num) (Real.log_nonneg hu1.le))]

private def condSliceDensity {n : ℕ} (P : Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → List Bool) (s : List Bool) (w : Fin n → ℝ) : ℝ :=
  if f w = s then (P.real (f ⁻¹' {s}))⁻¹ else 0

private def condSliceMeasure {n : ℕ} (P : Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → List Bool) (s : List Bool) : Measure (Fin n → ℝ) :=
  P.withDensity (fun w ↦ ENNReal.ofReal (condSliceDensity P f s w))

private def condMarginalKL {n : ℕ} (ν : Measure ℝ)
    (f : (Fin n → ℝ) → List Bool) (i : Fin n) (s : List Bool) : ℝ :=
  let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
  if 0 < P.real (f ⁻¹' {s}) then
    (klDiv ((condSliceMeasure P f s).map (fun w ↦ w i)) ν).toReal
  else 0

private lemma condSliceDensity_props {n : ℕ} (P : Measure (Fin n → ℝ))
    {f : (Fin n → ℝ) → List Bool} (hf : Measurable f) {s : List Bool}
    (hps : 0 < P.real (f ⁻¹' {s})) :
    condSliceDensity P f s = (f ⁻¹' {s}).indicator (fun _ ↦ (P.real (f ⁻¹' {s}))⁻¹) ∧
      Measurable (condSliceDensity P f s) ∧
      (∀ w, 0 ≤ condSliceDensity P f s w) ∧
      (∀ w, condSliceDensity P f s w ≤ (P.real (f ⁻¹' {s}))⁻¹) ∧
      ∫ w, condSliceDensity P f s w ∂P = 1 := by
  have hAm : MeasurableSet (f ⁻¹' {s}) := hf (measurableSet_singleton s)
  have hρ_ind :
      condSliceDensity P f s = (f ⁻¹' {s}).indicator (fun _ ↦ (P.real (f ⁻¹' {s}))⁻¹) :=
    funext fun w ↦ by by_cases hw : f w = s <;> simp [condSliceDensity, hw]
  refine ⟨hρ_ind, hρ_ind ▸ measurable_const.indicator hAm, ?_, ?_, ?_⟩
  · exact fun w ↦ by by_cases hw : f w = s <;> simp [condSliceDensity, hw, hps.le]
  · exact fun w ↦ by by_cases hw : f w = s <;> simp [condSliceDensity, hw, hps.le]
  · rw [hρ_ind, integral_indicator hAm, setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hps.ne'

private lemma integral_condSliceMeasure_map_eval {n : ℕ} (P : Measure (Fin n → ℝ))
    {f : (Fin n → ℝ) → List Bool} (hf : Measurable f) {s : List Bool}
    (hps : 0 < P.real (f ⁻¹' {s})) (i : Fin n) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    P.real (f ⁻¹' {s}) * ∫ x, φ x ∂((condSliceMeasure P f s).map fun w ↦ w i) =
      ∫ w in f ⁻¹' {s}, φ (w i) ∂P := by
  obtain ⟨hρ_ind, hρ_meas, hρ_nn, _, _⟩ := condSliceDensity_props P hf hps
  rw [integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable]
  let ρ_nn : (Fin n → ℝ) → ℝ≥0 := fun w ↦ (condSliceDensity P f s w).toNNReal
  change P.real (f ⁻¹' {s}) *
      ∫ w, φ (w i) ∂(P.withDensity fun w ↦ (ρ_nn w : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hρ_meas.real_toNNReal]
  have hsmul_eq : (fun w ↦ (ρ_nn w : ℝ) • φ (w i)) =
      (f ⁻¹' {s}).indicator (fun w ↦ (P.real (f ⁻¹' {s}))⁻¹ * φ (w i)) := funext fun w ↦ by
    dsimp only [ρ_nn]
    rw [Real.coe_toNNReal _ (hρ_nn w), smul_eq_mul, hρ_ind]
    by_cases hw : w ∈ f ⁻¹' {s} <;> simp [hw]
  change P.real (f ⁻¹' {s}) * ∫ w, (ρ_nn w : ℝ) • φ (w i) ∂P = _
  rw [hsmul_eq, integral_indicator (hf (measurableSet_singleton s)), integral_const_mul,
    ← mul_assoc, mul_inv_cancel₀ hps.ne', one_mul]

private lemma conditional_marginal_kl_props
    {n : ℕ} (σSq : ℝ) {f : (Fin n → ℝ) → List Bool} (hf_meas : Measurable f) :
    let ν : Measure ℝ := gaussianReal 0 σSq.toNNReal
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
    let p : List Bool → ℝ := fun s ↦ P.real (f ⁻¹' {s})
    (∀ i s, 0 ≤ p s * condMarginalKL ν f i s) ∧
      (∀ s, ∑ i : Fin n, p s * condMarginalKL ν f i s ≤ Real.negMulLog (p s)) := by
  classical
  intro ν P p
  have hK_nn : ∀ i s, 0 ≤ condMarginalKL ν f i s := fun i s ↦ by
    dsimp only [condMarginalKL]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact le_rfl
  refine ⟨fun i s ↦ mul_nonneg measureReal_nonneg (hK_nn i s), fun s ↦ ?_⟩
  by_cases hps : 0 < p s
  · have hAm : MeasurableSet (f ⁻¹' {s}) := hf_meas (measurableSet_singleton s)
    obtain ⟨_, hρ_meas, hρ_nn, hρ_bdd, hρ_int⟩ := condSliceDensity_props P hf_meas hps
    obtain ⟨_, hsum_le⟩ := sum_klDiv_marginal_le_of_bounded_density (fun _ : Fin n ↦ ν)
      hρ_meas hρ_nn hρ_bdd hρ_int
    have hint_rho :
        ∫ w, condSliceDensity P f s w * Real.log (condSliceDensity P f s w) ∂P =
          -Real.log (p s) := by
      have hind_eq : (fun w ↦ condSliceDensity P f s w * Real.log (condSliceDensity P f s w)) =
          (f ⁻¹' {s}).indicator (fun _ ↦ (p s)⁻¹ * Real.log (p s)⁻¹) := funext fun w ↦ by
        by_cases hw : f w = s <;> simp [condSliceDensity, p, hw]
      rw [hind_eq, integral_indicator hAm, setIntegral_const, smul_eq_mul, Real.log_inv]
      change p s * ((p s)⁻¹ * -Real.log (p s)) = -Real.log (p s)
      rw [← mul_assoc, mul_inv_cancel₀ hps.ne', one_mul]
    rw [hint_rho] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le hps.le
    rw [Finset.mul_sum] at hmul
    have hK_eq : ∀ i : Fin n, condMarginalKL ν f i s =
        (klDiv ((P.withDensity fun w ↦ ENNReal.ofReal (condSliceDensity P f s w)).map
          (fun w ↦ w i)) ν).toReal := fun i ↦ by
      dsimp only [condMarginalKL, condSliceMeasure]
      exact ite_eq_left hps
    have hmul' : ∑ i : Fin n, p s * condMarginalKL ν f i s ≤ p s * (-Real.log (p s)) := by
      simp_rw [hK_eq]
      exact hmul
    simpa only [Real.negMulLog, mul_neg, neg_mul] using hmul'
  · simp only [condMarginalKL, P, p, hps, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    exact Real.negMulLog_nonneg measureReal_nonneg measureReal_le_one

private lemma conditional_slice_kl_lower_bound
    {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {f : (Fin n → ℝ) → List Bool} (hf_meas : Measurable f)
    {g : List Bool → (Fin n → ℝ)} {i : Fin n} {s : List Bool}
    (hps : 0 < (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal).real (f ⁻¹' {s})) :
    let ν : Measure ℝ := gaussianReal 0 σSq.toNNReal
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
    let p : List Bool → ℝ := fun t ↦ P.real (f ⁻¹' {t})
    let M_si : ℝ := ∫ w in f ⁻¹' {s}, w i ^ 2 ∂P
    let D_si : ℝ := ∫ w in f ⁻¹' {s}, (w i - g s i) ^ 2 ∂P
    0 ≤ condMarginalKL ν f i s ∧
      ∃ d_si : ℝ, 0 < d_si ∧ D_si = p s * d_si ∧
        2⁻¹ * Real.log (σSq / d_si) + (M_si - p s * σSq) / (2 * p s * σSq) ≤
          condMarginalKL ν f i s := by
  intro ν P p M_si D_si
  -- Step 1: dominate the slice marginal `Q_si` by `(p s)⁻¹ • ν` and extract a bounded density.
  have hP_eval : P.map (fun w : Fin n → ℝ ↦ w i) = ν :=
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq
  obtain ⟨_, hρ_meas, hρ_nn, hρ_bdd, hρ_int⟩ := condSliceDensity_props P hf_meas hps
  let P_s : Measure (Fin n → ℝ) := condSliceMeasure P f s
  have hPs_prob : IsProbabilityMeasure P_s :=
    (sum_klDiv_marginal_le_of_bounded_density (fun _ : Fin n ↦ ν) hρ_meas hρ_nn hρ_bdd hρ_int).1
  let Q_si : Measure ℝ := P_s.map (fun w ↦ w i)
  have hQsi_prob : IsProbabilityMeasure Q_si := ⟨by
    dsimp only [Q_si]
    rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hQsi_le : Q_si ≤ ENNReal.ofReal ((p s)⁻¹) • ν := by
    refine Measure.le_iff.mpr fun B hB ↦ ?_
    dsimp only [Q_si, P_s, condSliceMeasure]
    rw [Measure.map_apply (measurable_pi_apply i) hB,
      withDensity_apply _ ((measurable_pi_apply i) hB), smul_apply, smul_eq_mul, ← hP_eval,
      Measure.map_apply (measurable_pi_apply i) hB]
    calc ∫⁻ w in (fun w : Fin n → ℝ ↦ w i) ⁻¹' B, ENNReal.ofReal (condSliceDensity P f s w) ∂P
        ≤ ∫⁻ _ in (fun w : Fin n → ℝ ↦ w i) ⁻¹' B, ENNReal.ofReal ((p s)⁻¹) ∂P :=
          lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (hρ_bdd w)
      _ = ENNReal.ofReal ((p s)⁻¹) * P ((fun w : Fin n → ℝ ↦ w i) ⁻¹' B) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
  have hQsi_ac : Q_si ≪ ν := Measure.absolutelyContinuous_of_le_smul hQsi_le
  let g_si : ℝ → ℝ := fun x ↦ min (Q_si.rnDeriv ν x).toReal (p s)⁻¹
  have hgsi_meas : Measurable g_si :=
    (Measure.measurable_rnDeriv Q_si ν).ennreal_toReal.min measurable_const
  have hgsi_nn : ∀ x, 0 ≤ g_si x := fun x ↦ le_min ENNReal.toReal_nonneg (inv_nonneg.mpr hps.le)
  have hgsi_bdd : ∀ x, g_si x ≤ (p s)⁻¹ := fun x ↦ min_le_right _ _
  have hrn_le : Q_si.rnDeriv ν ≤ᵐ[ν] fun _ ↦ ENNReal.ofReal ((p s)⁻¹) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Q_si.measurable_rnDeriv ν)
      fun B _ _ ↦ ?_
    have hB_le := hQsi_le B
    rw [smul_apply, smul_eq_mul, ← setLIntegral_const] at hB_le
    exact (Measure.setLIntegral_rnDeriv_le B).trans hB_le
  have hofReal_gsi : (fun x ↦ ENNReal.ofReal (g_si x)) =ᵐ[ν] Q_si.rnDeriv ν := by
    filter_upwards [hrn_le, Measure.rnDeriv_ne_top Q_si ν] with x hx_le hx_top
    have hmin : min (Q_si.rnDeriv ν x).toReal (p s)⁻¹ = (Q_si.rnDeriv ν x).toReal :=
      min_eq_left (ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr hps.le) hx_le)
    dsimp only [g_si]
    rw [hmin, ENNReal.ofReal_toReal hx_top]
  have hQsi_wd : ν.withDensity (fun x ↦ ENNReal.ofReal (g_si x)) = Q_si := by
    rw [withDensity_congr_ae hofReal_gsi, Measure.withDensity_rnDeriv_eq Q_si ν hQsi_ac]
  have hgsi_ae : g_si =ᵐ[ν] fun x ↦ (Q_si.rnDeriv ν x).toReal := by
    filter_upwards [hofReal_gsi] with x hx
    rw [← ENNReal.toReal_ofReal (hgsi_nn x), hx]
  have hgsi_int : ∫ x, g_si x ∂ν = 1 := by
    rw [integral_congr_ae hgsi_ae, Measure.integral_toReal_rnDeriv hQsi_ac, probReal_univ]
  -- Step 2: apply the univariate Gaussian KL bound and relate `Q_si`-moments to slice integrals.
  obtain ⟨_, hd_si_pos, hgauss_le⟩ :=
    half_log_div_le_klDiv_gaussianReal hσ hgsi_meas hgsi_nn hgsi_bdd hgsi_int (g s i)
  rw [hQsi_wd] at hd_si_pos hgauss_le
  obtain ⟨_, _, _, _, _, hkl_qsi_toReal⟩ :=
    withDensity_bounded_prob_props ν hgsi_meas hgsi_nn hgsi_bdd hgsi_int
  rw [hQsi_wd] at hkl_qsi_toReal
  have hK_eq : condMarginalKL ν f i s = (klDiv Q_si ν).toReal := by
    dsimp only [condMarginalKL, Q_si, P_s]
    exact ite_eq_left hps
  have hD_eq : D_si = p s * ∫ x, (x - g s i) ^ 2 ∂Q_si :=
    (integral_condSliceMeasure_map_eval P hf_meas hps i (φ := fun x ↦ (x - g s i) ^ 2)
      (by fun_prop)).symm
  have hM_eq : M_si = p s * ∫ x, x ^ 2 ∂Q_si :=
    (integral_condSliceMeasure_map_eval P hf_meas hps i (φ := fun x ↦ x ^ 2)
      (by fun_prop)).symm
  refine ⟨hK_eq ▸ ENNReal.toReal_nonneg, ∫ x, (x - g s i) ^ 2 ∂Q_si, hd_si_pos, hD_eq, ?_⟩
  have hmoment_eq : (M_si - p s * σSq) / (2 * p s * σSq) =
      (∫ x, x ^ 2 ∂Q_si - σSq) / (2 * σSq) := by
    have hps_ne : P.real (f ⁻¹' {s}) ≠ 0 := hps.ne'
    rw [hM_eq]
    dsimp only [p]
    field_simp [hps_ne, hσ.ne']
  rw [hK_eq, hmoment_eq, hkl_qsi_toReal]
  exact hgauss_le

private lemma conditional_marginal_jensen_bound
    {n : ℕ} {σSq : ℝ} (hσ : 0 < σSq)
    {f : (Fin n → ℝ) → List Bool} (hf_meas : Measurable f)
    {g : List Bool → (Fin n → ℝ)}
    {i : Fin n}
    (h_nml_sum : Summable (fun s : List Bool ↦
      Real.negMulLog ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal).real
        (f ⁻¹' {s}))))
    (hint_dist_i : Integrable
      (fun w ↦ (w i - g (f w) i) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal)) :
    let ν : Measure ℝ := gaussianReal 0 σSq.toNNReal
    let P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
    let p : List Bool → ℝ := fun s ↦ P.real (f ⁻¹' {s})
    Summable (fun s : List Bool ↦ p s * condMarginalKL ν f i s) ∧
      0 < ∫ w, (w i - g (f w) i) ^ 2 ∂P ∧
      2⁻¹ * Real.log (max 1 (σSq / ∫ w, (w i - g (f w) i) ^ 2 ∂P)) ≤
        ∑' s : List Bool, p s * condMarginalKL ν f i s := by
  classical
  intro ν P p
  -- Step 1: decompose probability, second moment `σSq`, and MSE `d_i` across `{f = s}`.
  have hAm : ∀ s : List Bool, MeasurableSet (f ⁻¹' {s}) :=
    fun s ↦ hf_meas (measurableSet_singleton s)
  have hp_hasSum : HasSum p 1 := hasSum_measureReal_preimage_singleton P hf_meas
  have hP_eval : P.map (fun w : Fin n → ℝ ↦ w i) = ν :=
    (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq
  have hwi_sq_int : Integrable (fun w : Fin n → ℝ ↦ w i ^ 2) P := by
    have h1 : Integrable (fun x : ℝ ↦ x ^ 2) (P.map (fun w : Fin n → ℝ ↦ w i)) := by
      rw [hP_eval]
      exact (memLp_id_gaussianReal 2 (μ := 0) (v := σSq.toNNReal)).integrable_sq
    exact (integrable_map_measure h1.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp h1
  have hwi_sq_val : ∫ w : Fin n → ℝ, w i ^ 2 ∂P = σSq := by
    have hmap := integral_map (μ := P) (φ := fun w : Fin n → ℝ ↦ w i)
      (f := fun x : ℝ ↦ x ^ 2) (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [← hmap, hP_eval, TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal σSq hσ.le]
    ring
  let M_si : List Bool → ℝ := fun s ↦ ∫ w in f ⁻¹' {s}, w i ^ 2 ∂P
  have hM_hasSum : HasSum M_si σSq := by
    simpa only [M_si, hwi_sq_val] using hasSum_setIntegral_preimage_singleton hf_meas hwi_sq_int
  set d_i : ℝ := ∫ w : Fin n → ℝ, (w i - g (f w) i) ^ 2 ∂P
  let D_si : List Bool → ℝ := fun s ↦ ∫ w in f ⁻¹' {s}, (w i - g s i) ^ 2 ∂P
  have hD_hasSum : HasSum D_si d_i := by
    refine (hasSum_setIntegral_preimage_singleton hf_meas hint_dist_i).congr_fun fun s ↦ ?_
    refine setIntegral_congr_fun (hAm s) fun w hw ↦ ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    rw [hw]
  -- Step 2: prove `0 < d_i` from any positive-probability codeword slice.
  have hex_pos : ∃ s₀ : List Bool, 0 < p s₀ := by
    by_contra! hle0
    have hp0 : ∀ s : List Bool, p s = 0 := fun s ↦ le_antisymm (hle0 s) measureReal_nonneg
    have h1 := hp_hasSum.tsum_eq
    simp [hp0] at h1
  obtain ⟨s₀, hps₀⟩ := hex_pos
  obtain ⟨_, d_s₀, hd_s₀_pos, hD_s₀_eq, _⟩ :=
    conditional_slice_kl_lower_bound hσ hf_meas (g := g) (i := i) hps₀
  change D_si s₀ = p s₀ * d_s₀ at hD_s₀_eq
  have hD_nn : ∀ s : List Bool, 0 ≤ D_si s := fun s ↦
    setIntegral_nonneg (hAm s) fun w _ ↦ sq_nonneg _
  have hdi_pos : 0 < d_i := by
    have hDs₀_pos : 0 < D_si s₀ := hD_s₀_eq ▸ mul_pos hps₀ hd_s₀_pos
    exact lt_of_lt_of_le hDs₀_pos
      (hD_hasSum.tsum_eq ▸ hD_hasSum.summable.le_tsum s₀ fun s _ ↦ hD_nn s)
  -- Step 3: apply the tangent lower bound `1 - d_{s,i}/d_i ≤ log (d_i/d_{s,i})` and sum over `s`.
  let L : List Bool → ℝ := fun s ↦
    p s * (2⁻¹ * Real.log (σSq / d_i)) + (p s - D_si s / d_i) / 2 +
      (M_si s - p s * σSq) / (2 * σSq)
  have hL_le : ∀ s : List Bool, L s ≤ p s * condMarginalKL ν f i s := by
    intro s
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ p s) with hps0 | hps_pos
    · have hp_eq : p s = 0 := hps0.symm
      have hPs_null : P (f ⁻¹' {s}) = 0 :=
        (measureReal_eq_zero_iff (measure_ne_top P (f ⁻¹' {s}))).mp hp_eq
      have hPs_rest : P.restrict (f ⁻¹' {s}) = 0 := Measure.restrict_eq_zero.mpr hPs_null
      have hDs0 : D_si s = 0 := by simp [D_si, hPs_rest]
      have hMs0 : M_si s = 0 := by simp [M_si, hPs_rest]
      dsimp only [L]
      rw [hp_eq, hDs0, hMs0]
      simp
    · obtain ⟨_, d_si, hd_si_pos, hD_eq, hkl_bound⟩ :=
        conditional_slice_kl_lower_bound hσ hf_meas (g := g) (i := i) hps_pos
      change D_si s = p s * d_si at hD_eq
      have htan : 1 - d_si / d_i ≤ Real.log (d_i / d_si) := by
        have hlog := Real.log_le_sub_one_of_pos (div_pos hd_si_pos hdi_pos)
        rw [Real.log_div hd_si_pos.ne' hdi_pos.ne'] at hlog
        rw [Real.log_div hdi_pos.ne' hd_si_pos.ne']
        linarith
      have hlog_split :
          Real.log (σSq / d_si) = Real.log (σSq / d_i) + Real.log (d_i / d_si) := by
        rw [Real.log_div hσ.ne' hd_si_pos.ne', Real.log_div hσ.ne' hdi_pos.ne',
          Real.log_div hdi_pos.ne' hd_si_pos.ne']
        ring
      have hmul_p := mul_le_mul_of_nonneg_left hkl_bound hps_pos.le
      set C_log : ℝ := Real.log (σSq / d_i)
      have hC_log : Real.log (σSq / d_i) = C_log := rfl
      have hps_ne : p s ≠ 0 := hps_pos.ne'
      have hL_eq : L s = p s * (2⁻¹ * C_log + 2⁻¹ * (1 - d_si / d_i) +
          (M_si s - p s * σSq) / (2 * p s * σSq)) := by
        dsimp only [L]
        rw [hD_eq, hC_log]
        field_simp [hps_ne, hdi_pos.ne', hσ.ne']
      rw [hL_eq]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hps_pos.le) hmul_p
      linarith
  have h1 : Summable (fun s : List Bool ↦ p s * (2⁻¹ * Real.log (σSq / d_i))) :=
    hp_hasSum.summable.mul_right (2⁻¹ * Real.log (σSq / d_i))
  have h2 : Summable (fun s : List Bool ↦ (p s - D_si s / d_i) / 2) :=
    (hp_hasSum.summable.sub (hD_hasSum.summable.div_const d_i)).div_const 2
  have h3 : Summable (fun s : List Bool ↦ (M_si s - p s * σSq) / (2 * σSq)) :=
    (hM_hasSum.summable.sub (hp_hasSum.summable.mul_right σSq)).div_const (2 * σSq)
  have hL_sum : Summable L := (h1.add h2).add h3
  have hL_tsum : ∑' s : List Bool, L s = 2⁻¹ * Real.log (σSq / d_i) := by
    change ∑' s : List Bool,
      ((p s * (2⁻¹ * Real.log (σSq / d_i)) + (p s - D_si s / d_i) / 2) +
        (M_si s - p s * σSq) / (2 * σSq)) = 2⁻¹ * Real.log (σSq / d_i)
    rw [(h1.add h2).tsum_add h3, h1.tsum_add h2, hp_hasSum.summable.tsum_mul_right,
      hp_hasSum.tsum_eq, tsum_div_const,
      hp_hasSum.summable.tsum_sub (hD_hasSum.summable.div_const d_i),
      tsum_div_const, hp_hasSum.tsum_eq, hD_hasSum.tsum_eq,
      div_self hdi_pos.ne', sub_self, zero_div, add_zero, tsum_div_const,
      hM_hasSum.summable.tsum_sub (hp_hasSum.summable.mul_right σSq),
      hp_hasSum.summable.tsum_mul_right, hM_hasSum.tsum_eq, hp_hasSum.tsum_eq]
    ring
  obtain ⟨hpK_nn, hpK_sum_le⟩ := conditional_marginal_kl_props σSq hf_meas
  have hpK_summable : Summable (fun s : List Bool ↦ p s * condMarginalKL ν f i s) := by
    refine Summable.of_nonneg_of_le (hpK_nn i) (fun s ↦ ?_) h_nml_sum
    exact le_trans
      (Finset.single_le_sum (fun j _ ↦ hpK_nn j s) (Finset.mem_univ i)) (hpK_sum_le s)
  refine ⟨hpK_summable, hdi_pos, ?_⟩
  have hlog_le : 2⁻¹ * Real.log (σSq / d_i) ≤ ∑' s : List Bool, p s * condMarginalKL ν f i s := by
    rw [← hL_tsum]
    exact hL_sum.tsum_le_tsum hL_le hpK_summable
  have hzero_le : 0 ≤ ∑' s : List Bool, p s * condMarginalKL ν f i s := tsum_nonneg (hpK_nn i)
  rw [half_log_max_one_eq_max_zero (div_pos hσ hdi_pos)]
  exact max_le hzero_le hlog_le

/-- **Parallel Gaussian reverse waterfilling converse**: for $n \ge 1$, $\sigma^2 > 0$, $D > 0$,
and weights $\lambda_0, \ldots, \lambda_{n-1} \ge 0$, let $W \sim \mathcal{N}(0, \sigma^2 I_n)$. For
any measurable prefix-free encoder $f : \mathbb{R}^n \to \{0,1\}^*$ and decoder
$g : \{0,1\}^* \to \mathbb{R}^n$ with integrable code length, square-integrable coordinate errors
on active coordinates, and weighted mean-squared distortion
$\frac{1}{n} \sum_{i=0}^{n-1} \lambda_i \mathbb{E}[(W_i - g(f(W))_i)^2] \le D$, the per-coordinate
expected code length satisfies
$R_{\mathrm{WF}}(\sigma^2, D, \lambda) \le \frac{1}{n} \mathbb{E}[\ell(f(W))]$. -/
theorem waterfilling_converse_pi_gaussianReal
    {n : ℕ} (hn : 0 < n) {σSq D : ℝ} (hσ : 0 < σSq) (hD : 0 < D)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (f : (Fin n → ℝ) → List Bool) (hf_meas : Measurable f)
    (hf_pf : IsPrefixFree (Set.range f)) (g : List Bool → (Fin n → ℝ))
    (hint_len : Integrable (fun w ↦ ((f w).length : ℝ))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal))
    (hint_dist : ∀ i : Fin n, lam i ≠ 0 → Integrable (fun w ↦ (w i - g (f w) i) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal))
    (hdist : (∑ i : Fin n, lam i * ∫ w, (w i - g (f w) i) ^ 2 ∂
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal)) / (n : ℝ) ≤ D) :
    waterfillingRate σSq D lam ≤
      (∫ w, ((f w).length : ℝ) ∂
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal)) / (n : ℝ) := by
  classical
  -- Step 1: apply the countable Kraft--Gibbs bound to the prefix-free encoder `f`.
  set ν : Measure ℝ := gaussianReal 0 σSq.toNNReal
  set P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ ν)
  obtain ⟨h_nml_sum, hkraft⟩ :=
    shannonEntropy_div_log_two_le_expectedLength_of_isPrefixFree P hf_meas hf_pf hint_len
  let p : List Bool → ℝ := fun s ↦ P.real (f ⁻¹' {s})
  obtain ⟨hpK_nn, hpK_sum_le⟩ := conditional_marginal_kl_props σSq hf_meas
  have hpK_summable : ∀ i : Fin n, Summable (fun s : List Bool ↦ p s * condMarginalKL ν f i s) :=
    fun i ↦ Summable.of_nonneg_of_le (hpK_nn i) (fun s ↦ le_trans
      (Finset.single_le_sum (fun j _ ↦ hpK_nn j s) (Finset.mem_univ i)) (hpK_sum_le s))
      h_nml_sum
  -- Step 2: invoke reverse waterfilling convex duality on the weighted coordinate distortions.
  let d_tilde : Fin n → ℝ := fun i ↦
    if lam i = 0 then 0 else lam i * ∫ w, (w i - g (f w) i) ^ 2 ∂P
  have hd_nonneg : ∀ i : Fin n, 0 ≤ d_tilde i := fun i ↦ by
    by_cases hli : lam i = 0
    · simp [d_tilde, hli]
    · simp only [d_tilde, hli, ↓reduceIte]
      exact mul_nonneg (hlam i) (integral_nonneg fun w ↦ sq_nonneg _)
  have hd_zero : ∀ i : Fin n, d_tilde i = 0 → lam i = 0 := fun i hdi ↦ by
    by_contra hli
    simp only [d_tilde, hli, ↓reduceIte, mul_eq_zero, false_or] at hdi
    obtain ⟨_, hdi_pos, _⟩ :=
      conditional_marginal_jensen_bound hσ hf_meas h_nml_sum (hint_dist i hli)
    exact hdi_pos.ne' hdi
  have hd_sum : (∑ i : Fin n, d_tilde i) / (n : ℝ) ≤ D := by
    have hsum_eq : ∑ i : Fin n, d_tilde i =
        ∑ i : Fin n, lam i * ∫ w, (w i - g (f w) i) ^ 2 ∂P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hli : lam i = 0
      · simp [d_tilde, hli]
      · simp [d_tilde, hli]
    rw [hsum_eq]
    exact hdist
  have hwf_le := waterfillingRate_le_of_nonneg_sum_le hn hσ hD hlam hd_nonneg hd_zero hd_sum
  -- Step 3: aggregate the coordinatewise conditional KL lower bounds and convert to base 2.
  have hcoord_le : ∀ i : Fin n,
      2⁻¹ * Real.log (max 1 (σSq * lam i / d_tilde i)) ≤
        ∑' s : List Bool, p s * condMarginalKL ν f i s := by
    intro i
    by_cases hli : lam i = 0
    · have h0 : 2⁻¹ * Real.log (max 1 (σSq * lam i / d_tilde i)) = 0 := by simp [hli]
      rw [h0]
      exact tsum_nonneg (hpK_nn i)
    · have hratio : σSq * lam i / d_tilde i = σSq / ∫ w, (w i - g (f w) i) ^ 2 ∂P := by
        dsimp only [d_tilde]
        rw [ite_eq_right hli, mul_comm (lam i) _]
        exact mul_div_mul_right σSq _ hli
      rw [hratio]
      exact (conditional_marginal_jensen_bound hσ hf_meas h_nml_sum (hint_dist i hli)).2.2
  have hsum_pK_summable :
      Summable (fun s : List Bool ↦ ∑ i : Fin n, p s * condMarginalKL ν f i s) :=
    summable_sum fun i _ ↦ hpK_summable i
  have hsum_pK_eq :
      (∑' s : List Bool, ∑ i : Fin n, p s * condMarginalKL ν f i s) =
        ∑ i : Fin n, ∑' s : List Bool, p s * condMarginalKL ν f i s :=
    Summable.tsum_finsetSum fun i _ ↦ hpK_summable i
  have hsum_coord :
      (∑ i : Fin n, 2⁻¹ * Real.log (max 1 (σSq * lam i / d_tilde i))) ≤
        ∑' s : List Bool, Real.negMulLog (p s) := by
    calc (∑ i : Fin n, 2⁻¹ * Real.log (max 1 (σSq * lam i / d_tilde i)))
        ≤ ∑ i : Fin n, ∑' s : List Bool, p s * condMarginalKL ν f i s :=
          Finset.sum_le_sum fun i _ ↦ hcoord_le i
      _ = ∑' s : List Bool, ∑ i : Fin n, p s * condMarginalKL ν f i s := hsum_pK_eq.symm
      _ ≤ ∑' s : List Bool, Real.negMulLog (p s) :=
          hsum_pK_summable.tsum_le_tsum hpK_sum_le h_nml_sum
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv_log2 :
      (∑ i : Fin n, 2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / d_tilde i))) ≤
        (∑' s : List Bool, Real.negMulLog (p s)) / Real.log 2 := by
    have hrewrite :
        (∑ i : Fin n, 2⁻¹ * Real.logb 2 (max 1 (σSq * lam i / d_tilde i))) =
          (∑ i : Fin n, 2⁻¹ * Real.log (max 1 (σSq * lam i / d_tilde i))) / Real.log 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.logb]
      ring
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hsum_coord (Real.log_pos one_lt_two).le
  exact hwf_le.trans ((div_le_div_of_nonneg_right (hdiv_log2.trans hkraft) hn_pos.le))

/-- **Parallel Gaussian reverse waterfilling converse (`ENNReal` distortion form)**:
equivalent `lintegral` formulation of
`PaperLib.InformationTheory.waterfilling_converse_pi_gaussianReal` requiring no a priori
Bochner-integrability assumption on the decoder errors. -/
theorem waterfilling_converse_pi_gaussianReal_lintegral
    {n : ℕ} (hn : 0 < n) {σSq D : ℝ} (hσ : 0 < σSq) (hD : 0 < D)
    (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (f : (Fin n → ℝ) → List Bool) (hf_meas : Measurable f)
    (hf_pf : IsPrefixFree (Set.range f)) (g : List Bool → (Fin n → ℝ))
    (hint_len : Integrable (fun w ↦ ((f w).length : ℝ))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal))
    (hdist : (∑ i : Fin n, ENNReal.ofReal (lam i) *
      ∫⁻ w, ENNReal.ofReal ((w i - g (f w) i) ^ 2) ∂
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal)) / (n : ℝ≥0∞) ≤
      ENNReal.ofReal D) :
    waterfillingRate σSq D lam ≤
      (∫ w, ((f w).length : ℝ) ∂
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal)) / (n : ℝ) := by
  -- Step 1: deduce Bochner integrability of active squared errors from finiteness of `hdist`.
  set P : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ gaussianReal 0 σSq.toNNReal)
  have hmeas_sq : ∀ i : Fin n, Measurable (fun w : Fin n → ℝ ↦ (w i - g (f w) i) ^ 2) := fun i ↦
    ((measurable_pi_apply i).sub
      ((Measurable.of_discrete (f := fun s ↦ g s i)).comp hf_meas)).pow_const 2
  have hn_ne0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_ne_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hsum_le_mul :
      ∑ i : Fin n, ENNReal.ofReal (lam i) * ∫⁻ w, ENNReal.ofReal ((w i - g (f w) i) ^ 2) ∂P ≤
        (n : ℝ≥0∞) * ENNReal.ofReal D := by
    rwa [ENNReal.div_le_iff_le_mul (Or.inl hn_ne0) (Or.inl hn_ne_top), mul_comm] at hdist
  have hint_dist : ∀ i : Fin n, lam i ≠ 0 → Integrable (fun w ↦ (w i - g (f w) i) ^ 2) P := by
    intro i hli
    have hli_pos : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm hli)
    have hof_pos : ENNReal.ofReal (lam i) ≠ 0 := (ENNReal.ofReal_pos.mpr hli_pos).ne'
    have hterm_lt_top :
        ENNReal.ofReal (lam i) * ∫⁻ w, ENNReal.ofReal ((w i - g (f w) i) ^ 2) ∂P < ⊤ := by
      refine lt_of_le_of_lt
        (Finset.single_le_sum
          (f := fun j : Fin n ↦
            ENNReal.ofReal (lam j) * ∫⁻ w, ENNReal.ofReal ((w j - g (f w) j) ^ 2) ∂P)
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)) ?_
      exact lt_of_le_of_lt hsum_le_mul
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) ENNReal.ofReal_lt_top)
    have hlint_lt_top : ∫⁻ w, ENNReal.ofReal ((w i - g (f w) i) ^ 2) ∂P < ⊤ := by
      by_contra! htop
      rw [top_le_iff] at htop
      rw [htop, ENNReal.mul_top hof_pos] at hterm_lt_top
      exact lt_irrefl ⊤ hterm_lt_top
    refine ⟨(hmeas_sq i).aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow, sq_abs] using
      hlint_lt_top
  -- Step 2: convert the `ENNReal` weighted distortion bound to `ℝ` and apply the Bochner converse.
  have hdist_real : (∑ i : Fin n, lam i * ∫ w, (w i - g (f w) i) ^ 2 ∂P) / (n : ℝ) ≤ D := by
    have hterm_eq : ∀ i : Fin n,
        ENNReal.ofReal (lam i * ∫ w, (w i - g (f w) i) ^ 2 ∂P) =
          ENNReal.ofReal (lam i) * ∫⁻ w, ENNReal.ofReal ((w i - g (f w) i) ^ 2) ∂P := by
      intro i
      by_cases hli : lam i = 0
      · simp [hli]
      · rw [ENNReal.ofReal_mul (hlam i),
          ofReal_integral_eq_lintegral_ofReal (hint_dist i hli) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hsum_ofReal :
        ENNReal.ofReal (∑ i : Fin n, lam i * ∫ w, (w i - g (f w) i) ^ 2 ∂P) ≤
          ENNReal.ofReal ((n : ℝ) * D) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
          mul_nonneg (hlam i) (integral_nonneg fun _ ↦ sq_nonneg _))]
      simp_rw [hterm_eq]
      refine hsum_le_mul.trans_eq ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hn_pos.le hD.le)] at hsum_ofReal
    exact (div_le_iff₀ hn_pos).mpr (by linarith)
  exact waterfilling_converse_pi_gaussianReal hn hσ hD lam hlam f hf_meas hf_pf g hint_len
    hint_dist hdist_real

-- Non-vacuity check: standard normal density `g ≡ 1` against `N(0, 1)` at `m = 0`.
example :
    let Q := (gaussianReal 0 (1 : ℝ).toNNReal).withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ))
    0 < ∫ x, (x - 0) ^ 2 ∂Q ∧
      2⁻¹ * Real.log (1 / ∫ x, (x - 0) ^ 2 ∂Q) + (∫ x, x ^ 2 ∂Q - 1) / (2 * 1) ≤ 0 := by
  have h := half_log_div_le_klDiv_gaussianReal (v := 1) one_pos (g := fun _ ↦ 1) measurable_const
    (fun _ ↦ zero_le_one) (C := 1) (fun _ ↦ le_rfl)
    (by rw [integral_const, probReal_univ, smul_eq_mul, mul_one]) 0
  simpa using h.2

end WaterfillingConverse

end PaperLib.InformationTheory
