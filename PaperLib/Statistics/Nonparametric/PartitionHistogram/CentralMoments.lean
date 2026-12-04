module

public import PaperLib.Statistics.Nonparametric.PartitionHistogram.Defs
public import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
public import Mathlib.Probability.Moments.Variance

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Consistency
import Mathlib.Probability.Independence.Integration

/-!
# Partition Histogram Fourth Central Moment and Even Central Moment Rosenthal Bounds

This module establishes the centered coordinate Bernoulli moment bounds, density cell-measure upper
bounds, exact fourth central moment formulas, finite-sample $2m$-th central moment Rosenthal bounds,
Prakasa Rao $O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$ central moment rates, unconditional $m = 1$
variance rate, and local-continuity $2m$-th central moment rate for
`PaperLib.ProbabilityTheory.partitionHistogram`:

- Centered Bernoulli coordinate moment bounds under product probability measures
  `MeasureTheory.Measure.pi (fun _ : κ ↦ μ)` and cell-measure bounds for density measures
  `ν.withDensity (fun t ↦ ENNReal.ofReal (f t))`.
- Exact expanded and factored fourth central moment formulas for real-valued empirical event
  frequencies and for `PaperLib.ProbabilityTheory.partitionHistogram`.
- Finite-sample $2m$-th central moment bounds in terms of
  `PaperLib.ProbabilityTheory.rosenthalEvenConst`, quantitative eventual bounds, asymptotic
  $O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$ rates under eventual local boundedness or pointwise
  continuity at $x$, and unconditional $m = 1$ rates.

## Main results

- `PaperLib.ProbabilityTheory.integral_abs_indicator_sub_measureReal_pow_pi_le_mul`,
  `PaperLib.ProbabilityTheory.integral_indicator_sub_measureReal_pow_pi_le`,
  `PaperLib.ProbabilityTheory.measureReal_le_mul_of_restrict_withDensity`,
  `PaperLib.ProbabilityTheory.measureReal_le_mul_of_restrict_withDensity_of_nonneg`,
  `PaperLib.ProbabilityTheory.measureReal_withDensity_le_mul`,
  `PaperLib.ProbabilityTheory.measureReal_withDensity_le_mul_of_nonneg`: centered Bernoulli
  coordinate moment bounds and bounded-density cell-measure bounds.
- `PaperLib.ProbabilityTheory.integral_empiricalFiniteMeasure_real_sub_pow_four`,
  `PaperLib.ProbabilityTheory.integral_partitionHistogram_sub_pow_four`: exact fourth central
  moments of empirical event frequencies and of `PaperLib.ProbabilityTheory.partitionHistogram`.
- `PaperLib.ProbabilityTheory.integral_partitionHistogram_sub_pow_two_mul_le`, its cell-restricted
  form
`PaperLib.ProbabilityTheory.integral_partitionHistogram_of_restrict_withDensity_sub_pow_two_mul_le`
  and `PaperLib.ProbabilityTheory.isBigO_integral_partitionHistogram_sub_pow_two_mul`,
  `PaperLib.ProbabilityTheory.isBigO_integral_partitionHistogram_sub_sq`: finite-sample $2m$-th
  central moment Rosenthal bound, asymptotic $O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$ rate, and
  unconditional $m = 1$ rate.
- `PaperLib.ProbabilityTheory.isBigO_integral_partitionHistogram_sub_pow_two_mul_of_continuousAt`:
  local continuity $O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$ rate with no global boundedness assumption
  on $f$.

## References

- B. L. S. Prakasa Rao, *Nonparametric Functional Estimation*, Academic Press, 1983,
  doi:10.1016/c2013-0-11326-8.
- H. P. Rosenthal, *On the subspaces of $L^p$ ($p > 2$) spanned by sequences of independent
  random variables*, Israel J. Math. 8 (1970), 273–303, doi:10.1007/bf02771562.
- L. Györfi, M. Kohler, A. Krzyżak, and H. Walk, *A Distribution-Free Theory of Nonparametric
  Regression*, Springer Series in Statistics, Springer-Verlag, New York, 2002,
  doi:10.1007/b97848.
-/

public section

section EmpiricalFrequencyCenteredMoments

open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

private lemma integrable_eval_pi {E : Type*} [MeasurableSpace E] {κ : Type*} [Fintype κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (j : κ) {g : E → ℝ} (hg : Integrable g μ) :
    Integrable (fun S : κ → E ↦ g (S j)) (Measure.pi fun _ : κ ↦ μ) :=
  (measurePreserving_eval (fun _ : κ ↦ μ) j).integrable_comp_of_integrable hg

private lemma integral_eval_pi {E : Type*} [MeasurableSpace E] {κ : Type*} [Fintype κ]
    {μ : Measure E} [IsProbabilityMeasure μ] (j : κ) {g : E → ℝ} (hg : Integrable g μ) :
    ∫ S : κ → E, g (S j) ∂Measure.pi (fun _ : κ ↦ μ) = ∫ u, g u ∂μ := by
  have hmp := measurePreserving_eval (fun _ : κ ↦ μ) j
  have h_ae : AEStronglyMeasurable g ((Measure.pi fun _ : κ ↦ μ).map (Function.eval j)) :=
    hmp.map_eq.symm ▸ hg.aestronglyMeasurable
  exact (hmp.map_eq ▸ integral_map (measurable_pi_apply j).aemeasurable h_ae).symm

private lemma norm_indicator_sub_measureReal_pow_le_one {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (B : Set E) (k : ℕ) (u : E) :
    ‖(B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B) ^ k‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_pow]
  refine pow_le_one₀ (abs_nonneg _) ?_
  have hp0 : 0 ≤ μ.real B := measureReal_nonneg
  have hp1 : μ.real B ≤ 1 := measureReal_le_one
  by_cases hu : u ∈ B
  · simp only [Set.indicator_of_mem hu]
    rw [abs_le]
    constructor <;> linarith
  · simp only [Set.indicator_of_notMem hu]
    rw [abs_le]
    constructor <;> linarith

private lemma integral_indicator_sub_measureReal_pow {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {B : Set E} (hB : MeasurableSet B) (k : ℕ) :
    ∫ u, (B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B) ^ k ∂μ =
      ((1 - μ.real B) ^ k - (-μ.real B) ^ k) * μ.real B + (-μ.real B) ^ k := by
  let p : ℝ := μ.real B
  have hpt : ∀ u : E, (B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B) ^ k =
      ((1 - p) ^ k - (-p) ^ k) * B.indicator (fun _ ↦ (1 : ℝ)) u + (-p) ^ k := fun u ↦ by
    dsimp only [p]
    by_cases hu : u ∈ B
    · simp only [Set.indicator_of_mem hu]
      ring
    · simp only [Set.indicator_of_notMem hu]
      ring
  simp_rw [hpt]
  rw [integral_add (((integrable_const (1 : ℝ)).indicator hB).const_mul _) (integrable_const _),
    integral_const_mul, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, one_smul]

private lemma integral_bernoulli_centered_abs_pow_le_mul {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {B : Set E} (hB : MeasurableSet B)
    {r : ℕ} (hr : 2 ≤ r) :
    ∫ u, |B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B| ^ r ∂μ ≤
      μ.real B * (1 - μ.real B) := by
  let p : ℝ := μ.real B
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h_pt : ∀ u : E, |B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B| ^ r =
      (1 - p) ^ r * B.indicator (fun _ ↦ (1 : ℝ)) u +
        p ^ r * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) u := fun u ↦ by
    dsimp only [p]
    by_cases hu : u ∈ B
    · have huc : u ∉ Bᶜ := fun h ↦ h hu
      rw [Set.indicator_of_mem hu, Set.indicator_of_notMem huc, mul_one, mul_zero, add_zero,
        abs_of_nonneg h1p0]
    · have huc : u ∈ Bᶜ := hu
      rw [Set.indicator_of_notMem hu, Set.indicator_of_mem huc, zero_sub, abs_neg,
        abs_of_nonneg hp0, mul_zero, mul_one, zero_add]
  simp_rw [h_pt]
  have hint1 : Integrable (fun u ↦ (1 - p) ^ r * B.indicator (fun _ ↦ (1 : ℝ)) u) μ :=
    ((integrable_const (1 : ℝ)).indicator hB).const_mul _
  have hint2 : Integrable (fun u ↦ p ^ r * Bᶜ.indicator (fun _ ↦ (1 : ℝ)) u) μ :=
    ((integrable_const (1 : ℝ)).indicator hB.compl).const_mul _
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_indicator hB, integral_indicator hB.compl, setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, probReal_compl_eq_one_sub hB]
  dsimp only [p] at hp0 hp1 h1p0 ⊢
  rcases r with _ | _ | d
  · omega
  · omega
  · have h_pow1 : (1 - μ.real B) ^ (d + 2) = (1 - μ.real B) ^ d * (1 - μ.real B) ^ 2 := by ring
    have h_pow2 : (μ.real B) ^ (d + 2) = (μ.real B) ^ (d + 1) * μ.real B := by ring
    have hle1 : (1 - μ.real B) ^ d ≤ 1 := pow_le_one₀ h1p0 (by linarith)
    have hle2 : (μ.real B) ^ (d + 1) ≤ μ.real B := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hp0 (pow_le_one₀ hp0 hp1)
    have hterm1 : (1 - μ.real B) ^ (d + 2) * μ.real B ≤ (1 - μ.real B) ^ 2 * μ.real B := by
      rw [h_pow1]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hle1) hp0
    have hterm2 : (μ.real B) ^ (d + 2) * (1 - μ.real B) ≤
        μ.real B * μ.real B * (1 - μ.real B) := by
      rw [h_pow2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle2 hp0) h1p0
    have halg : (1 - μ.real B) ^ 2 * μ.real B + μ.real B * μ.real B * (1 - μ.real B) =
        μ.real B * (1 - μ.real B) := by ring
    linarith

/-- For any measurable event $B \subseteq E$, coordinate index $j \in \kappa$, and integer
$s \ge 2$, the $s$-th absolute moment of the centered coordinate indicator
$\mathbf{1}_B(S_j) - \mu_{\mathbb{R}}(B)$ under $\mu^{\otimes \kappa}$ is bounded above by
$\mu_{\mathbb{R}}(B)(1 - \mu_{\mathbb{R}}(B))$. -/
theorem integral_abs_indicator_sub_measureReal_pow_pi_le_mul {E : Type*}
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {B : Set E}
    (hB : MeasurableSet B) {κ : Type*} [Fintype κ] (j : κ) {s : ℕ} (hs : 2 ≤ s) :
    ∫ S : κ → E, |B.indicator (fun _ ↦ (1 : ℝ)) (S j) - μ.real B| ^ s
      ∂Measure.pi (fun _ : κ ↦ μ) ≤ μ.real B * (1 - μ.real B) := by
  let g : E → ℝ := fun u ↦ |B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B| ^ s
  have hg_sub : Measurable (fun u ↦ B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B) :=
    (measurable_const.indicator hB).sub measurable_const
  have hg_meas : Measurable g := (continuous_abs.measurable.comp hg_sub).pow_const s
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) s), ← abs_pow, ← Real.norm_eq_abs]
    exact norm_indicator_sub_measureReal_pow_le_one μ B s u
  rw [integral_eval_pi j hg_int]
  exact integral_bernoulli_centered_abs_pow_le_mul μ hB hs

/-- For any measurable event $B \subseteq E$, coordinate index $j \in \kappa$, and integer
$s \ge 2$, the $s$-th absolute moment of the centered coordinate indicator
$\mathbf{1}_B(S_j) - \mu_{\mathbb{R}}(B)$ under $\mu^{\otimes \kappa}$ is bounded above by
$\mu_{\mathbb{R}}(B)$. -/
theorem integral_abs_indicator_sub_measureReal_pow_pi_le {E : Type*}
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {B : Set E}
    (hB : MeasurableSet B) {κ : Type*} [Fintype κ] (j : κ) {s : ℕ} (hs : 2 ≤ s) :
    ∫ S : κ → E, |B.indicator (fun _ ↦ (1 : ℝ)) (S j) - μ.real B| ^ s
      ∂Measure.pi (fun _ : κ ↦ μ) ≤ μ.real B := by
  refine (integral_abs_indicator_sub_measureReal_pow_pi_le_mul hB j hs).trans ?_
  have hp0 : 0 ≤ μ.real B := measureReal_nonneg
  nlinarith

/-- For any measurable event $B \subseteq E$, coordinate index $j \in \kappa$, and integer
$s \ge 1$, the $s$-th moment of the centered coordinate indicator
$\mathbf{1}_B(S_j) - \mu_{\mathbb{R}}(B)$ under $\mu^{\otimes \kappa}$ is bounded above by
$\mu_{\mathbb{R}}(B)$. -/
theorem integral_indicator_sub_measureReal_pow_pi_le {E : Type*}
    [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {B : Set E}
    (hB : MeasurableSet B) {κ : Type*} [Fintype κ] (j : κ) {s : ℕ} (hs : 1 ≤ s) :
    ∫ S : κ → E, (B.indicator (fun _ ↦ (1 : ℝ)) (S j) - μ.real B) ^ s
      ∂Measure.pi (fun _ : κ ↦ μ) ≤ μ.real B := by
  let g : E → ℝ := fun u ↦ (B.indicator (fun _ ↦ (1 : ℝ)) u - μ.real B) ^ s
  have hg_meas : Measurable g :=
    ((measurable_const.indicator hB).sub measurable_const).pow_const s
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall (norm_indicator_sub_measureReal_pow_le_one μ B s))
  rcases Nat.eq_or_lt_of_le hs with rfl | hs2
  · rw [integral_eval_pi j hg_int]
    have h0 : ∫ u, g u ∂μ = 0 :=
      (integral_indicator_sub_measureReal_pow μ hB 1).trans (by ring)
    exact h0.le.trans measureReal_nonneg
  · have h_abs_int : Integrable
        (fun S : κ → E ↦ |B.indicator (fun _ ↦ (1 : ℝ)) (S j) - μ.real B| ^ s)
        (Measure.pi fun _ : κ ↦ μ) := by
      simpa only [g, abs_pow] using (integrable_eval_pi j hg_int).abs
    refine (integral_mono (integrable_eval_pi j hg_int) h_abs_int fun S ↦ ?_).trans
      (integral_abs_indicator_sub_measureReal_pow_pi_le hB j hs2)
    exact (le_abs_self _).trans_eq (abs_pow _ s)

/-- If $\mu$ has local cell density
$\mu\rvert_C = (\nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f))\rvert_C$ on a measurable set
$C$ of finite $\nu$-measure and $f \le K$ $\nu$-a.e. on $C$ with $K \ge 0$, then
$\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$. -/
theorem measureReal_le_mul_of_restrict_withDensity {E : Type*} [MeasurableSpace E]
    (ν μ : Measure E) {f : E → ℝ} {C : Set E} (hC : MeasurableSet C) (hfin : ν C ≠ ⊤)
    (hμC : μ.restrict C = (ν.withDensity fun t ↦ ENNReal.ofReal (f t)).restrict C)
    {K : ℝ} (hK : 0 ≤ K) (hfK : ∀ᵐ t ∂ν.restrict C, f t ≤ K) :
    μ.real C ≤ K * ν.real C := by
  have h_eq : μ C = (ν.withDensity fun t ↦ ENNReal.ofReal (f t)) C := by
    rw [← Measure.restrict_apply_univ (μ := μ) C, hμC, Measure.restrict_apply_univ]
  rw [Measure.real, h_eq, withDensity_apply _ hC]
  have hle : (∫⁻ t in C, ENNReal.ofReal (f t) ∂ν) ≤ ∫⁻ _ in C, ENNReal.ofReal K ∂ν :=
    lintegral_mono_ae (hfK.mono fun _ ht ↦ ENNReal.ofReal_le_ofReal ht)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hle
  have htop : ENNReal.ofReal K * ν C ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  exact (ENNReal.toReal_mono htop hle).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, Measure.real])

/-- If $\mu$ has local cell density
$\mu\rvert_C = (\nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f))\rvert_C$ on a measurable set
$C$ of finite $\nu$-measure and $0 \le f \le K$ $\nu$-a.e. on $C$ for an arbitrary constant
$K \in \mathbb{R}$, then $\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$. -/
theorem measureReal_le_mul_of_restrict_withDensity_of_nonneg {E : Type*} [MeasurableSpace E]
    (ν μ : Measure E) {f : E → ℝ} {C : Set E} (hC : MeasurableSet C) (hfin : ν C ≠ ⊤)
    (hμC : μ.restrict C = (ν.withDensity fun t ↦ ENNReal.ofReal (f t)).restrict C)
    (hf_nn : ∀ᵐ t ∂ν.restrict C, 0 ≤ f t) {K : ℝ} (hfK : ∀ᵐ t ∂ν.restrict C, f t ≤ K) :
    μ.real C ≤ K * ν.real C := by
  by_cases h0 : ν C = 0
  · have h_eq : μ C = (ν.withDensity fun t ↦ ENNReal.ofReal (f t)) C := by
      rw [← Measure.restrict_apply_univ (μ := μ) C, hμC, Measure.restrict_apply_univ]
    rw [Measure.real, h_eq, withDensity_apply _ hC, Measure.restrict_eq_zero.mpr h0,
      lintegral_zero_measure, ENNReal.toReal_zero, Measure.real, h0, ENNReal.toReal_zero, mul_zero]
  · have hK : 0 ≤ K := by
      by_contra hK_neg
      push Not at hK_neg
      have h_empty : ∀ᵐ t ∂ν.restrict C, False :=
        (hf_nn.and hfK).mono fun _ ⟨ht0, htK⟩ ↦ by linarith
      rw [ae_iff] at h_empty
      simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at h_empty
      exact h0 h_empty
    exact measureReal_le_mul_of_restrict_withDensity ν μ hC hfin hμC hK hfK

/-- If $f \le K$ $\nu$-a.e. on a measurable set $C$ of finite $\nu$-measure with $K \ge 0$, then
the density measure $\mu = \nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ satisfies
$\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$. -/
theorem measureReal_withDensity_le_mul {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f : E → ℝ} {C : Set E} (hC : MeasurableSet C) (hfin : ν C ≠ ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ᵐ t ∂ν.restrict C, f t ≤ K) :
    (ν.withDensity fun t ↦ ENNReal.ofReal (f t)).real C ≤ K * ν.real C :=
  measureReal_le_mul_of_restrict_withDensity ν _ hC hfin rfl hK hfK

/-- If $0 \le f \le K$ $\nu$-a.e. on a measurable set $C$ of finite $\nu$-measure for an arbitrary
constant $K \in \mathbb{R}$, then $\mu = \nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$
satisfies $\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$. -/
theorem measureReal_withDensity_le_mul_of_nonneg {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {f : E → ℝ} {C : Set E} (hC : MeasurableSet C) (hfin : ν C ≠ ⊤)
    (hf_nn : ∀ᵐ t ∂ν.restrict C, 0 ≤ f t) {K : ℝ} (hfK : ∀ᵐ t ∂ν.restrict C, f t ≤ K) :
    (ν.withDensity fun t ↦ ENNReal.ofReal (f t)).real C ≤ K * ν.real C :=
  measureReal_le_mul_of_restrict_withDensity_of_nonneg ν _ hC hfin rfl hf_nn hfK

end PaperLib.ProbabilityTheory

end EmpiricalFrequencyCenteredMoments

section PartitionHistogramFourthMoment

open MeasureTheory ProbabilityTheory

namespace PaperLib.ProbabilityTheory

private lemma integral_pow_mul_pow_of_indepFun {α : Type*} [MeasurableSpace α]
    {P : Measure α} {X Y : α → ℝ} (hind : IndepFun X Y P)
    (hX : Measurable X) (hY : Measurable Y) (r s : ℕ) :
    ∫ ω, (X ω) ^ r * (Y ω) ^ s ∂P =
      (∫ ω, (X ω) ^ r ∂P) * ∫ ω, (Y ω) ^ s ∂P := by
  simpa [Function.comp_def] using
    (hind.comp (measurable_id.pow_const r) (measurable_id.pow_const s))
      |>.integral_fun_mul_eq_mul_integral
        ((hX.pow_const r).aestronglyMeasurable) ((hY.pow_const s).aestronglyMeasurable)

/-- **Exact fourth central moment of empirical event frequencies**: for a nonempty finite index type
$\kappa$ and any measurable event $B \subseteq E$ with $p = \mu_{\mathbb{R}}(B)$,
$\mathbb{E}[(\widehat{\mu}_{\kappa,\mathbb{R}}(S)(B) - p)^4] =
\frac{3(|\kappa| - 1) p^2 (1 - p)^2 + p(1 - p)(1 - 3p(1 - p))}{|\kappa|^3}$. -/
theorem integral_empiricalFiniteMeasure_real_sub_pow_four {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : MeasurableSet B) :
    ∫ S : κ → E,
        ((TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B - μ.real B) ^ 4
      ∂Measure.pi (fun _ : κ ↦ μ) =
      (3 * ((Fintype.card κ : ℝ) - 1) * (μ.real B) ^ 2 * (1 - μ.real B) ^ 2 +
        μ.real B * (1 - μ.real B) * (1 - 3 * μ.real B * (1 - μ.real B))) /
        (Fintype.card κ : ℝ) ^ 3 := by
  classical
  let p : ℝ := μ.real B
  let g : E → ℝ := fun u ↦ B.indicator (fun _ ↦ (1 : ℝ)) u - p
  have hg_meas : Measurable g := (measurable_const.indicator hB).sub measurable_const
  have hg_bdd : ∀ k : ℕ, ∀ u : E, ‖(g u) ^ k‖ ≤ 1 :=
    norm_indicator_sub_measureReal_pow_le_one μ B
  have hg1 : ∫ u, g u ∂μ = 0 := by
    simpa [g, p] using (integral_indicator_sub_measureReal_pow μ hB 1).trans (by ring)
  have hg2 : ∫ u, (g u) ^ 2 ∂μ = p * (1 - p) := by
    dsimp only [g, p]
    rw [integral_indicator_sub_measureReal_pow μ hB 2]
    ring
  have hg4 : ∫ u, (g u) ^ 4 ∂μ = p * (1 - p) * (1 - 3 * p * (1 - p)) := by
    dsimp only [g, p]
    rw [integral_indicator_sub_measureReal_pow μ hB 4]
    ring
  let μκ : Measure (κ → E) := Measure.pi fun _ : κ ↦ μ
  let Z : κ → (κ → E) → ℝ := fun j S ↦ g (S j)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ hg_meas.comp (measurable_pi_apply j)
  have hZ_indep : iIndepFun Z μκ := iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
  have hg_int_pow : ∀ k : ℕ, Integrable (fun u ↦ (g u) ^ k) μ := fun k ↦
    Integrable.of_bound ((hg_meas.pow_const k).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall (hg_bdd k))
  have hZ_int_pow : ∀ (j : κ) (k : ℕ), Integrable (fun S ↦ (Z j S) ^ k) μκ := fun j k ↦
    integrable_eval_pi j (hg_int_pow k)
  have hZ_exp_pow : ∀ (j : κ) (k : ℕ), ∫ S, (Z j S) ^ k ∂μκ = ∫ u, (g u) ^ k ∂μ := fun j k ↦
    integral_eval_pi j (hg_int_pow k)
  have h_sum4 : ∀ t : Finset κ,
      ∫ S, (∑ j ∈ t, Z j S) ^ 4 ∂μκ =
        3 * ((t.card : ℝ) * ((t.card : ℝ) - 1)) * (p * (1 - p)) ^ 2 +
          (t.card : ℝ) * (p * (1 - p) * (1 - 3 * p * (1 - p))) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      let U : (κ → E) → ℝ := fun S ↦ ∑ j ∈ t, Z j S
      have hind_ta : IndepFun U (Z a) μκ :=
        indepFun_finset_sum_of_notMem hZ_indep (fun j ↦ (hZ_meas j).aemeasurable) hat
      have hU_meas : Measurable U := Finset.measurable_sum t fun j _ ↦ hZ_meas j
      have hU_bdd : ∀ k : ℕ, ∀ S, ‖(U S) ^ k‖ ≤ (t.card : ℝ) ^ k := fun k S ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
        calc |∑ j ∈ t, Z j S|
          _ ≤ ∑ j ∈ t, |Z j S| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ t, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            simpa [Real.norm_eq_abs] using hg_bdd 1 (S j)
          _ = t.card := by simp
      have hU_int : ∀ k : ℕ, Integrable (fun S ↦ (U S) ^ k) μκ := fun k ↦
        Integrable.of_bound ((hU_meas.pow_const k).aestronglyMeasurable) ((t.card : ℝ) ^ k)
          (Filter.Eventually.of_forall (hU_bdd k))
      have hU_exp1 : ∫ S, U S ∂μκ = 0 := by
        dsimp [U]
        rw [integral_finsetSum t fun j _ ↦ by simpa using hZ_int_pow j 1]
        exact Finset.sum_eq_zero fun j _ ↦ by simpa [hg1] using hZ_exp_pow j 1
      have hU_exp2 : ∫ S, (U S) ^ 2 ∂μκ = (t.card : ℝ) * (p * (1 - p)) := by
        have h_varU : variance U μκ = ∑ j ∈ t, variance (Z j) μκ := by
          dsimp [U]
          have h_sum_fn : (fun S ↦ ∑ j ∈ t, Z j S) = ∑ j ∈ t, Z j := by
            ext S
            simp
          rw [h_sum_fn]
          refine IndepFun.variance_sum (fun j _ ↦ (memLp_two_iff_integrable_sq
            (hZ_meas j).aestronglyMeasurable).mpr (hZ_int_pow j 2)) ?_
          intro i _ j _ hij
          exact hZ_indep.indepFun hij
        have h_varU_eq : variance U μκ = ∫ S, (U S) ^ 2 ∂μκ :=
          variance_of_integral_eq_zero hU_meas.aemeasurable hU_exp1
        have h_varZ : ∀ j : κ, variance (Z j) μκ = p * (1 - p) := fun j ↦ by
          rw [variance_of_integral_eq_zero (hZ_meas j).aemeasurable
            (by simpa [hg1] using hZ_exp_pow j 1), hZ_exp_pow j 2, hg2]
        rw [← h_varU_eq, h_varU]
        simp [h_varZ]
      have h_cross31 : ∫ S, (U S) ^ 3 * Z a S ∂μκ = 0 := by
        have heq := integral_pow_mul_pow_of_indepFun hind_ta hU_meas (hZ_meas a) 3 1
        have hZa1 : ∫ S, Z a S ∂μκ = 0 := by simpa [hg1] using hZ_exp_pow a 1
        simpa [hZa1] using heq
      have h_cross13 : ∫ S, U S * (Z a S) ^ 3 ∂μκ = 0 := by
        have heq := integral_pow_mul_pow_of_indepFun hind_ta hU_meas (hZ_meas a) 1 3
        simpa [hU_exp1] using heq
      have h_cross22 : ∫ S, (U S) ^ 2 * (Z a S) ^ 2 ∂μκ =
          (t.card : ℝ) * (p * (1 - p)) ^ 2 := by
        rw [integral_pow_mul_pow_of_indepFun hind_ta hU_meas (hZ_meas a) 2 2, hU_exp2,
          hZ_exp_pow a 2, hg2]
        ring
      have hi0 : Integrable (fun S ↦ (U S) ^ 4) μκ := hU_int 4
      have hi1 : Integrable (fun S ↦ 4 * ((U S) ^ 3 * Z a S)) μκ :=
        ((hind_ta.comp (measurable_id.pow_const 3) measurable_id).integrable_mul
          (hU_int 3) (by simpa using hZ_int_pow a 1)).const_mul 4
      have hi2 : Integrable (fun S ↦ 6 * ((U S) ^ 2 * (Z a S) ^ 2)) μκ :=
        ((hind_ta.comp (measurable_id.pow_const 2)
          (measurable_id.pow_const 2)).integrable_mul (hU_int 2) (hZ_int_pow a 2)).const_mul 6
      have hi3 : Integrable (fun S ↦ 4 * (U S * (Z a S) ^ 3)) μκ :=
        ((hind_ta.comp measurable_id (measurable_id.pow_const 3)).integrable_mul
          (by simpa using hU_int 1) (hZ_int_pow a 3)).const_mul 4
      have hi4 : Integrable (fun S ↦ (Z a S) ^ 4) μκ := hZ_int_pow a 4
      have hi01 : Integrable (fun S ↦ (U S) ^ 4 + 4 * ((U S) ^ 3 * Z a S)) μκ := hi0.add hi1
      have hi23 : Integrable (fun S ↦ 6 * ((U S) ^ 2 * (Z a S) ^ 2) +
          4 * (U S * (Z a S) ^ 3)) μκ := hi2.add hi3
      have hi0123 : Integrable (fun S ↦ ((U S) ^ 4 + 4 * ((U S) ^ 3 * Z a S)) +
          (6 * ((U S) ^ 2 * (Z a S) ^ 2) + 4 * (U S * (Z a S) ^ 3))) μκ := hi01.add hi23
      have h_binom : (fun S ↦ (∑ j ∈ insert a t, Z j S) ^ 4) =
          fun S ↦ (((U S) ^ 4 + 4 * ((U S) ^ 3 * Z a S)) +
            (6 * ((U S) ^ 2 * (Z a S) ^ 2) + 4 * (U S * (Z a S) ^ 3))) + (Z a S) ^ 4 := by
        ext S
        rw [Finset.sum_insert hat]
        dsimp only [U]
        ring
      have hZa4 : ∫ S, (Z a S) ^ 4 ∂μκ = p * (1 - p) * (1 - 3 * p * (1 - p)) := by
        simpa [hg4] using hZ_exp_pow a 4
      have hU4 : ∫ S, (U S) ^ 4 ∂μκ =
          3 * ((t.card : ℝ) * ((t.card : ℝ) - 1)) * (p * (1 - p)) ^ 2 +
            (t.card : ℝ) * (p * (1 - p) * (1 - 3 * p * (1 - p))) := ih
      rw [h_binom, integral_add hi0123 hi4, integral_add hi01 hi23, integral_add hi0 hi1,
        integral_add hi2 hi3, integral_const_mul, integral_const_mul, integral_const_mul,
        hU4, h_cross31, h_cross22, h_cross13, hZa4,
        Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one]
      ring
  have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have h_emp_eq : (fun S : κ → E ↦
      ((TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B - μ.real B) ^ 4) =
      fun S ↦ ((Fintype.card κ : ℕ) : ℝ)⁻¹ ^ 4 * (∑ j : κ, Z j S) ^ 4 := by
    ext S
    rw [empiricalFiniteMeasure_real_sub_eq_inv_mul_sum S hB (μ.real B), mul_pow]
  change ∫ S, ((TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B - μ.real B) ^ 4
    ∂μκ = _
  rw [h_emp_eq, integral_const_mul, h_sum4 Finset.univ]
  simp only [Finset.card_univ]
  have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := hcard_pos.ne'
  dsimp [p]
  field_simp [hcard_ne]

/-- Factored form of the exact fourth central moment of empirical event frequencies over a nonempty
finite index type $\kappa$:
$\mathbb{E}[(\widehat{\mu}_{\kappa,\mathbb{R}}(S)(B) - p)^4] =
\frac{p(1 - p)[1 + 3(|\kappa| - 2)p(1 - p)]}{|\kappa|^3}$. -/
theorem integral_empiricalFiniteMeasure_real_sub_pow_four_factored {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] [Nonempty κ]
    {B : Set E} (hB : MeasurableSet B) :
    ∫ S : κ → E,
        ((TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real B - μ.real B) ^ 4
      ∂Measure.pi (fun _ : κ ↦ μ) =
      μ.real B * (1 - μ.real B) *
        (1 + 3 * ((Fintype.card κ : ℝ) - 2) * μ.real B * (1 - μ.real B)) /
        (Fintype.card κ : ℝ) ^ 3 := by
  rw [integral_empiricalFiniteMeasure_real_sub_pow_four μ hB]
  ring

/-- **Exact fourth central moment of `partitionHistogram`**: for a nonempty finite index type
$\kappa$ and $x \in C \in P$ in a pairwise-disjoint family $P$ with $C$ measurable and
$p = \mu_{\mathbb{R}}(C)$,
$\mathbb{E}[(f_S(x) - \mathbb{E}[f_S(x)])^4] =
\frac{3(|\kappa| - 1) p^2 (1 - p)^2 + p(1 - p)(1 - 3p(1 - p))}{|\kappa|^3 \nu_{\mathbb{R}}(C)^4}$.
-/
theorem integral_partitionHistogram_sub_pow_four {E : Type*} [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, (partitionHistogram P ν S x -
        ∫ S' : κ → E, partitionHistogram P ν S' x ∂Measure.pi (fun _ : κ ↦ μ)) ^ 4
      ∂Measure.pi (fun _ : κ ↦ μ) =
      (3 * ((Fintype.card κ : ℝ) - 1) * (μ.real C) ^ 2 * (1 - μ.real C) ^ 2 +
        μ.real C * (1 - μ.real C) * (1 - 3 * μ.real C * (1 - μ.real C))) /
        ((Fintype.card κ : ℝ) ^ 3 * (ν.real C) ^ 4) := by
  by_cases hν : ν.real C = 0
  · have h_zero : ∀ S : κ → E, partitionHistogram P ν S x = 0 := fun S ↦ by
      rw [partitionHistogram_eq_of_mem hdisj ν S hCP hx, hν, div_zero]
    simp_rw [h_zero]
    simp [hν]
  · rw [integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx]
    have h_pt : (fun S : κ → E ↦ (partitionHistogram P ν S x - μ.real C / ν.real C) ^ 4) =
        fun S ↦ (ν.real C)⁻¹ ^ 4 *
          ((TauCeti.Probability.empiricalFiniteMeasure S : Measure E).real C - μ.real C) ^ 4 := by
      ext S
      rw [partitionHistogram_eq_of_mem hdisj ν S hCP hx, ← sub_div, div_eq_inv_mul, mul_pow]
    rw [h_pt, integral_const_mul, integral_empiricalFiniteMeasure_real_sub_pow_four μ hC_meas]
    have hcard_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcard_ne, hν]

/-- Factored form of the fourth central moment of `partitionHistogram` over a nonempty finite index
type $\kappa$:
$\mathbb{E}[(f_S(x) - \mathbb{E}[f_S(x)])^4] =
\frac{p(1 - p)[1 + 3(|\kappa| - 2)p(1 - p)]}{|\kappa|^3 \nu_{\mathbb{R}}(C)^4}$ where
$p = \mu_{\mathbb{R}}(C)$. -/
theorem integral_partitionHistogram_sub_pow_four_factored {E : Type*} [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] [Nonempty κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, (partitionHistogram P ν S x -
        ∫ S' : κ → E, partitionHistogram P ν S' x ∂Measure.pi (fun _ : κ ↦ μ)) ^ 4
      ∂Measure.pi (fun _ : κ ↦ μ) =
      μ.real C * (1 - μ.real C) *
        (1 + 3 * ((Fintype.card κ : ℝ) - 2) * μ.real C * (1 - μ.real C)) /
        ((Fintype.card κ : ℝ) ^ 3 * (ν.real C) ^ 4) := by
  rw [integral_partitionHistogram_sub_pow_four hdisj ν μ hCP hC_meas hx]
  ring

end PaperLib.ProbabilityTheory

end PartitionHistogramFourthMoment

section PartitionHistogramCentralMoments

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-- **Even central moment Rosenthal bound for `partitionHistogram`**: for any integer $m \ge 1$,
any finite index type $\kappa$, and any $x \in C \in P$ in a pairwise-disjoint family $P$ with $C$
measurable and $\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$,
$\mathbb{E}[(f_S(x) - \mathbb{E}[f_S(x)])^{2m}] \le
\mathrm{rosenthalEvenConst}(m) \bigl(K^m (|\kappa| \nu_{\mathbb{R}}(C))^{-m} +
K (|\kappa| \nu_{\mathbb{R}}(C))^{-(2m - 1)}\bigr)$. -/
theorem integral_partitionHistogram_sub_pow_two_mul_le {E : Type*} [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) {κ : Type*} [Fintype κ] {C : Set E} (hCP : C ∈ P)
    (hC_meas : MeasurableSet C) {K : ℝ} (hμ_le : μ.real C ≤ K * ν.real C) {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, (partitionHistogram P ν S x -
        ∫ S' : κ → E, partitionHistogram P ν S' x ∂Measure.pi (fun _ : κ ↦ μ)) ^ (2 * m)
      ∂Measure.pi (fun _ : κ ↦ μ) ≤
      rosenthalEvenConst m *
        (K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m +
          K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1)) := by
  have hm_ne : m ≠ 0 := by omega
  have h2m_ne : 2 * m ≠ 0 := by omega
  have h2m1_ne : 2 * m - 1 ≠ 0 := by omega
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h_zero : ∀ S : κ → E, partitionHistogram P ν S x = 0 := fun S ↦
      partitionHistogram_of_isEmpty P ν S x
    simp_rw [h_zero]
    simp [Fintype.card_eq_zero, zero_pow hm_ne, zero_pow h2m_ne, zero_pow h2m1_ne]
  by_cases hν : ν.real C = 0
  · have h_zero : ∀ S : κ → E, partitionHistogram P ν S x = 0 := fun S ↦ by
      rw [partitionHistogram_eq_of_mem hdisj ν S hCP hx, hν, div_zero]
    simp_rw [h_zero]
    simp [hν, zero_pow hm_ne, zero_pow h2m_ne, zero_pow h2m1_ne]
  · have hν_pos : 0 < ν.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hν)
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have hscale_pos : 0 < (Fintype.card κ : ℝ) * ν.real C := mul_pos hcard_pos hν_pos
    let p : ℝ := μ.real C
    let g : E → ℝ := fun u ↦ C.indicator (fun _ ↦ (1 : ℝ)) u - p
    let μκ : Measure (κ → E) := Measure.pi fun _ : κ ↦ μ
    let Z : κ → (κ → E) → ℝ := fun j S ↦ g (S j)
    have hg_meas : Measurable g := (measurable_const.indicator hC_meas).sub measurable_const
    have hg_bdd : ∀ k : ℕ, ∀ u : E, ‖(g u) ^ k‖ ≤ 1 :=
      norm_indicator_sub_measureReal_pow_le_one μ C
    have hZ_indep : iIndepFun Z μκ := iIndepFun_pi fun _ ↦ hg_meas.aemeasurable
    have hg_int_pow : ∀ k : ℕ, Integrable (fun u ↦ (g u) ^ k) μ := fun k ↦
      Integrable.of_bound ((hg_meas.pow_const k).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall (hg_bdd k))
    have hg_int1 : Integrable g μ := by simpa using hg_int_pow 1
    have hZ_int1 : ∀ j ∈ (Finset.univ : Finset κ), Integrable (Z j) μκ := fun j _ ↦
      integrable_eval_pi j hg_int1
    have hZ_int2m : ∀ j ∈ (Finset.univ : Finset κ),
        Integrable (fun S ↦ (Z j S) ^ (2 * m)) μκ := fun j _ ↦
      integrable_eval_pi j (hg_int_pow (2 * m))
    have hg1 : ∫ u, g u ∂μ = 0 := by
      simpa [g, p] using (integral_indicator_sub_measureReal_pow μ hC_meas 1).trans (by ring)
    have hZ_zero : ∀ j ∈ (Finset.univ : Finset κ), ∫ S, Z j S ∂μκ = 0 := fun j _ ↦
      (integral_eval_pi j hg_int1).trans hg1
    have h_ros := integral_sum_pow_two_mul_le hZ_indep hm Finset.univ hZ_int1 hZ_int2m hZ_zero
    have hsum_even_le : ∀ r : ℕ, 1 ≤ r →
        (∑ j : κ, ∫ S, (Z j S) ^ (2 * r) ∂μκ) ≤
          (Fintype.card κ : ℝ) * K * ν.real C := fun r hr ↦ by
      have hZr_le : ∀ j : κ, ∫ S, (Z j S) ^ (2 * r) ∂μκ ≤ p := fun j ↦ by
        have heq : ∫ S, (Z j S) ^ (2 * r) ∂μκ =
            ∫ S, |C.indicator (fun _ ↦ (1 : ℝ)) (S j) - μ.real C| ^ (2 * r) ∂μκ := by
          congr 1
          ext S
          dsimp only [Z, g, p]
          rw [pow_mul, pow_mul, sq_abs]
        rw [heq]
        exact integral_abs_indicator_sub_measureReal_pow_pi_le hC_meas j (by omega)
      calc (∑ j : κ, ∫ S, (Z j S) ^ (2 * r) ∂μκ)
        _ ≤ ∑ _ : κ, p := Finset.sum_le_sum fun j _ ↦ hZr_le j
        _ = (Fintype.card κ : ℝ) * p := by simp [nsmul_eq_mul]
        _ ≤ (Fintype.card κ : ℝ) * (K * ν.real C) :=
          mul_le_mul_of_nonneg_left hμ_le (Nat.cast_nonneg _)
        _ = (Fintype.card κ : ℝ) * K * ν.real C := by ring
    have hsum2_le : (∑ j : κ, ∫ S, (Z j S) ^ 2 ∂μκ) ≤ (Fintype.card κ : ℝ) * K * ν.real C := by
      simpa using hsum_even_le 1 le_rfl
    have hsum2m_le : (∑ j : κ, ∫ S, (Z j S) ^ (2 * m) ∂μκ) ≤
        (Fintype.card κ : ℝ) * K * ν.real C :=
      hsum_even_le m hm
    have hsum2_nn : 0 ≤ ∑ j : κ, ∫ S, (Z j S) ^ 2 ∂μκ :=
      Finset.sum_nonneg fun j _ ↦ integral_nonneg fun S ↦ sq_nonneg _
    rw [integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx]
    have h_pt : (fun S : κ → E ↦ (partitionHistogram P ν S x - μ.real C / ν.real C) ^ (2 * m)) =
        fun S ↦ ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) * (∑ j : κ, Z j S) ^ (2 * m) := by
      ext S
      have h1 : partitionHistogram P ν S x - μ.real C / ν.real C =
          ((Fintype.card κ : ℝ) * ν.real C)⁻¹ * ∑ j : κ, Z j S := by
        rw [partitionHistogram_eq_of_mem hdisj ν S hCP hx, ← sub_div,
          empiricalFiniteMeasure_real_sub_eq_inv_mul_sum S hC_meas (μ.real C),
          div_eq_mul_inv, mul_inv_rev]
        dsimp only [Z, g, p]
        ring
      rw [h1, mul_pow]
    change ∫ S, (partitionHistogram P ν S x - μ.real C / ν.real C) ^ (2 * m) ∂μκ ≤ _
    rw [h_pt, integral_const_mul]
    have h_ros_scaled :
        ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) * ∫ S, (∑ j : κ, Z j S) ^ (2 * m) ∂μκ ≤
          ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) * (rosenthalEvenConst m *
            (((Fintype.card κ : ℝ) * K * ν.real C) ^ m +
              (Fintype.card κ : ℝ) * K * ν.real C)) := by
      refine mul_le_mul_of_nonneg_left (h_ros.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (add_le_add (pow_le_pow_left₀ hsum2_nn hsum2_le m) hsum2m_le)
        (rosenthalEvenConst_nonneg m)
    refine h_ros_scaled.trans_eq ?_
    have h_alg1 : ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) *
        ((Fintype.card κ : ℝ) * K * ν.real C) ^ m =
        K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m := by
      have h2m : 2 * m = m + m := two_mul m
      have hprod : ((Fintype.card κ : ℝ) * K * ν.real C) ^ m =
          K ^ m * ((Fintype.card κ : ℝ) * ν.real C) ^ m := by
        have : (Fintype.card κ : ℝ) * K * ν.real C = K * ((Fintype.card κ : ℝ) * ν.real C) := by
          ring
        rw [this, mul_pow]
      rw [h2m, pow_add, hprod]
      have hcancel : ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m *
          ((Fintype.card κ : ℝ) * ν.real C) ^ m = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hscale_pos.ne', one_pow]
      calc ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m *
            (K ^ m * ((Fintype.card κ : ℝ) * ν.real C) ^ m)
        _ = K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m *
            (((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m *
              ((Fintype.card κ : ℝ) * ν.real C) ^ m) := by ring
        _ = K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m := by rw [hcancel, mul_one]
    have h_alg2 : ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) *
        ((Fintype.card κ : ℝ) * K * ν.real C) =
        K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1) := by
      have h2m1 : 2 * m = (2 * m - 1) + 1 := by omega
      rw [h2m1, pow_succ]
      calc ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1) *
            ((Fintype.card κ : ℝ) * ν.real C)⁻¹ *
            ((Fintype.card κ : ℝ) * K * ν.real C)
        _ = K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1) *
            (((Fintype.card κ : ℝ) * ν.real C)⁻¹ *
              ((Fintype.card κ : ℝ) * ν.real C)) := by ring
        _ = K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1) := by
          rw [inv_mul_cancel₀ hscale_pos.ne', mul_one]
    calc ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) * (rosenthalEvenConst m *
          (((Fintype.card κ : ℝ) * K * ν.real C) ^ m +
            (Fintype.card κ : ℝ) * K * ν.real C))
      _ = rosenthalEvenConst m *
          (((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) *
              ((Fintype.card κ : ℝ) * K * ν.real C) ^ m +
            ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m) *
              ((Fintype.card κ : ℝ) * K * ν.real C)) := by ring
      _ = rosenthalEvenConst m *
          (K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m +
            K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1)) := by rw [h_alg1, h_alg2]

/-- Local cell-restricted density specialization of
`integral_partitionHistogram_sub_pow_two_mul_le`: if
$\mu\rvert_C = (\nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f))\rvert_C$ on a measurable cell
$C \in P$ of finite $\nu$-measure and $f \le K$ $\nu$-a.e. on $C$ with $K \ge 0$, then the
$2m$-th central moment of `partitionHistogram` under $\mu^{\otimes \kappa}$ satisfies the Rosenthal
bound. -/
theorem integral_partitionHistogram_of_restrict_withDensity_sub_pow_two_mul_le {E : Type*}
    [MeasurableSpace E] {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E)
    [IsProbabilityMeasure μ] {f : E → ℝ} {m : ℕ} (hm : 1 ≤ m) {κ : Type*} [Fintype κ]
    {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C) (hfin : ν C ≠ ⊤)
    (hμC : μ.restrict C = (ν.withDensity fun t ↦ ENNReal.ofReal (f t)).restrict C)
    {K : ℝ} (hK : 0 ≤ K) (hfK : ∀ᵐ t ∂ν.restrict C, f t ≤ K) {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, (partitionHistogram P ν S x -
        ∫ S' : κ → E, partitionHistogram P ν S' x ∂Measure.pi (fun _ : κ ↦ μ)) ^ (2 * m)
      ∂Measure.pi (fun _ : κ ↦ μ) ≤
      rosenthalEvenConst m *
        (K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m +
          K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1)) :=
  integral_partitionHistogram_sub_pow_two_mul_le hdisj ν μ hm hCP hC_meas
    (measureReal_le_mul_of_restrict_withDensity ν μ hC_meas hfin hμC hK hfK) hx

/-- Density specialization of `integral_partitionHistogram_sub_pow_two_mul_le`: if $f \le K$
$\nu$-a.e. on a measurable cell $C \in P$ of finite $\nu$-measure with $K \ge 0$, then the $2m$-th
central moment of `partitionHistogram` under
$(\nu.\mathrm{withDensity}(\mathrm{ofReal} \circ f))^{\otimes \kappa}$ satisfies the Rosenthal
bound. -/
theorem integral_partitionHistogram_withDensity_sub_pow_two_mul_le {E : Type*} [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν : Measure E) {f : E → ℝ}
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {m : ℕ} (hm : 1 ≤ m) {κ : Type*} [Fintype κ] {C : Set E} (hCP : C ∈ P)
    (hC_meas : MeasurableSet C) (hfin : ν C ≠ ⊤) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ᵐ t ∂ν.restrict C, f t ≤ K) {x : E} (hx : x ∈ C) :
    ∫ S : κ → E, (partitionHistogram P ν S x -
        ∫ S' : κ → E, partitionHistogram P ν S' x
          ∂Measure.pi (fun _ : κ ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) ^ (2 * m)
      ∂Measure.pi (fun _ : κ ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t)) ≤
      rosenthalEvenConst m *
        (K ^ m * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ m +
          K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ ^ (2 * m - 1)) :=
  integral_partitionHistogram_sub_pow_two_mul_le hdisj ν _ hm hCP hC_meas
    (measureReal_withDensity_le_mul ν hC_meas hfin hK hfK) hx

/-- Quantitative eventual $2m$-th central moment bound along a filter $l$ under
$c \le N_k \nu_{\mathbb{R}}(C_k)$ ($c > 0$) and $\mu_{\mathbb{R}}(C_k) \le K \nu_{\mathbb{R}}(C_k)$
($K \ge 0$). -/
theorem eventually_integral_partitionHistogram_sub_pow_two_mul_le {E : Type*} [MeasurableSpace E]
    {ν μ : Measure E} [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 ≤ K)
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    {m : ℕ} (hm : 1 ≤ m)
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hμ_le : ∀ᶠ k in l, μ.real (C k) ≤ K * ν.real (C k))
    {c : ℝ} (hc : 0 < c) (hlower : ∀ᶠ k in l, c ≤ (N k : ℝ) * ν.real (C k)) :
    ∀ᶠ k in l,
      ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x -
          ∫ S' : Fin (N k) → E, partitionHistogram (P k) ν S' x
            ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) ^ (2 * m)
        ∂Measure.pi (fun _ : Fin (N k) ↦ μ) ≤
        rosenthalEvenConst m * (K ^ m + K * c⁻¹ ^ (m - 1)) *
          ((N k : ℝ) * ν.real (C k))⁻¹ ^ m := by
  filter_upwards [hdisj, hCP, hx, hmeas, hμ_le, hlower] with
    k hdisjk hCPk hxk hmeask hμk hck
  have h_main := integral_partitionHistogram_sub_pow_two_mul_le (κ := Fin (N k))
    hdisjk ν μ hm hCPk hmeask hμk hxk
  simp only [Fintype.card_fin] at h_main
  have h_inv_le : ((N k : ℝ) * ν.real (C k))⁻¹ ≤ c⁻¹ := inv_anti₀ hc hck
  have h_pow_split : ((N k : ℝ) * ν.real (C k))⁻¹ ^ (2 * m - 1) ≤
      c⁻¹ ^ (m - 1) * ((N k : ℝ) * ν.real (C k))⁻¹ ^ m := by
    have h_exp : 2 * m - 1 = (m - 1) + m := by omega
    have hscale_pos : 0 < (N k : ℝ) * ν.real (C k) := lt_of_lt_of_le hc hck
    rw [h_exp, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h_inv_le (m - 1)) (by positivity)
  calc ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x -
        ∫ S' : Fin (N k) → E, partitionHistogram (P k) ν S' x
          ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) ^ (2 * m)
        ∂Measure.pi (fun _ : Fin (N k) ↦ μ)
    _ ≤ rosenthalEvenConst m *
        (K ^ m * ((N k : ℝ) * ν.real (C k))⁻¹ ^ m +
          K * ((N k : ℝ) * ν.real (C k))⁻¹ ^ (2 * m - 1)) := h_main
    _ ≤ rosenthalEvenConst m *
        (K ^ m * ((N k : ℝ) * ν.real (C k))⁻¹ ^ m +
          K * (c⁻¹ ^ (m - 1) * ((N k : ℝ) * ν.real (C k))⁻¹ ^ m)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_pow_split hK))
        (rosenthalEvenConst_nonneg m)
    _ = rosenthalEvenConst m * (K ^ m + K * c⁻¹ ^ (m - 1)) *
        ((N k : ℝ) * ν.real (C k))⁻¹ ^ m := by ring

/-- **Prakasa Rao $O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$ central moment rate**: if eventually along a
filter $l$ one has $f \le K$ $\nu$-a.e. on $C_k$ ($K \ge 0$) and
$N_k \nu_{\mathbb{R}}(C_k) \ge c > 0$, then for every integer $m \ge 1$,
$\mathbb{E}[(f_{N_k}(x) - \mathbb{E}[f_{N_k}(x)])^{2m}] = O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$. -/
theorem isBigO_integral_partitionHistogram_sub_pow_two_mul {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {f : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hfK : ∀ᶠ k in l, ∀ᵐ t ∂ν.restrict (C k), f t ≤ K)
    {m : ℕ} (hm : 1 ≤ m)
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    {c : ℝ} (hc : 0 < c) (hlower : ∀ᶠ k in l, c ≤ (N k : ℝ) * ν.real (C k)) :
    (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x -
        ∫ S' : Fin (N k) → E, partitionHistogram (P k) ν S' x
          ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) ^ (2 * m)
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) =O[l]
      (fun k ↦ ((N k : ℝ) * ν.real (C k))⁻¹ ^ m) := by
  let μ : Measure E := ν.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hμ_le : ∀ᶠ k in l, μ.real (C k) ≤ K * ν.real (C k) := by
    filter_upwards [hmeas, hfK, hlower] with k hmeask hfKk hck
    have hfin : ν (C k) ≠ ⊤ := by
      intro htop
      have hscale_pos : 0 < (N k : ℝ) * ν.real (C k) := lt_of_lt_of_le hc hck
      simp [Measure.real, htop] at hscale_pos
    exact measureReal_withDensity_le_mul ν hmeask hfin hK hfKk
  refine IsBigO.of_bound (rosenthalEvenConst m * (K ^ m + K * c⁻¹ ^ (m - 1))) ?_
  filter_upwards [eventually_integral_partitionHistogram_sub_pow_two_mul_le hK hm hdisj hCP hx
    hmeas hμ_le hc hlower, hlower] with k hboundk hck
  have h_nn : 0 ≤ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x -
      ∫ S' : Fin (N k) → E, partitionHistogram (P k) ν S' x
        ∂Measure.pi (fun _ : Fin (N k) ↦ μ)) ^ (2 * m)
      ∂Measure.pi (fun _ : Fin (N k) ↦ μ) :=
    integral_nonneg fun S ↦ by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) m
  have hscale_pos : 0 < (N k : ℝ) * ν.real (C k) := lt_of_lt_of_le hc hck
  rw [Real.norm_of_nonneg h_nn, Real.norm_of_nonneg (by positivity)]
  exact hboundk

/-- Unconditional sharp variance upper bound for `partitionHistogram` under $\mu^{\otimes \kappa}$
over any finite index type $\kappa$: if $\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$, then
$\mathrm{Var}(f_S(x)) \le K (|\kappa| \nu_{\mathbb{R}}(C))^{-1}$. -/
theorem variance_partitionHistogram_pi_le_mul_inv {E : Type*} [MeasurableSpace E]
    {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ] {C : Set E} (hCP : C ∈ P) (hC_meas : MeasurableSet C)
    {K : ℝ} (hμ_le : μ.real C ≤ K * ν.real C) {x : E} (hx : x ∈ C) :
    variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) ≤
      K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h_zero : (fun S : κ → E ↦ partitionHistogram P ν S x) = 0 :=
      funext fun S ↦ partitionHistogram_of_isEmpty P ν S x
    rw [h_zero, variance_zero]
    simp
  by_cases hν : ν.real C = 0
  · have h_zero : (fun S : κ → E ↦ partitionHistogram P ν S x) = 0 :=
      funext fun S ↦ by
        rw [partitionHistogram_eq_of_mem hdisj ν S hCP hx, hν, div_zero, Pi.zero_apply]
    rw [h_zero, variance_zero, hν, mul_zero, inv_zero, mul_zero]
  · have hν_pos : 0 < ν.real C := lt_of_le_of_ne measureReal_nonneg (Ne.symm hν)
    have hcard_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    have h_var_le := variance_partitionHistogram_pi_le (κ := κ) hdisj ν μ hCP hC_meas hx
    rw [integral_partitionHistogram_pi hdisj ν μ hCP hC_meas hx, div_eq_mul_inv] at h_var_le
    have h_div_le : μ.real C / ν.real C ≤ K := (div_le_iff₀ hν_pos).mpr hμ_le
    exact h_var_le.trans (mul_le_mul_of_nonneg_right h_div_le (by positivity))

/-- Unconditional variance upper bound in terms of `rosenthalEvenConst 1`: if
$\mu_{\mathbb{R}}(C) \le K \nu_{\mathbb{R}}(C)$ with $K \ge 0$, then
$\mathrm{Var}(f_S(x)) \le
2\,\mathrm{rosenthalEvenConst}(1)\,K\,(|\kappa| \nu_{\mathbb{R}}(C))^{-1}$. -/
theorem variance_partitionHistogram_pi_le_two_mul_rosenthalEvenConst {E : Type*}
    [MeasurableSpace E] {P : Set (Set E)} (hdisj : P.PairwiseDisjoint id) (ν μ : Measure E)
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {C : Set E} (hCP : C ∈ P)
    (hC_meas : MeasurableSet C) {K : ℝ} (hK : 0 ≤ K) (hμ_le : μ.real C ≤ K * ν.real C)
    {x : E} (hx : x ∈ C) :
    variance (fun S : κ → E ↦ partitionHistogram P ν S x) (Measure.pi fun _ : κ ↦ μ) ≤
      2 * rosenthalEvenConst 1 * K * ((Fintype.card κ : ℝ) * ν.real C)⁻¹ := by
  refine (variance_partitionHistogram_pi_le_mul_inv hdisj ν μ hCP hC_meas hμ_le hx).trans ?_
  rw [rosenthalEvenConst_one]
  have h_inv_nn : 0 ≤ ((Fintype.card κ : ℝ) * ν.real C)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  nlinarith

/-- At $m = 1$, the second central moment (variance) of `partitionHistogram` satisfies
$\mathbb{E}[(f_{N_k}(x) - \mathbb{E}[f_{N_k}(x)])^2] = O((N_k \nu_{\mathbb{R}}(C_k))^{-1})$
along $l$ unconditionally (with no lower bound on $N_k \nu_{\mathbb{R}}(C_k)$) whenever eventually
$f \le K$ ($K \ge 0$) $\nu$-a.e. on $C_k$ and $\nu(C_k) < \infty$. -/
theorem isBigO_integral_partitionHistogram_sub_sq {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {f : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hfK : ∀ᶠ k in l, ∀ᵐ t ∂ν.restrict (C k), f t ≤ K)
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hfin : ∀ᶠ k in l, ν (C k) ≠ ⊤) :
    (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x -
        ∫ S' : Fin (N k) → E, partitionHistogram (P k) ν S' x
          ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) ^ 2
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) =O[l]
      (fun k ↦ ((N k : ℝ) * ν.real (C k))⁻¹) := by
  let μ : Measure E := ν.withDensity fun t ↦ ENNReal.ofReal (f t)
  refine IsBigO.of_bound K ?_
  filter_upwards [hdisj, hCP, hx, hmeas, hfin, hfK] with
    k hdisjk hCPk hxk hmeask hfink hfKk
  have hcell : MeasurableSet (partitionCell (P k) x) := by
    rwa [partitionCell_eq_of_mem hdisjk hCPk hxk]
  have hZ_lp : MemLp (fun S : Fin (N k) → E ↦ partitionHistogram (P k) ν S x) 2
      (Measure.pi fun _ : Fin (N k) ↦ μ) :=
    memLp_partitionHistogram_pi ν μ hcell 2
  rw [← variance_eq_integral hZ_lp.aemeasurable,
    Real.norm_of_nonneg (variance_nonneg _ _),
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))]
  have hμ_le : μ.real (C k) ≤ K * ν.real (C k) :=
    measureReal_withDensity_le_mul ν hmeask hfink hK hfKk
  simpa [Fintype.card_fin] using
    variance_partitionHistogram_pi_le_mul_inv (κ := Fin (N k)) hdisjk ν μ hCPk hmeask hμ_le hxk

/-- **Local continuity even central moment rate**: on a pseudo-extended-metric measurable space, if
$f$ is continuous at $x$ (with no global boundedness hypothesis on $f$), $\mathrm{ediam}(C_k) \to 0$
along $l$, and eventually $c \le N_k \nu_{\mathbb{R}}(C_k)$ ($c > 0$), then for every integer
$m \ge 1$,
$\mathbb{E}[(f_{N_k}(x) - \mathbb{E}[f_{N_k}(x)])^{2m}] = O((N_k \nu_{\mathbb{R}}(C_k))^{-m})$. -/
theorem isBigO_integral_partitionHistogram_sub_pow_two_mul_of_continuousAt {E : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace E] {ν : Measure E} {f : E → ℝ}
    [IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f t))]
    {ι : Type*} {l : Filter ι} {P : ι → Set (Set E)} {C : ι → Set E} {N : ι → ℕ} {x : E}
    (hcont : ContinuousAt f x) {m : ℕ} (hm : 1 ≤ m)
    (hdisj : ∀ᶠ k in l, (P k).PairwiseDisjoint id)
    (hCP : ∀ᶠ k in l, C k ∈ P k) (hx : ∀ᶠ k in l, x ∈ C k)
    (hmeas : ∀ᶠ k in l, MeasurableSet (C k))
    (hdiam : Tendsto (fun k ↦ Metric.ediam (C k)) l (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hlower : ∀ᶠ k in l, c ≤ (N k : ℝ) * ν.real (C k)) :
    (fun k ↦ ∫ S : Fin (N k) → E, (partitionHistogram (P k) ν S x -
        ∫ S' : Fin (N k) → E, partitionHistogram (P k) ν S' x
          ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) ^ (2 * m)
      ∂Measure.pi (fun _ : Fin (N k) ↦ ν.withDensity fun t ↦ ENNReal.ofReal (f t))) =O[l]
      (fun k ↦ ((N k : ℝ) * ν.real (C k))⁻¹ ^ m) := by
  have hnhds : {y : E | |f y - f x| ≤ 1} ∈ 𝓝 x := by
    have h1 : ∀ᶠ y in 𝓝 x, dist (f y) (f x) < 1 :=
      (Metric.tendsto_nhds.mp hcont.tendsto) 1 zero_lt_one
    exact h1.mono fun y hy ↦ (Real.dist_eq (f y) (f x) ▸ hy).le
  rcases EMetric.mem_nhds_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
  have hdiam_lt : ∀ᶠ k in l, Metric.ediam (C k) < δ :=
    hdiam.eventually (gt_mem_nhds hδ_pos)
  let K : ℝ := |f x| + 1
  have hK : 0 ≤ K := by positivity
  have hfK : ∀ᶠ k in l, ∀ᵐ y ∂ν.restrict (C k), f y ≤ K := by
    filter_upwards [hx, hmeas, hdiam_lt] with k hxk hmeask hdiamk
    refine (ae_restrict_mem hmeask).mono fun y hy ↦ ?_
    have hdist : |f y - f x| ≤ 1 :=
      hδ_sub ((Metric.edist_le_ediam_of_mem hy hxk).trans_lt hdiamk)
    have h1 := (abs_sub_le_iff.mp hdist).1
    have h2 : f x ≤ |f x| := le_abs_self (f x)
    dsimp [K]
    linarith
  exact isBigO_integral_partitionHistogram_sub_pow_two_mul hK hfK hm hdisj hCP hx hmeas hc hlower

end PaperLib.ProbabilityTheory

end PartitionHistogramCentralMoments
