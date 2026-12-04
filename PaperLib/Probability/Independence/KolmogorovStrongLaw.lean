module

public import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance

/-!
# Kronecker's Lemma and Kolmogorov's Strong Law of Large Numbers

Kronecker's summation-by-parts lemma in real normed spaces and Kolmogorov's strong law of large
numbers for mutually independent (not necessarily identically distributed) random vectors in
$\mathbb{R}^d$ and real-valued random variables under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul`,
  `ProbabilityTheory.tendsto_inv_mul_sum_zero_of_tendsto_sum_div`: Kronecker's lemma via Abel
  summation by parts and Cesàro means of convergent sequences.
* `ProbabilityTheory.strong_law_ae_of_summable_variance_div_sq`,
  `ProbabilityTheory.strong_law_ae_sub_mean_of_summable_variance_div_sq`,
  `ProbabilityTheory.strong_law_ae_of_bdd_norm_sq`: Kolmogorov's strong law of large numbers in
  $\mathbb{R}^d$ under summable scaled second moments
  $\sum_{k = 0}^\infty (k + 1)^{-2} \mathbb{E}[\|X_k - \mathbb{E}[X_k]\|^2] < \infty$, and its
  uniformly bounded second-moment corollary.
* `ProbabilityTheory.strong_law_ae_real_of_summable_variance_div_sq`,
  `ProbabilityTheory.strong_law_ae_real_of_summable_var_div_sq`,
  `ProbabilityTheory.strong_law_ae_real_of_bdd_variance`,
  `ProbabilityTheory.strong_law_ae_real_of_uniform_bdd`: scalar real specializations under
  summable scaled variances, uniformly bounded variances, and uniform pointwise bounds.
* `ProbabilityTheory.exists_rademacher_strong_law_witness`,
  `ProbabilityTheory.tendsto_inv_mul_sum_rademacher_infinitePi_ae`,
  `ProbabilityTheory.exists_indep_not_summable_variance_div_sq_not_tendsto_zero`: non-vacuity
  witness on the infinite Rademacher product space and a sharpness counterexample showing that the
  condition $\sum_{k = 0}^\infty (k + 1)^{-2} \mathrm{Var}(X_k) < \infty$ cannot be dropped.
-/

public section

open MeasureTheory Filter Set
open scoped Topology
namespace ProbabilityTheory

/-! ### 1. Kronecker's Lemma -/

section Kronecker

/-- **Kronecker's Lemma** in a real normed vector space: if a sequence $(a_k)_{k \in \mathbb{N}}$
in $E$ satisfies $\sum_{k < N} (k + 1)^{-1} a_k \to S$ as $N \to \infty$, then the Cesàro averages
$N^{-1} \sum_{k < N} a_k$ converge to $0$. -/
theorem tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℕ → E} {S : E}
    (ha : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((k : ℝ) + 1)⁻¹ • a k) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, a k) atTop (𝓝 0) := by
  let b : ℕ → E := fun n ↦ ∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹ • a k
  have hab : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k = (N : ℝ) • b N - ∑ k ∈ Finset.range N, b k := by
    intro N
    induction N with
    | zero => simp [b]
    | succ N ih =>
      have hk : ((N : ℝ) + 1) ≠ 0 := by positivity
      have hdiff : b (N + 1) - b N = ((N : ℝ) + 1)⁻¹ • a N := by
        simp [b, Finset.sum_range_succ]
      have haN : a N = ((N : ℝ) + 1) • (b (N + 1) - b N) := by
        rw [hdiff, smul_smul, mul_inv_cancel₀ hk, one_smul]
      rw [Finset.sum_range_succ, ih, haN, Finset.sum_range_succ, smul_sub]
      push_cast
      simp_rw [add_smul, one_smul]
      abel
  have hcesaro : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, b k) atTop (𝓝 S) :=
    ha.cesaro_smul
  have hsub :
      Tendsto (fun N : ℕ ↦ b N - (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, b k) atTop (𝓝 0) := by
    simpa only [sub_self] using ha.sub hcesaro
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [hab N, smul_sub, smul_smul, inv_mul_cancel₀ hN0, one_smul]

/-- Scalar real specialization of **Kronecker's Lemma**: if $\sum_{k < N} a_k / (k + 1) \to S$,
then $N^{-1} \sum_{k < N} a_k \to 0$ as $N \to \infty$. -/
theorem tendsto_inv_mul_sum_zero_of_tendsto_sum_div
    {a : ℕ → ℝ} {S : ℝ}
    (ha : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, a k / ((k : ℝ) + 1)) atTop (𝓝 S)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a k) atTop (𝓝 0) := by
  simpa only [smul_eq_mul, div_eq_inv_mul] using
    tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul (E := ℝ) (a := a) (S := S)
      (by simpa only [smul_eq_mul, ← div_eq_inv_mul] using ha)

end Kronecker

/-! ### 2. Kolmogorov's Strong Law in `EuclideanSpace ℝ (Fin d)` -/

section EuclideanStrongLaw

private lemma summable_const_div_nat_succ_sq (C : ℝ) :
    Summable fun k : ℕ ↦ C / ((k : ℝ) + 1) ^ 2 := by
  have h1 : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa only [div_eq_mul_inv, one_mul] using h1.mul_left C

/-- **Kolmogorov's Strong Law of Large Numbers** for centered mutually independent random vectors
in $\mathbb{R}^d$: if $(X_k)_{k \in \mathbb{N}}$ are mutually independent, mean-zero, and
square-integrable with $\sum_{k = 0}^\infty (k + 1)^{-2} \int_\Omega \|X_k\|^2\,\mathrm{d}\mu
< \infty$, then $n^{-1} \sum_{k < n} X_k(\omega) \to 0$ as $n \to \infty$ almost surely. -/
theorem strong_law_ae_of_summable_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (hsum : Summable fun k : ℕ ↦ (∫ ω, ‖X k ω‖ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ ((k : ℝ) + 1)⁻¹ • X k ω
  have hY_ind : iIndepFun Y μ :=
    hind.comp (fun k (v : EuclideanSpace ℝ (Fin d)) ↦ ((k : ℝ) + 1)⁻¹ • v)
      fun k ↦ (continuous_const_smul (((k : ℝ) + 1)⁻¹)).measurable
  have hY_Lp : ∀ k, MemLp (Y k) 2 μ := fun k ↦ (hLp k).const_smul ((k : ℝ) + 1)⁻¹
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    simp only [Y, integral_smul, hmean k, smul_zero]
  have hY_sq : ∀ k, ∫ ω, ‖Y k ω‖ ^ 2 ∂μ = (∫ ω, ‖X k ω‖ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk_nonneg : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
    simp_rw [Y, norm_smul, Real.norm_of_nonneg hk_nonneg, mul_pow, inv_pow,
      integral_const_mul, div_eq_inv_mul]
  have hY_sum : Summable fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂μ := by
    simpa only [hY_sq] using hsum
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hY_ind hY_Lp hY_mean hY_sum]
    with ω ⟨S, hS⟩
  exact tendsto_inv_smul_sum_zero_of_tendsto_sum_inv_smul hS

/-- **Kolmogorov's Strong Law of Large Numbers** in $\mathbb{R}^d$ for not necessarily centered
mutually independent square-integrable random vectors: if
$\sum_{k = 0}^\infty (k + 1)^{-2} \int_\Omega \|X_k - \mathbb{E}[X_k]\|^2\,\mathrm{d}\mu
< \infty$, then $n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_sub_mean_of_summable_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hsum : Summable fun k : ℕ ↦
      (∫ ω, ‖X k ω - ∫ ω', X k ω' ∂μ‖ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ X k ω - ∫ ω', X k ω' ∂μ
  have hY_ind : iIndepFun Y μ :=
    hind.comp (fun k (v : EuclideanSpace ℝ (Fin d)) ↦ v - ∫ ω', X k ω' ∂μ)
      fun k ↦ (continuous_id.sub continuous_const).measurable
  have hY_Lp : ∀ k, MemLp (Y k) 2 μ := fun k ↦ (hLp k).sub (memLp_const _)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂μ = 0 := fun k ↦ by
    simp only [Y]
    rw [integral_sub ((hLp k).integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  exact strong_law_ae_of_summable_variance_div_sq hY_ind hY_Lp hY_mean hsum

/-- Uniformly bounded second-moment corollary of **Kolmogorov's Strong Law** in $\mathbb{R}^d$:
if $(X_k)_{k \in \mathbb{N}}$ are mutually independent, mean-zero, and satisfy
$\int_\Omega \|X_k\|^2\,\mathrm{d}\mu \le V$ for all $k$, then
$n^{-1} \sum_{k < n} X_k(\omega) \to 0$ almost surely. -/
theorem strong_law_ae_of_bdd_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hmean : ∀ k, ∫ ω, X k ω ∂μ = 0)
    {V : ℝ} (hbdd : ∀ k, ∫ ω, ‖X k ω‖ ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0) := by
  refine strong_law_ae_of_summable_variance_div_sq hind hLp hmean ?_
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    (fun k ↦ div_le_div_of_nonneg_right (hbdd k) (sq_nonneg _))
    (summable_const_div_nat_succ_sq V)

end EuclideanStrongLaw

/-! ### 3. Scalar Real Specializations -/

section RealStrongLaw

/-- **Kolmogorov's Strong Law of Large Numbers** for mutually independent square-integrable real
random variables: if $\sum_{k = 0}^\infty (k + 1)^{-2} \mathrm{Var}(X_k) < \infty$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ as $n \to \infty$ almost surely. -/
theorem strong_law_ae_real_of_summable_variance_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hsum : Summable fun k : ℕ ↦
      (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦ e (X k ω - ∫ ω', X k ω' ∂μ)
  have hZ_ind : iIndepFun Z μ :=
    hind.comp (fun k (x : ℝ) ↦ e (x - ∫ ω', X k ω' ∂μ))
      fun k ↦ e.continuous.measurable.comp (measurable_id.sub measurable_const)
  have hZ_Lp : ∀ k, MemLp (Z k) 2 μ := fun k ↦
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' ((hLp k).sub (memLp_const _))
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂μ = 0 := fun k ↦ by
    have hZ_eq : Z k = fun ω ↦ e.toLinearIsometry (X k ω - ∫ ω', X k ω' ∂μ) := rfl
    rw [hZ_eq, e.toLinearIsometry.integral_comp_comm,
      integral_sub ((hLp k).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, map_zero]
  have hZ_sq : ∀ k ω, ‖Z k ω‖ ^ 2 = (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 := fun k ω ↦ by
    simp only [Z, e.norm_map, Real.norm_eq_abs, sq_abs]
  have hZ_sum : Summable fun k : ℕ ↦ (∫ ω, ‖Z k ω‖ ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 :=
    hsum.congr fun k ↦ by simp only [hZ_sq]
  filter_upwards [strong_law_ae_of_summable_variance_div_sq hZ_ind hZ_Lp hZ_mean hZ_sum]
    with ω hω
  have hcont : ContinuousAt e.symm 0 := e.symm.continuous.continuousAt
  simpa only [map_zero] using (hcont.tendsto.comp hω).congr fun n ↦ by
    simp only [Function.comp_apply, map_smul, map_sum, e.symm_apply_apply, Z, smul_eq_mul]

/-- Variance-notation form of `strong_law_ae_real_of_summable_variance_div_sq`. -/
theorem strong_law_ae_real_of_summable_var_div_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    (hsum : Summable fun k : ℕ ↦ variance (X k) μ / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  refine strong_law_ae_real_of_summable_variance_div_sq hind hLp ?_
  refine hsum.congr fun k ↦ ?_
  rw [variance_eq_integral (hLp k).aestronglyMeasurable.aemeasurable]

/-- Uniformly bounded variance corollary of **Kolmogorov's Strong Law** for real random
variables: if $\mathrm{Var}(X_k) \le V$ for all $k$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_real_of_bdd_variance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hLp : ∀ k, MemLp (X k) 2 μ)
    {V : ℝ} (hvar : ∀ k, ∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  refine strong_law_ae_real_of_summable_variance_div_sq hind hLp ?_
  refine Summable.of_nonneg_of_le
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _))
    (fun k ↦ div_le_div_of_nonneg_right (hvar k) (sq_nonneg _))
    (summable_const_div_nat_succ_sq V)

/-- Uniformly bounded corollary of **Kolmogorov's Strong Law** for real random variables: if
$(X_k)_{k \in \mathbb{N}}$ are mutually independent, almost surely measurable, and uniformly
bounded $|X_k(\omega)| \le M$ for all $k$ and $\omega$, then
$n^{-1} \sum_{k < n} (X_k(\omega) - \mathbb{E}[X_k]) \to 0$ almost surely. -/
theorem strong_law_ae_real_of_uniform_bdd
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X μ) (hmeas : ∀ k, AEMeasurable (X k) μ)
    (hbdd : ∃ M : ℝ, ∀ k ω, |X k ω| ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    MemLp.of_bound (hmeas k).aestronglyMeasurable M (ae_of_all μ (hM k))
  refine strong_law_ae_real_of_bdd_variance hind hLp (V := M ^ 2) fun k ↦ ?_
  rw [← variance_eq_integral (hmeas k)]
  calc
    variance (X k) μ ≤ ((M - -M) / 2) ^ 2 :=
      variance_le_sq_of_bounded (ae_of_all μ fun ω ↦ abs_le.mp (hM k ω)) (hmeas k)
    _ = M ^ 2 := by ring

end RealStrongLaw

/-! ### 4. Non-Vacuity Witness and Sharpness Counterexample -/

section WitnessAndSharpness

private noncomputable def clampUnit (x : ℝ) : ℝ := max (-1 : ℝ) (min 1 x)

private lemma measurable_clampUnit : Measurable clampUnit := by
  unfold clampUnit
  fun_prop

private lemma abs_clampUnit_le_one (x : ℝ) : |clampUnit x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampUnit_neg_one : clampUnit (-1) = -1 := by
  simp [clampUnit]

private lemma clampUnit_one : clampUnit 1 = 1 := by
  simp [clampUnit]

private lemma integral_clampUnit_rademacher :
    ∫ x, clampUnit x ∂TauCeti.Probability.rademacherMeasure = 0 := by
  rw [TauCeti.Probability.integral_rademacherMeasure, clampUnit_neg_one, clampUnit_one]
  norm_num

private lemma integral_clampUnit_sq_rademacher :
    ∫ x, clampUnit x ^ 2 ∂TauCeti.Probability.rademacherMeasure = 1 := by
  rw [TauCeti.Probability.integral_rademacherMeasure, clampUnit_neg_one, clampUnit_one]
  norm_num

private lemma integral_clampUnit_eval_infinitePi (k : ℕ) :
    ∫ ω, clampUnit (ω k)
      ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)) = 0 := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    measurable_clampUnit.aestronglyMeasurable,
    Measure.infinitePi_map_eval, integral_clampUnit_rademacher]

private lemma ae_eval_eq_one_or_neg_one_infinitePi :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)),
      ∀ k : ℕ, ω k = 1 ∨ ω k = -1 := by
  rw [ae_all_iff]
  intro k
  exact TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k)

/-- Non-vacuity witness on the infinite Rademacher product space
`Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)`: there exists a centered,
uniformly bounded, mutually independent sequence of real random variables satisfying every
hypothesis and the conclusion of `strong_law_ae_real_of_uniform_bdd`. -/
theorem exists_rademacher_strong_law_witness :
    ∃ X : ℕ → (ℕ → ℝ) → ℝ,
      let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
      iIndepFun X μ ∧ (∀ k, AEMeasurable (X k) μ) ∧ (∃ M : ℝ, ∀ k ω, |X k ω| ≤ M) ∧
        (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 0)) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ clampUnit (ω k)
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ clampUnit x) fun _ ↦ measurable_clampUnit
  have hmeas : ∀ k, AEMeasurable (X k) μ := fun k ↦
    (measurable_clampUnit.comp (measurable_pi_apply k)).aemeasurable
  have hbdd : ∃ M : ℝ, ∀ k ω, |X k ω| ≤ M := ⟨1, fun _ ω ↦ abs_clampUnit_le_one (ω _)⟩
  have hmean : ∀ k, ∫ ω, X k ω ∂μ = 0 := integral_clampUnit_eval_infinitePi
  have hslln := strong_law_ae_real_of_uniform_bdd hind hmeas hbdd
  refine ⟨X, hind, hmeas, hbdd, hmean, ?_⟩
  filter_upwards [hslln] with ω hω
  simpa only [X, hmean, sub_zero] using hω

/-- Almost-sure strong law of large numbers for the canonical coordinate process on the infinite
Rademacher product measure
`Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)`. -/
theorem tendsto_inv_mul_sum_rademacher_infinitePi_ae :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ω k) atTop (𝓝 0) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ clampUnit (ω k)
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ clampUnit x) fun _ ↦ measurable_clampUnit
  have hmeas : ∀ k, AEMeasurable (X k) μ := fun k ↦
    (measurable_clampUnit.comp (measurable_pi_apply k)).aemeasurable
  have hbdd : ∃ M : ℝ, ∀ k ω, |X k ω| ≤ M := ⟨1, fun _ ω ↦ abs_clampUnit_le_one (ω _)⟩
  have hslln := strong_law_ae_real_of_uniform_bdd hind hmeas hbdd
  filter_upwards [hslln, ae_eval_eq_one_or_neg_one_infinitePi] with ω hω hsign
  have hcongr : ∀ k, X k ω - ∫ ω', X k ω' ∂μ = ω k := fun k ↦ by
    rw [integral_clampUnit_eval_infinitePi, sub_zero]
    rcases hsign k with h1 | h1 <;> simp [X, h1, clampUnit_one, clampUnit_neg_one]
  simpa only [hcongr] using hω

/-- Sharpness witness for Kolmogorov's Strong Law: the scaled Rademacher process
$X_k = (k + 1)\varepsilon_k$ on the infinite Rademacher product space is mutually independent,
centered, and square-integrable, yet fails $\sum_{k = 0}^\infty (k + 1)^{-2} \mathrm{Var}(X_k)
< \infty$ and fails $n^{-1} \sum_{k < n} (X_k - \mathbb{E}[X_k]) \to 0$ almost surely (indeed,
on a full-measure event). -/
theorem exists_indep_not_summable_variance_div_sq_not_tendsto_zero :
    ∃ (μ : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure μ ∧ iIndepFun X μ ∧ (∀ k, MemLp (X k) 2 μ) ∧
      (∀ k, ∫ ω, X k ω ∂μ = 0) ∧
      ¬ Summable (fun k : ℕ ↦
        (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) ∧
      (∀ᵐ ω ∂μ, ¬ Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
        atTop (𝓝 0)) ∧
      ¬ ∀ᵐ ω ∂μ, Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
        atTop (𝓝 0) := by
  let μ := Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ((k : ℝ) + 1) * clampUnit (ω k)
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (X := fun (k : ℕ) (x : ℝ) ↦ ((k : ℝ) + 1) * clampUnit x)
      fun k ↦ measurable_const.mul measurable_clampUnit
  have hLp : ∀ k, MemLp (X k) 2 μ := fun k ↦ by
    refine MemLp.of_bound
      ((measurable_const.mul measurable_clampUnit).comp
        (measurable_pi_apply k)).aestronglyMeasurable
      ((k : ℝ) + 1) (ae_of_all μ fun ω ↦ ?_)
    have hk : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    exact mul_le_of_le_one_right hk (abs_clampUnit_le_one (ω k))
  have hmean : ∀ k, ∫ ω, X k ω ∂μ = 0 := fun k ↦ by
    dsimp only [μ, X]
    rw [integral_const_mul, integral_clampUnit_eval_infinitePi, mul_zero]
  have hvar : ∀ k, (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2 = 1 := by
    intro k
    have hk_ne : ((k : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hsq : ∫ ω, (clampUnit (ω k)) ^ 2 ∂μ = 1 := by
      dsimp only [μ]
      rw [← integral_map (φ := fun ω : ℕ → ℝ ↦ ω k) (f := fun x : ℝ ↦ clampUnit x ^ 2)
        (measurable_pi_apply k).aemeasurable
        (measurable_clampUnit.pow_const 2).aestronglyMeasurable,
        Measure.infinitePi_map_eval, integral_clampUnit_sq_rademacher]
    rw [hmean k]
    simp only [sub_zero, X, mul_pow, integral_const_mul]
    rw [hsq, mul_one, div_self hk_ne]
  have hnot_sum : ¬ Summable (fun k : ℕ ↦
      (∫ ω, (X k ω - ∫ ω', X k ω' ∂μ) ^ 2 ∂μ) / ((k : ℝ) + 1) ^ 2) := by
    simp_rw [hvar]
    intro hsum
    have h0 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hsum.tendsto_atTop_zero
    exact one_ne_zero (tendsto_const_nhds_iff.mp h0)
  have hnot_tendsto_ae : ∀ᵐ ω ∂μ, ¬ Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
    filter_upwards [ae_eval_eq_one_or_neg_one_infinitePi] with ω hsign hT
    let A : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω
    have hA : Tendsto A atTop (𝓝 0) := by
      simpa only [A, hmean, sub_zero] using hT
    have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at h1
      refine h1.congr fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn1]
      ring
    have hdiff : Tendsto (fun n : ℕ ↦ A (n + 1) - ((n : ℝ) / ((n : ℝ) + 1)) * A n)
        atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero] using ((tendsto_add_atTop_iff_nat 1).mpr hA).sub
        (hratio.mul hA)
    have hev : Tendsto (fun n : ℕ ↦ ω n) atTop (𝓝 0) := by
      refine hdiff.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hclamp : clampUnit (ω n) = ω n := by
        rcases hsign n with h1 | h1 <;> simp [h1, clampUnit_one, clampUnit_neg_one]
      simp only [A, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have hdiv : ((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, X k ω) =
          ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range n, X k ω := by
        field_simp [hn0, hn1]
      rw [mul_add, hdiv, add_sub_cancel_left]
      simp only [X, hclamp]
      field_simp [hn1]
    have habs : Tendsto (fun n : ℕ ↦ |ω n|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hev.abs
    have hconst : (fun n : ℕ ↦ |ω n|) = fun _ ↦ (1 : ℝ) := by
      ext n
      rcases hsign n with h1 | h1 <;> simp [h1]
    rw [hconst] at habs
    exact one_ne_zero (tendsto_const_nhds_iff.mp habs)
  have hnot_ae : ¬ ∀ᵐ ω ∂μ, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂μ))
      atTop (𝓝 0) := by
    intro hae
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hae, hnot_tendsto_ae] with ω h1 h2
      exact h2 h1
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, ofPred_true, measure_univ] at hfalse
    exact one_ne_zero hfalse
  exact ⟨μ, X, inferInstance, hind, hLp, hmean, hnot_sum, hnot_tendsto_ae, hnot_ae⟩

end WitnessAndSharpness

end ProbabilityTheory
