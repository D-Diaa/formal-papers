module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.Cumulant
public import PaperLib.Probability.Moments.MultivariateCumulant.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Basic

/-!
# Combinatorial Cumulants: Semi-Invariance, Analytic Bridge, and Lyapunov Inequalities

Reusable theory for combinatorial classical cumulants (`ProbabilityTheory.jointCumulant` and
`ProbabilityTheory.diagCumulant`) under standard Lean axioms, extending
`PaperLib.Probability.Moments.MultivariateCumulant.Basic` with zero-order conventions,
fiber-cardinality invariance, $L^p$ shift semi-invariance for joint cumulants, singleton-free
centered reductions, reflection-symmetry reductions, analytic MGF/CGF reconstruction from summable
cumulant growth, and weak and strict Lyapunov inequalities:

1. Zero-order partition-formula conventions, fiber-cardinality invariance, and $L^p$ shift
   semi-invariance and singleton-free centered reduction for `jointCumulant` and `diagCumulant`.
2. Reflection-symmetry odd vanishing and even-block partition reduction.
3. Gaussian diagonal cumulant evaluation and analytic MGF/CGF reconstruction on $(-r, r)$ and
   $B(0, r)$ from summable combinatorial cumulant growth
   $\sum_{n \ge 0} |\kappa_n(X)| r^n / n! < \infty$.
4. Weak and strict Lyapunov inequalities on probability spaces.

## Main declarations

* `ProbabilityTheory.jointCumulant_empty`, `ProbabilityTheory.diagCumulant_zero`,
  `ProbabilityTheory.jointCumulant_comp_eq_of_card_filter_eq`,
  `ProbabilityTheory.diagCumulant_eq_zero_of_ae_const`,
  `ProbabilityTheory.jointCumulant_add_const_of_two_le`,
  `ProbabilityTheory.jointCumulant_sub_const_of_two_le`,
  `ProbabilityTheory.diagCumulant_eq_sum_finpartition_two_le`,
  `ProbabilityTheory.centralMoment_eq_sum_finpartition_diagCumulant_two_le`.
* `ProbabilityTheory.jointCumulant_eq_zero_of_symm`,
  `ProbabilityTheory.diagCumulant_eq_zero_of_symm`,
  `ProbabilityTheory.jointCumulant_eq_sum_even_finpartition_of_symm`,
  `ProbabilityTheory.diagCumulant_eq_sum_even_finpartition_of_symm`.
* `ProbabilityTheory.diagCumulant_gaussianReal`,
  `ProbabilityTheory.diagCumulant_gaussianReal_one`,
  `ProbabilityTheory.diagCumulant_gaussianReal_two`,
  `ProbabilityTheory.diagCumulant_gaussianReal_of_three_le`,
  `ProbabilityTheory.Ioo_subset_interior_integrableExpSet_of_summable_diagCumulant`,
  `ProbabilityTheory.mem_integrableExpSet_of_summable_diagCumulant`,
  `ProbabilityTheory.complexMGF_eq_exp_tsum_diagCumulant`,
  `ProbabilityTheory.mgf_eq_exp_tsum_diagCumulant`, `ProbabilityTheory.cgf_eq_tsum_diagCumulant`.
* `ProbabilityTheory.rpow_integral_abs_pow_le_rpow`,
  `ProbabilityTheory.integral_abs_pow_le_rpow_div`,
  `ProbabilityTheory.integral_abs_pow_lt_rpow_div`.
-/

public section

open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real Set
open scoped BigOperators ENNReal Nat NNReal PowerSeries Topology

namespace ProbabilityTheory

/-! ### 1. Zero-Order Conventions, Fiber Invariance, and Centered Reductions -/

section BasicInvariance

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- The joint cumulant of the empty index set is `1` under the partition-formula convention
(reflecting truncated subtraction `(0 : ℕ) - 1 = 0`, in contrast to the analytic convention
`cumulant X 0 μ = 0`). -/
theorem jointCumulant_empty [DecidableEq ι] (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant (∅ : Finset ι) f μ = 1 := by
  rw [jointCumulant_def, setCumulant_empty]

/-- The order-`0` diagonal cumulant is `1` under the partition-formula convention (reflecting
truncated subtraction `(0 : ℕ) - 1 = 0`, in contrast to `cumulant X 0 μ = 0`). -/
theorem diagCumulant_zero (f : Ω → ℝ) (μ : Measure Ω) :
    diagCumulant 0 f μ = 1 := by
  rw [diagCumulant_def, Finset.univ_eq_empty, jointCumulant_empty]

/-- **Fiber-cardinality invariance of joint cumulants**: assignments `σ₁, σ₂ : α → ι` with
identical fiber cardinalities `#{k | σ₁ k = j} = #{k | σ₂ k = j}` yield equal joint cumulants. -/
theorem jointCumulant_comp_eq_of_card_filter_eq {α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq ι] {σ₁ σ₂ : α → ι}
    (hcard : ∀ j : ι, (Finset.univ.filter fun k ↦ σ₁ k = j).card =
      (Finset.univ.filter fun k ↦ σ₂ k = j).card)
    (X : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant (Finset.univ : Finset α) (fun k ↦ X (σ₁ k)) μ =
      jointCumulant (Finset.univ : Finset α) (fun k ↦ X (σ₂ k)) μ := by
  have hfib (j : ι) : Nonempty ({k : α // σ₁ k = j} ≃ {k : α // σ₂ k = j}) :=
    ⟨Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype] using hcard j)⟩
  let eFib : (j : ι) → {k : α // σ₁ k = j} ≃ {k : α // σ₂ k = j} :=
    fun j ↦ Classical.choice (hfib j)
  let e : α ≃ α := (Equiv.sigmaFiberEquiv σ₁).symm.trans
    ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv σ₂))
  have hσ (k : α) : σ₂ (e k) = σ₁ k := by
    simp only [e, Equiv.trans_apply, Equiv.sigmaCongrRight_apply]
    exact (eFib (σ₁ k) ⟨k, rfl⟩).2
  calc
    jointCumulant (Finset.univ : Finset α) (fun k ↦ X (σ₁ k)) μ
      = jointCumulant (Finset.univ : Finset α) (fun k ↦ X (σ₂ (e k))) μ :=
        jointCumulant_congr_ae fun k _ ↦ ae_of_all _ fun ω ↦ by rw [hσ k]
    _ = jointCumulant (Finset.univ : Finset α) (fun k ↦ X (σ₂ k)) μ :=
        jointCumulant_univ_comp_equiv e (fun k ↦ X (σ₂ k)) μ

/-- If `X` is a.e. constant on a probability space and `2 ≤ n`, then `diagCumulant n X μ = 0`. -/
theorem diagCumulant_eq_zero_of_ae_const {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 2 ≤ n) {X : Ω → ℝ} {c : ℝ} (hc : ∀ᵐ ω ∂μ, X ω = c) :
    diagCumulant n X μ = 0 := by
  rw [diagCumulant_def]
  exact jointCumulant_eq_zero_of_ae_const (by simpa using hn)
    ⟨⟨0, by omega⟩, Finset.mem_univ _, hc⟩

/-- **Translation semi-invariance of `jointCumulant`** without exponential moments: on a
probability space, if `2 ≤ S.card` and `f i ∈ L^{|S|}(μ)` for all `i ∈ S`, then adding
constants `c i` leaves `jointCumulant S f μ` unchanged. -/
theorem jointCumulant_add_const_of_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
    {S : Finset ι} (hS : 2 ≤ S.card) {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, MemLp (f i) S.card μ)
    (c : ι → ℝ) :
    jointCumulant S (fun i ω ↦ f i ω + c i) μ = jointCumulant S f μ := by
  have hsub : ∀ T ⊆ S,
      jointCumulant S (fun i ω ↦ if i ∈ T then f i ω + c i else f i ω) μ =
        jointCumulant S f μ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact jointCumulant_congr_ae fun i _ ↦ ae_of_all _ fun ω ↦ by simp
    | @insert i₀ T hi₀T ih =>
      intro hTS
      have hi₀S : i₀ ∈ S := hTS (Finset.mem_insert_self i₀ T)
      let g : ι → Ω → ℝ := fun i ω ↦ if i ∈ T then f i ω + c i else f i ω
      have hg_mem : ∀ i ∈ S, MemLp (g i) S.card μ := fun i hi ↦ by
        by_cases hiT : i ∈ T
        · have hadd : MemLp (fun ω ↦ f i ω + c i) S.card μ := (hf i hi).add (memLp_const (c i))
          simpa [g, hiT] using hadd
        · simpa [g, hiT] using hf i hi
      have h_upd : jointCumulant S (fun i ω ↦ if i ∈ insert i₀ T then f i ω + c i else f i ω) μ =
          jointCumulant S (Function.update g i₀ (fun ω ↦ g i₀ ω + c i₀)) μ := by
        refine jointCumulant_congr_ae fun i _ ↦ ae_of_all _ fun ω ↦ ?_
        by_cases h : i = i₀
        · subst h; simp [g, hi₀T]
        · simp [g, h]
      have hzero : jointCumulant S (Function.update g i₀ (fun _ ↦ c i₀)) μ = 0 :=
        jointCumulant_eq_zero_of_ae_const (c := c i₀) hS
          ⟨i₀, hi₀S, ae_of_all _ fun _ ↦ by simp⟩
      have hadd := jointCumulant_update_add hi₀S g (g i₀) (fun _ ↦ c i₀)
        (hg_mem i₀ hi₀S) (memLp_const (c i₀)) fun i hi ↦ hg_mem i (Finset.erase_subset _ _ hi)
      rw [Function.update_eq_self] at hadd
      rw [h_upd, hadd, hzero, add_zero]
      exact ih ((Finset.subset_insert i₀ T).trans hTS)
  exact (jointCumulant_congr_ae fun i hi ↦ ae_of_all _ fun ω ↦ by simp [hi]).trans
    (hsub S Subset.rfl)

/-- Subtracting deterministic constants leaves `jointCumulant S f μ` invariant for `2 ≤ S.card`
and `f i ∈ L^{|S|}(μ)`. -/
theorem jointCumulant_sub_const_of_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] [DecidableEq ι]
    {S : Finset ι} (hS : 2 ≤ S.card) {f : ι → Ω → ℝ} (hf : ∀ i ∈ S, MemLp (f i) S.card μ)
    (c : ι → ℝ) :
    jointCumulant S (fun i ω ↦ f i ω - c i) μ = jointCumulant S f μ := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using jointCumulant_add_const_of_two_le hS hf (-c)

private lemma integral_sub_integral_eq_zero {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) {X : Ω → ℝ} (hX : MemLp X n μ) :
    ∫ ω, (X ω - μ[X]) ∂μ = 0 := by
  have hX1 : Integrable X μ :=
    (hX.mono_exponent (by simpa only [Nat.cast_one] using
      (Nat.cast_le (α := ℝ≥0∞)).mpr hn)).integrable le_rfl
  rw [integral_sub hX1 (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- **Centered singleton-free partition reduction**: for `2 ≤ n` and `X ∈ L^n(μ)` on a
probability space, centering `X ↦ X - μ[X]` annihilates every partition with a singleton block. -/
theorem diagCumulant_eq_sum_finpartition_two_le {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 2 ≤ n) {X : Ω → ℝ} (hX : MemLp X n μ) :
    diagCumulant n X μ =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          ∀ B ∈ P.parts, 2 ≤ B.card),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          ∏ B ∈ P.parts, ∫ ω, (X ω - μ[X]) ^ B.card ∂μ := by
  have hmean := integral_sub_integral_eq_zero (by omega : 1 ≤ n) hX
  rw [← diagCumulant_sub_const_of_two_le hX (μ[X]) hn, diagCumulant_def,
    jointCumulant_eq_sum_finpartition, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs with htwo
  · congr 1
    exact Finset.prod_congr rfl fun B _ ↦ by simp [Finset.prod_const]
  · push Not at htwo
    obtain ⟨B, hB, hBlt⟩ := htwo
    have hB1 : B.card = 1 := by
      have hpos := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB)
      omega
    rw [Finset.prod_eq_zero hB (by simpa [Finset.prod_const, hB1] using hmean), mul_zero]

/-- **Centered singleton-free moment–cumulant expansion**: for `2 ≤ n` and `X ∈ L^n(μ)` on a
probability space, `centralMoment X n μ` sums over singleton-free partitions. -/
theorem centralMoment_eq_sum_finpartition_diagCumulant_two_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n) {X : Ω → ℝ} (hX : MemLp X n μ) :
    centralMoment X n μ =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          ∀ B ∈ P.parts, 2 ≤ B.card),
        ∏ B ∈ P.parts, diagCumulant B.card X μ := by
  have hmean := integral_sub_integral_eq_zero (by omega : 1 ≤ n) hX
  rw [centralMoment, show ((X - fun _ ↦ μ[X]) ^ n : Ω → ℝ) = fun ω ↦ (X ω - μ[X]) ^ n from rfl,
    integral_pow_eq_sum_finpartition_diagCumulant (by omega : 1 ≤ n), Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs with htwo
  · exact Finset.prod_congr rfl fun B hB ↦ diagCumulant_sub_const_of_two_le
      (hX.mono_exponent (Nat.cast_le.mpr (by simpa using B.card_le_univ))) (μ[X]) (htwo B hB)
  · push Not at htwo
    obtain ⟨B, hB, hBlt⟩ := htwo
    have hB1 : B.card = 1 := by
      have hpos := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hB)
      omega
    exact Finset.prod_eq_zero hB (by rw [hB1, diagCumulant_one]; exact hmean)

end BasicInvariance

/-! ### 2. Reflection Symmetry: Odd Vanishing and Even-Block Reduction -/

section Symmetry

variable {ι Ω : Type*} [MeasurableSpace Ω]

private lemma integral_prod_eq_zero_of_odd_symm {B : Finset ι}
    (hB : Odd B.card) {f : ι → Ω → ℝ} {μ : Measure Ω}
    (hsym : IdentDistrib (fun ω i ↦ f i ω) (fun ω i ↦ -f i ω) μ μ) :
    ∫ ω, ∏ i ∈ B, f i ω ∂μ = 0 := by
  have hmeas : Measurable (fun x : ι → ℝ ↦ ∏ i ∈ B, x i) :=
    Finset.measurable_prod B fun i _ ↦ measurable_pi_apply i
  have heq : ∫ ω, ∏ i ∈ B, f i ω ∂μ = ∫ ω, ∏ i ∈ B, (-f i ω) ∂μ := (hsym.comp hmeas).integral_eq
  have hneg : ∫ ω, ∏ i ∈ B, (-f i ω) ∂μ = -∫ ω, ∏ i ∈ B, f i ω ∂μ := by
    simp_rw [Finset.prod_neg, hB.neg_one_pow, neg_one_mul, integral_neg]
  linarith

/-- If `(f i)_i` is symmetric in law (`f =^d -f`) and `Odd S.card`, then
`jointCumulant S f μ = 0`. -/
theorem jointCumulant_eq_zero_of_symm [DecidableEq ι] {S : Finset ι} (hS : Odd S.card)
    {f : ι → Ω → ℝ} {μ : Measure Ω}
    (hsym : IdentDistrib (fun ω i ↦ f i ω) (fun ω i ↦ -f i ω) μ μ) :
    jointCumulant S f μ = 0 := by
  have h1 : jointCumulant S f μ = jointCumulant S (fun i ω ↦ -f i ω) μ :=
    jointCumulant_congr_identDistrib hsym S
  have h2 : jointCumulant S (fun i ω ↦ -f i ω) μ = -jointCumulant S f μ := by
    simpa [neg_one_mul, hS.neg_one_pow] using jointCumulant_const_mul_left S (fun _ ↦ (-1 : ℝ)) f μ
  linarith

/-- If `X` is symmetric in law (`X =^d -X`) and `Odd n`, then `diagCumulant n X μ = 0`. -/
theorem diagCumulant_eq_zero_of_symm {n : ℕ} (hn : Odd n) {X : Ω → ℝ} {μ : Measure Ω}
    (hsym : IdentDistrib X (-X) μ μ) :
    diagCumulant n X μ = 0 := by
  have h1 : diagCumulant n X μ = diagCumulant n (-X) μ := diagCumulant_congr_identDistrib hsym n
  rw [diagCumulant_neg, hn.neg_one_pow, neg_one_mul] at h1
  linarith

/-- Under reflection symmetry `(f i)_i =^d (-f i)_i`, any partition with an odd-cardinality block
contributes `0` to `jointCumulant S f μ`. -/
theorem jointCumulant_eq_sum_even_finpartition_of_symm [DecidableEq ι] (S : Finset ι)
    {f : ι → Ω → ℝ} {μ : Measure Ω}
    (hsym : IdentDistrib (fun ω i ↦ f i ω) (fun ω i ↦ -f i ω) μ μ) :
    jointCumulant S f μ =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition S ↦ ∀ B ∈ P.parts, Even B.card),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          ∏ B ∈ P.parts, ∫ ω, ∏ i ∈ B, f i ω ∂μ := by
  rw [jointCumulant_eq_sum_finpartition, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs with heven
  · rfl
  · push Not at heven
    obtain ⟨B, hB, hBodd⟩ := heven
    rw [Finset.prod_eq_zero hB
      (integral_prod_eq_zero_of_odd_symm hBodd hsym), mul_zero]

/-- Under reflection symmetry `X =^d -X`, any partition with an odd-cardinality block contributes
`0` to `diagCumulant n X μ`. -/
theorem diagCumulant_eq_sum_even_finpartition_of_symm (n : ℕ) {X : Ω → ℝ} {μ : Measure Ω}
    (hsym : IdentDistrib X (-X) μ μ) :
    diagCumulant n X μ =
      ∑ P ∈ Finset.univ.filter (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
          ∀ B ∈ P.parts, Even B.card),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          ∏ B ∈ P.parts, ∫ ω, X ω ^ B.card ∂μ := by
  have hfam : IdentDistrib (fun ω (_ : Fin n) ↦ X ω) (fun ω (_ : Fin n) ↦ -X ω) μ μ :=
    hsym.comp (Measurable.of_eval fun _ ↦ measurable_id)
  rw [diagCumulant_def, jointCumulant_eq_sum_even_finpartition_of_symm Finset.univ hfam]
  refine Finset.sum_congr (by ext P; simp) fun P _ ↦ ?_
  simp only [Finset.prod_const]

end Symmetry

/-! ### 3. Bridge to Analytic Cumulants and MGF/CGF Reconstruction -/

section AnalyticBridge

private lemma taylorSeries_deriv_zero {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) :
    TauCeti.taylorSeries (deriv f) 0 = PowerSeries.derivative (TauCeti.taylorSeries f 0) := by
  ext n
  rw [hf.deriv.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_derivative, hf.hasFPowerSeriesAt.coeff_taylorSeries,
    FormalMultilinearSeries.coeff_ofScalars, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have h1 : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n : 𝕜) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  field_simp [h1, h2]

private lemma taylorSeries_eq_egf_iteratedDeriv {𝕜 : Type*} [RCLike 𝕜] {f : 𝕜 → 𝕜}
    (hf : AnalyticAt 𝕜 f 0) :
    TauCeti.taylorSeries f 0 = PowerSeries.egf (fun n ↦ iteratedDeriv n f 0) := by
  ext n
  rw [hf.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    PowerSeries.coeff_egf]
  simp only [map_div₀, map_one, map_natCast]
  ring

private lemma eq_of_derivative_eq_mul_of_constantCoeff_eq {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    {S T Q : 𝕜⟦X⟧} (h0 : PowerSeries.constantCoeff S = PowerSeries.constantCoeff T)
    (hS : PowerSeries.derivative S = S * Q) (hT : PowerSeries.derivative T = T * Q) :
    S = T := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
    | succ k =>
      have hk : ((k : 𝕜) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
      apply mul_left_cancel₀ hk
      have hcS := congrArg (PowerSeries.coeff k) hS
      have hcT := congrArg (PowerSeries.coeff k) hT
      rw [PowerSeries.coeff_derivative] at hcS hcT
      rw [mul_comm ((k : 𝕜) + 1), hcS, mul_comm ((k : 𝕜) + 1), hcT,
        PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hij_le : ij.1 ≤ k := by
        have hmem := Finset.mem_antidiagonal.mp hij
        omega
      rw [ih ij.1 (Nat.lt_succ_of_le hij_le)]

private lemma taylorSeries_exp_comp_zero {𝕜 : Type*} [RCLike 𝕜] {e u : 𝕜 → 𝕜}
    (he0 : e 0 = 1) (he_an : ∀ z, AnalyticAt 𝕜 e z) (hderiv_e : ∀ z, HasDerivAt e (e z) z)
    (hu : AnalyticAt 𝕜 u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (e ∘ u) 0 = (PowerSeries.exp 𝕜).subst (TauCeti.taylorSeries u 0) := by
  let Q := TauCeti.taylorSeries u 0
  have hQ0 : PowerSeries.constantCoeff Q = 0 := by
    dsimp only [Q]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorSeries_eq_egf_iteratedDeriv hu,
      PowerSeries.coeff_egf]
    simp [hu0]
  have hF_an : AnalyticAt 𝕜 (e ∘ u) 0 := (he_an (u 0)).comp hu
  have h0 : PowerSeries.constantCoeff (TauCeti.taylorSeries (e ∘ u) 0) =
      PowerSeries.constantCoeff ((PowerSeries.exp 𝕜).subst Q) := by
    have hsub0 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hQ0 (PowerSeries.exp 𝕜)
    change PowerSeries.constantCoeff ((PowerSeries.exp 𝕜).subst Q) = _ at hsub0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hF_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      hsub0, PowerSeries.constantCoeff_exp]
    simp [hu0, he0]
  have hderiv_eq : deriv (e ∘ u) =ᶠ[𝓝 0] (e ∘ u) * deriv u := by
    filter_upwards [hu.eventually_analyticAt] with z hz
    have hcomp := (hderiv_e (u z)).comp z hz.differentiableAt.hasDerivAt
    simpa [Function.comp_apply, Pi.mul_apply] using hcomp.deriv
  have hS : PowerSeries.derivative (TauCeti.taylorSeries (e ∘ u) 0) =
      TauCeti.taylorSeries (e ∘ u) 0 * PowerSeries.derivative Q := by
    rw [← taylorSeries_deriv_zero hF_an, TauCeti.taylorSeries_congr hderiv_eq,
      TauCeti.taylorSeries_mul hF_an hu.deriv, taylorSeries_deriv_zero hu]
  have hT : PowerSeries.derivative ((PowerSeries.exp 𝕜).subst Q) =
      (PowerSeries.exp 𝕜).subst Q * PowerSeries.derivative Q := by
    rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero hQ0),
      PowerSeries.derivative_exp]
  exact eq_of_derivative_eq_mul_of_constantCoeff_eq h0 hS hT

/-- **Gaussian combinatorial cumulants**: for `HasLaw X (gaussianReal m v) μ`,
`diagCumulant 1 X μ = m`, `diagCumulant 2 X μ = v`, and `diagCumulant n X μ = 0` for `3 ≤ n`. -/
theorem diagCumulant_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ) :
    diagCumulant 1 X μ = m ∧ diagCumulant 2 X μ = v ∧
      ∀ n, 3 ≤ n → diagCumulant n X μ = 0 := by
  have hprob : IsProbabilityMeasure μ :=
    ⟨by rw [← Set.preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ,
      hX.map_eq, measure_univ]⟩
  have hint : integrableExpSet X μ = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp
      (hX.map_eq.symm ▸ integrable_exp_mul_gaussianReal t)
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := by simp [hint]
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · rw [diagCumulant_eq_cumulant h0 le_rfl, cumulant_gaussianReal_one hX]
  · rw [diagCumulant_eq_cumulant h0 (by omega), cumulant_gaussianReal_two hX]
  · rw [diagCumulant_eq_cumulant h0 (by omega), cumulant_gaussianReal_of_three_le hX hn]

/-- The first diagonal cumulant of a `gaussianReal m v` random variable is `m`. -/
theorem diagCumulant_gaussianReal_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ) :
    diagCumulant 1 X μ = m :=
  (diagCumulant_gaussianReal hX).1

/-- The second diagonal cumulant of a `gaussianReal m v` random variable is `v`. -/
theorem diagCumulant_gaussianReal_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ) :
    diagCumulant 2 X μ = v :=
  (diagCumulant_gaussianReal hX).2.1

/-- Diagonal cumulants of order `3 ≤ n` of a `gaussianReal m v` random variable vanish. -/
theorem diagCumulant_gaussianReal_of_three_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal m v) μ) {n : ℕ} (hn : 3 ≤ n) :
    diagCumulant n X μ = 0 :=
  (diagCumulant_gaussianReal hX).2.2 n hn

private lemma analyticOnNhd_exp_ofScalarsSum_cumulant {a : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ ↦ |a n| * r ^ n / (n.factorial : ℝ))) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      Complex.exp (FormalMultilinearSeries.ofScalarsSum (E := ℂ)
        (fun n ↦ ((a n / (n.factorial : ℝ) : ℝ) : ℂ)) z)) (Metric.ball 0 r) ∧
      AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ)
        (fun n ↦ ((a n / (n.factorial : ℝ) : ℝ) : ℂ))) (Metric.ball 0 r) ∧
      (0 : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ ((a n / (n.factorial : ℝ) : ℝ) : ℂ))).radius := by
  let c : ℕ → ℂ := fun n ↦ ((a n / (n.factorial : ℝ) : ℝ) : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  let r0 : ℝ≥0 := r.toNNReal
  have hr_le : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable_norm (hsum.congr fun n ↦ ?_)
    simp only [p, FormalMultilinearSeries.ofScalars_norm, c, Complex.norm_real, Real.norm_eq_abs,
      abs_div, Nat.abs_cast]
    dsimp only [r0]
    rw [Real.coe_toNNReal r hr.le]
    ring
  have hp_pos : (0 : ℝ≥0∞) < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hr)) hr_le
  have hg_an : AnalyticOnNhd ℂ (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c)
      (Metric.ball 0 r) := by
    change AnalyticOnNhd ℂ p.sum (Metric.ball 0 r)
    refine (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd.mono fun z hz ↦ ?_
    rw [Metric.mem_eball, edist_zero_right]
    have hz' : ‖z‖₊ < r0 := by
      rw [← NNReal.coe_lt_coe, coe_nnNorm]
      dsimp only [r0]
      rw [Real.coe_toNNReal r hr.le]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    exact lt_of_lt_of_le (by simpa [eNorm_eq_nnNorm] using ENNReal.coe_lt_coe.mpr hz') hr_le
  exact ⟨fun z hz ↦ (hg_an z hz).cexp, hg_an, hp_pos⟩

/-- **Exponential-domain reconstruction from combinatorial cumulant growth**: on a probability
space, if `X ∈ L^n(μ)` for all `n` and `∑' n, |diagCumulant n X μ| * r ^ n / n!` converges for
some `r > 0`, then `Set.Ioo (-r) r ⊆ interior (integrableExpSet X μ)`. -/
theorem Ioo_subset_interior_integrableExpSet_of_summable_diagCumulant
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hLp : ∀ n : ℕ, MemLp X n μ) {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ ↦ |diagCumulant n X μ| * r ^ n / (n.factorial : ℝ))) :
    Set.Ioo (-r) r ⊆ interior (integrableExpSet X μ) := by
  refine interior_maximal (fun t ht ↦ ?_) isOpen_Ioo
  have htr : |t| < r := abs_lt.mpr ht
  let absκ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else |diagCumulant n X μ|
  have habsκ0 : absκ 0 = 0 := rfl
  have hsum_abs : Summable (fun n : ℕ ↦ |absκ n| * r ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1] at hsum ⊢
    exact hsum.congr fun n ↦ by simp [absκ]
  obtain ⟨hF_an, hg_an, hp_pos⟩ := analyticOnNhd_exp_ofScalarsSum_cumulant hr hsum_abs
  let c_abs : ℕ → ℂ := fun n ↦ ((absκ n / (n.factorial : ℝ) : ℝ) : ℂ)
  let g_abs : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_abs
  let F_abs : ℂ → ℂ := fun z ↦ Complex.exp (g_abs z)
  have hg0 : g_abs 0 = 0 := by
    simp [g_abs, FormalMultilinearSeries.ofScalarsSum_zero, c_abs, habsκ0]
  have hF_taylor :
      TauCeti.taylorSeries F_abs 0 =
        (PowerSeries.exp ℂ).subst (PowerSeries.egf fun n : ℕ ↦ (absκ n : ℂ)) := by
    have hcomp := taylorSeries_exp_comp_zero Complex.exp_zero
      (fun z ↦ by rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.exp_analytic z)
      Complex.hasDerivAt_exp (hg_an 0 (Metric.mem_ball_self hr)) hg0
    have hg_t : TauCeti.taylorSeries g_abs 0 = PowerSeries.egf fun n : ℕ ↦ (absκ n : ℂ) := by
      rw [taylorSeries_eq_egf_iteratedDeriv (hg_an 0 (Metric.mem_ball_self hr))]
      ext n
      change PowerSeries.coeff n (PowerSeries.egf fun k ↦
        iteratedDeriv k (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c_abs) 0) = _
      rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf,
        FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero c_abs hp_pos n]
      simp only [c_abs, map_div₀, map_one, map_natCast]
      have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hfac]
    rwa [hg_t] at hcomp
  have hsum_ball : HasSum (fun n : ℕ ↦
      ((PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) *
        |t| ^ n : ℝ) : ℂ)) (F_abs ((|t| : ℝ) : ℂ)) := by
    have hball : ((|t| : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg t)]
      exact htr
    have hs := Complex.hasSum_taylorSeries_on_ball hF_an.differentiableOn hball
    refine hs.congr_fun fun n ↦ ?_
    have hcoeff_F : ((n.factorial : ℂ)⁻¹ * iteratedDeriv n F_abs 0) =
        ((PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) : ℝ) : ℂ) := by
      have ht := congrArg (PowerSeries.coeff n) hF_taylor
      rw [(hF_an 0 (Metric.mem_ball_self hr)).hasFPowerSeriesAt.coeff_taylorSeries,
        FormalMultilinearSeries.coeff_ofScalars] at ht
      have heq_sub :
          PowerSeries.coeff n ((PowerSeries.exp ℂ).subst (PowerSeries.egf fun k ↦ (absκ k : ℂ))) =
            ((PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) : ℝ) :
              ℂ) := by
        rw [PowerSeries.coeff_exp_subst_egf (by simp [habsκ0]),
          PowerSeries.coeff_exp_subst_egf habsκ0]
        push_cast
        simp
      rw [← heq_sub, ← ht]
      ring
    dsimp only [F_abs, g_abs, c_abs] at hcoeff_F
    simp only [sub_zero, smul_eq_mul]
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hcoeff_F]
    ring
  have hsum_even : Summable (fun m : ℕ ↦
      PowerSeries.coeff (2 * m) ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) *
        t ^ (2 * m)) := by
    have hsum_real : Summable (fun n : ℕ ↦
        PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) * |t| ^ n) :=
      (hsum_ball.map Complex.reCLM Complex.reCLM.continuous).summable
    refine (hsum_real.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega :
      Function.Injective fun m : ℕ ↦ 2 * m)).congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [pow_mul, sq_abs, ← pow_mul]
  have hX_ae : AEStronglyMeasurable X μ := (hLp 1).aestronglyMeasurable
  have hmoment_int (k : ℕ) : Integrable (fun ω ↦ X ω ^ k) μ := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · exact ((hLp k).norm_rpow (Nat.cast_ne_zero.mpr hk)
        (ENNReal.natCast_ne_top k)).integrable le_rfl |>.mono' (by fun_prop)
          (ae_of_all _ fun ω ↦ by simp [ENNReal.toReal_natCast, Real.rpow_natCast])
  have hdom (m : ℕ) :
      ∫ ω, (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ) ∂μ ≤
        PowerSeries.coeff (2 * m) ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) *
          t ^ (2 * m) := by
    have hrew : ∫ ω, (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ) ∂μ =
        (t ^ (2 * m) / ((2 * m).factorial : ℝ)) * ∫ ω, X ω ^ (2 * m) ∂μ := by
      rw [show (fun ω ↦ (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
          fun ω ↦ (t ^ (2 * m) / ((2 * m).factorial : ℝ)) * X ω ^ (2 * m) from
        funext fun ω ↦ by rw [mul_pow]; ring, integral_const_mul]
    rw [hrew]
    rcases m with _ | m
    · simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        integral_const, probReal_univ, smul_eq_mul, mul_one,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hsub0 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by simp [habsκ0] : PowerSeries.constantCoeff (PowerSeries.egf absκ) = 0)
        (PowerSeries.exp ℝ)
      change PowerSeries.constantCoeff ((PowerSeries.exp ℝ).subst (PowerSeries.egf absκ)) = _
        at hsub0
      rw [hsub0, PowerSeries.constantCoeff_exp]
      simp
    · have hk : 1 ≤ 2 * (m + 1) := by omega
      have hle : ∫ ω, X ω ^ (2 * (m + 1)) ∂μ ≤
          ∑ P : Finpartition (Finset.univ : Finset (Fin (2 * (m + 1)))),
            ∏ B ∈ P.parts, absκ B.card := by
        rw [integral_pow_eq_sum_finpartition_diagCumulant hk X μ]
        refine Finset.sum_le_sum fun P _ ↦ (le_abs_self _).trans ?_
        rw [Finset.abs_prod]
        exact le_of_eq (Finset.prod_congr rfl fun B hB ↦ by
          simp only [absκ, (Finset.card_pos.mpr (P.nonempty_of_mem_parts hB)).ne', ↓reduceIte])
      refine (mul_le_mul_of_nonneg_left hle
        (div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))).trans_eq ?_
      rw [PowerSeries.coeff_exp_subst_egf habsκ0]
      simp only [map_div₀, map_one, map_natCast]
      ring
  have hsum_mom : Summable (fun m : ℕ ↦ ∫ ω, (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ) ∂μ) :=
    Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun ω ↦
      div_nonneg (by rw [mul_pow, pow_mul (X ω) 2 m, pow_mul t 2 m]; positivity)
        (Nat.cast_nonneg _)) hdom hsum_even
  have hX_meas : AEMeasurable X μ := hX_ae.aemeasurable
  have hcosh_lint : ∫⁻ ω, ENNReal.ofReal (Real.cosh (t * X ω)) ∂μ =
      ∑' m : ℕ, ENNReal.ofReal (∫ ω, (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ) ∂μ) := by
    have hpt (ω : Ω) : ENNReal.ofReal (Real.cosh (t * X ω)) =
        ∑' m : ℕ, ENNReal.ofReal ((t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      rw [← (Real.hasSum_cosh (t * X ω)).tsum_eq]
      exact ENNReal.ofReal_tsum_of_nonneg (fun m ↦ div_nonneg (by rw [pow_mul]; positivity)
        (Nat.cast_nonneg _)) (Real.hasSum_cosh _).summable
    simp_rw [hpt]
    have hmeas_m (m : ℕ) :
        AEMeasurable (fun ω ↦ ENNReal.ofReal ((t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)))
          μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((hX_meas.const_mul t).pow_const (2 * m)).div_const _)
    rw [lintegral_tsum hmeas_m]
    refine tsum_congr fun m ↦ ?_
    have hint_m : Integrable (fun ω ↦ (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) μ := by
      rw [show (fun ω ↦ (t * X ω) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
          fun ω ↦ (t ^ (2 * m) / ((2 * m).factorial : ℝ)) * X ω ^ (2 * m) from
        funext fun ω ↦ by rw [mul_pow]; ring]
      exact (hmoment_int (2 * m)).const_mul _
    exact (ofReal_integral_eq_lintegral_ofReal hint_m
      (ae_of_all _ fun ω ↦ div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _))).symm
  have hcosh_lt : ∫⁻ ω, ENNReal.ofReal (Real.cosh (t * X ω)) ∂μ < ⊤ := by
    rw [hcosh_lint, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg fun ω ↦
      div_nonneg (by rw [pow_mul]; positivity) (Nat.cast_nonneg _)) hsum_mom]
    exact ENNReal.ofReal_lt_top
  refine ⟨(measurable_exp.comp_aemeasurable (hX_meas.const_mul t)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ (Real.exp_pos _).le)]
  have hexp_le (ω : Ω) : ENNReal.ofReal (Real.exp (t * X ω)) ≤
      2 * ENNReal.ofReal (Real.cosh (t * X ω)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(t * X ω))])
  exact lt_of_le_of_lt (lintegral_mono hexp_le)
    (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_lt_top (by simp) hcosh_lt)

/-- Pointwise membership in `integrableExpSet X μ` when `|t| < r` under summable combinatorial
cumulant growth. -/
theorem mem_integrableExpSet_of_summable_diagCumulant
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hLp : ∀ n : ℕ, MemLp X n μ) {r t : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ ↦ |diagCumulant n X μ| * r ^ n / (n.factorial : ℝ)))
    (ht : |t| < r) :
    t ∈ integrableExpSet X μ :=
  interior_subset (Ioo_subset_interior_integrableExpSet_of_summable_diagCumulant hLp hr hsum
    (abs_lt.mp ht))

/-- **Complex MGF reconstruction from combinatorial cumulant growth**: on the open complex disc
`Metric.ball (0 : ℂ) r`, `complexMGF X μ z` agrees with `Complex.exp (∑' n ≥ 1, κ_n * z^n / n!)`. -/
theorem complexMGF_eq_exp_tsum_diagCumulant
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hLp : ∀ n : ℕ, MemLp X n μ) {r : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ ↦ |diagCumulant n X μ| * r ^ n / (n.factorial : ℝ)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    complexMGF X μ z = Complex.exp
      (∑' n : ℕ, if n = 0 then 0 else (diagCumulant n X μ : ℂ) * z ^ n / (n.factorial : ℂ)) := by
  have hIoo := Ioo_subset_interior_integrableExpSet_of_summable_diagCumulant hLp hr hsum
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet X μ) := hIoo ⟨neg_lt_zero.mpr hr, hr⟩
  let κ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else diagCumulant n X μ
  have hsum_κ : Summable (fun n : ℕ ↦ |κ n| * r ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1] at hsum ⊢
    exact hsum.congr fun n ↦ by simp [κ]
  obtain ⟨hF_an, _, _⟩ := analyticOnNhd_exp_ofScalarsSum_cumulant hr hsum_κ
  let c : ℕ → ℂ := fun n ↦ ((κ n / (n.factorial : ℝ) : ℝ) : ℂ)
  let g : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) c
  let F : ℂ → ℂ := fun w ↦ Complex.exp (g w)
  have hM_an : AnalyticOnNhd ℂ (complexMGF X μ) (Metric.ball 0 r) := by
    refine analyticOnNhd_complexMGF.mono fun w hw ↦ hIoo (abs_lt.mp ?_)
    exact (Complex.abs_re_le_norm w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hκ_eq (n : ℕ) : cumulant X n μ = κ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [κ]
    · simp only [κ, hn, ↓reduceIte]
      exact (diagCumulant_eq_cumulant h0 (Nat.one_le_iff_ne_zero.mpr hn)).symm
  obtain ⟨ρ, hρ⟩ := (analyticAt_cgf h0).hasFPowerSeriesAt
  have hreal : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), complexMGF X μ (t : ℂ) = F (t : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem
      (Metric.ball_mem_nhds 0 hr) (Metric.eball_mem_nhds 0 hρ.r_pos))] with t ⟨htr, htρ⟩
    have hsum_cgf : HasSum (fun n : ℕ ↦ (κ n / (n.factorial : ℝ)) * t ^ n) (cgf X μ t) := by
      have hs := hρ.hasSum (by simpa using htρ)
      simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hs
      exact hs.congr_fun fun n ↦ by rw [← cumulant_def, hκ_eq n]
    have hg_val : g (t : ℂ) = (cgf X μ t : ℂ) := by
      have hs_c : HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ n) (cgf X μ t : ℂ) := by
        have hm := hsum_cgf.map Complex.ofRealCLM Complex.ofRealCLM.continuous
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul,
          Complex.ofReal_pow, c] using hm
      rw [← hs_c.tsum_eq]
      exact FormalMultilinearSeries.ofScalars_sum_eq c (t : ℂ)
    rw [complexMGF_ofReal, ← exp_cgf (interior_subset (hIoo (abs_lt.mp (by simpa using htr))))]
    dsimp only [F]
    rw [hg_val, Complex.ofReal_exp]
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), complexMGF X μ w = F w :=
    (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦ by
      simpa using hx).frequently hreal.frequently
  rw [hM_an.eqOn_of_preconnected_of_frequently_eq hF_an
    (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hfreq hz]
  simp only [FormalMultilinearSeries.ofScalars_sum_eq]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [κ]
  · simp only [κ, hn, ↓reduceIte]; push_cast; ring

/-- **Real MGF reconstruction from combinatorial cumulant growth**: for `|t| < r`,
`mgf X μ t = Real.exp (∑' n : ℕ, if n = 0 then 0 else diagCumulant n X μ * t ^ n / n!)`. -/
theorem mgf_eq_exp_tsum_diagCumulant
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hLp : ∀ n : ℕ, MemLp X n μ) {r t : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ ↦ |diagCumulant n X μ| * r ^ n / (n.factorial : ℝ)))
    (ht : |t| < r) :
    mgf X μ t = Real.exp
      (∑' n : ℕ, if n = 0 then 0 else diagCumulant n X μ * t ^ n / (n.factorial : ℝ)) := by
  have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real] using ht
  have hcx := complexMGF_eq_exp_tsum_diagCumulant hLp hr hsum hz
  have htsum_c :
      (∑' n : ℕ, if n = 0 then (0 : ℂ)
        else (diagCumulant n X μ : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ)) =
        ((∑' n : ℕ, if n = 0 then (0 : ℝ)
          else diagCumulant n X μ * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [complexMGF_ofReal, htsum_c, ← Complex.ofReal_exp] at hcx
  exact Complex.ofReal_injective hcx

/-- **Real CGF reconstruction from combinatorial cumulant growth**: for `|t| < r`,
`cgf X μ t = ∑' n : ℕ, if n = 0 then 0 else diagCumulant n X μ * t ^ n / n!`. -/
theorem cgf_eq_tsum_diagCumulant
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hLp : ∀ n : ℕ, MemLp X n μ) {r t : ℝ} (hr : 0 < r)
    (hsum : Summable (fun n : ℕ ↦ |diagCumulant n X μ| * r ^ n / (n.factorial : ℝ)))
    (ht : |t| < r) :
    cgf X μ t =
      ∑' n : ℕ, if n = 0 then 0 else diagCumulant n X μ * t ^ n / (n.factorial : ℝ) := by
  rw [cgf, mgf_eq_exp_tsum_diagCumulant hLp hr hsum ht, Real.log_exp]

end AnalyticBridge

/-! ### 4. Weak and Strict Lyapunov Inequalities -/

section LyapunovInequalities

private lemma lintegral_enorm_rpow_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {k : ℕ} (hk : 1 ≤ k) (hXk : MemLp X k μ) :
    ∫⁻ ω, ‖X ω‖ₑ ^ (k : ℝ) ∂μ = ENNReal.ofReal (∫ ω, |X ω| ^ k ∂μ) := by
  have hint : Integrable (fun ω ↦ |X ω| ^ k) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using
      hXk.integrable_norm_rpow (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top k)
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _)]

/-- **Weak Lyapunov inequality (`Lᵖ`-norm monotonicity form)**: on a probability space, for
`1 ≤ j ≤ n` and `X ∈ L^n(μ)`, `(∫ |X|^j ∂μ) ^ (1/j) ≤ (∫ |X|^n ∂μ) ^ (1/n)`. -/
theorem rpow_integral_abs_pow_le_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hX : MemLp X n μ) :
    (∫ ω, |X ω| ^ j ∂μ) ^ (1 / (j : ℝ)) ≤ (∫ ω, |X ω| ^ n ∂μ) ^ (1 / (n : ℝ)) := by
  have hnorm := eLpNorm'_le_eLpNorm'_of_exponent_le (Nat.cast_pos.mpr hj) (Nat.cast_le.mpr hjn)
    μ hX.aestronglyMeasurable
  simp only [eLpNorm'_eq_lintegral_eNorm,
    lintegral_enorm_rpow_eq_ofReal_integral hj (hX.mono_exponent (Nat.cast_le.mpr hjn)),
    lintegral_enorm_rpow_eq_ofReal_integral (hj.trans hjn) hX] at hnorm
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
      (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
      (by positivity)] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _)).mp hnorm

/-- **Weak Lyapunov inequality (power form)**: on a probability space, for `1 ≤ j ≤ n` and
`X ∈ L^n(μ)`, `∫ |X|^j ∂μ ≤ (∫ |X|^n ∂μ) ^ (j / n)`. -/
theorem integral_abs_pow_le_rpow_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hX : MemLp X n μ) :
    ∫ ω, |X ω| ^ j ∂μ ≤ (∫ ω, |X ω| ^ n ∂μ) ^ ((j : ℝ) / n) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _)
    (rpow_integral_abs_pow_le_rpow hj hjn hX) (Nat.cast_nonneg j)
  rw [← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hj0, Real.rpow_one,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _),
    one_div_mul_eq_div] at h1
  exact h1

/-- **Strict Lyapunov inequality**: on a probability space, if `1 ≤ j < n`, `X ∈ L^n(μ)`, and
`|X|` is not almost everywhere constant, then `∫ |X|^j ∂μ < (∫ |X|^n ∂μ) ^ (j / n)`. -/
theorem integral_abs_pow_lt_rpow_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {j n : ℕ} (hj : 1 ≤ j) (hjn : j < n)
    (hX : MemLp X n μ) (hnc : ¬ ∃ c : ℝ, ∀ᵐ ω ∂μ, |X ω| = c) :
    ∫ ω, |X ω| ^ j ∂μ < (∫ ω, |X ω| ^ n ∂μ) ^ ((j : ℝ) / n) := by
  refine lt_of_le_of_ne (integral_abs_pow_le_rpow_div hj hjn.le hX) fun heq ↦ ?_
  have hn : 1 ≤ n := hj.trans hjn.le
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpq : Real.HolderConjugate ((n : ℝ) / j) ((n : ℝ) / j).conjExponent :=
    Real.HolderConjugate.conjExponent ((one_lt_div hj_pos).mpr (Nat.cast_lt.mpr hjn))
  let f : Ω → ℝ≥0∞ := fun ω ↦ ‖X ω‖ₑ ^ (j : ℝ)
  let g : Ω → ℝ≥0∞ := fun _ ↦ 1
  have hfp : ∀ ω, f ω ^ ((n : ℝ) / j) = ‖X ω‖ₑ ^ (n : ℝ) := fun ω ↦ by
    simp only [f, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hj_pos.ne']
  have hfp_int : ∫⁻ ω, f ω ^ ((n : ℝ) / j) ∂μ = ENNReal.ofReal (∫ ω, |X ω| ^ n ∂μ) := by
    simp_rw [hfp]; exact lintegral_enorm_rpow_eq_ofReal_integral hn hX
  have hf_nontop : ∫⁻ ω, f ω ^ ((n : ℝ) / j) ∂μ ≠ ⊤ := by rw [hfp_int]; exact ENNReal.ofReal_ne_top
  have hf_nonzero : ∫⁻ ω, f ω ^ ((n : ℝ) / j) ∂μ ≠ 0 := by
    intro h0
    simp_rw [hfp] at h0
    rw [lintegral_eq_zero_iff' (hX.aestronglyMeasurable.eNorm.pow_const _)] at h0
    exact hnc ⟨0, h0.mono fun ω hω ↦ by simp at hω; simp [hω]⟩
  have hgq_int : ∫⁻ ω, g ω ^ ((n : ℝ) / j).conjExponent ∂μ = 1 := by simp [g]
  have hmul_eq : ∫⁻ ω, (f * g) ω ∂μ =
      (∫⁻ ω, f ω ^ ((n : ℝ) / j) ∂μ) ^ (1 / ((n : ℝ) / j)) *
        (∫⁻ ω, g ω ^ ((n : ℝ) / j).conjExponent ∂μ) ^ (1 / ((n : ℝ) / j).conjExponent) := by
    simp only [Pi.mul_apply, f, g, mul_one,
      lintegral_enorm_rpow_eq_ofReal_integral hj (hX.mono_exponent (Nat.cast_le.mpr hjn.le)),
      hfp_int, lintegral_one, measure_univ, ENNReal.one_rpow, one_div_div, heq]
    rw [← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
      (div_nonneg hj_pos.le hn_pos.le)]
  have hae := (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hpq
    (hX.aestronglyMeasurable.eNorm.pow_const _) aemeasurable_const hf_nontop
    (by rw [hgq_int]; exact ENNReal.one_ne_top) hf_nonzero
    (by rw [hgq_int]; exact one_ne_zero)).mp hmul_eq
  set A := ∫⁻ ω, f ω ^ ((n : ℝ) / j) ∂μ
  apply hnc
  refine ⟨(∫ ω', |X ω'| ^ n ∂μ) ^ (1 / (n : ℝ)), ?_⟩
  filter_upwards [hae] with ω hω
  simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, ENNReal.one_rpow, lintegral_one,
    measure_univ, inv_one, mul_one] at hω
  have hω' : A⁻¹ * ‖X ω‖ₑ ^ (n : ℝ) = 1 := by
    rwa [← hfp ω]
  have hAn : ‖X ω‖ₑ ^ (n : ℝ) = A := by
    calc
      ‖X ω‖ₑ ^ (n : ℝ) = A * (A⁻¹ * ‖X ω‖ₑ ^ (n : ℝ)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hf_nonzero hf_nontop, one_mul]
      _ = A := by rw [hω', mul_one]
  rw [hfp_int, Real.eNorm_eq_ofReal_abs, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (abs_nonneg _)] at hAn
  have hpow_eq := (ENNReal.ofReal_eq_ofReal_iff (pow_nonneg (abs_nonneg _) _)
    (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)).mp hAn
  calc
    |X ω| = (|X ω| ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    _ = (∫ ω', |X ω'| ^ n ∂μ) ^ (1 / (n : ℝ)) := by rw [Real.rpow_natCast, hpow_eq]

end LyapunovInequalities

end ProbabilityTheory
