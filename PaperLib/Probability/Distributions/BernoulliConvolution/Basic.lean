/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.CentralLimitTheorem.RademacherSeriesCLT
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Infinite Symmetric Bernoulli Convolutions: Series Realization, Self-Similarity, and Atomlessness

This module develops the foundational measure-theoretic, probabilistic, and Fourier/Laplace
analytic theory of square-summable symmetric Rademacher walks on arbitrary probability spaces and
infinite symmetric Bernoulli convolutions `ProbabilityTheory.bernoulliConvMeasure`:

1. **Independent symmetric Rademacher sequences and square-summable walks**:
   `ProbabilityTheory.IsIIDRademacherSeq` and `ProbabilityTheory.rademacherWalk`, joint law
   transport onto `ProbabilityTheory.rademacherSeqMeasure`, almost-sure partial-sum convergence,
   distribution invariance, `L²` integrability, zero mean, exact second moment, and the
   unconditionally convergent infinite-product characteristic function.
2. **Infinite symmetric Bernoulli convolution `bernoulliConvMeasure`**:
   defined for `1 < lam` as the law of `ProbabilityTheory.bernoulliConvSeries` (and `0` for
   `lam ≤ 1`), almost-sure absolute convergence of `∑' n, X n ω / lam ^ (n + 1)`, reflection
   symmetry (`IsNegInvariant`), compact support enclosure in `[-(1 / (lam - 1)), 1 / (lam - 1)]`,
   finiteness of all `Lᵖ`, polynomial, and exponential moments, global real-analyticity and
   smoothness of `mgf`, and infinite-product formulas for `charFun` and `mgf`.
3. **Scale-dilation, `k`-adic block decomposition, and Jessen–Wintner atomlessness**:
   one-step self-similarity, scale-dilation identities, `k`-adic block factorizations, and the
   Jessen–Wintner theorem that `bernoulliConvMeasure lam` has no atoms (`NullSingletonClass`).

## Main declarations

* `ProbabilityTheory.IsIIDRademacherSeq`, `ProbabilityTheory.isIIDRademacherSeq_rademacherSeq`,
  `ProbabilityTheory.IsIIDRademacherSeq.hasLaw_rademacherSeqMeasure`.
* `ProbabilityTheory.rademacherWalk`, `ProbabilityTheory.ae_tendsto_rademacherWalk`,
  `ProbabilityTheory.hasLaw_rademacherWalk`, `ProbabilityTheory.memLp_two_rademacherWalk`,
  `ProbabilityTheory.integral_rademacherWalk_eq_zero`,
  `ProbabilityTheory.integral_rademacherWalk_sq`,
  `ProbabilityTheory.integral_sub_rademacherWalk_sq`,
  `ProbabilityTheory.tendsto_integral_sq_sub_rademacherWalk`,
  `ProbabilityTheory.tendsto_eLpNorm_two_sub_rademacherWalk`,
  `ProbabilityTheory.multipliable_cos_of_summable_sq`,
  `ProbabilityTheory.hasProd_charFun_rademacherWalk`,
  `ProbabilityTheory.charFun_map_rademacherWalk`.
* `ProbabilityTheory.bernoulliConvWeight`, `ProbabilityTheory.bernoulliConvSeries`,
  `ProbabilityTheory.bernoulliConvMeasure`,
  `ProbabilityTheory.hasLaw_tsum_div_pow_bernoulliConvMeasure`,
  `ProbabilityTheory.bernoulliConvMeasure_map_neg`,
  `ProbabilityTheory.support_bernoulliConvMeasure_subset`,
  `ProbabilityTheory.integrableExpSet_id_bernoulliConvMeasure`,
  `ProbabilityTheory.analyticOnNhd_mgf_bernoulliConvMeasure`,
  `ProbabilityTheory.charFun_bernoulliConvMeasure`,
  `ProbabilityTheory.mgf_id_bernoulliConvMeasure`.
* `ProbabilityTheory.hasLaw_one_step_bernoulliConvMeasure`,
  `ProbabilityTheory.charFun_bernoulliConvMeasure_mul_pow`,
  `ProbabilityTheory.mgf_id_bernoulliConvMeasure_mul_pow`,
  `ProbabilityTheory.charFun_bernoulliConvMeasure_eq_prod_pow`,
  `ProbabilityTheory.mgf_id_bernoulliConvMeasure_eq_prod_pow`,
  `ProbabilityTheory.hasLaw_sum_pow_mul_bernoulliConvMeasure`.
* `ProbabilityTheory.bernoulliConvMeasure_singleton`,
  `ProbabilityTheory.instNullSingletonClassBernoulliConvMeasure`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Independent Symmetric Rademacher Sequences -/

section IIDRademacherSeq

/-- Predicate registering that `X : ℕ → Ω → ℝ` is a sequence of mutually independent random
variables on `(Ω, P)` each having the symmetric `±1` law `TauCeti.Probability.rademacherMeasure`. -/
def IsIIDRademacherSeq {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  iIndepFun X P ∧ ∀ n, HasLaw (X n) TauCeti.Probability.rademacherMeasure P

/-- Definitional unfolding of `ProbabilityTheory.IsIIDRademacherSeq`. -/
theorem isIIDRademacherSeq_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsIIDRademacherSeq X P =
      (iIndepFun X P ∧ ∀ n, HasLaw (X n) TauCeti.Probability.rademacherMeasure P) := rfl

/-- The canonical coordinate projections on `RademacherSeq ℕ` form an `IsIIDRademacherSeq` under
`rademacherSeqMeasure ℕ`. -/
theorem isIIDRademacherSeq_rademacherSeq :
    IsIIDRademacherSeq (fun n (ω : RademacherSeq ℕ) ↦ ω n) (rademacherSeqMeasure ℕ) :=
  ⟨iIndepFun_rademacherSeq ℕ, fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable, measure_map_eval_rademacherSeq ℕ n⟩⟩

section SequenceProps

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}

@[simp, grind =]
theorem isIIDRademacherSeq_iff :
    IsIIDRademacherSeq X P ↔
      iIndepFun X P ∧ ∀ n, HasLaw (X n) TauCeti.Probability.rademacherMeasure P := Iff.rfl

/-- Mutual independence extracted from `IsIIDRademacherSeq`. -/
theorem IsIIDRademacherSeq.iIndepFun (hX : IsIIDRademacherSeq X P) : iIndepFun X P := hX.1

/-- Marginal Rademacher law of the `n`-th coordinate extracted from `IsIIDRademacherSeq`. -/
theorem IsIIDRademacherSeq.hasLaw (hX : IsIIDRademacherSeq X P) (n : ℕ) :
    HasLaw (X n) TauCeti.Probability.rademacherMeasure P := hX.2 n

/-- Any measure supporting an `IsIIDRademacherSeq` is a probability measure. -/
theorem IsIIDRademacherSeq.isProbabilityMeasure (hX : IsIIDRademacherSeq X P) :
    IsProbabilityMeasure P := (hX.2 0).isProbabilityMeasure

/-- Each coordinate of an `IsIIDRademacherSeq` has absolute value `1` almost everywhere. -/
theorem IsIIDRademacherSeq.ae_abs_eq_one (hX : IsIIDRademacherSeq X P) (n : ℕ) :
    ∀ᵐ ω ∂P, |X n ω| = 1 := by
  filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (hX.2 n).map_eq] with ω hω
  rcases hω with h1 | h1 <;> simp [h1]

/-- Almost surely, every coordinate of an `IsIIDRademacherSeq` simultaneously has absolute value
`1`. -/
theorem IsIIDRademacherSeq.ae_forall_abs_eq_one (hX : IsIIDRademacherSeq X P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, |X n ω| = 1 :=
  ae_all_iff.mpr hX.ae_abs_eq_one

/-- Joint law transport: for any `IsIIDRademacherSeq X P`, the sequence-valued map
`ω ↦ (n ↦ X n ω)` is `P`-a.e. measurable and has law `rademacherSeqMeasure ℕ`. -/
theorem IsIIDRademacherSeq.hasLaw_rademacherSeqMeasure (hX : IsIIDRademacherSeq X P) :
    HasLaw (fun ω (n : ℕ) ↦ X n ω) (rademacherSeqMeasure ℕ) P := by
  rw [rademacherSeqMeasure_def]
  exact hX.1.hasLaw_infinitePi hX.2 (aemeasurable_pi_iff.2 fun n ↦ (hX.2 n).aemeasurable)

end SequenceProps

end IIDRademacherSeq

/-! ### Unconditional Cosine and Hyperbolic-Cosine Infinite Products -/

section InfiniteProducts

/-- For a square-summable real sequence `c`, the real infinite product `∏' n, cos (t * c n)`
converges unconditionally for every `t : ℝ`. -/
theorem multipliable_real_cos_of_summable_sq {c : ℕ → ℝ} (hc : Summable fun n ↦ c n ^ 2)
    (t : ℝ) : Multipliable fun n : ℕ ↦ Real.cos (t * c n) := by
  have hsum : Summable fun n : ℕ ↦ ‖Real.cos (t * c n) - 1‖ := by
    refine (hc.mul_left (t ^ 2 / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x := t * c n), mul_pow t (c n) 2]
  simpa using multipliable_one_add_of_summable hsum

/-- For a square-summable real sequence `c`, the complex-cast infinite product
`∏' n, (cos (t * c n) : ℂ)` converges unconditionally for every `t : ℝ`. -/
theorem multipliable_cos_of_summable_sq {c : ℕ → ℝ} (hc : Summable fun n ↦ c n ^ 2) (t : ℝ) :
    Multipliable fun n : ℕ ↦ (Real.cos (t * c n) : ℂ) :=
  ((multipliable_real_cos_of_summable_sq hc t).hasProd.map Complex.ofRealHom
    Complex.continuous_ofReal).multipliable

/-- For a square-summable real sequence `c`, the real infinite product `∏' n, cosh (t * c n)`
converges unconditionally for every `t : ℝ`. -/
theorem multipliable_cosh_of_summable_sq {c : ℕ → ℝ} (hc : Summable fun n ↦ c n ^ 2)
    (t : ℝ) : Multipliable fun n : ℕ ↦ Real.cosh (t * c n) := by
  have h1le : ∀ u : ℝ, 1 ≤ Real.cosh u := fun u ↦ by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp u, Real.add_one_le_exp (-u)]
  refine Real.multipliable_of_summable_log (fun _ ↦ Real.cosh_pos _) ?_
  refine (hc.mul_left (t ^ 2 / 2)).of_nonneg_of_le
    (fun n ↦ Real.log_nonneg (h1le (t * c n))) fun n ↦ ?_
  have hlog : Real.log (Real.cosh (t * c n)) ≤ (t * c n) ^ 2 / 2 :=
    (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr (Real.cosh_le_exp_half_sq _)
  linarith [mul_pow t (c n) 2]

end InfiniteProducts

/-! ### Square-Summable Rademacher Walks on Arbitrary Probability Spaces -/

section RademacherWalk

private lemma iUnion_range_eq_univ : (⋃ N : ℕ, (Finset.range N : Set ℕ)) = Set.univ := by
  ext n; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_univ, iff_true]
  exact ⟨n + 1, Nat.lt_succ_self n⟩

/-- Pointwise limit along `Finset.range N` of the weighted Rademacher partial sums
`∑ n ∈ Finset.range N, c n * X n ω`, defined via `Filter.limUnder Filter.atTop`. -/
def rademacherWalk {Ω : Type*} (c : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  Filter.limUnder Filter.atTop fun N ↦ ∑ n ∈ Finset.range N, c n * X n ω

/-- Definitional unfolding of `ProbabilityTheory.rademacherWalk`. -/
theorem rademacherWalk_def {Ω : Type*} (c : ℕ → ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    rademacherWalk c X ω =
      Filter.limUnder Filter.atTop fun N ↦ ∑ n ∈ Finset.range N, c n * X n ω := rfl

/-- Factorization of `rademacherWalk c X` through the canonical sequence-space functional
`rademacherSeries ℕ Finset.range c`. -/
theorem rademacherWalk_eq_comp {Ω : Type*} (c : ℕ → ℝ) (X : ℕ → Ω → ℝ) :
    rademacherWalk c X = rademacherSeries ℕ Finset.range c ∘ fun ω n ↦ X n ω := by
  ext ω; rw [rademacherWalk_def, Function.comp_apply, rademacherSeries_def]

@[simp, grind =]
theorem rademacherWalk_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) : rademacherWalk 0 X ω = 0 := by
  simp [rademacherWalk_eq_comp]

section WalkLaw

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Almost-sure convergence of the partial sums `∑ n ∈ Finset.range N, c n * X n ω` to
`rademacherWalk c X ω` for any `IsIIDRademacherSeq X P` and square-summable weights `c`. -/
theorem ae_tendsto_rademacherWalk (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * X n ω) atTop
      (𝓝 (rademacherWalk c X ω)) := by
  have hlaw := hX.hasLaw_rademacherSeqMeasure
  have hae : ∀ᵐ η ∂P.map (fun ω n ↦ X n ω),
      Tendsto (fun N ↦ ∑ n ∈ Finset.range N, c n * η n) atTop
        (𝓝 (rademacherSeries ℕ Finset.range c η)) := by
    rw [hlaw.map_eq]; exact ae_tendsto_rademacherSeries Finset.range_mono iUnion_range_eq_univ hc
  filter_upwards [ae_of_ae_map hlaw.aemeasurable hae] with ω hω
  simpa [rademacherWalk_eq_comp] using hω

/-- Distribution invariance: for any `IsIIDRademacherSeq X P` and weight sequence `c`,
`rademacherWalk c X` has law `(rademacherSeqMeasure ℕ).map (rademacherSeries ℕ Finset.range c)`. -/
theorem hasLaw_rademacherWalk (hX : IsIIDRademacherSeq X P) (c : ℕ → ℝ) :
    HasLaw (rademacherWalk c X)
      ((rademacherSeqMeasure ℕ).map (rademacherSeries ℕ Finset.range c)) P := by
  rw [rademacherWalk_eq_comp]
  exact (hasLaw_map (measurable_rademacherSeries ℕ Finset.range c).aemeasurable).comp
    hX.hasLaw_rademacherSeqMeasure

/-- Square-integrability (`L²`) of `rademacherWalk c X` for square-summable weights `c`. -/
theorem memLp_two_rademacherWalk (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) : MemLp (rademacherWalk c X) 2 P := by
  rw [rademacherWalk_eq_comp]
  exact hX.hasLaw_rademacherSeqMeasure.memLp_comp
    (memLp_two_rademacherSeries Finset.range_mono iUnion_range_eq_univ hc)

/-- Centeredness of `rademacherWalk c X` for square-summable weights `c`. -/
theorem integral_rademacherWalk_eq_zero (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) : ∫ ω, rademacherWalk c X ω ∂P = 0 := by
  rw [rademacherWalk_eq_comp,
    hX.hasLaw_rademacherSeqMeasure.integral_comp
      (measurable_rademacherSeries ℕ Finset.range c).aestronglyMeasurable,
    integral_rademacherSeries_eq_zero Finset.range_mono iUnion_range_eq_univ hc]

/-- Exact second moment `∫ ω, rademacherWalk c X ω ^ 2 ∂P = ∑' n, c n ^ 2` for square-summable
weights `c`. -/
theorem integral_rademacherWalk_sq (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) :
    ∫ ω, rademacherWalk c X ω ^ 2 ∂P = ∑' n : ℕ, c n ^ 2 := by
  have hcomp : ∀ ω, rademacherWalk c X ω ^ 2 =
      ((rademacherSeries ℕ Finset.range c * rademacherSeries ℕ Finset.range c) ∘
        fun ω n ↦ X n ω) ω := fun ω ↦ by simp [rademacherWalk_eq_comp, sq]
  simp_rw [hcomp]
  rw [hX.hasLaw_rademacherSeqMeasure.integral_comp
      ((measurable_rademacherSeries ℕ Finset.range c).mul
        (measurable_rademacherSeries ℕ Finset.range c)).aestronglyMeasurable]
  dsimp only [Pi.mul_apply]
  rw [integral_rademacherSeries_mul Finset.range_mono iUnion_range_eq_univ hc hc]
  simp_rw [← sq]

private lemma ae_rademacherWalk_tail_eq_sub (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) (N : ℕ) :
    (fun ω ↦ (∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X ω) =ᵐ[P]
      fun ω ↦ -rademacherWalk (fun n ↦ if n < N then 0 else c n) X ω := by
  filter_upwards [ae_tendsto_rademacherWalk hX hc] with ω hω
  have hlim : Tendsto (fun M ↦ ∑ n ∈ Finset.range M, (if n < N then 0 else c n) * X n ω)
      atTop (𝓝 (rademacherWalk c X ω - ∑ n ∈ Finset.range N, c n * X n ω)) := by
    refine (hω.sub_const (∑ n ∈ Finset.range N, c n * X n ω)).congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [Finset.sum_range_add, Finset.sum_range_add, add_sub_cancel_left]
    have h0 : ∑ x ∈ Finset.range N, (if x < N then 0 else c x) * X x ω = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [Finset.mem_range.mp hx]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnot : ¬ N + x < N := by omega
    simp [hnot]
  rw [rademacherWalk_def (fun n ↦ if n < N then 0 else c n), hlim.limUnder_eq]
  ring

/-- Exact mean-square truncation error for the partial sums of `rademacherWalk c X`:
`∫ ω, ((∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X ω) ^ 2 ∂P =
  (∑' n, c n ^ 2) - ∑ n ∈ Finset.range N, c n ^ 2`. -/
theorem integral_sub_rademacherWalk_sq (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) (N : ℕ) :
    ∫ ω, ((∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X ω) ^ 2 ∂P =
      (∑' n : ℕ, c n ^ 2) - ∑ n ∈ Finset.range N, c n ^ 2 := by
  let cTail : ℕ → ℝ := fun n ↦ if n < N then 0 else c n
  have hcTail : Summable fun n ↦ cTail n ^ 2 := by
    refine hc.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    dsimp only [cTail]
    split_ifs <;> simp [sq_nonneg]
  have hae : (fun ω ↦ ((∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X ω) ^ 2) =ᵐ[P]
      fun ω ↦ rademacherWalk cTail X ω ^ 2 := by
    filter_upwards [ae_rademacherWalk_tail_eq_sub hX hc N] with ω hω
    dsimp only [cTail] at hω ⊢
    rw [hω, neg_sq]
  rw [integral_congr_ae hae, integral_rademacherWalk_sq hX hcTail,
    ← hc.sum_add_tsum_nat_add N, ← hcTail.sum_add_tsum_nat_add N]
  have hhead : ∑ i ∈ Finset.range N, cTail i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [cTail, Finset.mem_range.mp hi]
  have htail : (∑' i : ℕ, cTail (i + N) ^ 2) = ∑' i : ℕ, c (i + N) ^ 2 :=
    tsum_congr fun i ↦ by
      have hnot : ¬ i + N < N := by omega
      simp [cTail, hnot]
  linarith

/-- Mean-square (`L²`) convergence of the partial sums `∑ n ∈ Finset.range N, c n * X n ω` to
`rademacherWalk c X ω` for square-summable weights `c`. -/
theorem tendsto_integral_sq_sub_rademacherWalk (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) :
    Tendsto (fun N ↦ ∫ ω, ((∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  simp_rw [integral_sub_rademacherWalk_sq hX hc]
  rw [← sub_self (∑' n : ℕ, c n ^ 2)]
  exact tendsto_const_nhds.sub hc.hasSum.tendsto_sum_nat

/-- `L²(P)` norm convergence (`eLpNorm ... 2 P → 0`) of the partial sums
`∑ n ∈ Finset.range N, c n * X n ω` to `rademacherWalk c X` for square-summable weights `c`. -/
theorem tendsto_eLpNorm_two_sub_rademacherWalk (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) :
    Tendsto
      (fun N ↦ eLpNorm ((fun ω ↦ ∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X) 2 P)
      atTop (𝓝 0) := by
  have heq : ∀ N : ℕ,
      eLpNorm ((fun ω ↦ ∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X) 2 P =
        ENNReal.ofReal
          (Real.sqrt (∫ ω, ((∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X ω) ^ 2 ∂P)) :=
    fun N ↦ by
      let cTail : ℕ → ℝ := fun n ↦ if n < N then 0 else c n
      have hcTail : Summable fun n ↦ cTail n ^ 2 := by
        refine hc.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
        dsimp only [cTail]
        split_ifs <;> simp [sq_nonneg]
      have hmem : MemLp ((fun ω ↦ ∑ n ∈ Finset.range N, c n * X n ω) - rademacherWalk c X) 2 P :=
        (memLp_two_rademacherWalk hX hcTail).neg.ae_eq (ae_rademacherWalk_tail_eq_sub hX hc N).symm
      rw [hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      norm_num [Real.sqrt_eq_rpow]
  simp_rw [heq]
  have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt x)) :=
    ENNReal.continuous_ofReal.comp Real.continuous_sqrt
  simpa only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] using
    (hcont.tendsto 0).comp (tendsto_integral_sq_sub_rademacherWalk hX hc)

/-- Unconditional infinite-product convergence `HasProd (fun n ↦ (cos (t * c n) : ℂ))` to the
characteristic function of `P.map (rademacherWalk c X)`. -/
theorem hasProd_charFun_rademacherWalk (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) (t : ℝ) :
    HasProd (fun n : ℕ ↦ (Real.cos (t * c n) : ℂ))
      (charFun (P.map (rademacherWalk c X)) t) := by
  refine (multipliable_cos_of_summable_sq hc t).hasProd_iff_tendsto_nat.mpr ?_
  rw [(hasLaw_rademacherWalk hX c).map_eq]
  simpa only [charFun_map_sum_rademacherSeq] using
    tendsto_charFun_sum_rademacherSeries Finset.range_mono iUnion_range_eq_univ hc t

/-- Infinite-product formula for the characteristic function of `P.map (rademacherWalk c X)`. -/
theorem charFun_map_rademacherWalk (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) (t : ℝ) :
    charFun (P.map (rademacherWalk c X)) t = ∏' n : ℕ, (Real.cos (t * c n) : ℂ) :=
  (hasProd_charFun_rademacherWalk hX hc t).tprod_eq.symm

/-- Real-cast infinite-product formula for the characteristic function of
`P.map (rademacherWalk c X)`. -/
theorem charFun_map_rademacherWalk_eq_ofReal (hX : IsIIDRademacherSeq X P) {c : ℕ → ℝ}
    (hc : Summable fun n ↦ c n ^ 2) (t : ℝ) :
    charFun (P.map (rademacherWalk c X)) t = ((∏' n : ℕ, Real.cos (t * c n) : ℝ) : ℂ) := by
  rw [charFun_map_rademacherWalk hX hc t]
  exact ((multipliable_real_cos_of_summable_sq hc t).map_tprod Complex.ofRealHom
    Complex.continuous_ofReal).symm

end WalkLaw

end RademacherWalk

/-! ### Infinite Symmetric Bernoulli Convolution `bernoulliConvMeasure` -/

section BernoulliConvMeasure

/-- Geometric step-size sequence `n ↦ (lam ^ (n + 1))⁻¹` for the symmetric Bernoulli convolution
at scale parameter `lam`. -/
def bernoulliConvWeight (lam : ℝ) (n : ℕ) : ℝ := (lam ^ (n + 1))⁻¹

/-- Definitional unfolding of `ProbabilityTheory.bernoulliConvWeight`. -/
theorem bernoulliConvWeight_def (lam : ℝ) (n : ℕ) :
    bernoulliConvWeight lam n = (lam ^ (n + 1))⁻¹ := rfl

@[simp, grind =]
theorem bernoulliConvWeight_apply (lam : ℝ) (n : ℕ) :
    bernoulliConvWeight lam n = (lam ^ (n + 1))⁻¹ := rfl

/-- For `1 < lam`, `bernoulliConvWeight lam` is summable. -/
theorem summable_bernoulliConvWeight {lam : ℝ} (h : 1 < lam) :
    Summable (bernoulliConvWeight lam) := by
  have hgeom : Summable fun n : ℕ ↦ lam⁻¹ * (lam⁻¹) ^ n :=
    (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_le_one.trans h.le))
      (inv_lt_one_of_one_lt₀ h)).mul_left lam⁻¹
  exact hgeom.congr fun n ↦ by rw [bernoulliConvWeight_apply, inv_pow, pow_succ', mul_inv]

/-- Exact geometric sum `∑' n, (lam ^ (n + 1))⁻¹ = 1 / (lam - 1)` for `1 < lam`. -/
theorem tsum_bernoulliConvWeight {lam : ℝ} (h : 1 < lam) :
    ∑' n : ℕ, bernoulliConvWeight lam n = 1 / (lam - 1) := by
  have hpos : 0 < lam := zero_lt_one.trans h
  have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h.ne'
  have heq : bernoulliConvWeight lam = fun n : ℕ ↦ lam⁻¹ * (lam⁻¹) ^ n := by
    ext n; rw [bernoulliConvWeight_apply, inv_pow, pow_succ', mul_inv]
  rw [heq, tsum_mul_left,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hpos.le) (inv_lt_one_of_one_lt₀ h)]
  field_simp

/-- For `1 < lam`, the squared geometric weights `(bernoulliConvWeight lam n) ^ 2` are summable. -/
theorem summable_sq_bernoulliConvWeight {lam : ℝ} (h : 1 < lam) :
    Summable fun n : ℕ ↦ bernoulliConvWeight lam n ^ 2 := by
  refine (summable_bernoulliConvWeight (one_lt_pow₀ h two_ne_zero)).congr fun n ↦ ?_
  rw [bernoulliConvWeight_apply, bernoulliConvWeight_apply, inv_pow, ← pow_mul, ← pow_mul,
    mul_comm 2 (n + 1)]

/-- Exact sum of squared weights `∑' n, (bernoulliConvWeight lam n) ^ 2 = 1 / (lam ^ 2 - 1)` for
`1 < lam`. -/
theorem tsum_sq_bernoulliConvWeight {lam : ℝ} (h : 1 < lam) :
    ∑' n : ℕ, bernoulliConvWeight lam n ^ 2 = 1 / (lam ^ 2 - 1) := by
  have heq : (fun n : ℕ ↦ bernoulliConvWeight lam n ^ 2) = bernoulliConvWeight (lam ^ 2) := by
    ext n; rw [bernoulliConvWeight_apply, bernoulliConvWeight_apply, inv_pow, ← pow_mul, ← pow_mul,
      mul_comm 2 (n + 1)]
  rw [heq, tsum_bernoulliConvWeight (one_lt_pow₀ h two_ne_zero)]

/-- Canonical symmetric Bernoulli convolution series on `RademacherSeq ℕ` with geometric weights
`bernoulliConvWeight lam`. -/
def bernoulliConvSeries (lam : ℝ) : RademacherSeq ℕ → ℝ :=
  rademacherSeries ℕ Finset.range (bernoulliConvWeight lam)

/-- Definitional unfolding of `ProbabilityTheory.bernoulliConvSeries`. -/
theorem bernoulliConvSeries_def (lam : ℝ) :
    bernoulliConvSeries lam = rademacherSeries ℕ Finset.range (bernoulliConvWeight lam) := rfl

/-- Measurability of `ProbabilityTheory.bernoulliConvSeries`. -/
@[fun_prop]
theorem measurable_bernoulliConvSeries (lam : ℝ) : Measurable (bernoulliConvSeries lam) :=
  bernoulliConvSeries_def lam ▸ measurable_rademacherSeries ℕ Finset.range (bernoulliConvWeight lam)

/-- Infinite symmetric Bernoulli convolution measure `μ_λ` on `ℝ`: for `1 < lam` it is the law of
`bernoulliConvSeries lam` under `rademacherSeqMeasure ℕ`, and for `lam ≤ 1` it is the zero
measure. -/
def bernoulliConvMeasure (lam : ℝ) : Measure ℝ :=
  if 1 < lam then (rademacherSeqMeasure ℕ).map (bernoulliConvSeries lam) else 0

/-- Definitional unfolding of `ProbabilityTheory.bernoulliConvMeasure`. -/
theorem bernoulliConvMeasure_def (lam : ℝ) :
    bernoulliConvMeasure lam =
      if 1 < lam then (rademacherSeqMeasure ℕ).map (bernoulliConvSeries lam) else 0 := rfl

/-- For `1 < lam`, `bernoulliConvMeasure lam` unfolds to the pushforward of `rademacherSeqMeasure ℕ`
along `bernoulliConvSeries lam`. -/
theorem bernoulliConvMeasure_of_one_lt {lam : ℝ} (h : 1 < lam) :
    bernoulliConvMeasure lam = (rademacherSeqMeasure ℕ).map (bernoulliConvSeries lam) := by
  rw [bernoulliConvMeasure_def, ite_eq_left h]

@[simp, grind =]
theorem bernoulliConvMeasure_of_le_one {lam : ℝ} (h : lam ≤ 1) :
    bernoulliConvMeasure lam = 0 := by
  rw [bernoulliConvMeasure_def, ite_eq_right (not_lt.mpr h)]

/-- For `1 < lam`, `bernoulliConvMeasure lam` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) :
    IsProbabilityMeasure (bernoulliConvMeasure lam) := by
  rw [bernoulliConvMeasure_of_one_lt h]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_bernoulliConvSeries lam).aemeasurable).mpr inferInstance

/-- `bernoulliConvMeasure lam` is a finite measure for every `lam : ℝ` (a probability measure for
`1 < lam` and the zero measure for `lam ≤ 1`). -/
instance instIsFiniteMeasureBernoulliConvMeasure (lam : ℝ) :
    IsFiniteMeasure (bernoulliConvMeasure lam) := by
  rcases lt_or_ge 1 lam with h | h
  · have := isProbabilityMeasure_bernoulliConvMeasure h; infer_instance
  · rw [bernoulliConvMeasure_of_le_one h]; infer_instance

/-- Almost-sure absolute summability of `n ↦ X n ω / lam ^ (n + 1)` for any
`IsIIDRademacherSeq X P` when `1 < lam`. -/
theorem ae_summable_div_pow_of_isIIDRademacherSeq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsIIDRademacherSeq X P) {lam : ℝ} (h : 1 < lam) :
    ∀ᵐ ω ∂P, Summable fun n : ℕ ↦ X n ω / lam ^ (n + 1) := by
  have hpos : 0 < lam := zero_lt_one.trans h
  filter_upwards [hX.ae_forall_abs_eq_one] with ω hω
  refine (summable_bernoulliConvWeight h).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, hω n, abs_of_pos (pow_pos hpos (n + 1)), one_div,
    bernoulliConvWeight_apply]

/-- Almost-sure equality between `rademacherWalk (bernoulliConvWeight lam) X` and the convergent
series `∑' n, X n ω / lam ^ (n + 1)` when `1 < lam`. -/
theorem ae_rademacherWalk_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hX : IsIIDRademacherSeq X P) {lam : ℝ} (h : 1 < lam) :
    ∀ᵐ ω ∂P,
      rademacherWalk (bernoulliConvWeight lam) X ω = ∑' n : ℕ, X n ω / lam ^ (n + 1) := by
  filter_upwards [ae_summable_div_pow_of_isIIDRademacherSeq hX h] with ω hω
  have hterm : (fun N ↦ ∑ n ∈ Finset.range N, bernoulliConvWeight lam n * X n ω) =
      fun N ↦ ∑ n ∈ Finset.range N, X n ω / lam ^ (n + 1) := by
    ext N; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [bernoulliConvWeight_apply, inv_mul_eq_div]
  rw [rademacherWalk_def, hterm]
  exact hω.hasSum.tendsto_sum_nat.limUnder_eq

/-- For any `IsIIDRademacherSeq X P` and `1 < lam`, the infinite series
`ω ↦ ∑' n, X n ω / lam ^ (n + 1)` has law `bernoulliConvMeasure lam`. -/
theorem hasLaw_tsum_div_pow_bernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} (hX : IsIIDRademacherSeq X P) {lam : ℝ} (h : 1 < lam) :
    HasLaw (fun ω ↦ ∑' n : ℕ, X n ω / lam ^ (n + 1)) (bernoulliConvMeasure lam) P := by
  have hwalk : HasLaw (rademacherWalk (bernoulliConvWeight lam) X)
      (bernoulliConvMeasure lam) P := by
    rw [bernoulliConvMeasure_of_one_lt h, bernoulliConvSeries_def]
    exact hasLaw_rademacherWalk hX (bernoulliConvWeight lam)
  exact hwalk.congr (Filter.EventuallyEq.symm (ae_rademacherWalk_eq_tsum hX h))

/-- Infinite-product formula for the characteristic function of `bernoulliConvMeasure lam` when
`1 < lam`. -/
theorem charFun_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) (t : ℝ) :
    charFun (bernoulliConvMeasure lam) t = ∏' n : ℕ, (Real.cos (t / lam ^ (n + 1)) : ℂ) := by
  have hwalk := charFun_map_rademacherWalk isIIDRademacherSeq_rademacherSeq
    (summable_sq_bernoulliConvWeight h) t
  have hmap : (rademacherSeqMeasure ℕ).map
      (rademacherWalk (bernoulliConvWeight lam) fun n ω ↦ ω n) = bernoulliConvMeasure lam := by
    rw [rademacherWalk_eq_comp, bernoulliConvMeasure_of_one_lt h, bernoulliConvSeries_def]; rfl
  rw [← hmap, hwalk]
  exact tprod_congr fun n ↦ by rw [bernoulliConvWeight_apply, ← div_eq_mul_inv]

/-- Real-cast infinite-product formula for the characteristic function of
`bernoulliConvMeasure lam` when `1 < lam`. -/
theorem charFun_bernoulliConvMeasure_eq_ofReal {lam : ℝ} (h : 1 < lam) (t : ℝ) :
    charFun (bernoulliConvMeasure lam) t =
      ((∏' n : ℕ, Real.cos (t / lam ^ (n + 1)) : ℝ) : ℂ) := by
  rw [charFun_bernoulliConvMeasure h t]
  have hmul : Multipliable fun n : ℕ ↦ Real.cos (t / lam ^ (n + 1)) := by
    simpa only [bernoulliConvWeight_apply, ← div_eq_mul_inv] using
      multipliable_real_cos_of_summable_sq (summable_sq_bernoulliConvWeight h) t
  exact (hmul.map_tprod Complex.ofRealHom Complex.continuous_ofReal).symm

/-- Reflection symmetry: `bernoulliConvMeasure lam` is invariant under `Neg.neg` for all
`lam : ℝ`. -/
theorem bernoulliConvMeasure_map_neg (lam : ℝ) :
    (bernoulliConvMeasure lam).map Neg.neg = bernoulliConvMeasure lam := by
  rcases lt_or_ge 1 lam with h | h
  · apply Measure.ext_of_charFun; ext t
    have hneg : charFun ((bernoulliConvMeasure lam).map Neg.neg) t =
        charFun (bernoulliConvMeasure lam) (-t) := by
      rw [charFun_apply_real, charFun_apply_real,
        integral_map measurable_neg.aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun x ↦ by push_cast; ring_nf)
    rw [hneg, charFun_bernoulliConvMeasure h (-t), charFun_bernoulliConvMeasure h t]
    exact tprod_congr fun n ↦ by rw [neg_div, Real.cos_neg]
  · simp [bernoulliConvMeasure_of_le_one h]

/-- `bernoulliConvMeasure lam` is negation-invariant as a measure on the additive group `ℝ`. -/
instance instIsNegInvariantBernoulliConvMeasure (lam : ℝ) :
    (bernoulliConvMeasure lam).IsNegInvariant :=
  ⟨by simpa [Measure.neg_def] using bernoulliConvMeasure_map_neg lam⟩

/-- For `1 < lam`, `bernoulliConvMeasure lam` is almost everywhere supported in the compact
interval `[-(1 / (lam - 1)), 1 / (lam - 1)]`. -/
theorem ae_mem_Icc_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) :
    ∀ᵐ x ∂bernoulliConvMeasure lam, x ∈ Set.Icc (-(1 / (lam - 1))) (1 / (lam - 1)) := by
  have hpos : 0 < lam := zero_lt_one.trans h
  rw [bernoulliConvMeasure_of_one_lt h]
  refine (ae_map_iff (p := fun x ↦ x ∈ Set.Icc (-(1 / (lam - 1))) (1 / (lam - 1)))
    (measurable_bernoulliConvSeries lam).aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [ae_rademacherWalk_eq_tsum isIIDRademacherSeq_rademacherSeq h,
    isIIDRademacherSeq_rademacherSeq.ae_forall_abs_eq_one,
    ae_summable_div_pow_of_isIIDRademacherSeq isIIDRademacherSeq_rademacherSeq h]
    with ω hω_eq hω_abs hω_sum
  have hser : bernoulliConvSeries lam ω = ∑' n : ℕ, ω n / lam ^ (n + 1) := by
    simpa [bernoulliConvSeries_def, rademacherWalk_eq_comp] using hω_eq
  rw [Set.mem_Icc, ← abs_le, hser]
  calc |∑' n : ℕ, ω n / lam ^ (n + 1)|
      ≤ ∑' n : ℕ, ‖ω n / lam ^ (n + 1)‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hω_sum.norm
    _ = ∑' n : ℕ, bernoulliConvWeight lam n := tsum_congr fun n ↦ by
        rw [Real.norm_eq_abs, abs_div, hω_abs n, abs_of_pos (pow_pos hpos (n + 1)), one_div,
          bernoulliConvWeight_apply]
    _ = 1 / (lam - 1) := tsum_bernoulliConvWeight h

/-- Topological support enclosure: for `1 < lam`, the support of `bernoulliConvMeasure lam` is
contained in `[-(1 / (lam - 1)), 1 / (lam - 1)]`. -/
theorem support_bernoulliConvMeasure_subset {lam : ℝ} (h : 1 < lam) :
    (bernoulliConvMeasure lam).support ⊆ Set.Icc (-(1 / (lam - 1))) (1 / (lam - 1)) :=
  Measure.support_subset_of_isClosed isClosed_Icc (ae_mem_Icc_bernoulliConvMeasure h)

/-- The identity map belongs to `Lᵖ(bernoulliConvMeasure lam)` for all `lam : ℝ` and
`p : ℝ≥0∞`. -/
theorem memLp_id_bernoulliConvMeasure (lam : ℝ) (p : ℝ≥0∞) :
    MemLp id p (bernoulliConvMeasure lam) := by
  rcases lt_or_ge 1 lam with h | h
  · refine MemLp.of_bound aemeasurable_id.aestronglyMeasurable (1 / (lam - 1)) ?_
    filter_upwards [ae_mem_Icc_bernoulliConvMeasure h] with x hx
    rw [id_eq, Real.norm_eq_abs]; exact abs_le.mpr hx
  · simp [bernoulliConvMeasure_of_le_one h]

/-- Every natural power `x ↦ x ^ n` is integrable against `bernoulliConvMeasure lam`. -/
theorem integrable_pow_bernoulliConvMeasure (lam : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) (bernoulliConvMeasure lam) := by
  rcases lt_or_ge 1 lam with h | h
  · refine Integrable.of_bound (by fun_prop) ((1 / (lam - 1)) ^ n) ?_
    filter_upwards [ae_mem_Icc_bernoulliConvMeasure h] with x hx
    rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) n
  · rw [bernoulliConvMeasure_of_le_one h]; exact integrable_zero_measure

/-- Every exponential moment `x ↦ exp (t * x)` is integrable under `bernoulliConvMeasure lam`, so
`integrableExpSet id (bernoulliConvMeasure lam) = Set.univ` when `1 < lam`. -/
@[simp]
theorem integrableExpSet_id_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) :
    integrableExpSet id (bernoulliConvMeasure lam) = Set.univ := by
  ext t; simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
  exact integrable_exp_mul_of_mem_Icc measurable_id.aemeasurable
    (ae_mem_Icc_bernoulliConvMeasure h)

/-- The moment-generating function `mgf id (bernoulliConvMeasure lam)` is real-analytic on all of
`ℝ` when `1 < lam`. -/
theorem analyticOnNhd_mgf_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) :
    AnalyticOnNhd ℝ (mgf id (bernoulliConvMeasure lam)) Set.univ := by
  have hint : interior (integrableExpSet id (bernoulliConvMeasure lam)) = Set.univ := by
    rw [integrableExpSet_id_bernoulliConvMeasure h, interior_univ]
  exact hint ▸ analyticOnNhd_mgf

/-- The moment-generating function `mgf id (bernoulliConvMeasure lam)` is smooth (`C^∞`) on `ℝ`
when `1 < lam`. -/
theorem contDiff_mgf_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) :
    ContDiff ℝ ⊤ (mgf id (bernoulliConvMeasure lam)) :=
  contDiffOn_univ.mp
    ((analyticOnNhd_mgf_bernoulliConvMeasure h).analyticOn.contDiffOn uniqueDiffOn_univ)

/-- Every odd moment of `bernoulliConvMeasure lam` vanishes by reflection symmetry. -/
theorem integral_pow_odd_bernoulliConvMeasure (lam : ℝ) (n : ℕ) :
    ∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure lam = 0 := by
  have hsymm : ∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure lam =
      -(∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure lam) := by
    calc ∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure lam
        = ∫ x, x ^ (2 * n + 1) ∂(bernoulliConvMeasure lam).map Neg.neg := by
            rw [bernoulliConvMeasure_map_neg]
      _ = ∫ x, (-x) ^ (2 * n + 1) ∂bernoulliConvMeasure lam :=
            integral_map measurable_neg.aemeasurable (by fun_prop)
      _ = ∫ x, -(x ^ (2 * n + 1)) ∂bernoulliConvMeasure lam :=
            integral_congr_ae (.of_forall fun x ↦ (odd_two_mul_add_one n).neg_pow x)
      _ = -(∫ x, x ^ (2 * n + 1) ∂bernoulliConvMeasure lam) := integral_neg _
  linarith

/-- The mean of `bernoulliConvMeasure lam` is zero. -/
@[simp]
theorem integral_id_bernoulliConvMeasure (lam : ℝ) : ∫ x, x ∂bernoulliConvMeasure lam = 0 := by
  simpa using integral_pow_odd_bernoulliConvMeasure lam 0

/-- Exact second moment `∫ x, x ^ 2 ∂bernoulliConvMeasure lam = 1 / (lam ^ 2 - 1)` for `1 < lam`.
-/
theorem integral_sq_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) :
    ∫ x, x ^ 2 ∂bernoulliConvMeasure lam = 1 / (lam ^ 2 - 1) := by
  have hlaw : HasLaw (rademacherWalk (bernoulliConvWeight lam) fun n ω ↦ ω n)
      (bernoulliConvMeasure lam) (rademacherSeqMeasure ℕ) := by
    rw [bernoulliConvMeasure_of_one_lt h, bernoulliConvSeries_def]
    exact hasLaw_rademacherWalk isIIDRademacherSeq_rademacherSeq (bernoulliConvWeight lam)
  rw [← hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)]
  exact (integral_rademacherWalk_sq isIIDRademacherSeq_rademacherSeq
    (summable_sq_bernoulliConvWeight h)).trans (tsum_sq_bernoulliConvWeight h)

/-- Unconditional infinite-product convergence of `∏' n, cosh (t / lam ^ (n + 1))` to the
moment-generating function `mgf id (bernoulliConvMeasure lam) t` for `1 < lam`. -/
theorem hasProd_mgf_id_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) (t : ℝ) :
    HasProd (fun n : ℕ ↦ Real.cosh (t / lam ^ (n + 1)))
      (mgf id (bernoulliConvMeasure lam) t) := by
  have hmul : Multipliable fun n : ℕ ↦ Real.cosh (t / lam ^ (n + 1)) := by
    simpa only [bernoulliConvWeight_apply, ← div_eq_mul_inv] using
      multipliable_cosh_of_summable_sq (summable_sq_bernoulliConvWeight h) t
  refine hmul.hasProd_iff_tendsto_nat.mpr ?_
  let μ₀ := rademacherSeqMeasure ℕ
  let w := bernoulliConvWeight lam
  let S : ℕ → RademacherSeq ℕ → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, w n * ω n
  have hmgf_eq : mgf id (bernoulliConvMeasure lam) t =
      ∫ ω, Real.exp (t * bernoulliConvSeries lam ω) ∂μ₀ := by
    rw [mgf, bernoulliConvMeasure_of_one_lt h,
      integral_map (measurable_bernoulliConvSeries lam).aemeasurable (by fun_prop)]; rfl
  have hprod_eq : ∀ N : ℕ, (∏ n ∈ Finset.range N, Real.cosh (t / lam ^ (n + 1))) =
      ∫ ω, Real.exp (t * S N ω) ∂μ₀ := fun N ↦ by
    have hind : iIndepFun (fun (n : ℕ) (ω : RademacherSeq ℕ) ↦ w n * ω n) μ₀ :=
      (iIndepFun_rademacherSeq ℕ).comp (fun n x ↦ w n * x) fun n ↦ measurable_const_mul (w n)
    have hsum_fn : S N = ∑ n ∈ Finset.range N, fun ω : RademacherSeq ℕ ↦ w n * ω n := by
      ext ω; simp [S]
    have hmgfN := hind.mgf_sum (fun n ↦ (measurable_const_mul (w n)).comp (measurable_pi_apply n))
      (Finset.range N) (t := t)
    rw [← hsum_fn, mgf] at hmgfN; dsimp only at hmgfN; rw [hmgfN]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hn_mgf : mgf (fun ω : RademacherSeq ℕ ↦ w n * ω n) μ₀ t =
        mgf id TauCeti.Probability.rademacherMeasure (t * w n) := by
      rw [mgf, mgf, ← measure_map_eval_rademacherSeq ℕ n,
        integral_map (measurable_pi_apply n).aemeasurable (by fun_prop)]
      exact integral_congr_ae (.of_forall fun ω ↦ by simp [mul_assoc])
    rw [hn_mgf, TauCeti.Probability.mgf_id_rademacherMeasure]
    dsimp only [w]; rw [bernoulliConvWeight_apply, ← div_eq_mul_inv]
  simp_rw [hmgf_eq, hprod_eq]
  have hpos : 0 < lam := zero_lt_one.trans h
  let R : ℝ := 1 / (lam - 1)
  have hae_lim : ∀ᵐ ω ∂μ₀, Tendsto (fun N ↦ S N ω) atTop (𝓝 (bernoulliConvSeries lam ω)) := by
    rw [bernoulliConvSeries_def]
    exact ae_tendsto_rademacherSeries Finset.range_mono iUnion_range_eq_univ
      (summable_sq_bernoulliConvWeight h)
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (|t| * R))
    (fun N ↦ by
      have hSN : Measurable (S N) := Finset.measurable_sum _ fun n _ ↦
        (measurable_const_mul (w n)).comp (measurable_pi_apply n)
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        hSN |>.aestronglyMeasurable)
    (integrable_const _) (fun N ↦ ?_) ?_
  · filter_upwards [isIIDRademacherSeq_rademacherSeq.ae_forall_abs_eq_one] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hSN_le : |S N ω| ≤ R := by
      calc |S N ω|
          ≤ ∑ n ∈ Finset.range N, |w n * ω n| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Finset.range N, w n := Finset.sum_congr rfl fun n _ ↦ by
            rw [abs_mul, hω n, mul_one]; dsimp only [w]
            rw [bernoulliConvWeight_apply, abs_of_pos (inv_pos.mpr (pow_pos hpos (n + 1)))]
        _ ≤ ∑' n : ℕ, w n :=
            (summable_bernoulliConvWeight h).sum_le_tsum _ fun n _ ↦
              inv_nonneg.mpr (pow_nonneg hpos.le _)
        _ = R := tsum_bernoulliConvWeight h
    exact (le_abs_self (t * S N ω)).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hSN_le (abs_nonneg t))
  · filter_upwards [hae_lim] with ω hω
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto _).comp hω

/-- Infinite-product formula `mgf id (bernoulliConvMeasure lam) t = ∏' n, cosh (t / lam ^ (n + 1))`
for `1 < lam`. -/
theorem mgf_id_bernoulliConvMeasure {lam : ℝ} (h : 1 < lam) (t : ℝ) :
    mgf id (bernoulliConvMeasure lam) t = ∏' n : ℕ, Real.cosh (t / lam ^ (n + 1)) :=
  (hasProd_mgf_id_bernoulliConvMeasure h t).tprod_eq.symm

end BernoulliConvMeasure

/-! ### Scale-Dilation Identities and `k`-Adic Block Self-Similarity -/

section SelfSimilarity

/-- Scale-dilation equation for the characteristic function of `bernoulliConvMeasure lam`:
`φ_λ(λ^k t) = φ_λ(t) * ∏ j ∈ Finset.range k, cos (λ^j t)` for all `1 < lam` and `k : ℕ`. -/
theorem charFun_bernoulliConvMeasure_mul_pow {lam : ℝ} (h : 1 < lam) (k : ℕ) (t : ℝ) :
    charFun (bernoulliConvMeasure lam) (lam ^ k * t) =
      charFun (bernoulliConvMeasure lam) t *
        ∏ j ∈ Finset.range k, (Real.cos (lam ^ j * t) : ℂ) := by
  have hne : lam ≠ 0 := (zero_lt_one.trans h).ne'
  have hstep : ∀ s : ℝ, charFun (bernoulliConvMeasure lam) (lam * s) =
      charFun (bernoulliConvMeasure lam) s * (Real.cos s : ℂ) := fun s ↦ by
    rw [charFun_bernoulliConvMeasure h (lam * s), charFun_bernoulliConvMeasure h s]
    have hshift : (fun n : ℕ ↦ (Real.cos ((lam * s) / lam ^ ((n + 1) + 1)) : ℂ)) =
        fun n : ℕ ↦ (Real.cos (s / lam ^ (n + 1)) : ℂ) := by
      ext n; congr 2; rw [pow_succ' lam (n + 1), mul_div_mul_left s _ hne]
    have hmul : Multipliable fun n : ℕ ↦ (Real.cos ((lam * s) / lam ^ ((n + 1) + 1)) : ℂ) := by
      rw [hshift]
      simpa only [bernoulliConvWeight_apply, ← div_eq_mul_inv] using
        multipliable_cos_of_summable_sq (summable_sq_bernoulliConvWeight h) s
    rw [tprod_eq_zero_mul' hmul, hshift, pow_one, mul_div_cancel_left₀ s hne, mul_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, hstep (lam ^ k * t), ih, Finset.prod_range_succ, mul_assoc]

/-- Scale-dilation equation for the moment-generating function of `bernoulliConvMeasure lam`:
`ψ_λ(λ^k t) = ψ_λ(t) * ∏ j ∈ Finset.range k, cosh (λ^j t)` for all `1 < lam` and `k : ℕ`. -/
theorem mgf_id_bernoulliConvMeasure_mul_pow {lam : ℝ} (h : 1 < lam) (k : ℕ) (t : ℝ) :
    mgf id (bernoulliConvMeasure lam) (lam ^ k * t) =
      mgf id (bernoulliConvMeasure lam) t *
        ∏ j ∈ Finset.range k, Real.cosh (lam ^ j * t) := by
  have hne : lam ≠ 0 := (zero_lt_one.trans h).ne'
  have hstep : ∀ s : ℝ, mgf id (bernoulliConvMeasure lam) (lam * s) =
      mgf id (bernoulliConvMeasure lam) s * Real.cosh s := fun s ↦ by
    rw [mgf_id_bernoulliConvMeasure h (lam * s), mgf_id_bernoulliConvMeasure h s]
    have hshift : (fun n : ℕ ↦ Real.cosh ((lam * s) / lam ^ ((n + 1) + 1))) =
        fun n : ℕ ↦ Real.cosh (s / lam ^ (n + 1)) := by
      ext n; congr 1; rw [pow_succ' lam (n + 1), mul_div_mul_left s _ hne]
    have hmul : Multipliable fun n : ℕ ↦ Real.cosh ((lam * s) / lam ^ ((n + 1) + 1)) := by
      rw [hshift]
      simpa only [bernoulliConvWeight_apply, ← div_eq_mul_inv] using
        multipliable_cosh_of_summable_sq (summable_sq_bernoulliConvWeight h) s
    rw [tprod_eq_zero_mul' hmul, hshift, pow_one, mul_div_cancel_left₀ s hne, mul_comm]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, hstep (lam ^ k * t), ih, Finset.prod_range_succ, mul_assoc]

/-- One-step distributional self-similarity: if `1 < lam`, `X` has law `rademacherMeasure`, `Y`
has law `bernoulliConvMeasure lam`, and `X ⟂ᵢ[P] Y`, then `(X + Y) / lam` has law
`bernoulliConvMeasure lam`. -/
theorem hasLaw_one_step_bernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} (h : 1 < lam) {X Y : Ω → ℝ}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P)
    (hY : HasLaw Y (bernoulliConvMeasure lam) P) (hXY : X ⟂ᵢ[P] Y) :
    HasLaw (fun ω ↦ (X ω + Y ω) / lam) (bernoulliConvMeasure lam) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have : IsProbabilityMeasure (bernoulliConvMeasure lam) :=
    isProbabilityMeasure_bernoulliConvMeasure h
  have hne : lam ≠ 0 := (zero_lt_one.trans h).ne'
  have hmZ : AEMeasurable (fun ω ↦ (X ω + Y ω) / lam) P :=
    (hX.aemeasurable.add hY.aemeasurable).div_const lam
  refine ⟨hmZ, ?_⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ (X ω + Y ω) / lam) :=
    (Measure.isProbabilityMeasure_map_iff hmZ).mpr inferInstance
  apply Measure.ext_of_charFun; ext t
  have hsplit : (fun ω ↦ (X ω + Y ω) / lam) = fun ω ↦ X ω / lam + Y ω / lam :=
    funext fun ω ↦ add_div (X ω) (Y ω) lam
  have hind : (fun ω ↦ X ω / lam) ⟂ᵢ[P] (fun ω ↦ Y ω / lam) :=
    hXY.comp (measurable_div_const lam) (measurable_div_const lam)
  have hcf := congr_fun
    (hind.charFun_map_fun_add_eq_mul (hX.aemeasurable.div_const lam)
      (hY.aemeasurable.div_const lam)) t
  have hcfX : charFun (P.map fun ω ↦ X ω / lam) t = (Real.cos (t / lam) : ℂ) := by
    rw [charFun_apply_real, integral_map (hX.aemeasurable.div_const lam) (by fun_prop),
      ← TauCeti.Probability.charFun_rademacherMeasure (t / lam), ← hX.map_eq, charFun_apply_real,
      integral_map hX.aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; congr 1; simp only [div_eq_mul_inv]; push_cast; ring)
  have hcfY : charFun (P.map fun ω ↦ Y ω / lam) t =
      charFun (bernoulliConvMeasure lam) (t / lam) := by
    rw [charFun_apply_real, integral_map (hY.aemeasurable.div_const lam) (by fun_prop),
      ← hY.map_eq, charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; congr 1; simp only [div_eq_mul_inv]; push_cast; ring)
  have hscale := charFun_bernoulliConvMeasure_mul_pow h 1 (t / lam)
  simp only [pow_one, Finset.prod_range_one, pow_zero, one_mul, mul_div_cancel₀ t hne] at hscale
  rw [hsplit, hcf, Pi.mul_apply, hcfX, hcfY, hscale, mul_comm]

private def blockIndexEquiv {k : ℕ} (hk : 1 ≤ k) : Fin k × ℕ ≃ ℕ where
  toFun p := k * p.2 + (k - 1 - p.1.1)
  invFun n := (⟨k - 1 - n % k, by omega⟩, n / k)
  left_inv := fun ⟨⟨r, hr⟩, q⟩ ↦ by
    have hrem : (k * q + (k - 1 - r)) % k = k - 1 - r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (k * q + (k - 1 - r)) / k = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    ext <;> simp only [hrem, hdiv]; omega
  right_inv n := by
    dsimp only
    have hmod : n % k < k := Nat.mod_lt n (by omega)
    rw [show k - 1 - (k - 1 - n % k) = n % k by omega, Nat.div_add_mod]

private lemma blockIndexEquiv_div_pow {lam : ℝ} (hne : lam ≠ 0) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) (r : Fin k) (q : ℕ) :
    t / lam ^ (blockIndexEquiv hk (r, q) + 1) = (lam ^ r.1 * t) / (lam ^ k) ^ (q + 1) := by
  have hr : r.1 < k := r.isLt
  have hexp : r.1 + (blockIndexEquiv hk (r, q) + 1) = k * (q + 1) := by
    simp only [blockIndexEquiv, Equiv.coe_fn_mk, Nat.mul_succ]; omega
  rw [← pow_mul, ← hexp, pow_add lam r.1 (blockIndexEquiv hk (r, q) + 1),
    ← mul_div_mul_left t _ (pow_ne_zero r.1 hne)]

/-- `k`-adic block product factorization of `charFun (bernoulliConvMeasure lam)`: for `1 < lam`
and `1 ≤ k`, `φ_λ(t) = ∏ j ∈ Finset.range k, φ_{λ^k}(λ^j t)`. -/
theorem charFun_bernoulliConvMeasure_eq_prod_pow {lam : ℝ} (h : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) :
    charFun (bernoulliConvMeasure lam) t =
      ∏ j ∈ Finset.range k, charFun (bernoulliConvMeasure (lam ^ k)) (lam ^ j * t) := by
  have hne : lam ≠ 0 := (zero_lt_one.trans h).ne'
  have hk_pow : 1 < lam ^ k := one_lt_pow₀ h (by omega)
  let f : ℕ → ℂ := fun n ↦ (Real.cos (t / lam ^ (n + 1)) : ℂ)
  have hf_mul : Multipliable f := by
    simpa only [f, bernoulliConvWeight_apply, ← div_eq_mul_inv] using
      multipliable_cos_of_summable_sq (summable_sq_bernoulliConvWeight h) t
  have he_mul : Multipliable fun c ↦ f (blockIndexEquiv hk c) :=
    (blockIndexEquiv hk).multipliable_iff.mpr hf_mul
  have hrow_mul : ∀ r : Fin k, Multipliable fun q : ℕ ↦ f (blockIndexEquiv hk (r, q)) := fun r ↦ by
    have hrow_eq : (fun q : ℕ ↦ f (blockIndexEquiv hk (r, q))) =
        fun q : ℕ ↦ (Real.cos ((lam ^ r.1 * t) * bernoulliConvWeight (lam ^ k) q) : ℂ) := by
      ext q; simp only [f, blockIndexEquiv_div_pow hne hk t r q, bernoulliConvWeight_apply,
        ← div_eq_mul_inv]
    rw [hrow_eq]
    exact multipliable_cos_of_summable_sq (summable_sq_bernoulliConvWeight hk_pow) (lam ^ r.1 * t)
  rw [charFun_bernoulliConvMeasure h t, ← (blockIndexEquiv hk).tprod_eq f,
    he_mul.tprod_prod' hrow_mul, tprod_fintype, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [charFun_bernoulliConvMeasure hk_pow (lam ^ r.1 * t)]
  exact tprod_congr fun q ↦ by simp only [f, blockIndexEquiv_div_pow hne hk t r q]

/-- `k`-adic block product factorization of `mgf id (bernoulliConvMeasure lam)`: for `1 < lam`
and `1 ≤ k`, `ψ_λ(t) = ∏ j ∈ Finset.range k, ψ_{λ^k}(λ^j t)`. -/
theorem mgf_id_bernoulliConvMeasure_eq_prod_pow {lam : ℝ} (h : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (t : ℝ) :
    mgf id (bernoulliConvMeasure lam) t =
      ∏ j ∈ Finset.range k, mgf id (bernoulliConvMeasure (lam ^ k)) (lam ^ j * t) := by
  have hne : lam ≠ 0 := (zero_lt_one.trans h).ne'
  have hk_pow : 1 < lam ^ k := one_lt_pow₀ h (by omega)
  let f : ℕ → ℝ := fun n ↦ Real.cosh (t / lam ^ (n + 1))
  have hf_mul : Multipliable f := by
    simpa only [f, bernoulliConvWeight_apply, ← div_eq_mul_inv] using
      multipliable_cosh_of_summable_sq (summable_sq_bernoulliConvWeight h) t
  have he_mul : Multipliable fun c ↦ f (blockIndexEquiv hk c) :=
    (blockIndexEquiv hk).multipliable_iff.mpr hf_mul
  have hrow_mul : ∀ r : Fin k, Multipliable fun q : ℕ ↦ f (blockIndexEquiv hk (r, q)) := fun r ↦ by
    have hrow_eq : (fun q : ℕ ↦ f (blockIndexEquiv hk (r, q))) =
        fun q : ℕ ↦ Real.cosh ((lam ^ r.1 * t) * bernoulliConvWeight (lam ^ k) q) := by
      ext q; simp only [f, blockIndexEquiv_div_pow hne hk t r q, bernoulliConvWeight_apply,
        ← div_eq_mul_inv]
    rw [hrow_eq]
    exact multipliable_cosh_of_summable_sq (summable_sq_bernoulliConvWeight hk_pow) (lam ^ r.1 * t)
  rw [mgf_id_bernoulliConvMeasure h t, ← (blockIndexEquiv hk).tprod_eq f,
    he_mul.tprod_prod' hrow_mul, tprod_fintype, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [mgf_id_bernoulliConvMeasure hk_pow (lam ^ r.1 * t)]
  exact tprod_congr fun q ↦ by simp only [f, blockIndexEquiv_div_pow hne hk t r q]

/-- `k`-adic distributional block decomposition: if `1 < lam`, `1 ≤ k`, and `S : Fin k → Ω → ℝ`
are mutually independent random variables each having law `bernoulliConvMeasure (lam ^ k)`, then
`ω ↦ ∑ j : Fin k, lam ^ j.1 * S j ω` has law `bernoulliConvMeasure lam`. -/
theorem hasLaw_sum_pow_mul_bernoulliConvMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ} (h : 1 < lam) {k : ℕ} (hk : 1 ≤ k) {S : Fin k → Ω → ℝ}
    (hS_indep : iIndepFun S P)
    (hS_law : ∀ j : Fin k, HasLaw (S j) (bernoulliConvMeasure (lam ^ k)) P) :
    HasLaw (fun ω ↦ ∑ j : Fin k, lam ^ j.1 * S j ω) (bernoulliConvMeasure lam) P := by
  have hk_pow : 1 < lam ^ k := one_lt_pow₀ h (by omega)
  have : IsProbabilityMeasure (bernoulliConvMeasure (lam ^ k)) :=
    isProbabilityMeasure_bernoulliConvMeasure hk_pow
  have : IsProbabilityMeasure P := (hS_law ⟨0, by omega⟩).isProbabilityMeasure
  have : IsProbabilityMeasure (bernoulliConvMeasure lam) :=
    isProbabilityMeasure_bernoulliConvMeasure h
  have hm_term : ∀ j : Fin k, AEMeasurable (fun ω ↦ lam ^ j.1 * S j ω) P :=
    fun j ↦ (hS_law j).aemeasurable.const_mul (lam ^ j.1)
  have hm_sum : AEMeasurable (fun ω ↦ ∑ j : Fin k, lam ^ j.1 * S j ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hm_term j
  refine ⟨hm_sum, ?_⟩
  have : IsProbabilityMeasure (P.map fun ω ↦ ∑ j : Fin k, lam ^ j.1 * S j ω) :=
    (Measure.isProbabilityMeasure_map_iff hm_sum).mpr inferInstance
  apply Measure.ext_of_charFun; ext t
  have hindY : iIndepFun (fun (j : Fin k) ω ↦ lam ^ j.1 * S j ω) P :=
    hS_indep.comp (fun j x ↦ lam ^ j.1 * x) fun j ↦ measurable_const_mul (lam ^ j.1)
  have hcf := congr_fun (hindY.charFun_map_fun_sum_eq_prod hm_term) t
  rw [Finset.prod_apply] at hcf
  rw [hcf, charFun_bernoulliConvMeasure_eq_prod_pow h hk t, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [charFun_apply_real, integral_map (hm_term j) (by fun_prop), ← (hS_law j).map_eq,
    charFun_apply_real, integral_map (hS_law j).aemeasurable (by fun_prop)]
  exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; congr 1; push_cast; ring)

end SelfSimilarity

/-! ### Jessen–Wintner Atomlessness Theorem -/

section JessenWintner

private lemma bernoulliConvMeasure_real_singleton_eq_half_add {lam : ℝ} (h : 1 < lam) (x : ℝ) :
    (bernoulliConvMeasure lam).real {x} =
      (1 / 2 : ℝ) * (bernoulliConvMeasure lam).real {lam * x + 1} +
        (1 / 2 : ℝ) * (bernoulliConvMeasure lam).real {lam * x - 1} := by
  let μ := bernoulliConvMeasure lam
  have : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliConvMeasure h
  have hne : lam ≠ 0 := (zero_lt_one.trans h).ne'
  let Q := TauCeti.Probability.rademacherMeasure.prod μ
  have hX : HasLaw (Prod.fst : ℝ × ℝ → ℝ) TauCeti.Probability.rademacherMeasure Q :=
    measurePreserving_fst.hasLaw
  have hY : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μ Q := measurePreserving_snd.hasLaw
  have hXY : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[Q] Prod.snd :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hZ := hasLaw_one_step_bernoulliConvMeasure h hX hY hXY
  have hmZ : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) := by fun_prop
  have hmeas_pre : MeasurableSet ((fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) ⁻¹' {x}) :=
    (measurableSet_singleton x).preimage hmZ
  have hQ_eq : μ {x} = Q ((fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) ⁻¹' {x}) := by
    dsimp only [μ]; rw [← hZ.map_eq, Measure.map_apply hmZ (measurableSet_singleton x)]
  have hpre_neg : Prod.mk (-1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) ⁻¹' {x}) =
      {lam * x + 1} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, div_eq_iff hne]
    constructor <;> intro hy <;> linarith
  have hpre_pos : Prod.mk (1 : ℝ) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) ⁻¹' {x}) =
      {lam * x - 1} := by
    ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, div_eq_iff hne]
    constructor <;> intro hy <;> linarith
  have hm_slice : Measurable fun u : ℝ ↦
      μ (Prod.mk u ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) ⁻¹' {x})) :=
    measurable_measure_prodMk_left hmeas_pre
  have hprod : Q ((fun p : ℝ × ℝ ↦ (p.1 + p.2) / lam) ⁻¹' {x}) =
      (1 / 2 : ℝ≥0∞) * μ {lam * x + 1} + (1 / 2 : ℝ≥0∞) * μ {lam * x - 1} := by
    rw [Measure.prod_apply hmeas_pre, TauCeti.Probability.rademacherMeasure_eq,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm_slice, lintegral_dirac' _ hm_slice, hpre_neg, hpre_pos]
    simp
  change (μ {x}).toReal = _
  rw [hQ_eq, hprod,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _))
      (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  dsimp only [μ]; norm_num [Measure.real]

private lemma bernoulliConvMeasure_real_singleton_neg (lam x : ℝ) :
    (bernoulliConvMeasure lam).real {-x} = (bernoulliConvMeasure lam).real {x} := by
  have hpre : Neg.neg ⁻¹' ({-x} : Set ℝ) = {x} := by ext y; simp
  simp only [Measure.real]
  nth_rw 1 [← bernoulliConvMeasure_map_neg lam]
  rw [Measure.map_apply measurable_neg (measurableSet_singleton (-x)), hpre]

/-- **Jessen–Wintner atomlessness theorem**: for every `lam : ℝ` and `x : ℝ`,
`bernoulliConvMeasure lam {x} = 0`. -/
theorem bernoulliConvMeasure_singleton (lam x : ℝ) : bernoulliConvMeasure lam {x} = 0 := by
  rcases le_or_gt lam 1 with hle | h
  · simp [bernoulliConvMeasure_of_le_one hle]
  let μ := bernoulliConvMeasure lam
  have : IsProbabilityMeasure μ := isProbabilityMeasure_bernoulliConvMeasure h
  by_contra hx0
  have hc_pos : 0 < μ.real {x} := ENNReal.toReal_pos hx0 (measure_ne_top μ {x})
  let c : ℝ := μ.real {x}
  let F : Set ℝ := {y : ℝ | c ≤ μ.real {y}}
  have hF_fin : F.Finite := by
    by_contra hF_inf
    rw [Set.not_finite] at hF_inf
    let m : ℕ := ⌊1 / c⌋₊ + 1
    obtain ⟨A, hAF, hcard⟩ := hF_inf.exists_subset_card_eq m
    have hsum_ge : (m : ℝ) * c ≤ ∑ y ∈ A, μ.real {y} := by
      calc (m : ℝ) * c = ∑ _ ∈ A, c := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ y ∈ A, μ.real {y} := Finset.sum_le_sum fun y hy ↦ hAF hy
    have hsum_le : ∑ y ∈ A, μ.real {y} ≤ 1 := by
      have hdisj : Set.PairwiseDisjoint (A : Set ℝ) (fun y : ℝ ↦ ({y} : Set ℝ)) :=
        fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv
      rw [← measureReal_biUnion_finset hdisj fun y _ ↦ measurableSet_singleton y]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hm_gt : 1 < (m : ℝ) * c :=
      (div_lt_iff₀ hc_pos).mp (by dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (1 / c))
    linarith
  have hxF : x ∈ hF_fin.toFinset := hF_fin.mem_toFinset.mpr (by simp [F, c])
  have hF_ne : hF_fin.toFinset.Nonempty := ⟨x, hxF⟩
  let M : ℝ := hF_fin.toFinset.sup' hF_ne fun y ↦ μ.real {y}
  have hcM : c ≤ M := Finset.le_sup' (fun y ↦ μ.real {y}) hxF
  have hle_M : ∀ y : ℝ, μ.real {y} ≤ M := fun y ↦ by
    by_cases hy : c ≤ μ.real {y}
    · exact Finset.le_sup' (fun z ↦ μ.real {z}) (hF_fin.mem_toFinset.mpr hy)
    · linarith
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := Finset.exists_mem_eq_sup' hF_ne (fun y ↦ μ.real {y})
  let Amax : Finset ℝ := hF_fin.toFinset.filter fun y ↦ μ.real {y} = M
  have hA_ne : Amax.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀_mem, hy₀_eq.symm⟩⟩
  let xmax : ℝ := Amax.max' hA_ne
  have hxmax_val : μ.real {xmax} = M := (Finset.mem_filter.mp (Finset.max'_mem Amax hA_ne)).2
  have hneg_mem : -xmax ∈ Amax := by
    have hneg_val : μ.real {-xmax} = M := by
      rw [bernoulliConvMeasure_real_singleton_neg, hxmax_val]
    have hneg_F : -xmax ∈ F := by change c ≤ μ.real {-xmax}; linarith
    exact Finset.mem_filter.mpr ⟨hF_fin.mem_toFinset.mpr hneg_F, hneg_val⟩
  have hxmax_nonneg : 0 ≤ xmax := by linarith [Finset.le_max' Amax (-xmax) hneg_mem]
  have hgt : xmax < lam * xmax + 1 := by nlinarith
  have hlt_M : μ.real {lam * xmax + 1} < M := by
    refine lt_of_le_of_ne (hle_M _) fun heq ↦ ?_
    have hplus_F : lam * xmax + 1 ∈ F := by change c ≤ μ.real {lam * xmax + 1}; linarith
    exact not_le_of_gt hgt
      (Finset.le_max' Amax _ (Finset.mem_filter.mpr ⟨hF_fin.mem_toFinset.mpr hplus_F, heq⟩))
  linarith [bernoulliConvMeasure_real_singleton_eq_half_add h xmax, hle_M (lam * xmax - 1)]

/-- Every infinite symmetric Bernoulli convolution `bernoulliConvMeasure lam` is atomless
(`NullSingletonClass`, aliased as `NoAtoms`). -/
instance instNullSingletonClassBernoulliConvMeasure (lam : ℝ) :
    NullSingletonClass (bernoulliConvMeasure lam) :=
  ⟨bernoulliConvMeasure_singleton lam⟩

end JessenWintner

/-! ### Non-Vacuity Witnesses and Parameter-Boundary Benchmarks -/

section Benchmarks

/-- Parameter-boundary sharpness: for `lam ≤ 1`, `bernoulliConvMeasure lam` is the zero measure
and hence is not a probability measure. -/
theorem not_isProbabilityMeasure_bernoulliConvMeasure_of_le_one {lam : ℝ} (h : lam ≤ 1) :
    ¬ IsProbabilityMeasure (bernoulliConvMeasure lam) := by
  rw [bernoulliConvMeasure_of_le_one h]
  intro hprob; have h1 := hprob.measure_univ; simp at h1

/-- Concrete boundary check: `bernoulliConvMeasure 1` is not a probability measure. -/
theorem not_isProbabilityMeasure_bernoulliConvMeasure_one :
    ¬ IsProbabilityMeasure (bernoulliConvMeasure 1) :=
  not_isProbabilityMeasure_bernoulliConvMeasure_of_le_one le_rfl

/-- Concrete second-moment check at the dyadic parameter `lam = 2`:
`∫ x, x ^ 2 ∂bernoulliConvMeasure 2 = 1 / 3`. -/
theorem integral_sq_bernoulliConvMeasure_two :
    ∫ x, x ^ 2 ∂bernoulliConvMeasure 2 = 1 / 3 := by
  rw [integral_sq_bernoulliConvMeasure one_lt_two]; norm_num

/-- Joint intended-domain non-vacuity witness: there exists a probability space carrying an
`IsIIDRademacherSeq` whose dyadic geometric series has law `bernoulliConvMeasure 2`, mean `0`,
second moment `1 / 3`, and zero point mass at `0`. -/
theorem exists_iidRademacherSeq_bernoulliConvMeasure_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsIIDRademacherSeq X P ∧
        HasLaw (fun ω ↦ ∑' n : ℕ, X n ω / (2 : ℝ) ^ (n + 1)) (bernoulliConvMeasure 2) P ∧
        (∫ x, x ^ 2 ∂bernoulliConvMeasure 2 = 1 / 3) ∧
        bernoulliConvMeasure 2 {0} = 0 :=
  ⟨RademacherSeq ℕ, inferInstance, rademacherSeqMeasure ℕ, fun n ω ↦ ω n,
    inferInstance, isIIDRademacherSeq_rademacherSeq,
    hasLaw_tsum_div_pow_bernoulliConvMeasure isIIDRademacherSeq_rademacherSeq one_lt_two,
    integral_sq_bernoulliConvMeasure_two, bernoulliConvMeasure_singleton 2 0⟩

end Benchmarks

end ProbabilityTheory
