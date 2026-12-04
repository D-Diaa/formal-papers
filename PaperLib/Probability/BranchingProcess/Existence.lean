module

public import PaperLib.Probability.BranchingProcess.ContinuousTime
public import PaperLib.Probability.BranchingProcess.FractionalIntensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Existence of Critical Continuous-Time Markov Branching Semigroups

This module constructs homogeneous continuous-time Markov branching semigroups from arbitrary
critical transformation intensity sequences (`\label{sec:bp-ct-existence}`):

1. **Duhamel contraction in $\ell^1(\mathbb{N})$ and semigroup existence**:
   For any intensity sequence `a : ℕ → ℝ` satisfying $0 < a_0 < -a_1 = \sum_{j \ne 1} a_j < \infty$
   and $\sum_{j=0}^\infty j a_j = 0$, the jump law $\mu_a(\{j\}) = a_j / (-a_1)$ ($j \ne 1$) is a
   critical offspring measure ($m(\mu_a) = 1$). On the closed probability simplex of continuous
   curves $p \in C([0, T], \ell^1(\mathbb{N}))$, the Duhamel integral operator
   $$(\mathcal{T}_T p)(t) = \mathrm{e}^{-\alpha t}\delta_1
     + \int_0^t \alpha \mathrm{e}^{-\alpha(t - u)}\,\mathcal{C}(\mu_a, p(u))\,\mathrm{d}u
     \qquad (\alpha \coloneqq -a_1)$$
   is $(1 - \mathrm{e}^{-\alpha T})$-contracting by Young's $\ell^1$ convolution inequality.
   Patching unique fixed points across horizons yields $P(t, i) = P(t, 1)^{\ast i}$ satisfying
   `ProbabilityTheory.IsMarkovBranchingSemigroup`
   (`ProbabilityTheory.exists_isMarkovBranchingSemigroup_of_critical`).
2. **Concrete heavy-tailed critical semigroup witnesses**:
   `ProbabilityTheory.exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity` and
   `ProbabilityTheory.exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity` instantiate
   existence on the heavy-tailed critical intensity sequences from
   `PaperLib.Probability.BranchingProcess.FractionalIntensity`.

## Main declarations

- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_of_critical`: existence of a continuous-time
  Markov branching semigroup `P : ℝ → ℕ → Measure ℕ` for any critical intensity sequence `a`.
- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity`: existence
  witness for $f_{\nu, a_0}(s) = a_0(1 - s)^{1 + \nu}$ ($0 < \nu < 1$, $0 < a_0$).
- `ProbabilityTheory.exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity`: existence
  witness for $f(s) = c_1(1 - s)^{1 + \nu} + c_2(1 - s)^{1 + 2\nu}$ ($0 < \nu < 1/2$,
  $c_1, c_2 > 0$).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Nat Topology

namespace ProbabilityTheory

/-! ### 1. Existence of critical continuous-time Markov branching semigroups -/

section SemigroupExistence

private abbrev SeqL1 := lp (fun _ : ℕ ↦ ℝ) 1

private def probSimplexL1 : Set SeqL1 :=
  {x : SeqL1 | (∀ j : ℕ, 0 ≤ x j) ∧ ‖x‖ = 1}

private lemma seqL1_norm_eq_tsum (x : SeqL1) : ‖x‖ = ∑' j : ℕ, |x j| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow (p := (1 : ℝ≥0∞)) zero_lt_one x

private lemma probSimplexL1_tsum {x : SeqL1} (hx : x ∈ probSimplexL1) : ∑' j : ℕ, x j = 1 := by
  have hn := hx.2; rw [seqL1_norm_eq_tsum] at hn
  simpa only [abs_of_nonneg (hx.1 _)] using hn

private lemma isClosed_probSimplexL1 : IsClosed probSimplexL1 := by
  have h1 : IsClosed (⋂ j : ℕ, {x : SeqL1 | 0 ≤ x j}) :=
    isClosed_iInter fun j ↦ isClosed_le continuous_const (lp.lipschitzWith_one_eval 1 j).continuous
  have h2 : IsClosed {x : SeqL1 | ‖x‖ = (1 : ℝ)} := isClosed_eq continuous_norm continuous_const
  convert h1.inter h2
  ext x; simp [probSimplexL1]

private def evalL1CLM (j : ℕ) : SeqL1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by rw [one_mul]; exact lp.norm_apply_le_norm one_ne_zero x j)

private lemma measureReal_singleton_summable (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Summable (fun j : ℕ ↦ ν.real {j}) := by
  simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := ν) (1 : ℝ))

private lemma measureReal_singleton_tsum (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∑' j : ℕ, ν.real {j} = 1 := by
  simpa [TauCeti.Probability.pgf_one] using
    (TauCeti.Probability.hasSum_pgf ν (t := 1) (by simp)).tsum_eq

private lemma seqL1_norm_le_of_range {x : SeqL1} {B : ℝ}
    (h : ∀ N : ℕ, ∑ n ∈ Finset.range N, |x n| ≤ B) : ‖x‖ ≤ B := by
  rw [seqL1_norm_eq_tsum]
  refine Summable.tsum_le_of_sum_le (lp.memℓp x).summable_of_one.abs fun s ↦ ?_
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ ↦ abs_nonneg _)).trans (h N)

private def seqL1ToMeasure (x : SeqL1) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦ ENNReal.ofReal (x j) • Measure.dirac j

private lemma seqL1ToMeasure_singleton {x : SeqL1} (hx : ∀ j : ℕ, 0 ≤ x j) (j : ℕ) :
    (seqL1ToMeasure x).real {j} = x j := by
  rw [Measure.real, seqL1ToMeasure, Measure.sum_apply _ (measurableSet_singleton j),
    tsum_eq_single j]
  · simp [Measure.dirac_apply_of_mem (mem_singleton j), ENNReal.toReal_ofReal (hx j)]
  · intro k hkj; simp [Measure.dirac_apply' _ (measurableSet_singleton j), Ne.symm hkj]

private lemma isProbabilityMeasure_seqL1ToMeasure {x : SeqL1} (hx : x ∈ probSimplexL1) :
    IsProbabilityMeasure (seqL1ToMeasure x) where
  measure_univ := by
    rw [seqL1ToMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hx.1 (lp.memℓp x).summable_of_one,
      probSimplexL1_tsum hx, ENNReal.ofReal_one]

private def measureToSeqL1 (ν : Measure ℕ) [IsProbabilityMeasure ν] : SeqL1 :=
  ⟨(fun j : ℕ ↦ ν.real {j} : PreLp (fun _ : ℕ ↦ ℝ)), by
    change Memℓp (fun j : ℕ ↦ ν.real {j}) 1
    rw [memℓp_gen_iff zero_lt_one]
    simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] using
      measureReal_singleton_summable ν⟩

private lemma measureToSeqL1_mem_probSimplexL1 (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    measureToSeqL1 ν ∈ probSimplexL1 := by
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  rw [seqL1_norm_eq_tsum]
  simpa only [measureToSeqL1, abs_of_nonneg measureReal_nonneg] using measureReal_singleton_tsum ν

private lemma seqL1ToMeasure_measureToSeqL1 (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    seqL1ToMeasure (measureToSeqL1 ν) = ν := by
  ext s _
  rw [seqL1ToMeasure, Measure.sum_apply _ (MeasurableSet.of_discrete (s := s))]
  conv_rhs => rw [← ν.sum_smul_dirac]
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete (s := s))]
  exact tsum_congr fun j ↦ by
    simp only [measureToSeqL1, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν _)]

private lemma measureToSeqL1_seqL1ToMeasure {x : SeqL1} (hx : x ∈ probSimplexL1) :
    have := isProbabilityMeasure_seqL1ToMeasure hx
    measureToSeqL1 (seqL1ToMeasure x) = x := by
  ext j; simp [measureToSeqL1, seqL1ToMeasure_singleton hx.1 j]

private lemma measureToSeqL1_conv_comm (μ ρ : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] : measureToSeqL1 (μ ∗ ρ) = measureToSeqL1 (ρ ∗ μ) := by
  ext j; simp [measureToSeqL1, Measure.conv_comm]

private lemma measureReal_conv_singleton (μ ρ : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] (n : ℕ) :
    (μ ∗ ρ).real {n} = ∑ m ∈ Finset.range (n + 1), μ.real {n - m} * ρ.real {m} := by
  rw [Measure.real, Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton n),
    ← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_countable']
  have hsupp : ∀ p : ℕ × ℕ, p ∉ (Finset.range (n + 1)).image (fun m ↦ (n - m, m)) →
      ((fun q : ℕ × ℕ ↦ q.1 + q.2) ⁻¹' {n}).indicator 1 p * (μ.prod ρ) {p} = 0 := by
    rintro ⟨k, m⟩ hp
    have hne : k + m ≠ n := fun hkm ↦ hp <|
      Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), Prod.ext (by simp; omega) rfl⟩
    simp [Set.indicator_of_notMem, hne]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2), ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Set.indicator_of_mem (by simp [Nat.sub_add_cancel hmn]), Pi.one_apply, one_mul,
      ENNReal.toReal_mul, Measure.real, Measure.real]
  · intro m _
    exact ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_apply_le fun _ ↦ le_rfl))
      (measure_ne_top _ _)

private lemma norm_measureToSeqL1_conv_sub_right (μ₁ μ₂ ρ : Measure ℕ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ρ] :
    ‖measureToSeqL1 (μ₁ ∗ ρ) - measureToSeqL1 (μ₂ ∗ ρ)‖ ≤
      ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ := by
  refine seqL1_norm_le_of_range fun N ↦ ?_
  calc ∑ n ∈ Finset.range N, |(measureToSeqL1 (μ₁ ∗ ρ) - measureToSeqL1 (μ₂ ∗ ρ)) n|
      ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 1),
          |μ₁.real {n - m} - μ₂.real {n - m}| * ρ.real {m} := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        simp only [lp.coeFn_sub, Pi.sub_apply, measureToSeqL1, measureReal_conv_singleton]
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
    _ = ∑ m ∈ Finset.range N, ρ.real {m} *
          ∑ k ∈ Finset.range (N - m), |μ₁.real {k} - μ₂.real {k}| := by
        have h1 : ∀ n ∈ Finset.range N,
            (∑ m ∈ Finset.range (n + 1), |μ₁.real {n - m} - μ₂.real {n - m}| * ρ.real {m}) =
            ∑ m ∈ Finset.range N,
              if m ≤ n then |μ₁.real {n - m} - μ₂.real {n - m}| * ρ.real {m} else 0 := by
          intro n hn; rw [← Finset.sum_filter]; congr 1; ext m
          simp only [Finset.mem_range, Finset.mem_filter]
          have hnN : n < N := Finset.mem_range.mp hn; omega
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmN : m < N := Finset.mem_range.mp hm
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_bij (fun n _ ↦ n - m) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂; omega
        · intro k hk; refine ⟨k + m, ?_, Nat.add_sub_cancel k m⟩
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
        · intro n _; ring
    _ ≤ ∑ m ∈ Finset.range N, ρ.real {m} * ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ := by
        refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        rw [seqL1_norm_eq_tsum]
        exact Summable.sum_le_tsum (Finset.range (N - m)) (fun _ _ ↦ abs_nonneg _)
          (lp.memℓp (measureToSeqL1 μ₁ - measureToSeqL1 μ₂)).summable_of_one.abs
    _ = (∑ m ∈ Finset.range N, ρ.real {m}) * ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [← measureReal_singleton_tsum ρ]
        exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ measureReal_nonneg)
          (measureReal_singleton_summable ρ)
    _ = ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ := one_mul _

private lemma norm_measureToSeqL1_conv_sub (μ₁ μ₂ ρ₁ ρ₂ : Measure ℕ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] :
    ‖measureToSeqL1 (μ₁ ∗ ρ₁) - measureToSeqL1 (μ₂ ∗ ρ₂)‖ ≤
      ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ + ‖measureToSeqL1 ρ₁ - measureToSeqL1 ρ₂‖ :=
  calc ‖measureToSeqL1 (μ₁ ∗ ρ₁) - measureToSeqL1 (μ₂ ∗ ρ₂)‖
      ≤ ‖measureToSeqL1 (μ₁ ∗ ρ₁) - measureToSeqL1 (μ₂ ∗ ρ₁)‖ +
          ‖measureToSeqL1 (μ₂ ∗ ρ₁) - measureToSeqL1 (μ₂ ∗ ρ₂)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖measureToSeqL1 (μ₁ ∗ ρ₁) - measureToSeqL1 (μ₂ ∗ ρ₁)‖ +
          ‖measureToSeqL1 (ρ₁ ∗ μ₂) - measureToSeqL1 (ρ₂ ∗ μ₂)‖ := by
        rw [measureToSeqL1_conv_comm μ₂ ρ₁, measureToSeqL1_conv_comm μ₂ ρ₂]
    _ ≤ ‖measureToSeqL1 μ₁ - measureToSeqL1 μ₂‖ + ‖measureToSeqL1 ρ₁ - measureToSeqL1 ρ₂‖ :=
        add_le_add (norm_measureToSeqL1_conv_sub_right μ₁ μ₂ ρ₁)
          (norm_measureToSeqL1_conv_sub_right ρ₁ ρ₂ μ₂)

private lemma norm_measureToSeqL1_convolutionPower_sub (ν₁ ν₂ : Measure ℕ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (k : ℕ) :
    ‖measureToSeqL1 (ν₁.convolutionPower k) - measureToSeqL1 (ν₂.convolutionPower k)‖ ≤
      (k : ℝ) * ‖measureToSeqL1 ν₁ - measureToSeqL1 ν₂‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq1 : measureToSeqL1 (ν₁.convolutionPower (k + 1)) =
        measureToSeqL1 (ν₁.convolutionPower k ∗ ν₁) := by
      ext j; simp [measureToSeqL1, Measure.convolutionPower_succ]
    have heq2 : measureToSeqL1 (ν₂.convolutionPower (k + 1)) =
        measureToSeqL1 (ν₂.convolutionPower k ∗ ν₂) := by
      ext j; simp [measureToSeqL1, Measure.convolutionPower_succ]
    rw [heq1, heq2]
    have h1 := norm_measureToSeqL1_conv_sub (ν₁.convolutionPower k) (ν₂.convolutionPower k) ν₁ ν₂
    push_cast; linarith

private lemma markovStepCLM_summable_coord (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (x : SeqL1) (n : ℕ) :
    Summable (fun k : ℕ ↦ x k * (μ.convolutionPower k).real {n}) :=
  Summable.of_norm <| (lp.memℓp x).summable_of_one.abs.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one

private lemma markovStepCLM_sum_range_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (x : SeqL1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖∑' k : ℕ, x k * (μ.convolutionPower k).real {n}‖ ≤ ‖x‖ := by
  have hx1 : Summable (fun k : ℕ ↦ |x k|) := (lp.memℓp x).summable_of_one.abs
  have hdom : ∀ n : ℕ, Summable (fun k : ℕ ↦ |x k| * (μ.convolutionPower k).real {n}) :=
    fun _ ↦ hx1.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
      mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
  calc ∑ n ∈ Finset.range N, ‖∑' k : ℕ, x k * (μ.convolutionPower k).real {n}‖
      ≤ ∑ n ∈ Finset.range N, ∑' k : ℕ, |x k| * (μ.convolutionPower k).real {n} :=
        Finset.sum_le_sum fun n _ ↦ (norm_tsum_le_tsum_norm
          (markovStepCLM_summable_coord μ x n).norm).trans <| Summable.tsum_le_tsum
          (fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg])
          (markovStepCLM_summable_coord μ x n).norm (hdom n)
    _ = ∑' k : ℕ, ∑ n ∈ Finset.range N, |x k| * (μ.convolutionPower k).real {n} :=
        (Summable.tsum_finsetSum fun k _ ↦ hdom k).symm
    _ ≤ ∑' k : ℕ, |x k| := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_sum fun _ _ ↦ hdom _) hx1
        rw [← Finset.mul_sum]; refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [← measureReal_singleton_tsum (μ.convolutionPower k)]
        exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ measureReal_nonneg)
          (measureReal_singleton_summable _)
    _ = ‖x‖ := (seqL1_norm_eq_tsum x).symm

private def markovStepCLM (μ : Measure ℕ) [IsProbabilityMeasure μ] : SeqL1 →L[ℝ] SeqL1 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨(fun n : ℕ ↦ ∑' k : ℕ, x k * (μ.convolutionPower k).real {n} :
        PreLp (fun _ : ℕ ↦ ℝ)), by
        change Memℓp _ 1
        rw [memℓp_gen_iff zero_lt_one]
        simpa using summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
          (markovStepCLM_sum_range_le μ x)⟩
      map_add' := fun x y ↦ by
        ext n; simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (markovStepCLM_summable_coord μ x n).tsum_add
          (markovStepCLM_summable_coord μ y n)
      map_smul' := fun c x ↦ by
        ext n; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left,
          RingHom.id_apply] }
    1 (fun x ↦ by
      rw [one_mul]
      exact seqL1_norm_le_of_range fun N ↦ by
        simpa [Real.norm_eq_abs] using markovStepCLM_sum_range_le μ x N)

private lemma markovStepCLM_apply (μ : Measure ℕ) [IsProbabilityMeasure μ] (x : SeqL1) (n : ℕ) :
    markovStepCLM μ x n = ∑' k : ℕ, x k * (μ.convolutionPower k).real {n} := rfl

private lemma summable_measureReal_mul_conv_singleton (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    Summable (fun k : ℕ ↦ μ.real {k} * (ν.convolutionPower k).real {n}) :=
  (measureReal_singleton_summable μ).of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
    mul_le_of_le_one_right measureReal_nonneg measureReal_le_one

private lemma compoundRandomSumMeasure_real_singleton (μ ν : Measure ℕ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    (compoundRandomSumMeasure μ ν).real {n} =
      ∑' k : ℕ, μ.real {k} * (ν.convolutionPower k).real {n} := by
  rw [Measure.real, compoundRandomSumMeasure_apply,
    ENNReal.tsum_toReal_eq (fun k ↦ ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top _ _))]
  exact tsum_congr fun k ↦ by rw [ENNReal.toReal_mul, Measure.real, Measure.real]

private lemma markovStepCLM_measureToSeqL1 (ν μ : Measure ℕ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] :
    markovStepCLM μ (measureToSeqL1 ν) = measureToSeqL1 (compoundRandomSumMeasure ν μ) := by
  ext n; exact (compoundRandomSumMeasure_real_singleton ν μ n).symm

private lemma markovStepCLM_mem_probSimplexL1 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x : SeqL1} (hx : x ∈ probSimplexL1) : markovStepCLM μ x ∈ probSimplexL1 := by
  let _ := isProbabilityMeasure_seqL1ToMeasure hx
  have h1 : markovStepCLM μ x =
      measureToSeqL1 (compoundRandomSumMeasure (seqL1ToMeasure x) μ) := by
    conv_lhs => rw [← measureToSeqL1_seqL1ToMeasure hx]
    exact markovStepCLM_measureToSeqL1 (seqL1ToMeasure x) μ
  rw [h1]; exact measureToSeqL1_mem_probSimplexL1 _

private def duhamelStep (μ : Measure ℕ) (x : SeqL1) : SeqL1 := by
  classical
  exact if h : IsProbabilityMeasure μ ∧ x ∈ probSimplexL1 then
    let _ := h.1
    let _ := isProbabilityMeasure_seqL1ToMeasure h.2
    measureToSeqL1 (compoundRandomSumMeasure μ (seqL1ToMeasure x))
  else
    0

private lemma duhamelStep_eq (μ : Measure ℕ) [hμ : IsProbabilityMeasure μ]
    {x : SeqL1} (hx : x ∈ probSimplexL1) :
    let _ := isProbabilityMeasure_seqL1ToMeasure hx
    duhamelStep μ x = measureToSeqL1 (compoundRandomSumMeasure μ (seqL1ToMeasure x)) := by
  classical
  simp [duhamelStep, hμ, hx]

private lemma duhamelStep_mem_probSimplexL1 (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {x : SeqL1} (hx : x ∈ probSimplexL1) : duhamelStep μ x ∈ probSimplexL1 := by
  let _ := isProbabilityMeasure_seqL1ToMeasure hx
  rw [duhamelStep_eq μ hx]
  exact measureToSeqL1_mem_probSimplexL1 _

private lemma norm_measureToSeqL1_compoundRandomSum_sub {μ νx νy : Measure ℕ}
    [hμ : HasFiniteOffspringMean μ] [IsProbabilityMeasure νx] [IsProbabilityMeasure νy] :
    ‖measureToSeqL1 (compoundRandomSumMeasure μ νx) -
      measureToSeqL1 (compoundRandomSumMeasure μ νy)‖ ≤
      offspringMean μ * ‖measureToSeqL1 νx - measureToSeqL1 νy‖ := by
  have hmean_summ : Summable (fun k : ℕ ↦ (k : ℝ) * μ.real {k}) := by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm] using
      summable_measureReal_mul_norm_of_integrable hμ.integrable_natCast
  have hmean_tsum : ∑' k : ℕ, (k : ℝ) * μ.real {k} = offspringMean μ := by
    rw [offspringMean_def, integral_countable hμ.integrable_natCast]
    exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm]
  refine seqL1_norm_le_of_range fun N ↦ ?_
  have habs_summ : ∀ n : ℕ, Summable (fun k : ℕ ↦ μ.real {k} *
      |(νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n}|) := fun n ↦
    ((summable_measureReal_mul_conv_singleton μ νx n).add
      (summable_measureReal_mul_conv_singleton μ νy n)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ by
        rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
        exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg])
  have hterm_summ : ∀ n : ℕ, Summable (fun k : ℕ ↦ μ.real {k} *
      ((νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n})) := fun n ↦
    Summable.of_norm <| by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg] using habs_summ n
  calc ∑ n ∈ Finset.range N,
        |(measureToSeqL1 (compoundRandomSumMeasure μ νx) -
          measureToSeqL1 (compoundRandomSumMeasure μ νy)) n|
      ≤ ∑ n ∈ Finset.range N, ∑' k : ℕ, μ.real {k} *
          |(νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n}| := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hcoord : (measureToSeqL1 (compoundRandomSumMeasure μ νx) -
            measureToSeqL1 (compoundRandomSumMeasure μ νy)) n = ∑' k : ℕ, μ.real {k} *
            ((νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n}) := by
          simp only [measureToSeqL1, lp.coeFn_sub, Pi.sub_apply]
          rw [compoundRandomSumMeasure_real_singleton, compoundRandomSumMeasure_real_singleton,
            ← Summable.tsum_sub (summable_measureReal_mul_conv_singleton μ νx n)
              (summable_measureReal_mul_conv_singleton μ νy n)]
          exact tsum_congr fun k ↦ (mul_sub _ _ _).symm
        rw [hcoord]
        exact (norm_tsum_le_tsum_norm (hterm_summ n).norm).trans <| Summable.tsum_le_tsum
          (fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg])
          (hterm_summ n).norm (habs_summ n)
    _ = ∑' k : ℕ, ∑ n ∈ Finset.range N, μ.real {k} *
          |(νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n}| :=
        (Summable.tsum_finsetSum fun k _ ↦ habs_summ k).symm
    _ ≤ ∑' k : ℕ, ((k : ℝ) * μ.real {k}) * ‖measureToSeqL1 νx - measureToSeqL1 νy‖ := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_)
          (summable_sum fun _ _ ↦ habs_summ _) (hmean_summ.mul_right _)
        rw [← Finset.mul_sum]
        have hsum_le : ∑ n ∈ Finset.range N,
            |(νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n}| ≤
            ‖measureToSeqL1 (νx.convolutionPower k) -
              measureToSeqL1 (νy.convolutionPower k)‖ := by
          rw [seqL1_norm_eq_tsum]
          exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ abs_nonneg _)
            ((lp.memℓp (measureToSeqL1 (νx.convolutionPower k) -
              measureToSeqL1 (νy.convolutionPower k))).summable_of_one.abs)
        calc μ.real {k} * ∑ n ∈ Finset.range N,
              |(νx.convolutionPower k).real {n} - (νy.convolutionPower k).real {n}|
            ≤ μ.real {k} * ‖measureToSeqL1 (νx.convolutionPower k) -
                measureToSeqL1 (νy.convolutionPower k)‖ :=
              mul_le_mul_of_nonneg_left hsum_le measureReal_nonneg
          _ ≤ μ.real {k} * ((k : ℝ) * ‖measureToSeqL1 νx - measureToSeqL1 νy‖) :=
              mul_le_mul_of_nonneg_left (norm_measureToSeqL1_convolutionPower_sub νx νy k)
                measureReal_nonneg
          _ = ((k : ℝ) * μ.real {k}) * ‖measureToSeqL1 νx - measureToSeqL1 νy‖ := by ring
    _ = offspringMean μ * ‖measureToSeqL1 νx - measureToSeqL1 νy‖ := by
        rw [tsum_mul_right, hmean_tsum]

private lemma norm_duhamelStep_sub_le_offspringMean {μ : Measure ℕ}
    [HasFiniteOffspringMean μ] {x y : SeqL1} (hx : x ∈ probSimplexL1)
    (hy : y ∈ probSimplexL1) :
    ‖duhamelStep μ x - duhamelStep μ y‖ ≤ offspringMean μ * ‖x - y‖ := by
  let _ := isProbabilityMeasure_seqL1ToMeasure hx
  let _ := isProbabilityMeasure_seqL1ToMeasure hy
  rw [duhamelStep_eq μ hx, duhamelStep_eq μ hy]
  have h1 := norm_measureToSeqL1_compoundRandomSum_sub (μ := μ)
    (νx := seqL1ToMeasure x) (νy := seqL1ToMeasure y)
  rwa [measureToSeqL1_seqL1ToMeasure hx, measureToSeqL1_seqL1ToMeasure hy] at h1

private lemma markovStepCLM_duhamelStep (μ ρ : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {x : SeqL1} (hx : x ∈ probSimplexL1) :
    markovStepCLM ρ (duhamelStep μ x) = duhamelStep μ (markovStepCLM ρ x) := by
  let _ := isProbabilityMeasure_seqL1ToMeasure hx
  let _ := isProbabilityMeasure_seqL1ToMeasure (markovStepCLM_mem_probSimplexL1 ρ hx)
  have h1 : markovStepCLM ρ x =
      measureToSeqL1 (compoundRandomSumMeasure (seqL1ToMeasure x) ρ) := by
    conv_lhs => rw [← measureToSeqL1_seqL1ToMeasure hx]
    exact markovStepCLM_measureToSeqL1 (seqL1ToMeasure x) ρ
  rw [duhamelStep_eq μ hx, markovStepCLM_measureToSeqL1,
    duhamelStep_eq μ (markovStepCLM_mem_probSimplexL1 ρ hx)]
  congr 1
  rw [h1, seqL1ToMeasure_measureToSeqL1, compoundRandomSumMeasure_assoc]

private def jumpOffspringMeasure (a : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun j : ℕ ↦
    ENNReal.ofReal (if j = 1 then 0 else a j / (-a 1)) • Measure.dirac j

private lemma jumpOffspringMeasure_singleton {a : ℕ → ℝ} (ha0 : 0 < a 0)
    (haj : ∀ j : ℕ, j ≠ 1 → 0 ≤ a j) (ha01 : a 0 < -a 1) (j : ℕ) :
    (jumpOffspringMeasure a).real {j} = if j = 1 then 0 else a j / (-a 1) := by
  have hα : 0 < -a 1 := by linarith
  rw [Measure.real, jumpOffspringMeasure, Measure.sum_apply _ (measurableSet_singleton j),
    tsum_eq_single j]
  · simp only [smul_apply, Measure.dirac_apply_of_mem (mem_singleton j), smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal]
    split_ifs with hj
    · exact le_rfl
    · exact div_nonneg (haj j hj) hα.le
  · intro k hkj; simp [Measure.dirac_apply' _ (measurableSet_singleton j), Ne.symm hkj]

private lemma summable_and_tsum_jump_weighted {a : ℕ → ℝ} (ha1 : a 1 ≠ 0) {g : ℕ → ℝ}
    (hg1 : g 1 = 1) (hsumm : Summable (fun j : ℕ ↦ g j * a j))
    (htsum : ∑' j : ℕ, g j * a j = 0) :
    Summable (fun j : ℕ ↦ g j * (if j = 1 then 0 else a j / (-a 1))) ∧
      ∑' j : ℕ, g j * (if j = 1 then 0 else a j / (-a 1)) = 1 := by
  have h1_summ : Summable (fun j : ℕ ↦ if j = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by simp_all
  have heq : (fun j : ℕ ↦ g j * (if j = 1 then 0 else a j / (-a 1))) =
      fun j ↦ (g j * a j) / (-a 1) + if j = 1 then 1 else 0 := funext fun j ↦ by
    split_ifs with hj
    · subst hj; simp [hg1]; field_simp [ha1]; ring
    · simp [mul_div_assoc]
  exact ⟨by rw [heq]; exact (hsumm.div_const (-a 1)).add h1_summ,
    by rw [heq, Summable.tsum_add (hsumm.div_const (-a 1)) h1_summ,
      tsum_div_const, htsum, zero_div, zero_add, tsum_eq_single 1]
       · simp
       · intro j hj; simp [hj]⟩

private lemma isCriticalOffspring_jumpOffspringMeasure {a : ℕ → ℝ} (ha0 : 0 < a 0)
    (haj : ∀ j : ℕ, j ≠ 1 → 0 ≤ a j) (ha01 : a 0 < -a 1)
    (hsumm : Summable a) (htsum : ∑' j : ℕ, a j = 0)
    (hcrit : IsCriticalBranchingIntensity a) :
    IsCriticalOffspring (jumpOffspringMeasure a) := by
  have hα : 0 < -a 1 := by linarith
  have hw := summable_and_tsum_jump_weighted (g := fun _ ↦ 1) (by linarith) rfl
    (by simpa using hsumm) (by simpa using htsum)
  simp only [one_mul] at hw
  have hprob : IsProbabilityMeasure (jumpOffspringMeasure a) :=
    { measure_univ := by
        rw [jumpOffspringMeasure, Measure.sum_apply _ MeasurableSet.univ]
        simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
          indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
        have hnn : ∀ j : ℕ, 0 ≤ if j = 1 then 0 else a j / (-a 1) := fun j ↦ by
          split_ifs with hj
          · exact le_rfl
          · exact div_nonneg (haj j hj) hα.le
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hw.1, hw.2, ENNReal.ofReal_one] }
  let _ := hprob
  have hjw := summable_and_tsum_jump_weighted (g := fun j : ℕ ↦ (j : ℝ)) (by linarith)
    Nat.cast_one hcrit.summable_nat_mul hcrit.tsum_nat_mul
  simp_rw [← jumpOffspringMeasure_singleton ha0 haj ha01] at hjw
  have hint_j : Integrable (fun j : ℕ ↦ (j : ℝ)) (jumpOffspringMeasure a) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    change ∫⁻ j, ‖(j : ℝ)‖ₑ ∂(jumpOffspringMeasure a) < ⊤
    rw [lintegral_countable']
    have hterm : ∀ j : ℕ, ‖(j : ℝ)‖ₑ * (jumpOffspringMeasure a) {j} =
        ENNReal.ofReal ((jumpOffspringMeasure a).real {j} * (j : ℝ)) := fun j ↦ by
      rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ← ENNReal.ofReal_toReal (measure_ne_top _ _),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm, Measure.real]
    simp_rw [hterm]
    have hsum_nn : Summable (fun j : ℕ ↦ (jumpOffspringMeasure a).real {j} * (j : ℝ)) := by
      simpa [mul_comm] using hjw.1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_nn]
    exact ENNReal.ofReal_lt_top
  exact {
    toHasFiniteOffspringMean := ⟨hprob, hint_j⟩
    offspringMean_eq_one := by
      rw [offspringMean_def, integral_countable hint_j]
      simpa only [smul_eq_mul, mul_comm] using hjw.2
  }

private def duhamelEval (μ : Measure ℕ) (α : ℝ) (p : ℝ → SeqL1) (t : ℝ) : SeqL1 :=
  Real.exp (-α * t) • measureToSeqL1 (Measure.dirac 1) +
    ∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) • duhamelStep μ (p u)

private lemma continuous_expKernel (α t : ℝ) :
    Continuous (fun u : ℝ ↦ α * Real.exp (-α * (t - u))) :=
  continuous_const.mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))

private lemma continuous_duhamelStep_on_probSimplex {μ : Measure ℕ}
    [hμ : HasFiniteOffspringMean μ] {p : ℝ → SeqL1} (hp_cont : Continuous p)
    (hp_mem : ∀ t : ℝ, p t ∈ probSimplexL1) :
    Continuous (fun u : ℝ ↦ duhamelStep μ (p u)) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun u : ℝ ↦ offspringMean μ * ‖p u - p u₀‖) (𝓝 u₀) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (hp_cont.continuousAt (x := u₀))).const_mul
        (offspringMean μ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun _ ↦ norm_nonneg _)
    (fun u ↦ norm_duhamelStep_sub_le_offspringMean (hp_mem u) (hp_mem u₀))

private lemma intervalIntegrable_duhamelIntegrand {μ : Measure ℕ}
    [HasFiniteOffspringMean μ] (α : ℝ) {p : ℝ → SeqL1} (hp_cont : Continuous p)
    (hp_mem : ∀ u : ℝ, p u ∈ probSimplexL1) (t a b : ℝ) :
    IntervalIntegrable
      (fun u : ℝ ↦ (α * Real.exp (-α * (t - u))) • duhamelStep μ (p u)) volume a b :=
  ((continuous_expKernel α t).smul
    (continuous_duhamelStep_on_probSimplex hp_cont hp_mem)).intervalIntegrable a b

private lemma integral_exp_decay_const (α t C : ℝ) :
    (∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) * C) =
      (1 - Real.exp (-α * t)) * C := by
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun v : ℝ ↦ Real.exp (-α * (t - v))) (α * Real.exp (-α * (t - u))) u := fun u _ ↦
    (((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (-α)).exp.congr_deriv
      (by dsimp only [Pi.sub_apply, id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_expKernel α t).intervalIntegrable 0 t)]
  simp [Real.exp_zero]

private lemma continuous_finset_sum_range (N : ℕ) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j : ℕ, Continuous (f j)) :
    Continuous (fun u : ℝ ↦ ∑ j ∈ Finset.range N, f j u) := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf N)

private lemma intervalIntegrable_finset_sum_range (N : ℕ) {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j : ℕ, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun u : ℝ ↦ ∑ j ∈ Finset.range N, f j u) volume a b := by
  induction N with
  | zero => simp
  | succ k ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hf k)

private lemma intervalIntegral_finset_sum_range (N : ℕ) {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j : ℕ, IntervalIntegrable (f j) volume a b) :
    (∑ j ∈ Finset.range N, ∫ u in a..b, f j u) =
      ∫ u in a..b, ∑ j ∈ Finset.range N, f j u := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih,
      ← intervalIntegral.integral_add (intervalIntegrable_finset_sum_range N hf) (hf N)]
    exact intervalIntegral.integral_congr fun u _ ↦ (Finset.sum_range_succ _ _).symm

private lemma duhamelEval_eq_smul_integral (μ : Measure ℕ) (α : ℝ) (p : ℝ → SeqL1) (t : ℝ) :
    duhamelEval μ α p t = Real.exp (-α * t) • (measureToSeqL1 (Measure.dirac 1) +
      ∫ u in (0 : ℝ)..t, (α * Real.exp (α * u)) • duhamelStep μ (p u)) := by
  rw [duhamelEval, smul_add, ← intervalIntegral.integral_smul]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [smul_smul, show -α * (t - u) = -α * t + α * u by ring, Real.exp_add]
  congr 1; ring

private lemma hasDerivAt_duhamelEval {μ : Measure ℕ} [hμ : HasFiniteOffspringMean μ]
    (α : ℝ) {p : ℝ → SeqL1} (hp_cont : Continuous p) (hp_mem : ∀ t : ℝ, p t ∈ probSimplexL1)
    (t : ℝ) :
    HasDerivAt (duhamelEval μ α p)
      ((-α) • duhamelEval μ α p t + α • duhamelStep μ (p t)) t := by
  have hcont_g : Continuous (fun u : ℝ ↦ (α * Real.exp (α * u)) • duhamelStep μ (p u)) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
      (continuous_duhamelStep_on_probSimplex hp_cont hp_mem)
  have hd_int : HasDerivAt (fun s : ℝ ↦ measureToSeqL1 (Measure.dirac 1) +
      ∫ u in (0 : ℝ)..s, (α * Real.exp (α * u)) • duhamelStep μ (p u))
      ((α * Real.exp (α * t)) • duhamelStep μ (p t)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right
      (hcont_g.intervalIntegrable 0 t)
      (hcont_g.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont_g.continuousAt).const_add (measureToSeqL1 (Measure.dirac 1))
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t :=
    (((hasDerivAt_id t).const_mul (-α)).exp).congr_deriv (by simp; ring)
  nth_rw 1 [funext (duhamelEval_eq_smul_integral μ α p)]
  refine (hd_exp.smul hd_int).congr_deriv ?_
  rw [duhamelEval_eq_smul_integral μ α p t]
  have hexp_cancel : Real.exp (-α * t) * (α * Real.exp (α * t)) = α := by
    calc Real.exp (-α * t) * (α * Real.exp (α * t))
        = α * (Real.exp (-α * t) * Real.exp (α * t)) := by ring
      _ = α * Real.exp (-α * t + α * t) := by rw [← Real.exp_add]
      _ = α := by simp
  rw [smul_smul, hexp_cancel, smul_smul, add_comm]

private lemma duhamelEval_mem_probSimplexL1 {μ : Measure ℕ} [hμ : HasFiniteOffspringMean μ]
    {α : ℝ} (hα : 0 < α) {p : ℝ → SeqL1} (hp_cont : Continuous p)
    (hp_mem : ∀ t : ℝ, p t ∈ probSimplexL1) {t : ℝ} (ht : 0 ≤ t) :
    duhamelEval μ α p t ∈ probSimplexL1 := by
  have hint_f := intervalIntegrable_duhamelIntegrand (μ := μ) α hp_cont hp_mem t 0 t
  have hcoord : ∀ j : ℕ, duhamelEval μ α p t j =
      Real.exp (-α * t) * (Measure.dirac (1 : ℕ)).real {j} +
        ∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) * duhamelStep μ (p u) j := by
    intro j
    change Real.exp (-α * t) * (Measure.dirac (1 : ℕ)).real {j} +
      evalL1CLM j (∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) • duhamelStep μ (p u)) = _
    rw [← (evalL1CLM j).intervalIntegral_comp_comm hint_f]; rfl
  have hnonneg : ∀ j : ℕ, 0 ≤ duhamelEval μ α p t j := fun j ↦ by
    rw [hcoord j]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      (intervalIntegral.integral_nonneg ht fun u _ ↦
        mul_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)
          ((duhamelStep_mem_probSimplexL1 μ (hp_mem u)).1 j))
  refine ⟨hnonneg, ?_⟩
  rw [seqL1_norm_eq_tsum, tsum_congr fun j ↦ abs_of_nonneg (hnonneg j)]
  refine tendsto_nhds_unique ((lp.memℓp _).summable_of_one.hasSum.tendsto_sum_nat) ?_
  have hpart : ∀ N : ℕ, (∑ j ∈ Finset.range N, duhamelEval μ α p t j) =
      Real.exp (-α * t) * (∑ j ∈ Finset.range N, (Measure.dirac (1 : ℕ)).real {j}) +
        ∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) *
          (∑ j ∈ Finset.range N, duhamelStep μ (p u) j) := by
    intro N; simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1
    rw [intervalIntegral_finset_sum_range N
      (f := fun j u ↦ (α * Real.exp (-α * (t - u))) * duhamelStep μ (p u) j)
      fun j ↦ ((evalL1CLM j).continuous.comp
        ((continuous_expKernel α t).smul
          (continuous_duhamelStep_on_probSimplex hp_cont hp_mem))).intervalIntegrable 0 t]
    exact intervalIntegral.integral_congr fun u _ ↦ (Finset.mul_sum _ _ _).symm
  have hd1 : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (Measure.dirac (1 : ℕ)).real {j})
      atTop (𝓝 1) := by
    rw [← measureReal_singleton_tsum (Measure.dirac (1 : ℕ))]
    exact (measureReal_singleton_summable (Measure.dirac (1 : ℕ))).hasSum.tendsto_sum_nat
  have hint_lim : Tendsto (fun N : ℕ ↦ ∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) *
      (∑ j ∈ Finset.range N, duhamelStep μ (p u) j)) atTop
      (𝓝 (∫ u in (0 : ℝ)..t, (α * Real.exp (-α * (t - u))) * 1)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ ↦ α * Real.exp (-α * (t - u)))
      (Eventually.of_forall fun N ↦ (((continuous_expKernel α t).mul
        (continuous_finset_sum_range N fun j ↦
          (evalL1CLM j).continuous.comp
            (continuous_duhamelStep_on_probSimplex hp_cont hp_mem))).aestronglyMeasurable))
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun u _ ↦ ?_)
      ((continuous_expKernel α t).intervalIntegrable 0 t)
      (Eventually.of_forall fun u _ ↦ ?_)
    · have hmem_u := duhamelStep_mem_probSimplexL1 μ (hp_mem u)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hα.le (Real.exp_pos _).le),
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hmem_u.1 j)]
      refine mul_le_of_le_one_right (mul_nonneg hα.le (Real.exp_pos _).le) ?_
      rw [← probSimplexL1_tsum hmem_u]
      exact Summable.sum_le_tsum (Finset.range N) (fun j _ ↦ hmem_u.1 j)
        (lp.memℓp _).summable_of_one
    · refine tendsto_const_nhds.mul ?_
      have hmem_u := duhamelStep_mem_probSimplexL1 μ (hp_mem u)
      rw [← probSimplexL1_tsum hmem_u]
      exact (lp.memℓp _).summable_of_one.hasSum.tendsto_sum_nat
  have htot := (tendsto_const_nhds (x := Real.exp (-α * t)).mul hd1).add hint_lim
  rw [integral_exp_decay_const α t 1, mul_one, mul_one, add_sub_cancel] at htot
  exact htot.congr fun N ↦ (hpart N).symm

private lemma norm_duhamelEval_sub_le {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) {p q : ℝ → SeqL1} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_mem : ∀ t : ℝ, p t ∈ probSimplexL1) (hq_mem : ∀ t : ℝ, q t ∈ probSimplexL1)
    {C : ℝ} (hC : ∀ u : ℝ, ‖p u - q u‖ ≤ C) {t : ℝ} (ht : 0 ≤ t) :
    ‖duhamelEval μ α p t - duhamelEval μ α q t‖ ≤ (1 - Real.exp (-α * t)) * C := by
  have hdiff : duhamelEval μ α p t - duhamelEval μ α q t =
      ∫ u in (0 : ℝ)..t,
        (α * Real.exp (-α * (t - u))) • (duhamelStep μ (p u) - duhamelStep μ (q u)) := by
    rw [duhamelEval, duhamelEval, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_duhamelIntegrand α hp_cont hp_mem t 0 t)
        (intervalIntegrable_duhamelIntegrand α hq_cont hq_mem t 0 t)]
    exact intervalIntegral.integral_congr fun u _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun u _ ↦ ?_)
    (((continuous_expKernel α t).mul continuous_const).intervalIntegrable 0 t)).trans_eq
    (integral_exp_decay_const α t C)
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hα.le (Real.exp_pos _).le)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hα.le (Real.exp_pos _).le)
  calc ‖duhamelStep μ (p u) - duhamelStep μ (q u)‖
      ≤ offspringMean μ * ‖p u - q u‖ :=
        norm_duhamelStep_sub_le_offspringMean (hp_mem u) (hq_mem u)
    _ = ‖p u - q u‖ := by rw [IsCriticalOffspring.offspringMean_eq_one, one_mul]
    _ ≤ C := hC u

private def extendIccSeqL1 {T : ℝ} (hT : 0 ≤ T)
    (p : C(Set.Icc (0 : ℝ) T, SeqL1)) : C(ℝ, SeqL1) where
  toFun t := p (Set.projIcc 0 T hT t)
  continuous_toFun := p.continuous.comp continuous_projIcc

private lemma extendIccSeqL1_apply_of_mem {T : ℝ} (hT : 0 ≤ T) (p : C(Set.Icc (0 : ℝ) T, SeqL1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) : extendIccSeqL1 hT p t = p ⟨t, ht⟩ :=
  congrArg p (Set.projIcc_of_mem hT ht)

private lemma extendIccSeqL1_mem_probSimplexL1 {T : ℝ} (hT : 0 ≤ T)
    {p : C(Set.Icc (0 : ℝ) T, SeqL1)} (hp : ∀ t : Set.Icc (0 : ℝ) T, p t ∈ probSimplexL1) (t : ℝ) :
    extendIccSeqL1 hT p t ∈ probSimplexL1 := hp (Set.projIcc 0 T hT t)

private lemma norm_extendIccSeqL1_sub_le {T : ℝ} (hT : 0 ≤ T)
    (p q : C(Set.Icc (0 : ℝ) T, SeqL1)) (t : ℝ) :
    ‖extendIccSeqL1 hT p t - extendIccSeqL1 hT q t‖ ≤ ‖p - q‖ :=
  ContinuousMap.norm_coe_le_norm (p - q) (Set.projIcc 0 T hT t)

private abbrev SimplexCurve (T : ℝ) :=
  {p : C(Set.Icc (0 : ℝ) T, SeqL1) // ∀ t : Set.Icc (0 : ℝ) T, p t ∈ probSimplexL1}

private lemma isClosed_simplexCurveSet (T : ℝ) :
    IsClosed {p : C(Set.Icc (0 : ℝ) T, SeqL1) | ∀ t : Set.Icc (0 : ℝ) T, p t ∈ probSimplexL1} := by
  have heq : {p : C(Set.Icc (0 : ℝ) T, SeqL1) | ∀ t : Set.Icc (0 : ℝ) T, p t ∈ probSimplexL1} =
      ⋂ t : Set.Icc (0 : ℝ) T, {p | p t ∈ probSimplexL1} := by ext p; simp
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_probSimplexL1.preimage (continuous_eval_const t)

private instance instCompleteSpaceSimplexCurve (T : ℝ) : CompleteSpace (SimplexCurve T) :=
  (isClosed_simplexCurveSet T).completeSpace_coe

private instance instNonemptySimplexCurve (T : ℝ) : Nonempty (SimplexCurve T) :=
  ⟨⟨ContinuousMap.const _ (measureToSeqL1 (Measure.dirac 1)),
    fun _ ↦ measureToSeqL1_mem_probSimplexL1 _⟩⟩

private def duhamelOp {μ : Measure ℕ} [HasFiniteOffspringMean μ] {α T : ℝ} (hα : 0 < α)
    (hT : 0 ≤ T) (p : SimplexCurve T) : SimplexCurve T :=
  ⟨{ toFun := fun t ↦ duhamelEval μ α (extendIccSeqL1 hT p.1) t.1
     continuous_toFun :=
       (continuous_iff_continuousAt.mpr fun t ↦
         (hasDerivAt_duhamelEval (μ := μ) α (extendIccSeqL1 hT p.1).continuous
           (extendIccSeqL1_mem_probSimplexL1 hT p.2) t).continuousAt).comp
         continuous_subtype_val },
   fun t ↦ duhamelEval_mem_probSimplexL1 hα (extendIccSeqL1 hT p.1).continuous
     (extendIccSeqL1_mem_probSimplexL1 hT p.2) t.2.1⟩

private def duhamelContractionConst {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) : ℝ≥0 :=
  ⟨1 - Real.exp (-α * T), sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))⟩

private lemma duhamelContractionConst_lt_one {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    duhamelContractionConst hα hT < 1 := by
  rw [← NNReal.coe_lt_coe]; change 1 - Real.exp (-α * T) < 1; linarith [Real.exp_pos (-α * T)]

private lemma contractingWith_duhamelOp {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ContractingWith (duhamelContractionConst hα hT.le) (duhamelOp (μ := μ) hα hT.le) := by
  refine ⟨duhamelContractionConst_lt_one hα hT.le, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
  intro t; rw [dist_eq_norm]
  have h1 : 1 - Real.exp (-α * t.1) ≤ 1 - Real.exp (-α * T) := by
    linarith [Real.exp_le_exp.mpr (show -α * T ≤ -α * t.1 by nlinarith [t.2.2])]
  calc ‖(duhamelOp (μ := μ) hα hT.le p).1 t - (duhamelOp (μ := μ) hα hT.le q).1 t‖
      ≤ (1 - Real.exp (-α * t.1)) * ‖p.1 - q.1‖ :=
        norm_duhamelEval_sub_le hα (extendIccSeqL1 hT.le p.1).continuous
          (extendIccSeqL1 hT.le q.1).continuous
          (extendIccSeqL1_mem_probSimplexL1 hT.le p.2)
          (extendIccSeqL1_mem_probSimplexL1 hT.le q.2)
          (norm_extendIccSeqL1_sub_le hT.le p.1 q.1) t.2.1
    _ ≤ (1 - Real.exp (-α * T)) * ‖p.1 - q.1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = (duhamelContractionConst hα hT.le : ℝ) * dist p q := by
        rw [Subtype.dist_eq, dist_eq_norm]; rfl

private def horizonFixedPoint {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) (N : ℕ) : SimplexCurve ((N + 1 : ℕ) : ℝ) :=
  (contractingWith_duhamelOp (μ := μ) hα
    (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).fixedPoint _

private lemma horizonFixedPoint_eq_duhamel {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ)) :
    (horizonFixedPoint (μ := μ) hα N).1 ⟨t, ht⟩ =
      duhamelEval μ α
        (extendIccSeqL1 (by positivity : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ))
          (horizonFixedPoint (μ := μ) hα N).1) t := by
  have hfix := (contractingWith_duhamelOp (μ := μ) hα
    (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).fixedPoint_isFixedPt
  exact congrArg (fun q : SimplexCurve ((N + 1 : ℕ) : ℝ) ↦ q.1 ⟨t, ht⟩) hfix.symm

private lemma horizonFixedPoint_unique_on {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) {p q : SimplexCurve T}
    (hp : ∀ t : Set.Icc (0 : ℝ) T, p.1 t = duhamelEval μ α (extendIccSeqL1 hT.le p.1) t.1)
    (hq : ∀ t : Set.Icc (0 : ℝ) T, q.1 t = duhamelEval μ α (extendIccSeqL1 hT.le q.1) t.1) :
    p = q := by
  have hp_fix : Function.IsFixedPt (duhamelOp (μ := μ) hα hT.le) p := by
    ext t j; exact congrArg (fun z : SeqL1 ↦ z j) (hp t).symm
  have hq_fix : Function.IsFixedPt (duhamelOp (μ := μ) hα hT.le) q := by
    ext t j; exact congrArg (fun z : SeqL1 ↦ z j) (hq t).symm
  exact (contractingWith_duhamelOp (μ := μ) hα hT).fixedPoint_unique' hp_fix hq_fix

private lemma horizonFixedPoint_compat {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) {M N : ℕ} (hMN : M ≤ N) {t : ℝ}
    (htM : t ∈ Set.Icc (0 : ℝ) ((M + 1 : ℕ) : ℝ)) :
    (horizonFixedPoint (μ := μ) hα N).1
        ⟨t, ⟨htM.1, htM.2.trans (by exact_mod_cast Nat.add_le_add_right hMN 1)⟩⟩ =
      (horizonFixedPoint (μ := μ) hα M).1 ⟨t, htM⟩ := by
  have hTM : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have hTN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hMN' : ((M + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hMN 1
  let pN := horizonFixedPoint (μ := μ) hα N
  let incl : Set.Icc (0 : ℝ) ((M + 1 : ℕ) : ℝ) → Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ) :=
    fun s ↦ ⟨s.1, ⟨s.2.1, s.2.2.trans hMN'⟩⟩
  let rN : SimplexCurve ((M + 1 : ℕ) : ℝ) :=
    ⟨{ toFun := fun s ↦ pN.1 (incl s)
       continuous_toFun := pN.1.continuous.comp
         (continuous_subtype_val.subtype_mk fun s ↦ ⟨s.2.1, s.2.2.trans hMN'⟩) },
     fun s ↦ pN.2 (incl s)⟩
  have hrN_eq : rN = horizonFixedPoint (μ := μ) hα M := by
    refine horizonFixedPoint_unique_on (μ := μ) hα hTM
      (fun s ↦ ?_) (fun s ↦ horizonFixedPoint_eq_duhamel (μ := μ) hα M s.2)
    have h1 := horizonFixedPoint_eq_duhamel (μ := μ) hα N (incl s).2
    dsimp only [rN, ContinuousMap.coe_mk]
    rw [h1, duhamelEval, duhamelEval]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu' : u ∈ Set.Icc (0 : ℝ) s.1 := Set.uIcc_of_le s.2.1 ▸ hu
    rw [extendIccSeqL1_apply_of_mem hTN.le pN.1 ⟨hu'.1, (hu'.2.trans s.2.2).trans hMN'⟩,
      extendIccSeqL1_apply_of_mem hTM.le rN.1 ⟨hu'.1, hu'.2.trans s.2.2⟩]; rfl
  exact congrArg (fun q : SimplexCurve ((M + 1 : ℕ) : ℝ) ↦ q.1 ⟨t, htM⟩) hrN_eq

private lemma mem_Icc_floor_add_one {t : ℝ} (ht : 0 ≤ t) :
    t ∈ Set.Icc (0 : ℝ) ((⌊t⌋₊ + 1 : ℕ) : ℝ) :=
  ⟨ht, by have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t; push_cast; linarith⟩

private def globalBranchingCurve {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) (t : ℝ) : SeqL1 :=
  if ht : 0 ≤ t then
    (horizonFixedPoint (μ := μ) hα ⌊t⌋₊).1 ⟨t, mem_Icc_floor_add_one ht⟩
  else
    measureToSeqL1 (Measure.dirac 1)

private lemma globalBranchingCurve_eq_horizon {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) {N : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) ((N + 1 : ℕ) : ℝ)) :
    globalBranchingCurve (μ := μ) hα t = (horizonFixedPoint (μ := μ) hα N).1 ⟨t, ht⟩ := by
  dsimp only [globalBranchingCurve]
  split_ifs with h
  · have hfl_le : ⌊t⌋₊ ≤ N + 1 := Nat.floor_le_of_le (by exact_mod_cast ht.2)
    have h1 := horizonFixedPoint_compat (μ := μ) hα hfl_le (mem_Icc_floor_add_one ht.1)
    have h2 := horizonFixedPoint_compat (μ := μ) hα (Nat.le_succ N) ht
    exact h1.symm.trans h2
  · exact absurd ht.1 h

private lemma globalBranchingCurve_mem_probSimplexL1 {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) (t : ℝ) :
    globalBranchingCurve (μ := μ) hα t ∈ probSimplexL1 := by
  by_cases ht : 0 ≤ t
  · rw [globalBranchingCurve_eq_horizon hα (mem_Icc_floor_add_one ht)]
    exact (horizonFixedPoint (μ := μ) hα ⌊t⌋₊).2 _
  · dsimp only [globalBranchingCurve]; split_ifs; exact measureToSeqL1_mem_probSimplexL1 _

private lemma globalBranchingCurve_duhamel {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : 0 ≤ t) :
    globalBranchingCurve (μ := μ) hα t = duhamelEval μ α (globalBranchingCurve (μ := μ) hα) t := by
  have hTN : (0 : ℝ) < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by positivity
  have hmem := mem_Icc_floor_add_one ht
  rw [globalBranchingCurve_eq_horizon (μ := μ) hα hmem,
    horizonFixedPoint_eq_duhamel (μ := μ) hα ⌊t⌋₊ hmem, duhamelEval, duhamelEval]
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  have hu' : u ∈ Set.Icc (0 : ℝ) t := Set.uIcc_of_le ht ▸ hu
  rw [extendIccSeqL1_apply_of_mem hTN.le _ ⟨hu'.1, hu'.2.trans hmem.2⟩,
    globalBranchingCurve_eq_horizon (μ := μ) hα ⟨hu'.1, hu'.2.trans hmem.2⟩]

private lemma continuous_globalBranchingCurve {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) : Continuous (globalBranchingCurve (μ := μ) hα) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · have hev : globalBranchingCurve (μ := μ) hα =ᶠ[𝓝 t₀]
        fun _ ↦ measureToSeqL1 (Measure.dirac 1) := by
      filter_upwards [Iio_mem_nhds ht₀] with t (ht : t < 0)
      dsimp only [globalBranchingCurve]; split_ifs with h
      · exact absurd h (not_le.mpr ht)
      · rfl
    exact continuousAt_const.congr hev.symm
  · have hT0 : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) := by positivity
    have hright : ContinuousWithinAt (globalBranchingCurve (μ := μ) hα) (Set.Ici 0) 0 := by
      have heq : Set.EqOn (globalBranchingCurve (μ := μ) hα)
          (extendIccSeqL1 hT0.le (horizonFixedPoint (μ := μ) hα 0).1)
          (Set.Icc (0 : ℝ) ((0 + 1 : ℕ) : ℝ)) := fun t ht ↦ by
        rw [globalBranchingCurve_eq_horizon hα ht, extendIccSeqL1_apply_of_mem hT0.le _ ht]
      exact ((extendIccSeqL1 hT0.le (horizonFixedPoint (μ := μ) hα 0).1).continuous
        |>.continuousWithinAt (s := Set.Ici (0 : ℝ)) (x := (0 : ℝ))).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Icc_mem_nhdsGE hT0) heq) (heq ⟨le_rfl, hT0.le⟩)
    have hleft : ContinuousWithinAt (globalBranchingCurve (μ := μ) hα) (Set.Iic 0) 0 := by
      have heq : Set.EqOn (globalBranchingCurve (μ := μ) hα)
          (fun _ ↦ measureToSeqL1 (Measure.dirac 1)) (Set.Iic 0) := by
        intro t (ht : t ≤ 0)
        rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [globalBranchingCurve_duhamel (μ := μ) hα le_rfl, duhamelEval]; simp
        · dsimp only [globalBranchingCurve]; split_ifs with h
          · exact absurd h (not_le.mpr hlt)
          · rfl
      exact continuousWithinAt_const.congr heq (heq le_rfl)
    exact (continuousWithinAt_univ _ 0).mp ((Set.Iic_union_Ici (a := (0 : ℝ))) ▸ hleft.union hright)
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, t₀ < ((N + 1 : ℕ) : ℝ) := ⟨⌊t₀⌋₊ + 1, by
      have hlt : t₀ < (⌊t₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t₀; push_cast; linarith⟩
    have hTN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hev : globalBranchingCurve (μ := μ) hα =ᶠ[𝓝 t₀]
        extendIccSeqL1 hTN.le (horizonFixedPoint (μ := μ) hα N).1 := by
      filter_upwards [Ioo_mem_nhds ht₀ hN] with t ht
      rw [globalBranchingCurve_eq_horizon hα ⟨ht.1.le, ht.2.le⟩,
        extendIccSeqL1_apply_of_mem hTN.le _ ⟨ht.1.le, ht.2.le⟩]
    exact (extendIccSeqL1 hTN.le (horizonFixedPoint (μ := μ) hα N).1).continuous.continuousAt
      |>.congr hev.symm

private lemma globalBranchingCurve_zero {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) :
    globalBranchingCurve (μ := μ) hα 0 = measureToSeqL1 (Measure.dirac 1) := by
  rw [globalBranchingCurve_duhamel (μ := μ) hα le_rfl, duhamelEval]; simp

private lemma hasDerivWithinAt_globalBranchingCurve_zero {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) :
    HasDerivWithinAt (globalBranchingCurve (μ := μ) hα)
      ((-α) • measureToSeqL1 (Measure.dirac 1) +
        α • measureToSeqL1 μ) (Set.Ici 0) 0 := by
  have hd := (hasDerivAt_duhamelEval (μ := μ) α (continuous_globalBranchingCurve (μ := μ) hα)
    (globalBranchingCurve_mem_probSimplexL1 (μ := μ) hα) 0).hasDerivWithinAt (s := Set.Ici 0)
  have heq : Set.EqOn (globalBranchingCurve (μ := μ) hα)
      (duhamelEval (μ := μ) α (globalBranchingCurve (μ := μ) hα)) (Set.Ici 0) :=
    fun t ht ↦ globalBranchingCurve_duhamel (μ := μ) hα ht
  refine (hd.congr heq (heq le_rfl)).congr_deriv ?_
  rw [← heq le_rfl, globalBranchingCurve_zero (μ := μ) hα,
    duhamelStep_eq μ (measureToSeqL1_mem_probSimplexL1 (Measure.dirac 1))]
  congr 2
  ext j
  change (compoundRandomSumMeasure μ
    (seqL1ToMeasure (measureToSeqL1 (Measure.dirac 1)))).real {j} = μ.real {j}
  rw [seqL1ToMeasure_measureToSeqL1, compoundRandomSumMeasure_dirac_one_right]

private lemma globalBranchingCurve_add {μ : Measure ℕ} [IsCriticalOffspring μ]
    {α : ℝ} (hα : 0 < α) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let _ := isProbabilityMeasure_seqL1ToMeasure
      (globalBranchingCurve_mem_probSimplexL1 (μ := μ) hα s)
    globalBranchingCurve (μ := μ) hα (t + s) =
      markovStepCLM (seqL1ToMeasure (globalBranchingCurve (μ := μ) hα s))
        (globalBranchingCurve (μ := μ) hα t) := by
  let p := globalBranchingCurve (μ := μ) hα
  have hp_cont := continuous_globalBranchingCurve (μ := μ) hα
  have hp_mem := globalBranchingCurve_mem_probSimplexL1 (μ := μ) hα
  let _ := isProbabilityMeasure_seqL1ToMeasure (hp_mem s)
  let L := markovStepCLM (seqL1ToMeasure (p s))
  let q₁ : ℝ → SeqL1 := fun r ↦ p (r + s)
  let q₂ : ℝ → SeqL1 := fun r ↦ L (p r)
  have hq₁_eq : ∀ r ≥ (0 : ℝ), q₁ r = Real.exp (-α * r) • p s +
      ∫ u in (0 : ℝ)..r, (α * Real.exp (-α * (r - u))) • duhamelStep μ (q₁ u) := by
    intro r hr
    change globalBranchingCurve (μ := μ) hα (r + s) = _
    rw [globalBranchingCurve_duhamel (μ := μ) hα (add_nonneg hr hs), duhamelEval,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_duhamelIntegrand α hp_cont hp_mem (r + s) 0 s)
        (intervalIntegrable_duhamelIntegrand α hp_cont hp_mem (r + s) s (r + s))]
    have hleft_int : Real.exp (-α * (r + s)) • measureToSeqL1 (Measure.dirac 1) +
        ∫ v in (0 : ℝ)..s, (α * Real.exp (-α * (r + s - v))) • duhamelStep μ (p v) =
        Real.exp (-α * r) • p s := by
      have heq_ps : p s = duhamelEval μ α p s := globalBranchingCurve_duhamel (μ := μ) hα hs
      rw [heq_ps, duhamelEval, smul_add, smul_smul,
        show -α * (r + s) = -α * r + -α * s by ring, Real.exp_add,
        ← intervalIntegral.integral_smul]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [smul_smul, show -α * (r + s - v) = -α * r + -α * (s - v) by ring, Real.exp_add]
      congr 1; ring
    have hright_int :
        (∫ v in s..(r + s), (α * Real.exp (-α * (r + s - v))) • duhamelStep μ (p v)) =
          ∫ u in (0 : ℝ)..r, (α * Real.exp (-α * (r - u))) • duhamelStep μ (p (u + s)) := by
      simpa [zero_add, add_sub_add_right_eq_sub] using (intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ (α * Real.exp (-α * (r + s - u))) • duhamelStep μ (p u))
        s (a := 0) (b := r)).symm
    rw [← add_assoc, hleft_int, hright_int]
  have hq₂_eq : ∀ r ≥ (0 : ℝ), q₂ r = Real.exp (-α * r) • p s +
      ∫ u in (0 : ℝ)..r, (α * Real.exp (-α * (r - u))) • duhamelStep μ (q₂ u) := by
    intro r hr
    change L (globalBranchingCurve (μ := μ) hα r) = _
    rw [globalBranchingCurve_duhamel (μ := μ) hα hr, duhamelEval, map_add, map_smul,
      ← L.intervalIntegral_comp_comm
        (intervalIntegrable_duhamelIntegrand (μ := μ) α hp_cont hp_mem r 0 r)]
    have hL0 : L (measureToSeqL1 (Measure.dirac 1)) = p s := by
      ext j; dsimp only [L]; rw [markovStepCLM_apply, tsum_eq_single 1]
      · simp only [measureToSeqL1, Measure.real, Measure.dirac_apply_of_mem (mem_singleton 1),
          ENNReal.toReal_one, one_mul, Measure.convolutionPower_one]
        exact seqL1ToMeasure_singleton (hp_mem s).1 j
      · intro k hk; simp [measureToSeqL1, Measure.real, Ne.symm hk]
    rw [hL0]; congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [map_smul]; congr 1
    exact markovStepCLM_duhamelStep μ (seqL1ToMeasure (p s)) (hp_mem u)
  let T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have hK_nn : 0 ≤ 1 - Real.exp (-α * T) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  let e1 : SimplexCurve T :=
    ⟨{ toFun := fun r ↦ q₁ r.1
       continuous_toFun := (hp_cont.comp (continuous_id.add continuous_const)).comp
         continuous_subtype_val }, fun r ↦ hp_mem (r.1 + s)⟩
  let e2 : SimplexCurve T :=
    ⟨{ toFun := fun r ↦ q₂ r.1
       continuous_toFun := (L.continuous.comp hp_cont).comp continuous_subtype_val },
     fun r ↦ markovStepCLM_mem_probSimplexL1 (seqL1ToMeasure (p s)) (hp_mem r.1)⟩
  have hdist_le : dist e1 e2 ≤ (1 - Real.exp (-α * T)) * dist e1 e2 := by
    rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg hK_nn dist_nonneg)]
    intro r; rw [dist_eq_norm]
    have hdiff_r : e1.1 r - e2.1 r =
        duhamelEval μ α (extendIccSeqL1 hT.le e1.1) r.1 -
          duhamelEval μ α (extendIccSeqL1 hT.le e2.1) r.1 := by
      dsimp only [e1, e2, ContinuousMap.coe_mk]
      rw [hq₁_eq r.1 r.2.1, hq₂_eq r.1 r.2.1, duhamelEval, duhamelEval]
      have hint_ext : ∀ (f : SimplexCurve T) (g : ℝ → SeqL1),
          (∀ u (hu : u ∈ Set.Icc (0 : ℝ) T), f.1 ⟨u, hu⟩ = g u) →
          (∫ u in (0 : ℝ)..r.1, (α * Real.exp (-α * (r.1 - u))) • duhamelStep μ (g u)) =
            ∫ u in (0 : ℝ)..r.1,
              (α * Real.exp (-α * (r.1 - u))) • duhamelStep μ (extendIccSeqL1 hT.le f.1 u) := by
        intro f g hfg
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        have hu' : u ∈ Set.Icc (0 : ℝ) r.1 := Set.uIcc_of_le r.2.1 ▸ hu
        have huT : u ∈ Set.Icc (0 : ℝ) T := ⟨hu'.1, hu'.2.trans r.2.2⟩
        rw [extendIccSeqL1_apply_of_mem hT.le _ huT, hfg u huT]
      rw [hint_ext e1 q₁ fun _ _ ↦ rfl, hint_ext e2 q₂ fun _ _ ↦ rfl]; abel
    have h1 : 1 - Real.exp (-α * r.1) ≤ 1 - Real.exp (-α * T) := by
      linarith [Real.exp_le_exp.mpr (show -α * T ≤ -α * r.1 by nlinarith [r.2.2])]
    rw [hdiff_r]
    calc ‖duhamelEval μ α (extendIccSeqL1 hT.le e1.1) r.1 -
            duhamelEval μ α (extendIccSeqL1 hT.le e2.1) r.1‖
        ≤ (1 - Real.exp (-α * r.1)) * ‖e1.1 - e2.1‖ :=
          norm_duhamelEval_sub_le hα (extendIccSeqL1 hT.le e1.1).continuous
            (extendIccSeqL1 hT.le e2.1).continuous
            (extendIccSeqL1_mem_probSimplexL1 hT.le e1.2)
            (extendIccSeqL1_mem_probSimplexL1 hT.le e2.2)
            (norm_extendIccSeqL1_sub_le hT.le e1.1 e2.1) r.2.1
      _ ≤ (1 - Real.exp (-α * T)) * ‖e1.1 - e2.1‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = (1 - Real.exp (-α * T)) * dist e1 e2 := by rw [Subtype.dist_eq, dist_eq_norm]
  have hK_lt : 1 - Real.exp (-α * T) < 1 := by linarith [Real.exp_pos (-α * T)]
  have heq : e1 = e2 := by rw [← dist_eq_zero]; nlinarith [dist_nonneg (x := e1) (y := e2)]
  exact congrArg (fun f : SimplexCurve T ↦ f.1 ⟨t, ⟨ht, by linarith⟩⟩) heq

/-- **Existence of continuous-time Markov branching semigroups from critical intensities**:
for any intensity sequence `a : ℕ → ℝ` satisfying $0 < a_0 < -a_1 = \sum_{j \ne 1} a_j < \infty$
and criticality $\sum_{j=0}^\infty j a_j = 0$, there exists a transition family
`P : ℝ → ℕ → Measure ℕ` satisfying `ProbabilityTheory.IsMarkovBranchingSemigroup P a`. -/
theorem exists_isMarkovBranchingSemigroup_of_critical {a : ℕ → ℝ}
    (ha0 : 0 < a 0) (haj : ∀ j : ℕ, j ≠ 1 → 0 ≤ a j) (ha01 : a 0 < -a 1)
    (hsumm : Summable a) (htsum : ∑' j : ℕ, a j = 0)
    (hcrit : IsCriticalBranchingIntensity a) :
    ∃ P : ℝ → ℕ → Measure ℕ, IsMarkovBranchingSemigroup P a := by
  have hα : 0 < -a 1 := by linarith
  let μ := jumpOffspringMeasure a
  let _ := isCriticalOffspring_jumpOffspringMeasure ha0 haj ha01 hsumm htsum hcrit
  let p := globalBranchingCurve (μ := μ) hα
  let P : ℝ → ℕ → Measure ℕ := fun t i ↦ (seqL1ToMeasure (p t)).convolutionPower i
  refine ⟨P, ?_⟩
  have hP1 : ∀ t : ℝ, P t 1 = seqL1ToMeasure (p t) := fun t ↦ Measure.convolutionPower_one _
  have hprob : ∀ t ≥ (0 : ℝ), ∀ i : ℕ, IsProbabilityMeasure (P t i) := fun t _ i ↦
    let _ := isProbabilityMeasure_seqL1ToMeasure
      (globalBranchingCurve_mem_probSimplexL1 (μ := μ) hα t)
    inferInstance
  have hzero : ∀ i : ℕ, P 0 i = Measure.dirac i := fun i ↦ by
    dsimp only [P, p]
    rw [globalBranchingCurve_zero (μ := μ) hα, seqL1ToMeasure_measureToSeqL1,
      Measure.convolutionPower_dirac]; simp
  have hbranch : ∀ t ≥ (0 : ℝ), ∀ i : ℕ, P t i = (P t 1).convolutionPower i := fun t _ i ↦ by
    rw [hP1]
  have hsemi1 : ∀ t ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ),
      P (t + s) 1 = compoundRandomSumMeasure (P t 1) (P s 1) := fun t ht s hs ↦ by
    let _ := hprob t ht 1
    let _ := hprob s hs 1
    rw [hP1, hP1, hP1]; dsimp only [p]
    rw [globalBranchingCurve_add (μ := μ) hα ht hs,
      ← measureToSeqL1_seqL1ToMeasure (globalBranchingCurve_mem_probSimplexL1 (μ := μ) hα t),
      markovStepCLM_measureToSeqL1, seqL1ToMeasure_measureToSeqL1,
      seqL1ToMeasure_measureToSeqL1]
  have hsemi : ∀ t ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), ∀ i : ℕ, P (t + s) i = (P t i).bind (P s) := by
    intro t ht s hs i
    let _ := hprob t ht 1
    let _ := hprob s hs 1
    rw [hbranch (t + s) (add_nonneg ht hs) i, hsemi1 t ht s hs,
      ← compoundRandomSumMeasure_convolutionPower_left, ← hbranch t ht i,
      compoundRandomSumMeasure_def]
    congr 1; funext k; exact (hbranch s hs k).symm
  have hderiv : ∀ j : ℕ, HasDerivWithinAt (fun t : ℝ ↦ (P t 1).real {j}) (a j) (Set.Ici 0) 0 := by
    intro j
    have hd_coord : HasDerivWithinAt (fun t : ℝ ↦ evalL1CLM j (p t))
        (evalL1CLM j ((-(-a 1)) • measureToSeqL1 (Measure.dirac 1) +
          (-a 1) • measureToSeqL1 μ)) (Set.Ici 0) 0 :=
      (evalL1CLM j).hasFDerivAt.comp_hasDerivWithinAt 0
        (hasDerivWithinAt_globalBranchingCurve_zero (μ := μ) hα)
    have heq : (fun t : ℝ ↦ evalL1CLM j (p t)) =
        fun t : ℝ ↦ (P t 1).real {j} := funext fun t ↦ by
      rw [hP1, seqL1ToMeasure_singleton (globalBranchingCurve_mem_probSimplexL1 (μ := μ) hα t).1 j]
      rfl
    rw [heq] at hd_coord
    refine hd_coord.congr_deriv ?_
    simp only [map_add, map_smul, smul_eq_mul]
    change -(-a 1) * (Measure.dirac 1).real {j} + (-a 1) * (jumpOffspringMeasure a).real {j} = a j
    rw [jumpOffspringMeasure_singleton ha0 haj ha01 j]
    by_cases hj : j = 1
    · subst hj; simp [Measure.real]
    · simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton j), Ne.symm hj, hj,
        mul_div_cancel₀ _ hα.ne']
  exact ⟨hprob, hzero, hsemi, hbranch, ha0, haj, ha01, hsumm, htsum, hderiv⟩

/-- Existence of a continuous-time Markov branching semigroup for
`ProbabilityTheory.fractionalBinomialIntensity` ($0 < \nu < 1$, $0 < a_0$). -/
theorem exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity {ν a₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    ∃ P : ℝ → ℕ → Measure ℕ, IsMarkovBranchingSemigroup P (fractionalBinomialIntensity ν a₀) :=
  exists_isMarkovBranchingSemigroup_of_critical
    (fractionalBinomialIntensity_zero_pos ha₀)
    (fractionalBinomialIntensity_nonneg_of_ne_one hν0 hν1 ha₀)
    (fractionalBinomialIntensity_zero_lt_neg_one hν0 ha₀)
    (summable_fractionalBinomialIntensity hν0 hν1 ha₀)
    (tsum_fractionalBinomialIntensity hν0 hν1 ha₀)
    (isCriticalBranchingIntensity_fractionalBinomialIntensity hν0 hν1 ha₀)

/-- Existence of a continuous-time Markov branching semigroup for
`ProbabilityTheory.twoTermFractionalIntensity` ($0 < \nu < 1/2$, $0 < c_1$, $0 < c_2$). -/
theorem exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity {ν c₁ c₂ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ P : ℝ → ℕ → Measure ℕ,
      IsMarkovBranchingSemigroup P (twoTermFractionalIntensity ν c₁ c₂) :=
  exists_isMarkovBranchingSemigroup_of_critical
    (twoTermFractionalIntensity_zero_pos hc₁ hc₂)
    (twoTermFractionalIntensity_nonneg_of_ne_one hν0 hν2 hc₁ hc₂)
    (twoTermFractionalIntensity_zero_lt_neg_one hν0 hc₁ hc₂)
    (summable_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂)
    (tsum_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂)
    (isCriticalBranchingIntensity_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂)

end SemigroupExistence

end ProbabilityTheory
