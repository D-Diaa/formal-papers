module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.PointProcess.Poisson.Finite

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Maximum Conditioning for Finite Marked Poisson Point Processes

For a rate `r : ℝ≥0`, a base probability measure `Q` on a measurable space `α`, and a measurable
score map `g : α → ℝ` whose pushforward `Q.map g` has no atoms (`[NullSingletonClass (Q.map g)]`),
the finite Poisson sampling process on `ℕ × (ℕ → α)` with law
`P := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)` realizes the finite mixed
Poisson process `finitePoissonLaw r Q` via the sum `∑ i ∈ Finset.range p.1, dirac (p.2 i)`.

Conditioned on the nonempty event `poissonSampleNonempty = {p | 1 ≤ p.1}` (which has probability
`1 - exp (-r)`), the maximum score `poissonSampleMax g p` occurs almost surely at a unique index
`poissonSampleArgmax g p < p.1`, and the residual point measure `poissonSampleRestMeasure g p`
obtained by removing that maximizing point satisfies a canonical Poisson disintegration law:
given that the maximum score is `x₀`, the residual configuration is distributed as an independent
finite Poisson point process `finitePoissonLaw (r * F x₀) (cond Q (g ⁻¹' Set.Iic x₀))` of
intensity `(r : ℝ≥0∞) • Q.restrict (g ⁻¹' Set.Iio x₀)`.

## Main declarations

- `ProbabilityTheory.poissonSampleNonempty`: nonempty sample event `{p : ℕ × (ℕ → α) | 1 ≤ p.1}`.
- `ProbabilityTheory.poissonSampleMax`: maximum of `g (p.2 i)` over `i < p.1`, defaulting to `0`.
- `ProbabilityTheory.poissonSampleArgmax`: smallest maximizing index `i < p.1`, defaulting to `0`.
- `ProbabilityTheory.poissonSampleRestMeasure`: residual empirical measure without the argmax
  point.
- `ProbabilityTheory.condMaxScorePDFReal`: conditional density formula for the maximum score.
- `ProbabilityTheory.measure_poissonSampleNonempty`,
  `ProbabilityTheory.poissonSampleNonempty_prob_pos`: probability and positivity of being nonempty.
- `ProbabilityTheory.lintegral_poissonSampleNonempty_max_and_rest`,
  `ProbabilityTheory.cond_lintegral_poissonSampleNonempty_max_and_rest`: master joint disintegration
  identities for the maximum score and the residual point measure.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Definitions and Basic Measurability -/

section Defs

variable {α : Type*}

/-- The event that a Poisson sample has at least one point. -/
def poissonSampleNonempty : Set (ℕ × (ℕ → α)) :=
  {p | 1 ≤ p.1}

/-- Defining equation for `ProbabilityTheory.poissonSampleNonempty`. -/
theorem poissonSampleNonempty_def :
    (poissonSampleNonempty : Set (ℕ × (ℕ → α))) = {p | 1 ≤ p.1} := by rfl

/-- Membership characterization of `ProbabilityTheory.poissonSampleNonempty`. -/
@[simp]
theorem mem_poissonSampleNonempty (p : ℕ × (ℕ → α)) :
    p ∈ (poissonSampleNonempty : Set (ℕ × (ℕ → α))) ↔ 1 ≤ p.1 := Iff.rfl

/-- `ProbabilityTheory.poissonSampleNonempty` is measurable on any measurable space. -/
@[measurability]
theorem measurableSet_poissonSampleNonempty [MeasurableSpace α] :
    MeasurableSet (poissonSampleNonempty : Set (ℕ × (ℕ → α))) :=
  measurableSet_le measurable_const measurable_fst

/-- The maximum score `g (p.2 i)` over the active prefix `i < p.1`, defaulting to `0` when
`p.1 = 0`. -/
def poissonSampleMax (g : α → ℝ) (p : ℕ × (ℕ → α)) : ℝ :=
  if h : 1 ≤ p.1 then
    Finset.sup' (Finset.range p.1) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h))
      fun i ↦ g (p.2 i)
  else 0

/-- Defining equation for `ProbabilityTheory.poissonSampleMax`. -/
theorem poissonSampleMax_def (g : α → ℝ) :
    poissonSampleMax g = fun p : ℕ × (ℕ → α) ↦
      if h : 1 ≤ p.1 then
        Finset.sup' (Finset.range p.1) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h))
          fun i ↦ g (p.2 i)
      else 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonSampleMax`. -/
theorem poissonSampleMax_apply (g : α → ℝ) (p : ℕ × (ℕ → α)) :
    poissonSampleMax g p =
      if h : 1 ≤ p.1 then
        Finset.sup' (Finset.range p.1) (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt h))
          fun i ↦ g (p.2 i)
      else 0 := by rfl

/-- An empty sample has default maximum score `0`. -/
@[simp]
theorem poissonSampleMax_apply_zero (g : α → ℝ) (x : ℕ → α) :
    poissonSampleMax g (0, x) = 0 := by
  simp [poissonSampleMax_apply]

/-- For a nonempty sample of size `n + 1`, the maximum score is the `Finset.sup'` over
`Finset.range (n + 1)`. -/
@[simp]
theorem poissonSampleMax_apply_succ (g : α → ℝ) (n : ℕ) (x : ℕ → α) :
    poissonSampleMax g (n + 1, x) =
      Finset.sup' (Finset.range (n + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
        fun i ↦ g (x i) := by
  simp [poissonSampleMax_apply]

/-- Every active coordinate score is at most `poissonSampleMax`. -/
theorem le_poissonSampleMax (g : α → ℝ) {p : ℕ × (ℕ → α)} {i : ℕ} (hi : i < p.1) :
    g (p.2 i) ≤ poissonSampleMax g p := by
  have hp : 1 ≤ p.1 := Nat.succ_le_of_lt (Nat.zero_le i |>.trans_lt hi)
  rw [poissonSampleMax_apply]
  split_ifs
  exact Finset.le_sup' (fun j ↦ g (p.2 j)) (Finset.mem_range.mpr hi)

/-- A nonempty sample attains `poissonSampleMax` at some active index. -/
theorem exists_lt_eq_poissonSampleMax (g : α → ℝ) {p : ℕ × (ℕ → α)} (hp : 1 ≤ p.1) :
    ∃ i < p.1, g (p.2 i) = poissonSampleMax g p := by
  rw [poissonSampleMax_apply]
  split_ifs
  obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hp)) fun i ↦ g (p.2 i)
  exact ⟨i, Finset.mem_range.mp hi, hmax.symm⟩

/-- `poissonSampleMax g` is measurable whenever `g` is measurable. -/
@[fun_prop]
theorem measurable_poissonSampleMax [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) :
    Measurable (poissonSampleMax g) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  cases n with
  | zero =>
    simpa only [poissonSampleMax_apply_zero] using measurable_const
  | succ n =>
    simp_rw [poissonSampleMax_apply_succ]
    have hm := Finset.measurable_sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
      fun i (_ : i ∈ Finset.range (n + 1)) ↦ hg.comp (measurable_pi_apply i)
    convert hm using 1
    ext x
    simp

/-- The smallest active index `i < p.1` attaining `poissonSampleMax g p`, defaulting to `0` when
`p.1 = 0`. -/
def poissonSampleArgmax (g : α → ℝ) (p : ℕ × (ℕ → α)) : ℕ :=
  sInf {i : ℕ | i < p.1 ∧ g (p.2 i) = poissonSampleMax g p}

/-- Defining equation for `ProbabilityTheory.poissonSampleArgmax`. -/
theorem poissonSampleArgmax_def (g : α → ℝ) :
    poissonSampleArgmax g = fun p : ℕ × (ℕ → α) ↦
      sInf {i : ℕ | i < p.1 ∧ g (p.2 i) = poissonSampleMax g p} := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonSampleArgmax`. -/
theorem poissonSampleArgmax_apply (g : α → ℝ) (p : ℕ × (ℕ → α)) :
    poissonSampleArgmax g p = sInf {i : ℕ | i < p.1 ∧ g (p.2 i) = poissonSampleMax g p} := by rfl

/-- An empty sample has default argmax index `0`. -/
@[simp]
theorem poissonSampleArgmax_apply_zero (g : α → ℝ) (x : ℕ → α) :
    poissonSampleArgmax g (0, x) = 0 := by
  simp [poissonSampleArgmax_apply]

/-- For a nonempty sample, `poissonSampleArgmax g p` is strictly less than `p.1`. -/
theorem poissonSampleArgmax_lt (g : α → ℝ) {p : ℕ × (ℕ → α)} (hp : 1 ≤ p.1) :
    poissonSampleArgmax g p < p.1 := by
  obtain ⟨i, hi, hmax⟩ := exists_lt_eq_poissonSampleMax g hp
  have hne : ({j : ℕ | j < p.1 ∧ g (p.2 j) = poissonSampleMax g p}).Nonempty := ⟨i, hi, hmax⟩
  exact (Nat.sInf_mem hne).1

/-- For a nonempty sample, the score at `poissonSampleArgmax g p` equals `poissonSampleMax g p`. -/
theorem apply_poissonSampleArgmax (g : α → ℝ) {p : ℕ × (ℕ → α)} (hp : 1 ≤ p.1) :
    g (p.2 (poissonSampleArgmax g p)) = poissonSampleMax g p := by
  obtain ⟨i, hi, hmax⟩ := exists_lt_eq_poissonSampleMax g hp
  have hne : ({j : ℕ | j < p.1 ∧ g (p.2 j) = poissonSampleMax g p}).Nonempty := ⟨i, hi, hmax⟩
  exact (Nat.sInf_mem hne).2

/-- Every active index strictly preceding `poissonSampleArgmax g p` has strictly smaller score. -/
theorem lt_poissonSampleMax_of_lt_poissonSampleArgmax (g : α → ℝ) {p : ℕ × (ℕ → α)} {j : ℕ}
    (hj : j < poissonSampleArgmax g p) :
    g (p.2 j) < poissonSampleMax g p := by
  have hp : 1 ≤ p.1 := by
    by_contra h0
    have hp0 : p.1 = 0 := by omega
    rw [poissonSampleArgmax_apply, hp0] at hj
    simp at hj
  have hlt : j < p.1 := hj.trans (poissonSampleArgmax_lt g hp)
  have hle : g (p.2 j) ≤ poissonSampleMax g p := le_poissonSampleMax g hlt
  have hne : g (p.2 j) ≠ poissonSampleMax g p := by
    intro heq
    have hmem : j ∈ {i : ℕ | i < p.1 ∧ g (p.2 i) = poissonSampleMax g p} := ⟨hlt, heq⟩
    exact absurd (Nat.sInf_le hmem) (not_le.mpr hj)
  exact lt_of_le_of_ne hle hne

private theorem poissonSampleArgmax_succ_eq_iff (g : α → ℝ) (n : ℕ) (x : ℕ → α) (k : ℕ) :
    poissonSampleArgmax g (n + 1, x) = k ↔
      k < n + 1 ∧ g (x k) = poissonSampleMax g (n + 1, x) ∧
        ∀ j < k, g (x j) ≠ poissonSampleMax g (n + 1, x) := by
  constructor
  · intro hk
    subst hk
    refine ⟨poissonSampleArgmax_lt g (Nat.succ_le_succ (Nat.zero_le n)), ?_, ?_⟩
    · simpa using apply_poissonSampleArgmax g (p := (n + 1, x)) (Nat.succ_le_succ (Nat.zero_le n))
    · intro j hj
      exact (lt_poissonSampleMax_of_lt_poissonSampleArgmax g hj).ne
  · rintro ⟨hk, hmax, hmin⟩
    have hne : ({i : ℕ | i < n + 1 ∧ g (x i) = poissonSampleMax g (n + 1, x)}).Nonempty :=
      ⟨k, ⟨hk, hmax⟩⟩
    refine le_antisymm (Nat.sInf_le ⟨hk, hmax⟩) ?_
    refine le_csInf hne fun j hj ↦ ?_
    by_contra hlt
    exact hmin j (not_le.mp hlt) hj.2

/-- `poissonSampleArgmax g` is measurable whenever `g` is measurable. -/
@[fun_prop]
theorem measurable_poissonSampleArgmax [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) :
    Measurable (poissonSampleArgmax g) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  cases n with
  | zero =>
    simpa only [poissonSampleArgmax_apply_zero] using measurable_const
  | succ n =>
    refine measurable_to_countable' fun k ↦ ?_
    have hm : Measurable fun x : ℕ → α ↦ poissonSampleMax g (n + 1, x) :=
      (measurable_poissonSampleMax hg).comp (measurable_const.prodMk measurable_id)
    have hpre :
        (fun x : ℕ → α ↦ poissonSampleArgmax g (n + 1, x)) ⁻¹' {k} =
          {x : ℕ → α | k < n + 1 ∧ g (x k) = poissonSampleMax g (n + 1, x) ∧
            ∀ j ∈ Finset.range k, g (x j) ≠ poissonSampleMax g (n + 1, x)} := by
      ext x
      simp [poissonSampleArgmax_succ_eq_iff, Finset.mem_range]
    rw [hpre]
    by_cases hk : k < n + 1
    · simp only [hk, true_and]
      have h1 : MeasurableSet {x : ℕ → α | g (x k) = poissonSampleMax g (n + 1, x)} :=
        measurableSet_eq_fun (hg.comp (measurable_pi_apply k)) hm
      have h2 : MeasurableSet
          {x : ℕ → α | ∀ j ∈ Finset.range k, g (x j) ≠ poissonSampleMax g (n + 1, x)} := by
        have heq :
            {x : ℕ → α | ∀ j ∈ Finset.range k, g (x j) ≠ poissonSampleMax g (n + 1, x)} =
              ⋂ j ∈ Finset.range k, {x : ℕ → α | g (x j) ≠ poissonSampleMax g (n + 1, x)} := by
          ext x
          simp
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range k)) fun j _ ↦
          (measurableSet_eq_fun (hg.comp (measurable_pi_apply j)) hm).compl
      exact h1.inter h2
    · simp [hk]

/-- The residual point measure obtained by removing the first argmax point from the active
Poisson sample, equal to `0` when `p.1 = 0`. -/
def poissonSampleRestMeasure [MeasurableSpace α] (g : α → ℝ) (p : ℕ × (ℕ → α)) : Measure α :=
  ∑ i ∈ (Finset.range p.1).erase (poissonSampleArgmax g p), Measure.dirac (p.2 i)

/-- Defining equation for `ProbabilityTheory.poissonSampleRestMeasure`. -/
theorem poissonSampleRestMeasure_def [MeasurableSpace α] (g : α → ℝ) :
    poissonSampleRestMeasure g = fun p : ℕ × (ℕ → α) ↦
      ∑ i ∈ (Finset.range p.1).erase (poissonSampleArgmax g p), Measure.dirac (p.2 i) := by rfl

/-- Evaluation of `ProbabilityTheory.poissonSampleRestMeasure` on a set. -/
theorem poissonSampleRestMeasure_apply [MeasurableSpace α] (g : α → ℝ) (p : ℕ × (ℕ → α))
    (s : Set α) :
    poissonSampleRestMeasure g p s =
      ∑ i ∈ (Finset.range p.1).erase (poissonSampleArgmax g p), Measure.dirac (p.2 i) s := by
  simp [poissonSampleRestMeasure]

/-- An empty sample has zero residual point measure. -/
@[simp]
theorem poissonSampleRestMeasure_apply_zero [MeasurableSpace α] (g : α → ℝ) (x : ℕ → α) :
    poissonSampleRestMeasure g (0, x) = 0 := by
  simp [poissonSampleRestMeasure]

/-- The total mass of the residual point measure is `p.1 - 1`. -/
@[simp]
theorem poissonSampleRestMeasure_univ [MeasurableSpace α] (g : α → ℝ) (p : ℕ × (ℕ → α)) :
    poissonSampleRestMeasure g p Set.univ = ((p.1 - 1 : ℕ) : ℝ≥0∞) := by
  rw [poissonSampleRestMeasure_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos p.1 with hp0 | hp1
  · simp [hp0]
  · have hmem : poissonSampleArgmax g p ∈ Finset.range p.1 :=
      Finset.mem_range.mpr (poissonSampleArgmax_lt g hp1)
    rw [Finset.card_erase_of_mem hmem, Finset.card_range]

instance isFiniteMeasure_poissonSampleRestMeasure [MeasurableSpace α] (g : α → ℝ)
    (p : ℕ × (ℕ → α)) : IsFiniteMeasure (poissonSampleRestMeasure g p) :=
  ⟨by rw [poissonSampleRestMeasure_univ]; exact ENNReal.natCast_lt_top _⟩

/-- `poissonSampleRestMeasure g` is measurable whenever `g` is measurable. -/
@[fun_prop]
theorem measurable_poissonSampleRestMeasure [MeasurableSpace α] {g : α → ℝ} (hg : Measurable g) :
    Measurable (poissonSampleRestMeasure g) := by
  classical
  refine measurable_from_prod_countable_right fun n ↦ ?_
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hsum : (fun x : ℕ → α ↦ poissonSampleRestMeasure g (n, x) s) =
      fun x : ℕ → α ↦
        ∑ i ∈ Finset.range n,
          if i = poissonSampleArgmax g (n, x) then (0 : ℝ≥0∞) else Measure.dirac (x i) s := by
    funext x
    rw [poissonSampleRestMeasure_apply]
    have hflt : (Finset.range n).filter (fun i ↦ i ≠ poissonSampleArgmax g (n, x)) =
        (Finset.range n).erase (poissonSampleArgmax g (n, x)) := by
      ext i
      simp [and_comm]
    rw [← hflt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i = poissonSampleArgmax g (n, x) <;> simp [h]
  rw [hsum]
  refine Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_
  have harg : Measurable fun x : ℕ → α ↦ poissonSampleArgmax g (n, x) :=
    (measurable_poissonSampleArgmax hg).comp (measurable_const.prodMk measurable_id)
  have hset : MeasurableSet {x : ℕ → α | i = poissonSampleArgmax g (n, x)} :=
    measurableSet_eq_fun measurable_const harg
  exact Measurable.ite hset measurable_const
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_pi_apply i)))

/-- The real-valued conditional probability density of the maximum score `x₀` given that a
rate-`r` Poisson sample is nonempty, where `F` and `f` are the base CDF and PDF. -/
def condMaxScorePDFReal (r : ℝ) (F f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  r * f x₀ * Real.exp (r * (F x₀ - 1)) / (1 - Real.exp (-r))

/-- Defining equation for `ProbabilityTheory.condMaxScorePDFReal`. -/
theorem condMaxScorePDFReal_def (r : ℝ) (F f : ℝ → ℝ) :
    condMaxScorePDFReal r F f = fun x₀ ↦
      r * f x₀ * Real.exp (r * (F x₀ - 1)) / (1 - Real.exp (-r)) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.condMaxScorePDFReal`. -/
@[simp]
theorem condMaxScorePDFReal_apply (r : ℝ) (F f : ℝ → ℝ) (x₀ : ℝ) :
    condMaxScorePDFReal r F f x₀ =
      r * f x₀ * Real.exp (r * (F x₀ - 1)) / (1 - Real.exp (-r)) := by rfl

/-- Nonnegativity of `ProbabilityTheory.condMaxScorePDFReal` for nonnegative rate and density. -/
theorem condMaxScorePDFReal_nonneg {r : ℝ} (hr : 0 ≤ r) (F : ℝ → ℝ) {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : 0 ≤ f x₀) :
    0 ≤ condMaxScorePDFReal r F f x₀ := by
  have hden : 0 ≤ 1 - Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  rw [condMaxScorePDFReal_apply]
  positivity

end Defs

/-! ### Nonempty Event Probability -/

section NonemptyProb

variable {α : Type*} [MeasurableSpace α]

/-- The nonempty Poisson sample event `{p | 1 ≤ p.1}` has probability `1 - exp (-r)`. -/
theorem measure_poissonSampleNonempty (Q : Measure α) [IsProbabilityMeasure Q] (r : ℝ≥0) :
    ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) poissonSampleNonempty =
      ENNReal.ofReal (1 - Real.exp (-(r : ℝ))) := by
  have hprod : (poissonSampleNonempty : Set (ℕ × (ℕ → α))) = ({0} : Set ℕ)ᶜ ×ˢ Set.univ := by
    ext p
    simp [poissonSampleNonempty, Nat.one_le_iff_ne_zero]
  rw [hprod, Measure.prod_prod, measure_univ, mul_one,
    prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

/-- When `0 < r`, the nonempty Poisson sample event has strictly positive probability. -/
theorem poissonSampleNonempty_prob_pos (Q : Measure α) [IsProbabilityMeasure Q]
    {r : ℝ≥0} (hr : 0 < r) :
    0 < ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) poissonSampleNonempty := by
  rw [measure_poissonSampleNonempty, ENNReal.ofReal_pos]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))

end NonemptyProb

/-! ### Master Joint Disintegration Identity -/

section Disintegration

variable {α : Type*} [MeasurableSpace α]

private def finSampleMax (g : α → ℝ) {n : ℕ} (u : Fin (n + 1) → α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ g (u i)

private def finSampleArgmaxNat (g : α → ℝ) {n : ℕ} (u : Fin (n + 1) → α) : ℕ :=
  sInf {i : ℕ | ∃ hi : i < n + 1, g (u ⟨i, hi⟩) = finSampleMax g u}

private def finSampleRest (g : α → ℝ) {n : ℕ} (u : Fin (n + 1) → α) : Measure α :=
  ∑ i : Fin (n + 1), if (i : ℕ) = finSampleArgmaxNat g u then 0 else Measure.dirac (u i)

omit [MeasurableSpace α] in
private theorem poissonSampleMax_succ_eq_finSampleMax (g : α → ℝ) (n : ℕ) (x : ℕ → α) :
    poissonSampleMax g (n + 1, x) = finSampleMax g (fun i : Fin (n + 1) ↦ x i) := by
  rw [poissonSampleMax_apply_succ, finSampleMax]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun i hi ↦ ?_
    exact Finset.le_sup' (f := fun j : Fin (n + 1) ↦ g (x j))
      (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact Finset.le_sup' (f := fun j : ℕ ↦ g (x j)) (Finset.mem_range.mpr i.isLt)

omit [MeasurableSpace α] in
private theorem poissonSampleArgmax_succ_eq_finSampleArgmaxNat (g : α → ℝ) (n : ℕ) (x : ℕ → α) :
    poissonSampleArgmax g (n + 1, x) = finSampleArgmaxNat g (fun i : Fin (n + 1) ↦ x i) := by
  rw [poissonSampleArgmax_apply, finSampleArgmaxNat, poissonSampleMax_succ_eq_finSampleMax]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hi, h⟩ ↦ ⟨hi, h⟩, fun ⟨hi, h⟩ ↦ ⟨hi, h⟩⟩

private theorem poissonSampleRestMeasure_succ_eq_finSampleRest (g : α → ℝ) (n : ℕ) (x : ℕ → α) :
    poissonSampleRestMeasure g (n + 1, x) = finSampleRest g (fun i : Fin (n + 1) ↦ x i) := by
  classical
  ext s hs
  rw [poissonSampleRestMeasure_apply, finSampleRest]
  simp only [sum_apply]
  have hflt : (Finset.range (n + 1)).filter (fun i ↦ i ≠ poissonSampleArgmax g (n + 1, x)) =
      (Finset.range (n + 1)).erase (poissonSampleArgmax g (n + 1, x)) := by
    ext i
    simp [and_comm]
  rw [← hflt, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦
    if i ≠ poissonSampleArgmax g (n + 1, x) then Measure.dirac (x i) s else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [poissonSampleArgmax_succ_eq_finSampleArgmaxNat]
  by_cases h : (i : ℕ) = finSampleArgmaxNat g (fun j : Fin (n + 1) ↦ x j) <;> simp [h]

private theorem measurable_finSampleMax {g : α → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (finSampleMax g (n := n)) := by
  have hm := Finset.measurable_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
    fun i (_ : i ∈ Finset.univ) ↦ hg.comp (measurable_pi_apply i)
  convert hm using 1
  ext u
  simp [finSampleMax]

private theorem measurable_finSampleArgmaxNat {g : α → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (finSampleArgmaxNat g (n := n)) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hm := measurable_finSampleMax hg n
  by_cases hk : k < n + 1
  · have hpre : (finSampleArgmaxNat g (n := n)) ⁻¹' {k} =
        {u : Fin (n + 1) → α | g (u ⟨k, hk⟩) = finSampleMax g u ∧
          ∀ j ∈ Finset.range k,
            ∃ hj : j < n + 1, g (u ⟨j, hj⟩) ≠ finSampleMax g u} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, finSampleArgmaxNat,
        Finset.mem_range]
      set S : Set ℕ := {i : ℕ | ∃ hi : i < n + 1, g (u ⟨i, hi⟩) = finSampleMax g u}
      have hne : S.Nonempty := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
          fun i ↦ g (u i)
        exact ⟨i.1, i.isLt, hi.symm⟩
      constructor
      · intro heq
        have hmem : k ∈ S := heq ▸ Nat.sInf_mem hne
        refine ⟨hmem.2, fun j hj ↦ ⟨hj.trans hk, fun hjeq ↦ ?_⟩⟩
        have hjm : j ∈ S := ⟨hj.trans hk, hjeq⟩
        exact absurd (Nat.sInf_le hjm) (not_le.mpr (heq ▸ hj))
      · rintro ⟨hmax, hmin⟩
        refine le_antisymm (Nat.sInf_le ⟨hk, hmax⟩) (le_csInf hne fun j hj ↦ ?_)
        by_contra hlt
        obtain ⟨_, hjne⟩ := hmin j (not_le.mp hlt)
        exact hjne hj.2
    rw [hpre]
    have h1 : MeasurableSet {u : Fin (n + 1) → α | g (u ⟨k, hk⟩) = finSampleMax g u} :=
      measurableSet_eq_fun (hg.comp (measurable_pi_apply _)) hm
    have h2 : MeasurableSet {u : Fin (n + 1) → α |
        ∀ j ∈ Finset.range k, ∃ hj : j < n + 1, g (u ⟨j, hj⟩) ≠ finSampleMax g u} := by
      have heq' : {u : Fin (n + 1) → α |
          ∀ j ∈ Finset.range k, ∃ hj : j < n + 1, g (u ⟨j, hj⟩) ≠ finSampleMax g u} =
          ⋂ j : {j : ℕ // j ∈ Finset.range k},
            {u : Fin (n + 1) → α |
              g (u ⟨j.1, (Finset.mem_range.mp j.2).trans hk⟩) ≠ finSampleMax g u} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Subtype.forall]
        constructor
        · intro h j hj
          exact (h j hj).2
        · intro h j hj
          exact ⟨hj.trans hk, h j hj⟩
      rw [heq']
      exact MeasurableSet.iInter fun j ↦
        (measurableSet_eq_fun (hg.comp (measurable_pi_apply _)) hm).compl
    exact h1.inter h2
  · have hpre : (finSampleArgmaxNat g (n := n)) ⁻¹' {k} = ∅ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        finSampleArgmaxNat]
      intro heq
      have hne : ({i : ℕ | ∃ hi : i < n + 1, g (u ⟨i, hi⟩) = finSampleMax g u}).Nonempty := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (n + 1)))
          fun i ↦ g (u i)
        exact ⟨i.1, i.isLt, hi.symm⟩
      have hmem := Nat.sInf_mem hne
      rw [heq] at hmem
      exact hk hmem.1
    rw [hpre]
    exact MeasurableSet.empty

private theorem measurable_finSampleRest {g : α → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (finSampleRest g (n := n)) := by
  classical
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hsum : (fun u : Fin (n + 1) → α ↦ finSampleRest g u s) =
      fun u ↦ ∑ i : Fin (n + 1),
        if (i : ℕ) = finSampleArgmaxNat g u then (0 : ℝ≥0∞) else Measure.dirac (u i) s := by
    funext u
    simp only [finSampleRest, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : (i : ℕ) = finSampleArgmaxNat g u <;> simp [h]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hset : MeasurableSet {u : Fin (n + 1) → α | (i : ℕ) = finSampleArgmaxNat g u} :=
    measurableSet_eq_fun measurable_const (measurable_finSampleArgmaxNat hg n)
  exact Measurable.ite hset measurable_const
    ((Measure.measurable_coe hs).comp (Measure.measurable_dirac.comp (measurable_pi_apply i)))

private def maxAtIdx (g : α → ℝ) {n : ℕ} (k : Fin (n + 1)) : Set (Fin (n + 1) → α) :=
  {u | ∀ j : Fin (n + 1), j ≠ k → g (u j) < g (u k)}

private theorem measurableSet_maxAtIdx {g : α → ℝ} (hg : Measurable g) {n : ℕ}
    (k : Fin (n + 1)) : MeasurableSet (maxAtIdx g k) := by
  have heq : maxAtIdx g k = ⋂ j : {j : Fin (n + 1) // j ≠ k},
      {u : Fin (n + 1) → α | g (u j.1) < g (u k)} := by
    ext u
    simp [maxAtIdx]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_lt (hg.comp (measurable_pi_apply j.1)) (hg.comp (measurable_pi_apply k))

omit [MeasurableSpace α] in
private theorem pairwise_disjoint_maxAtIdx (g : α → ℝ) (n : ℕ) :
    Pairwise (Disjoint on maxAtIdx g (n := n)) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu₁ hu₂
  exact lt_asymm (hu₁ k₂ hne.symm) (hu₂ k₁ hne)

private theorem ae_pairwise_ne_pi (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ Q), Pairwise fun i j : Fin n ↦ g (u i) ≠ g (u j) := by
  have hall : ∀ i j : Fin n,
      ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ Q), i ≠ j → g (u i) ≠ g (u j) := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hij hne
    · have hpi : (Measure.infinitePi fun _ : ℕ ↦ Q).map
          (fun x : ℕ → α ↦ fun k : Fin n ↦ x (k : ℕ)) =
          Measure.pi fun _ : Fin n ↦ Q := by
        have h := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ n
        simpa using h
      have hinf : (Measure.infinitePi fun _ : ℕ ↦ Q).map (fun x m ↦ g (x m)) =
          Measure.infinitePi fun _ : ℕ ↦ Q.map g :=
        Measure.infinitePi_map_pi (fun _ : ℕ ↦ Q) fun _ ↦ hg
      have hae_g : ∀ᵐ y ∂(Measure.infinitePi fun _ : ℕ ↦ Q.map g),
          y (i : ℕ) ≠ y (j : ℕ) :=
        ae_eval_ne_eval_infinitePi (fun _ : ℕ ↦ Q.map g) (Fin.val_injective.ne hij)
      have hae_x : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
          g (x (i : ℕ)) ≠ g (x (j : ℕ)) := by
        have hmeas : Measurable (fun (x : ℕ → α) (m : ℕ) ↦ g (x m)) :=
          Measurable.of_eval fun m ↦ hg.comp (measurable_pi_apply m)
        have hset : MeasurableSet {y : ℕ → ℝ | y (i : ℕ) ≠ y (j : ℕ)} :=
          (measurableSet_eq_fun (measurable_pi_apply (i : ℕ))
            (measurable_pi_apply (j : ℕ))).compl
        rw [← hinf, ae_map_iff hmeas.aemeasurable hset] at hae_g
        exact hae_g
      have hproj : Measurable (fun (x : ℕ → α) (k : Fin n) ↦ x (k : ℕ)) :=
        Measurable.of_eval fun k ↦ measurable_pi_apply (k : ℕ)
      have hset : MeasurableSet {u : Fin n → α | g (u i) ≠ g (u j)} :=
        (measurableSet_eq_fun (hg.comp (measurable_pi_apply i))
          (hg.comp (measurable_pi_apply j))).compl
      have hae_u : ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ Q), g (u i) ≠ g (u j) := by
        rw [← hpi, ae_map_iff hproj.aemeasurable hset]
        exact hae_x
      filter_upwards [hae_u] with u hu _
      exact hu
  simpa only [Pairwise, ae_all_iff] using hall

omit [MeasurableSpace α] in
private theorem finSampleMax_eq_of_mem_maxAtIdx {g : α → ℝ} {n : ℕ} {k : Fin (n + 1)}
    {u : Fin (n + 1) → α} (hu : u ∈ maxAtIdx g k) :
    finSampleMax g u = g (u k) := by
  refine le_antisymm ?_ (Finset.le_sup' (f := fun i ↦ g (u i)) (Finset.mem_univ k))
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  by_cases hj : j = k
  · rw [hj]
  · exact (hu j hj).le

omit [MeasurableSpace α] in
private theorem finSampleArgmaxNat_eq_of_mem_maxAtIdx {g : α → ℝ} {n : ℕ} {k : Fin (n + 1)}
    {u : Fin (n + 1) → α} (hu : u ∈ maxAtIdx g k) :
    finSampleArgmaxNat g u = (k : ℕ) := by
  have hmax : finSampleMax g u = g (u k) := finSampleMax_eq_of_mem_maxAtIdx hu
  have hset : {i : ℕ | ∃ hi : i < n + 1, g (u ⟨i, hi⟩) = finSampleMax g u} = {(k : ℕ)} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hmax]
    constructor
    · rintro ⟨hi, heq⟩
      by_contra hne
      have hne' : (⟨i, hi⟩ : Fin (n + 1)) ≠ k := fun h ↦ hne (congrArg Fin.val h)
      exact (hu ⟨i, hi⟩ hne').ne heq
    · intro heq
      subst heq
      exact ⟨k.isLt, rfl⟩
  rw [finSampleArgmaxNat, hset, csInf_singleton]

private theorem finSampleRest_eq_of_mem_maxAtIdx {g : α → ℝ} {n : ℕ} {k : Fin (n + 1)}
    {u : Fin (n + 1) → α} (hu : u ∈ maxAtIdx g k) :
    finSampleRest g u = ∑ j : Fin n, Measure.dirac (u (k.succAbove j)) := by
  rw [finSampleRest, finSampleArgmaxNat_eq_of_mem_maxAtIdx hu,
    Fin.sum_univ_succAbove _ k, ite_eq_left rfl, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : ((k.succAbove j : Fin (n + 1)) : ℕ) ≠ (k : ℕ) :=
    Fin.val_injective.ne (Fin.succAbove_ne k j)
  rw [ite_eq_right hne]

private theorem preimage_Iio_ae_eq_Iic (Q : Measure α) {g : α → ℝ} (hg : Measurable g)
    [NullSingletonClass (Q.map g)] (x₀ : ℝ) :
    g ⁻¹' Set.Iio x₀ =ᵐ[Q] g ⁻¹' Set.Iic x₀ := by
  have hnull : Q (g ⁻¹' {x₀}) = 0 := by
    rw [← Measure.map_apply hg (measurableSet_singleton x₀), measure_singleton]
  have hdiff : g ⁻¹' Set.Iic x₀ \ g ⁻¹' Set.Iio x₀ = g ⁻¹' {x₀} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Iic, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hle, hnotlt⟩
      exact le_antisymm hle (not_lt.mp hnotlt)
    · intro heq
      rw [heq]
      exact ⟨le_rfl, lt_irrefl _⟩
  have hdiff2 : g ⁻¹' Set.Iio x₀ \ g ⁻¹' Set.Iic x₀ = ∅ :=
    Set.sdiff_eq_empty.mpr (Set.preimage_mono Set.Iio_subset_Iic_self)
  exact (ae_eq_set.mpr ⟨by rw [hdiff2, measure_empty], by rw [hdiff, hnull]⟩)

private theorem restrict_preimage_Iio_eq_Iic (Q : Measure α) {g : α → ℝ} (hg : Measurable g)
    [NullSingletonClass (Q.map g)] (x₀ : ℝ) :
    Q.restrict (g ⁻¹' Set.Iio x₀) = Q.restrict (g ⁻¹' Set.Iic x₀) :=
  Measure.restrict_congr_set (preimage_Iio_ae_eq_Iic Q hg x₀)

private theorem measure_preimage_Iio_eq_Iic (Q : Measure α) {g : α → ℝ} (hg : Measurable g)
    [NullSingletonClass (Q.map g)] (x₀ : ℝ) :
    Q (g ⁻¹' Set.Iio x₀) = Q (g ⁻¹' Set.Iic x₀) :=
  measure_congr (preimage_Iio_ae_eq_Iic Q hg x₀)

private theorem pi_cond_eq_smul_restrict (Q : Measure α) [IsProbabilityMeasure Q]
    {S : Set α} (hS : MeasurableSet S) (hQ₀ : Q S ≠ 0) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond Q S) =
      ((Q S)⁻¹ ^ n) •
        (Measure.pi fun _ : Fin n ↦ Q).restrict (Set.univ.pi fun _ : Fin n ↦ S) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQ₀
  refine Measure.pi_eq fun t ht ↦ ?_
  have hrec : (Set.univ.pi t) ∩ (Set.univ.pi fun _ : Fin n ↦ S) =
      Set.univ.pi fun i ↦ S ∩ t i := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_const, and_comm]
    exact forall_and.symm
  rw [smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi ht), hrec, Measure.pi_pi]
  simp_rw [ProbabilityTheory.cond_apply hS, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem isProbabilityMeasure_finitePoissonLaw_cond (Q : Measure α)
    [IsProbabilityMeasure Q] (r : ℝ≥0) (S : Set α) :
    IsProbabilityMeasure (finitePoissonLaw (r * (Q S).toNNReal) (ProbabilityTheory.cond Q S)) := by
  by_cases hS0 : Q S = 0
  · simp only [hS0, ENNReal.toNNReal_zero, mul_zero, finitePoissonLaw_zero]
    infer_instance
  · have : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hS0
    infer_instance

private theorem lintegral_fin_series_eq_finitePoissonLaw (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) (r : ℝ≥0) {G : ℝ → Measure α → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) (y : α) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) *
        ∫⁻ z : Fin n → α,
          (∏ j : Fin n, (g ⁻¹' Set.Iic (g y)).indicator (1 : α → ℝ≥0∞) (z j)) *
            G (g y) (∑ j : Fin n, Measure.dirac (z j))
          ∂(Measure.pi fun _ : Fin n ↦ Q)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) * ((Q.map g (Set.Iic (g y))).toReal - 1))) *
        ∫⁻ η, G (g y) η
          ∂finitePoissonLaw (r * (Q.map g (Set.Iic (g y))).toNNReal)
            (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic (g y))) := by
  set S : Set α := g ⁻¹' Set.Iic (g y)
  have hS : MeasurableSet S := hg measurableSet_Iic
  have hmapS : Q.map g (Set.Iic (g y)) = Q S := Measure.map_apply hg measurableSet_Iic
  rw [hmapS]
  have hGc : Measurable (G (g y)) := hG.comp (measurable_const.prodMk measurable_id)
  have hsum_dirac (n : ℕ) : Measurable fun z : Fin n → α ↦ ∑ j : Fin n, Measure.dirac (z j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      Measure.measurable_dirac.comp (measurable_pi_apply j)
  by_cases hQ0 : Q S = 0
  · have hRHS :
        ENNReal.ofReal (Real.exp ((r : ℝ) * ((Q S).toReal - 1))) *
            ∫⁻ η, G (g y) η
              ∂finitePoissonLaw (r * (Q S).toNNReal) (ProbabilityTheory.cond Q S) =
          ENNReal.ofReal (Real.exp (-(r : ℝ))) * G (g y) 0 := by
      simp [hQ0, lintegral_dirac' _ hGc]
    rw [hRHS]
    have hzero (m : ℕ) :
        ∫⁻ z : Fin (m + 1) → α,
          (∏ j : Fin (m + 1), S.indicator (1 : α → ℝ≥0∞) (z j)) *
            G (g y) (∑ j : Fin (m + 1), Measure.dirac (z j))
          ∂(Measure.pi fun _ : Fin (m + 1) ↦ Q) = 0 := by
      have hae : ∀ᵐ z ∂(Measure.pi fun _ : Fin (m + 1) ↦ Q), z 0 ∉ S := by
        rw [ae_iff]
        have hpre : {z : Fin (m + 1) → α | ¬ z 0 ∉ S} =
            Set.univ.pi fun j : Fin (m + 1) ↦ if j = 0 then S else Set.univ := by
          ext z
          simp [Set.mem_pi]
        rw [hpre, Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1)))]
        simp [hQ0]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hae] with z hz
      have hprod0 : (∏ j : Fin (m + 1), S.indicator (1 : α → ℝ≥0∞) (z j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (Set.indicator_of_notMem hz _)
      simp [hprod0]
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    have h0 :
        ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / (Nat.factorial 0 : ℝ)) *
            ∫⁻ z : Fin 0 → α,
              (∏ j : Fin 0, S.indicator (1 : α → ℝ≥0∞) (z j)) *
                G (g y) (∑ j : Fin 0, Measure.dirac (z j))
              ∂(Measure.pi fun _ : Fin 0 ↦ Q) =
          ENNReal.ofReal (Real.exp (-(r : ℝ))) * G (g y) 0 := by
      simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.sum_empty,
        lintegral_const, measure_univ]
    have htail :
        (∑' m : ℕ,
          ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (m + 1) /
              (Nat.factorial (m + 1) : ℝ)) *
            ∫⁻ z : Fin (m + 1) → α,
              (∏ j : Fin (m + 1), S.indicator (1 : α → ℝ≥0∞) (z j)) *
                G (g y) (∑ j : Fin (m + 1), Measure.dirac (z j))
              ∂(Measure.pi fun _ : Fin (m + 1) ↦ Q)) = 0 := by
      simp only [hzero, mul_zero, tsum_zero]
    rw [h0, htail, add_zero]
  · have : IsProbabilityMeasure (ProbabilityTheory.cond Q S) := cond_isProbabilityMeasure hQ0
    have hQne_top : Q S ≠ ⊤ := measure_ne_top Q S
    have hq_coe : ((Q S).toNNReal : ℝ≥0∞) = Q S := ENNReal.coe_toNNReal hQne_top
    have hq_real : ((Q S).toNNReal : ℝ) = (Q S).toReal := rfl
    rw [lintegral_finitePoissonLaw _ _ hGc, lintegral_countable']
    simp_rw [poissonMeasure_singleton, mul_comm _ (ENNReal.ofReal _)]
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hpref :
        ∫⁻ x : ℕ → α, G (g y) (∑ i ∈ Finset.range n, Measure.dirac (x i))
          ∂Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.cond Q S) =
          ∫⁻ z : Fin n → α, G (g y) (∑ j : Fin n, Measure.dirac (z j))
            ∂Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond Q S) := by
      have hmap := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const
        ⟨ProbabilityTheory.cond Q S, inferInstance⟩ n
      dsimp only [ProbabilityMeasure.coe_mk] at hmap
      have hmeas_sum : Measurable fun z : Fin n → α ↦
          G (g y) (∑ j : Fin n, Measure.dirac (z j)) :=
        hGc.comp (hsum_dirac n)
      have hproj : Measurable (fun (x : ℕ → α) (i : Fin n) ↦ x (i : ℕ)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
      rw [← hmap, lintegral_map hmeas_sum hproj]
      refine lintegral_congr fun x ↦ ?_
      congr 1
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ Measure.dirac (x i)) n).symm
    rw [hpref, pi_cond_eq_smul_restrict Q hS hQ0 n, lintegral_smul_measure, smul_eq_mul,
      ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hS)]
    have hind : ∀ z : Fin n → α,
        (Set.univ.pi fun _ : Fin n ↦ S).indicator
          (fun z ↦ G (g y) (∑ j : Fin n, Measure.dirac (z j))) z =
          (∏ j : Fin n, S.indicator (1 : α → ℝ≥0∞) (z j)) *
            G (g y) (∑ j : Fin n, Measure.dirac (z j)) := by
      intro z
      by_cases hz : z ∈ Set.univ.pi fun _ : Fin n ↦ S
      · have hz' : ∀ j : Fin n, z j ∈ S := fun j ↦ hz j (Set.mem_univ j)
        rw [Set.indicator_of_mem hz, Finset.prod_eq_one, one_mul]
        intro j _
        exact Set.indicator_of_mem (hz' j) _
      · rw [Set.indicator_of_notMem hz]
        simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hz
        obtain ⟨j, hj⟩ := hz
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _), zero_mul]
    rw [lintegral_congr hind, ← mul_assoc, ← mul_assoc]
    congr 1
    have hexp_eq : Real.exp ((r : ℝ) * ((Q S).toReal - 1)) *
        (Real.exp (-((r * (Q S).toNNReal : ℝ≥0) : ℝ)) *
          ((r * (Q S).toNNReal : ℝ≥0) : ℝ) ^ n / (Nat.factorial n : ℝ)) =
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * (Q S).toReal ^ n := by
      rw [NNReal.coe_mul, hq_real, mul_pow]
      calc
        Real.exp ((r : ℝ) * ((Q S).toReal - 1)) *
            (Real.exp (-((r : ℝ) * (Q S).toReal)) * ((r : ℝ) ^ n * (Q S).toReal ^ n) /
              (Nat.factorial n : ℝ))
          = (Real.exp ((r : ℝ) * ((Q S).toReal - 1)) * Real.exp (-((r : ℝ) * (Q S).toReal))) *
              ((r : ℝ) ^ n / (Nat.factorial n : ℝ) * (Q S).toReal ^ n) := by ring
        _ = Real.exp (-(r : ℝ)) * ((r : ℝ) ^ n / (Nat.factorial n : ℝ) * (Q S).toReal ^ n) := by
            rw [← Real.exp_add]
            congr 2
            ring
        _ = (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * (Q S).toReal ^ n := by
            ring
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hexp_eq,
      ENNReal.ofReal_mul (by positivity), mul_assoc, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hQne_top, ← _root_.mul_pow,
      ENNReal.mul_inv_cancel hQ0 hQne_top, one_pow, mul_one]

/-- **Master joint disintegration identity.** Integrating any jointly measurable functional `G` of
`(poissonSampleMax g p, poissonSampleRestMeasure g p)` over the nonempty sample event factors
into an integral over the maximizing point `y` (drawn from `Q`) and the residual configuration `η`
(drawn from an independent finite Poisson process `finitePoissonLaw (r * F (g y)) (Q[| g ≤ g y])`
supported strictly below `g y`). -/
theorem lintegral_poissonSampleNonempty_max_and_rest (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] (r : ℝ≥0)
    {G : ℝ → Measure α → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ p in poissonSampleNonempty,
        G (poissonSampleMax g p) (poissonSampleRestMeasure g p)
        ∂((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)) =
      (r : ℝ≥0∞) * ∫⁻ y : α,
        ENNReal.ofReal (Real.exp ((r : ℝ) * ((Q.map g (Set.Iic (g y))).toReal - 1))) *
          ∫⁻ η, G (g y) η
            ∂finitePoissonLaw (r * (Q.map g (Set.Iic (g y))).toNNReal)
              (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic (g y))) ∂Q := by
  let μinf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ Q
  let P : Measure (ℕ × (ℕ → α)) := (poissonMeasure r).prod μinf
  have hmG : Measurable fun p : ℕ × (ℕ → α) ↦
      G (poissonSampleMax g p) (poissonSampleRestMeasure g p) :=
    hG.comp ((measurable_poissonSampleMax hg).prodMk (measurable_poissonSampleRestMeasure hg))
  rw [← lintegral_indicator measurableSet_poissonSampleNonempty,
    lintegral_prod _ (hmG.indicator measurableSet_poissonSampleNonempty).aemeasurable,
    lintegral_countable']
  simp_rw [poissonMeasure_singleton]
  rw [tsum_congr fun n ↦ mul_comm _ _]
  have hzero_term :
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / (Nat.factorial 0 : ℝ)) *
          ∫⁻ x : ℕ → α, poissonSampleNonempty.indicator
            (fun p ↦ G (poissonSampleMax g p) (poissonSampleRestMeasure g p)) (0, x) ∂μinf =
        0 := by
    have hind0 : ∀ x : ℕ → α,
        poissonSampleNonempty.indicator
          (fun p ↦ G (poissonSampleMax g p) (poissonSampleRestMeasure g p)) (0, x) = 0 := by
      intro x
      exact Set.indicator_of_notMem (by simp [poissonSampleNonempty]) _
    simp only [hind0, lintegral_zero, mul_zero]
  rw [tsum_eq_zero_add' CompleteLattice.summable, hzero_term, zero_add]
  have hstep (n : ℕ) :
      ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) *
          ∫⁻ x : ℕ → α, poissonSampleNonempty.indicator
            (fun p ↦ G (poissonSampleMax g p) (poissonSampleRestMeasure g p)) (n + 1, x) ∂μinf =
        (r : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) *
          ∫⁻ y : α, ∫⁻ z : Fin n → α,
            (∏ j : Fin n, (g ⁻¹' Set.Iic (g y)).indicator (1 : α → ℝ≥0∞) (z j)) *
              G (g y) (∑ j : Fin n, Measure.dirac (z j))
            ∂(Measure.pi fun _ : Fin n ↦ Q) ∂Q) := by
    have hind_succ : ∀ x : ℕ → α,
        poissonSampleNonempty.indicator
          (fun p ↦ G (poissonSampleMax g p) (poissonSampleRestMeasure g p)) (n + 1, x) =
          G (finSampleMax g (fun i : Fin (n + 1) ↦ x i))
            (finSampleRest g (fun i : Fin (n + 1) ↦ x i)) := by
      intro x
      rw [Set.indicator_of_mem (by simp [poissonSampleNonempty]),
        poissonSampleMax_succ_eq_finSampleMax, poissonSampleRestMeasure_succ_eq_finSampleRest]
    rw [lintegral_congr hind_succ]
    have hfin_meas :
        Measurable fun u : Fin (n + 1) → α ↦ G (finSampleMax g u) (finSampleRest g u) :=
      hG.comp ((measurable_finSampleMax hg n).prodMk (measurable_finSampleRest hg n))
    have hproj : Measurable (fun (x : ℕ → α) (i : Fin (n + 1)) ↦ x (i : ℕ)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
    have hmap := TauCeti.MeasureTheory.map_prefixProj_infinitePi_const ⟨Q, inferInstance⟩ (n + 1)
    dsimp only [ProbabilityMeasure.coe_mk] at hmap
    have hpref :
        ∫⁻ x : ℕ → α,
            G (finSampleMax g (fun i : Fin (n + 1) ↦ x (i : ℕ)))
              (finSampleRest g (fun i : Fin (n + 1) ↦ x (i : ℕ))) ∂μinf =
          ∫⁻ u : Fin (n + 1) → α, G (finSampleMax g u) (finSampleRest g u)
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ Q) := by
      rw [← hmap, lintegral_map hfin_meas hproj]
    rw [hpref]
    have hae_cover :
        (fun u : Fin (n + 1) → α ↦ G (finSampleMax g u) (finSampleRest g u)) =ᵐ[
          Measure.pi fun _ : Fin (n + 1) ↦ Q]
          fun u ↦ ∑ k : Fin (n + 1),
            (maxAtIdx g k).indicator
              (fun u ↦ G (g (u k)) (∑ j : Fin n, Measure.dirac (u (k.succAbove j)))) u := by
      filter_upwards [ae_pairwise_ne_pi Q hg (n + 1)] with u hu
      obtain ⟨k₀, _, hk₀max⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty (α := Fin (n + 1))) fun i ↦ g (u i)
      have hmem : u ∈ maxAtIdx g k₀ := by
        intro j hj
        exact lt_of_le_of_ne (hk₀max ▸ Finset.le_sup' (f := fun i ↦ g (u i)) (Finset.mem_univ j))
          (hu hj)
      rw [Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hmem, finSampleMax_eq_of_mem_maxAtIdx hmem,
          finSampleRest_eq_of_mem_maxAtIdx hmem]
      · intro k _ hkne
        have hnot : u ∉ maxAtIdx g k := fun hk ↦
          Set.disjoint_left.mp (pairwise_disjoint_maxAtIdx g n hkne.symm) hmem hk
        exact Set.indicator_of_notMem hnot _
      · intro hk0
        exact absurd (Finset.mem_univ k₀) hk0
    rw [lintegral_congr_ae hae_cover, lintegral_finsetSum]
    swap
    · intro k _
      have hmk : Measurable fun u : Fin (n + 1) → α ↦
          G (g (u k)) (∑ j : Fin n, Measure.dirac (u (k.succAbove j))) :=
        hG.comp ((hg.comp (measurable_pi_apply k)).prodMk
          (Finset.measurable_sum Finset.univ fun j _ ↦
            Measure.measurable_dirac.comp (measurable_pi_apply (k.succAbove j))))
      exact hmk.indicator (measurableSet_maxAtIdx hg k)
    have hterm (k : Fin (n + 1)) :
        ∫⁻ u : Fin (n + 1) → α,
            (maxAtIdx g k).indicator
              (fun u ↦ G (g (u k)) (∑ j : Fin n, Measure.dirac (u (k.succAbove j)))) u
            ∂(Measure.pi fun _ : Fin (n + 1) ↦ Q) =
          ∫⁻ y : α, ∫⁻ z : Fin n → α,
            (∏ j : Fin n, (g ⁻¹' Set.Iic (g y)).indicator (1 : α → ℝ≥0∞) (z j)) *
              G (g y) (∑ j : Fin n, Measure.dirac (z j))
            ∂(Measure.pi fun _ : Fin n ↦ Q) ∂Q := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) k
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ Q) k
      let Φ : α × (Fin n → α) → ℝ≥0∞ := fun p ↦
        (∏ j : Fin n, (g ⁻¹' Set.Iio (g p.1)).indicator (1 : α → ℝ≥0∞) (p.2 j)) *
          G (g p.1) (∑ j : Fin n, Measure.dirac (p.2 j))
      have hΦ_meas : Measurable Φ := by
        have hind_m : Measurable fun p : α × (Fin n → α) ↦
            ∏ j : Fin n, (g ⁻¹' Set.Iio (g p.1)).indicator (1 : α → ℝ≥0∞) (p.2 j) := by
          refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
          have hset : MeasurableSet {p : α × (Fin n → α) | g (p.2 j) < g p.1} :=
            measurableSet_lt (hg.comp ((measurable_pi_apply j).comp measurable_snd))
              (hg.comp measurable_fst)
          have hind_eq : (fun p : α × (Fin n → α) ↦
              (g ⁻¹' Set.Iio (g p.1)).indicator (1 : α → ℝ≥0∞) (p.2 j)) =
              {p : α × (Fin n → α) | g (p.2 j) < g p.1}.indicator 1 := by
            ext p
            by_cases hp : g (p.2 j) < g p.1 <;> simp [hp]
          rw [hind_eq]
          exact measurable_one.indicator hset
        have hsum_m : Measurable fun p : α × (Fin n → α) ↦
            ∑ j : Fin n, Measure.dirac (p.2 j) :=
          Finset.measurable_sum Finset.univ fun j _ ↦
            Measure.measurable_dirac.comp
              ((measurable_pi_apply j : Measurable fun z : Fin n → α ↦ z j).comp measurable_snd)
        have hG_m : Measurable fun p : α × (Fin n → α) ↦
            G (g p.1) (∑ j : Fin n, Measure.dirac (p.2 j)) :=
          hG.comp ((hg.comp measurable_fst).prodMk hsum_m)
        exact hind_m.mul hG_m
      have hcomp_eq : ∀ u : Fin (n + 1) → α,
          (maxAtIdx g k).indicator
            (fun u ↦ G (g (u k)) (∑ j : Fin n, Measure.dirac (u (k.succAbove j)))) u =
            Φ (e u) := by
        intro u
        have heu : e u = (u k, fun j ↦ u (k.succAbove j)) := rfl
        have hmem_iff : u ∈ maxAtIdx g k ↔ ∀ j : Fin n, g (u (k.succAbove j)) < g (u k) := by
          constructor
          · intro hu j
            exact hu (k.succAbove j) (Fin.succAbove_ne k j)
          · intro hlt j hj
            obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
            exact hlt j'
        by_cases hu : u ∈ maxAtIdx g k
        · have hlt := hmem_iff.mp hu
          rw [Set.indicator_of_mem hu, heu]
          simp only [Φ]
          rw [Finset.prod_eq_one, one_mul]
          intro j _
          exact Set.indicator_of_mem (hlt j) _
        · have hnot : ∃ j : Fin n, ¬ g (u (k.succAbove j)) < g (u k) := by
            by_contra hall
            push Not at hall
            exact hu (hmem_iff.mpr hall)
          obtain ⟨j, hj⟩ := hnot
          rw [Set.indicator_of_notMem hu, heu]
          simp only [Φ]
          have hzero_j : (g ⁻¹' Set.Iio (g (u k))).indicator (1 : α → ℝ≥0∞)
              (u (k.succAbove j)) = 0 :=
            Set.indicator_of_notMem hj _
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero_j, zero_mul]
      rw [lintegral_congr hcomp_eq]
      dsimp only [e]
      rw [hmp.lintegral_comp hΦ_meas, lintegral_prod _ hΦ_meas.aemeasurable]
      refine lintegral_congr fun y ↦ ?_
      refine lintegral_congr_ae ?_
      have hae_y : ∀ᵐ z ∂(Measure.pi fun _ : Fin n ↦ Q),
          ∀ j : Fin n, (z j ∈ g ⁻¹' Set.Iio (g y) ↔ z j ∈ g ⁻¹' Set.Iic (g y)) := by
        rw [ae_all_iff]
        intro j
        have hmp_j :=
          (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ Q) j).quasiMeasurePreserving
        have hnull : ∀ᵐ a ∂Q, (a ∈ g ⁻¹' Set.Iio (g y) ↔ a ∈ g ⁻¹' Set.Iic (g y)) :=
          preimage_Iio_ae_eq_Iic Q hg (g y)
        exact hmp_j.ae hnull
      filter_upwards [hae_y] with z hz
      simp only [Φ]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      by_cases hmem : z j ∈ g ⁻¹' Set.Iio (g y)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hz j).mp hmem)]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (mt (hz j).mpr hmem)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    congr 1
    have hcoef : ((n + 1 : ℕ) : ℝ) *
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) =
        (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
      rw [Nat.factorial_succ]
      push_cast
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
      rw [pow_succ']
      field_simp
    rw [← ENNReal.ofReal_natCast, mul_comm, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hcoef,
      ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [tsum_congr hstep, ENNReal.tsum_mul_left]
  congr 1
  have hterm_meas (n : ℕ) : Measurable fun y : α ↦
      ∫⁻ z : Fin n → α,
        (∏ j : Fin n, (g ⁻¹' Set.Iic (g y)).indicator (1 : α → ℝ≥0∞) (z j)) *
          G (g y) (∑ j : Fin n, Measure.dirac (z j))
        ∂(Measure.pi fun _ : Fin n ↦ Q) := by
    have hkern : Measurable fun p : α × (Fin n → α) ↦
        (∏ j : Fin n, (g ⁻¹' Set.Iic (g p.1)).indicator (1 : α → ℝ≥0∞) (p.2 j)) *
          G (g p.1) (∑ j : Fin n, Measure.dirac (p.2 j)) := by
      have hind_m : Measurable fun p : α × (Fin n → α) ↦
          ∏ j : Fin n, (g ⁻¹' Set.Iic (g p.1)).indicator (1 : α → ℝ≥0∞) (p.2 j) := by
        refine Finset.measurable_prod Finset.univ fun j _ ↦ ?_
        have hset : MeasurableSet {p : α × (Fin n → α) | g (p.2 j) ≤ g p.1} :=
          measurableSet_le (hg.comp ((measurable_pi_apply j).comp measurable_snd))
            (hg.comp measurable_fst)
        have hind_eq : (fun p : α × (Fin n → α) ↦
            (g ⁻¹' Set.Iic (g p.1)).indicator (1 : α → ℝ≥0∞) (p.2 j)) =
            {p : α × (Fin n → α) | g (p.2 j) ≤ g p.1}.indicator 1 := by
          ext p
          by_cases hp : g (p.2 j) ≤ g p.1 <;> simp [hp]
        rw [hind_eq]
        exact measurable_one.indicator hset
      have hsum_m : Measurable fun p : α × (Fin n → α) ↦
          ∑ j : Fin n, Measure.dirac (p.2 j) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          Measure.measurable_dirac.comp
            ((measurable_pi_apply j : Measurable fun z : Fin n → α ↦ z j).comp measurable_snd)
      have hG_m : Measurable fun p : α × (Fin n → α) ↦
          G (g p.1) (∑ j : Fin n, Measure.dirac (p.2 j)) :=
        hG.comp ((hg.comp measurable_fst).prodMk hsum_m)
      exact hind_m.mul hG_m
    exact hkern.lintegral_prod_right'
  simp_rw [← lintegral_const_mul _ (hterm_meas _)]
  rw [← lintegral_tsum fun n ↦ ((hterm_meas n).const_mul _).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  exact lintegral_fin_series_eq_finitePoissonLaw Q hg r hG y

private theorem measurable_cond_finitePoissonLaw (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) (r : ℝ≥0) :
    Measurable fun x₀ : ℝ ↦
      finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
        (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) := by
  let ν₀ : ℝ → Measure α := fun x₀ ↦
    if Q (g ⁻¹' Set.Iic x₀) = 0 then Q else ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)
  have hν₀_prob : ∀ x₀ : ℝ, IsProbabilityMeasure (ν₀ x₀) := fun x₀ ↦ by
    dsimp [ν₀]
    split_ifs with h
    · infer_instance
    · exact cond_isProbabilityMeasure h
  let ν : ℝ → ProbabilityMeasure α := fun x₀ ↦ ⟨ν₀ x₀, hν₀_prob x₀⟩
  have hcond_meas : Measurable fun x₀ : ℝ ↦ ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀) := by
    have hs : MeasurableSet {p : ℝ × α | g p.2 ≤ p.1} :=
      measurableSet_le (hg.comp measurable_snd) measurable_fst
    simpa [Set.preimage, Set.Iic] using
      (Measurable.cond (μ := fun _ : ℝ ↦ Q) measurable_const (fun _ ↦ inferInstance) hs)
  have hq_meas : Measurable fun x₀ : ℝ ↦ Q (g ⁻¹' Set.Iic x₀) := by
    have : (fun x₀ : ℝ ↦ Q (g ⁻¹' Set.Iic x₀)) = fun x₀ ↦ ENNReal.ofReal (cdf (Q.map g) x₀) := by
      funext x₀
      rw [ofReal_cdf, Measure.map_apply hg measurableSet_Iic]
    rw [this]
    exact ENNReal.measurable_ofReal.comp (monotone_cdf (Q.map g)).measurable
  have hν_meas : Measurable ν := by
    refine Measurable.subtype_mk ?_
    have hset : MeasurableSet {x₀ : ℝ | Q (g ⁻¹' Set.Iic x₀) = 0} :=
      hq_meas (measurableSet_singleton 0)
    exact Measurable.ite hset measurable_const hcond_meas
  have hrate_meas : Measurable fun x₀ : ℝ ↦ r * (Q.map g (Set.Iic x₀)).toNNReal := by
    have hqmap : Measurable fun x₀ : ℝ ↦ Q.map g (Set.Iic x₀) := by
      simpa only [Measure.map_apply hg measurableSet_Iic] using hq_meas
    exact measurable_const.mul hqmap.ennreal_toNNReal
  have heq_fpl : (fun x₀ : ℝ ↦
      finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
        (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀))) =
      fun x₀ ↦ finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal) (ν x₀ : Measure α) := by
    funext x₀
    dsimp [ν, ν₀]
    split_ifs with h
    · have hmap0 : Q.map g (Set.Iic x₀) = 0 := by rwa [Measure.map_apply hg measurableSet_Iic]
      simp [hmap0]
    · rfl
  rw [heq_fpl]
  exact measurable_finitePoissonLaw.comp (hrate_meas.prodMk hν_meas)

/-- Conditioned on `poissonSampleNonempty`, the joint integral of `(poissonSampleMax g,
poissonSampleRestMeasure g)` disintegrates against `Q.map g` with the conditional density of the
maximum score and the conditional residual finite Poisson law. -/
theorem cond_lintegral_poissonSampleNonempty_max_and_rest (Q : Measure α) [IsProbabilityMeasure Q]
    {g : α → ℝ} (hg : Measurable g) [NullSingletonClass (Q.map g)] {r : ℝ≥0} (hr : 0 < r)
    {G : ℝ → Measure α → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ p, G (poissonSampleMax g p) (poissonSampleRestMeasure g p)
        ∂(((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q))[| poissonSampleNonempty]) =
      ∫⁻ x₀ : ℝ,
        ENNReal.ofReal ((r : ℝ) * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) /
            (1 - Real.exp (-(r : ℝ)))) *
          ∫⁻ η, G x₀ η
            ∂finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
              (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) ∂(Q.map g) := by
  let P : Measure (ℕ × (ℕ → α)) := (poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ ↦ Q)
  have hden_pos : 0 < 1 - Real.exp (-(r : ℝ)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have hcond_eq : ∫⁻ p, G (poissonSampleMax g p) (poissonSampleRestMeasure g p)
        ∂(P[| poissonSampleNonempty]) =
      (P poissonSampleNonempty)⁻¹ *
        ∫⁻ p in poissonSampleNonempty,
          G (poissonSampleMax g p) (poissonSampleRestMeasure g p) ∂P := by
    rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  let κ : Kernel ℝ (Measure α) :=
    ⟨fun x₀ ↦ finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
      (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)),
      measurable_cond_finitePoissonLaw Q hg r⟩
  have hκ_sfin : IsSFiniteKernel κ := by
    have : IsMarkovKernel κ := ⟨fun x₀ ↦ by
      dsimp [κ]
      rw [Measure.map_apply hg measurableSet_Iic]
      exact isProbabilityMeasure_finitePoissonLaw_cond Q r _⟩
    infer_instance
  have hint_meas : Measurable fun x₀ : ℝ ↦
      ∫⁻ η, G x₀ η ∂finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
        (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) :=
    hG.lintegral_kernel_prod_right (κ := κ)
  have hRHS_meas : Measurable fun x₀ : ℝ ↦
      ENNReal.ofReal ((r : ℝ) * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) /
          (1 - Real.exp (-(r : ℝ)))) *
        ∫⁻ η, G x₀ η
          ∂finitePoissonLaw (r * (Q.map g (Set.Iic x₀)).toNNReal)
            (ProbabilityTheory.cond Q (g ⁻¹' Set.Iic x₀)) := by
    have hd_meas : Measurable fun x₀ : ℝ ↦
        ENNReal.ofReal ((r : ℝ) * Real.exp ((r : ℝ) * (cdf (Q.map g) x₀ - 1)) /
          (1 - Real.exp (-(r : ℝ)))) :=
      ENNReal.measurable_ofReal.comp
        (((measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
          ((monotone_cdf (Q.map g)).measurable.sub measurable_const))))).div_const _)
    exact hd_meas.mul hint_meas
  rw [hcond_eq, lintegral_poissonSampleNonempty_max_and_rest Q hg r hG,
    measure_poissonSampleNonempty, ← mul_assoc, ← lintegral_const_mul]
  swap
  · have hexp_meas : Measurable fun x₀ : ℝ ↦
        ENNReal.ofReal (Real.exp ((r : ℝ) * ((Q.map g (Set.Iic x₀)).toReal - 1))) := by
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
      have : (fun x₀ : ℝ ↦ (r : ℝ) * ((Q.map g (Set.Iic x₀)).toReal - 1)) =
          fun x₀ ↦ (r : ℝ) * (cdf (Q.map g) x₀ - 1) := by
        funext x₀
        rw [← Measure.real_def, ← cdf_eq_real]
      rw [this]
      exact measurable_const.mul ((monotone_cdf (Q.map g)).measurable.sub measurable_const)
    exact (hexp_meas.mul hint_meas).comp hg
  rw [lintegral_map hRHS_meas hg]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc ((ENNReal.ofReal (1 - Real.exp (-(r : ℝ))))⁻¹ * (r : ℝ≥0∞)),
    ← Measure.real_def, ← cdf_eq_real]
  congr 1
  rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_mul r.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, div_eq_mul_inv]
  ring

end Disintegration

end ProbabilityTheory
