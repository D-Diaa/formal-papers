module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Distribution-Free Sample-Extremum Confidence Bounds

Foundational theory of finite-sample extrema (`sampleMin`, `sampleMax`, `sampleArgmin`), sublevel
and superlevel probability masses (`sublevelMass`, `leSublevelMass`, `superlevelMass`), normalized
volume fractions (`volumeFraction`), their monotonicity, left-continuity, and measurability
properties, and the universal distribution-free binomial confidence bound $1 - (1 - \varepsilon)^N$
without continuity, atomlessness, or parametric assumptions on the underlying law.

## Main definitions

- `PaperLib.ProbabilityTheory.sampleMin`, `PaperLib.ProbabilityTheory.sampleMax`,
  `PaperLib.ProbabilityTheory.sampleArgmin`: empirical minimum, empirical maximum, and canonical
  least-index minimizer of a scalar objective $f : \alpha \to \mathbb{R}$ over a nonempty tuple
  $x : \mathrm{Fin}\,N \to \alpha$.
- `PaperLib.ProbabilityTheory.sublevelMass`, `PaperLib.ProbabilityTheory.leSublevelMass`,
  `PaperLib.ProbabilityTheory.superlevelMass`: strict sublevel mass
  $G_{\mu,f}(t) = \mu\{y : f(y) < t\}$, weak sublevel mass $F_{\mu,f}(t) = \mu\{y : f(y) \le t\}$,
  and superlevel mass $\overline{G}_{\mu,f}(t) = \mu\{y : t \le f(y)\}$.
- `PaperLib.ProbabilityTheory.volumeFraction`: normalized volume fraction
  $\mathcal{V}_{\nu}(S, A) = \nu(S \cap A) / \nu(S)$ matching `ProbabilityTheory.cond`.
- `PaperLib.ProbabilityTheory.finTwoBernoulli`: symmetric two-point probability law on `Fin 2`.

## Main results

- `PaperLib.ProbabilityTheory.monotone_sublevelMass`,
  `PaperLib.ProbabilityTheory.monotone_leSublevelMass`,
  `PaperLib.ProbabilityTheory.antitone_superlevelMass`,
  `PaperLib.ProbabilityTheory.sublevelMass_add_superlevelMass_eq_one`,
  `PaperLib.ProbabilityTheory.tendsto_sublevelMass_atBot`,
  `PaperLib.ProbabilityTheory.continuousWithinAt_Iio_sublevelMass`,
  `PaperLib.ProbabilityTheory.sublevelMass_sInf_le`,
  `PaperLib.ProbabilityTheory.le_leSublevelMass_sInf`,
  `PaperLib.ProbabilityTheory.measurable_sublevelMass_comp_sampleMin`,
  `PaperLib.ProbabilityTheory.measurable_superlevelMass_comp_sampleMin`,
  `PaperLib.ProbabilityTheory.measurable_leSublevelMass_comp_sampleMax`:
  order, left-continuity, quantile infimum, and Borel measurability properties.
- `PaperLib.ProbabilityTheory.sampleMin_sublevelMass_le_confidence`,
  `PaperLib.ProbabilityTheory.sampleMin_superlevelMass_ge_confidence`,
  `PaperLib.ProbabilityTheory.cond_sampleMin_volumeFraction_confidence`,
  `PaperLib.ProbabilityTheory.uniformOn_sampleMin_confidence`,
  `PaperLib.ProbabilityTheory.sampleMax_leSublevelMass_ge_confidence`,
  `PaperLib.ProbabilityTheory.real_sampleMax_confidence`,
  `PaperLib.ProbabilityTheory.hasLaw_sampleMax_confidence`,
  `PaperLib.ProbabilityTheory.hasLaw_sampleMin_confidence`:
  distribution-free $1 - (1 - \varepsilon)^N$ confidence lower bounds for product laws,
  conditional/uniform subregions, real laws, and i.i.d. random variables.
- `PaperLib.ProbabilityTheory.uniformMeasure_zero_one_sampleMin_exact`,
  `PaperLib.ProbabilityTheory.finTwo_bernoulli_sampleMin_strict`:
  continuous uniform exactness and discrete atomic strict-inequality witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Sample Extrema and Canonical Minimizer -/

section SampleExtrema

variable {α : Type*} {N : ℕ} [NeZero N]

/-- The empirical minimum of `f : α → ℝ` along a nonempty tuple `x : Fin N → α`. -/
def sampleMin (f : α → ℝ) (x : Fin N → α) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (x i))

/-- Unfolding equation for `PaperLib.ProbabilityTheory.sampleMin`. -/
theorem sampleMin_def (f : α → ℝ) (x : Fin N → α) :
    sampleMin f x = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (x i)) := by rfl

/-- Every sample evaluation bounds `PaperLib.ProbabilityTheory.sampleMin` from above. -/
@[simp]
theorem sampleMin_le (f : α → ℝ) (x : Fin N → α) (i : Fin N) : sampleMin f x ≤ f (x i) :=
  Finset.inf'_le (fun j ↦ f (x j)) (Finset.mem_univ i)

/-- `t ≤ sampleMin f x` holds iff `t ≤ f (x i)` for every index `i : Fin N`. -/
@[grind =]
theorem le_sampleMin_iff (f : α → ℝ) (x : Fin N → α) (t : ℝ) :
    t ≤ sampleMin f x ↔ ∀ i, t ≤ f (x i) := by simp [sampleMin_def, Finset.le_inf'_iff]

/-- `sampleMin f x < t` holds iff `f (x i) < t` for some index `i : Fin N`. -/
theorem sampleMin_lt_iff (f : α → ℝ) (x : Fin N → α) (t : ℝ) :
    sampleMin f x < t ↔ ∃ i, f (x i) < t := by simp [sampleMin_def, Finset.inf'_lt_iff]

/-- `t < sampleMin f x` holds iff `t < f (x i)` for every index `i : Fin N`. -/
theorem lt_sampleMin_iff (f : α → ℝ) (x : Fin N → α) (t : ℝ) :
    t < sampleMin f x ↔ ∀ i, t < f (x i) := by simp [sampleMin_def, Finset.lt_inf'_iff]

/-- Some index `i : Fin N` attains `PaperLib.ProbabilityTheory.sampleMin`. -/
theorem exists_apply_eq_sampleMin (f : α → ℝ) (x : Fin N → α) :
    ∃ i, f (x i) = sampleMin f x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ f (x i))
  exact ⟨i, hi.symm⟩

/-- The empirical maximum of `f : α → ℝ` along a nonempty tuple `x : Fin N → α`. -/
def sampleMax (f : α → ℝ) (x : Fin N → α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f (x i))

/-- Unfolding equation for `PaperLib.ProbabilityTheory.sampleMax`. -/
theorem sampleMax_def (f : α → ℝ) (x : Fin N → α) :
    sampleMax f x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f (x i)) := by rfl

/-- Every sample evaluation bounds `PaperLib.ProbabilityTheory.sampleMax` from below. -/
@[simp]
theorem le_sampleMax (f : α → ℝ) (x : Fin N → α) (i : Fin N) : f (x i) ≤ sampleMax f x :=
  Finset.le_sup' (fun j ↦ f (x j)) (Finset.mem_univ i)

/-- `sampleMax f x ≤ t` holds iff `f (x i) ≤ t` for every index `i : Fin N`. -/
@[grind =]
theorem sampleMax_le_iff (f : α → ℝ) (x : Fin N → α) (t : ℝ) :
    sampleMax f x ≤ t ↔ ∀ i, f (x i) ≤ t := by simp [sampleMax_def, Finset.sup'_le_iff]

/-- `t < sampleMax f x` holds iff `t < f (x i)` for some index `i : Fin N`. -/
theorem lt_sampleMax_iff (f : α → ℝ) (x : Fin N → α) (t : ℝ) :
    t < sampleMax f x ↔ ∃ i, t < f (x i) := by simp [sampleMax_def, Finset.lt_sup'_iff]

/-- `sampleMax f x < t` holds iff `f (x i) < t` for every index `i : Fin N`. -/
theorem sampleMax_lt_iff (f : α → ℝ) (x : Fin N → α) (t : ℝ) :
    sampleMax f x < t ↔ ∀ i, f (x i) < t := by simp [sampleMax_def, Finset.sup'_lt_iff]

/-- Some index `i : Fin N` attains `PaperLib.ProbabilityTheory.sampleMax`. -/
theorem exists_apply_eq_sampleMax (f : α → ℝ) (x : Fin N → α) :
    ∃ i, f (x i) = sampleMax f x := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ f (x i))
  exact ⟨i, hi.symm⟩

/-- The empirical minimum is bounded above by the empirical maximum. -/
theorem sampleMin_le_sampleMax (f : α → ℝ) (x : Fin N → α) : sampleMin f x ≤ sampleMax f x :=
  (sampleMin_le f x 0).trans (le_sampleMax f x 0)

/-- Negating the objective swaps empirical minimum and negated empirical maximum. -/
@[simp, grind =]
theorem sampleMin_neg (f : α → ℝ) (x : Fin N → α) : sampleMin (-f) x = -sampleMax f x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, hi⟩ := exists_apply_eq_sampleMax f x
    calc sampleMin (-f) x ≤ (-f) (x i) := sampleMin_le (-f) x i
      _ = -sampleMax f x := by simp [hi]
  · simp only [le_sampleMin_iff, Pi.neg_apply, neg_le_neg_iff]; exact le_sampleMax f x

/-- Negating the objective swaps empirical maximum and negated empirical minimum. -/
@[simp, grind =]
theorem sampleMax_neg (f : α → ℝ) (x : Fin N → α) : sampleMax (-f) x = -sampleMin f x := by
  refine le_antisymm ?_ ?_
  · simp only [sampleMax_le_iff, Pi.neg_apply, neg_le_neg_iff]; exact sampleMin_le f x
  · obtain ⟨i, hi⟩ := exists_apply_eq_sampleMin f x
    calc -sampleMin f x = (-f) (x i) := by simp [hi]
      _ ≤ sampleMax (-f) x := le_sampleMax (-f) x i

/-- The empirical minimum equals the zeroth order statistic of `f ∘ x`. -/
theorem sampleMin_eq_orderStatistic_zero (f : α → ℝ) (x : Fin N → α) :
    sampleMin f x = TauCeti.orderStatistic 0 (f ∘ x) := by
  rw [TauCeti.orderStatistic_zero]; rfl

/-- The empirical maximum of a length-`M + 1` tuple equals the last order statistic of `f ∘ x`. -/
theorem sampleMax_eq_orderStatistic_last {M : ℕ} (f : α → ℝ) (x : Fin (M + 1) → α) :
    sampleMax f x = TauCeti.orderStatistic (Fin.last M) (f ∘ x) := by
  rw [TauCeti.orderStatistic_last]; rfl

/-- `PaperLib.ProbabilityTheory.sampleMin (N := N) f` is measurable on `Fin N → α` when `f` is
measurable. -/
@[fun_prop]
theorem measurable_sampleMin [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (sampleMin (N := N) f) := by
  have heq : sampleMin (N := N) f =
      (Finset.univ : Finset (Fin N)).inf' Finset.univ_nonempty
        (fun i (x : Fin N → α) ↦ f (x i)) := by
    funext x
    simp [sampleMin_def, Finset.inf'_apply]
  rw [heq]
  exact Finset.inf'_induction (Finset.univ_nonempty (α := Fin N))
    (fun i (x : Fin N → α) ↦ f (x i)) (p := Measurable)
    (fun _ hg _ hh ↦ hg.inf hh) (fun i _ ↦ hf.comp (measurable_pi_apply i))

/-- `PaperLib.ProbabilityTheory.sampleMax (N := N) f` is measurable on `Fin N → α` when `f` is
measurable. -/
@[fun_prop]
theorem measurable_sampleMax [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) :
    Measurable (sampleMax (N := N) f) := by
  have heq : sampleMax (N := N) f =
      (Finset.univ : Finset (Fin N)).sup' Finset.univ_nonempty
        (fun i (x : Fin N → α) ↦ f (x i)) := by
    funext x
    simp [sampleMax_def, Finset.sup'_apply]
  rw [heq]
  exact Finset.measurable_sup' (Finset.univ_nonempty (α := Fin N))
    (fun i _ ↦ hf.comp (measurable_pi_apply i))

/-- The canonical sample minimizer `x_{i_*(x)}`, choosing the least index `i : Fin N` attaining
`sampleMin f x`. -/
def sampleArgmin (f : α → ℝ) (x : Fin N → α) : α := by
  classical
  exact x ((Finset.univ.filter fun i ↦ f (x i) = sampleMin f x).min'
    (Finset.filter_nonempty_iff.mpr (by
      obtain ⟨i, hi⟩ := exists_apply_eq_sampleMin f x
      exact ⟨i, Finset.mem_univ i, hi⟩)))

/-- The canonical sample minimizer belongs to the range of the sample tuple. -/
theorem sampleArgmin_mem_range (f : α → ℝ) (x : Fin N → α) :
    sampleArgmin f x ∈ Set.range x := by
  classical
  exact Set.mem_range_self _

/-- Evaluating `f` at the canonical sample minimizer recovers
`PaperLib.ProbabilityTheory.sampleMin`. -/
theorem apply_sampleArgmin (f : α → ℝ) (x : Fin N → α) :
    f (sampleArgmin f x) = sampleMin f x := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin N ↦ f (x i) = sampleMin f x)
    (Finset.filter_nonempty_iff.mpr (by
      obtain ⟨i, hi⟩ := exists_apply_eq_sampleMin f x
      exact ⟨i, Finset.mem_univ i, hi⟩))
  exact (Finset.mem_filter.mp hmem).2

/-- If every sample point lies in `S`, then so does `PaperLib.ProbabilityTheory.sampleArgmin f x`.
-/
theorem sampleArgmin_mem_of_forall_mem {S : Set α} (f : α → ℝ) (x : Fin N → α)
    (hx : ∀ i, x i ∈ S) : sampleArgmin f x ∈ S := by
  obtain ⟨i, hi⟩ := sampleArgmin_mem_range f x
  exact hi ▸ hx i

end SampleExtrema

/-! ### Level Masses and Normalized Volume Fractions -/

section LevelMasses

variable {α : Type*} [MeasurableSpace α]

/-- Strict sublevel mass $G_{\mu,f}(t) = \mu\{y : f(y) < t\}$ as a real number. -/
def sublevelMass (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ := μ.real {x | f x < t}

/-- Function-level unfolding equation for `PaperLib.ProbabilityTheory.sublevelMass`. -/
theorem sublevelMass_def (μ : Measure α) (f : α → ℝ) :
    sublevelMass μ f = fun t ↦ μ.real {x | f x < t} := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.sublevelMass`. -/
@[grind =]
theorem sublevelMass_apply (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    sublevelMass μ f t = μ.real {x | f x < t} := by rfl

/-- `PaperLib.ProbabilityTheory.sublevelMass` is always nonnegative. -/
theorem sublevelMass_nonneg (μ : Measure α) (f : α → ℝ) (t : ℝ) : 0 ≤ sublevelMass μ f t :=
  measureReal_nonneg

/-- On a probability space, `PaperLib.ProbabilityTheory.sublevelMass` is at most `1`. -/
theorem sublevelMass_le_one (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (t : ℝ) :
    sublevelMass μ f t ≤ 1 := by
  rw [sublevelMass_apply, ← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)

/-- Weak sublevel mass $F_{\mu,f}(t) = \mu\{y : f(y) \le t\}$ as a real number. -/
def leSublevelMass (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ := μ.real {x | f x ≤ t}

/-- Function-level unfolding equation for `PaperLib.ProbabilityTheory.leSublevelMass`. -/
theorem leSublevelMass_def (μ : Measure α) (f : α → ℝ) :
    leSublevelMass μ f = fun t ↦ μ.real {x | f x ≤ t} := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.leSublevelMass`. -/
@[grind =]
theorem leSublevelMass_apply (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    leSublevelMass μ f t = μ.real {x | f x ≤ t} := by rfl

/-- `PaperLib.ProbabilityTheory.leSublevelMass` is always nonnegative. -/
theorem leSublevelMass_nonneg (μ : Measure α) (f : α → ℝ) (t : ℝ) : 0 ≤ leSublevelMass μ f t :=
  measureReal_nonneg

/-- On a probability space, `PaperLib.ProbabilityTheory.leSublevelMass` is at most `1`. -/
theorem leSublevelMass_le_one (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (t : ℝ) :
    leSublevelMass μ f t ≤ 1 := by
  rw [leSublevelMass_apply, ← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)

/-- On a finite measure space, strict sublevel mass is bounded above by weak sublevel mass. -/
theorem sublevelMass_le_leSublevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (t : ℝ) :
    sublevelMass μ f t ≤ leSublevelMass μ f t := by
  rw [sublevelMass_apply, leSublevelMass_apply]
  exact measureReal_mono fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)

/-- Superlevel mass $\overline{G}_{\mu,f}(t) = \mu\{y : t \le f(y)\}$ as a real number. -/
def superlevelMass (μ : Measure α) (f : α → ℝ) (t : ℝ) : ℝ := μ.real {x | t ≤ f x}

/-- Function-level unfolding equation for `PaperLib.ProbabilityTheory.superlevelMass`. -/
theorem superlevelMass_def (μ : Measure α) (f : α → ℝ) :
    superlevelMass μ f = fun t ↦ μ.real {x | t ≤ f x} := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.superlevelMass`. -/
@[grind =]
theorem superlevelMass_apply (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    superlevelMass μ f t = μ.real {x | t ≤ f x} := by rfl

/-- `PaperLib.ProbabilityTheory.superlevelMass` is always nonnegative. -/
theorem superlevelMass_nonneg (μ : Measure α) (f : α → ℝ) (t : ℝ) : 0 ≤ superlevelMass μ f t :=
  measureReal_nonneg

/-- On a probability space, `PaperLib.ProbabilityTheory.superlevelMass` is at most `1`. -/
theorem superlevelMass_le_one (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (t : ℝ) :
    superlevelMass μ f t ≤ 1 := by
  rw [superlevelMass_apply, ← probReal_univ (μ := μ)]; exact measureReal_mono (subset_univ _)

/-- Superlevel mass of `-f` at `t` equals weak sublevel mass of `f` at `-t`. -/
@[simp, grind =]
theorem superlevelMass_neg (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    superlevelMass μ (-f) t = leSublevelMass μ f (-t) := by
  rw [superlevelMass_apply, leSublevelMass_apply]; congr 1; ext x; simp [le_neg]

/-- Superlevel mass of `-f` at `-t` equals weak sublevel mass of `f` at `t`. -/
theorem superlevelMass_neg_neg (μ : Measure α) (f : α → ℝ) (t : ℝ) :
    superlevelMass μ (-f) (-t) = leSublevelMass μ f t := by simp

/-- Normalized volume fraction $\mathcal{V}_{\nu}(S, A) = \nu(S \cap A) / \nu(S)$, defaulting to
`0` when $\nu(S) \in \{0, \infty\}$ via `ENNReal.toReal` and real division. -/
def volumeFraction (ν : Measure α) (S A : Set α) : ℝ := (ν (S ∩ A)).toReal / (ν S).toReal

/-- Unfolding equation for `PaperLib.ProbabilityTheory.volumeFraction`. -/
theorem volumeFraction_def (ν : Measure α) (S A : Set α) :
    volumeFraction ν S A = (ν (S ∩ A)).toReal / (ν S).toReal := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.volumeFraction`. -/
@[grind =]
theorem volumeFraction_apply (ν : Measure α) (S A : Set α) :
    volumeFraction ν S A = (ν (S ∩ A)).toReal / (ν S).toReal := by rfl

/-- `PaperLib.ProbabilityTheory.volumeFraction` is always nonnegative. -/
theorem volumeFraction_nonneg (ν : Measure α) (S A : Set α) : 0 ≤ volumeFraction ν S A :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- `PaperLib.ProbabilityTheory.volumeFraction` is at most `1` whenever `ν S ≠ ⊤`. -/
theorem volumeFraction_le_one (ν : Measure α) {S : Set α} (hS : ν S ≠ ⊤) (A : Set α) :
    volumeFraction ν S A ≤ 1 := by
  rw [volumeFraction_apply]
  rcases eq_or_ne (ν S).toReal 0 with h0 | hpos
  · simp [h0]
  · have hpos' : 0 < (ν S).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpos)
    exact (div_le_one hpos').mpr (ENNReal.toReal_mono hS (measure_mono inter_subset_left))

/-- Intersecting the target event with `S` does not change
`PaperLib.ProbabilityTheory.volumeFraction`. -/
@[simp, grind =]
theorem volumeFraction_inter_self (ν : Measure α) (S A : Set α) :
    volumeFraction ν S (S ∩ A) = volumeFraction ν S A := by
  rw [volumeFraction_apply, volumeFraction_apply, ← Set.inter_assoc, Set.inter_self]

/-- For measurable `S`, `volumeFraction ν S A` agrees with the conditional probability
`(ν[|S]).real A`, including the `0 / 0 = 0` and `⊤ / ⊤ = 0` conventions. -/
theorem volumeFraction_eq_cond_real (ν : Measure α) {S : Set α} (hS : MeasurableSet S)
    (A : Set α) : volumeFraction ν S A = (ν[|S]).real A := by
  rw [volumeFraction_apply, Measure.real, cond_apply hS ν A,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- For measurable `A`, `volumeFraction ν S A` agrees with `(ν[|S]).real A`. -/
theorem volumeFraction_eq_cond_real' (ν : Measure α) (S : Set α) {A : Set α}
    (hA : MeasurableSet A) : volumeFraction ν S A = (ν[|S]).real A := by
  rw [volumeFraction_apply, Measure.real, cond_apply' hA ν,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div]

/-- For measurable `S`, the counting-measure `volumeFraction` equals `(uniformOn S).real A`. -/
theorem volumeFraction_uniformOn_eq_cond_real {S : Set α} (hS : MeasurableSet S) (A : Set α) :
    volumeFraction Measure.count S A = (uniformOn S).real A := by
  rw [uniformOn, volumeFraction_eq_cond_real Measure.count hS A]

/-- Strict sublevel mass under `ν[|S]` equals the normalized volume fraction inside `S`. -/
theorem sublevelMass_cond_eq_volumeFraction (ν : Measure α) {S : Set α} (hS : MeasurableSet S)
    (f : α → ℝ) (t : ℝ) : sublevelMass (ν[|S]) f t = volumeFraction ν S {y ∈ S | f y < t} := by
  rw [sublevelMass_apply, ← volumeFraction_eq_cond_real ν hS,
    ← volumeFraction_inter_self ν S {y | f y < t}]
  rfl

end LevelMasses

/-! ### Order, Left-Continuity, Infimum, and Measurability Properties -/

section Properties

variable {α : Type*} [MeasurableSpace α]

/-- On a finite measure space, `sublevelMass μ f` is monotone nondecreasing. -/
theorem monotone_sublevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Monotone (sublevelMass μ f) := fun _ _ h ↦ by
  rw [sublevelMass_apply, sublevelMass_apply]
  exact measureReal_mono fun _ hx ↦ lt_of_lt_of_le hx h

/-- On a finite measure space, `leSublevelMass μ f` is monotone nondecreasing. -/
theorem monotone_leSublevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Monotone (leSublevelMass μ f) := fun _ _ h ↦ by
  rw [leSublevelMass_apply, leSublevelMass_apply]
  exact measureReal_mono fun _ hx ↦ le_trans hx h

/-- On a finite measure space, `superlevelMass μ f` is antitone. -/
theorem antitone_superlevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Antitone (superlevelMass μ f) := fun _ _ h ↦ by
  rw [superlevelMass_apply, superlevelMass_apply]
  exact measureReal_mono fun _ hx ↦ le_trans h hx

/-- On a probability space, strict sublevel mass and superlevel mass sum to `1`. -/
theorem sublevelMass_add_superlevelMass_eq_one (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (t : ℝ) :
    sublevelMass μ f t + superlevelMass μ f t = 1 := by
  have hcompl : ({x | f x < t} : Set α)ᶜ = {x | t ≤ f x} := by
    ext x
    simp [not_lt]
  have hmeas : MeasurableSet {x | f x < t} := hf measurableSet_Iio
  rw [sublevelMass_apply, superlevelMass_apply, ← hcompl, probReal_compl_eq_one_sub hmeas]
  ring

/-- On a probability space, `superlevelMass μ f t = 1 - sublevelMass μ f t`. -/
theorem superlevelMass_eq_one_sub_sublevelMass (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (t : ℝ) :
    superlevelMass μ f t = 1 - sublevelMass μ f t := by
  linarith [sublevelMass_add_superlevelMass_eq_one μ hf t]

/-- On a probability space, the upper strict tail mass equals `1 - leSublevelMass μ f t`. -/
theorem measureReal_gt_eq_one_sub_leSublevelMass (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (t : ℝ) :
    μ.real {x | t < f x} = 1 - leSublevelMass μ f t := by
  have hcompl : ({x | f x ≤ t} : Set α)ᶜ = {x | t < f x} := by
    ext x
    simp [not_le]
  have hmeas : MeasurableSet {x | f x ≤ t} := hf measurableSet_Iic
  rw [leSublevelMass_apply, ← hcompl, probReal_compl_eq_one_sub hmeas]

/-- Strict sublevel mass tends to `0` as `t → -∞` on a finite measure space. -/
theorem tendsto_sublevelMass_atBot (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) :
    Tendsto (sublevelMass μ f) atBot (𝓝 0) := by
  have hinter : (⋂ t : ℝ, {x | f x < t}) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ lt_irrefl (f x) (Set.mem_iInter.mp hx (f x))
  have hm : Monotone (fun t : ℝ ↦ {x | f x < t}) :=
    fun _ _ h _ hx ↦ lt_of_lt_of_le (Set.mem_ofPred_eq.mp hx) h
  have hμ0 : μ (⋂ t : ℝ, {x | f x < t}) = 0 := by rw [hinter, measure_empty]
  have htend : Tendsto (fun t : ℝ ↦ μ {x | f x < t}) atBot (𝓝 0) := by
    rw [← hμ0]
    exact MeasureTheory.tendsto_measure_iInter_atBot
      (fun t ↦ (hf measurableSet_Iio).nullMeasurableSet) hm ⟨0, measure_ne_top μ _⟩
  simpa only [sublevelMass_def, Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

/-- For `ε > 0`, the upper crossing set `{t | ε < sublevelMass μ f t}` is bounded below. -/
theorem bddBelow_setOf_lt_sublevelMass (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    BddBelow {t : ℝ | ε < sublevelMass μ f t} := by
  have hev := (tendsto_sublevelMass_atBot μ hf).eventually (eventually_lt_nhds hε)
  obtain ⟨a, ha⟩ := Filter.eventually_atBot.mp hev
  refine ⟨a, fun t ht ↦ ?_⟩
  by_contra! hta
  exact not_lt_of_ge (le_of_lt ht) (ha t hta.le)

/-- Strict sublevel mass is left-continuous at every `t : ℝ`. -/
theorem tendsto_sublevelMass_nhdsLT (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (t : ℝ) :
    Tendsto (sublevelMass μ f) (𝓝[<] t) (𝓝 (sublevelMass μ f t)) := by
  have hUnion : (⋃ r : Set.Iio t, {x | f x < (r : ℝ)}) = {x | f x < t} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨r, hr⟩, hfxr⟩
      exact lt_trans hfxr hr
    · intro hx
      exact ⟨⟨(f x + t) / 2, Set.mem_Iio.mpr (by linarith)⟩, by linarith⟩
  have hm : Monotone (fun r : Set.Iio t ↦ {x | f x < (r : ℝ)}) :=
    fun _ _ h _ hx ↦ lt_of_lt_of_le (Set.mem_ofPred_eq.mp hx) h
  have : (atTop : Filter (Set.Iio t)).IsCountablyGenerated := by
    rw [← comap_coe_Iio_nhdsLT t]
    infer_instance
  have hμeq : μ (⋃ r : Set.Iio t, {x | f x < (r : ℝ)}) = μ {x | f x < t} :=
    congrArg μ hUnion
  have htend :
      Tendsto (fun r : Set.Iio t ↦ μ {x | f x < (r : ℝ)}) atTop (𝓝 (μ {x | f x < t})) := by
    rw [← hμeq]
    exact MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hm
  have htendReal :
      Tendsto (fun r : Set.Iio t ↦ sublevelMass μ f r) atTop (𝓝 (sublevelMass μ f t)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
  rw [← map_coe_Iio_atTop t, tendsto_map'_iff]
  exact htendReal

/-- `sublevelMass μ f` is continuous within `Set.Iio t` at every `t : ℝ`. -/
theorem continuousWithinAt_Iio_sublevelMass (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (t : ℝ) :
    ContinuousWithinAt (sublevelMass μ f) (Set.Iio t) t :=
  tendsto_sublevelMass_nhdsLT μ f t

/-- Sequential left-continuity of `sublevelMass μ f`. -/
theorem tendsto_sublevelMass_of_tendsto_lt (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) {seq : ℕ → ℝ} {t : ℝ} (ht : Tendsto seq atTop (𝓝 t))
    (hlt : ∀ n, seq n < t) :
    Tendsto (fun n ↦ sublevelMass μ f (seq n)) atTop (𝓝 (sublevelMass μ f t)) :=
  (tendsto_sublevelMass_nhdsLT μ f t).comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hlt⟩)

/-- At `t_* = sInf {t | ε < sublevelMass μ f t}` (when bounded below),
`sublevelMass μ f t_* ≤ ε`. -/
theorem sublevelMass_sInf_le (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) {ε : ℝ}
    (hBbdd : BddBelow {t : ℝ | ε < sublevelMass μ f t}) :
    sublevelMass μ f (sInf {t : ℝ | ε < sublevelMass μ f t}) ≤ ε := by
  set B := {t : ℝ | ε < sublevelMass μ f t}
  set tStar := sInf B
  by_contra! hgt
  have hev : ∀ᶠ s in 𝓝[<] tStar, ε < sublevelMass μ f s :=
    (tendsto_sublevelMass_nhdsLT μ f tStar).eventually (eventually_gt_nhds hgt)
  obtain ⟨s, hsB, hst⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hle : tStar ≤ s := csInf_le hBbdd hsB
  exact (not_lt_of_ge hle) hst

/-- At `t_* = sInf {t | ε < sublevelMass μ f t}` (when nonempty), `ε ≤ leSublevelMass μ f t_*`. -/
theorem le_leSublevelMass_sInf (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {ε : ℝ}
    (hBne : {t : ℝ | ε < sublevelMass μ f t}.Nonempty) :
    ε ≤ leSublevelMass μ f (sInf {t : ℝ | ε < sublevelMass μ f t}) := by
  set B := {t : ℝ | ε < sublevelMass μ f t}
  set tStar := sInf B
  let r : ℕ → ℝ := fun n ↦ tStar + ((n : ℝ) + 1)⁻¹
  have hseq : ∀ n : ℕ, ε ≤ sublevelMass μ f (r n) := by
    intro n
    have hlt : tStar < r n := by
      dsimp [r]
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    obtain ⟨b, hbB, hbr⟩ := exists_lt_of_csInf_lt hBne hlt
    exact (hbB.le).trans (monotone_sublevelMass μ f hbr.le)
  have hinter : (⋂ n : ℕ, {x | f x < r n}) = {x | f x ≤ tStar} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hx
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have hxn := hx n
      have hinv : ((n : ℝ) + 1)⁻¹ < δ := by simpa [one_div] using hn
      dsimp [r] at hxn
      linarith
    · intro hx n
      dsimp [r]
      linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hanti : Antitone (fun n : ℕ ↦ {x | f x < r n}) := by
    intro m n hmn x hx
    have hrmn : r n ≤ r m := by
      dsimp [r]
      have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
      exact add_le_add_right (inv_anti₀ (by positivity) hcast) tStar
    exact lt_of_lt_of_le (Set.mem_ofPred_eq.mp hx) hrmn
  have hμeq : μ (⋂ n : ℕ, {x | f x < r n}) = μ {x | f x ≤ tStar} := congrArg μ hinter
  have htend : Tendsto (fun n : ℕ ↦ μ {x | f x < r n}) atTop (𝓝 (μ {x | f x ≤ tStar})) := by
    rw [← hμeq]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun n ↦ (hf measurableSet_Iio).nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  have htendReal :
      Tendsto (fun n : ℕ ↦ sublevelMass μ f (r n)) atTop (𝓝 (leSublevelMass μ f tStar)) := by
    simpa only [sublevelMass_def, leSublevelMass_def, Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend
  exact ge_of_tendsto htendReal (Eventually.of_forall hseq)

/-- `PaperLib.ProbabilityTheory.sublevelMass μ f` is Borel measurable for every finite measure
`μ`. -/
@[fun_prop]
theorem measurable_sublevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Measurable (sublevelMass μ f) :=
  (monotone_sublevelMass μ f).measurable

/-- `PaperLib.ProbabilityTheory.leSublevelMass μ f` is Borel measurable for every finite measure
`μ`. -/
@[fun_prop]
theorem measurable_leSublevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Measurable (leSublevelMass μ f) :=
  (monotone_leSublevelMass μ f).measurable

/-- `PaperLib.ProbabilityTheory.superlevelMass μ f` is Borel measurable for every finite measure
`μ`. -/
@[fun_prop]
theorem measurable_superlevelMass (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) :
    Measurable (superlevelMass μ f) :=
  (antitone_superlevelMass μ f).measurable

/-- The composition `sublevelMass μ f ∘ sampleMin (N := N) f` is measurable on `Fin N → α`. -/
theorem measurable_sublevelMass_comp_sampleMin (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N] :
    Measurable (sublevelMass μ f ∘ sampleMin (N := N) f) :=
  (measurable_sublevelMass μ f).comp (measurable_sampleMin hf)

/-- The composition `superlevelMass μ f ∘ sampleMin (N := N) f` is measurable on `Fin N → α`. -/
theorem measurable_superlevelMass_comp_sampleMin (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N] :
    Measurable (superlevelMass μ f ∘ sampleMin (N := N) f) :=
  (measurable_superlevelMass μ f).comp (measurable_sampleMin hf)

/-- The composition `leSublevelMass μ f ∘ sampleMax (N := N) f` is measurable on `Fin N → α`. -/
theorem measurable_leSublevelMass_comp_sampleMax (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N] :
    Measurable (leSublevelMass μ f ∘ sampleMax (N := N) f) :=
  (measurable_leSublevelMass μ f).comp (measurable_sampleMax hf)

end Properties

/-! ### Distribution-Free Binomial Confidence Bounds -/

section ConfidenceBounds

/-- **Distribution-free sample-minimum sublevel confidence bound.** Without continuity,
atomlessness, or parametric assumptions, for `N ≥ 1` i.i.d. draws from `μ` and `ε ∈ [0, 1]`,
`μ^{⊗ N} {x | sublevelMass μ f (sampleMin f x) ≤ ε} ≥ 1 - (1 - ε) ^ N`. -/
theorem sampleMin_sublevelMass_le_confidence
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ μ).real {x | sublevelMass μ f (sampleMin f x) ≤ ε} := by
  rcases eq_or_lt_of_le hε0 with rfl | hεpos
  · simp [measureReal_nonneg]
  set B := {t : ℝ | ε < sublevelMass μ f t}
  by_cases hBne : B.Nonempty
  · have hBbdd : BddBelow B := bddBelow_setOf_lt_sublevelMass μ hf hεpos
    set tStar := sInf B
    have hsub : sublevelMass μ f tStar ≤ ε := sublevelMass_sInf_le μ f hBbdd
    have hle : ε ≤ leSublevelMass μ f tStar := le_leSublevelMass_sInf μ hf hBne
    have hgt : μ.real {y | tStar < f y} ≤ 1 - ε := by
      rw [measureReal_gt_eq_one_sub_leSublevelMass μ hf tStar]
      linarith
    have hrect :
        {x : Fin N → α | tStar < sampleMin f x} =
          Set.univ.pi (fun _ : Fin N ↦ {y | tStar < f y}) := by
      ext x
      simp [lt_sampleMin_iff]
    have htail :
        (Measure.pi fun _ : Fin N ↦ μ).real {x | tStar < sampleMin f x} ≤ (1 - ε) ^ N := by
      rw [hrect, Measure.real, Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      exact pow_le_pow_left₀ measureReal_nonneg hgt N
    have hcompl :
        ({x : Fin N → α | tStar < sampleMin f x} : Set (Fin N → α))ᶜ =
          {x | sampleMin f x ≤ tStar} := by
      ext x
      simp [not_lt]
    have hmeas : MeasurableSet {x : Fin N → α | tStar < sampleMin f x} :=
      (measurable_sampleMin (N := N) hf) measurableSet_Ioi
    have hle_tStar :
        1 - (1 - ε) ^ N ≤ (Measure.pi fun _ : Fin N ↦ μ).real {x | sampleMin f x ≤ tStar} := by
      rw [← hcompl, probReal_compl_eq_one_sub hmeas]
      linarith
    refine hle_tStar.trans (measureReal_mono fun x hx ↦ ?_)
    exact (monotone_sublevelMass μ f hx).trans hsub
  · have huniv : {x : Fin N → α | sublevelMass μ f (sampleMin f x) ≤ ε} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_contra! hgt
      exact hBne ⟨sampleMin f x, hgt⟩
    rw [huniv, probReal_univ]
    have hpow : 0 ≤ (1 - ε) ^ N := pow_nonneg (sub_nonneg.mpr hε1) N
    linarith

/-- Equivalent superlevel formulation of
`PaperLib.ProbabilityTheory.sampleMin_sublevelMass_le_confidence`. -/
theorem sampleMin_superlevelMass_ge_confidence
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ μ).real {x | 1 - ε ≤ superlevelMass μ f (sampleMin f x)} := by
  have heq :
      {x : Fin N → α | 1 - ε ≤ superlevelMass μ f (sampleMin f x)} =
        {x | sublevelMass μ f (sampleMin f x) ≤ ε} := by
    ext x
    have hsum := sublevelMass_add_superlevelMass_eq_one μ hf (sampleMin f x)
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact sampleMin_sublevelMass_le_confidence μ hf N hε0 hε1

/-- Conditional specialization of
`PaperLib.ProbabilityTheory.sampleMin_sublevelMass_le_confidence` to `μ = ν[|S]` expressed via
`PaperLib.ProbabilityTheory.volumeFraction` and `PaperLib.ProbabilityTheory.sampleArgmin`. -/
theorem cond_sampleMin_volumeFraction_confidence
    {α : Type*} [MeasurableSpace α] (ν : Measure α) {S : Set α}
    (hS : MeasurableSet S) (hS0 : ν S ≠ 0) (hStop : ν S ≠ ⊤)
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ ν[|S]).real
        {x | volumeFraction ν S {y ∈ S | f y < f (sampleArgmin f x)} ≤ ε} := by
  have : IsProbabilityMeasure (ν[|S]) := cond_isProbabilityMeasure_of_finite hS0 hStop
  have heq :
      {x : Fin N → α | volumeFraction ν S {y ∈ S | f y < f (sampleArgmin f x)} ≤ ε} =
        {x | sublevelMass (ν[|S]) f (sampleMin f x) ≤ ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, apply_sampleArgmin, sublevelMass_cond_eq_volumeFraction ν hS]
  rw [heq]
  exact sampleMin_sublevelMass_le_confidence (ν[|S]) hf N hε0 hε1

/-- Finite-uniform specialization of
`PaperLib.ProbabilityTheory.sampleMin_sublevelMass_le_confidence` via
`ProbabilityTheory.uniformOn S`. -/
theorem uniformOn_sampleMin_confidence
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {S : Set α} (hSfin : S.Finite) (hSne : S.Nonempty)
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ uniformOn S).real
        {x | volumeFraction Measure.count S {y ∈ S | f y < f (sampleArgmin f x)} ≤ ε} :=
  cond_sampleMin_volumeFraction_confidence Measure.count hSfin.measurableSet
    (Measure.count_ne_zero_iff.mpr hSne) (Measure.count_apply_lt_top.mpr hSfin).ne
    hf N hε0 hε1

/-- Finite-uniform specialization expressed directly in terms of `(uniformOn S).real`. -/
theorem uniformOn_sampleMin_real_confidence
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {S : Set α} (hSfin : S.Finite) (hSne : S.Nonempty)
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ uniformOn S).real
        {x | (uniformOn S).real {y | f y < f (sampleArgmin f x)} ≤ ε} := by
  have heq :
      {x : Fin N → α | (uniformOn S).real {y | f y < f (sampleArgmin f x)} ≤ ε} =
        {x | volumeFraction Measure.count S {y ∈ S | f y < f (sampleArgmin f x)} ≤ ε} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← volumeFraction_uniformOn_eq_cond_real hSfin.measurableSet,
      ← volumeFraction_inter_self Measure.count S {y | f y < f (sampleArgmin f x)}]
    rfl
  rw [heq]
  exact uniformOn_sampleMin_confidence hSfin hSne hf N hε0 hε1

/-- **Distribution-free sample-maximum scenario confidence bound.** For `N ≥ 1` i.i.d. draws from
`μ` and `ε ∈ [0, 1]`,
`μ^{⊗ N} {x | 1 - ε ≤ leSublevelMass μ f (sampleMax f x)} ≥ 1 - (1 - ε) ^ N`. -/
theorem sampleMax_leSublevelMass_ge_confidence
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (N : ℕ) [NeZero N]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | 1 - ε ≤ leSublevelMass μ f (sampleMax f x)} := by
  have heq :
      {x : Fin N → α | 1 - ε ≤ leSublevelMass μ f (sampleMax f x)} =
        {x | 1 - ε ≤ superlevelMass μ (-f) (sampleMin (-f) x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, sampleMin_neg, superlevelMass_neg_neg]
  rw [heq]
  exact sampleMin_superlevelMass_ge_confidence μ hf.neg N hε0 hε1

/-- Real-law specialization of
`PaperLib.ProbabilityTheory.sampleMax_leSublevelMass_ge_confidence` for an arbitrary Borel
probability measure `π` on `ℝ`. -/
theorem real_sampleMax_confidence (π : Measure ℝ) [IsProbabilityMeasure π]
    (N : ℕ) [NeZero N] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ π).real
        {x | 1 - ε ≤ π.real (Set.Iic (sampleMax id x))} := by
  change 1 - (1 - ε) ^ N ≤
    (Measure.pi fun _ : Fin N ↦ π).real
      {x | 1 - ε ≤ leSublevelMass π id (sampleMax id x)}
  exact sampleMax_leSublevelMass_ge_confidence π measurable_id N hε0 hε1

/-- Real-law specialization of
`PaperLib.ProbabilityTheory.sampleMin_sublevelMass_le_confidence` for an arbitrary Borel
probability measure `π` on `ℝ`. -/
theorem real_sampleMin_confidence (π : Measure ℝ) [IsProbabilityMeasure π]
    (N : ℕ) [NeZero N] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      (Measure.pi fun _ : Fin N ↦ π).real
        {x | π.real (Set.Iio (sampleMin id x)) ≤ ε} := by
  change 1 - (1 - ε) ^ N ≤
    (Measure.pi fun _ : Fin N ↦ π).real
      {x | sublevelMass π id (sampleMin id x) ≤ ε}
  exact sampleMin_sublevelMass_le_confidence π measurable_id N hε0 hε1

/-- Sample-maximum confidence bound for mutually independent random variables `X : Fin N → Ω → α`
sharing a common law `μ`. -/
theorem hasLaw_sampleMax_confidence
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ]
    {N : ℕ} [NeZero N] {X : Fin N → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    {f : α → ℝ} (hf : Measurable f) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      P.real {ω | 1 - ε ≤ leSublevelMass μ f (sampleMax f (fun i ↦ X i ω))} := by
  have hPi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin N ↦ μ) P :=
    hX_indep.hasLaw_pi hX_law
  have hmeas : MeasurableSet {x : Fin N → α | 1 - ε ≤ leSublevelMass μ f (sampleMax f x)} :=
    (measurable_leSublevelMass_comp_sampleMax μ hf N) measurableSet_Ici
  rw [hPi.measureReal_eq hmeas]
  exact sampleMax_leSublevelMass_ge_confidence μ hf N hε0 hε1

/-- Sample-minimum confidence bound for mutually independent random variables `X : Fin N → Ω → α`
sharing a common law `μ`. -/
theorem hasLaw_sampleMin_confidence
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} [IsProbabilityMeasure μ]
    {N : ℕ} [NeZero N] {X : Fin N → Ω → α}
    (hX_indep : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) μ P)
    {f : α → ℝ} (hf : Measurable f) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ N ≤
      P.real {ω | sublevelMass μ f (sampleMin f (fun i ↦ X i ω)) ≤ ε} := by
  have hPi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin N ↦ μ) P :=
    hX_indep.hasLaw_pi hX_law
  have hmeas : MeasurableSet {x : Fin N → α | sublevelMass μ f (sampleMin f x) ≤ ε} :=
    (measurable_sublevelMass_comp_sampleMin μ hf N) measurableSet_Iic
  rw [hPi.measureReal_eq hmeas]
  exact sampleMin_sublevelMass_le_confidence μ hf N hε0 hε1

end ConfidenceBounds

/-! ### Non-Vacuity & Sharpness Witnesses -/

section Witnesses

/-- Exact evaluation of `sublevelMass` for `id` under `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem sublevelMass_uniformMeasure_zero_one (t : ℝ) :
    sublevelMass (TauCeti.Probability.uniformMeasure 0 1) id t =
      if t ≤ 0 then 0 else if t ≤ 1 then t else 1 := by
  rw [sublevelMass_apply]
  split_ifs with h0 h1
  · have hinter : {x : ℝ | id x < t} ∩ Set.Ioc 0 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, id_eq, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hlt hx0 _
      linarith
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter]
    simp
  · have hEq : {x : ℝ | id x < t} = Set.Iio t := rfl
    rw [hEq, Measure.real, TauCeti.Probability.uniformMeasure_Iio zero_lt_one h1]
    simp [le_of_not_ge h0]
  · have hlt1 : 1 < t := lt_of_not_ge h1
    have hinter : {x : ℝ | id x < t} ∩ Set.Ioc 0 1 = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, id_eq, Set.mem_Ioc, and_iff_right_iff_imp]
      intro hx
      exact hx.2.trans_lt hlt1
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
    norm_num

/-- **Sharpness witness (`Unif(0, 1]`):** for `TauCeti.Probability.uniformMeasure 0 1` and
`ε ∈ [0, 1]`, the sample-minimum confidence bound holds with exact equality `1 - (1 - ε) ^ N`. -/
theorem uniformMeasure_zero_one_sampleMin_exact
    (N : ℕ) [NeZero N] {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N ↦ TauCeti.Probability.uniformMeasure 0 1).real
        {x | sublevelMass (TauCeti.Probability.uniformMeasure 0 1) id (sampleMin id x) ≤ ε} =
      1 - (1 - ε) ^ N := by
  rcases eq_or_lt_of_le hε.2 with rfl | hε1
  · have huniv :
        {x : Fin N → ℝ |
          sublevelMass (TauCeti.Probability.uniformMeasure 0 1) id (sampleMin id x) ≤ 1} =
          Set.univ := by
      ext x
      simp [sublevelMass_le_one]
    rw [huniv, probReal_univ, sub_self, zero_pow (NeZero.ne N), sub_zero]
  · have hiff : ∀ t : ℝ,
        sublevelMass (TauCeti.Probability.uniformMeasure 0 1) id t ≤ ε ↔ t ≤ ε := by
      intro t
      rw [sublevelMass_uniformMeasure_zero_one]
      split_ifs with h0 h1
      · constructor <;> intro _
        · exact h0.trans hε.1
        · exact hε.1
      · rfl
      · constructor <;> intro h
        · exact False.elim (not_lt_of_ge h hε1)
        · exact False.elim (not_lt_of_ge h (hε1.trans (lt_of_not_ge h1)))
    have hev :
        {x : Fin N → ℝ |
          sublevelMass (TauCeti.Probability.uniformMeasure 0 1) id (sampleMin id x) ≤ ε} =
          {x | sampleMin id x ≤ ε} := by
      ext x
      exact hiff (sampleMin id x)
    have hcompl :
        ({x : Fin N → ℝ | ε < sampleMin id x} : Set (Fin N → ℝ))ᶜ =
          {x | sampleMin id x ≤ ε} := by
      ext x
      simp [not_lt]
    have hmeas : MeasurableSet {x : Fin N → ℝ | ε < sampleMin id x} :=
      (measurable_sampleMin (N := N) measurable_id) measurableSet_Ioi
    have hrect :
        {x : Fin N → ℝ | ε < sampleMin id x} =
          Set.univ.pi (fun _ : Fin N ↦ Set.Ioi ε) := by
      ext x
      simp [lt_sampleMin_iff]
    have htail :
        (TauCeti.Probability.uniformMeasure 0 1).real (Set.Ioi ε) = 1 - ε := by
      rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
        ← cdf_eq_real, TauCeti.Probability.cdf_uniformMeasure zero_lt_one ε]
      split_ifs with h0 h1
      · have : ε = 0 := le_antisymm h0 hε.1
        simp [this]
      · exact False.elim (not_lt_of_ge h1 hε1)
      · simp
    rw [hev, ← hcompl, probReal_compl_eq_one_sub hmeas, hrect, Measure.real, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rw [← Measure.real, htail]

/-- Symmetric two-point probability measure `1/2 δ_0 + 1/2 δ_1` on `Fin 2`. -/
def finTwoBernoulli : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

/-- Unfolding equation for `PaperLib.ProbabilityTheory.finTwoBernoulli`. -/
theorem finTwoBernoulli_def :
    finTwoBernoulli =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
  rfl

/-- `PaperLib.ProbabilityTheory.finTwoBernoulli` is a probability measure. -/
instance isProbabilityMeasure_finTwoBernoulli : IsProbabilityMeasure finTwoBernoulli := by
  refine ⟨?_⟩
  rw [finTwoBernoulli_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, mul_one, ENNReal.add_halves]

/-- Exact evaluation of the discrete two-point witness at `N = 1`, `ε = 1 / 4`. -/
theorem finTwo_bernoulli_sampleMin_eq :
    (Measure.pi fun _ : Fin 1 ↦ finTwoBernoulli).real
        {x | sublevelMass finTwoBernoulli (fun i : Fin 2 ↦ (i : ℝ))
          (sampleMin (fun i : Fin 2 ↦ (i : ℝ)) x) ≤ 1 / 4} =
      1 / 2 := by
  let f : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  have hsub0 : sublevelMass finTwoBernoulli f 0 = 0 := by
    have hempty : {i : Fin 2 | f i < 0} = ∅ := by
      ext i
      fin_cases i <;> simp [f]
    rw [sublevelMass_apply, hempty, measureReal_empty]
  have hsub1 : sublevelMass finTwoBernoulli f 1 = 1 / 2 := by
    have hset : {i : Fin 2 | f i < 1} = {0} := by
      ext i
      fin_cases i <;> simp [f]
    rw [sublevelMass_apply, hset, Measure.real, finTwoBernoulli_def, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2)))]
    norm_num
  have hevent :
      {x : Fin 1 → Fin 2 | sublevelMass finTwoBernoulli f (sampleMin f x) ≤ 1 / 4} =
        Set.univ.pi (fun _ : Fin 1 ↦ ({0} : Set (Fin 2))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, true_implies]
    have hmin : sampleMin f x = f (x 0) := by
      refine le_antisymm (sampleMin_le f x 0) ?_
      rw [le_sampleMin_iff]
      intro i
      rw [Fin.eq_zero i]
    rw [hmin]
    have h01 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases h01 (x 0) with hx0 | hx0
    · simp [hx0, f, hsub0]
    · simp [hx0, f, hsub1]
      norm_num
  rw [hevent, Measure.real, Measure.pi_pi]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  rw [finTwoBernoulli_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_singleton 0),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    Set.indicator_of_notMem (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2)))]
  norm_num

/-- **Discrete atomic slack witness:** for `finTwoBernoulli` on `Fin 2` at `N = 1`, `ε = 1 / 4`,
the empirical-minimum confidence probability (`1 / 2`) strictly exceeds the universal lower bound
(`1 / 4`). -/
theorem finTwo_bernoulli_sampleMin_strict :
    (1 : ℝ) - (1 - 1 / 4) ^ 1 <
      (Measure.pi fun _ : Fin 1 ↦ finTwoBernoulli).real
        {x | sublevelMass finTwoBernoulli (fun i : Fin 2 ↦ (i : ℝ))
          (sampleMin (fun i : Fin 2 ↦ (i : ℝ)) x) ≤ 1 / 4} := by
  rw [finTwo_bernoulli_sampleMin_eq]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
