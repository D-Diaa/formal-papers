module

public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.FiniteExhaustion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.Variance

/-!
# Infinite Urn Occupancy and Independent Bernoulli/Poisson/Exponential Moments

This module develops the foundational occupancy, moment, and Poissonization API for infinite urn
models on a countable index type `ι`.

For a trajectory `x : ℕ → ι`, `PaperLib.ProbabilityTheory.occupiedSet x n` is the set of distinct
urns visited before time `n`, and `PaperLib.ProbabilityTheory.occupiedCount x n` is its cardinality
(`Set.ncard`), avoiding decidable-equality typeclass clutter in public signatures while providing
`Finset` bridge lemmas when `[DecidableEq ι]` is available.

For any nonnegative summable rate family `r : ι → ℝ`, `PaperLib.ProbabilityTheory.poissonUrnMean`
and `PaperLib.ProbabilityTheory.poissonUrnVariance` record the deterministic Poissonized mean
`∑' i, (1 - Real.exp (-r i * t))` and variance
`∑' i, Real.exp (-r i * t) * (1 - Real.exp (-r i * t))`, together with scaling, global
Lipschitz continuity, and second-order Taylor bounds. These match the exact mean and variance of
any countable independent family of hitting events, including exponential arrival times, independent
Poisson counts, and discrete i.i.d. urn throws stopped at an independent Poisson horizon (the
Poissonization thinning theorem).

## Main declarations

* `PaperLib.ProbabilityTheory.occupiedSet`, `PaperLib.ProbabilityTheory.occupiedCount`:
  discrete-time occupied urn set and count, pathwise `1`-Lipschitz bound
  `PaperLib.ProbabilityTheory.abs_occupiedCount_sub_le`, and measurability
  `PaperLib.ProbabilityTheory.measurable_occupiedCount`.
* `PaperLib.ProbabilityTheory.poissonUrnMean`, `PaperLib.ProbabilityTheory.poissonUrnVariance`:
  deterministic Poissonized mean and variance functions with scaling, Lipschitz continuity, and
  second-order increment estimates.
* `PaperLib.ProbabilityTheory.ae_finite_setOf_mem_of_summable`,
  `PaperLib.ProbabilityTheory.memLp_ncard_setOf_mem`,
  `PaperLib.ProbabilityTheory.integral_ncard_setOf_mem`,
  `PaperLib.ProbabilityTheory.variance_ncard_setOf_mem`: almost-sure finiteness,
  square-integrability, and exact mean and variance for countable independent Bernoulli occupancy
  indicators, specialized to exponential arrival times and independent Poisson counts.

## Formalization notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Elementary analytical inequalities -/

section ElementaryBounds

/-- For `x ≥ 0`, `0 ≤ 1 - Real.exp (-x)`. -/
lemma one_sub_exp_neg_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Real.exp (-x) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

/-- For `x ≥ 0`, `1 - Real.exp (-x) ≤ x`. -/
private lemma one_sub_exp_neg_le {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  linarith [Real.add_one_le_exp (-x)]

/-- For any `x : ℝ`, `Real.exp (-x) * (1 - Real.exp (-x)) ≤ 1 / 4`. -/
private lemma exp_neg_mul_one_sub_exp_neg_le_quarter (x : ℝ) :
    Real.exp (-x) * (1 - Real.exp (-x)) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (Real.exp (-x) - 1 / 2)]

/-- For `x ≥ 0`, `Real.exp (-x) * (1 - Real.exp (-x)) ≤ x`. -/
lemma exp_neg_mul_one_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) * (1 - Real.exp (-x)) ≤ x := by
  have h0 : 0 ≤ 1 - Real.exp (-x) := one_sub_exp_neg_nonneg hx
  have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  calc
    Real.exp (-x) * (1 - Real.exp (-x)) ≤ 1 * (1 - Real.exp (-x)) :=
      mul_le_mul_of_nonneg_right hexp h0
    _ ≤ x := by simpa only [one_mul] using one_sub_exp_neg_le

private lemma exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hderiv : ∀ u : ℝ, HasDerivAt f (Real.exp (-u) - (1 - u)) u := fun u ↦ by
    have ha : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 : ℝ) * u ^ (2 - 1) / 2) u :=
      (hasDerivAt_pow 2 u).div_const (2 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + u) u := by
      have hab := ha.fun_add hb
      have hval : (0 - 1 : ℝ) + 2 * u ^ (2 - 1) / 2 = -1 + u := by ring
      rwa [hval] at hab
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
    have hsub := h1.fun_sub h2
    have hval2 : (-1 + u) - (-Real.exp (-u)) = Real.exp (-u) - (1 - u) := by ring
    rwa [hval2] at hsub
  have hmono : Monotone f := monotone_of_hasDerivAt_nonneg hderiv fun u ↦ by
    change 0 ≤ Real.exp (-u) - (1 - u)
    linarith [Real.add_one_le_exp (-u)]
  have hf0 : f 0 ≤ f x := hmono hx
  dsimp [f] at hf0
  norm_num at hf0
  linarith

/-- Lower bound `0 ≤ Real.exp (-(n : ℝ) * p) - (1 - p) ^ n` for `p ∈ [0, 1]` and `n : ℕ`. -/
lemma exp_neg_nat_mul_sub_one_sub_pow_nonneg {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    0 ≤ Real.exp (-(n : ℝ) * p) - (1 - p) ^ n := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow : (1 - p) ^ n ≤ (Real.exp (-p)) ^ n :=
    pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1 n
  rw [← Real.exp_nat_mul] at hpow
  simpa only [neg_mul, mul_neg, sub_nonneg] using hpow

/-- Upper bound `Real.exp (-(n : ℝ) * p) - (1 - p) ^ n ≤ p` for `p ∈ [0, 1]` and `n : ℕ`. -/
lemma exp_neg_nat_mul_sub_one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Real.exp (-(n : ℝ) * p) - (1 - p) ^ n ≤ p := by
  induction n with
  | zero => simp [hp0]
  | succ n ih =>
    have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1p1 : 1 - p ≤ 1 := sub_le_self 1 hp0
    have hdiff_nonneg : 0 ≤ Real.exp (-p) - (1 - p) := by
      linarith [Real.add_one_le_exp (-p)]
    have hdiff_le : Real.exp (-p) - (1 - p) ≤ p ^ 2 / 2 := by
      linarith [exp_neg_le_one_sub_add_sq_div_two hp0]
    have hexp_eq : Real.exp (-((n + 1 : ℕ) : ℝ) * p) = Real.exp (-p) * Real.exp (-(n : ℝ) * p) := by
      rw [Nat.cast_add, Nat.cast_one]
      have harg : -(↑n + 1) * p = -p + -(↑n * p) := by ring
      rw [harg, Real.exp_add]
      ring_nf
    have hdecomp :
        Real.exp (-((n + 1 : ℕ) : ℝ) * p) - (1 - p) ^ (n + 1) =
          Real.exp (-p) * (Real.exp (-(n : ℝ) * p) - (1 - p) ^ n) +
            (Real.exp (-p) - (1 - p)) * (1 - p) ^ n := by
      rw [hexp_eq, pow_succ']
      ring
    rw [hdecomp]
    have hterm1 :
        Real.exp (-p) * (Real.exp (-(n : ℝ) * p) - (1 - p) ^ n) ≤ Real.exp (-p) * p :=
      mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
    have hterm2 : (Real.exp (-p) - (1 - p)) * (1 - p) ^ n ≤ p ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_one₀ h1p0 h1p1) hdiff_nonneg).trans (by
        simpa only [mul_one] using hdiff_le)
    have hpoly : Real.exp (-p) * p + p ^ 2 / 2 ≤ p := by
      have hquad : Real.exp (-p) + p / 2 ≤ 1 := by
        have hstep := exp_neg_le_one_sub_add_sq_div_two hp0
        nlinarith [hstep]
      nlinarith [hquad]
    linarith

private lemma abs_one_sub_exp_neg_sub_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(1 - Real.exp (-x)) - (1 - Real.exp (-y))| ≤ |x - y| := by
  have h1 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have hbd : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      ring_nf
    rw [hbd]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
      (one_sub_exp_neg_nonneg (sub_nonneg.mpr hab))).trans
      (by simpa only [one_mul] using one_sub_exp_neg_le)
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [h1 x y hx hxy]
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (neg_le_neg hyx)]),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    linarith [h1 y x hy hyx]

private lemma abs_exp_neg_mul_sub_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) * (1 - Real.exp (-x)) - Real.exp (-y) * (1 - Real.exp (-y))| ≤ |x - y| := by
  have hlip : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      |u * (1 - u) - v * (1 - v)| ≤ |u - v| := by
    intro u v hu0 hu1 hv0 hv1
    have hfac : u * (1 - u) - v * (1 - v) = (1 - (u + v)) * (u - v) := by ring
    rw [hfac, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    rw [abs_le]
    constructor <;> linarith
  have hexp_x : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hexp_y : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  refine (hlip _ _ (Real.exp_pos _).le hexp_x (Real.exp_pos _).le hexp_y).trans ?_
  simpa [sub_sub_sub_cancel_left, abs_sub_comm] using abs_one_sub_exp_neg_sub_le x y hx hy

end ElementaryBounds

/-! ### Discrete-time urn occupancy -/

section DiscreteOccupancy

variable {ι Ω : Type*}

/-- The set of urns occupied strictly before step `n` along a sequence `x : ℕ → ι`. -/
@[expose] def occupiedSet (x : ℕ → ι) (n : ℕ) : Set ι :=
  x '' Set.Iio n

/-- Definitional equality for `PaperLib.ProbabilityTheory.occupiedSet`. -/
lemma occupiedSet_def (x : ℕ → ι) (n : ℕ) :
    occupiedSet x n = x '' Set.Iio n := rfl

/-- Membership characterization `i ∈ occupiedSet x n ↔ ∃ k < n, x k = i`. -/
@[grind =]
lemma mem_occupiedSet_iff (x : ℕ → ι) (n : ℕ) (i : ι) :
    i ∈ occupiedSet x n ↔ ∃ k < n, x k = i := Iff.rfl

/-- At horizon `0`, no urns are occupied. -/
@[simp, grind =]
lemma occupiedSet_zero (x : ℕ → ι) : occupiedSet x 0 = ∅ := by
  ext i
  simp [mem_occupiedSet_iff]

/-- One-step recurrence `occupiedSet x (n + 1) = insert (x n) (occupiedSet x n)`. -/
lemma occupiedSet_succ (x : ℕ → ι) (n : ℕ) :
    occupiedSet x (n + 1) = insert (x n) (occupiedSet x n) := by
  ext i
  simp only [mem_occupiedSet_iff, mem_insert_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact Or.inr ⟨k, hk', rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩

/-- Monotonicity of `n ↦ occupiedSet x n`. -/
lemma occupiedSet_mono (x : ℕ → ι) : Monotone (occupiedSet x) := by
  intro m n hmn i ⟨k, hk, hki⟩
  exact ⟨k, hk.trans_le hmn, hki⟩

/-- `occupiedSet x n` is finite for every `x : ℕ → ι` and `n : ℕ`. -/
lemma finite_occupiedSet (x : ℕ → ι) (n : ℕ) : (occupiedSet x n).Finite :=
  (Set.finite_lt_nat n).image x

/-- Bridge between `occupiedSet` and `Finset.image` when `[DecidableEq ι]` is available. -/
lemma coe_image_range_eq_occupiedSet [DecidableEq ι] (x : ℕ → ι) (n : ℕ) :
    (((Finset.range n).image x : Finset ι) : Set ι) = occupiedSet x n := by
  ext i
  simp [mem_occupiedSet_iff]

/-- The number of distinct urns occupied strictly before step `n` along `x : ℕ → ι`. -/
@[expose] noncomputable def occupiedCount (x : ℕ → ι) (n : ℕ) : ℕ :=
  (occupiedSet x n).ncard

/-- Definitional equality for `PaperLib.ProbabilityTheory.occupiedCount`. -/
lemma occupiedCount_def (x : ℕ → ι) (n : ℕ) :
    occupiedCount x n = (occupiedSet x n).ncard := rfl

/-- At horizon `0`, the occupied urn count is `0`. -/
@[simp, grind =]
lemma occupiedCount_zero (x : ℕ → ι) : occupiedCount x 0 = 0 := by
  simp [occupiedCount_def]

/-- Bridge between `occupiedCount` and `Finset.card` when `[DecidableEq ι]` is available. -/
lemma occupiedCount_eq_card_image_range [DecidableEq ι] (x : ℕ → ι) (n : ℕ) :
    occupiedCount x n = ((Finset.range n).image x).card := by
  rw [occupiedCount_def, ← coe_image_range_eq_occupiedSet x n, Set.ncard_coe_finset]

/-- Horizon upper bound `occupiedCount x n ≤ n`. -/
lemma occupiedCount_le (x : ℕ → ι) (n : ℕ) : occupiedCount x n ≤ n := by
  classical
  rw [occupiedCount_eq_card_image_range]
  exact Finset.card_image_le.trans_eq (Finset.card_range n)

/-- One-step recurrence for `PaperLib.ProbabilityTheory.occupiedCount`. -/
lemma occupiedCount_succ_eq_ite (x : ℕ → ι) (n : ℕ) [Decidable (x n ∈ occupiedSet x n)] :
    occupiedCount x (n + 1) =
      if x n ∈ occupiedSet x n then occupiedCount x n else occupiedCount x n + 1 := by
  rw [occupiedCount_def, occupiedSet_succ, Set.ncard_insert_eq_ite (finite_occupiedSet x n)]
  rfl

/-- Stepwise bound `occupiedCount x (n + 1) ≤ occupiedCount x n + 1`. -/
lemma occupiedCount_succ_le (x : ℕ → ι) (n : ℕ) :
    occupiedCount x (n + 1) ≤ occupiedCount x n + 1 := by
  classical
  rw [occupiedCount_succ_eq_ite]
  split_ifs <;> omega

/-- Monotonicity of `n ↦ occupiedCount x n`. -/
lemma occupiedCount_mono (x : ℕ → ι) : Monotone (occupiedCount x) := by
  intro m n hmn
  exact Set.ncard_le_ncard (occupiedSet_mono x hmn) (finite_occupiedSet x n)

/-- Increment upper bound `occupiedCount x (m + k) ≤ occupiedCount x m + k`. -/
lemma occupiedCount_add_le (x : ℕ → ι) (m k : ℕ) :
    occupiedCount x (m + k) ≤ occupiedCount x m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact (occupiedCount_succ_le x (m + k)).trans (Nat.add_le_add_right ih 1)

/-- Pathwise `1`-Lipschitz bound for `occupiedCount` in `ℕ`. -/
lemma natAbs_occupiedCount_sub_le (x : ℕ → ι) (m n : ℕ) :
    ((occupiedCount x m : ℤ) - occupiedCount x n).natAbs ≤ ((m : ℤ) - n).natAbs := by
  rcases le_total m n with hmn | hnm
  · have hle : occupiedCount x m ≤ occupiedCount x n := occupiedCount_mono x hmn
    have hadd : occupiedCount x n ≤ occupiedCount x m + (n - m) := by
      simpa [Nat.add_sub_cancel' hmn] using occupiedCount_add_le x m (n - m)
    omega
  · have hle : occupiedCount x n ≤ occupiedCount x m := occupiedCount_mono x hnm
    have hadd : occupiedCount x m ≤ occupiedCount x n + (m - n) := by
      simpa [Nat.add_sub_cancel' hnm] using occupiedCount_add_le x n (m - n)
    omega

/-- Pathwise `1`-Lipschitz bound for `(occupiedCount x · : ℕ → ℝ)`. -/
lemma abs_occupiedCount_sub_le (x : ℕ → ι) (m n : ℕ) :
    |(occupiedCount x m : ℝ) - (occupiedCount x n : ℝ)| ≤ |(m : ℝ) - (n : ℝ)| := by
  have h := natAbs_occupiedCount_sub_le x m n
  have hcast : (((occupiedCount x m : ℤ) - occupiedCount x n).natAbs : ℝ) ≤
      (((m : ℤ) - n).natAbs : ℝ) := by exact_mod_cast h
  simpa [Int.cast_sub, Int.cast_natCast] using hcast

/-- Measurability of the event `{ω | i ∈ occupiedSet (fun k ↦ X k ω) n}`. -/
lemma measurableSet_mem_occupiedSet [MeasurableSpace Ω] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ k, Measurable (X k))
    (n : ℕ) (i : ι) :
    MeasurableSet {ω | i ∈ occupiedSet (fun k ↦ X k ω) n} := by
  have heq : {ω | i ∈ occupiedSet (fun k ↦ X k ω) n} =
      ⋃ k ∈ Finset.range n, X k ⁻¹' {i} := by
    ext ω
    simp [mem_occupiedSet_iff, Finset.mem_range]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦ (hX k) (measurableSet_singleton i)

/-- Measurability of the discrete occupancy count `ω ↦ occupiedCount (fun k ↦ X k ω) n` for
measurable draws into a countable discrete space. -/
@[fun_prop]
lemma measurable_occupiedCount [MeasurableSpace Ω] [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {X : ℕ → Ω → ι} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable fun ω ↦ occupiedCount (fun k ↦ X k ω) n := by
  have hslice : Measurable fun ω (k : Fin n) ↦ X k ω :=
    measurable_pi_iff.mpr fun k ↦ hX k
  have hcard : Measurable fun v : Fin n → ι ↦ (Set.range v).ncard :=
    measurable_of_countable _
  have heq : (fun ω ↦ occupiedCount (fun k ↦ X k ω) n) =
      (fun v : Fin n → ι ↦ (Set.range v).ncard) ∘ (fun ω (k : Fin n) ↦ X k ω) := by
    ext ω
    simp only [Function.comp_apply, occupiedCount_def]
    congr 1
    ext i
    simp only [mem_occupiedSet_iff, Set.mem_range]
    exact ⟨fun ⟨k, hk, hki⟩ ↦ ⟨⟨k, hk⟩, hki⟩, fun ⟨k, hki⟩ ↦ ⟨k.1, k.2, hki⟩⟩
  rw [heq]
  exact hcard.comp hslice

end DiscreteOccupancy

/-! ### Poissonized mean and variance functions -/

section PoissonizedMoments

variable {ι : Type*}

/-- Deterministic Poissonized expected occupancy `∑' i, (1 - Real.exp (-r i * t))` for rates
`r : ι → ℝ` at horizon `t : ℝ`. -/
@[expose] noncomputable def poissonUrnMean (r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, (1 - Real.exp (-r i * t))

/-- Definitional equality for `PaperLib.ProbabilityTheory.poissonUrnMean`. -/
lemma poissonUrnMean_def (r : ι → ℝ) (t : ℝ) :
    poissonUrnMean r t = ∑' i, (1 - Real.exp (-r i * t)) := rfl

/-- Deterministic Poissonized occupancy variance
`∑' i, Real.exp (-r i * t) * (1 - Real.exp (-r i * t))` for rates `r : ι → ℝ` at horizon `t`. -/
@[expose] noncomputable def poissonUrnVariance (r : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, Real.exp (-r i * t) * (1 - Real.exp (-r i * t))

/-- Definitional equality for `PaperLib.ProbabilityTheory.poissonUrnVariance`. -/
lemma poissonUrnVariance_def (r : ι → ℝ) (t : ℝ) :
    poissonUrnVariance r t = ∑' i, Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) := rfl

/-- At `t = 0`, `poissonUrnMean r 0 = 0`. -/
@[simp, grind =]
lemma poissonUrnMean_zero (r : ι → ℝ) : poissonUrnMean r 0 = 0 := by
  simp [poissonUrnMean_def]

/-- At `t = 0`, `poissonUrnVariance r 0 = 0`. -/
@[simp, grind =]
lemma poissonUrnVariance_zero (r : ι → ℝ) : poissonUrnVariance r 0 = 0 := by
  simp [poissonUrnVariance_def]

/-- Summability of the Poissonized mean series whenever `r ≥ 0`, `Summable r`, and `0 ≤ t`. -/
lemma summable_one_sub_exp_neg_mul {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable fun i ↦ 1 - Real.exp (-r i * t) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by
      simpa only [neg_mul] using one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) ht))
    (fun i ↦ ?_) (hr.mul_right t)
  simpa only [neg_mul] using one_sub_exp_neg_le (x := r i * t)

/-- Summability of the Poissonized variance series whenever `r ≥ 0`, `Summable r`, and `0 ≤ t`. -/
lemma summable_exp_neg_mul_one_sub_exp_neg_mul {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i)
    (hr : Summable r) {t : ℝ} (ht : 0 ≤ t) :
    Summable fun i ↦ Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ by
      simpa only [neg_mul] using
        mul_nonneg (Real.exp_pos _).le (one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) ht)))
    (fun i ↦ ?_) (hr.mul_right t)
  simpa only [neg_mul] using exp_neg_mul_one_sub_exp_neg_le (mul_nonneg (hr₀ i) ht)

/-- Nonnegativity of `poissonUrnMean`. -/
lemma poissonUrnMean_nonneg {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonUrnMean r t :=
  tsum_nonneg fun i ↦ by simpa only [neg_mul] using one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) ht)

/-- Linear upper bound `poissonUrnMean r t ≤ (∑' i, r i) * t`. -/
lemma poissonUrnMean_le_tsum_mul {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {t : ℝ} (ht : 0 ≤ t) :
    poissonUrnMean r t ≤ (∑' i, r i) * t := by
  rw [poissonUrnMean_def, ← tsum_mul_right]
  refine (summable_one_sub_exp_neg_mul hr₀ hr ht).tsum_le_tsum (fun i ↦ ?_) (hr.mul_right t)
  simpa only [neg_mul] using one_sub_exp_neg_le (x := r i * t)

/-- Nonnegativity of `poissonUrnVariance`. -/
lemma poissonUrnVariance_nonneg {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ poissonUrnVariance r t :=
  tsum_nonneg fun i ↦ by
    simpa only [neg_mul] using
      mul_nonneg (Real.exp_pos _).le (one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) ht))

/-- Domination `poissonUrnVariance r t ≤ poissonUrnMean r t`. -/
lemma poissonUrnVariance_le_poissonUrnMean {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {t : ℝ} (ht : 0 ≤ t) :
    poissonUrnVariance r t ≤ poissonUrnMean r t := by
  refine (summable_exp_neg_mul_one_sub_exp_neg_mul hr₀ hr ht).tsum_le_tsum (fun i ↦ ?_)
    (summable_one_sub_exp_neg_mul hr₀ hr ht)
  refine mul_le_of_le_one_left ?_ (Real.exp_le_one_iff.mpr (by nlinarith [hr₀ i]))
  simpa only [neg_mul] using one_sub_exp_neg_nonneg (mul_nonneg (hr₀ i) ht)

/-- Scaling invariance `poissonUrnMean (fun i ↦ c * r i) t = poissonUrnMean r (c * t)`. -/
lemma poissonUrnMean_smul (c : ℝ) (r : ι → ℝ) (t : ℝ) :
    poissonUrnMean (fun i ↦ c * r i) t = poissonUrnMean r (c * t) := by
  simp only [poissonUrnMean_def]
  congr 1 with i
  ring_nf

/-- Scaling invariance `poissonUrnVariance (fun i ↦ c * r i) t = poissonUrnVariance r (c * t)`. -/
lemma poissonUrnVariance_smul (c : ℝ) (r : ι → ℝ) (t : ℝ) :
    poissonUrnVariance (fun i ↦ c * r i) t = poissonUrnVariance r (c * t) := by
  simp only [poissonUrnVariance_def]
  congr 1 with i
  ring_nf

/-- Monotonicity of `t ↦ poissonUrnMean r t` on `[0, ∞)`. -/
lemma poissonUrnMean_mono {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    poissonUrnMean r s ≤ poissonUrnMean r t := by
  refine (summable_one_sub_exp_neg_mul hr₀ hr hs).tsum_le_tsum (fun i ↦ ?_)
    (summable_one_sub_exp_neg_mul hr₀ hr (hs.trans hst))
  have hmul : -r i * t ≤ -r i * s := by nlinarith [hr₀ i]
  linarith [Real.exp_le_exp.mpr hmul]

/-- Global `(∑' i, r i)`-Lipschitz continuity of `poissonUrnMean r` on `[0, ∞)`. -/
lemma abs_poissonUrnMean_sub_le {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |poissonUrnMean r t - poissonUrnMean r s| ≤ (∑' i, r i) * |t - s| := by
  have hsub := (summable_one_sub_exp_neg_mul hr₀ hr ht).hasSum.sub
    (summable_one_sub_exp_neg_mul hr₀ hr hs).hasSum
  have hdiff :
      poissonUrnMean r t - poissonUrnMean r s =
        ∑' i, ((1 - Real.exp (-r i * t)) - (1 - Real.exp (-r i * s))) := by
    simpa only [poissonUrnMean_def] using hsub.tsum_eq.symm
  rw [hdiff]
  have hterm_bd : ∀ i,
      |(1 - Real.exp (-r i * t)) - (1 - Real.exp (-r i * s))| ≤ r i * |t - s| := fun i ↦ by
    simpa only [neg_mul, ← mul_sub, abs_mul, abs_of_nonneg (hr₀ i)] using
      abs_one_sub_exp_neg_sub_le (r i * t) (r i * s) (mul_nonneg (hr₀ i) ht)
        (mul_nonneg (hr₀ i) hs)
  have hsum_abs : Summable fun i ↦ |(1 - Real.exp (-r i * t)) - (1 - Real.exp (-r i * s))| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_bd (hr.mul_right |t - s|)
  have hnorm :
      |∑' i, ((1 - Real.exp (-r i * t)) - (1 - Real.exp (-r i * s)))| ≤
        ∑' i, |(1 - Real.exp (-r i * t)) - (1 - Real.exp (-r i * s))| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun i ↦ (1 - Real.exp (-r i * t)) - (1 - Real.exp (-r i * s)))
        (by simpa only [Real.norm_eq_abs] using hsum_abs)
  refine hnorm.trans ?_
  rw [← tsum_mul_right]
  exact hsum_abs.tsum_le_tsum hterm_bd (hr.mul_right |t - s|)

/-- Global `(∑' i, r i)`-Lipschitz continuity of `poissonUrnVariance r` on `[0, ∞)`. -/
lemma abs_poissonUrnVariance_sub_le {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |poissonUrnVariance r t - poissonUrnVariance r s| ≤ (∑' i, r i) * |t - s| := by
  have hsub := (summable_exp_neg_mul_one_sub_exp_neg_mul hr₀ hr ht).hasSum.sub
    (summable_exp_neg_mul_one_sub_exp_neg_mul hr₀ hr hs).hasSum
  have hdiff :
      poissonUrnVariance r t - poissonUrnVariance r s =
        ∑' i, (Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) -
          Real.exp (-r i * s) * (1 - Real.exp (-r i * s))) := by
    simpa only [poissonUrnVariance_def] using hsub.tsum_eq.symm
  rw [hdiff]
  have hterm_bd : ∀ i,
      |Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) -
        Real.exp (-r i * s) * (1 - Real.exp (-r i * s))| ≤ r i * |t - s| := fun i ↦ by
    simpa only [neg_mul, ← mul_sub, abs_mul, abs_of_nonneg (hr₀ i)] using
      abs_exp_neg_mul_sub_le (r i * t) (r i * s) (mul_nonneg (hr₀ i) ht)
        (mul_nonneg (hr₀ i) hs)
  have hsum_abs : Summable fun i ↦
      |Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) -
        Real.exp (-r i * s) * (1 - Real.exp (-r i * s))| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_bd (hr.mul_right |t - s|)
  have hnorm :
      |∑' i, (Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) -
          Real.exp (-r i * s) * (1 - Real.exp (-r i * s)))| ≤
        ∑' i, |Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) -
          Real.exp (-r i * s) * (1 - Real.exp (-r i * s))| := by
    simpa only [Real.norm_eq_abs] using
      norm_tsum_le_tsum_norm (f := fun i ↦ Real.exp (-r i * t) * (1 - Real.exp (-r i * t)) -
        Real.exp (-r i * s) * (1 - Real.exp (-r i * s)))
        (by simpa only [Real.norm_eq_abs] using hsum_abs)
  refine hnorm.trans ?_
  rw [← tsum_mul_right]
  exact hsum_abs.tsum_le_tsum hterm_bd (hr.mul_right |t - s|)

/-- Second-order Taylor remainder bound for `poissonUrnMean r` on `[0, ∞)`:
`0 ≤ poissonUrnMean r s + (∑' i, r i * Real.exp (-r i * s)) * (t - s) - poissonUrnMean r t`
and this discrepancy is at most `1 / 2 * (∑' i, r i ^ 2) * (t - s) ^ 2`. -/
lemma poissonUrnMean_linear_sub_le {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ poissonUrnMean r s + (∑' i, r i * Real.exp (-r i * s)) * (t - s) - poissonUrnMean r t ∧
      poissonUrnMean r s + (∑' i, r i * Real.exp (-r i * s)) * (t - s) - poissonUrnMean r t ≤
        1 / 2 * (∑' i, r i ^ 2) * (t - s) ^ 2 := by
  have hr_exp : Summable fun i ↦ r i * Real.exp (-r i * s) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hr₀ i) (Real.exp_pos _).le)
      (fun i ↦ mul_le_of_le_one_right (hr₀ i) (Real.exp_le_one_iff.mpr (by nlinarith [hr₀ i])))
      hr
  have hr_sq : Summable fun i ↦ r i ^ 2 := by
    have hbd : ∀ i, r i ^ 2 ≤ (∑' j, r j) * r i := fun i ↦ by
      rw [sq, mul_comm]
      exact mul_le_mul_of_nonneg_right (hr.le_tsum i fun j _ ↦ hr₀ j) (hr₀ i)
    exact Summable.of_nonneg_of_le (fun i ↦ sq_nonneg (r i)) hbd (hr.mul_left _)
  have hterm : ∀ i,
      (1 - Real.exp (-r i * s)) + (r i * Real.exp (-r i * s)) * (t - s) -
        (1 - Real.exp (-r i * t)) =
          Real.exp (-r i * s) * (Real.exp (-r i * (t - s)) - 1 + r i * (t - s)) := fun i ↦ by
    have hexp : Real.exp (-r i * t) = Real.exp (-r i * s) * Real.exp (-r i * (t - s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    ring
  have hterm_nonneg : ∀ i,
      0 ≤ (1 - Real.exp (-r i * s)) + (r i * Real.exp (-r i * s)) * (t - s) -
        (1 - Real.exp (-r i * t)) := fun i ↦ by
    rw [hterm i]
    refine mul_nonneg (Real.exp_pos _).le ?_
    linarith [Real.add_one_le_exp (-r i * (t - s))]
  have hterm_le : ∀ i,
      (1 - Real.exp (-r i * s)) + (r i * Real.exp (-r i * s)) * (t - s) -
        (1 - Real.exp (-r i * t)) ≤ 1 / 2 * r i ^ 2 * (t - s) ^ 2 := fun i ↦ by
    rw [hterm i]
    rcases le_total s t with hst | hts
    · have hu : 0 ≤ r i * (t - s) := mul_nonneg (hr₀ i) (sub_nonneg.mpr hst)
      have hquad : Real.exp (-(r i * (t - s))) - 1 + r i * (t - s) ≤
          (r i * (t - s)) ^ 2 / 2 := by
        linarith [exp_neg_le_one_sub_add_sq_div_two hu]
      have hexp_le : Real.exp (-r i * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr₀ i])
      calc
        Real.exp (-r i * s) * (Real.exp (-r i * (t - s)) - 1 + r i * (t - s))
            = Real.exp (-r i * s) * (Real.exp (-(r i * (t - s))) - 1 + r i * (t - s)) := by
              congr 4
              ring
        _ ≤ 1 * (Real.exp (-(r i * (t - s))) - 1 + r i * (t - s)) := by
              refine mul_le_mul_of_nonneg_right hexp_le ?_
              linarith [Real.add_one_le_exp (-(r i * (t - s)))]
        _ ≤ (r i * (t - s)) ^ 2 / 2 := by simpa only [one_mul] using hquad
        _ = 1 / 2 * r i ^ 2 * (t - s) ^ 2 := by ring
    · have hv : 0 ≤ r i * (s - t) := mul_nonneg (hr₀ i) (sub_nonneg.mpr hts)
      let φ : ℝ → ℝ := fun v ↦ v ^ 2 / 2 - (1 - Real.exp (-v) - v * Real.exp (-v))
      have hφ_deriv : ∀ v : ℝ, HasDerivAt φ (v * (1 - Real.exp (-v))) v := fun v ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) ((2 : ℝ) * v ^ (2 - 1) / 2) v :=
          (hasDerivAt_pow 2 v).div_const (2 : ℝ)
        have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-v)) v := by
          simpa only [Function.comp_def, mul_neg, mul_one] using
            (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
        have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.exp (-x))
            (1 * Real.exp (-v) + v * (-Real.exp (-v))) v := (hasDerivAt_id v).fun_mul hexp
        have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x) - x * Real.exp (-x))
            ((0 - (-Real.exp (-v))) - (1 * Real.exp (-v) + v * (-Real.exp (-v)))) v :=
          ((hasDerivAt_const v (1 : ℝ)).fun_sub hexp).fun_sub hmul
        have hsub := h1.fun_sub h2
        have hval :
            ((2 : ℝ) * v ^ (2 - 1) / 2) -
                ((0 - (-Real.exp (-v))) - (1 * Real.exp (-v) + v * (-Real.exp (-v)))) =
              v * (1 - Real.exp (-v)) := by ring
        rwa [hval] at hsub
      have hφ_mono : Monotone φ := monotone_of_hasDerivAt_nonneg hφ_deriv fun v ↦ by
        rcases le_total 0 v with hv0 | hv0
        · exact mul_nonneg hv0 (one_sub_exp_neg_nonneg hv0)
        · have hexp1 : 1 ≤ Real.exp (-v) := Real.one_le_exp (neg_nonneg.mpr hv0)
          exact mul_nonneg_of_nonpos_of_nonpos hv0 (sub_nonpos.mpr hexp1)
      have hφ0 : φ 0 ≤ φ (r i * (s - t)) := hφ_mono hv
      have hbd_v : 1 - Real.exp (-(r i * (s - t))) - r i * (s - t) * Real.exp (-(r i * (s - t))) ≤
          (r i * (s - t)) ^ 2 / 2 := by
        dsimp [φ] at hφ0
        norm_num at hφ0
        linarith
      have hexp_t_le : Real.exp (-r i * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hr₀ i])
      have hexp_eq :
          Real.exp (-r i * s) * (Real.exp (-r i * (t - s)) - 1 + r i * (t - s)) =
            Real.exp (-r i * t) *
              (1 - Real.exp (-(r i * (s - t))) - r i * (s - t) * Real.exp (-(r i * (s - t)))) := by
        have hst1 : Real.exp (-r i * s) * Real.exp (-r i * (t - s)) = Real.exp (-r i * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hst2 : Real.exp (-r i * t) * Real.exp (-(r i * (s - t))) = Real.exp (-r i * s) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hst3 : Real.exp (-r i * t) * (r i * (s - t) * Real.exp (-(r i * (s - t)))) =
            r i * (s - t) * Real.exp (-r i * s) := by
          calc
            Real.exp (-r i * t) * (r i * (s - t) * Real.exp (-(r i * (s - t))))
                = r i * (s - t) * (Real.exp (-r i * t) * Real.exp (-(r i * (s - t)))) := by ring
            _ = r i * (s - t) * Real.exp (-r i * s) := by rw [hst2]
        calc
          Real.exp (-r i * s) * (Real.exp (-r i * (t - s)) - 1 + r i * (t - s))
              = Real.exp (-r i * s) * Real.exp (-r i * (t - s)) - Real.exp (-r i * s) * 1 +
                  Real.exp (-r i * s) * (r i * (t - s)) := by ring
          _ = Real.exp (-r i * t) - Real.exp (-r i * s) +
                Real.exp (-r i * s) * (r i * (t - s)) := by
                rw [hst1, mul_one]
          _ = Real.exp (-r i * t) * 1 - Real.exp (-r i * t) * Real.exp (-(r i * (s - t))) -
                Real.exp (-r i * t) * (r i * (s - t) * Real.exp (-(r i * (s - t)))) := by
                rw [mul_one, hst2, hst3]
                ring
          _ = Real.exp (-r i * t) *
                (1 - Real.exp (-(r i * (s - t))) -
                  r i * (s - t) * Real.exp (-(r i * (s - t)))) := by
                ring
      rw [hexp_eq]
      calc
        Real.exp (-r i * t) *
            (1 - Real.exp (-(r i * (s - t))) - r i * (s - t) * Real.exp (-(r i * (s - t))))
            ≤ 1 * ((r i * (s - t)) ^ 2 / 2) := by
              refine mul_le_mul hexp_t_le hbd_v ?_ zero_le_one
              have hpos : 0 ≤ (1 - Real.exp (-(r i * (s - t))) -
                  r i * (s - t) * Real.exp (-(r i * (s - t)))) * Real.exp (r i * (s - t)) := by
                have hc :
                    (1 - Real.exp (-(r i * (s - t))) -
                        r i * (s - t) * Real.exp (-(r i * (s - t)))) *
                        Real.exp (r i * (s - t)) =
                      Real.exp (r i * (s - t)) - 1 - r i * (s - t) := by
                  have hcm :
                      (1 - Real.exp (-(r i * (s - t))) -
                          r i * (s - t) * Real.exp (-(r i * (s - t)))) *
                          Real.exp (r i * (s - t)) =
                        Real.exp (r i * (s - t)) *
                          (1 - Real.exp (-(r i * (s - t))) -
                            r i * (s - t) * Real.exp (-(r i * (s - t)))) := mul_comm _ _
                  rw [hcm, mul_sub, mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
                  have h2 :
                      Real.exp (r i * (s - t)) *
                          (r i * (s - t) * Real.exp (-(r i * (s - t)))) =
                        r i * (s - t) *
                          (Real.exp (r i * (s - t)) * Real.exp (-(r i * (s - t)))) := by ring
                  rw [h2, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
                rw [hc]
                linarith [Real.add_one_le_exp (r i * (s - t))]
              exact (mul_nonneg_iff_of_pos_right (Real.exp_pos (r i * (s - t)))).mp hpos
        _ = 1 / 2 * r i ^ 2 * (t - s) ^ 2 := by ring
  have hmean_s := summable_one_sub_exp_neg_mul hr₀ hr hs
  have hmean_t := summable_one_sub_exp_neg_mul hr₀ hr ht
  have hcomb : HasSum (fun i ↦ (1 - Real.exp (-r i * s)) + (r i * Real.exp (-r i * s)) * (t - s) -
        (1 - Real.exp (-r i * t)))
      (poissonUrnMean r s + (∑' i, r i * Real.exp (-r i * s)) * (t - s) -
        poissonUrnMean r t) := by
    simpa only [poissonUrnMean_def, tsum_mul_right] using
      (hmean_s.hasSum.add (hr_exp.hasSum.mul_right (t - s))).sub hmean_t.hasSum
  refine ⟨?_, ?_⟩
  · rw [← hcomb.tsum_eq]
    exact tsum_nonneg hterm_nonneg
  · rw [← hcomb.tsum_eq, ← tsum_mul_left, ← tsum_mul_right]
    refine hcomb.summable.tsum_le_tsum hterm_le ((hr_sq.mul_left (1 / 2)).mul_right ((t - s) ^ 2))

end PoissonizedMoments

/-! ### Independent Bernoulli occupancy counts, exponential times, and Poisson counts -/

section IndependentOccupancyMoments

variable {ι Ω : Type*}

private lemma integrable_indicator_one {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P :=
  (integrable_const (1 : ℝ)).indicator hs

private lemma memLp_indicator_one {_mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet s) (p : ℝ≥0∞) :
    MemLp (s.indicator (fun _ ↦ (1 : ℝ))) p P :=
  (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet

private lemma integral_indicator_one_eq_measureReal {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real s := by
  have h1 : (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) ω) = s.indicator (1 : Ω → ℝ) := rfl
  rw [h1, integral_indicator_one hs]

private lemma variance_indicator_one_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    Var[s.indicator (fun _ ↦ (1 : ℝ)); P] = (1 - P.real s) * P.real s := by
  have hmem : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) 2 P := memLp_indicator_one hs 2
  rw [variance_eq_sub hmem, integral_indicator_one_eq_measureReal hs]
  change ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2 ∂P - (P.real s) ^ 2 = _
  have hsq' : (fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω) ^ 2) =
      s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h : ω ∈ s <;> simp [h]
  rw [hsq', integral_indicator_one_eq_measureReal hs]
  ring

private lemma summable_measureReal_mul_compl {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ι → Set Ω}
    (hsum : Summable fun i ↦ P.real (A i)) :
    Summable fun i ↦ P.real (A i) * (1 - P.real (A i)) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg measureReal_nonneg
    (sub_nonneg.mpr measureReal_le_one)) (fun i ↦ ?_) hsum
  exact mul_le_of_le_one_right measureReal_nonneg (sub_le_self 1 measureReal_nonneg)

/-- For a countable family of measurable sets `A : ι → Set Ω` whose probabilities `P.real (A i)`
are summable, almost every `ω` belongs to only finitely many `A i`. -/
lemma ae_finite_setOf_mem_of_summable [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hsum : Summable fun i ↦ P.real (A i)) :
    ∀ᵐ ω ∂P, {i : ι | ω ∈ A i}.Finite := by
  have hmeas_ind : ∀ i : ι, AEMeasurable (fun ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) P :=
    fun i ↦ (measurable_const.indicator (hA i)).aemeasurable
  have hlin :
      ∫⁻ ω, ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P = ∑' i, P (A i) := by
    rw [lintegral_tsum hmeas_ind]
    refine tsum_congr fun i ↦ ?_
    exact lintegral_indicator_one (hA i)
  have hsum_top : ∑' i, P (A i) ≠ ∞ := by
    have heq : (fun i ↦ P (A i)) = fun i ↦ ENNReal.ofReal (P.real (A i)) := by
      ext i
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [heq]
    exact hsum.tsum_ofReal_ne_top
  have hlt : ∫⁻ ω, ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P < ∞ :=
    lt_of_eq_of_lt hlin hsum_top.lt_top
  have hae_lt : ∀ᵐ ω ∂P, ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω < ∞ :=
    ae_lt_top' (AEMeasurable.tsum hmeas_ind) hlt.ne
  filter_upwards [hae_lt] with ω hω
  by_contra hinf
  have hinf' : {i : ι | ω ∈ A i}.Infinite := hinf
  have hnot_top : ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≠ ∞ := hω.ne
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hnot_top
  obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq k
  have hsum_ge : (k : ℝ≥0∞) ≤ ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    have h1 : ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = ∑ _i ∈ s, (1 : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem : ω ∈ A i := hs_sub hi
      exact Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ≥0∞))
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
  have hle_tsum : ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
      ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    sum_le_tsum s
  exact absurd (hsum_ge.trans hle_tsum) (not_le_of_gt hk)

/-- On the event `{i : ι | ω ∈ A i}.Finite`, the real indicator sum equals `Set.ncard`. -/
lemma tsum_indicator_eq_ncard_of_finite {A : ι → Set Ω} {ω : Ω}
    (hfin : {i : ι | ω ∈ A i}.Finite) :
    ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ)) ω = ({i : ι | ω ∈ A i}.ncard : ℝ) := by
  classical
  have hsupp : (Function.support fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) =
      {i : ι | ω ∈ A i} := by
    ext i
    by_cases h : ω ∈ A i <;> simp [h]
  have hfin_supp : (Function.support fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω).Finite := by
    rwa [hsupp]
  rw [tsum_eq_sum (s := hfin_supp.toFinset) fun i hi ↦ by
    have hni : i ∉ ({i : ι | ω ∈ A i} : Set ι) := by
      intro hmem
      exact hi (hfin_supp.mem_toFinset.mpr (hsupp ▸ hmem))
    exact Set.indicator_of_notMem hni (fun _ ↦ (1 : ℝ))]
  have hsum_one : ∑ i ∈ hfin_supp.toFinset, (A i).indicator (fun _ ↦ (1 : ℝ)) ω =
      ∑ _i ∈ hfin_supp.toFinset, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ Set.indicator_of_mem ?_ (fun _ ↦ (1 : ℝ))
    have h1 := hfin_supp.mem_toFinset.mp hi
    rw [hsupp] at h1
    exact h1
  rw [hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp [hsupp]

private noncomputable def countableFinsetExhaustion (ι : Type*) [Countable ι] : ℕ → Finset ι :=
  let Kex : Set.FiniteExhaustion (Set.univ : Set ι) :=
    (Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion
  fun n ↦ (Kex.finite n).toFinset

private lemma countableFinsetExhaustion_mono (ι : Type*) [Countable ι] :
    Monotone (countableFinsetExhaustion ι) := by
  classical
  intro m n hmn i hi
  let Kex : Set.FiniteExhaustion (Set.univ : Set ι) :=
    (Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion
  exact (Kex.finite n).mem_toFinset.mpr
    (Kex.mono hmn ((Kex.finite m).mem_toFinset.mp hi))

private lemma exists_mem_countableFinsetExhaustion {ι : Type*} [Countable ι] (i : ι) :
    ∃ n : ℕ, i ∈ countableFinsetExhaustion ι n := by
  classical
  let Kex : Set.FiniteExhaustion (Set.univ : Set ι) :=
    (Set.countable_univ : (Set.univ : Set ι).Countable).finiteExhaustion
  have hi : i ∈ ⋃ n, Kex n := by
    rw [Kex.iUnion_eq]
    exact Set.mem_univ i
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hi
  exact ⟨n, (Kex.finite n).mem_toFinset.mpr hn⟩

private lemma tendsto_exhaustion_sum_indicator_ncard [Countable ι]
    {A : ι → Set Ω} {ω : Ω} (hfin : {i : ι | ω ∈ A i}.Finite) :
    Tendsto (fun n ↦ ∑ i ∈ countableFinsetExhaustion ι n,
        (A i).indicator (fun _ ↦ (1 : ℝ)) ω)
      atTop (𝓝 ({i : ι | ω ∈ A i}.ncard : ℝ)) := by
  classical
  let s := countableFinsetExhaustion ι
  have hs_mono := countableFinsetExhaustion_mono ι
  obtain ⟨N, hN⟩ : ∃ N : ℕ, {i : ι | ω ∈ A i} ⊆ (s N : Set ι) := by
    let f : {i // i ∈ hfin.toFinset} → ℕ :=
      fun i ↦ (exists_mem_countableFinsetExhaustion i.1).choose
    have hf : ∀ i, i.1 ∈ s (f i) :=
      fun i ↦ (exists_mem_countableFinsetExhaustion i.1).choose_spec
    refine ⟨hfin.toFinset.attach.sup f, fun i hi ↦ ?_⟩
    have hi' : i ∈ hfin.toFinset := hfin.mem_toFinset.mpr hi
    exact Finset.mem_coe.mpr
      (hs_mono (Finset.le_sup (Finset.mem_attach _ ⟨i, hi'⟩)) (hf ⟨i, hi'⟩))
  have hconst : ∀ n ≥ N,
      ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω = ({i : ι | ω ∈ A i}.ncard : ℝ) := by
    intro n hn
    have hsub : {i : ι | ω ∈ A i} ⊆ (s n : Set ι) :=
      hN.trans (Finset.coe_subset.mpr (hs_mono hn))
    have heq_sum :
        ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω =
          ∑ i ∈ hfin.toFinset, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_coe.mp (hsub (hfin.mem_toFinset.mp hi)))
        fun i _ hni ↦ ?_
      have hnot : ω ∉ A i := fun hmem ↦ hni (hfin.mem_toFinset.mpr hmem)
      exact Set.indicator_of_notMem hnot _
    have hsum_one : ∑ i ∈ hfin.toFinset, (A i).indicator (fun _ ↦ (1 : ℝ)) ω =
        ∑ _i ∈ hfin.toFinset, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem : ω ∈ A i := hfin.mem_toFinset.mp hi
      exact Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))
    rw [heq_sum, hsum_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    rw [Finset.mem_coe, hfin.mem_toFinset]
  exact tendsto_atTop_of_eventually_const hconst

/-- For a countable family of measurable sets `A : ι → Set Ω` with summable probabilities,
`ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)` is almost everywhere equal to
`∑' i, (A i).indicator (fun _ ↦ (1 : ℝ))` and is therefore `AEMeasurable`. -/
lemma aemeasurable_ncard_setOf_mem [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hsum : Summable fun i ↦ P.real (A i)) :
    AEMeasurable (fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)) P := by
  let s := countableFinsetExhaustion ι
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA i)
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ S n ω) atTop (𝓝 ({i : ι | ω ∈ A i}.ncard : ℝ)) := by
    filter_upwards [ae_finite_setOf_mem_of_summable hA hsum] with ω hfin
    exact tendsto_exhaustion_sum_indicator_ncard hfin
  exact aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦ (hS_meas n).aemeasurable) hae_lim

/-- Almost-sure equality between `({i | ω ∈ A i}.ncard : ℝ)` and the indicator series on a
finite measure space with summable `P.real (A i)`. -/
lemma ncard_setOf_mem_ae_eq_tsum [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hsum : Summable fun i ↦ P.real (A i)) :
    (fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)) =ᵐ[P]
      fun ω ↦ ∑' i, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
  filter_upwards [ae_finite_setOf_mem_of_summable hA hsum] with ω hfin
  exact (tsum_indicator_eq_ncard_of_finite hfin).symm

/-- Exact mean of `ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)` for any countable family of measurable
events with summable probabilities (no independence needed). -/
lemma integral_ncard_setOf_mem [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    (hsum : Summable fun i ↦ P.real (A i)) :
    ∫ ω, ({i : ι | ω ∈ A i}.ncard : ℝ) ∂P = ∑' i, P.real (A i) := by
  have hmeas_ind : ∀ i : ι, Integrable (fun ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun i ↦ integrable_indicator_one (hA i)
  have hsum_norm : Summable fun i ↦ ∫ ω, ‖(A i).indicator (fun _ ↦ (1 : ℝ)) ω‖ ∂P := by
    have heq : (fun i ↦ ∫ ω, ‖(A i).indicator (fun _ ↦ (1 : ℝ)) ω‖ ∂P) =
        fun i ↦ P.real (A i) := by
      ext i
      have hnorm : (fun ω ↦ ‖(A i).indicator (fun _ ↦ (1 : ℝ)) ω‖) =
          (A i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        by_cases h : ω ∈ A i <;> simp [h]
      rw [hnorm, integral_indicator_one_eq_measureReal (hA i)]
    rwa [heq]
  rw [integral_congr_ae (ncard_setOf_mem_ae_eq_tsum hA hsum),
    ← integral_tsum_of_summable_integral_norm hmeas_ind hsum_norm]
  refine tsum_congr fun i ↦ integral_indicator_one_eq_measureReal (hA i)

/-- Square-integrability (`MemLp ... 2 P`) of the occupancy count `ω ↦ ({i | ω ∈ A i}.ncard : ℝ)`
for mutually independent countable events with summable probabilities. -/
lemma memLp_ncard_setOf_mem [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hindep : iIndepSet A P)
    (hsum : Summable fun i ↦ P.real (A i)) :
    MemLp (fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)) 2 P := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let s := countableFinsetExhaustion ι
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA i)
  have hS_memLp : ∀ n, MemLp (S n) 2 P := fun n ↦ by
    have heq : S n = ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [S]
    rw [heq]
    exact memLp_finsetSum' _ fun i _ ↦ memLp_indicator_one (hA i) 2
  have hind_ind : iIndepFun (fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    hindep.iIndepFun_indicator
  have hae_lim : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ S n ω) atTop (𝓝 ({i : ι | ω ∈ A i}.ncard : ℝ)) := by
    filter_upwards [ae_finite_setOf_mem_of_summable hA hsum] with ω hfin
    exact tendsto_exhaustion_sum_indicator_ncard hfin
  have hS_int_le : ∀ n,
      ∫⁻ ω, ‖S n ω‖ₑ ^ (2 : ℝ) ∂P ≤
        ENNReal.ofReal ((∑' i, P.real (A i)) ^ 2 + ∑' i, P.real (A i)) := by
    intro n
    have hint_S : Integrable (fun ω ↦ (S n ω) ^ 2) P := (hS_memLp n).integrable_sq
    have hvar_S : Var[S n; P] = ∑ i ∈ s n, P.real (A i) * (1 - P.real (A i)) := by
      have hind_pair : (s n : Set ι).Pairwise fun i j ↦
          ((A i).indicator (fun _ ↦ (1 : ℝ))) ⟂ᵢ[P] ((A j).indicator (fun _ ↦ (1 : ℝ))) :=
        fun i _ j _ hij ↦ hind_ind.indepFun hij
      have heq_S : S n = ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω
        simp [S]
      rw [heq_S, IndepFun.variance_sum (fun i _ ↦ memLp_indicator_one (hA i) 2) hind_pair]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [variance_indicator_one_eq (hA i)]
      ring
    have hmean_S : ∫ ω, S n ω ∂P = ∑ i ∈ s n, P.real (A i) := by
      change ∫ ω, ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
      rw [integral_finsetSum _ fun i _ ↦ integrable_indicator_one (hA i)]
      refine Finset.sum_congr rfl fun i _ ↦ integral_indicator_one_eq_measureReal (hA i)
    have hsq_int : ∫ ω, (S n ω) ^ 2 ∂P = Var[S n; P] + (∫ ω, S n ω ∂P) ^ 2 := by
      have hv := variance_eq_sub (hS_memLp n)
      change Var[S n; P] = ∫ ω, (S n ω) ^ 2 ∂P - (∫ ω, S n ω ∂P) ^ 2 at hv
      linarith
    have hvar_le : Var[S n; P] ≤ ∑' i, P.real (A i) := by
      rw [hvar_S]
      have hterm : ∑ i ∈ s n, P.real (A i) * (1 - P.real (A i)) ≤ ∑ i ∈ s n, P.real (A i) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_of_le_one_right measureReal_nonneg (sub_le_self 1 measureReal_nonneg)
      exact hterm.trans (hsum.sum_le_tsum (s n) fun _ _ ↦ measureReal_nonneg)
    have hmean_le : ∫ ω, S n ω ∂P ≤ ∑' i, P.real (A i) := by
      rw [hmean_S]
      exact hsum.sum_le_tsum (s n) fun _ _ ↦ measureReal_nonneg
    have hsq_le : ∫ ω, (S n ω) ^ 2 ∂P ≤ (∑' i, P.real (A i)) ^ 2 + ∑' i, P.real (A i) := by
      rw [hsq_int]
      have hsq_m : (∫ ω, S n ω ∂P) ^ 2 ≤ (∑' i, P.real (A i)) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun ω ↦ Finset.sum_nonneg fun i _ ↦
          Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) hmean_le 2
      linarith
    have hl : ∫⁻ ω, ‖S n ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, (S n ω) ^ 2 ∂P) := by
      have h0 := ofReal_integral_eq_lintegral_ofReal hint_S (.of_forall fun _ ↦ sq_nonneg _)
      rw [h0]
      refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
      change ‖S n ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((S n ω) ^ 2)
      rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
    rw [hl]
    exact ENNReal.ofReal_le_ofReal hsq_le
  have hS_l2 : ∀ n, eLpNorm (S n) 2 P ≤
      (ENNReal.ofReal ((∑' i, P.real (A i)) ^ 2 + ∑' i, P.real (A i))) ^ (1 / 2 : ℝ) := by
    intro n
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (hS_meas n).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_le_rpow (hS_int_le n) (by norm_num)
  have hmem_ae : AEStronglyMeasurable (fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)) P :=
    (aemeasurable_ncard_setOf_mem hA hsum).aestronglyMeasurable
  have hle := MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto (.of_forall hS_l2)
    (fun n ↦ (hS_meas n).aestronglyMeasurable) hmem_ae hae_lim
  exact lt_of_le_of_lt hle
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

/-- Exact variance of `ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)` for mutually independent countable
events with summable probabilities. -/
lemma variance_ncard_setOf_mem [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hindep : iIndepSet A P)
    (hsum : Summable fun i ↦ P.real (A i)) :
    Var[fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ); P] = ∑' i, P.real (A i) * (1 - P.real (A i)) := by
  classical
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let s := countableFinsetExhaustion ι
  let S : ℕ → Ω → ℝ := fun n ω ↦ ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  let K : Ω → ℝ := fun ω ↦ ({i : ι | ω ∈ A i}.ncard : ℝ)
  have hK_mem : MemLp K 2 P := memLp_ncard_setOf_mem hA hindep hsum
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA i)
  have hS_memLp : ∀ n, MemLp (S n) 2 P := fun n ↦ by
    have heq : S n = ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [S]
    rw [heq]
    exact memLp_finsetSum' _ fun i _ ↦ memLp_indicator_one (hA i) 2
  have hind_ind : iIndepFun (fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    hindep.iIndepFun_indicator
  have hae_fin := ae_finite_setOf_mem_of_summable hA hsum
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 (K ω)) := by
    filter_upwards [hae_fin] with ω hfin
    exact tendsto_exhaustion_sum_indicator_ncard hfin
  have hae_le : ∀ n, ∀ᵐ ω ∂P, ‖S n ω - K ω‖ ≤ K ω := fun n ↦ by
    filter_upwards [hae_fin] with ω hfin
    have hSn_nonneg : 0 ≤ S n ω := Finset.sum_nonneg fun i _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hSn_le : S n ω ≤ K ω := by
      dsimp [S, K]
      have hsub_sum :
          ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω =
            ∑ _i ∈ s n ∩ hfin.toFinset, (1 : ℝ) := by
        have h0 : ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω =
            ∑ _i ∈ (s n).filter (fun i ↦ ω ∈ A i), (1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases h : ω ∈ A i <;> simp [h]
        have heq_filt : (s n).filter (fun i ↦ ω ∈ A i) = s n ∩ hfin.toFinset := by
          ext i
          simp [hfin.mem_toFinset]
        rwa [heq_filt] at h0
      rw [hsub_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun i hi ↦ by
        simp only [Finset.mem_coe] at hi
        exact (hfin.mem_toFinset.mp (Finset.mem_inter.mp hi).2)) hfin
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hSn_le), neg_sub]
    linarith
  have hdiff_tendsto : Tendsto (fun n ↦ eLpNorm (S n - K) 2 P) atTop (𝓝 0) := by
    have hsq_tendsto : Tendsto (fun n ↦ ∫ ω, (S n ω - K ω) ^ 2 ∂P) atTop (𝓝 0) := by
      have hlim_sq : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (S n ω - K ω) ^ 2) atTop (𝓝 0) := by
        filter_upwards [hae_lim] with ω hω
        simpa using (hω.sub_const (K ω)).pow 2
      have hbound_sq : ∀ n, ∀ᵐ ω ∂P, ‖(S n ω - K ω) ^ 2‖ ≤ (K ω) ^ 2 := fun n ↦ by
        filter_upwards [hae_le n] with ω hω
        rw [Real.norm_eq_abs, abs_sq]
        have hnorm : |S n ω - K ω| ≤ K ω := by simpa only [Real.norm_eq_abs] using hω
        exact sq_le_sq' (by linarith [abs_le.mp hnorm]) (abs_le.mp hnorm).2
      simpa using tendsto_integral_of_dominated_convergence (fun ω ↦ (K ω) ^ 2)
        (fun n ↦ (((hS_meas n).aestronglyMeasurable.sub hK_mem.aestronglyMeasurable).pow 2))
        hK_mem.integrable_sq hbound_sq hlim_sq
    have hl_tendsto :
        Tendsto (fun n ↦ ∫⁻ ω, ‖(S n - K) ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
      have heq : (fun n ↦ ∫⁻ ω, ‖(S n - K) ω‖ₑ ^ (2 : ℝ) ∂P) =
          fun n ↦ ENNReal.ofReal (∫ ω, (S n ω - K ω) ^ 2 ∂P) := by
        ext n
        have hint_diff : Integrable (fun ω ↦ (S n ω - K ω) ^ 2) P :=
          ((hS_memLp n).sub hK_mem).integrable_sq
        have h0 := ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ ↦ sq_nonneg _)
        rw [h0]
        refine lintegral_congr_ae (.of_forall fun ω ↦ ?_)
        change ‖S n ω - K ω‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((S n ω - K ω) ^ 2)
        rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
      rw [heq, ← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq_tendsto
    have heLp_eq : (fun n ↦ eLpNorm (S n - K) 2 P) =
        fun n ↦ (∫⁻ ω, ‖(S n - K) ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
      ext n
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        ((hS_meas n).aestronglyMeasurable.sub hK_mem.aestronglyMeasurable)]
      simp only [ENNReal.toReal_ofNat, one_div]
    rw [heLp_eq]
    have hpow : Tendsto (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ≥0∞) ^ (1 / 2 : ℝ))) :=
      ENNReal.continuous_rpow_const.tendsto (0 : ℝ≥0∞)
    have hzero : (0 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 0 := ENNReal.zero_rpow_of_pos (by norm_num)
    rw [hzero] at hpow
    exact hpow.comp hl_tendsto
  have hvar_tendsto : Tendsto (fun n ↦ Var[S n; P]) atTop (𝓝 Var[K; P]) :=
    tendsto_variance_of_tendsto_eLpNorm_sub hK_mem hS_memLp hdiff_tendsto
  have hvar_S : ∀ n, Var[S n; P] = ∑ i ∈ s n, P.real (A i) * (1 - P.real (A i)) := fun n ↦ by
    have hind_pair : (s n : Set ι).Pairwise fun i j ↦
        ((A i).indicator (fun _ ↦ (1 : ℝ))) ⟂ᵢ[P] ((A j).indicator (fun _ ↦ (1 : ℝ))) :=
      fun i _ j _ hij ↦ hind_ind.indepFun hij
    have heq_S : S n = ∑ i ∈ s n, (A i).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [S]
    rw [heq_S, IndepFun.variance_sum (fun i _ ↦ memLp_indicator_one (hA i) 2) hind_pair]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [variance_indicator_one_eq (hA i)]
    ring
  have hsum_var := summable_measureReal_mul_compl hsum
  have hs_tendsto : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro t
    let f : {i // i ∈ t} → ℕ :=
      fun i ↦ (exists_mem_countableFinsetExhaustion i.1).choose
    have hf : ∀ i, i.1 ∈ s (f i) :=
      fun i ↦ (exists_mem_countableFinsetExhaustion i.1).choose_spec
    refine ⟨t.attach.sup f, fun n hn i hi ↦ ?_⟩
    exact countableFinsetExhaustion_mono ι
      ((Finset.le_sup (Finset.mem_attach _ ⟨i, hi⟩)).trans hn) (hf ⟨i, hi⟩)
  have hvar_tsum : Tendsto (fun n ↦ Var[S n; P]) atTop
      (𝓝 (∑' i, P.real (A i) * (1 - P.real (A i)))) := by
    simp_rw [hvar_S]
    exact hsum_var.hasSum.comp hs_tendsto
  exact tendsto_nhds_unique hvar_tendsto hvar_tsum

/-- Expected occupancy count at a fixed time `t ≥ 0` for independent real random variables `τ i`
with summable nonnegative rates `r : ι → ℝ` satisfying `P {ω | τ i ω ≤ t} = 1 - exp (-r i * t)`
(for `r i > 0`, `HasLaw (τ i) (expMeasure (r i)) P` gives this for all `t ≥ 0`; zero-rate urns
`r i = 0` for all `t ≥ 0` simultaneously use `[0, ∞]` (`ℝ≥0∞`) arrival times as in
`PoissonizedCLT.tendstoInDistribution_ncard_ennreal_le`). -/
lemma integral_ncard_setOf_expMeasure_le [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i))
    (hτ_prob : ∀ i {t : ℝ}, 0 ≤ t → P.real {ω | τ i ω ≤ t} = 1 - Real.exp (-r i * t))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ({i : ι | τ i ω ≤ t}.ncard : ℝ) ∂P = poissonUrnMean r t := by
  have hA : ∀ i, MeasurableSet {ω | τ i ω ≤ t} := fun i ↦ (hτ_meas i) measurableSet_Iic
  have hsum : Summable fun i ↦ P.real {ω | τ i ω ≤ t} := by
    simp_rw [hτ_prob _ ht]
    exact summable_one_sub_exp_neg_mul hr₀ hr ht
  have hrew : (fun ω ↦ ({i : ι | τ i ω ≤ t}.ncard : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ {ω' | τ i ω' ≤ t}}.ncard : ℝ) := rfl
  rw [hrew, integral_ncard_setOf_mem hA hsum, poissonUrnMean_def]
  exact tsum_congr fun i ↦ hτ_prob i ht

/-- Variance of occupancy count at time `t ≥ 0` for mutually independent exponential arrival
times `τ i` with summable nonnegative rates `r : ι → ℝ`. -/
lemma variance_ncard_setOf_expMeasure_le [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {τ : ι → Ω → ℝ} (hτ_meas : ∀ i, Measurable (τ i)) (hindep : iIndepFun τ P)
    (hτ_prob : ∀ i {t : ℝ}, 0 ≤ t → P.real {ω | τ i ω ≤ t} = 1 - Real.exp (-r i * t))
    {t : ℝ} (ht : 0 ≤ t) :
    Var[fun ω ↦ ({i : ι | τ i ω ≤ t}.ncard : ℝ); P] = poissonUrnVariance r t := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hA : ∀ i, MeasurableSet {ω | τ i ω ≤ t} := fun i ↦ (hτ_meas i) measurableSet_Iic
  have hindA : iIndepSet (fun i ↦ {ω | τ i ω ≤ t}) P := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro s
    change P (⋂ i ∈ s, τ i ⁻¹' Set.Iic t) = ∏ i ∈ s, P (τ i ⁻¹' Set.Iic t)
    exact hindep.measure_inter_preimage_eq_mul s (fun _ _ ↦ measurableSet_Iic)
  have hsum : Summable fun i ↦ P.real {ω | τ i ω ≤ t} := by
    simp_rw [hτ_prob _ ht]
    exact summable_one_sub_exp_neg_mul hr₀ hr ht
  have hrew : (fun ω ↦ ({i : ι | τ i ω ≤ t}.ncard : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ {ω' | τ i ω' ≤ t}}.ncard : ℝ) := rfl
  rw [hrew, variance_ncard_setOf_mem hA hindA hsum, poissonUrnVariance_def]
  refine tsum_congr fun i ↦ ?_
  rw [hτ_prob i ht]
  ring

/-- Expected occupancy count for Poisson counts `N i ~ poissonMeasure (r i * t)`. -/
lemma integral_ncard_setOf_one_le_poisson [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r)
    {t : ℝ} (ht : 0 ≤ t) {N : ι → Ω → ℕ} (hN_meas : ∀ i, Measurable (N i))
    (hN_law : ∀ i, HasLaw (N i) (poissonMeasure ⟨r i * t, mul_nonneg (hr₀ i) ht⟩) P) :
    ∫ ω, ({i : ι | 1 ≤ N i ω}.ncard : ℝ) ∂P = poissonUrnMean r t := by
  have hA : ∀ i, MeasurableSet {ω | 1 ≤ N i ω} := fun i ↦
    (hN_meas i) (measurableSet_Ici (a := (1 : ℕ)))
  have hprob : ∀ i, P.real {ω | 1 ≤ N i ω} = 1 - Real.exp (-r i * t) := fun i ↦ by
    have hcompl : {ω | 1 ≤ N i ω} = (N i ⁻¹' {0})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_compl_iff, Set.mem_preimage, mem_singleton_iff]
      omega
    let lam : ℝ≥0 := ⟨r i * t, mul_nonneg (hr₀ i) ht⟩
    have hmap : P.real (N i ⁻¹' {0}) = (poissonMeasure lam).real {0} := by
      rw [← (hN_law i).map_eq, map_measureReal_apply (hN_meas i) (measurableSet_singleton 0)]
    rw [hcompl, measureReal_compl ((hN_meas i) (measurableSet_singleton 0)), probReal_univ, hmap,
      poissonMeasure_real_singleton]
    change 1 - Real.exp (-(r i * t)) * (r i * t) ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) =
      1 - Real.exp (-r i * t)
    simp [neg_mul]
  have hsum : Summable fun i ↦ P.real {ω | 1 ≤ N i ω} := by
    simp_rw [hprob]
    exact summable_one_sub_exp_neg_mul hr₀ hr ht
  have hrew : (fun ω ↦ ({i : ι | 1 ≤ N i ω}.ncard : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ {ω' | 1 ≤ N i ω'}}.ncard : ℝ) := rfl
  rw [hrew, integral_ncard_setOf_mem hA hsum, poissonUrnMean_def]
  exact tsum_congr hprob

/-- Variance of occupancy count for mutually independent Poisson counts
`N i ~ poissonMeasure (r i * t)`. -/
lemma variance_ncard_setOf_one_le_poisson [Countable ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {r : ι → ℝ} (hr₀ : ∀ i, 0 ≤ r i) (hr : Summable r) {t : ℝ} (ht : 0 ≤ t)
    {N : ι → Ω → ℕ} (hN_meas : ∀ i, Measurable (N i)) (hindep : iIndepFun N P)
    (hN_law : ∀ i, HasLaw (N i) (poissonMeasure ⟨r i * t, mul_nonneg (hr₀ i) ht⟩) P) :
    Var[fun ω ↦ ({i : ι | 1 ≤ N i ω}.ncard : ℝ); P] = poissonUrnVariance r t := by
  have hP : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hA : ∀ i, MeasurableSet {ω | 1 ≤ N i ω} := fun i ↦
    (hN_meas i) (measurableSet_Ici (a := (1 : ℕ)))
  have hindA : iIndepSet (fun i ↦ {ω | 1 ≤ N i ω}) P := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro s
    change P (⋂ i ∈ s, N i ⁻¹' Set.Ici (1 : ℕ)) = ∏ i ∈ s, P (N i ⁻¹' Set.Ici (1 : ℕ))
    exact hindep.measure_inter_preimage_eq_mul s (fun _ _ ↦ measurableSet_Ici)
  have hprob : ∀ i, P.real {ω | 1 ≤ N i ω} = 1 - Real.exp (-r i * t) := fun i ↦ by
    have hcompl : {ω | 1 ≤ N i ω} = (N i ⁻¹' {0})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_compl_iff, Set.mem_preimage, mem_singleton_iff]
      omega
    let lam : ℝ≥0 := ⟨r i * t, mul_nonneg (hr₀ i) ht⟩
    have hmap : P.real (N i ⁻¹' {0}) = (poissonMeasure lam).real {0} := by
      rw [← (hN_law i).map_eq, map_measureReal_apply (hN_meas i) (measurableSet_singleton 0)]
    rw [hcompl, measureReal_compl ((hN_meas i) (measurableSet_singleton 0)), probReal_univ, hmap,
      poissonMeasure_real_singleton]
    change 1 - Real.exp (-(r i * t)) * (r i * t) ^ 0 / ((Nat.factorial 0 : ℕ) : ℝ) =
      1 - Real.exp (-r i * t)
    simp [neg_mul]
  have hsum : Summable fun i ↦ P.real {ω | 1 ≤ N i ω} := by
    simp_rw [hprob]
    exact summable_one_sub_exp_neg_mul hr₀ hr ht
  have hrew : (fun ω ↦ ({i : ι | 1 ≤ N i ω}.ncard : ℝ)) =
      fun ω ↦ ({i : ι | ω ∈ {ω' | 1 ≤ N i ω'}}.ncard : ℝ) := rfl
  rw [hrew, variance_ncard_setOf_mem hA hindA hsum, poissonUrnVariance_def]
  refine tsum_congr fun i ↦ ?_
  rw [hprob i]
  ring

end IndependentOccupancyMoments

end PaperLib.ProbabilityTheory
