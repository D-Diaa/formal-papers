/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.PSeries

/-!
# Step-Size Rate Conditions, Generalized Strong Law, and Stochastic Approximation Sequences

This module develops the foundational definitions and basic analytical properties for step-size
sequences, the Generalized Strong Law of Large Numbers (GSLLN), natural filtrations of
discrete-time noise processes, stochastic approximation (SA) recursions with history-dependent
noise multipliers, and coordinatewise two-point zero-order stochastic gradient descent (SGD)
recursions. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.IsStepSizeRate`: positivity, decay `β_n → 0`, and divergence `∑ β_n = ∞`
  of a real step-size sequence `(β_n)_{n ≥ 0}`.
* `ProbabilityTheory.gsllnRecurrence`: linear damped recurrence
  `S_{n+1} = (1 - t β_n) S_n + t β_n ζ_n W_{n+1}` with `S_0 = 0`.
* `ProbabilityTheory.SatisfiesGSLLN`: the Generalized Strong Law of Large Numbers at rate `(β_n)`
  with respect to a filtration `(ℱ_n)`.
* `ProbabilityTheory.shiftedNaturalFiltration`, `ProbabilityTheory.pairNaturalFiltration`:
  natural filtrations `ℱ_0 = ⊥`, `ℱ_{n+1} = σ(X_1, …, X_{n+1})` of one-indexed single and paired
  processes.
* `ProbabilityTheory.HasPolyGrowthBound`: affine-in-running-maximum growth bound on
  history-dependent multipliers `λ_n(u_0, …, u_n)`.
* `ProbabilityTheory.IsQuasiContractive`: quasi-contractive drift condition
  `‖x - x* - b⁻¹ • G(x)‖ ≤ ρ ‖x - x*‖` around an equilibrium `x*`.
* `ProbabilityTheory.saTrajectory`, `ProbabilityTheory.saSeq`: prefix-indexed stochastic
  approximation trajectory and iterate sequence `(X_n)_{n ≥ 0}`.
* `ProbabilityTheory.IsSGDStepIncrement`, `ProbabilityTheory.HasCoordinateFiniteDiffBound`,
  `ProbabilityTheory.sgdTrajectory`, `ProbabilityTheory.sgdSeq`, `ProbabilityTheory.sgdNoise`:
  step-size/increment conditions, coordinatewise symmetric finite-difference quasi-contraction
  bound, iterate sequence `(Y_n)_{n ≥ 0}`, and normalized measurement noise for two-point
  zero-order SGD.

## Main results

* `ProbabilityTheory.IsStepSizeRate.tendsto_sum_atTop`,
  `ProbabilityTheory.IsStepSizeRate.const_mul`, `ProbabilityTheory.IsStepSizeRate.shift`:
  partial-sum divergence and invariance under positive scaling and index shifts.
* `ProbabilityTheory.isStepSizeRate_one_div_succ`,
  `ProbabilityTheory.not_isStepSizeRate_const_one`,
  `ProbabilityTheory.not_isStepSizeRate_one_div_sq_succ`,
  `ProbabilityTheory.exists_isStepSizeRate_and_not_isStepSizeRate`: harmonic, constant, and
  square-harmonic witnesses for `ProbabilityTheory.IsStepSizeRate`.
* `ProbabilityTheory.SatisfiesGSLLN.zero`, `ProbabilityTheory.SatisfiesGSLLN.add`,
  `ProbabilityTheory.SatisfiesGSLLN.smul`, `ProbabilityTheory.SatisfiesGSLLN.sub`,
  `ProbabilityTheory.satisfiesGSLLN_pi_iff`: vector-space closure and coordinatewise
  characterization of `ProbabilityTheory.SatisfiesGSLLN`.
* `ProbabilityTheory.measurable_shiftedNaturalFiltration_succ`: measurability of `X (n + 1)` with
  respect to `shiftedNaturalFiltration X hX (n + 1)`.
* `ProbabilityTheory.IsQuasiContractive.map_zero`,
  `ProbabilityTheory.IsQuasiContractive.unique_zero`: existence and uniqueness of the equilibrium
  zero `x*` of a quasi-contractive drift.
* `ProbabilityTheory.saSeq_succ`, `ProbabilityTheory.sgdSeq_succ`: one-step recursion identities
  for stochastic approximation and coordinatewise two-point zero-order SGD sequences.

## References

* H. E. Robbins and S. Monro, *A Stochastic Approximation Method*, Ann. Math. Statist. **22**
  (1951), 400–407, `doi:10.1214/aoms/1177729586`.
* J. Kiefer and J. Wolfowitz, *Stochastic Estimation of the Maximum of a Regression Function*,
  Ann. Math. Statist. **23** (1952), 462–466, `doi:10.1214/aoms/1177729392`.
* M. B. Nevel'son and R. Z. Has'minskiĭ, *Stochastic Approximation and Recursive Estimation*,
  Translations of Mathematical Monographs, vol. 47, American Mathematical Society, 1976,
  `doi:10.1090/mmono/047`.
* J. C. Spall, *Multivariate stochastic approximation using a simultaneous perturbation gradient
  approximation*, IEEE Trans. Automat. Control **37** (1992), 332–341, `doi:10.1109/9.119632`.
* V. S. Borkar, *Stochastic Approximation*, Hindustan Book Agency, 2008,
  `doi:10.1007/978-93-86279-38-5`.
* Y. E. Nesterov and V. Spokoiny, *Random Gradient-Free Minimization of Convex Functions*,
  Found. Comput. Math. **17** (2015), 527–566, `doi:10.1007/s10208-015-9296-2`.

## Tags

step-size rate, stochastic approximation, strong law of large numbers, zero-order SGD, filtration
-/

public section

open Filter MeasureTheory
open scoped Topology MeasureTheory

namespace ProbabilityTheory

/-! ### Step-Size Rates and Generalized Strong Law of Large Numbers -/

/-- A sequence of positive step sizes `{β_n : n ≥ 0}` satisfies the standard divergence-and-decay
rate condition `β_n > 0`, `lim_{n → ∞} β_n = 0`, and `∑_{n=0}^∞ β_n = ∞`. -/
structure IsStepSizeRate (β : ℕ → ℝ) : Prop where
  /-- Positivity of step sizes `β_n > 0`. -/
  pos : ∀ n, 0 < β n
  /-- Convergence `β_n → 0` as `n → ∞`. -/
  tendsto_zero : Tendsto β atTop (𝓝 0)
  /-- Divergence of the series `∑_{n=0}^∞ β_n = ∞`. -/
  not_summable : ¬ Summable β

/-- Characterization of `IsStepSizeRate` in terms of positivity, convergence to zero, and
non-summability. -/
lemma isStepSizeRate_iff {β : ℕ → ℝ} :
    IsStepSizeRate β ↔ (∀ n, 0 < β n) ∧ Tendsto β atTop (𝓝 0) ∧ ¬ Summable β :=
  ⟨fun h ↦ ⟨h.pos, h.tendsto_zero, h.not_summable⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every term of a step-size rate sequence is nonnegative. -/
lemma IsStepSizeRate.nonneg {β : ℕ → ℝ} (hβ : IsStepSizeRate β) (n : ℕ) : 0 ≤ β n :=
  (hβ.pos n).le

/-- The partial sums `∑_{k < n} β_k` of a step-size rate sequence diverge to `+∞`. -/
lemma IsStepSizeRate.tendsto_sum_atTop {β : ℕ → ℝ} (hβ : IsStepSizeRate β) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, β k) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone'
    (monotone_nat_of_le_succ fun n ↦ by rw [Finset.sum_range_succ]; linarith [hβ.pos n]) ?_
  rintro ⟨B, hB⟩
  exact hβ.not_summable (summable_of_sum_range_le (fun n ↦ (hβ.pos n).le) fun n ↦ hB ⟨n, rfl⟩)

/-- Scaling a step-size rate sequence by a strictly positive constant preserves
`IsStepSizeRate`. -/
lemma IsStepSizeRate.const_mul {β : ℕ → ℝ} (hβ : IsStepSizeRate β) {c : ℝ} (hc : 0 < c) :
    IsStepSizeRate (fun n ↦ c * β n) where
  pos n := mul_pos hc (hβ.pos n)
  tendsto_zero := by simpa only [mul_zero] using hβ.tendsto_zero.const_mul c
  not_summable hs := hβ.not_summable (by
    simpa only [inv_mul_cancel_left₀ hc.ne'] using hs.mul_left c⁻¹)

/-- Shifting a step-size rate sequence forward by `k` indices preserves `IsStepSizeRate`. -/
lemma IsStepSizeRate.shift {β : ℕ → ℝ} (hβ : IsStepSizeRate β) (k : ℕ) :
    IsStepSizeRate (fun n ↦ β (n + k)) where
  pos n := hβ.pos (n + k)
  tendsto_zero := hβ.tendsto_zero.comp (tendsto_add_atTop_nat k)
  not_summable hs := hβ.not_summable ((summable_nat_add_iff k).mp hs)

/-- The harmonic step-size sequence `β_n = 1 / (n + 1)` satisfies `IsStepSizeRate`. -/
theorem isStepSizeRate_one_div_succ : IsStepSizeRate (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) where
  pos n := by positivity
  tendsto_zero := tendsto_one_div_add_atTop_nhds_zero_nat
  not_summable hs := by
    have hshift : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hs
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp hshift)

/-- The constant sequence `β_n = 1` does not satisfy `IsStepSizeRate`. -/
theorem not_isStepSizeRate_const_one : ¬ IsStepSizeRate (fun _ : ℕ ↦ (1 : ℝ)) :=
  fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_zero)

/-- The square-harmonic sequence `β_n = 1 / (n + 1)^2` does not satisfy `IsStepSizeRate`. -/
theorem not_isStepSizeRate_one_div_sq_succ :
    ¬ IsStepSizeRate (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  intro h
  have hsum : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hshift : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum
  exact h.not_summable hshift

/-- There exist real sequences satisfying `IsStepSizeRate` as well as real sequences failing it. -/
theorem exists_isStepSizeRate_and_not_isStepSizeRate :
    (∃ β : ℕ → ℝ, IsStepSizeRate β) ∧ (∃ γ : ℕ → ℝ, ¬ IsStepSizeRate γ) :=
  ⟨⟨_, isStepSizeRate_one_div_succ⟩, ⟨_, not_isStepSizeRate_const_one⟩⟩

/-- The damped linear recurrence `S_0 = 0`, `S_{n+1} = (1 - t β_n) S_n + t β_n ζ_n W_{n+1}`
appearing in the definition of the Generalized Strong Law of Large Numbers. -/
@[expose] noncomputable def gsllnRecurrence {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (t : ℝ) (ζ : ℕ → Ω → ℝ) (W : ℕ → Ω → E) : ℕ → Ω → E
  | 0, _ => 0
  | n + 1, ω =>
      (1 - t * β n) • gsllnRecurrence β t ζ W n ω + (t * β n * ζ n ω) • W (n + 1) ω

/-- Initial value `S_0 = 0` of `gsllnRecurrence`. -/
@[simp]
lemma gsllnRecurrence_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (t : ℝ) (ζ : ℕ → Ω → ℝ) (W : ℕ → Ω → E) (ω : Ω) :
    gsllnRecurrence β t ζ W 0 ω = 0 :=
  rfl

/-- One-step recurrence relation `S_{n+1} = (1 - t β_n) S_n + t β_n ζ_n W_{n+1}` for
`gsllnRecurrence`. -/
@[simp]
lemma gsllnRecurrence_succ {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (t : ℝ) (ζ : ℕ → Ω → ℝ) (W : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    gsllnRecurrence β t ζ W (n + 1) ω =
      (1 - t * β n) • gsllnRecurrence β t ζ W n ω + (t * β n * ζ n ω) • W (n + 1) ω :=
  rfl

/-- Additivity of `gsllnRecurrence` in the noise sequence `W`. -/
lemma gsllnRecurrence_add {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (t : ℝ) (ζ : ℕ → Ω → ℝ) (U V : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    gsllnRecurrence β t ζ (fun k ω' ↦ U k ω' + V k ω') n ω =
      gsllnRecurrence β t ζ U n ω + gsllnRecurrence β t ζ V n ω := by
  induction n with
  | zero => simp only [gsllnRecurrence_zero, add_zero]
  | succ n ih =>
    simp only [gsllnRecurrence_succ, ih, smul_add]
    abel

/-- Scalar homogeneity of `gsllnRecurrence` in the noise sequence `W`. -/
lemma gsllnRecurrence_smul {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℕ → ℝ) (t : ℝ) (ζ : ℕ → Ω → ℝ) (c : ℝ) (W : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    gsllnRecurrence β t ζ (fun k ω' ↦ c • W k ω') n ω =
      c • gsllnRecurrence β t ζ W n ω := by
  induction n with
  | zero => simp only [gsllnRecurrence_zero, smul_zero]
  | succ n ih =>
    simp only [gsllnRecurrence_succ, ih, smul_add, smul_comm c]

/-- An `(ℱ_n)_{n ≥ 0}`-adapted sequence `{W_n : n ≥ 1}` satisfies the **Generalized Strong Law of
Large Numbers (GSLLN)** at rate `{β_n : n ≥ 0}` with respect to `(ℱ_n)` if for every uniformly
bounded `(ℱ_n)`-adapted real sequence `{ζ_n : n ≥ 0}` and every `t > 0`, the damped linear
recurrence `S_{n+1} = (1 - t β_n) S_n + t β_n ζ_n W_{n+1}` with `S_0 = 0` converges to `0`
almost surely. -/
@[expose] def SatisfiesGSLLN {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (ℱ : Filtration ℕ m0) (β : ℕ → ℝ) (W : ℕ → Ω → E) : Prop :=
  ∀ (ζ : ℕ → Ω → ℝ), StronglyAdapted ℱ ζ → (∃ C : ℝ, ∀ n ω, |ζ n ω| ≤ C) →
    ∀ (t : ℝ), 0 < t →
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ gsllnRecurrence β t ζ W n ω) atTop (𝓝 0)

/-- Unfolding characterization of `SatisfiesGSLLN`. -/
lemma satisfiesGSLLN_iff {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {β : ℕ → ℝ} {W : ℕ → Ω → E} :
    SatisfiesGSLLN P ℱ β W ↔
      ∀ (ζ : ℕ → Ω → ℝ), StronglyAdapted ℱ ζ → (∃ C : ℝ, ∀ n ω, |ζ n ω| ≤ C) →
        ∀ (t : ℝ), 0 < t →
          ∀ᵐ ω ∂P, Tendsto (fun n ↦ gsllnRecurrence β t ζ W n ω) atTop (𝓝 0) :=
  Iff.rfl

/-- The identically zero process satisfies `SatisfiesGSLLN`. -/
lemma SatisfiesGSLLN.zero {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (ℱ : Filtration ℕ m0) (β : ℕ → ℝ) :
    SatisfiesGSLLN P ℱ β (fun _ _ ↦ (0 : E)) := by
  intro ζ _ _ t _
  have hzero : ∀ n ω, gsllnRecurrence β t ζ (fun _ _ ↦ (0 : E)) n ω = 0 := by
    intro n ω
    induction n with
    | zero => rfl
    | succ n ih => simp only [gsllnRecurrence_succ, ih, smul_zero, add_zero]
  filter_upwards with ω
  simpa only [hzero] using tendsto_const_nhds

/-- Pointwise sum of two processes satisfying `SatisfiesGSLLN` again satisfies
`SatisfiesGSLLN`. -/
lemma SatisfiesGSLLN.add {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {β : ℕ → ℝ} {U V : ℕ → Ω → E}
    (hU : SatisfiesGSLLN P ℱ β U) (hV : SatisfiesGSLLN P ℱ β V) :
    SatisfiesGSLLN P ℱ β (fun n ω ↦ U n ω + V n ω) := by
  intro ζ hζ hbdd t ht
  filter_upwards [hU ζ hζ hbdd t ht, hV ζ hζ hbdd t ht] with ω hUω hVω
  simp_rw [gsllnRecurrence_add]
  simpa only [add_zero] using hUω.add hVω

/-- Pointwise scalar multiple of a process satisfying `SatisfiesGSLLN` again satisfies
`SatisfiesGSLLN`. -/
lemma SatisfiesGSLLN.smul {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {β : ℕ → ℝ} {W : ℕ → Ω → E}
    (c : ℝ) (hW : SatisfiesGSLLN P ℱ β W) :
    SatisfiesGSLLN P ℱ β (fun n ω ↦ c • W n ω) := by
  intro ζ hζ hbdd t ht
  filter_upwards [hW ζ hζ hbdd t ht] with ω hWω
  simp_rw [gsllnRecurrence_smul]
  simpa only [smul_zero] using hWω.const_smul c

/-- Pointwise difference of two processes satisfying `SatisfiesGSLLN` again satisfies
`SatisfiesGSLLN`. -/
lemma SatisfiesGSLLN.sub {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {β : ℕ → ℝ} {U V : ℕ → Ω → E}
    (hU : SatisfiesGSLLN P ℱ β U) (hV : SatisfiesGSLLN P ℱ β V) :
    SatisfiesGSLLN P ℱ β (fun n ω ↦ U n ω - V n ω) := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hU.add (hV.smul (-1))

/-- An `ℝ^d`-valued sequence satisfies `SatisfiesGSLLN` if and only if each coordinate sequence
satisfies `SatisfiesGSLLN`. -/
lemma satisfiesGSLLN_pi_iff {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} {ℱ : Filtration ℕ m0} {β : ℕ → ℝ} {W : ℕ → Ω → Fin d → ℝ} :
    SatisfiesGSLLN P ℱ β W ↔
      ∀ i : Fin d, SatisfiesGSLLN P ℱ β (fun n ω ↦ W n ω i) := by
  have hcoord : ∀ (ζ : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) (i : Fin d),
      gsllnRecurrence β t ζ W n ω i = gsllnRecurrence β t ζ (fun k ω' ↦ W k ω' i) n ω := by
    intro ζ t n ω i
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [gsllnRecurrence_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
  constructor
  · intro hW i ζ hζ hbdd t ht
    filter_upwards [hW ζ hζ hbdd t ht] with ω hω
    simpa only [hcoord, Pi.zero_apply] using (tendsto_pi_nhds.mp hω) i
  · intro hW ζ hζ hbdd t ht
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin d,
        Tendsto (fun n ↦ gsllnRecurrence β t ζ (fun k ω' ↦ W k ω' i) n ω) atTop (𝓝 0) :=
      ae_all_iff.mpr fun i ↦ hW i ζ hζ hbdd t ht
    filter_upwards [hall] with ω hω
    refine tendsto_pi_nhds.mpr fun i ↦ ?_
    simpa only [hcoord, Pi.zero_apply] using hω i

/-! ### Natural Filtrations of One-Indexed Noise Processes -/

/-- The natural filtration `(ℱ^X_n)_{n ≥ 0}` of a one-indexed sequence `{X_n : n ≥ 1}`, defined by
`ℱ^X_0 = ⊥` and `ℱ^X_{n+1} = σ(X_1, …, X_{n+1})`. -/
@[expose] def shiftedNaturalFiltration {Ω α : Type*} {m0 : MeasurableSpace Ω}
    [mα : MeasurableSpace α]
    (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) : Filtration ℕ m0 where
  seq
    | 0 => ⊥
    | n + 1 => ⨆ k ∈ Finset.range (n + 1), MeasurableSpace.comap (X (k + 1)) mα
  mono' := by
    intro i j hij
    cases i with
    | zero => exact bot_le
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        exact biSup_mono fun k hk ↦
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hij)
  le' := by
    intro i
    cases i with
    | zero => exact bot_le
    | succ i =>
      refine iSup₂_le fun k _ ↦ ?_
      exact (hX (k + 1)).comap_le

/-- At index `0`, `shiftedNaturalFiltration` is the trivial `σ`-algebra `⊥`. -/
@[simp]
lemma shiftedNaturalFiltration_zero {Ω α : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace α]
    (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) :
    shiftedNaturalFiltration X hX 0 = ⊥ :=
  rfl

/-- At index `n + 1`, `shiftedNaturalFiltration` is the supremum of the pullbacks along
`X 1, …, X (n + 1)`. -/
lemma shiftedNaturalFiltration_succ {Ω α : Type*} {m0 : MeasurableSpace Ω}
    [mα : MeasurableSpace α] (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    shiftedNaturalFiltration X hX (n + 1) =
      ⨆ k ∈ Finset.range (n + 1), MeasurableSpace.comap (X (k + 1)) mα :=
  rfl

/-- The `(n + 1)`-st variable `X (n + 1)` is measurable with respect to
`shiftedNaturalFiltration X hX (n + 1)`. -/
lemma measurable_shiftedNaturalFiltration_succ {Ω α : Type*} {m0 : MeasurableSpace Ω}
    [mα : MeasurableSpace α] (X : ℕ → Ω → α) (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable[shiftedNaturalFiltration X hX (n + 1)] (X (n + 1)) := by
  rw [shiftedNaturalFiltration_succ]
  refine Measurable.mono (comap_measurable (X (n + 1))) ?_ le_rfl
  exact le_biSup (fun k ↦ MeasurableSpace.comap (X (k + 1)) mα)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- The natural filtration `(ℱ^{M', M''}_n)_{n ≥ 0}` generated by the pair of noise sequences
`{(M'_n, M''_n) : n ≥ 1}`, with `ℱ^{M', M''}_0 = ⊥` and
`ℱ^{M', M''}_{n+1} = σ((M'_1, M''_1), …, (M'_{n+1}, M''_{n+1}))`. -/
@[expose] def pairNaturalFiltration {Ω α β : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    (M' : ℕ → Ω → α) (M'' : ℕ → Ω → β)
    (hM' : ∀ n, Measurable (M' n)) (hM'' : ∀ n, Measurable (M'' n)) : Filtration ℕ m0 :=
  shiftedNaturalFiltration (fun n ω ↦ (M' n ω, M'' n ω)) (fun n ↦ (hM' n).prodMk (hM'' n))

/-- Definitional expansion of `pairNaturalFiltration` as a `shiftedNaturalFiltration` of the
paired process. -/
lemma pairNaturalFiltration_def {Ω α β : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β]
    (M' : ℕ → Ω → α) (M'' : ℕ → Ω → β)
    (hM' : ∀ n, Measurable (M' n)) (hM'' : ∀ n, Measurable (M'' n)) :
    pairNaturalFiltration M' M'' hM' hM'' =
      shiftedNaturalFiltration (fun n ω ↦ (M' n ω, M'' n ω))
        (fun n ↦ (hM' n).prodMk (hM'' n)) :=
  rfl

/-! ### Stochastic Approximation Definitions -/

/-- History-dependent noise multiplier bound
`|λ_n(u_0, …, u_n)| ≤ C_1 (1 + max_{0 ≤ k ≤ n} ‖u_k‖)`. -/
@[expose] def HasPolyGrowthBound {E : Type*} [Norm E]
    (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ) : Prop :=
  ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (n : ℕ) (u : Fin (n + 1) → E),
    |lam n u| ≤ C₁ * (1 + ⨆ k : Fin (n + 1), ‖u k‖)

/-- Uniform upper-bound specialization of `HasPolyGrowthBound` when `‖u_k‖ ≤ B` for all
`0 ≤ k ≤ n`. -/
lemma HasPolyGrowthBound.bound_of_le {E : Type*} [Norm E]
    {lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ} (hlam : HasPolyGrowthBound lam) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (n : ℕ) (u : Fin (n + 1) → E) (B : ℝ),
      (∀ k : Fin (n + 1), ‖u k‖ ≤ B) → |lam n u| ≤ C₁ * (1 + B) := by
  rcases hlam with ⟨C₁, hC₁, hbound⟩
  refine ⟨C₁, hC₁, fun n u B hB ↦ (hbound n u).trans ?_⟩
  gcongr
  exact ciSup_le hB

/-- Quasi-contractive drift condition on `G : E → E` around `x*`: there exist `b > 0` and
`ρ ∈ (0, 1)` such that `‖x - x* - b⁻¹ • G(x)‖ ≤ ρ ‖x - x*‖` for all `x ∈ E`. -/
@[expose] def IsQuasiContractive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (xStar : E) : Prop :=
  ∃ b ρ : ℝ, 0 < b ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ x : E, ‖x - xStar - b⁻¹ • G x‖ ≤ ρ * ‖x - xStar‖

/-- A quasi-contractive drift `G` around `x*` vanishes at `x*`. -/
lemma IsQuasiContractive.map_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {xStar : E} (hG : IsQuasiContractive G xStar) : G xStar = 0 := by
  rcases hG with ⟨b, ρ, hb, _, _, hbound⟩
  have h0 := hbound xStar
  simp only [sub_self, norm_zero, mul_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hb] at h0
  have hnorm : ‖G xStar‖ ≤ 0 := by
    have : 0 < b⁻¹ := inv_pos.mpr hb
    nlinarith
  exact norm_le_zero_iff.mp hnorm

/-- Any zero of a quasi-contractive drift `G` around `x*` coincides with `x*`. -/
lemma IsQuasiContractive.unique_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E} {xStar : E} (hG : IsQuasiContractive G xStar) {x : E} (hx : G x = 0) :
    x = xStar := by
  rcases hG with ⟨b, ρ, _, _, hρ1, hbound⟩
  have h1 := hbound x
  rw [hx, smul_zero, sub_zero] at h1
  have hnorm : ‖x - xStar‖ ≤ 0 := by nlinarith [norm_nonneg (x - xStar)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- Auxiliary prefix-indexed SA sequence returning `(X_0(ω), …, X_n(ω))`, ensuring `saSeq`
evaluates `λ_n` on the full trajectory `(X_0(ω), …, X_n(ω))`. -/
noncomputable def saTrajectory {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) : (n : ℕ) → Ω → (Fin (n + 1) → E) :=
  Nat.rec (fun _ _ ↦ x₀) fun n prev ω ↦
    Fin.snoc (prev ω)
      (prev ω (Fin.last n) - β n • (G (prev ω (Fin.last n)) + lam n (prev ω) • W (n + 1) ω))

/-- Stochastic Approximation (SA) sequence `X_n(ω) = saTrajectory ... n ω (Fin.last n)`, satisfying
`X_0 = x_0` and `X_{n+1} = X_n - β_n • (G(X_n) + λ_n(X_0, …, X_n) • W_{n+1})`. -/
noncomputable def saSeq {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (n : ℕ) (ω : Ω) : E :=
  saTrajectory G β lam W x₀ n ω (Fin.last n)

/-- Definitional characterization of `saSeq` as the final entry of `saTrajectory`. -/
lemma saSeq_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (n : ℕ) (ω : Ω) :
    saSeq G β lam W x₀ n ω = saTrajectory G β lam W x₀ n ω (Fin.last n) := by
  rfl

/-- Prefix restriction property `saTrajectory ... (n + 1) ω k.castSucc = saTrajectory ... n ω k`. -/
lemma saTrajectory_castSucc {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (n : ℕ) (ω : Ω) (k : Fin (n + 1)) :
    saTrajectory G β lam W x₀ (n + 1) ω k.castSucc = saTrajectory G β lam W x₀ n ω k := by
  simp only [saTrajectory, Fin.snoc_castSucc]

/-- Consistency between `saTrajectory` entries and `saSeq` at intermediate indices `k`. -/
lemma saTrajectory_eq_saSeq {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (n : ℕ) (ω : Ω) (k : Fin (n + 1)) :
    saTrajectory G β lam W x₀ n ω k = saSeq G β lam W x₀ k ω := by
  induction n with
  | zero =>
    fin_cases k
    rfl
  | succ n ih =>
    refine Fin.lastCases rfl (fun j ↦ ?_) k
    rw [saTrajectory_castSucc, ih j, Fin.val_castSucc]

/-- Initial condition `X_0(ω) = x₀` for `saSeq`. -/
@[simp]
lemma saSeq_zero {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (ω : Ω) :
    saSeq G β lam W x₀ 0 ω = x₀ := by
  rfl

/-- One-step recursion for `saTrajectory`. -/
lemma saTrajectory_succ {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (n : ℕ) (ω : Ω) :
    saTrajectory G β lam W x₀ (n + 1) ω =
      Fin.snoc (saTrajectory G β lam W x₀ n ω)
        (saTrajectory G β lam W x₀ n ω (Fin.last n) -
          β n • (G (saTrajectory G β lam W x₀ n ω (Fin.last n)) +
            lam n (saTrajectory G β lam W x₀ n ω) • W (n + 1) ω)) := by
  rfl

/-- One-step recursion `X_{n+1} = X_n - β_n • (G(X_n) + λ_n(X_0, …, X_n) • W_{n+1})` for `saSeq`. -/
@[simp]
lemma saSeq_succ {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E → E) (β : ℕ → ℝ) (lam : (n : ℕ) → (Fin (n + 1) → E) → ℝ)
    (W : ℕ → Ω → E) (x₀ : E) (n : ℕ) (ω : Ω) :
    saSeq G β lam W x₀ (n + 1) ω =
      saSeq G β lam W x₀ n ω -
        β n • (G (saSeq G β lam W x₀ n ω) +
          lam n (fun k : Fin (n + 1) ↦ saSeq G β lam W x₀ k ω) • W (n + 1) ω) := by
  have htraj : saTrajectory G β lam W x₀ n ω = fun k : Fin (n + 1) ↦ saSeq G β lam W x₀ k ω :=
    funext (saTrajectory_eq_saSeq G β lam W x₀ n ω)
  rw [saSeq_def, saTrajectory_succ, Fin.snoc_last, htraj]
  rfl

/-! ### Zero-Order Stochastic Gradient Descent Definitions -/

/-- Step-size `{η_n}` and finite-difference increment `{c_n}` conditions for zero-order SGD:
`η_n, c_n ∈ (0, 1)` with `lim_{n → ∞} η_n = 0` and `lim_{n → ∞} c_n = 0`. -/
structure IsSGDStepIncrement (η c : ℕ → ℝ) : Prop where
  /-- Positivity of step sizes `0 < η_n`. -/
  eta_pos : ∀ n, 0 < η n
  /-- Upper bound `η_n < 1`. -/
  eta_lt_one : ∀ n, η n < 1
  /-- Positivity of increments `0 < c_n`. -/
  c_pos : ∀ n, 0 < c n
  /-- Upper bound `c_n < 1`. -/
  c_lt_one : ∀ n, c n < 1
  /-- Convergence `η_n → 0` as `n → ∞`. -/
  eta_tendsto : Tendsto η atTop (𝓝 0)
  /-- Convergence `c_n → 0` as `n → ∞`. -/
  c_tendsto : Tendsto c atTop (𝓝 0)

/-- Unfolding characterization of `IsSGDStepIncrement`. -/
lemma isSGDStepIncrement_iff {η c : ℕ → ℝ} :
    IsSGDStepIncrement η c ↔
      (∀ n, 0 < η n) ∧ (∀ n, η n < 1) ∧ (∀ n, 0 < c n) ∧ (∀ n, c n < 1) ∧
        Tendsto η atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.eta_pos, h.eta_lt_one, h.c_pos, h.c_lt_one, h.eta_tendsto, h.c_tendsto⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Coordinatewise symmetric finite-difference quasi-contraction bound on `F : ℝ^d → ℝ` around
`x*`: for all sufficiently small `c > 0`, all `x ∈ ℝ^d`, and all `i ∈ Fin d`,
`|x_i - x*_i - (F(x + c e_i) - F(x - c e_i)) / (2 c b)| ≤ ρ ‖x - x*‖_∞ + a c`. -/
@[expose] def HasCoordinateFiniteDiffBound {d : ℕ} (F : (Fin d → ℝ) → ℝ)
    (xStar : Fin d → ℝ) : Prop :=
  ∃ ρ a b δ₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < a ∧ 0 < b ∧ 0 < δ₀ ∧
    ∀ c : ℝ, 0 < c → c < δ₀ → ∀ (x : Fin d → ℝ) (i : Fin d),
      |x i - xStar i - (F (x + c • Pi.single i 1) - F (x - c • Pi.single i 1)) / (2 * c * b)| ≤
        ρ * ‖x - xStar‖ + a * c

/-- Auxiliary prefix-indexed zero-order SGD trajectory returning `(Y_0(ω), …, Y_n(ω))`. -/
noncomputable def sgdTrajectory {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) : (n : ℕ) → Ω → (Fin (n + 1) → Fin d → ℝ) :=
  Nat.rec (fun _ _ ↦ y₀) fun n prev ω ↦
    Fin.snoc (prev ω) fun i ↦
      let Y := prev ω (Fin.last n)
      let ξ := lam n (prev ω)
      Y i - ψ n ω i * η n *
        (((F (Y + c n • Pi.single i 1) + ξ * M' (n + 1) ω i) -
          (F (Y - c n • Pi.single i 1) + ξ * M'' (n + 1) ω i)) / (2 * c n))

/-- Two-point coordinatewise zero-order Stochastic Gradient Descent (SGD) sequence
`Y_n(ω) = sgdTrajectory ... n ω (Fin.last n)`. -/
noncomputable def sgdSeq {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (n : ℕ) (ω : Ω) : Fin d → ℝ :=
  sgdTrajectory F η c lam ψ M' M'' y₀ n ω (Fin.last n)

/-- Definitional characterization of `sgdSeq` as the final entry of `sgdTrajectory`. -/
lemma sgdSeq_def {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (n : ℕ) (ω : Ω) :
    sgdSeq F η c lam ψ M' M'' y₀ n ω = sgdTrajectory F η c lam ψ M' M'' y₀ n ω (Fin.last n) := by
  rfl

/-- Prefix restriction property
`sgdTrajectory ... (n + 1) ω k.castSucc = sgdTrajectory ... n ω k`. -/
lemma sgdTrajectory_castSucc {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (n : ℕ) (ω : Ω) (k : Fin (n + 1)) :
    sgdTrajectory F η c lam ψ M' M'' y₀ (n + 1) ω k.castSucc =
      sgdTrajectory F η c lam ψ M' M'' y₀ n ω k := by
  simp only [sgdTrajectory, Fin.snoc_castSucc]

/-- Consistency between `sgdTrajectory` entries and `sgdSeq` at intermediate indices `k`. -/
lemma sgdTrajectory_eq_sgdSeq {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (n : ℕ) (ω : Ω) (k : Fin (n + 1)) :
    sgdTrajectory F η c lam ψ M' M'' y₀ n ω k = sgdSeq F η c lam ψ M' M'' y₀ k ω := by
  induction n with
  | zero =>
    fin_cases k
    rfl
  | succ n ih =>
    refine Fin.lastCases rfl (fun j ↦ ?_) k
    rw [sgdTrajectory_castSucc, ih j, Fin.val_castSucc]

/-- Initial condition `Y_0(ω) = y₀` for `sgdSeq`. -/
@[simp]
lemma sgdSeq_zero {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (ω : Ω) :
    sgdSeq F η c lam ψ M' M'' y₀ 0 ω = y₀ := by
  rfl

/-- One-step recursion for `sgdTrajectory`. -/
lemma sgdTrajectory_succ {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (n : ℕ) (ω : Ω) :
    sgdTrajectory F η c lam ψ M' M'' y₀ (n + 1) ω =
      Fin.snoc (sgdTrajectory F η c lam ψ M' M'' y₀ n ω) fun i ↦
        let Y := sgdTrajectory F η c lam ψ M' M'' y₀ n ω (Fin.last n)
        let ξ := lam n (sgdTrajectory F η c lam ψ M' M'' y₀ n ω)
        Y i - ψ n ω i * η n *
          (((F (Y + c n • Pi.single i 1) + ξ * M' (n + 1) ω i) -
            (F (Y - c n • Pi.single i 1) + ξ * M'' (n + 1) ω i)) / (2 * c n)) := by
  rfl

/-- Coordinatewise one-step recursion for `sgdSeq`. -/
@[simp]
lemma sgdSeq_succ {Ω : Type*} {d : ℕ}
    (F : (Fin d → ℝ) → ℝ) (η c : ℕ → ℝ)
    (lam : (n : ℕ) → (Fin (n + 1) → Fin d → ℝ) → ℝ)
    (ψ : ℕ → Ω → Fin d → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (y₀ : Fin d → ℝ) (n : ℕ) (ω : Ω) (i : Fin d) :
    sgdSeq F η c lam ψ M' M'' y₀ (n + 1) ω i =
      let Y := sgdSeq F η c lam ψ M' M'' y₀ n ω
      let ξ := lam n (fun k : Fin (n + 1) ↦ sgdSeq F η c lam ψ M' M'' y₀ k ω)
      Y i - ψ n ω i * η n *
        (((F (Y + c n • Pi.single i 1) + ξ * M' (n + 1) ω i) -
          (F (Y - c n • Pi.single i 1) + ξ * M'' (n + 1) ω i)) / (2 * c n)) := by
  have htraj : sgdTrajectory F η c lam ψ M' M'' y₀ n ω =
      fun k : Fin (n + 1) ↦ sgdSeq F η c lam ψ M' M'' y₀ k ω :=
    funext (sgdTrajectory_eq_sgdSeq F η c lam ψ M' M'' y₀ n ω)
  rw [sgdSeq_def, sgdTrajectory_succ, Fin.snoc_last, htraj]
  rfl

/-- Effective normalized measurement noise `W_{n+1} = (M'_{n+1} - M''_{n+1}) / (2 c_n)` in
zero-order SGD (`W_0 = 0`). -/
@[expose] noncomputable def sgdNoise {Ω : Type*} {d : ℕ} (c : ℕ → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ) :
    ℕ → Ω → Fin d → ℝ
  | 0, _ => 0
  | n + 1, ω => (1 / (2 * c n)) • (M' (n + 1) ω - M'' (n + 1) ω)

/-- Initial value `W_0 = 0` of `sgdNoise`. -/
@[simp]
lemma sgdNoise_zero {Ω : Type*} {d : ℕ} (c : ℕ → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ) (ω : Ω) :
    sgdNoise c M' M'' 0 ω = 0 :=
  rfl

/-- One-step formula `W_{n+1} = (1 / (2 c_n)) • (M'_{n+1} - M''_{n+1})` for `sgdNoise`. -/
@[simp]
lemma sgdNoise_succ {Ω : Type*} {d : ℕ} (c : ℕ → ℝ) (M' M'' : ℕ → Ω → Fin d → ℝ)
    (n : ℕ) (ω : Ω) :
    sgdNoise c M' M'' (n + 1) ω = (1 / (2 * c n)) • (M' (n + 1) ω - M'' (n + 1) ω) :=
  rfl

end ProbabilityTheory
