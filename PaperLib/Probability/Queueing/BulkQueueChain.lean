module

public import PaperLib.Probability.MarkovChain.FosterDrift
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GeneratingFunction
public import TauCeti.Probability.Kernel.PMF

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Kernel.Invariance

/-!
# Bulk-Service Queue Markov Chain: Kernel, Irreducibility, Stability, and Deficit Identity

This module formalizes the discrete-time bulk-service queue Markov chain on `ℕ` with random
service-capacity law `s : PMF ℕ` and arrival-batch law `y : PMF ℕ`, governed by the Lindley-type
bulk recursion `Q_{n+1} = (Q_n - S_{n+1})_+ + Y_{n+1}` (realized on `ℕ` via truncated subtraction
`bulkQueueStep q u k = (q - u) + k`).

## Main declarations

* `ProbabilityTheory.bulkQueueStep`, `ProbabilityTheory.bulkQueueKernel`,
  `ProbabilityTheory.bulkQueueLeftBehindMeasure`: one-step recursion, transition Markov kernel,
  and post-service left-behind distribution.
* `ProbabilityTheory.bulkQueueKernel_comp_eq_conv`,
  `ProbabilityTheory.eq_bulkQueueLeftBehindMeasure_conv_of_invariant`,
  `ProbabilityTheory.pgf_eq_pgf_bulkQueueLeftBehindMeasure_mul_of_invariant`: convolution and
  probability-generating-function factorization `Q(z) = R(z) * Y(z)` under stationarity.
* `ProbabilityTheory.isIrreducible_bulkQueueKernel_of_pos`,
  `ProbabilityTheory.isIrreducible_bulkQueueKernel_of_pos_zero_one`: counting-measure
  irreducibility criteria.
* `ProbabilityTheory.isPositiveRecurrent_bulkQueueKernel`,
  `ProbabilityTheory.existsUnique_invariant_bulkQueueKernel`,
  `ProbabilityTheory.invariant_bulkQueueKernel_real_singleton_zero_pos`,
  `ProbabilityTheory.integrable_natCast_of_invariant_bulkQueueKernel`,
  `ProbabilityTheory.integrable_natCast_sq_of_invariant_bulkQueueKernel`: Foster–Lyapunov
  positive recurrence, unique stationary distribution, and finite first and second stationary
  moments under `𝔼[Y] < 𝔼[S]` and bounded service capacity.
* `ProbabilityTheory.sub_integral_eq_sum_deficit_of_invariant_bulkQueueKernel`,
  `ProbabilityTheory.not_invariant_bulkQueueKernel_of_lt_integral`,
  `ProbabilityTheory.not_invariant_bulkQueueKernel_of_eq_integral`,
  `ProbabilityTheory.exists_invariant_bulkQueueKernel_iff`,
  `ProbabilityTheory.existsUnique_invariant_bulkQueueKernel_iff`: exact stationarity deficit
  identity, non-existence of invariant probability measures for `𝔼[Y] ≥ 𝔼[S]`, and sharp
  stability equivalence.
* `ProbabilityTheory.existsUnique_invariant_bulkQueueKernel_pure_one_poisson`,
  `ProbabilityTheory.invariant_bulkQueueKernel_pure_one_pure_one_dirac`: concrete fixed-capacity
  stable Poisson witness and critical-load degeneracy sharpness witness.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Bulk-service queue transition kernel and left-behind decomposition -/

section KernelAndLeftBehind

/-- One-step bulk-service queue state update `(q - u) + k`, where `q` is the current queue length,
`u` is the realized service capacity (using truncated subtraction on `ℕ`), and `k` is the arriving
batch size. -/
@[expose]
def bulkQueueStep (q u k : ℕ) : ℕ := (q - u) + k

/-- Definitional expansion of `ProbabilityTheory.bulkQueueStep`. -/
theorem bulkQueueStep_def (q u k : ℕ) : bulkQueueStep q u k = (q - u) + k := rfl

/-- Starting from an empty queue, the next state equals the arriving batch size. -/
@[simp, grind =]
theorem bulkQueueStep_zero (u k : ℕ) : bulkQueueStep 0 u k = k := by simp [bulkQueueStep_def]

/-- With zero service capacity, the queue increases by the arriving batch size. -/
@[simp, grind =]
theorem bulkQueueStep_zero_service (q k : ℕ) : bulkQueueStep q 0 k = q + k := by
  simp [bulkQueueStep_def]

/-- With zero arrivals, the queue decreases by the service capacity, truncated at zero. -/
@[simp, grind =]
theorem bulkQueueStep_zero_arrival (q u : ℕ) : bulkQueueStep q u 0 = q - u := by
  simp [bulkQueueStep_def]

/-- The **bulk-service queue transition kernel** on `ℕ` with service-capacity PMF `s` and
arrival-batch PMF `y`. From state `q`, the next state has the law of `(q - S) + Y` for independent
`S ~ s` and `Y ~ y`. -/
@[expose]
noncomputable def bulkQueueKernel (s y : PMF ℕ) : Kernel ℕ ℕ :=
  Kernel.ofPMF fun q ↦ s.bind fun u ↦ y.map fun k ↦ bulkQueueStep q u k

/-- Definitional expansion of `ProbabilityTheory.bulkQueueKernel`. -/
theorem bulkQueueKernel_def (s y : PMF ℕ) :
    bulkQueueKernel s y =
      Kernel.ofPMF fun q ↦ s.bind fun u ↦ y.map fun k ↦ bulkQueueStep q u k := rfl

/-- `bulkQueueKernel s y` is a Markov kernel for any service-capacity and arrival PMFs. -/
instance instIsMarkovKernelBulkQueueKernel (s y : PMF ℕ) :
    IsMarkovKernel (bulkQueueKernel s y) := by
  rw [bulkQueueKernel_def]; infer_instance

/-- Row evaluation of `bulkQueueKernel s y` as the pushforward of the product law `s ⊗ y` under
`p ↦ bulkQueueStep q p.1 p.2`. -/
theorem bulkQueueKernel_apply_eq_map_prod (s y : PMF ℕ) (q : ℕ) :
    bulkQueueKernel s y q =
      (s.toMeasure.prod y.toMeasure).map (fun p : ℕ × ℕ ↦ bulkQueueStep q p.1 p.2) := by
  ext A hA
  rw [bulkQueueKernel_def, Kernel.ofPMF_apply, PMF.toMeasure_bind_apply _ _ _ hA,
    Measure.map_apply Measurable.of_discrete hA,
    Measure.prod_apply (hA.preimage Measurable.of_discrete), lintegral_countable']
  refine tsum_congr fun u ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), mul_comm,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete, Measure.map_apply Measurable.of_discrete hA]
  rfl

/-- From state `0`, the one-step transition law of `bulkQueueKernel s y` equals `y.toMeasure`. -/
@[simp, grind =]
theorem bulkQueueKernel_zero (s y : PMF ℕ) : bulkQueueKernel s y 0 = y.toMeasure := by
  rw [bulkQueueKernel_apply_eq_map_prod,
    show (fun p : ℕ × ℕ ↦ bulkQueueStep 0 p.1 p.2) = Prod.snd from funext fun _ ↦ by simp,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Pointwise singleton transition probability of `bulkQueueKernel s y`. -/
theorem bulkQueueKernel_apply_singleton (s y : PMF ℕ) (q j : ℕ) :
    bulkQueueKernel s y q {j} =
      ∑' u : ℕ, s u * ∑' k : ℕ, if j = bulkQueueStep q u k then y k else 0 := by
  rw [bulkQueueKernel_def, Kernel.ofPMF_apply_singleton, PMF.bind_apply]
  refine tsum_congr fun u ↦ ?_
  rw [PMF.map_apply]; congr 1; exact tsum_congr fun k ↦ by split_ifs <;> rfl

/-- Lower bound on a one-step transition mass from a single realized `(u, k)` pair. -/
theorem mul_le_bulkQueueKernel_apply_singleton (s y : PMF ℕ) (q u k : ℕ) :
    s u * y k ≤ bulkQueueKernel s y q {bulkQueueStep q u k} := by
  rw [bulkQueueKernel_apply_singleton]
  refine le_trans ?_ (le_tsum (f := fun u' : ℕ ↦
    s u' * ∑' k' : ℕ, if bulkQueueStep q u k = bulkQueueStep q u' k' then y k' else 0) u)
  refine mul_le_mul_right ?_ (s u)
  refine le_trans ?_ (le_tsum (f := fun k' : ℕ ↦
    if bulkQueueStep q u k = bulkQueueStep q u k' then y k' else 0) k)
  simp

/-- The **left-behind distribution** `bulkQueueLeftBehindMeasure μ s` of the residual queue length
`(Q - S)_+` when `Q ~ μ` and `S ~ s` are independent. -/
@[expose]
noncomputable def bulkQueueLeftBehindMeasure (μ : Measure ℕ) (s : PMF ℕ) : Measure ℕ :=
  (μ.prod s.toMeasure).map (fun p : ℕ × ℕ ↦ p.1 - p.2)

/-- Definitional expansion of `ProbabilityTheory.bulkQueueLeftBehindMeasure`. -/
theorem bulkQueueLeftBehindMeasure_def (μ : Measure ℕ) (s : PMF ℕ) :
    bulkQueueLeftBehindMeasure μ s = (μ.prod s.toMeasure).map (fun p : ℕ × ℕ ↦ p.1 - p.2) := rfl

/-- If `μ` is a probability measure on `ℕ`, then so is `bulkQueueLeftBehindMeasure μ s`. -/
instance instIsProbabilityMeasureBulkQueueLeftBehindMeasure (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (s : PMF ℕ) :
    IsProbabilityMeasure (bulkQueueLeftBehindMeasure μ s) := by
  rw [bulkQueueLeftBehindMeasure_def]
  exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- If `μ` is a finite measure on `ℕ`, then so is `bulkQueueLeftBehindMeasure μ s`. -/
instance instIsFiniteMeasureBulkQueueLeftBehindMeasure (μ : Measure ℕ) [IsFiniteMeasure μ]
    (s : PMF ℕ) : IsFiniteMeasure (bulkQueueLeftBehindMeasure μ s) := by
  rw [bulkQueueLeftBehindMeasure_def]; exact Measure.isFiniteMeasure_map _ _

/-- One-step propagation of a measure `μ` on `ℕ` through `bulkQueueKernel s y` equals the
convolution of `bulkQueueLeftBehindMeasure μ s` with the arrival law `y.toMeasure`. -/
theorem bulkQueueKernel_comp_eq_conv (μ : Measure ℕ) (s y : PMF ℕ) :
    bulkQueueKernel s y ∘ₘ μ = bulkQueueLeftBehindMeasure μ s ∗ y.toMeasure := by
  ext A hA
  rw [Measure.bind_apply hA (bulkQueueKernel s y).aemeasurable, Measure.conv,
    Measure.map_apply Measurable.of_discrete hA, bulkQueueLeftBehindMeasure_def,
    Measure.prod_apply (hA.preimage Measurable.of_discrete),
    lintegral_map Measurable.of_discrete Measurable.of_discrete,
    lintegral_prod _ Measurable.of_discrete.aemeasurable]
  simp_rw [bulkQueueKernel_apply_eq_map_prod]
  refine lintegral_congr fun q ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hA,
    Measure.prod_apply (hA.preimage Measurable.of_discrete)]
  rfl

/-- **Stationary convolution factorization.** Any measure `π` on `ℕ` invariant under
`bulkQueueKernel s y` satisfies `π = bulkQueueLeftBehindMeasure π s ∗ y.toMeasure`. -/
theorem eq_bulkQueueLeftBehindMeasure_conv_of_invariant {s y : PMF ℕ} {π : Measure ℕ}
    (hπ : (bulkQueueKernel s y).Invariant π) :
    π = bulkQueueLeftBehindMeasure π s ∗ y.toMeasure :=
  hπ.def.symm.trans (bulkQueueKernel_comp_eq_conv π s y)

/-- **Stationary PGF factorization.** For any finite measure `π` invariant under
`bulkQueueKernel s y` and any `z ∈ [-1, 1]`,
`pgf id π z = pgf id (bulkQueueLeftBehindMeasure π s) z * pgf id y.toMeasure z`. -/
theorem pgf_eq_pgf_bulkQueueLeftBehindMeasure_mul_of_invariant {s y : PMF ℕ} {π : Measure ℕ}
    [IsFiniteMeasure π] (hπ : (bulkQueueKernel s y).Invariant π) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id π z = pgf id (bulkQueueLeftBehindMeasure π s) z * pgf id y.toMeasure z := by
  conv_lhs => rw [eq_bulkQueueLeftBehindMeasure_conv_of_invariant hπ]
  exact Measure.pgf_conv_of_abs_le_one (bulkQueueLeftBehindMeasure π s) y.toMeasure hz

end KernelAndLeftBehind

/-! ### 2. Irreducibility of the bulk-service queue chain -/

section Irreducibility

private lemma reaches_zero_of_exists_pos {s y : PMF ℕ} (hs : ∃ u > 0, 0 < s u) (hy0 : 0 < y 0)
    (q : ℕ) : (bulkQueueKernel s y).Reaches q 0 := by
  obtain ⟨u, hu_pos, hsu⟩ := hs
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    rcases eq_or_ne q 0 with rfl | hq0
    · exact Kernel.Reaches.refl 0
    · have hstep : (bulkQueueKernel s y).Reaches q (q - u) := Kernel.reaches_of_pos <|
        lt_of_lt_of_le (ENNReal.mul_pos hsu.ne' hy0.ne')
          (by simpa using mul_le_bulkQueueKernel_apply_singleton s y q u 0)
      exact hstep.trans (ih (q - u) (Nat.sub_lt (Nat.pos_of_ne_zero hq0) hu_pos))

/-- **Irreducibility under full arrival support.** If some positive service capacity has positive
probability (`∃ u > 0, 0 < s u`) and every arrival batch size has positive probability
(`∀ k, 0 < y k`), then `bulkQueueKernel s y` is irreducible with respect to `Measure.count`. -/
theorem isIrreducible_bulkQueueKernel_of_pos {s y : PMF ℕ} (hs : ∃ u > 0, 0 < s u)
    (hy : ∀ k : ℕ, 0 < y k) : (bulkQueueKernel s y).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro q k
  exact (reaches_zero_of_exists_pos hs (hy 0) q).trans <| Kernel.reaches_of_pos <| by
    rw [bulkQueueKernel_zero, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
    exact hy k

/-- **Irreducibility under `{0, 1}` arrival support and zero service atom.** If `0 < s 0`,
`∃ u > 0, 0 < s u`, `0 < y 0`, and `0 < y 1`, then `bulkQueueKernel s y` is irreducible with
respect to `Measure.count`. -/
theorem isIrreducible_bulkQueueKernel_of_pos_zero_one {s y : PMF ℕ} (hs0 : 0 < s 0)
    (hs : ∃ u > 0, 0 < s u) (hy0 : 0 < y 0) (hy1 : 0 < y 1) :
    (bulkQueueKernel s y).IsIrreducible Measure.count := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hup (n : ℕ) : (bulkQueueKernel s y).Reaches n (n + 1) := Kernel.reaches_of_pos <|
    lt_of_lt_of_le (ENNReal.mul_pos hs0.ne' hy1.ne')
      (by simpa using mul_le_bulkQueueKernel_apply_singleton s y n 0 1)
  have h0_to (k : ℕ) : (bulkQueueKernel s y).Reaches 0 k := by
    induction k with
    | zero => exact Kernel.Reaches.refl 0
    | succ k ih => exact ih.trans (hup k)
  intro q k
  exact (reaches_zero_of_exists_pos hs hy0 q).trans (h0_to k)

end Irreducibility

/-! ### 3. Foster–Lyapunov stability and stationary moment bounds under `𝔼[Y] < 𝔼[S]` -/

section StabilityAndMoments

private lemma ae_le_of_eq_zero_of_gt {s : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0) :
    ∀ᵐ u ∂s.toMeasure, u ≤ C := by
  rw [ae_iff, show {u : ℕ | ¬ u ≤ C} = ⋃ u ∈ {u : ℕ | C < u}, ({u} : Set ℕ) by ext u; simp,
    measure_biUnion_null_iff (Set.to_countable _)]
  intro u hu
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u)]; exact hsC u hu

private lemma integrable_of_eq_zero_of_gt {s : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0)
    (f : ℕ → ℝ) : Integrable f s.toMeasure := by
  let M : ℝ := (Finset.range (C + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ C)⟩
    fun u ↦ ‖f u‖
  refine (integrable_const M).mono' Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards [ae_le_of_eq_zero_of_gt hsC] with u hu
  exact Finset.le_sup' (f := fun u ↦ ‖f u‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hu))

private lemma integral_eq_sum_range_of_eq_zero_of_gt {s : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) (f : ℕ → ℝ) :
    ∫ u, f u ∂s.toMeasure = ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * f u := by
  rw [integral_countable (integrable_of_eq_zero_of_gt hsC f)]
  simp_rw [smul_eq_mul]
  refine tsum_eq_sum fun u hu ↦ ?_
  have hgt : u > C := Nat.lt_of_succ_le (not_lt.mp (by simpa [Finset.mem_range] using hu))
  rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u), hsC u hgt]
  simp

private lemma sum_real_singleton_eq_one_of_eq_zero_of_gt {s : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) :
    ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} = 1 := by
  have h := integral_eq_sum_range_of_eq_zero_of_gt hsC (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

private lemma integrable_finset_sum_nat {μ : Measure ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun k ↦ ∑ i ∈ s, f i k) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_prod_fst_prob (μ ν : Measure ℕ) [IsProbabilityMeasure ν] (f : ℕ → ℝ) :
    ∫ p : ℕ × ℕ, f p.1 ∂(μ.prod ν) = ∫ u, f u ∂μ := by
  have h := integral_prod_mul (μ := μ) (ν := ν) f (fun _ : ℕ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h; exact h

private lemma integral_prod_snd_prob (μ ν : Measure ℕ) [IsProbabilityMeasure μ] (g : ℕ → ℝ) :
    ∫ p : ℕ × ℕ, g p.2 ∂(μ.prod ν) = ∫ k, g k ∂ν := by
  have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ : ℕ ↦ (1 : ℝ)) g
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h; exact h

private lemma integrable_pow_le_of_integrable_pow {μ : Measure ℕ} [IsFiniteMeasure μ]
    {m n : ℕ} (hmn : m ≤ n) (hn : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) μ := by
  refine (hn.add (integrable_const (1 : ℝ))).mono' Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards with k
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg k) m)]
  rcases eq_or_ne k 0 with rfl | hk0
  · cases m with
    | zero => simp
    | succ m => rw [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m)]; positivity
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    linarith [pow_le_pow_right₀ hk1 hmn]

private lemma integrable_add_pow_nat {y : PMF ℕ} {n : ℕ}
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) y.toMeasure) (c : ℕ) :
    Integrable (fun k : ℕ ↦ ((c : ℝ) + (k : ℝ)) ^ n) y.toMeasure := by
  have hexp : ∀ k : ℕ, ((c : ℝ) + (k : ℝ)) ^ n =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * (c : ℝ) ^ i) * (k : ℝ) ^ (n - i) := fun k ↦ by
    rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  simp_rw [hexp]
  exact integrable_finset_sum_nat _ _ fun i _ ↦
    (integrable_pow_le_of_integrable_pow (Nat.sub_le n i) hy).const_mul _

private lemma integrable_bulkQueueKernel_pow {s y : PMF ℕ} {n : ℕ}
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) y.toMeasure) (q : ℕ) :
    Integrable (fun j : ℕ ↦ (j : ℝ) ^ n) (bulkQueueKernel s y q) := by
  rw [bulkQueueKernel_apply_eq_map_prod,
    integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable]
  refine ((integrable_add_pow_nat hy q).comp_snd s.toMeasure).mono'
    Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [Function.comp_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) n)]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
  exact_mod_cast Nat.add_le_add_right (Nat.sub_le q p.1) p.2

private lemma integral_bulkQueueKernel_pow_le_of_le {s y : PMF ℕ} {C q n : ℕ} (hq : q ≤ C)
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) y.toMeasure) :
    ∫ j, (j : ℝ) ^ n ∂bulkQueueKernel s y q ≤ ∫ k, ((C : ℝ) + (k : ℝ)) ^ n ∂y.toMeasure := by
  rw [bulkQueueKernel_apply_eq_map_prod,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have h1 : Integrable (fun p : ℕ × ℕ ↦ (bulkQueueStep q p.1 p.2 : ℝ) ^ n)
      (s.toMeasure.prod y.toMeasure) := by
    have := integrable_bulkQueueKernel_pow (s := s) hy q
    rwa [bulkQueueKernel_apply_eq_map_prod,
      integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aemeasurable] at this
  refine (integral_mono h1 ((integrable_add_pow_nat hy C).comp_snd s.toMeasure) fun p ↦ ?_).trans_eq
    (integral_prod_snd_prob s.toMeasure y.toMeasure fun k ↦ ((C : ℝ) + (k : ℝ)) ^ n)
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
  exact_mod_cast Nat.add_le_add_right ((Nat.sub_le q p.1).trans hq) p.2

private lemma summable_bulkQueueKernel_real_mul_pow {s y : PMF ℕ} {n : ℕ}
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) y.toMeasure) (q : ℕ) :
    Summable fun j : ℕ ↦ (bulkQueueKernel s y q).real {j} * (j : ℝ) ^ n := by
  refine (summable_measureReal_mul_norm_of_integrable
    (integrable_bulkQueueKernel_pow (s := s) hy q)).congr fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j) n)]

private lemma integral_bulkQueueKernel_natCast_of_gt {s y : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) (hy : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure)
    {q : ℕ} (hq : C < q) :
    ∫ j, (j : ℝ) ∂bulkQueueKernel s y q =
      (q : ℝ) - ∫ u, (u : ℝ) ∂s.toMeasure + ∫ k, (k : ℝ) ∂y.toMeasure := by
  rw [bulkQueueKernel_apply_eq_map_prod,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hae : (fun p : ℕ × ℕ ↦ (bulkQueueStep q p.1 p.2 : ℝ)) =ᵐ[s.toMeasure.prod y.toMeasure]
      fun p : ℕ × ℕ ↦ (q : ℝ) - (p.1 : ℝ) + (p.2 : ℝ) := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_le_of_eq_zero_of_gt hsC)] with p hp
    simp only [bulkQueueStep_def, Nat.cast_add, Nat.cast_sub (hp.trans hq.le)]
  rw [integral_congr_ae hae]
  have hi1 : Integrable (fun _ : ℕ × ℕ ↦ (q : ℝ)) (s.toMeasure.prod y.toMeasure) :=
    integrable_const _
  have hi2 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
    (integrable_of_eq_zero_of_gt hsC fun u ↦ (u : ℝ)).comp_fst y.toMeasure
  have hi3 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
    hy.comp_snd s.toMeasure
  have hi12 : Integrable (fun p : ℕ × ℕ ↦ (q : ℝ) - (p.1 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
    hi1.sub hi2
  rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_prod_fst_prob, integral_prod_snd_prob]

/-- **Positive recurrence of the bulk-service queue under `𝔼[Y] < 𝔼[S]`.** If the service capacity
is bounded by `C`, the arrival batch has finite mean strictly less than the mean service capacity,
and the chain is irreducible, then every state `q : ℕ` is positive recurrent. -/
theorem isPositiveRecurrent_bulkQueueKernel {s y : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0)
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure)
    (hmean : ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure)
    [(bulkQueueKernel s y).IsIrreducible Measure.count] (q : ℕ) :
    (bulkQueueKernel s y).IsPositiveRecurrent q := by
  have hy1 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 1) y.toMeasure := by simpa using hy
  refine Kernel.isPositiveRecurrent_of_foster_real (bulkQueueKernel s y) (Set.Iic C)
    (Set.finite_Iic C) ⟨0, Nat.zero_le C⟩
    (∫ u, (u : ℝ) ∂s.toMeasure - ∫ k, (k : ℝ) ∂y.toMeasure) (sub_pos.mpr hmean)
    (fun k : ℕ ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg k) (fun x hx ↦ ?_) (fun a _ ↦ ?_) q
  · have hsumm : Summable fun j : ℕ ↦ (bulkQueueKernel s y x).real {j} * (j : ℝ) := by
      simpa using summable_bulkQueueKernel_real_mul_pow (s := s) hy1 x
    have hint : Integrable (fun j : ℕ ↦ (j : ℝ)) (bulkQueueKernel s y x) := by
      simpa using integrable_bulkQueueKernel_pow (s := s) hy1 x
    refine ⟨hsumm, ?_⟩
    have htsum : ∑' j : ℕ, (bulkQueueKernel s y x).real {j} * (j : ℝ) =
        ∫ j, (j : ℝ) ∂bulkQueueKernel s y x := by
      rw [integral_countable hint]; simp_rw [smul_eq_mul]
    rw [htsum, integral_bulkQueueKernel_natCast_of_gt hsC hy (not_le.mp hx)]; linarith
  · simpa using summable_bulkQueueKernel_real_mul_pow (s := s) hy1 a

/-- **Unique invariant probability measure under `𝔼[Y] < 𝔼[S]`.** Under bounded service capacity,
strict negative drift `𝔼[Y] < 𝔼[S]`, and irreducibility, `bulkQueueKernel s y` admits a unique
invariant probability measure on `ℕ`. -/
theorem existsUnique_invariant_bulkQueueKernel {s y : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0)
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure)
    (hmean : ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure)
    [(bulkQueueKernel s y).IsIrreducible Measure.count] :
    ∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (bulkQueueKernel s y).Invariant π := by
  have hpos := isPositiveRecurrent_bulkQueueKernel hsC hy hmean 0
  exact ⟨(bulkQueueKernel s y).excursionProbMeasure 0,
    ⟨hpos.isProbabilityMeasure_excursionProbMeasure, hpos.invariant_excursionProbMeasure⟩,
    fun π ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure 0⟩

/-- On an irreducible bulk-service queue, every invariant probability measure assigns strictly
positive probability to the empty-queue state `{0}`. -/
theorem invariant_bulkQueueKernel_real_singleton_zero_pos {s y : PMF ℕ}
    (hirr : (bulkQueueKernel s y).IsIrreducible Measure.count) {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ : (bulkQueueKernel s y).Invariant π) : 0 < π.real {0} := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (hπ.apply_singleton_pos_of_isIrreducible 0).ne' (measure_ne_top π {0})

private lemma integrable_of_foster_drift_const {s y : PMF ℕ} {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ : (bulkQueueKernel s y).Invariant π)
    {f V : ℕ → ℝ} (hf0 : ∀ q, 0 ≤ f q) (hV0 : ∀ q, 0 ≤ V q)
    (hVint : ∀ q, Integrable V (bulkQueueKernel s y q)) {M : ℝ} (hM : 0 ≤ M)
    (hdrift : ∀ q, f q + ∫ j, V j ∂bulkQueueKernel s y q ≤ V q + M) :
    Integrable f π := by
  have hle := Kernel.lintegral_ofReal_le_of_foster_invariant (bulkQueueKernel s y) hπ
    Measurable.of_discrete Measurable.of_discrete (c := fun _ ↦ M) fun q ↦ by
    rw [Kernel.transitionOp_apply,
      ← ofReal_integral_eq_lintegral_ofReal (hVint q) (Filter.Eventually.of_forall hV0),
      ← ENNReal.ofReal_add (hf0 q) (integral_nonneg hV0), ← ENNReal.ofReal_add (hV0 q) hM]
    exact ENNReal.ofReal_le_ofReal (hdrift q)
  have hlt : ∫⁻ q, ENNReal.ofReal (f q) ∂π < ∞ := lt_of_le_of_lt hle (by
    rw [MeasureTheory.lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr fun q ↦ ?_) hlt
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf0 q)]

private lemma integrable_diff_sq_prod {s y : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0)
    (hy2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) y.toMeasure) :
    Integrable (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2) (s.toMeasure.prod y.toMeasure) := by
  have hp1_sq := (integrable_of_eq_zero_of_gt hsC fun u ↦ (u : ℝ) ^ 2).comp_fst y.toMeasure
  have hp2_sq := hy2.comp_snd s.toMeasure
  refine ((hp2_sq.const_mul 2).add (hp1_sq.const_mul 2)).mono'
    Measurable.of_discrete.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg ((p.2 : ℝ) - (p.1 : ℝ)))]
  nlinarith [sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ))]

private lemma integral_diff_sq_prod_le {s y : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0)
    (hy2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) y.toMeasure) :
    ∫ p : ℕ × ℕ, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 ∂(s.toMeasure.prod y.toMeasure) ≤
      2 * ∫ k, (k : ℝ) ^ 2 ∂y.toMeasure + 2 * (C : ℝ) ^ 2 := by
  have hp2_sq := hy2.comp_snd s.toMeasure
  have hle_ae : (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2) ≤ᵐ[s.toMeasure.prod y.toMeasure]
      fun p : ℕ × ℕ ↦ 2 * (p.2 : ℝ) ^ 2 + 2 * (C : ℝ) ^ 2 := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_le_of_eq_zero_of_gt hsC)] with p hp
    have hpR : (p.1 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hp
    nlinarith [sq_nonneg ((p.2 : ℝ) + (p.1 : ℝ)), Nat.cast_nonneg (α := ℝ) p.1]
  have hdom : Integrable (fun p : ℕ × ℕ ↦ 2 * (p.2 : ℝ) ^ 2 + 2 * (C : ℝ) ^ 2)
      (s.toMeasure.prod y.toMeasure) := (hp2_sq.const_mul 2).add (integrable_const _)
  refine (integral_mono_ae (integrable_diff_sq_prod hsC hy2) hdom hle_ae).trans_eq ?_
  rw [integral_add (hp2_sq.const_mul 2) (integrable_const _), integral_const_mul,
    integral_prod_snd_prob s.toMeasure y.toMeasure (fun k ↦ (k : ℝ) ^ 2),
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Finite stationary first moment.** If the service capacity is bounded by `C`, `𝔼[Y] < 𝔼[S]`,
and `𝔼[Y^2] < ∞`, then every invariant probability measure `π` of `bulkQueueKernel s y` has finite
first moment (`Integrable (fun k : ℕ ↦ (k : ℝ)) π`). -/
theorem integrable_natCast_of_invariant_bulkQueueKernel {s y : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) (hy2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) y.toMeasure)
    (hmean : ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure) {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ : (bulkQueueKernel s y).Invariant π) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) π := by
  have hy1 : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure := by
    simpa using integrable_pow_le_of_integrable_pow (show 1 ≤ 2 by omega) hy2
  set Δ : ℝ := ∫ u, (u : ℝ) ∂s.toMeasure - ∫ k, (k : ℝ) ∂y.toMeasure
  have hΔ : 0 < Δ := sub_pos.mpr hmean
  set B : ℝ := ∫ k, ((C : ℝ) + (k : ℝ)) ^ 2 ∂y.toMeasure
  have hB0 : 0 ≤ B := integral_nonneg fun k ↦ sq_nonneg _
  have h2_0 : 0 ≤ ∫ k, (k : ℝ) ^ 2 ∂y.toMeasure := integral_nonneg fun k ↦ sq_nonneg _
  set M : ℝ := 2 * Δ * (C : ℝ) + B + 2 * (C : ℝ) ^ 2 + 2 * ∫ k, (k : ℝ) ^ 2 ∂y.toMeasure
  have h2Δ_int : Integrable (fun q : ℕ ↦ 2 * Δ * (q : ℝ)) π := by
    refine integrable_of_foster_drift_const hπ (V := fun q : ℕ ↦ (q : ℝ) ^ 2) (M := M)
      (fun q ↦ by positivity) (fun q ↦ sq_nonneg _)
      (fun q ↦ integrable_bulkQueueKernel_pow (s := s) hy2 q) (by positivity) fun q ↦ ?_
    by_cases hq : q ≤ C
    · have hstep := integral_bulkQueueKernel_pow_le_of_le (s := s) hq hy2
      have hqR : (q : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hq
      nlinarith [sq_nonneg (q : ℝ), sq_nonneg (C : ℝ)]
    · rw [bulkQueueKernel_apply_eq_map_prod,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      have hae : (fun p : ℕ × ℕ ↦ (bulkQueueStep q p.1 p.2 : ℝ) ^ 2) =ᵐ[
          s.toMeasure.prod y.toMeasure]
          fun p : ℕ × ℕ ↦ (q : ℝ) ^ 2 + 2 * (q : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)) +
            ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by
        filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_le_of_eq_zero_of_gt hsC)] with p hp
        simp only [bulkQueueStep_def, Nat.cast_add, Nat.cast_sub (hp.trans (not_le.mp hq).le)]
        ring
      rw [integral_congr_ae hae]
      have hp1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
        (integrable_of_eq_zero_of_gt hsC fun u ↦ (u : ℝ)).comp_fst y.toMeasure
      have hp2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
        hy1.comp_snd s.toMeasure
      have hterm2 : Integrable (fun p : ℕ × ℕ ↦ 2 * (q : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)))
          (s.toMeasure.prod y.toMeasure) := (hp2.sub hp1).const_mul _
      have h01 : Integrable (fun p : ℕ × ℕ ↦ (q : ℝ) ^ 2 + 2 * (q : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)))
          (s.toMeasure.prod y.toMeasure) := (integrable_const _).add hterm2
      rw [integral_add h01 (integrable_diff_sq_prod hsC hy2),
        integral_add (integrable_const _) hterm2, integral_const, probReal_univ, smul_eq_mul,
        one_mul, integral_const_mul, integral_sub hp2 hp1, integral_prod_snd_prob,
        integral_prod_fst_prob]
      have hsq_bound := integral_diff_sq_prod_le hsC hy2
      have hC0 : 0 ≤ (C : ℝ) := Nat.cast_nonneg C
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
  refine (h2Δ_int.const_mul (2 * Δ)⁻¹).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  field_simp [hΔ.ne']

/-- **Finite stationary second moment.** If the service capacity is bounded by `C`, `𝔼[Y] < 𝔼[S]`,
and `𝔼[Y^3] < ∞`, then every invariant probability measure `π` of `bulkQueueKernel s y` has finite
second moment (`Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) π`). -/
theorem integrable_natCast_sq_of_invariant_bulkQueueKernel {s y : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) (hy3 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) y.toMeasure)
    (hmean : ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure) {π : Measure ℕ}
    [IsProbabilityMeasure π] (hπ : (bulkQueueKernel s y).Invariant π) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) π := by
  have hy2 := integrable_pow_le_of_integrable_pow (show 2 ≤ 3 by omega) hy3
  have hy1 : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure := by
    simpa using integrable_pow_le_of_integrable_pow (show 1 ≤ 3 by omega) hy3
  set Δ : ℝ := ∫ u, (u : ℝ) ∂s.toMeasure - ∫ k, (k : ℝ) ∂y.toMeasure
  have hΔ : 0 < Δ := sub_pos.mpr hmean
  set B3 : ℝ := ∫ k, ((C : ℝ) + (k : ℝ)) ^ 3 ∂y.toMeasure
  have hB3_0 : 0 ≤ B3 := integral_nonneg fun k ↦ by positivity
  set E2 : ℝ := 2 * ∫ k, (k : ℝ) ^ 2 ∂y.toMeasure + 2 * (C : ℝ) ^ 2
  have hE2_0 : 0 ≤ E2 := by
    have : 0 ≤ ∫ k, (k : ℝ) ^ 2 ∂y.toMeasure := integral_nonneg fun k ↦ sq_nonneg _
    positivity
  set E3 : ℝ := ∫ k, (k : ℝ) ^ 3 ∂y.toMeasure
  have hE3_0 : 0 ≤ E3 := integral_nonneg fun k ↦ by positivity
  set M : ℝ := 2 * Δ * (C : ℝ) ^ 2 + B3 + 9 * E2 ^ 2 / (4 * Δ) + E3
  have h2Δ_int : Integrable (fun q : ℕ ↦ 2 * Δ * (q : ℝ) ^ 2) π := by
    refine integrable_of_foster_drift_const hπ (V := fun q : ℕ ↦ (q : ℝ) ^ 3) (M := M)
      (fun q ↦ by positivity) (fun q ↦ by positivity)
      (fun q ↦ integrable_bulkQueueKernel_pow (s := s) hy3 q) (by positivity) fun q ↦ ?_
    by_cases hq : q ≤ C
    · have hstep := integral_bulkQueueKernel_pow_le_of_le (s := s) hq hy3
      have hq2_le : (q : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg q) (Nat.cast_le.mpr hq) 2
      have hq3 : 0 ≤ (q : ℝ) ^ 3 := by positivity
      have hdiv : 0 ≤ 9 * E2 ^ 2 / (4 * Δ) := by positivity
      nlinarith
    · rw [bulkQueueKernel_apply_eq_map_prod,
        integral_map Measurable.of_discrete.aemeasurable
          Measurable.of_discrete.aestronglyMeasurable]
      have hae : (fun p : ℕ × ℕ ↦ (bulkQueueStep q p.1 p.2 : ℝ) ^ 3) =ᵐ[
          s.toMeasure.prod y.toMeasure]
          fun p : ℕ × ℕ ↦ (q : ℝ) ^ 3 + 3 * (q : ℝ) ^ 2 * ((p.2 : ℝ) - (p.1 : ℝ)) +
            3 * (q : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (p.1 : ℝ)) ^ 3 := by
        filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
          (ae_le_of_eq_zero_of_gt hsC)] with p hp
        simp only [bulkQueueStep_def, Nat.cast_add, Nat.cast_sub (hp.trans (not_le.mp hq).le)]
        ring
      rw [integral_congr_ae hae]
      have hp1 : Integrable (fun p : ℕ × ℕ ↦ (p.1 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
        (integrable_of_eq_zero_of_gt hsC fun u ↦ (u : ℝ)).comp_fst y.toMeasure
      have hp2 : Integrable (fun p : ℕ × ℕ ↦ (p.2 : ℝ)) (s.toMeasure.prod y.toMeasure) :=
        hy1.comp_snd s.toMeasure
      have hp1_cu := (integrable_of_eq_zero_of_gt hsC fun u ↦ (u : ℝ) ^ 3).comp_fst y.toMeasure
      have hp2_cu := hy3.comp_snd s.toMeasure
      have hdiff_sq := integrable_diff_sq_prod hsC hy2
      have hdiff_cu : Integrable (fun p : ℕ × ℕ ↦ ((p.2 : ℝ) - (p.1 : ℝ)) ^ 3)
          (s.toMeasure.prod y.toMeasure) := by
        refine ((hp2_cu.const_mul 4).add (hp1_cu.const_mul 4)).mono'
          Measurable.of_discrete.aestronglyMeasurable ?_
        filter_upwards with p
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
        have ha : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (p.2 : ℝ) + (p.1 : ℝ) := by
          calc |(p.2 : ℝ) - (p.1 : ℝ)| ≤ |(p.2 : ℝ)| + |(p.1 : ℝ)| := abs_sub _ _
            _ = (p.2 : ℝ) + (p.1 : ℝ) := by
                rw [abs_of_nonneg (Nat.cast_nonneg p.2), abs_of_nonneg (Nat.cast_nonneg p.1)]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) ha 3
        have h2 : 0 ≤ 3 * ((p.2 : ℝ) + (p.1 : ℝ)) * ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 := by positivity
        linarith
      have ht1 : Integrable (fun p : ℕ × ℕ ↦ 3 * (q : ℝ) ^ 2 * ((p.2 : ℝ) - (p.1 : ℝ)))
          (s.toMeasure.prod y.toMeasure) := (hp2.sub hp1).const_mul _
      have ht2 : Integrable (fun p : ℕ × ℕ ↦ 3 * (q : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2)
          (s.toMeasure.prod y.toMeasure) := hdiff_sq.const_mul _
      have h01 : Integrable (fun p : ℕ × ℕ ↦
          (q : ℝ) ^ 3 + 3 * (q : ℝ) ^ 2 * ((p.2 : ℝ) - (p.1 : ℝ)))
          (s.toMeasure.prod y.toMeasure) := (integrable_const _).add ht1
      have h012 : Integrable (fun p : ℕ × ℕ ↦
          (q : ℝ) ^ 3 + 3 * (q : ℝ) ^ 2 * ((p.2 : ℝ) - (p.1 : ℝ)) +
            3 * (q : ℝ) * ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2)
          (s.toMeasure.prod y.toMeasure) := h01.add ht2
      rw [integral_add h012 hdiff_cu, integral_add h01 ht2,
        integral_add (integrable_const _) ht1, integral_const, probReal_univ, smul_eq_mul, one_mul,
        integral_const_mul, integral_sub hp2 hp1, integral_prod_snd_prob, integral_prod_fst_prob,
        integral_const_mul]
      have hsq_bound : ∫ p : ℕ × ℕ, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 2 ∂(s.toMeasure.prod y.toMeasure) ≤
          E2 := integral_diff_sq_prod_le hsC hy2
      have hcu_bound : ∫ p : ℕ × ℕ, ((p.2 : ℝ) - (p.1 : ℝ)) ^ 3 ∂(s.toMeasure.prod y.toMeasure) ≤
          E3 := (integral_mono hdiff_cu hp2_cu fun p ↦
            (Odd.strictMono_pow ⟨1, rfl⟩).monotone (sub_le_self _ (Nat.cast_nonneg _))).trans_eq
          (integral_prod_snd_prob s.toMeasure y.toMeasure fun k ↦ (k : ℝ) ^ 3)
      have hquad : 3 * (q : ℝ) * E2 ≤ Δ * (q : ℝ) ^ 2 + 9 * E2 ^ 2 / (4 * Δ) := by
        have hsub : 0 ≤ (2 * Δ * (q : ℝ) - 3 * E2) ^ 2 / (4 * Δ) :=
          div_nonneg (sq_nonneg _) (by positivity)
        have heq : Δ * (q : ℝ) ^ 2 + 9 * E2 ^ 2 / (4 * Δ) - 3 * (q : ℝ) * E2 =
            (2 * Δ * (q : ℝ) - 3 * E2) ^ 2 / (4 * Δ) := by field_simp [hΔ.ne']; ring
        linarith
      have hterm2_le := mul_le_mul_of_nonneg_left hsq_bound
        (by positivity : 0 ≤ 3 * (q : ℝ))
      nlinarith [Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) C]
  refine (h2Δ_int.const_mul (2 * Δ)⁻¹).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  field_simp [hΔ.ne']

end StabilityAndMoments

/-! ### 4. Exact stationarity deficit identity and instability for `𝔼[Y] ≥ 𝔼[S]` -/

section DeficitAndInstability

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (g : ι → ℝ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma pow_mul_integral_sub_eq {π : Measure ℕ} [IsProbabilityMeasure π]
    {z : ℝ} (hz : |z| ≤ 1) (u : ℕ) :
    z ^ u * ∫ m, z ^ (m - u) ∂π =
      pgf id π z - ∑ m ∈ Finset.range u, π.real {m} * (z ^ m - z ^ u) := by
  have hint1 : Integrable (fun m : ℕ ↦ z ^ (m - u)) π :=
    integrable_pow_of_abs_le_one Measurable.of_discrete.aemeasurable hz
  have hint2 : Integrable (fun m : ℕ ↦ z ^ m) π :=
    integrable_pow_of_abs_le_one aemeasurable_id hz
  have hdiff : ∀ m : ℕ, z ^ m - z ^ u * z ^ (m - u) =
      Set.indicator (Finset.range u : Set ℕ) (fun m ↦ z ^ m - z ^ u) m := fun m ↦ by
    by_cases hm : m < u
    · rw [Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_range.mpr hm)),
        Nat.sub_eq_zero_of_le hm.le, pow_zero, mul_one]
    · rw [Set.indicator_of_notMem (by simpa [Finset.mem_range] using hm), ← pow_add,
        Nat.add_sub_of_le (not_lt.mp hm), sub_self]
  have hsum : ∫ m, (z ^ m - z ^ u * z ^ (m - u)) ∂π =
      ∑ m ∈ Finset.range u, π.real {m} * (z ^ m - z ^ u) := by
    have hind_int : Integrable
        (Set.indicator (Finset.range u : Set ℕ) (fun m : ℕ ↦ z ^ m - z ^ u)) π := by
      rw [← funext hdiff]; exact hint2.sub (hint1.const_mul _)
    simp_rw [hdiff]
    rw [integral_countable hind_int,
      tsum_eq_sum (s := Finset.range u) fun m hm ↦ by
        rw [Set.indicator_of_notMem (by simpa using hm), smul_zero]]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hm), smul_eq_mul]
  rw [integral_sub hint2 (hint1.const_mul _), integral_const_mul,
    show ∫ m : ℕ, z ^ m ∂π = pgf id π z from (pgf_def id π z).symm] at hsum
  linarith

private lemma pow_mul_pgf_leftBehind_eq {s : PMF ℕ} {C : ℕ} (hsC : ∀ u > C, s u = 0)
    {π : Measure ℕ} [IsProbabilityMeasure π] {z : ℝ} (hz : |z| ≤ 1) :
    z ^ C * pgf id (bulkQueueLeftBehindMeasure π s) z =
      (∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * z ^ (C - u)) * pgf id π z -
        ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * z ^ (C - u) *
          ∑ m ∈ Finset.range u, π.real {m} * (z ^ m - z ^ u) := by
  have hR : pgf id (bulkQueueLeftBehindMeasure π s) z =
      ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * ∫ m, z ^ (m - u) ∂π := by
    rw [bulkQueueLeftBehindMeasure_def, pgf_map Measurable.of_discrete.aemeasurable, pgf_def,
      integral_prod_symm _ (integrable_pow_of_abs_le_one Measurable.of_discrete.aemeasurable hz)]
    exact integral_eq_sum_range_of_eq_zero_of_gt hsC fun u ↦ ∫ m, z ^ (m - u) ∂π
  rw [hR, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hpow : z ^ C = z ^ (C - u) * z ^ u := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
  rw [hpow]
  calc z ^ (C - u) * z ^ u * (s.toMeasure.real {u} * ∫ m, z ^ (m - u) ∂π)
      = s.toMeasure.real {u} * z ^ (C - u) * (z ^ u * ∫ m, z ^ (m - u) ∂π) := by ring
    _ = s.toMeasure.real {u} * z ^ (C - u) *
          (pgf id π z - ∑ m ∈ Finset.range u, π.real {m} * (z ^ m - z ^ u)) := by
        rw [pow_mul_integral_sub_eq hz u]
    _ = _ := by ring

private lemma tendsto_pgf_nhdsLT_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    Tendsto (fun z : ℝ ↦ pgf id μ z) (𝓝[<] 1) (𝓝 1) := by
  have htend : Tendsto (fun z : ℝ ↦ ∫ k : ℕ, z ^ k ∂μ) (𝓝[<] 1) (𝓝 (∫ _k : ℕ, (1 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℕ ↦ (1 : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) ?_
      (integrable_const 1) (Filter.Eventually.of_forall fun k ↦ by
        simpa using
          (tendsto_id'.2 nhdsWithin_le_nhds : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1)).pow k)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_pow, abs_of_pos hz.1]; exact pow_le_one₀ hz.1.le hz.2.le
  rw [show ∫ _k : ℕ, (1 : ℝ) ∂μ = 1 by simp] at htend
  exact htend.congr fun z ↦ (pgf_def id μ z).symm

private lemma tendsto_one_sub_pgf_div_nhdsLT_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Tendsto (fun z : ℝ ↦ (1 - pgf id μ z) / (1 - z)) (𝓝[<] 1) (𝓝 (∫ k, (k : ℝ) ∂μ)) := by
  have htend : Tendsto (fun z : ℝ ↦ ∫ k : ℕ, (∑ j ∈ Finset.range k, z ^ j) ∂μ) (𝓝[<] 1)
      (𝓝 (∫ k : ℕ, (k : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k : ℕ ↦ (k : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) ?_ hμ ?_
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      exact Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg hz.1.le j)]
        exact (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hz.1.le hz.2.le).trans_eq (by simp)
    · exact Filter.Eventually.of_forall fun k ↦ by
        simpa using tendsto_finset_sum_real (Finset.range k) (fun j z ↦ z ^ j) (fun _ ↦ (1 : ℝ))
          fun j _ ↦ by
            simpa using
              (tendsto_id'.2 nhdsWithin_le_nhds : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1)).pow j
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hz_abs : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2.le
  have h1_eq : (1 : ℝ) - pgf id μ z = ∫ k : ℕ, (1 - z ^ k) ∂μ := by
    have hsub := integral_sub (integrable_const (1 : ℝ))
      (integrable_pow_of_abs_le_one (μ := μ) aemeasurable_id hz_abs)
    simp only [id_eq, integral_const, probReal_univ, smul_eq_mul, one_mul] at hsub
    rw [hsub, pgf_def]; rfl
  rw [h1_eq, ← integral_div]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦
    eq_div_of_mul_eq h1z (geom_sum_mul_neg z k))

/-- **Exact stationarity deficit identity.** For any invariant probability measure `π` of
`bulkQueueKernel s y` with service capacity bounded by `C` and integrable arrival batch `y`, the
mean service surplus `𝔼[S] - 𝔼[Y]` equals the expected unused service capacity:
`∫ u, (u : ℝ) ∂s.toMeasure - ∫ k, (k : ℝ) ∂y.toMeasure =`
`∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *`
`∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - m)`. -/
theorem sub_integral_eq_sum_deficit_of_invariant_bulkQueueKernel {s y : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) (hy : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure)
    {π : Measure ℕ} [IsProbabilityMeasure π] (hπ : (bulkQueueKernel s y).Invariant π) :
    ∫ u, (u : ℝ) ∂s.toMeasure - ∫ k, (k : ℝ) ∂y.toMeasure =
      ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *
        ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)) := by
  let PS (z : ℝ) : ℝ := ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * z ^ (C - u)
  let DC (z : ℝ) : ℝ := ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * z ^ (C - u) *
    ∑ m ∈ Finset.range u, π.real {m} * (z ^ m - z ^ u)
  have hident : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      pgf id π z * ((PS z - z ^ C) / (1 - z) - PS z * ((1 - pgf id y.toMeasure z) / (1 - z))) =
        pgf id y.toMeasure z * (DC z / (1 - z)) := fun z hz ↦ by
    have hz_abs : |z| ≤ 1 := by rw [abs_of_pos hz.1]; exact hz.2.le
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
    have hmul : z ^ C * pgf id π z = pgf id y.toMeasure z * (PS z * pgf id π z - DC z) := by
      calc z ^ C * pgf id π z
          = pgf id y.toMeasure z * (z ^ C * pgf id (bulkQueueLeftBehindMeasure π s) z) := by
            rw [pgf_eq_pgf_bulkQueueLeftBehindMeasure_mul_of_invariant hπ hz_abs]; ring
        _ = pgf id y.toMeasure z * (PS z * pgf id π z - DC z) := by
            rw [pow_mul_pgf_leftBehind_eq hsC (π := π) hz_abs]
    field_simp [h1z]; linarith
  have hz_id : Tendsto (fun z : ℝ ↦ z) (𝓝[<] 1) (𝓝 1) := tendsto_id'.2 nhdsWithin_le_nhds
  have hPS_lim : Tendsto PS (𝓝[<] 1) (𝓝 1) := by
    simpa [PS, sum_real_singleton_eq_one_of_eq_zero_of_gt hsC] using
      tendsto_finset_sum_real (Finset.range (C + 1))
        (fun u z ↦ s.toMeasure.real {u} * z ^ (C - u))
        (fun u ↦ s.toMeasure.real {u} * (1 : ℝ) ^ (C - u))
        fun u _ ↦ (hz_id.pow (C - u)).const_mul _
  have hPS_diff_lim : Tendsto (fun z : ℝ ↦ (PS z - z ^ C) / (1 - z)) (𝓝[<] 1)
      (𝓝 (∫ u, (u : ℝ) ∂s.toMeasure)) := by
    have hsum_lim : Tendsto (fun z : ℝ ↦ ∑ u ∈ Finset.range (C + 1),
        s.toMeasure.real {u} * z ^ (C - u) * ∑ j ∈ Finset.range u, z ^ j) (𝓝[<] 1)
        (𝓝 (∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * (u : ℝ))) := by
      simpa using tendsto_finset_sum_real (Finset.range (C + 1))
        (fun u z ↦ s.toMeasure.real {u} * z ^ (C - u) * ∑ j ∈ Finset.range u, z ^ j)
        (fun u ↦ s.toMeasure.real {u} * (1 : ℝ) ^ (C - u) * ∑ _j ∈ Finset.range u, (1 : ℝ))
        fun u _ ↦ ((hz_id.pow (C - u)).const_mul (s.toMeasure.real {u})).mul
          (tendsto_finset_sum_real (Finset.range u) (fun j z ↦ z ^ j) (fun _ ↦ (1 : ℝ))
            fun j _ ↦ by simpa using hz_id.pow j)
    rw [integral_eq_sum_range_of_eq_zero_of_gt hsC fun u ↦ (u : ℝ)]
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
    have hPS_sub : PS z - z ^ C = ∑ u ∈ Finset.range (C + 1),
        s.toMeasure.real {u} * z ^ (C - u) * (1 - z ^ u) := by
      have h1 : z ^ C = ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} * z ^ C := by
        rw [← Finset.sum_mul, sum_real_singleton_eq_one_of_eq_zero_of_gt hsC, one_mul]
      conv_lhs => rw [h1]
      dsimp only [PS]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hpow : z ^ (C - u) * z ^ u = z ^ C := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu))]
      rw [mul_sub, mul_one, mul_assoc, hpow]
    rw [hPS_sub, Finset.sum_div]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [mul_div_assoc]; congr 1; exact eq_div_of_mul_eq h1z (geom_sum_mul_neg z u)
  have hLHS : Tendsto (fun z : ℝ ↦
      pgf id π z * ((PS z - z ^ C) / (1 - z) - PS z * ((1 - pgf id y.toMeasure z) / (1 - z))))
      (𝓝[<] 1) (𝓝 (∫ u, (u : ℝ) ∂s.toMeasure - ∫ k, (k : ℝ) ∂y.toMeasure)) := by
    simpa using (tendsto_pgf_nhdsLT_one π).mul
      (hPS_diff_lim.sub (hPS_lim.mul (tendsto_one_sub_pgf_div_nhdsLT_one y.toMeasure hy)))
  have hDC_lim : Tendsto (fun z : ℝ ↦ DC z / (1 - z)) (𝓝[<] 1)
      (𝓝 (∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *
        ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)))) := by
    have hsum_lim : Tendsto (fun z : ℝ ↦ ∑ u ∈ Finset.range (C + 1),
        s.toMeasure.real {u} * z ^ (C - u) *
          ∑ m ∈ Finset.range u, π.real {m} * (z ^ m * ∑ j ∈ Finset.range (u - m), z ^ j))
        (𝓝[<] 1) (𝓝 (∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *
          ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)))) := by
      refine tendsto_finset_sum_real _ _ _ fun u _ ↦ ?_
      have hinner := tendsto_finset_sum_real (Finset.range u)
        (fun m z ↦ π.real {m} * (z ^ m * ∑ j ∈ Finset.range (u - m), z ^ j))
        (fun m ↦ π.real {m} * ((u : ℝ) - (m : ℝ))) fun m hm ↦ by
          have hg := tendsto_finset_sum_real (Finset.range (u - m)) (fun j z ↦ z ^ j)
            (fun _ ↦ (1 : ℝ)) fun j _ ↦ by simpa using hz_id.pow j
          simpa [Nat.cast_sub (Finset.mem_range.mp hm).le] using
            ((hz_id.pow m).mul hg).const_mul (π.real {m})
      simpa using (((hz_id.pow (C - u)).const_mul (s.toMeasure.real {u})).mul hinner)
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
    dsimp only [DC]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [mul_div_assoc, Finset.sum_div]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hpow : z ^ m - z ^ u = z ^ m * (1 - z ^ (u - m)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hm).le]
    rw [mul_div_assoc, hpow, mul_div_assoc]; congr 2
    exact eq_div_of_mul_eq h1z (geom_sum_mul_neg z (u - m))
  have hRHS_raw : Tendsto (fun z : ℝ ↦ pgf id y.toMeasure z * (DC z / (1 - z))) (𝓝[<] 1)
      (𝓝 (∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *
        ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)))) := by
    simpa using (tendsto_pgf_nhdsLT_one y.toMeasure).mul hDC_lim
  have hRHS : Tendsto (fun z : ℝ ↦
      pgf id π z * ((PS z - z ^ C) / (1 - z) - PS z * ((1 - pgf id y.toMeasure z) / (1 - z))))
      (𝓝[<] 1) (𝓝 (∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *
        ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)))) :=
    hRHS_raw.congr' <| by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with z hz
      exact (hident z hz).symm
  exact tendsto_nhds_unique hLHS hRHS

/-- **Instability in the supercritical regime `𝔼[S] < 𝔼[Y]`.** Under bounded service capacity and
integrable arrivals, if `𝔼[S] < 𝔼[Y]` then `bulkQueueKernel s y` admits no invariant probability
measure. -/
theorem not_invariant_bulkQueueKernel_of_lt_integral {s y : PMF ℕ} {C : ℕ}
    (hsC : ∀ u > C, s u = 0) (hy : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure)
    (hmean : ∫ u, (u : ℝ) ∂s.toMeasure < ∫ k, (k : ℝ) ∂y.toMeasure)
    {π : Measure ℕ} [IsProbabilityMeasure π] : ¬ (bulkQueueKernel s y).Invariant π := by
  intro hπ
  have hid := sub_integral_eq_sum_deficit_of_invariant_bulkQueueKernel hsC hy hπ
  have hnonneg : 0 ≤ ∑ u ∈ Finset.range (C + 1), s.toMeasure.real {u} *
      ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)) :=
    Finset.sum_nonneg fun u _ ↦ mul_nonneg measureReal_nonneg <| Finset.sum_nonneg fun m hm ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hm).le))
  linarith

/-- **Instability in the critical regime `𝔼[S] = 𝔼[Y]`.** Under bounded service capacity `C ≥ 1`
with `0 < s C` and `0 < y 0`, if `𝔼[S] = 𝔼[Y]` then `bulkQueueKernel s y` admits no invariant
probability measure. -/
theorem not_invariant_bulkQueueKernel_of_eq_integral {s y : PMF ℕ} {C : ℕ} (hC : 1 ≤ C)
    (hsC : ∀ u > C, s u = 0) (hsC_pos : 0 < s C) (hy0 : 0 < y 0)
    (hy : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure)
    (hmean : ∫ u, (u : ℝ) ∂s.toMeasure = ∫ k, (k : ℝ) ∂y.toMeasure)
    {π : Measure ℕ} [IsProbabilityMeasure π] : ¬ (bulkQueueKernel s y).Invariant π := by
  classical
  intro hπ
  have hid := sub_integral_eq_sum_deficit_of_invariant_bulkQueueKernel hsC hy hπ
  rw [hmean, sub_self] at hid
  have hterm_nonneg : ∀ u ∈ Finset.range (C + 1),
      0 ≤ s.toMeasure.real {u} * ∑ m ∈ Finset.range u, π.real {m} * ((u : ℝ) - (m : ℝ)) :=
    fun u _ ↦ mul_nonneg measureReal_nonneg <| Finset.sum_nonneg fun m hm ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hm).le))
  have hC_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hid.symm C
    (Finset.mem_range.mpr (Nat.lt_succ_self C))
  have hsC_real_pos : 0 < s.toMeasure.real {C} := by
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton C)]
    exact ENNReal.toReal_pos hsC_pos.ne' (s.apply_ne_top C)
  have hinner_zero : ∑ m ∈ Finset.range C, π.real {m} * ((C : ℝ) - (m : ℝ)) = 0 :=
    (mul_eq_zero.mp hC_zero).resolve_left hsC_real_pos.ne'
  have hzero_lt : ∀ m < C, π {m} = 0 := fun m hm ↦ by
    have hnn : ∀ k ∈ Finset.range C, 0 ≤ π.real {k} * ((C : ℝ) - (k : ℝ)) := fun k hk ↦
      mul_nonneg measureReal_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.mem_range.mp hk).le))
    have hm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hinner_zero m
      (Finset.mem_range.mpr hm)
    have hreal0 : π.real {m} = 0 :=
      (mul_eq_zero.mp hm_zero).resolve_right (sub_pos.mpr (Nat.cast_lt.mpr hm)).ne'
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top π {m})
  have hex : ∃ q : ℕ, 0 < π {q} := by
    by_contra hall; push Not at hall
    have hπ0 : π = 0 := Measure.ext_iff_singleton.mpr fun q ↦ nonpos_iff_eq_zero.mp (hall q)
    have hone : π Set.univ = 1 := measure_univ
    simp [hπ0] at hone
  set q₀ := Nat.find hex
  have hq₀_pos : 0 < π {q₀} := Nat.find_spec hex
  have hq₀_min : ∀ m < q₀, π {m} = 0 :=
    fun m hm ↦ nonpos_iff_eq_zero.mp (not_lt.mp (Nat.find_min hex hm))
  have hCq₀ : C ≤ q₀ := by_contra fun hlt ↦ hq₀_pos.ne' (hzero_lt q₀ (not_le.mp hlt))
  have hpos_below : 0 < π {q₀ - C} := by
    rw [← Kernel.invariant_iff_singleton.mp hπ (q₀ - C)]
    have hstep_pos : 0 < bulkQueueKernel s y q₀ {q₀ - C} :=
      lt_of_lt_of_le (ENNReal.mul_pos hsC_pos.ne' hy0.ne')
        (by simpa using mul_le_bulkQueueKernel_apply_singleton s y q₀ C 0)
    exact lt_of_lt_of_le (ENNReal.mul_pos hq₀_pos.ne' hstep_pos.ne')
      (le_tsum (f := fun q ↦ π {q} * bulkQueueKernel s y q {q₀ - C}) q₀)
  exact hpos_below.ne' (hq₀_min (q₀ - C) (Nat.sub_lt (by omega) (by omega)))

/-- **Sharp stability characterization.** For a bulk-service queue with bounded service capacity
`C ≥ 1`, `0 < s C`, full arrival support `∀ k, 0 < y k`, and integrable arrivals, an invariant
probability measure exists if and only if `𝔼[Y] < 𝔼[S]`. -/
theorem exists_invariant_bulkQueueKernel_iff {s y : PMF ℕ} {C : ℕ} (hC : 1 ≤ C)
    (hsC : ∀ u > C, s u = 0) (hsC_pos : 0 < s C) (hy : ∀ k : ℕ, 0 < y k)
    (hy_int : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure) :
    (∃ π : Measure ℕ, IsProbabilityMeasure π ∧ (bulkQueueKernel s y).Invariant π) ↔
      ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure := by
  have hirr : (bulkQueueKernel s y).IsIrreducible Measure.count :=
    isIrreducible_bulkQueueKernel_of_pos ⟨C, by omega, hsC_pos⟩ hy
  refine ⟨fun ⟨π, hprob, hinv⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have := hprob
    rcases lt_trichotomy (∫ k, (k : ℝ) ∂y.toMeasure) (∫ u, (u : ℝ) ∂s.toMeasure) with
      hlt | heq | hgt
    · exact hlt
    · exact (not_invariant_bulkQueueKernel_of_eq_integral hC hsC hsC_pos (hy 0) hy_int heq.symm
        hinv).elim
    · exact (not_invariant_bulkQueueKernel_of_lt_integral hsC hy_int hgt hinv).elim
  · obtain ⟨π, hπ, -⟩ := existsUnique_invariant_bulkQueueKernel hsC hy_int hlt
    exact ⟨π, hπ⟩

/-- **Sharp existence-and-uniqueness characterization.** Under the hypotheses of
`exists_invariant_bulkQueueKernel_iff`, existence of a unique invariant probability measure holds
if and only if `𝔼[Y] < 𝔼[S]`. -/
theorem existsUnique_invariant_bulkQueueKernel_iff {s y : PMF ℕ} {C : ℕ} (hC : 1 ≤ C)
    (hsC : ∀ u > C, s u = 0) (hsC_pos : 0 < s C) (hy : ∀ k : ℕ, 0 < y k)
    (hy_int : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure) :
    (∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (bulkQueueKernel s y).Invariant π) ↔
      ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure := by
  have hirr : (bulkQueueKernel s y).IsIrreducible Measure.count :=
    isIrreducible_bulkQueueKernel_of_pos ⟨C, by omega, hsC_pos⟩ hy
  refine ⟨fun ⟨π, hπ, _⟩ ↦
      (exists_invariant_bulkQueueKernel_iff hC hsC hsC_pos hy hy_int).mp ⟨π, hπ⟩,
    fun hlt ↦ existsUnique_invariant_bulkQueueKernel hsC hy_int hlt⟩

end DeficitAndInstability

/-! ### 5. Concrete stable and sharpness witnesses -/

section Witnesses

/-- **Concrete fixed-capacity stable witness:** deterministic unit service capacity `s = PMF.pure 1`
with `Poisson(1/2)` arrivals satisfies `𝔼[Y] = 1/2 < 1 = 𝔼[S]`, is irreducible and positive
recurrent at every state, and admits a unique invariant probability measure `π` with
`0 < π.real {0}` and finite first and second moments. -/
theorem existsUnique_invariant_bulkQueueKernel_pure_one_poisson :
    let s : PMF ℕ := PMF.pure 1
    let y : PMF ℕ := (poissonMeasure (1 / 2 : ℝ≥0)).toPMF
    (bulkQueueKernel s y).IsIrreducible Measure.count ∧
      (∀ q : ℕ, (bulkQueueKernel s y).IsPositiveRecurrent q) ∧
      (∃! π : Measure ℕ, IsProbabilityMeasure π ∧ (bulkQueueKernel s y).Invariant π) ∧
      ∀ π : Measure ℕ, IsProbabilityMeasure π → (bulkQueueKernel s y).Invariant π →
        0 < π.real {0} ∧ Integrable (fun k : ℕ ↦ (k : ℝ)) π ∧
          Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) π := by
  intro s y
  have hy_meas : y.toMeasure = poissonMeasure (1 / 2 : ℝ≥0) := Measure.toPMF_toMeasure _
  have hsC : ∀ u > 1, s u = 0 := fun u hu ↦ by simp [s, PMF.pure_apply, Nat.ne_of_gt hu]
  have hy_pos : ∀ k : ℕ, 0 < y k := fun k ↦ by
    change 0 < poissonMeasure (1 / 2 : ℝ≥0) {k}
    rw [pos_iff_ne_zero, poissonMeasure_singleton_ne_zero_iff]; exact Or.inl (by norm_num)
  have hirr : (bulkQueueKernel s y).IsIrreducible Measure.count :=
    isIrreducible_bulkQueueKernel_of_pos ⟨1, by omega, by simp [s]⟩ hy_pos
  have hy_exp : Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) y.toMeasure := by
    rw [hy_meas]
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (1 * x)) := by fun_prop
    exact (integrable_map_measure hcont.aestronglyMeasurable
      (Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).aemeasurable).mp
      (integrable_exp_mul_id_map_cast_poissonMeasure (1 / 2 : ℝ≥0) 1)
  have hy3 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 3) y.toMeasure := by
    have hneg : Integrable (fun k : ℕ ↦ Real.exp ((-1 : ℝ) * (k : ℝ))) y.toMeasure := by
      refine (integrable_const (1 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable ?_
      filter_upwards with k
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    simpa using integrable_pow_of_integrable_exp_mul (by norm_num : (1 : ℝ) ≠ 0) hy_exp hneg 3
  have hy2 := integrable_pow_le_of_integrable_pow (show 2 ≤ 3 by omega) hy3
  have hy1 : Integrable (fun k : ℕ ↦ (k : ℝ)) y.toMeasure := by
    simpa using integrable_pow_le_of_integrable_pow (show 1 ≤ 3 by omega) hy3
  have hmean : ∫ k, (k : ℝ) ∂y.toMeasure < ∫ u, (u : ℝ) ∂s.toMeasure := by
    have hmean_y : ∫ k, (k : ℝ) ∂y.toMeasure = 1 / 2 := by
      rw [hy_meas, integral_poissonMeasure]
      simpa [Nat.descFactorial_one, smul_eq_mul] using
        (hasSum_descFactorial_poissonMeasure (1 / 2 : ℝ≥0) 1).tsum_eq
    have hmean_s : ∫ u, (u : ℝ) ∂s.toMeasure = 1 := by simp [s, PMF.toMeasure_pure]
    rw [hmean_y, hmean_s]; norm_num
  refine ⟨hirr, isPositiveRecurrent_bulkQueueKernel hsC hy1 hmean,
    existsUnique_invariant_bulkQueueKernel hsC hy1 hmean, fun π hprob hinv ↦ ?_⟩
  have := hprob
  exact ⟨invariant_bulkQueueKernel_real_singleton_zero_pos hirr hinv,
    integrable_natCast_of_invariant_bulkQueueKernel hsC hy2 hmean hinv,
    integrable_natCast_sq_of_invariant_bulkQueueKernel hsC hy3 hmean hinv⟩

/-- **Sharpness witness (`0 < y 0` cannot be dropped at criticality):** for `s = PMF.pure 1` and
`y = PMF.pure 1`, we have `𝔼[Y] = 𝔼[S] = 1`, `∀ u > 1, s u = 0`, `0 < s 1`, and `y 0 = 0`, yet
`Measure.dirac 1` is an invariant probability measure of `bulkQueueKernel s y`. -/
theorem invariant_bulkQueueKernel_pure_one_pure_one_dirac :
    let s : PMF ℕ := PMF.pure 1
    let y : PMF ℕ := PMF.pure 1
    (∀ u > 1, s u = 0) ∧ 0 < s 1 ∧ y 0 = 0 ∧
      ∫ u, (u : ℝ) ∂s.toMeasure = ∫ k, (k : ℝ) ∂y.toMeasure ∧
      IsProbabilityMeasure (Measure.dirac (1 : ℕ)) ∧
      (bulkQueueKernel s y).Invariant (Measure.dirac 1) := by
  intro s y
  refine ⟨fun u hu ↦ by simp [s, PMF.pure_apply, Nat.ne_of_gt hu], by simp [s],
    by simp [y, PMF.pure_apply], rfl, inferInstance, ?_⟩
  rw [Kernel.Invariant, Measure.dirac_bind (bulkQueueKernel s y).measurable,
    bulkQueueKernel_apply_eq_map_prod]
  simp [s, y, PMF.toMeasure_pure, Measure.dirac_prod_dirac, Measure.map_dirac, bulkQueueStep_def]

end Witnesses

end ProbabilityTheory
